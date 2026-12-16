module

public import Masullo.PartIV.Chapter1.LocalCompletionComparison
public import Masullo.PartIV.Chapter1.LocalCompletionDescent
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Masullo.PartIV.Chapter1.LocalGlobalCoordinates_Imports

/-! Complete §IV.1.7 (2026-12-13), the division-tower projection in (IV.1.6.3.4), pp. 392, 395–396. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "Gk" => Gal(AlgebraicClosure k / k)

open TauCeti
open ProfiniteGrp.ProfiniteCompletion
local notation "Zhat" => completion (GrpCat.of (Multiplicative ℤ))
local notation "oneZ" => etaFn (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))

variable (D)

/-- Paper: Complete IV.1.7.2, p. 395. Degree, written multiplicatively on
the completion of ℤ, is the inverse of the arithmetic Frobenius parametrization. -/
def degree : Gk ≃ₜ* Zhat :=
  (residue_procyclic D).choose.symm

/-- Paper: Complete IV.1.7.1–2, pp. 394–395. The chosen generator of G_k. -/
def frobeniusAt : Gk := (degree D).symm oneZ

/-- Paper: Complete IV.1.7.1, p. 394. Arithmetic Frobenius acts by the cardinality power on every residue extension. -/
theorem frobeniusAt_apply (x : AlgebraicClosure k) :
    frobeniusAt D x = x ^ Nat.card k := by
  rw [frobeniusAt, degree, ContinuousMulEquiv.symm_symm]
  exact (residue_procyclic D).choose_spec x

/-- Paper: Complete IV.1.7.2, p. 395. Arithmetic Frobenius has degree one. -/
theorem degree_frobenius : degree D (frobeniusAt D) = oneZ :=
  (degree D).apply_symm_apply oneZ

variable {D} {A : ClosureData D}

/-- Paper: Complete (IV.1.6.3.4), p. 392. The residue prime is a nonunit in 𝓞_C. -/
theorem nonunit_in_C (A : ClosureData D) : ¬ IsUnit (D.w.p : normedFieldPlus A.C) := by
  have : Fact D.w.p.Prime := ⟨D.w.prime⟩
  have : CharP k D.w.p := D.w.w.charP_residueField_adicCompletionIntegers _ D.w.above
  have hpV : IsLocalRing.residue V (D.w.p : V) = 0 :=
    (map_natCast (IsLocalRing.residue V) _).trans (CharP.cast_eq_zero k D.w.p)
  have hp := RingHom.congr_fun A.residue (D.w.p : V)
  simp only [RingHom.comp_apply, map_natCast A.integers, hpV, map_zero] at hp
  intro h
  exact (h.map A.red).ne_zero hp

local instance instComparisonPrime : Fact D.w.p.Prime := ⟨D.w.prime⟩
local instance instComparisonLT : Fact (¬ IsUnit (D.w.p : ltIntegers A)) := ⟨lt_nonunit A⟩
local instance instComparisonC : Fact (¬ IsUnit (D.w.p : normedFieldPlus A.C)) :=
  ⟨nonunit_in_C A⟩

local notation "OC" => normedFieldPlus A.C
local notation "OFlat" => PreTilt OC D.w.p

/-- Paper: Complete (IV.1.6.3.4), p. 392. The inclusion of completed
division integers into the valuation ring of C. -/
theorem division_le (A : ClosureData D) : ltIntegers A ≤ normedFieldPlus A.C :=
  inf_le_right

/-- Paper: Complete (IV.1.6.3.4), p. 392. The same equivariant parameter as
in tilt_units, with the 𝔽_q-structure fixed by Teichmüller representatives in 𝓞_E.
The equality tests the action on all the components modulo p. -/
structure DivisionParameter (A : ClosureData D) (S : StandardModule D) where
  e : CompletedTower (0 : IsLocalRing.ResidueField O) (PowerSeries.X ^ D.w.p) ≃+*
    PreTilt (ltIntegers A) D.w.p
  units : ∀ (u : Oˣ) (σ : ltIntegers A ≃+* ltIntegers A), ActsOnDivision A S u σ →
    ∀ (n : ℕ) (x : ltIntegers A),
      Ideal.Quotient.mk _ x = PreTilt.coeff n (e (residueStage D PowerSeries.X)) →
      Ideal.Quotient.mk _ (σ x) = PreTilt.coeff n
        (e (residueStage D ((S.action.act u.val).toPowerSeries.map (IsLocalRing.residue O))))
  constants : ∀ (b : O) (x : ltIntegers A), b ^ D.q = b →
    (x : A.C) = (A.integers (D.loc.intMap b) : A.C) →
    PreTilt.coeff 0 (e (residueStage D (PowerSeries.C (IsLocalRing.residue O b)))) =
      Ideal.Quotient.mk _ x

/-- Paper: Complete IV.1.7.2, p. 396. At a point over the geometric closed
fibre identify the plus ring with the tilt of 𝓞_C. The standardization
of the actual parameter is the image of t under the *division field* inclusion.
The coefficient condition fixes the identification of the residue constants. -/
structure DivisionPoint (M : IntegralModel c) (A : ClosureData D) where
  standard : StandardModule D
  change : Standardization A standard M
  parameter : DivisionParameter A standard
  z : Point M (Zbar D)
  geometric : Function.Bijective (algebraMap z.x.test.carrier z.Ω)
  tilt : PreTilt (normedFieldPlus A.C) D.w.p ≃+* z.x.test.plus
  fractions : ∀ y : z.x.test.carrier, ∃ b : z.x.test.plus, b.val ≠ 0 ∧ y * b.val ∈ z.x.test.plus
  constants : ∀ (x : PreTilt (normedFieldPlus A.C) D.w.p) (a : normedFieldPlus A.C),
    PreTilt.coeff 0 x = Ideal.Quotient.mk _ a →
    IsTopologicallyNilpotent ((tilt x).val - z.x.coeff (A.red a))
  division : HasSum (fun i : ℕ ↦
    z.x.coeff (A.red (PowerSeries.coeff i change.equiv.toHom.toPowerSeries)) *
      z.x.pt.coord 1 ^ i)
    (tilt (PreTilt.map D.w.p (Subring.inclusion (division_le A))
      (parameter.e (residueStage D PowerSeries.X)))).val

/-- Paper: Complete IV.1.7.2, p. 396. Record an extension of the chosen
absolute Galois element to C on integral elements, including its residue
degree n and its action on the original Lubin–Tate division points. -/
structure DivisionAction (b : DivisionPoint M A) (j : AlgebraicClosure E →+* A.C)
    (σ : GE) (n : ℕ) where
  τ : OC ≃+* OC
  cont : Continuous τ
  invCont : Continuous τ.symm
  extendsGal : ∀ (x : AlgebraicClosure E) (y : OC), j x = y.val → j (σ x) = (τ y).val
  residue : ∀ y : OC, A.red (τ y) = A.red y ^ (D.q ^ n)
  unit : Oˣ
  onLT : ltIntegers A ≃+* ltIntegers A
  restrict : ∀ x : ltIntegers A, (onLT x).val = (τ (Subring.inclusion (division_le A) x)).val
  division : ActsOnDivision A b.standard unit onLT

/-- Paper: Complete IV.1.7.2, p. 396. Action on every sheet by transport
along a scalar arrow, compared with the field automorphism on values.
In particular the sheet is read after returning to the original point. -/
@[expose] def Transport {Q : Presentation D} (z : Point M Q)
    (γ : Aut z.fiber) (f : LocalCompletion.Arrow Q z.x z.x) (τ : z.Ω ≃+* z.Ω) : Prop :=
  (∀ x, τ (algebraMap z.x.test.carrier z.Ω x) = algebraMap _ _ (f.φ.toRingHom x)) ∧
  ∀ (Y : Cover M Q) (x : z.fiber.obj Y) (t : (Y.alg z.x).obj),
    z.value Y (γ.asIso.hom.app Y x) (Y.pull f t) = τ (z.value Y x t)

/-- Paper: Complete IV.1.7.2, p. 396. Test the first projection on the
tilted algebraic closure. Remove absolute q-Frobenius n times from the
tilt of σ to keep the geometric constants fixed. The scalar label is
determined by the point equation in Arrow, independently of θ and rec. -/
@[expose] def GeometricTransport (b : DivisionPoint M A)
    {j : AlgebraicClosure E →+* A.C} {σ : GE} {n : ℕ} (a : DivisionAction b j σ n)
    (γ : Aut b.z.fiber) : Prop :=
  ∃ (f : LocalCompletion.Arrow (Zbar D) b.z.x b.z.x) (τ : b.z.Ω ≃+* b.z.Ω),
    (∀ x : OFlat, (f.φ.toRingHom (b.tilt x).val) ^ (D.q ^ n) =
      (b.tilt (PreTilt.map D.w.p a.τ.toRingHom x)).val) ∧ Transport b.z γ f τ

/-- Paper: Complete IV.1.7.2, p. 396. The ratio of the scalar lift and
absolute Frobenius has trivial first coordinate. We use its inverse, the
element over arithmetic Frobenius, and test it on all special covers. -/
@[expose] def CoefficientTransport (z : Point M (Zs D)) (γ : Aut z.fiber) : Prop :=
  ∃ (f : LocalCompletion.Arrow (Zs D) z.x z.x) (τ : z.Ω ≃+* z.Ω),
    (∀ x, τ x = x ^ Nat.card k) ∧ Transport z γ f τ

/-- Paper: Complete IV.1.6.3 and IV.1.7.2, pp. 392–393, 396. Refinement of
Coordinates with the first projection from (iv:FF). Test a dense set of
G_E on all geometric closed covers, and the complementary generator on
all arithmetic closed covers. The *same* path transports both tests.
No scalar-character formula is part of this normalization. -/
structure Pinned (p : Points M A) extends Coordinates p where
  b : DivisionPoint M A
  path : p.pb.fiber ≅ b.z.fiber
  j : AlgebraicClosure E →+* A.C
  overE : ∀ x : O, j (algebraMap E _ (x : E)) = (A.integers (D.loc.intMap x)).val
  dense : Dense {σ : GE | ∃ n : ℕ, Nonempty (DivisionAction b j σ n)}
  geometric : ∀ (σ : GE) (n : ℕ) (a : DivisionAction b j σ n),
    GeometricTransport b a
      (Aut.of (path.symm ≪≫ (toCoordinates.overBar.symm σ).asIso ≪≫ path))
  coefficient :
    let h := Functor.isoWhiskerLeft ((barToS D).restrict M) path
    CoefficientTransport (b.z.over (barToS D))
      (Aut.of (h.symm ≪≫ (toCoordinates.overSpecial.symm (1, frobeniusAt D)).asIso ≪≫ h))

/-- Paper: Complete IV.1.7.2, pp. 395–396. The division-tower and
coefficient normalizations can be achieved together at any chosen points. -/
theorem pinned_nonempty (p : Points M A) : Nonempty (Pinned p) := by sorry

section

private theorem extend_denominator {a : Eˣ} {b : O} {m : ℕ}
    (h : (b : E) = (a : E) * (D.w.p : E) ^ m) (l : ℕ) :
    ((b * (D.w.p : O) ^ l : O) : E) = (a : E) * (D.w.p : E) ^ (m + l) := by
  let ι := (D.v.adicCompletionIntegers F).subtype
  calc
    _ = (b : E) * (D.w.p : E) ^ l := (map_mul ι _ _).trans
      (congrArg ((b : E) * ·) ((map_pow ι _ l).trans (congrArg (· ^ l) (map_natCast ι _))))
    _ = _ := by rw [h, pow_add, mul_assoc]

-- The difference of distinct labels would have a unit coordinate by puncturedness.
private theorem translate_scalar_injective (W : IntegralLocalTest M D.w.w)
    [Nontrivial W.test.carrier] {a b : Eˣ}
    (hab : ∀ n : ℕ+, ((translate D a W).pt.coord n : W.test.carrier) =
      (translate D b W).pt.coord n) : a = b := by
  by_contra hne
  obtain ⟨m, a₀, ha₀⟩ := clear_denominator D a
  obtain ⟨l, b₀, hb₀⟩ := clear_denominator D b
  let a₁ : O := a₀ * (D.w.p : O) ^ l
  let b₁ : O := b₀ * (D.w.p : O) ^ m
  have ha : (a₁ : E) = (a : E) * (D.w.p : E) ^ (m + l) := extend_denominator ha₀ l
  have hb : (b₁ : E) = (b : E) * (D.w.p : E) ^ (m + l) := by
    rw [add_comm m l]
    exact extend_denominator hb₀ m
  let d := Units.mk0 ((a : E) - (b : E)) (sub_ne_zero.mpr (fun h ↦ hne (Units.ext h)))
  have hd : ((a₁ - b₁ : O) : E) = (d : E) * (D.w.p : E) ^ (m + l) := by
    calc
      ((a₁ - b₁ : O) : E) = (a₁ : E) - (b₁ : E) := map_sub (D.v.adicCompletionIntegers F).subtype _ _
      _ = (d : E) * (D.w.p : E) ^ (m + l) := by rw [ha, hb, ← sub_mul, Units.val_mk0]
  let y := (translate D d W).pt
  obtain ⟨n, hn⟩ := (PuncturedTowerPoint.punctured_iff_exists_isUnit W.test y.coord
    y.isTopologicallyNilpotent y.compat).mp y.punctured
  let i : ℕ+ := n * ⟨D.w.p ^ (m + l), pow_pos D.w.prime.pos _⟩
  obtain ⟨ev, _, _, hev⟩ := chart_eval_series_plus W.test
    (W.toV.codRestrict W.test.plus W.map_plus) (W.pt.isTopologicallyNilpotent i)
  have hval {s : Eˣ} {t : O} (ht : (t : E) = (s : E) * (D.w.p : E) ^ (m + l)) :
      (ev (series D M t) : W.test.carrier) = (translate D s W).pt.coord n :=
    (hev _).unique (translate_spec D s W (m + l) t ht n)
  have heq : ev (series D M a₁) = ev (series D M b₁) :=
    Subtype.ext ((hval ha).trans ((hab n).trans (hval hb).symm))
  -- Formal subtraction differs from ordinary subtraction by a unit.
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨u, hu, hsub⟩ := (completedAction D M).exists_act_sub_act_eq_mul a₁ b₁
  have hzero : ev (series D M (a₁ - b₁)) * ev u = 0 := by
    have h := congrArg ev hsub
    rw [map_sub, map_mul] at h
    exact h.symm.trans (sub_eq_zero.mpr heq)
  have hzero' : (ev (series D M (a₁ - b₁)) : W.test.carrier) = 0 :=
    congrArg (fun x : W.test.plus ↦ (x : W.test.carrier))
      ((hu.map ev).mul_right_cancel (hzero.trans (zero_mul _).symm))
  exact hn.ne_zero ((hval hd).symm.trans hzero')

-- Cartesian descent lets us test an entire sheet on pulled-back sections.
private theorem pull_surjective {Q : Presentation D} {U W : X M Q.base}
    (Y : Cover M Q) (f : LocalCompletion.Arrow Q U W)
    (hs : Function.Surjective f.φ.toRingHom) : Function.Surjective (Y.pull f) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  intro t
  obtain ⟨u, hu⟩ := Algebra.TensorProduct.includeRight_surjective (Y.alg U).obj hs (e.symm t)
  exact ⟨u, (he u).symm.trans ((congrArg e hu).trans (e.apply_symm_apply t))⟩

private theorem transport_unique {Q : Presentation D} {z : Point M Q}
    (hz : Function.Bijective (algebraMap z.x.test.carrier z.Ω))
    {γ γ' : Aut z.fiber} {f f' : LocalCompletion.Arrow Q z.x z.x}
    {τ τ' : z.Ω ≃+* z.Ω} (h : Transport z γ f τ) (h' : Transport z γ' f' τ')
    (hφ : f.φ.toRingHom = f'.φ.toRingHom) : γ = γ' := by
  let ι := algebraMap z.x.test.carrier z.Ω
  have : Nontrivial z.x.test.carrier := ι.domain_nontrivial
  have hτ : τ = τ' := by
    ext y
    obtain ⟨x, rfl⟩ := hz.surjective y
    rw [h.1, h'.1, hφ]
  have hhom : f.φ = f'.φ := UniformTateTest.Hom.ext hφ
  have ha : f.a = f'.a := by
    apply translate_scalar_injective z.x.toIntegralLocalTest
    intro n
    rw [← f.point, ← f'.point, hhom]
  have hf : f = f' := by
    cases f
    cases f'
    cases ha
    cases hhom
    rfl
  subst f'
  subst τ'
  have hs : Function.Surjective f.φ.toRingHom := by
    intro x
    obtain ⟨y, hy⟩ := hz.surjective (τ.symm (ι x))
    refine ⟨y, hz.injective ?_⟩
    rw [← h.1, hy, RingEquiv.apply_symm_apply]
  apply Aut.ext
  ext Y x
  apply AlgHom.ext
  intro t
  obtain ⟨u, rfl⟩ := pull_surjective Y f hs t
  exact (h.2 Y x u).trans (h'.2 Y x u).symm

private theorem geometric_transport_unique (b : DivisionPoint M A)
    {j : AlgebraicClosure E →+* A.C} {σ : GE} {n : ℕ} (a : DivisionAction b j σ n)
    {γ γ' : Aut b.z.fiber} (h : GeometricTransport b a γ)
    (h' : GeometricTransport b a γ') : γ = γ' := by
  obtain ⟨f, τ, hf, ht⟩ := h
  obtain ⟨f', τ', hf', ht'⟩ := h'
  apply transport_unique b.geometric ht ht'
  let ι := algebraMap b.z.x.test.carrier b.z.Ω
  have : CharP k D.w.p := D.w.w.charP_residueField_adicCompletionIntegers _ D.w.above
  have : CharP (AlgebraicClosure k) D.w.p :=
    charP_of_injective_ringHom (algebraMap k (AlgebraicClosure k)).injective D.w.p
  let j₀ : AlgebraicClosure k →+* b.z.x.test.carrier := b.z.x.coeff
  have : CharP b.z.Ω D.w.p := charP_of_injective_ringHom (ι.comp j₀).injective D.w.p
  have hq : D.q ^ n = D.w.p ^ (D.v.asIdeal.inertiaDeg ℤ * n) := by
    rw [pow_mul, Place.q, absNorm_eq_residueChar_pow_inertiaDeg, D.q_spec.2.2]
  -- Cancel Frobenius on the plus ring, then clear a denominator in the test field.
  have hplus (v : b.z.x.test.plus) : f.φ.toRingHom v.val = f'.φ.toRingHom v.val := by
    obtain ⟨x, rfl⟩ := b.tilt.surjective v
    have hh := congrArg ι ((hf x).trans (hf' x).symm)
    rw [map_pow, map_pow, hq] at hh
    exact b.geometric.injective (iterateFrobenius_inj _ D.w.p _ hh)
  apply RingHom.ext
  intro y
  obtain ⟨v, hv, hy⟩ := b.fractions y
  have hh : f.φ.toRingHom (y * v.val) = f'.φ.toRingHom (y * v.val) := hplus ⟨_, hy⟩
  rw [map_mul, map_mul, ← hplus v] at hh
  apply b.geometric.injective
  have hn : ι (f.φ.toRingHom v.val) ≠ 0 := by
    rw [← ht.1]
    simpa only [map_zero] using τ.injective.ne (b.geometric.injective.ne hv)
  exact mul_right_cancel₀ hn (by simpa only [map_mul] using congrArg ι hh)

private theorem coefficient_transport_unique (z : Point M (Zs D))
    (hz : Function.Bijective (algebraMap z.x.test.carrier z.Ω))
    {γ γ' : Aut z.fiber} (h : CoefficientTransport z γ) (h' : CoefficientTransport z γ') :
    γ = γ' := by
  obtain ⟨f, τ, hf, ht⟩ := h
  obtain ⟨f', τ', hf', ht'⟩ := h'
  apply transport_unique hz ht ht'
  exact RingHom.ext fun x ↦ hz.injective
    ((ht.1 x).symm.trans ((hf _).trans ((hf' _).symm.trans (ht'.1 x))))

private theorem frobenius_dense (D : Place g) : DenseRange (fun n : ℤ ↦ frobeniusAt D ^ n) := by
  let η : Multiplicative ℤ →* Zhat := (eta (GrpCat.of (Multiplicative ℤ))).hom
  let tag : ℤ → Multiplicative ℤ := Multiplicative.ofAdd
  have htag : Function.Surjective tag := Multiplicative.ofAdd.surjective
  have hEta : DenseRange (η ∘ tag) := by
    rw [DenseRange, htag.range_comp]
    exact denseRange (GrpCat.of (Multiplicative ℤ))
  have h := (degree D).symm.surjective.denseRange.comp
    hEta (degree D).symm.continuous
  have he : (degree D).symm ∘ (η ∘ tag) = fun n : ℤ ↦ frobeniusAt D ^ n := by
    funext n
    have hn : tag n = tag 1 ^ n := by
      simpa only [tag, zsmul_eq_mul, Int.cast_id, mul_one] using ofAdd_zsmul n (1 : ℤ)
    simp only [Function.comp_apply, hn, map_zpow]
    rfl
  exact he ▸ h

private theorem coordinates_unique_of_tests {p : Points M A} (e f : Coordinates p)
    (hbar : e.overBar.symm = f.overBar.symm)
    (hfrob : e.overSpecial.symm (1, frobeniusAt D) = f.overSpecial.symm (1, frobeniusAt D)) :
    e.overV = f.overV ∧ e.overK = f.overK ∧ e.overC = f.overC := by
  have hBar : e.overBar = f.overBar := congrArg ContinuousMulEquiv.symm hbar
  -- The horizontal map determines the first factor. Frobenius determines the second.
  have hgeom (σ : GE) : e.overSpecial.symm (σ, 1) = f.overSpecial.symm (σ, 1) := by
    have he := e.horizontal (e.overBar.symm σ)
    have hf := f.horizontal (f.overBar.symm σ)
    simp only [ContinuousMulEquiv.apply_symm_apply] at he hf
    calc
      e.overSpecial.symm (σ, 1) = p.fromBar (e.overBar.symm σ) := by
        rw [← he, ContinuousMulEquiv.symm_apply_apply]
      _ = p.fromBar (f.overBar.symm σ) := by rw [hbar]
      _ = f.overSpecial.symm (σ, 1) := by rw [← hf, ContinuousMulEquiv.symm_apply_apply]
  let g₁ : Gk →* Aut p.s := e.overSpecial.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr GE Gk)
  let g₂ : Gk →* Aut p.s := f.overSpecial.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr GE Gk)
  have h₁ : Continuous g₁ := e.overSpecial.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous g₂ := f.overSpecial.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hg : (g₁ : Gk → Aut p.s) = g₂ := (frobenius_dense D).equalizer h₁ h₂ (by
    funext n
    rw [Function.comp_apply, Function.comp_apply, map_zpow, map_zpow, show g₁ (frobeniusAt D) =
      g₂ (frobeniusAt D) from hfrob])
  have hspec : e.overSpecial.symm = f.overSpecial.symm := by
    apply ContinuousMulEquiv.ext
    rintro ⟨σ, s⟩
    have hsplit : (σ, s) = (σ, 1) * (1, s) := by simp only [Prod.mk_mul_mk, mul_one, one_mul]
    rw [hsplit, map_mul, map_mul, hgeom σ, show e.overSpecial.symm (1, s) =
      f.overSpecial.symm (1, s) from congrFun hg s]
  have hSpec : e.overSpecial = f.overSpecial := congrArg ContinuousMulEquiv.symm hspec
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousMulEquiv.ext
    intro γ
    obtain ⟨δ, rfl⟩ := p.specialIso.surjective γ
    exact DFunLike.congr_fun hSpec δ
  · apply ContinuousMulEquiv.ext
    intro γ
    have hw := (e.right γ).symm.trans
      ((DFunLike.congr_fun hSpec (p.specialize γ)).trans (f.right γ))
    exact Prod.ext (congrArg (fun x : GE × Gk ↦ x.1) hw)
      ((e.coefficientsK γ).trans (f.coefficientsK γ).symm)
  · apply ContinuousMulEquiv.ext
    intro γ
    rw [← e.left, ← f.left, hBar]

end

/-- With division point, paths and embeddings fixed the tests leave
no freedom to postcompose the G_E projection by an automorphism. -/
theorem pinned_unique {p : Points M A} (e f : Pinned p) (hb : e.b = f.b)
    (hp : HEq e.path f.path) (hj : e.j = f.j) :
    e.overV = f.overV ∧ e.overK = f.overK ∧ e.overC = f.overC := by
  rcases e with ⟨e, b, path, j, _, hd, hgeo, hc⟩
  rcases f with ⟨f, b', path', j', _, _, hgeo', hc'⟩
  dsimp only at hb hp hj
  subst b' j'
  have hp' := eq_of_heq hp
  subst path'
  have hbar : e.overBar.symm = f.overBar.symm := by
    let S : Set GE := {σ | ∃ n : ℕ, Nonempty (DivisionAction b j σ n)}
    have hS : DenseRange ((↑) : S → GE) := by
      rw [DenseRange, Subtype.range_coe]
      exact hd
    apply ContinuousMulEquiv.ext
    intro σ
    refine congrFun (hS.equalizer e.overBar.symm.continuous f.overBar.symm.continuous ?_) σ
    funext s
    obtain ⟨n, ⟨a⟩⟩ := s.property
    exact (Aut.autMulEquivOfIso path).injective
      (geometric_transport_unique b a (hgeo s n a) (hgeo' s n a))
  refine coordinates_unique_of_tests e f hbar ?_
  let h := Functor.isoWhiskerLeft ((barToS D).restrict M) path
  exact (Aut.autMulEquivOfIso h).injective
    (coefficient_transport_unique (b.z.over (barToS D)) b.geometric hc hc')

/-- The degree-zero test sees a nonidentity unit, and a lift of Frobenius
can be tested at the same point. -/
theorem division_examples (p : Points M A) (e : Pinned p) :
    ∃ (σ τ : GE) (a : DivisionAction e.b e.j σ 0) (_ : DivisionAction e.b e.j τ 1),
      a.unit ≠ 1 ∧ a.onLT ≠ RingEquiv.refl _ ∧
      ∃ γ : Aut e.b.z.fiber, GeometricTransport e.b a γ ∧ γ ≠ 1 := by sorry

end Masullo.PartIV.Chapter1.LocalGlobalComparison
