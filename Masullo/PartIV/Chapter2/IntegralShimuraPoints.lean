module

public import Masullo.PartIV.Chapter2.MinusculeShimura
import Masullo.PartIV.Chapter2.IntegralShimuraPoints_Imports

/-! Complete IV.2.9.2 (sht:arithline, sht:arithimage and sht:arithmatrix), pp. 438–439. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]
local notation "𝕜[" r "]" => AlgebraicClosure (ZMod r)
local notation "W₀[" r "]" => WittVector r 𝕜[r]
local notation "Q₀[" r "]" => FractionRing W₀[r]
local notation "ℤ₀" => 𝓞 ℚ
local notation "S₀" => GlobalDisc ℚ ℚ ℤ₀
variable {M : MultiplicativeBase} {ℓ : FirstDivision M p}
local notation "disc[" l "]" => DivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "t[" l "]" => divisionFactorDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "q[" l "]" => toDivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1 (1 + CyclotomicPoints.h (FirstDivision.cyclo l))

/-- Paper: Complete IV.2.9.2, p. 438. A geometric untilt over the
chosen period point. C may be larger than the completion of ℚ̄ₚ. -/
structure ShimuraUntilt (ℓ : FirstDivision M p) where
  Z : LegTest p
  geom : Z.Geometric
  b : LegMap Z ℓ.C.test
  C : Type
  [field : NormedField C]
  [closed : IsAlgClosed C]
  [complete : CompleteSpace C]
  embed : ℂ_[p] →+* C
  isometry (x) : ‖embed x‖ = ‖x‖
  integral : Z.O →+* C
  faithful : Function.Injective integral
  plus (x : C) : x ∈ Set.range integral ↔ ‖x‖ ≤ 1
  base (x : 𝓞_ℂ_[p]) : integral (b.plus (ℓ.C.integers x)) = embed x
  red : Z.R →+* C
  onto : Function.Surjective red
  kernel : RingHom.ker red = Ideal.span {Z.inc Z.ξ}
  theta : red.comp Z.inc = integral.comp (WittVector.fontaineTheta Z.O p)
  square : (red.comp b.dR).comp ℓ.C.plus.toRingHom = embed.comp ℓ.P.res.toRingHom
  parameter : Associated (b.dR (ℓ.C.plus (ℓ.P.inc ℓ.P.ξ))) (Z.inc Z.ξ)
  [domain : IsDomain Z.R]
  [dvr : IsDiscreteValuationRing Z.R]
  [fraction : IsFractionRing Z.R Z.K]

attribute [instance] ShimuraUntilt.field ShimuraUntilt.closed ShimuraUntilt.complete

/-- Paper: Complete IV.2.9.2, p. 439. The inclusion of E=ℚₚ(ζₚ)
in the untilt, evaluated through the first primitive division point. -/
@[expose] def ShimuraUntilt.cyclotomic (U : ShimuraUntilt ℓ) : ℓ.k.E →+* U.C :=
  U.embed.comp ℓ.k.ι.toRingHom

/-- Paper: Complete IV.2.9.2, p. 439. The ground field in C. -/
@[expose] def ShimuraUntilt.rational (U : ShimuraUntilt ℓ) : ℚ_[p] →+* U.C :=
  U.embed.comp (algebraMap ℚ_[p] ℂ_[p])

section

open Polynomial

private theorem first_root_primitive (ℓ : FirstDivision M p) :
    IsPrimitiveRoot (ℓ.k.red q[ℓ]) p := by
  apply IsPrimitiveRoot.of_map_of_injective (f := ℓ.k.ι) _ ℓ.k.ι.injective
  rw [ℓ.k.embedding, ← RingHom.comp_apply, ℓ.leg.d.induced,
    RingHom.comp_apply, ℓ.leg.d.reduces, ← RingHom.comp_apply, ℓ.leg.J.theta_i]
  have h := (ℓ.cyclo.primitive 1).map_of_injective (f := (𝓞_ℂ_[p]).subtype)
    Subtype.val_injective
  rw [pow_one, ValuationSubring.coe_subtype] at h
  rw [Nat.zero_add]
  exact h

private theorem shifted_cyclotomic_data (p : ℕ) [Fact p.Prime] :
    let F := (cyclotomic p ℤ_[p]).comp (X + 1)
    F.Monic ∧ F.natDegree = p - 1 ∧
      F.IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
  have hp : p.Prime := Fact.out
  let f := (cyclotomic p ℤ).comp (X + 1)
  let c := Int.castRingHom ℤ_[p]
  have hf : f.map c = (cyclotomic p ℤ_[p]).comp (X + 1) := by
    rw [map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one]
  have hdeg {R : Type} [CommRing R] [IsDomain R] :
      ((cyclotomic p R).comp (X + 1)).natDegree = p - 1 := by
    rw [natDegree_comp, ← C_1, natDegree_X_add_C, mul_one, natDegree_cyclotomic,
      Nat.totient_prime hp]
  have hm : ((cyclotomic p ℤ_[p]).comp (X + 1)).Monic := by
    rw [← C_1]
    refine (cyclotomic.monic p _).comp (monic_X_add_C 1) ?_
    rw [natDegree_X_add_C]
    exact one_ne_zero
  refine ⟨hm, hdeg, hm.isEisensteinAt_of_mem_of_notMem ?_ ?_ ?_⟩
  · exact (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).mpr PadicInt.prime_p
      |>.ne_top
  · intro i hi
    rw [← hf, coeff_map, Ideal.mem_span_singleton]
    have hi' : i < f.natDegree := by
      rw [hdeg (R := ℤ)]
      exact hi.trans_eq (hdeg (R := ℤ_[p]))
    have h := (cyclotomic_comp_X_add_one_isEisensteinAt p).mem hi'
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at h
    simpa only [map_natCast] using map_dvd c h
  · rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
      cyclotomic_prime, eval_geom_sum, one_geom_sum, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two]
    intro h
    obtain ⟨b, hb⟩ := h
    rw [mul_assoc] at hb
    exact PadicInt.prime_p.not_isUnit (IsUnit.of_mul_eq_one b
      (mul_left_cancel₀ PadicInt.prime_p.ne_zero ((mul_one _).trans hb)).symm)

private theorem first_root_shift_minpoly (ℓ : FirstDivision M p) :
    minpoly ℚ_[p] (ℓ.k.red q[ℓ] - 1) = (cyclotomic p ℚ_[p]).comp (X + 1) := by
  have hp : p.Prime := Fact.out
  have hp₂ := hp.two_le
  let : CharZero ℓ.k.E := RingHom.charZero ℓ.k.ι.toRingHom
  obtain ⟨hm, hd, he⟩ := shifted_cyclotomic_data p
  let F := (cyclotomic p ℤ_[p]).comp (X + 1)
  have hmap : F.map (algebraMap ℤ_[p] ℚ_[p]) =
      (cyclotomic p ℚ_[p]).comp (X + 1) := by
    rw [map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one]
  have hi := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp
    (he.irreducible ((Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).mpr
      PadicInt.prime_p) hm.isPrimitive (by rw [hd]; omega))
  rw [← hmap]
  refine (minpoly.eq_of_irreducible_of_monic hi ?_ (hm.map _)).symm
  rw [hmap, aeval_comp, map_add, aeval_X, map_one, sub_add_cancel,
    aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def,
    isRoot_cyclotomic_iff_charZero hp.pos]
  exact first_root_primitive ℓ

private theorem first_root_shift_adjoin (ℓ : FirstDivision M p) :
    Algebra.adjoin ℚ_[p] {ℓ.k.red q[ℓ] - 1} = ⊤ := by
  rw [eq_top_iff, ← ℓ.generated]
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff]
  have hx : ℓ.k.red q[ℓ] - 1 ∈ Algebra.adjoin ℚ_[p] {ℓ.k.red q[ℓ] - 1} :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hadd := Subalgebra.add_mem _ hx (Subalgebra.one_mem _)
  rw [sub_add_cancel] at hadd
  exact hadd

end

/-- Paper: Complete IV.2.9.2, p. 439. The evaluation of q is the
chosen primitive root, and E is generated over the ground field by it.
Deviation: E-056, q is 1 minus the model parameter. -/
theorem cyclotomic_residue (U : ShimuraUntilt ℓ) :
    IsPrimitiveRoot (U.cyclotomic (ℓ.k.red q[ℓ])) p ∧
    U.cyclotomic.comp (algebraMap ℚ_[p] ℓ.k.E) = U.rational ∧
    Module.finrank ℚ_[p] ℓ.k.E = p - 1 ∧
    Function.Injective U.cyclotomic ∧ Function.Injective U.rational := by
  refine ⟨(first_root_primitive ℓ).map_of_injective U.cyclotomic.injective, ?_, ?_,
    U.cyclotomic.injective, U.rational.injective⟩
  · ext x
    exact congrArg U.embed (ℓ.k.ι.commutes x)
  · have hi := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (ℓ.k.red q[ℓ] - 1)
    rw [(PowerBasis.ofAdjoinEqTop hi (first_root_shift_adjoin ℓ)).finrank,
      PowerBasis.ofAdjoinEqTop_dim, first_root_shift_minpoly, Polynomial.natDegree_comp,
      ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)]

/-- Paper: Complete IV.2.9.2, p. 439. Extension of a subspace along
a field embedding, in coordinates of the integral Tate lattice. -/
@[expose] def extendFlag {E C : Type} [Field E] [Field C] (f : E →+* C)
    (D : Submodule E (Fin n → E)) : Submodule C (Fin n → C) :=
  Submodule.span C ((fun x : Fin n → E => f ∘ x) '' (D : Set (Fin n → E)))

/-- Paper: Complete IV.2.9.2, p. 439. Defined over a subfield E of C. -/
def FlagDefinedOver {E C : Type} [Field E] [Field C] (f : E →+* C)
    (D : Submodule C (Fin n → C)) : Prop :=
  ∃ D₀, extendFlag f D₀ = D

/-- Paper: Complete IV.2.9.2, p. 439. A field of definition supplies
an E-subspace whose full scalar extension is the given subspace. -/
theorem flagDefinedOver_iff {E C : Type} [Field E] [Field C] (f : E →+* C)
    (D : Submodule C (Fin n → C)) :
    FlagDefinedOver f D ↔ ∃ D₀, extendFlag f D₀ = D := by rfl

/-- Paper: Complete (IV.2.9.2.1), p. 439. In a Tate basis L is
(B_dR⁺)^n. The chart records β on the punctured curve. Pulling back
the completed lattice of E_b uses its expansion at the untilt. -/
@[expose] def inverseLegLattice {Z : LegTest p} {Y : LegCurve p} {D : ShtukaDatum p n}
    (y : LocalShtukaChart Y D Z) : Set (Fin n → Z.K) :=
  {x | ∀ i, (GeneralLinearGroup.toLin (map (Y.expand Z) y.β)).toLinearEquiv x i ∈
    Set.range (algebraMap Z.R Z.K)}

/-- Paper: Complete IV.2.9.2, p. 439. A point with a representative
at hyperspecial level. No rationality condition is imposed. -/
structure ShimuraPoint (ℓ : FirstDivision M p) (n : ℕ) where
  U : ShimuraUntilt ℓ
  Y : LegCurve p
  D : ShtukaDatum p n
  d : Fin (n+1)
  bound : D.μ = shimuraMu n d
  K : TateLevel p n
  full : K.K = ⊤
  S : LocalShtukaSpace Y D K
  chart : LocalShtukaChart Y D U.Z

/-- Paper: Complete (IV.2.9.2.1), p. 439. The image of ξΞ in L/ξL,
for a specified generator of the maximal ideal. -/
@[expose] def ShimuraPoint.flagAt (y : ShimuraPoint ℓ n) (z : y.U.Z.Kˣ) :
    Submodule y.U.C (Fin n → y.U.C) :=
  Submodule.span y.U.C {v | ∃ u : Fin n → y.U.Z.R, y.U.red ∘ u = v ∧
    z⁻¹.val • (algebraMap y.U.Z.R y.U.Z.K ∘ u) ∈ inverseLegLattice y.chart}

/-- Paper: Complete (IV.2.9.2.1), p. 439. The subspace D_y. -/
@[expose] def ShimuraPoint.flag (y : ShimuraPoint ℓ n) := y.flagAt y.U.Z.uniformizer

section

open Matrix

private def initialPlane (F : Type) [Field F] (d : Fin (n+1)) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : Fin d.val =>
    Pi.single (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩ : Fin n) 1)

private theorem initialPlane_mem {F : Type} [Field F] (d : Fin (n+1))
    (x : Fin n → F) :
    x ∈ initialPlane F d ↔ ∀ i : Fin n, ¬ i.val < d.val → x i = 0 := by
  let b := Pi.basisFun F (Fin n)
  have hset : (Set.range fun i : Fin d.val =>
      Pi.single (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩ : Fin n) (1 : F)) =
      b '' {i : Fin n | i.castSucc < d} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩,
        i.isLt, Pi.basisFun_apply _ _ _⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, (Pi.basisFun_apply _ _ _).symm⟩
  rw [initialPlane, hset, b.mem_span_image]
  simp only [Finsupp.support_subset_iff, Set.mem_ofPred_eq, Pi.basisFun_repr, b]
  rfl

private theorem initialPlane_finrank (F : Type) [Field F] (d : Fin (n+1)) :
    Module.finrank F (initialPlane F d) = d.val := by
  let j : Fin d.val → Fin n :=
    fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩
  have hj : Function.Injective j := fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)
  have hb := (Pi.basisFun F (Fin n)).linearIndependent.comp j hj
  simp only [Function.comp_def, Pi.basisFun_apply] at hb
  rw [initialPlane, finrank_span_eq_card hb, Fintype.card_fin]

variable {O K F : Type} [CommRing O] [CommRing K] [Field F]

private theorem mulVec_map_comp {S : Type} [CommRing S] (f : O →+* S)
    (V : GL (Fin n) O) (u : Fin n → O) :
    (map f V).val *ᵥ (f ∘ u) = f ∘ (V.val *ᵥ u) :=
  funext fun i => (f.map_mulVec V.val u i).symm

private theorem mulVec_gl_cancel (V : GL (Fin n) K) (x : Fin n → K) :
    V⁻¹.val *ᵥ (V.val *ᵥ x) = x := by
  rw [mulVec_mulVec, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
    GeneralLinearGroup.coe_one, one_mulVec]

private theorem mulVec_integral (f : O →+* K) (V : GL (Fin n) O) (x : Fin n → K) :
    (∀ i, ((map f V).val *ᵥ x) i ∈ Set.range f) ↔ ∀ i, x i ∈ Set.range f := by
  classical
  constructor
  · intro hx
    choose u hu using hx
    have he : f ∘ u = (map f V).val *ᵥ x := funext hu
    have h := mulVec_map_comp f V⁻¹ u
    rw [he, map_inv, mulVec_gl_cancel] at h
    exact fun i => ⟨_, (congrFun h i).symm⟩
  · intro hx
    choose u hu using hx
    have he : f ∘ u = x := funext hu
    rw [← he, mulVec_map_comp]
    exact fun i => ⟨_, rfl⟩

private theorem gl_toLinearEquiv_apply (V : GL (Fin n) K) (x : Fin n → K) :
    (GeneralLinearGroup.toLin V).toLinearEquiv x = V.val *ᵥ x :=
  GeneralLinearGroup.toLin_apply V x

private theorem diagonal_integral [Algebra O K] (r : O →+* F) (t : O) (z : Kˣ)
    (hf : Function.Injective (algebraMap O K)) (hz : z.val = algebraMap O K t)
    (hk : RingHom.ker r = Ideal.span {t}) (d : Fin (n+1)) (V : GL (Fin n) O) (x : Fin n → K) :
    (∀ i, (if i.val < d.val then z.val else 1) * ((map (algebraMap O K) V).val *ᵥ x) i ∈
      Set.range (algebraMap O K)) ↔
      x ∈ flagLattice r z
        ((initialPlane F d).comap (GeneralLinearGroup.toLin (map r V)).toLinearEquiv.toLinearMap) := by
  classical
  let f := algebraMap O K
  let w := (map f V).val *ᵥ x
  have hcoord (u : Fin n → O) (hu : z.val • x = f ∘ u) (i : Fin n) :
      z.val * w i = f ((V.val *ᵥ u) i) := by
    have he := congrArg (fun v => (map f V).val *ᵥ v) hu
    rw [mulVec_smul, mulVec_map_comp] at he
    exact congrFun he i
  have ht (v : O) : r v = 0 ↔ t ∣ v := by
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  have hhigh (u : Fin n → O) (hu : z.val • x = f ∘ u) (i : Fin n) :
      w i ∈ Set.range f ↔ r ((V.val *ᵥ u) i) = 0 := by
    rw [ht]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, hf (by rw [map_mul, ← hz, ha, hcoord u hu i])⟩
    · rintro ⟨a, ha⟩
      use a
      have he := hcoord u hu i
      rw [ha, map_mul, ← hz] at he
      exact z.isUnit.mul_right_inj.mp he.symm
  have hplane (u : Fin n → O) :
      r ∘ u ∈ ((initialPlane F d).comap
        (GeneralLinearGroup.toLin (map r V)).toLinearEquiv.toLinearMap) ↔
        ∀ i : Fin n, ¬ i.val < d.val → r ((V.val *ᵥ u) i) = 0 := by
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, gl_toLinearEquiv_apply,
      mulVec_map_comp, initialPlane_mem]
    rfl
  constructor
  · intro hx
    have hin : ∀ i, (z.val • w) i ∈ Set.range f := fun i => by
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i.val < d.val
      · simpa only [ite_eq_left hi] using hx i
      · have hw : w i ∈ Set.range f := by simpa only [ite_eq_right hi, one_mul] using hx i
        obtain ⟨a, ha⟩ := hw
        exact ⟨t * a, by rw [map_mul, ← hz, ha]⟩
    have hu := (mulVec_integral f V (z.val • x)).mp (by rwa [mulVec_smul])
    choose u hu using hu
    have he : z.val • x = f ∘ u := (funext hu).symm
    exact ⟨u, he, (hplane u).mpr fun i hi => (hhigh u he i).mp (by
      simpa only [ite_eq_right hi, one_mul] using hx i)⟩
  · rintro ⟨u, hu, h⟩ i
    by_cases hi : i.val < d.val
    · rw [ite_eq_left hi, hcoord u hu i]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right hi, one_mul]
      exact (hhigh u hu i).mpr ((hplane u).mp h i hi)

private theorem flagLattice_recovers_flag (f : O →+* K) (r : O →+* F)
    (hf : Function.Injective f) (hr : Function.Surjective r) (z : Kˣ)
    (D : Submodule F (Fin n → F)) :
    Submodule.span F {v | ∃ u : Fin n → O, r ∘ u = v ∧
      z⁻¹.val • (f ∘ u) ∈ {x | ∃ u : Fin n → O, z.val • x = f ∘ u ∧ r ∘ u ∈ D}} = D := by
  classical
  suffices he : {v | ∃ u : Fin n → O, r ∘ u = v ∧
        z⁻¹.val • (f ∘ u) ∈ {x | ∃ u : Fin n → O, z.val • x = f ∘ u ∧ r ∘ u ∈ D}} =
      (D : Set (Fin n → F)) by rw [he, Submodule.span_eq]
  ext v
  constructor
  · rintro ⟨u, rfl, w, hw, hD⟩
    rw [smul_smul, Units.mul_inv, one_smul] at hw
    have he : u = w := funext fun i => hf (congrFun hw i)
    rwa [he]
  · intro hv
    choose u hu using fun i => hr (v i)
    have he : r ∘ u = v := funext hu
    exact ⟨u, he, u, by rw [smul_smul, Units.mul_inv, one_smul], he.symm ▸ hv⟩

end

/-- Paper: Complete (IV.2.9.2.1), p. 439. The two lattice bounds,
dimension and recovery by inverse image and division by ξ. -/
theorem arithmetic_line (y : ShimuraPoint ℓ n) :
    let L := Set.range fun u : Fin n → y.U.Z.R => algebraMap y.U.Z.R y.U.Z.K ∘ u
    L ⊆ inverseLegLattice y.chart ∧
    (∀ x ∈ inverseLegLattice y.chart, y.U.Z.uniformizer.val • x ∈ L) ∧
    Module.finrank y.U.C y.flag = y.d.val ∧
    inverseLegLattice y.chart = flagLattice y.U.red y.U.Z.uniformizer y.flag := by
  classical
  let Z := y.U.Z
  let f := algebraMap Z.R Z.K
  let t := Z.inc Z.ξ
  let z := Z.uniformizer
  let : IsDomain Z.R := y.U.domain
  let : IsFractionRing Z.R Z.K := y.U.fraction
  have hf : Function.Injective f := IsFractionRing.injective Z.R Z.K
  have hz : z.val = f t := IsUnit.unit_spec _
  have hμ : LegMinuscule (shimuraMu n y.d) := by
    refine ⟨fun i j hij => ?_, 0, fun i => ?_⟩
    · rw [shimuraMu_def, shimuraMu_def]
      split_ifs <;> omega
    · rw [shimuraMu_def]
      split_ifs <;> simp only [zero_add, or_true, true_or]
  obtain ⟨a, U, V, ha, hB⟩ := y.chart.bound Z y.U.geom (𝟙 Z)
  have hId : (𝟙 Z : LegMap Z Z).punct = RingHom.id _ := rfl
  rw [hId, GeneralLinearGroup.map_id, MonoidHom.id_apply] at hB
  rw [y.bound] at ha
  rw [ha.eq_minuscule hμ] at hB
  let e := (GeneralLinearGroup.toLin (map y.U.red V)).toLinearEquiv
  let D := (initialPlane y.U.C y.d).comap e.toLinearMap
  have hD : inverseLegLattice y.chart = flagLattice y.U.red z D := by
    ext x
    rw [inverseLegLattice, Set.mem_ofPred_eq, gl_toLinearEquiv_apply, hB, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_integral]
    simpa only [legDiagonal, shimuraMu_def, apply_ite, zpow_one, zpow_zero, Units.val_one,
      Matrix.mulVec_diagonal] using diagonal_integral y.U.red t z hf hz y.U.kernel y.d V x
  have hflag : y.flag = D := by
    rw [ShimuraPoint.flag, ShimuraPoint.flagAt, hD]
    exact flagLattice_recovers_flag f y.U.red hf y.U.onto z D
  refine ⟨?_, ?_, ?_, hflag.symm ▸ hD⟩
  · rintro _ ⟨u, rfl⟩
    rw [hD]
    refine ⟨t • u, ?_, ?_⟩
    · funext i
      rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
        map_mul, hz]
      rfl
    · have ht : y.U.red t = 0 := RingHom.mem_ker.mp (y.U.kernel.symm ▸
        (Ideal.mem_span_singleton_self t))
      have he : y.U.red ∘ (t • u) = 0 := funext fun i => by
        rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, ht, zero_mul]
        rfl
      rw [he]
      exact D.zero_mem
  · rw [hD]
    rintro x ⟨u, hu, _⟩
    exact ⟨u, hu.symm⟩
  · rw [hflag, show D = (initialPlane y.U.C y.d).comap e.toLinearMap from rfl,
      Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, initialPlane_finrank]

/-- Paper: Complete IV.2.9.2, p. 439. Multiplication of ξ by a unit
does not change D_y. -/
theorem flag_generator (y : ShimuraPoint ℓ n) (z : y.U.Z.Kˣ)
    (u : y.U.Z.Rˣ) (h : z.val = algebraMap _ _ u.val * y.U.Z.uniformizer.val) :
    y.flagAt z = y.flag := by
  let f := algebraMap y.U.Z.R y.U.Z.K
  let r := y.U.red
  let t := y.U.Z.uniformizer
  have hz : z = Units.map f.toMonoidHom u * t := Units.ext h
  have hsmul (a : y.U.Z.R) (v : Fin n → y.U.Z.R) :
      f ∘ (a • v) = f a • (f ∘ v) := funext fun i => map_mul f a (v i)
  have hred (a : y.U.Z.R) (v : Fin n → y.U.Z.R) :
      r ∘ (a • v) = r a • (r ∘ v) := funext fun i => map_mul r a (v i)
  have ha (v : Fin n → y.U.Z.R) :
      z⁻¹.val • (f ∘ (u.val • v)) = t⁻¹.val • (f ∘ v) := by
    rw [hsmul, smul_smul, hz, mul_inv_rev, Units.val_mul, mul_assoc]
    have he : (Units.map f.toMonoidHom u)⁻¹.val * f u.val = 1 :=
      Units.inv_mul (Units.map f.toMonoidHom u)
    rw [he, mul_one]
  have hb (v : Fin n → y.U.Z.R) :
      t⁻¹.val • (f ∘ (u⁻¹.val • v)) = z⁻¹.val • (f ∘ v) := by
    have he := ha (u⁻¹.val • v)
    rw [smul_smul, Units.mul_inv, one_smul] at he
    exact he.symm
  rw [ShimuraPoint.flagAt, ShimuraPoint.flag, ShimuraPoint.flagAt]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨v, rfl, hv⟩
    have hm := Submodule.subset_span (R := y.U.C)
      (s := {w | ∃ v : Fin n → y.U.Z.R, r ∘ v = w ∧
        t⁻¹.val • (f ∘ v) ∈ inverseLegLattice y.chart})
      (show r ∘ (u⁻¹.val • v) ∈ _ from ⟨_, rfl, (hb v).symm ▸ hv⟩)
    have hs := Submodule.smul_mem _ (r u.val) hm
    rwa [hred, smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul] at hs
  · rintro _ ⟨v, rfl, hv⟩
    have hm := Submodule.subset_span (R := y.U.C)
      (s := {w | ∃ v : Fin n → y.U.Z.R, r ∘ v = w ∧
        z⁻¹.val • (f ∘ v) ∈ inverseLegLattice y.chart})
      (show r ∘ (u.val • v) ∈ _ from ⟨_, rfl, (ha v).symm ▸ hv⟩)
    have hs := Submodule.smul_mem _ (r u⁻¹.val) hm
    rwa [hred, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul] at hs

section

private theorem lift_ringHom_to_range {A E C : Type} [CommRing A] [CommRing E] [CommRing C]
    (f : E →+* C) (hf : Function.Injective f) (g : A →+* C)
    (h : Set.range g ⊆ Set.range f) :
    ∃ j : A →+* E, f.comp j = g := by
  classical
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf)
  let g₀ := g.codRestrict f.range (fun a => h ⟨a, rfl⟩)
  use e.symm.toRingHom.comp g₀
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (g₀ a))

private theorem residue_zp (U : ShimuraUntilt ℓ) :
    U.red.comp U.Z.zp = U.rational.comp (algebraMap ℤ_[p] ℚ_[p]) := by
  have h : Set.range (U.red.comp U.Z.zp) ⊆ Set.range U.integral := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨w, hw, _⟩ := U.Z.integral a
    exact ⟨WittVector.fontaineTheta U.Z.O p w, by
      rw [RingHom.comp_apply, ← hw]
      exact (RingHom.congr_fun U.theta w).symm⟩
  obtain ⟨j, hj⟩ := lift_ringHom_to_range U.integral U.faithful _ h
  let κ := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict
    (𝓞_ℂ_[p]).toSubring fun a => by
      rw [RingHom.comp_apply, ValuationSubring.mem_toSubring, PadicComplexInt,
        Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
        ← (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le,
        map_one, ← NNReal.coe_le_one, ← Valuation.norm_def, ← PadicComplex.norm_eq_norm]
      exact (PadicComplex.norm_extends' p (a : ℚ_[p])).trans_le a.norm_le_one
  let i := (U.b.plus.comp ℓ.C.integers.toRingHom).comp κ
  have he : j = i := PadicInt.ringHom_eq_of_isHausdorff _ _
  rw [← hj, he]
  ext a
  exact U.base (κ a)

open Matrix

private theorem extendFlag_map_gl {E C : Type} [Field E] [Field C] (f : E →+* C)
    (V : GL (Fin n) E) (D : Submodule E (Fin n → E)) :
    extendFlag f (D.map (GeneralLinearGroup.toLin V).toLinearEquiv.toLinearMap) =
      (extendFlag f D).map (GeneralLinearGroup.toLin (map f V)).toLinearEquiv.toLinearMap := by
  rw [extendFlag, extendFlag, Submodule.map_span, Submodule.map_coe,
    Set.image_image, Set.image_image]
  congr 2
  funext u
  simp only [LinearEquiv.coe_toLinearMap, gl_toLinearEquiv_apply, mulVec_map_comp]

end

/-- Paper: Complete IV.2.9.2, p. 439. Descent to an intermediate
field is invariant under changes of the ℤₚ-basis of T. -/
theorem flag_basis (y : ShimuraPoint ℓ n) {E : Type} [Field E]
    (f : E →+* y.U.C) (h : Set.range y.U.rational ⊆ Set.range f)
    (g : GL (Fin n) ℤ_[p]) :
    let e := GeneralLinearGroup.toLin (map (y.U.red.comp y.U.Z.zp) g)
    FlagDefinedOver f (y.flag.map e.toLinearEquiv.toLinearMap) ↔
      FlagDefinedOver f y.flag := by
  dsimp only
  obtain ⟨j, hj⟩ := lift_ringHom_to_range f f.injective (y.U.red.comp y.U.Z.zp)
    (by
      rw [residue_zp]
      rintro _ ⟨a, rfl⟩
      exact h ⟨algebraMap ℤ_[p] ℚ_[p] a, rfl⟩)
  let V := map j g
  have hV : map f V = map (y.U.red.comp y.U.Z.zp) g := by
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, hj]
  rw [← hV, flagDefinedOver_iff, flagDefinedOver_iff]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.map (GeneralLinearGroup.toLin V⁻¹).toLinearEquiv.toLinearMap, ?_⟩
    rw [extendFlag_map_gl, hP, ← Submodule.map_comp, map_inv]
    have he : (GeneralLinearGroup.toLin (map f V)⁻¹).toLinearEquiv.toLinearMap.comp
        (GeneralLinearGroup.toLin (map f V)).toLinearEquiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact mulVec_gl_cancel (map f V) x
    rw [he, Submodule.map_id]
  · rintro ⟨P, hP⟩
    exact ⟨_, (extendFlag_map_gl f V P).trans (congrArg (Submodule.map _) hP)⟩

/-- Paper: Complete Theorem IV.2.9.2.1, p. 439. Take the actual
§IV.2.7 Rees pair, choose a Tate basis and base change its lattice.
The point's β identifies that lattice with L_b. Its restriction off
the leg and this identification are the required glued framing. -/
@[expose] def ShimuraPoint.FromIntegral (y : ShimuraPoint ℓ n)
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) : Prop :=
  ∃ (b : HodgeReduction ℓ.k X) (s : HodgeSpecialization b)
    (e : Module.Basis (Fin n) ℤ_[p] (PullbackModule ℓ.k.specialize X.carrier))
    (c : PullbackModule ℓ.P.zp (PullbackModule ℓ.k.specialize X.carrier) ≃ₗ[ℓ.P.K] (Fin n → ℓ.P.K))
    (z : LocalShtukaChart y.Y y.D y.U.Z),
    (∀ i, c (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1) ∧
    y.S.point z = y.S.point y.chart ∧
    inverseLegLattice z = (Submodule.span y.U.Z.R
      ((fun x => y.U.b.punct ∘ ℓ.C.field ∘ c x) '' (s.pair.Ξ : Set _)) : Set (Fin n → y.U.Z.K))

section

open Matrix

local notation "T₀[" k "," X "]" => PullbackModule (DiscFields.specialize k) (Shtuka.carrier X)
local notation "ιₛ[" k "]" => RingHom.comp (AlgHom.toRingHom (DiscFields.step k)) (DiscFields.incl k)
local notation "W[" k "," X "]" => PullbackModule ιₛ[k] T₀[k,X]
local notation "zpE[" k "]" => RingHom.comp (algebraMap ℚ_[p] (DiscFields.E k)) (algebraMap ℤ_[p] ℚ_[p])
local notation "τ[" k "]" => AlgHom.comp (DiscFields.ι k) (DiscFields.step k)
local notation "PB[" l "]" => DeRhamPeriods.B (FirstDivision.P l)
local notation "PK[" l "]" => DeRhamPeriods.K (FirstDivision.P l)
local notation "jP[" l "]" => RingHom.comp (algebraMap PB[l] PK[l])
  (AlgHom.toRingHom (DeRhamPeriods.lift (FirstDivision.P l) (DiscFields.ι (FirstDivision.k l))))

variable {X : Shtuka.{0,0,0,0} M.G ℤ₀ n}

private theorem first_coordinates (ℓ : FirstDivision M p)
    (e : T₀[ℓ.k,X] ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p])) :
    ∃ v : W[ℓ.k,X] ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E),
      ∀ t, v (PullbackModule.tmul _ 1 t) = zpE[ℓ.k] ∘ e t := by
  let : IsScalarTower ℤ_[p] ℓ.k.O T₀[ℓ.k,X] :=
    ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let a := LinearEquiv.ofBijective (Algebra.linearMap ℤ_[p] ℓ.k.O) ℓ.origin
  let u : T₀[ℓ.k,X] ≃ₗ[ℓ.k.O] (Fin n → ℓ.k.O) :=
    (e.trans (LinearEquiv.piCongrRight fun _ => a)).extendScalarsOfSurjective ℓ.origin.2
  refine ⟨(PullbackModule.mapEquiv ιₛ[ℓ.k] u).trans (PullbackModule.piEquiv _ n), fun t => ?_⟩
  rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul]
  funext i
  rw [one_mul]
  have hu : u t i = algebraMap ℤ_[p] ℓ.k.O (e t i) := rfl
  rw [hu, RingHom.comp_apply, ℓ.k.zp_eq]
  exact ℓ.k.step.commutes _

-- At the origin there is only one embedding. Projection to this component
-- gives an equivalence and removes the other factors in the Rees condition.
private theorem first_split {b : HodgeReduction ℓ.k X} (s : HodgeSpecialization b) :
    ∃ q : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]]
        PullbackModule (ℓ.k.factor τ[ℓ.k]) T₀[ℓ.k,X],
      (∀ a t, q (PullbackModule.tmul _ a t) = PullbackModule.tmul _ a t) ∧
      ∀ x, x ∈ s.pair.Ξ ↔ q x ∈ reesLattice b s.lift := by
  let τ₀ := τ[ℓ.k]
  have he (η : ℓ.k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) : η = τ₀ := by
    ext x
    obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp ℓ.unramified).2 x
    rw [η.commutes, τ₀.commutes]
  let q := (LinearMap.proj (R := PK[ℓ]) τ₀).comp s.split.toLinearMap
  have hq : Function.Bijective q := by
    constructor
    · intro x y h
      apply s.split.injective
      funext η
      rw [he η]
      exact h
    · intro x
      classical
      refine ⟨s.split.symm (Pi.single τ₀ x), ?_⟩
      simp only [q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.proj_apply, Pi.single_eq_same]
  refine ⟨LinearEquiv.ofBijective q hq, fun a t => s.split_tmul a t _, fun x => ?_⟩
  rw [s.components]
  exact and_iff_left fun η h => (h (he η)).elim

-- As in the proof of specializeHodge, each filtration generator already
-- occurs at its largest allowed index. All its other occurrences are integral multiples.
private theorem first_rees_span {A K E W V I : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [AddCommGroup W] [Module E W] [AddCommGroup V]
    [Module A V] [Module K V] [IsScalarTower A K V]
    (f : E →+* A) (l : W →ₛₗ[(algebraMap A K).comp f] V)
    (t : A) (z : Kˣ) (hz : (z : K) = algebraMap A K t)
    (e : Module.Basis I E W) (lam : I → ℤ) :
    (⨆ a : ℤ, Submodule.span A ((fun x => (↑(z ^ (-a)) : K) • l x) ''
      (Submodule.span E (e '' {i | a ≤ lam i}) : Set W))) =
      Submodule.span A (Set.range fun i => (↑(z ^ (-lam i)) : K) • l (e i)) := by
  let L := Submodule.span A (Set.range fun i => (↑(z ^ (-lam i)) : K) • l (e i))
  have hg (i : I) : (↑(z ^ (-lam i)) : K) • l (e i) ∈ L :=
    Submodule.subset_span (Set.mem_range_self i)
  refine le_antisymm (iSup_le fun a => Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change (↑(z ^ (-a)) : K) • l x ∈ L
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hpos : 0 ≤ lam i - a := sub_nonneg.mpr hi
      have hp : (↑(z ^ (lam i - a)) : K) = algebraMap A K (t ^ (lam i - a).toNat) := by
        nth_rw 1 [← Int.toNat_of_nonneg hpos]
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hz, map_pow]
      have hm : (↑(z ^ (-a)) : K) • l (e i) =
          (↑(z ^ (lam i - a)) : K) • ((↑(z ^ (-lam i)) : K) • l (e i)) := by
        rw [smul_smul, ← Units.val_mul, ← _root_.zpow_add]
        congr 3
        omega
      rw [hm, hp, algebraMap_smul]
      exact L.smul_mem _ (hg i)
    | zero => rw [map_zero, smul_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact L.add_mem hx hy
    | smul s x _ hx =>
      rw [l.map_smulₛₗ, RingHom.comp_apply, smul_comm, algebraMap_smul]
      exact L.smul_mem _ hx
  · rintro _ ⟨i, rfl⟩
    exact le_iSup (fun a : ℤ => Submodule.span A
      ((fun x => (↑(z ^ (-a)) : K) • l x) '' (Submodule.span E (e '' {j | a ≤ lam j}) : Set W)))
      (lam i) (Submodule.subset_span ⟨e i, Submodule.subset_span ⟨i, show lam i ≤ lam i from le_rfl, rfl⟩, rfl⟩)

private theorem first_generators {b : HodgeReduction ℓ.k X} (s : HodgeSpecialization b)
    (w : Module.Basis (Fin n) ℓ.k.E W[ℓ.k,X])
    (hw : ∀ a : ℤ, b.fil a = Submodule.span ℓ.k.E (w '' {i | a ≤ hodgeType X ℓ.hw 0 i}))
    (c : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]] (Fin n → PK[ℓ]))
    (v : W[ℓ.k,X] ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E))
    (hc : ∀ t, c (PullbackModule.tmul _ 1 t) = jP[ℓ] ∘ v (PullbackModule.tmul _ 1 t))
    (u : PK[ℓ]ˣ) (hu : u.val = algebraMap PB[ℓ] PK[ℓ] (ℓ.P.inc ℓ.P.ξ)) :
    ∃ r : Fin n → PullbackModule ℓ.P.zp T₀[ℓ.k,X],
      s.pair.Ξ = Submodule.span PB[ℓ] (Set.range r) ∧
      ∀ i, c (r i) = (u ^ (-hodgeType X ℓ.hw 0 i)).val • (jP[ℓ] ∘ v (w i)) := by
  obtain ⟨q, hq, hm⟩ := first_split s
  have he (x : W[ℓ.k,X]) : c (q.symm (s.lift x)) = jP[ℓ] ∘ v x := by
    induction x using PullbackModule.inductionOn with
    | tmul a t =>
      rw [s.lift_tmul, ← hq]
      have ht (d : PK[ℓ]) : PullbackModule.tmul ℓ.P.zp d t =
          d • PullbackModule.tmul ℓ.P.zp 1 t := by rw [PullbackModule.smul_tmul, mul_one]
      have ht' : PullbackModule.tmul ιₛ[ℓ.k] a t =
          a • PullbackModule.tmul ιₛ[ℓ.k] 1 t := by rw [PullbackModule.smul_tmul, mul_one]
      rw [LinearEquiv.symm_apply_apply, ht, map_smul, hc, ht', map_smul]
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
      exact funext fun i => (map_add jP[ℓ] (v x i) (v y i)).symm
  let r := fun i => (u ^ (-hodgeType X ℓ.hw 0 i)).val • s.lift (w i)
  refine ⟨q.symm ∘ r, ?_, fun i => by
    rw [Function.comp_apply]
    dsimp only [r]
    rw [map_smul, map_smul, he]⟩
  have hr : reesLattice b s.lift = Submodule.span PB[ℓ] (Set.range r) := by
    simp only [reesLattice, hw, ← hu, ← Units.val_zpow_eq_zpow_val]
    exact first_rees_span _ s.lift _ u hu w _
  have hmap : s.pair.Ξ = (reesLattice b s.lift).map (q.symm.restrictScalars PB[ℓ]).toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact hm x
  rw [hmap, hr, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem integral_coordinates {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
    (x : Fin n → K) :
    x ∈ Submodule.span O (Set.range fun i : Fin n => Pi.single i (1 : K)) ↔
      ∀ i, x i ∈ Set.range (algebraMap O K) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      by_cases h : i = j
      · subst i
        exact ⟨1, by simp only [Pi.single_eq_same, map_one]⟩
      · exact ⟨0, by simp only [Pi.single_eq_of_ne h, map_zero]⟩
    | zero => exact fun _ => ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by rw [map_add, ha, hb, Pi.add_apply]⟩
    | smul a x _ hx =>
      intro i
      obtain ⟨b, hb⟩ := hx i
      exact ⟨a * b, by rw [map_mul, hb, Pi.smul_apply, Algebra.smul_def]⟩
  · intro hx
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := hx i
    rw [← ha, ← mul_one (algebraMap O K a), ← smul_eq_mul, algebraMap_smul, Pi.single_smul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

private theorem image_basis_test {B L O K H : Type} [CommRing B] [CommRing L] [Algebra B L]
    [CommRing O] [CommRing K] [Algebra O K] [AddCommGroup H] [Module B H] [Module L H]
    [IsScalarTower B L H] (r : Fin n → H) (c : H ≃ₗ[L] (Fin n → L))
    (f : L →+* K) (g : B →+* O) (hs : f.comp (algebraMap B L) = (algebraMap O K).comp g)
    (A : GL (Fin n) K) (ha : ∀ i, A.val *ᵥ (f ∘ c (r i)) = Pi.single i 1) (x : Fin n → K) :
    x ∈ Submodule.span O ((fun y => f ∘ c y) '' (Submodule.span B (Set.range r) : Set H)) ↔
      ∀ i, (A.val *ᵥ x) i ∈ Set.range (algebraMap O K) := by
  let u : H →ₛₗ[g] (Fin n → K) := {
    toFun := fun y => f ∘ c y
    map_add' := fun y z => by funext i; simp only [map_add, Function.comp_apply, Pi.add_apply]
    map_smul' := fun b y => by
      funext i
      simp only [Function.comp_apply, ← algebraMap_smul L b y, map_smul, Pi.smul_apply,
        smul_eq_mul, map_mul]
      rw [Algebra.smul_def]
      exact congrArg (· * f (c y i)) (RingHom.congr_fun hs b) }
  have hspan : Submodule.span O (u '' (Submodule.span B (Set.range r) : Set H)) =
      Submodule.span O (u '' Set.range r) :=
    le_antisymm (Submodule.span_le.mpr (Submodule.image_span_subset_span u _))
      (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  let e := (GeneralLinearGroup.toLin A).toLinearEquiv.restrictScalars O
  have he : e.toLinearMap ∘ u ∘ r = fun i => Pi.single i 1 := funext ha
  rw [← integral_coordinates (O := O), ← he, Set.range_comp, Set.range_comp, Submodule.span_image,
    ← hspan, Submodule.mem_map_equiv]
  exact (congrArg (fun y => y ∈ Submodule.span O (u '' (Submodule.span B (Set.range r) : Set H)))
    (e.symm_apply_apply x)).symm.to_iff

private theorem diagonal_column {E K : Type} [Field E] [CommRing K]
    (f : E →+* K) (V : GL (Fin n) E) (z : Kˣ) (a : Fin n → ℤ)
    (i : Fin n) (x : Fin n → E) (hx : V.val *ᵥ x = Pi.single i 1) :
    (legDiagonal z a).val *ᵥ ((map f V).val *ᵥ ((z ^ (-a i)).val • (f ∘ x))) =
      Pi.single i 1 := by
  rw [mulVec_smul, mulVec_map_comp, hx]
  have hsingle : f ∘ Pi.single i (1 : E) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hsingle]
  funext k
  by_cases hk : k = i
  · subst k
    simp only [legDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one, _root_.zpow_neg, Units.mul_inv]
  · simp only [legDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero]

-- In coordinates adapted to the jumps, the extended Rees lattice is the
-- inverse image of the integral lattice by the diagonal comparison.
private theorem first_diagonal_test (U : ShimuraUntilt ℓ)
    {b : HodgeReduction ℓ.k X} (s : HodgeSpecialization b)
    (w : Module.Basis (Fin n) ℓ.k.E W[ℓ.k,X])
    (hw : ∀ a : ℤ, b.fil a = Submodule.span ℓ.k.E (w '' {i | a ≤ hodgeType X ℓ.hw 0 i}))
    (c : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]] (Fin n → PK[ℓ]))
    (v : W[ℓ.k,X] ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E))
    (hc : ∀ t, c (PullbackModule.tmul _ 1 t) = jP[ℓ] ∘ v (PullbackModule.tmul _ 1 t))
    (V : GL (Fin n) ℓ.k.E) (hV : ∀ x, V.val *ᵥ v x = w.equivFun x) :
    ∃ (z : U.Z.Kˣ) (a : U.Z.Rˣ) (W : GL (Fin n) U.Z.R),
      z.val = algebraMap _ _ a.val * U.Z.uniformizer.val ∧
      map U.red W = map U.cyclotomic V ∧
      ∀ x, x ∈ Submodule.span U.Z.R
        ((fun y => U.b.punct ∘ ℓ.C.field ∘ c y) '' (s.pair.Ξ : Set _)) ↔
        ∀ i, (z ^ hodgeType X ℓ.hw 0 i).val *
          ((map (algebraMap U.Z.R U.Z.K) W).val *ᵥ x) i ∈ Set.range (algebraMap U.Z.R U.Z.K) := by
  let f := U.b.punct.comp ℓ.C.field.toRingHom
  let g := U.b.dR.comp ℓ.C.plus.toRingHom
  let j := (ℓ.P.lift ℓ.k.ι).toRingHom
  let m := algebraMap U.Z.R U.Z.K
  have hs : f.comp (algebraMap PB[ℓ] PK[ℓ]) = m.comp g := by
    dsimp only [f, g, m]
    rw [RingHom.comp_assoc, ℓ.C.square, ← RingHom.comp_assoc, U.b.square]
    rfl
  let u := (IsLocalization.Away.algebraMap_isUnit (S := PK[ℓ]) (ℓ.P.inc ℓ.P.ξ)).unit
  let z := Units.map f.toMonoidHom u
  let W := map (g.comp j) V
  obtain ⟨a, ha⟩ := U.parameter.symm
  refine ⟨z, a, W, ?_, ?_, ?_⟩
  · have h : g (ℓ.P.inc ℓ.P.ξ) = a.val * U.Z.inc U.Z.ξ := ha.symm.trans (mul_comm _ _)
    exact (RingHom.congr_fun hs (ℓ.P.inc ℓ.P.ξ)).trans
      ((congrArg m h).trans (map_mul _ _ _))
  · have h : U.red.comp (g.comp j) = U.cyclotomic := by
      apply RingHom.ext
      intro x
      exact (RingHom.congr_fun U.square (j x)).trans
        (congrArg U.embed (DFunLike.congr_fun (ℓ.P.res_lift ℓ.k.ι) x))
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, h]
  · obtain ⟨r, hr, hcr⟩ := first_generators s w hw c v hc u (IsUnit.unit_spec _)
    rw [hr]
    let A := legDiagonal z (hodgeType X ℓ.hw 0) * map m W
    have hA (i) : A.val *ᵥ (f ∘ c (r i)) = Pi.single i 1 := by
      have hw' : V.val *ᵥ v (w i) = Pi.single i 1 := by
        rw [hV]
        funext k
        exact (w.equivFun_self i k).trans (by simp only [Pi.single_apply, eq_comm])
      have he : map m W = map (f.comp jP[ℓ]) V := by
        have h : m.comp (g.comp j) = f.comp jP[ℓ] :=
          congrArg (fun h : PB[ℓ] →+* U.Z.K => h.comp j) hs.symm
        exact congrArg (fun h => GeneralLinearGroup.map h V) h
      have hf : f ∘ c (r i) = (z ^ (-hodgeType X ℓ.hw 0 i)).val •
          ((f.comp jP[ℓ]) ∘ v (w i)) := by
        rw [hcr, ← map_zpow]
        exact funext fun k => map_mul f _ _
      rw [GeneralLinearGroup.coe_mul, ← mulVec_mulVec, he, hf]
      exact diagonal_column _ V z _ i _ hw'
    intro x
    simpa only [A, GeneralLinearGroup.coe_mul, ← mulVec_mulVec, legDiagonal, mulVec_diagonal]
      using! image_basis_test r c f g hs A hA x

private theorem positive_exponent {O K F : Type} [CommRing O] [CommRing K] [Field F]
    (f : O →+* K) (hf : Function.Injective f) (r : O →+* F) (t : O) (ht : r t = 0)
    (z : Kˣ) (hz : z.val = f t) (m : ℤ) (h : (z ^ m).val ∈ Set.range f) : 0 ≤ m := by
  by_contra! hneg
  obtain ⟨a, ha⟩ := h
  have he : f (a * t ^ (-m).toNat) = f 1 := by
    rw [map_mul, map_pow, ← hz, ha, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -m), _root_.zpow_neg, Units.mul_inv, map_one]
  have hc := congrArg r (hf he)
  rw [map_mul, map_pow, ht, zero_pow (by omega : (-m).toNat ≠ 0), mul_zero, map_one] at hc
  exact zero_ne_one hc

private theorem ordered_binary (a : Fin n → ℤ) (ha : Antitone a)
    (hb : ∀ i, 0 ≤ a i ∧ a i ≤ 1) : ∃ d : Fin (n+1), a = shimuraMu n d := by
  classical
  let P (m : ℕ) := ∀ i : Fin n, m ≤ i.val → a i = 0
  have hex : ∃ m, P m := ⟨n, fun i hi => (not_le.mpr i.isLt hi).elim⟩
  let d : Fin (n+1) := ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex
    (show P n from fun i hi => (not_le.mpr i.isLt hi).elim))⟩
  refine ⟨d, funext fun i => ?_⟩
  rw [shimuraMu_def]
  split_ifs with hi
  · by_contra hn
    have h := hb i
    have hp : P i.val := fun j hij => by
      have h₁ := ha (show i ≤ j from hij)
      have h₂ := hb j
      omega
    exact (not_le.mpr hi) (Nat.find_min' hex hp)
  · exact Nat.find_spec hex i (le_of_not_gt hi)

-- Test each coordinate axis and its scaled inverse separately. The two
-- inclusions force both aᵢ and 1 − aᵢ to be nonnegative.
private theorem diagonal_bounds {O K F : Type} [CommRing O] [CommRing K] [Field F]
    (f : O →+* K) (hf : Function.Injective f) (r : O →+* F) (t : O) (ht : r t = 0)
    (z : Kˣ) (hz : z.val = f t) (a : Fin n → ℤ) (ha : Antitone a)
    (L : Set (Fin n → K)) (V : GL (Fin n) O)
    (hL : ∀ x, x ∈ L ↔ ∀ i, (z ^ a i).val * ((map f V).val *ᵥ x) i ∈ Set.range f)
    (lo : ∀ x, (∀ i, x i ∈ Set.range f) → x ∈ L)
    (hi : ∀ x ∈ L, ∀ i, (z.val • x) i ∈ Set.range f) :
    ∃ d : Fin (n+1), a = shimuraMu n d := by
  apply ordered_binary a ha
  intro i
  have surj (x : Fin n → K) : ∃ y, (map f V).val *ᵥ y = x :=
    (GeneralLinearGroup.toLin (map f V)).toLinearEquiv.surjective x
  constructor
  · obtain ⟨x, hx⟩ := surj (fun _ => 1)
    have h := lo x ((mulVec_integral f V x).mp (by rw [hx]; exact fun _ => ⟨1, map_one f⟩))
    have h' := (hL x).mp h i
    rw [hx, mul_one] at h'
    exact positive_exponent f hf r t ht z hz _ h'
  · obtain ⟨x, hx⟩ := surj (fun j => (z ^ a j)⁻¹.val)
    have h : x ∈ L := (hL x).mpr fun j => by
      rw [hx, Units.mul_inv]
      exact ⟨1, map_one f⟩
    have h' := (mulVec_integral f V _).mpr (hi x h) i
    rw [mulVec_smul, hx, Pi.smul_apply, smul_eq_mul] at h'
    have he : (z ^ (1 - a i)).val ∈ Set.range f := by
      rw [_root_.zpow_sub, zpow_one, Units.val_mul]
      exact h'
    exact sub_nonneg.mp (positive_exponent f hf r t ht z hz _ he)

private theorem diagonal_flag (y : ShimuraPoint ℓ n) (a : Fin n → ℤ) (ha : Antitone a)
    (z : y.U.Z.Kˣ) (u : y.U.Z.Rˣ)
    (hz : z.val = algebraMap _ _ u.val * y.U.Z.uniformizer.val)
    (V : GL (Fin n) y.U.Z.R)
    (hL : ∀ x, x ∈ inverseLegLattice y.chart ↔ ∀ i, (z ^ a i).val *
        ((map (algebraMap y.U.Z.R y.U.Z.K) V).val *ᵥ x) i ∈ Set.range (algebraMap y.U.Z.R y.U.Z.K)) :
    a = shimuraMu n y.d ∧ y.flag = (initialPlane y.U.C y.d).comap
      (GeneralLinearGroup.toLin (map y.U.red V)).toLinearEquiv.toLinearMap := by
  let Z := y.U.Z
  let f := algebraMap Z.R Z.K
  let t := u.val * Z.inc Z.ξ
  let : IsDomain Z.R := y.U.domain
  let : IsFractionRing Z.R Z.K := y.U.fraction
  have hf : Function.Injective f := IsFractionRing.injective Z.R Z.K
  have ht : z.val = f t := hz.trans (map_mul f _ _).symm
  have hk : RingHom.ker y.U.red = Ideal.span {t} := by
    rw [y.U.kernel, Ideal.span_singleton_eq_span_singleton]
    exact ⟨u, mul_comm _ _⟩
  have hr := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self t :
    t ∈ RingHom.ker y.U.red)
  obtain ⟨lo, hi, hd, _⟩ := arithmetic_line y
  obtain ⟨d, rfl⟩ := diagonal_bounds f hf y.U.red t hr z ht a ha _ V hL
    (fun x hx => by
      choose w hw using hx
      exact lo ⟨w, funext hw⟩)
    (fun x hx i => by
      obtain ⟨w, hw⟩ := hi x hx
      rw [hz, mul_smul, ← hw]
      exact ⟨u.val * w i, map_mul f _ _⟩)
  let e := (GeneralLinearGroup.toLin (map y.U.red V)).toLinearEquiv
  have he : inverseLegLattice y.chart =
      flagLattice y.U.red z ((initialPlane y.U.C d).comap e.toLinearMap) := by
    ext x
    rw [hL]
    simpa only [shimuraMu_def, apply_ite, zpow_one, zpow_zero, Units.val_one]
      using diagonal_integral y.U.red t z hf ht hk d V x
  have hflag : y.flag = (initialPlane y.U.C d).comap e.toLinearMap := by
    rw [← flag_generator y z u hz, ShimuraPoint.flagAt, he]
    exact flagLattice_recovers_flag f y.U.red hf y.U.onto z _
  rw [hflag, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    initialPlane_finrank] at hd
  obtain rfl : d = y.d := Fin.ext hd
  exact ⟨rfl, hflag⟩

private theorem same_specialization {b b' : HodgeReduction ℓ.k X}
    (s : HodgeSpecialization b) (s' : HodgeSpecialization b') : s.pair.Ξ = s'.pair.Ξ := by
  obtain ⟨f, ⟨hf, h⟩, _⟩ := specializeHodge_natural (ShtukaEquiv.refl X) s s'
  have he (t : T₀[ℓ.k,X]) : PullbackModule.mapEquiv ℓ.k.specialize
      (ShtukaEquiv.refl X).toLinearEquiv t = t := by
    induction t using PullbackModule.inductionOn with
    | tmul => rw [PullbackModule.mapEquiv_tmul]; rfl
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  have hid (x) : f x = x := by
    induction x using PullbackModule.inductionOn with
    | tmul => rw [hf, he]
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  ext x
  exact (h x).trans (by rw [hid])

private theorem tate_coords (e : Module.Basis (Fin n) ℤ_[p] T₀[ℓ.k,X])
    (c : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]] (Fin n → PK[ℓ]))
    (hc : ∀ i, c (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1)
    (t : T₀[ℓ.k,X]) : c (PullbackModule.tmul _ 1 t) = ℓ.P.zp ∘ e.equivFun t := by
  let v := PullbackModule.toBase ℓ.P.zp T₀[ℓ.k,X]
  rw [← PullbackModule.toBase_apply]
  conv_lhs => rw [← e.sum_equivFun t, map_sum, map_sum]
  have h (i) : c (v (e.equivFun t i • e i)) =
      Pi.single i (ℓ.P.zp (e.equivFun t i)) := by
    rw [LinearMap.map_smulₛₗ, map_smul, PullbackModule.toBase_apply, hc, ← Pi.single_smul',
      smul_eq_mul, mul_one]
  exact (Finset.sum_congr rfl fun i _ => h i).trans (Finset.univ_sum_single _)

-- Absorb the integral change of chart from the orbit condition into
-- both the Tate coordinates and their scalar extension to the period field.
private theorem representative_coords (y : ShimuraPoint ℓ n)
    (z : LocalShtukaChart y.Y y.D y.U.Z) (hz : y.S.point z = y.S.point y.chart)
    (e : T₀[ℓ.k,X] ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
    (c : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]] (Fin n → PK[ℓ]))
    (hc : ∀ t, c (PullbackModule.tmul _ 1 t) = ℓ.P.zp ∘ e t)
    (L : Submodule PB[ℓ] (PullbackModule ℓ.P.zp T₀[ℓ.k,X]))
    (hL : inverseLegLattice z = (Submodule.span y.U.Z.R
      ((fun x => y.U.b.punct ∘ ℓ.C.field ∘ c x) '' (L : Set _)) : Set (Fin n → y.U.Z.K))) :
    ∃ (e' : T₀[ℓ.k,X] ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
      (c' : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[PK[ℓ]] (Fin n → PK[ℓ])),
      (∀ t, c' (PullbackModule.tmul _ 1 t) = ℓ.P.zp ∘ e' t) ∧
      inverseLegLattice y.chart = (Submodule.span y.U.Z.R
        ((fun x => y.U.b.punct ∘ ℓ.C.field ∘ c' x) '' (L : Set _)) : Set (Fin n → y.U.Z.K)) := by
  let Z := y.U.Z
  obtain ⟨k, hk⟩ := (y.S.orbit z y.chart).mp hz Z y.U.geom (𝟙 Z)
  rw [y.Y.pull_id, RingHom.comp_id] at hk
  let f := y.U.b.punct.comp ℓ.C.field.toRingHom
  let a := map ℓ.P.zp k.val
  let B := map f a
  have hb : map (y.Y.expand Z) z.β = map (y.Y.expand Z) y.chart.β * B := by
    have hh : f.comp ℓ.P.zp = (algebraMap Z.R Z.K).comp Z.zp := by
      dsimp only [f]
      rw [RingHom.comp_assoc, ℓ.C.zp, ← RingHom.comp_assoc, y.U.b.square,
        RingHom.comp_assoc, y.U.b.integral]
    rw [hk, ← hh]
    rfl
  let E := (GeneralLinearGroup.toLin B).toLinearEquiv
  refine ⟨e.trans (GeneralLinearGroup.toLin k.val).toLinearEquiv,
    c.trans (GeneralLinearGroup.toLin a).toLinearEquiv, fun t => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hc, LinearEquiv.trans_apply, gl_toLinearEquiv_apply,
      gl_toLinearEquiv_apply, mulVec_map_comp]
  · have him : (fun x => y.U.b.punct ∘ ℓ.C.field ∘
        (c.trans (GeneralLinearGroup.toLin a).toLinearEquiv) x) =
        (E.restrictScalars Z.R).toLinearMap ∘ (fun x => y.U.b.punct ∘ ℓ.C.field ∘ c x) := by
      funext x
      exact (mulVec_map_comp f a (c x)).symm
    rw [him, Set.image_comp, Submodule.span_image]
    ext x
    rw [SetLike.mem_coe, Submodule.mem_map_equiv]
    have he : E.symm x ∈ inverseLegLattice z ↔ x ∈ inverseLegLattice y.chart := by
      rw [inverseLegLattice, inverseLegLattice, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hb,
        gl_toLinearEquiv_apply, gl_toLinearEquiv_apply, GeneralLinearGroup.coe_mul, ← mulVec_mulVec,
        show B.val *ᵥ E.symm x = x from E.apply_symm_apply x]
    rw [hL] at he
    exact he.symm

private theorem adapted_matrix {E H : Type} [Field E] [AddCommGroup H] [Module E H]
    (w : Module.Basis (Fin n) E H) (v : H ≃ₗ[E] (Fin n → E)) :
    ∃ V : GL (Fin n) E, ∀ x, V.val *ᵥ v x = w.equivFun x := by
  let V := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (v.symm.trans w.equivFun))
  refine ⟨V, fun x => ?_⟩
  rw [← gl_toLinearEquiv_apply]
  dsimp only [V]
  rw [MulEquiv.apply_symm_apply]
  exact congrArg w.equivFun (v.symm_apply_apply x)

private theorem compatible_lift (ℓ : FirstDivision M p) (x : Fin n → ℤ_[p]) :
    ℓ.P.zp ∘ x = jP[ℓ] ∘ zpE[ℓ.k] ∘ x := by
  funext i
  exact congrArg (algebraMap ℓ.P.B ℓ.P.K)
    ((ℓ.P.inc_zp _).trans ((ℓ.P.lift ℓ.k.ι).commutes _).symm)

private theorem adapted_flag {E C H : Type} [Field E] [Field C] [AddCommGroup H] [Module E H]
    (f : E →+* C) (w : Module.Basis (Fin n) E H) (v : H ≃ₗ[E] (Fin n → E))
    (d : Fin (n+1)) (V : GL (Fin n) E) (hV : ∀ x, V.val *ᵥ v x = w.equivFun x) :
    (initialPlane C d).comap (GeneralLinearGroup.toLin (map f V)).toLinearEquiv.toLinearMap =
      extendFlag f ((Submodule.span E (w '' {i | (1 : ℤ) ≤ shimuraMu n d i})).map v.toLinearMap) := by
  let D := (Submodule.span E (w '' {i | (1 : ℤ) ≤ shimuraMu n d i})).map v.toLinearMap
  have he : D.map (GeneralLinearGroup.toLin V).toLinearEquiv.toLinearMap = initialPlane E d := by
    ext x
    obtain ⟨t, rfl⟩ := ((v.trans (GeneralLinearGroup.toLin V).toLinearEquiv).surjective x)
    rw [LinearEquiv.trans_apply, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, w.mem_span_image,
      Finsupp.support_subset_iff, gl_toLinearEquiv_apply, hV, initialPlane_mem,
      Module.Basis.equivFun_apply]
    apply forall_congr'
    intro i
    by_cases h : i.val < d.val <;> simp [shimuraMu_def, h]
  have hp : extendFlag f (initialPlane E d) = initialPlane C d := by
    apply le_antisymm
    · rw [extendFlag]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact (initialPlane_mem d _).mpr fun i hi =>
        (congrArg f ((initialPlane_mem d x).mp hx i hi)).trans (map_zero f)
    · rw [initialPlane]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨_, Submodule.subset_span (Set.mem_range_self i), ?_⟩
      funext j
      simp [Pi.single_apply]
  have h := extendFlag_map_gl f V D
  rw [he, hp] at h
  ext x
  rw [Submodule.mem_comap, h, LinearEquiv.coe_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

end

/-- Paper: Complete proof of IV.2.9.2.1, p. 439. Necessity in the
basis of T corresponding to the chart. The cyclotomic subspace is
the actual first filtration step of the comparison, extended to C. -/
theorem integral_flag_filtration (y : ShimuraPoint ℓ n)
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) (h : y.FromIntegral X) (b : HodgeReduction ℓ.k X) :
    let T := PullbackModule ℓ.k.specialize X.carrier
    let f := ℓ.k.step.toRingHom.comp ℓ.k.incl
    hodgeType X ℓ.hw 0 = y.D.μ ∧
    ∃ (e : T ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]))
      (v : PullbackModule f T ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E)),
      (∀ t, v (PullbackModule.tmul _ 1 t) =
        algebraMap ℚ_[p] ℓ.k.E ∘ algebraMap ℤ_[p] ℚ_[p] ∘ e t) ∧
      y.flag = extendFlag y.U.cyclotomic ((b.fil 1).map v.toLinearMap) := by
  obtain ⟨b₀, s₀, e₀, c₀, y₀, hc₀, hy, hL⟩ := h
  obtain ⟨s⟩ := specializeHodge b
  rw [same_specialization s₀ s] at hL
  obtain ⟨e, c, hc, hL'⟩ := representative_coords y y₀ hy e₀.equivFun c₀
    (tate_coords e₀ c₀ hc₀) s.pair.Ξ hL
  obtain ⟨v, hv⟩ := first_coordinates (X := X) ℓ e
  obtain ⟨w, hw⟩ := hodge_jumps b
  obtain ⟨V, hV⟩ := adapted_matrix w v
  have hcv (t) : c (PullbackModule.tmul _ 1 t) =
      ((algebraMap ℓ.P.B ℓ.P.K).comp (ℓ.P.lift ℓ.k.ι).toRingHom) ∘
        v (PullbackModule.tmul _ 1 t) := by
    rw [hc, hv]
    exact compatible_lift ℓ _
  obtain ⟨z, a, W, hz, hW, htest⟩ := first_diagonal_test y.U s w hw c v hcv V hV
  obtain ⟨ht, hf⟩ := diagonal_flag y _ (hodgeType_spec X ℓ.hw 0).1 z a hz W
    (by rw [hL']; exact htest)
  refine ⟨ht.trans y.bound.symm, e, v, hv, ?_⟩
  rw [hf, hW, hw, ht]
  exact adapted_flag _ w v _ V hV

local notation "punct[" l "]" => PuncturedDivisionDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 1
local notation "x₁[" l "]" => PunctureIndex.mk (FirstDivision.v l) (FirstDivision.v l)
  (FirstDivision.hw l) 0

/-- Paper: Complete (IV.2.9.2.2), p. 439. Left multiplication by
diag(t I_d, I_{n-d}) scales the first d rows of the lift. -/
def arithmeticMatrix (ℓ : FirstDivision M p) (d : Fin (n+1)) (V : GL (Fin n) disc[ℓ]) :
    Matrix (Fin n) (Fin n) disc[ℓ] :=
  Matrix.diagonal (fun i : Fin n => if i.val < d.val then t[ℓ] else 1) * V.val

/-- Paper: Complete (IV.2.9.2.2), p. 439. The integral first comparison. -/
theorem arithmeticMatrix_def (ℓ : FirstDivision M p) (d : Fin (n+1)) (V : GL (Fin n) disc[ℓ]) :
    arithmeticMatrix ℓ d V =
      Matrix.diagonal (fun i : Fin n => if i.val < d.val then t[ℓ] else 1) * V.val := by rfl

/-- Paper: Complete proof of IV.2.9.2.1, p. 439. A lift with the
prescribed kernel. Both V and its lift are invertible. -/
@[expose] def ArithmeticLift (ℓ : FirstDivision M p) (d : Fin (n+1))
    (D₀ : Submodule ℓ.k.E (Fin n → ℓ.k.E)) (V : GL (Fin n) disc[ℓ]) : Prop :=
  let v := map ℓ.k.red V
  let A := arithmeticMatrix ℓ d V
  D₀.map (GeneralLinearGroup.toLin v).toLinearEquiv.toLinearMap =
    Submodule.span ℓ.k.E (Set.range fun i : Fin d.val =>
      Pi.single (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩ : Fin n) 1) ∧
  IsUnit (A.map (algebraMap disc[ℓ] punct[ℓ])).det ∧
  LinearMap.ker (Matrix.toLin' (A.map ℓ.k.red)) = D₀

section

open Matrix

private theorem move_to_initialPlane {F : Type} [Field F] (D : Submodule F (Fin n → F))
    (d : Fin (n+1)) (hd : Module.finrank F D = d.val) :
    ∃ V : GL (Fin n) F,
      D.map (GeneralLinearGroup.toLin V).toLinearEquiv.toLinearMap = initialPlane F d := by
  let e := LinearEquiv.ofFinrankEq D (initialPlane F d) (hd.trans (initialPlane_finrank F d).symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let V := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  have hV : (GeneralLinearGroup.toLin V).toLinearEquiv = g := by
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨V, ?_⟩
  rw [hV]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hg ⟨u, hu⟩ ▸ (e ⟨u, hu⟩).prop
  · intro hx
    let u := e.symm ⟨x, hx⟩
    exact ⟨u, u.prop, (hg u).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))⟩

private theorem gl_lift {O F : Type} [CommRing O] [IsLocalRing O] [Field F]
    (f : O →+* F) (hf : Function.Surjective f) (W : GL (Fin n) F) :
    ∃ V : GL (Fin n) O, map f V = W := by
  classical
  choose A hA using fun i j => hf (W.val i j)
  have hmap : Matrix.map (A : Matrix (Fin n) (Fin n) O) f = W.val := Matrix.ext hA
  let : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hu : IsUnit (Matrix.det (A : Matrix (Fin n) (Fin n) O)) := by
    apply isUnit_of_map_unit f
    have hdet : f (Matrix.det A) = W.val.det :=
      (RingHom.map_det f (A : Matrix (Fin n) (Fin n) O)).trans (congrArg Matrix.det hmap)
    exact hdet.symm ▸ (GeneralLinearGroup.det W).isUnit
  exact ⟨GeneralLinearGroup.mk'' A hu, Units.ext hmap⟩

end

/-- Paper: Complete proof of IV.2.9.2.1, p. 439. Any d-plane over
the residue field can be moved to the coordinate plane and lifted. -/
theorem arithmetic_lift (ℓ : FirstDivision M p) (d : Fin (n+1))
    (D₀ : Submodule ℓ.k.E (Fin n → ℓ.k.E)) (hd : Module.finrank ℓ.k.E D₀ = d.val) :
    ∃ V, ArithmeticLift ℓ d D₀ V := by
  classical
  let : IsDomain disc[ℓ] := divisionDisc_isDomain M.G ℓ.leg.tower.hw 1
  let : IsDiscreteValuationRing disc[ℓ] := divisionDisc_isDiscreteValuationRing M.G ℓ.leg.tower.hw 1
  obtain ⟨W, hW⟩ := move_to_initialPlane D₀ d hd
  obtain ⟨V, hV⟩ := gl_lift ℓ.k.red ℓ.k.red.surjective W
  have h₀ : ℓ.k.red t[ℓ] = 0 := RingHom.mem_ker.mp
    (ℓ.k.kernel.symm ▸ Ideal.mem_span_singleton_self _)
  refine ⟨V, ?_⟩
  have h₁ : D₀.map (GeneralLinearGroup.toLin (map ℓ.k.red V)).toLinearEquiv.toLinearMap =
      initialPlane ℓ.k.E d := hV.symm ▸ hW
  refine ⟨h₁, ?_, ?_⟩
  · let i := algebraMap disc[ℓ] punct[ℓ]
    have ht : IsUnit (i t[ℓ]) := IsLocalization.Away.algebraMap_isUnit _
    rw [arithmeticMatrix_def, Matrix.map_mul, Matrix.det_mul, Matrix.diagonal_map (map_zero i),
      Matrix.det_diagonal]
    refine ((IsUnit.prod_univ_iff).mpr fun j => ?_).mul (GeneralLinearGroup.det (map i V)).isUnit
    split_ifs <;> simp only [map_one, isUnit_one, ht]
  · ext x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, arithmeticMatrix_def,
      Matrix.map_mul, Matrix.diagonal_map (map_zero ℓ.k.red), ← Matrix.mulVec_mulVec]
    have htest : (GeneralLinearGroup.toLin (map ℓ.k.red V)).toLinearEquiv x ∈ initialPlane ℓ.k.E d ↔
        x ∈ D₀ := by
      rw [← h₁, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    have he : (map ℓ.k.red V).val = V.val.map ℓ.k.red := rfl
    rw [← htest, initialPlane_mem, gl_toLinearEquiv_apply, he]
    constructor
    · intro h i hi
      simpa only [Matrix.mulVec_diagonal, ite_eq_right hi, map_one, one_mul, Pi.zero_apply]
        using congrFun h i
    · intro h
      funext i
      by_cases hi : i.val < d.val
      · simp only [Matrix.mulVec_diagonal, ite_eq_left hi, h₀, zero_mul, Pi.zero_apply]
      · simpa only [Matrix.mulVec_diagonal, ite_eq_right hi, map_one, one_mul, Pi.zero_apply]
          using h i hi

section

open Matrix

local notation "T₀[" k "," X "]" => PullbackModule (DiscFields.specialize k) (Shtuka.carrier X)
local notation "ιₛ[" k "]" => RingHom.comp (AlgHom.toRingHom (DiscFields.step k)) (DiscFields.incl k)
local notation "W[" k "," X "]" => PullbackModule ιₛ[k] T₀[k,X]
local notation "p₀[" l "]" => globalToPuncturedDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 0
local notation "p₁[" l "]" => globalToPuncturedDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 1
local notation "φ₀[" l "]" => puncturedDiscFrob (MultiplicativeBase.G M) ℤ₀
  (canonicalLocalGround (MultiplicativeBase.ground M) (FirstDivision.hw l)) 0
local notation "z₁[" l "]" => IsUnit.unit
  (IsLocalization.Away.algebraMap_isUnit (S := punct[l]) t[l])

variable {X : Shtuka.{0,0,0,0} M.G ℤ₀ n}

private def scalarCoords {R S H : Type} [CommRing R] [CommRing S] [AddCommGroup H]
    [Module R H] (f : R →+* S) (u : H ≃ₗ[R] (Fin n → R)) :
    PullbackModule f H ≃ₗ[S] (Fin n → S) :=
  (PullbackModule.mapEquiv f u).trans (PullbackModule.piEquiv f n)

private theorem scalarCoords_tmul {R S H : Type} [CommRing R] [CommRing S] [AddCommGroup H]
    [Module R H] (f : R →+* S) (u : H ≃ₗ[R] (Fin n → R)) (x : H) :
    scalarCoords f u (PullbackModule.tmul _ 1 x) = f ∘ u x := by
  simp only [scalarCoords, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.piEquiv_tmul, one_mul, Function.comp_def]

private theorem single_coords {R S H : Type} [CommRing R] [CommRing S] [AddCommGroup H]
    [Module R H] (f : R →+* S) (u : H ≃ₗ[R] (Fin n → R)) (x : H) (i : Fin n)
    (h : u x = Pi.single i 1) :
    scalarCoords f u (PullbackModule.tmul _ 1 x) = Pi.single i 1 := by
  rw [scalarCoords_tmul, h]
  funext j
  simp [Pi.single_apply]

private theorem basis_single {R H : Type} [CommRing R] [AddCommGroup H] [Module R H]
    (e : Module.Basis (Fin n) R H) (i) : e.equivFun (e i) = Pi.single i 1 := by
  funext j
  exact (e.equivFun_self i j).trans (by simp only [Pi.single_apply, eq_comm])

private theorem origin_coords (ℓ : FirstDivision M p) (e : Module.Basis (Fin n) S₀ X.carrier) :
    ∃ u : T₀[ℓ.k,X] ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]),
      ∀ i, u (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1 := by
  let : IsScalarTower ℤ_[p] ℓ.k.O T₀[ℓ.k,X] :=
    ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let a := LinearEquiv.ofBijective (Algebra.linearMap ℤ_[p] ℓ.k.O) ℓ.origin
  let u := (scalarCoords ℓ.k.specialize e.equivFun).restrictScalars ℤ_[p]
  refine ⟨u.trans (LinearEquiv.piCongrRight fun _ => a.symm), fun i => ?_⟩
  have hu : u (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1 :=
    single_coords _ _ _ _ (basis_single e i)
  rw [LinearEquiv.trans_apply, hu]
  funext j
  apply a.injective
  rw [LinearEquiv.piCongrRight_apply, LinearEquiv.apply_symm_apply]
  have ha (x) : a x = algebraMap ℤ_[p] ℓ.k.O x := rfl
  simp [ha, Pi.single_apply]

-- Check an integral span in a chosen basis, using generators that
-- include every coordinate vector and have integral coordinates.
private theorem span_integral_test {O K H I : Type} [CommRing O] [CommRing K] [Algebra O K]
    [AddCommGroup H] [Module O H] [Module K H] [IsScalarTower O K H]
    (u : H ≃ₗ[K] (Fin n → K)) (g : I → H)
    (hg : ∀ x i, u (g x) i ∈ Set.range (algebraMap O K))
    (h : ∀ i : Fin n, ∃ x, u (g x) = Pi.single i 1) (x : H) :
    x ∈ Submodule.span O (Set.range g) ↔ ∀ i, u x i ∈ Set.range (algebraMap O K) := by
  let e := u.restrictScalars O
  have he : (Submodule.span O (Set.range g)).map e.toLinearMap =
      Submodule.span O (Set.range fun i : Fin n => Pi.single i (1 : K)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨y, rfl⟩
      exact (integral_coordinates (O := O) _).mpr (hg y)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact h i
  rw [← integral_coordinates (O := O), ← he, Submodule.mem_map_equiv]
  exact (congrArg (fun t => t ∈ Submodule.span O (Set.range g)) (e.symm_apply_apply x)).symm.to_iff

private theorem ambient_coordinates (ℓ : FirstDivision M p) (e : Module.Basis (Fin n) S₀ X.carrier)
    (j : ℕ) (x : PullbackModule (globalToPuncturedDisc M.G ℓ.v ℓ.v ℤ₀ j) X.carrier) :
    x ∈ ambientLattice X ℓ.v ℓ.v j ↔ ∀ i,
      scalarCoords (globalToPuncturedDisc M.G ℓ.v ℓ.v ℤ₀ j) e.equivFun x i ∈
        Set.range (algebraMap (DivisionDisc M.G ℓ.v ℓ.v ℤ₀ j)
          (PuncturedDivisionDisc M.G ℓ.v ℓ.v ℤ₀ j)) := by
  rw [ambientLattice]
  refine span_integral_test _ _ (fun m i => ?_) (fun i => ⟨e i, ?_⟩) x
  · rw [PullbackModule.toBase_apply, scalarCoords_tmul]
    exact ⟨globalToDivisionDisc M.G ℓ.v ℓ.v ℤ₀ j (e.equivFun m i), rfl⟩
  · rw [PullbackModule.toBase_apply]
    exact single_coords (globalToPuncturedDisc M.G ℓ.v ℓ.v ℤ₀ j) e.equivFun (e i) i (basis_single e i)

private theorem frob_coordinates (ℓ : FirstDivision M p) (e : Module.Basis (Fin n) S₀ X.carrier)
    (x : PullbackModule φ₀[ℓ] (PullbackModule p₀[ℓ] X.carrier)) :
    x ∈ frobAmbientLattice X ℓ.hw 0 ↔ ∀ i,
      scalarCoords φ₀[ℓ] (scalarCoords p₀[ℓ] e.equivFun) x i ∈
        Set.range (algebraMap disc[ℓ] punct[ℓ]) := by
  let g := fun m : ambientLattice X ℓ.v ℓ.v 0 => PullbackModule.tmul φ₀[ℓ] 1 m.val
  refine span_integral_test (O := disc[ℓ]) (scalarCoords φ₀[ℓ] (scalarCoords p₀[ℓ] e.equivFun))
    g (fun m i => ?_) (fun i => ?_) x
  · dsimp only [g]
    rw [scalarCoords_tmul, Function.comp_apply]
    obtain ⟨a, ha⟩ := (ambient_coordinates ℓ e 0 m.val).mp m.property i
    rw [← ha]
    exact ⟨_, (RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap M.G ℤ₀
      (canonicalLocalGround M.ground ℓ.hw) 0) a).symm⟩
  · have hm : PullbackModule.toBase p₀[ℓ] X.carrier (e i) ∈ ambientLattice X ℓ.v ℓ.v 0 :=
      Submodule.subset_span (Set.mem_range_self (e i))
    rw [PullbackModule.toBase_apply] at hm
    refine ⟨⟨_, hm⟩, ?_⟩
    exact single_coords φ₀[ℓ] (scalarCoords p₀[ℓ] e.equivFun)
      (PullbackModule.tmul p₀[ℓ] 1 (e i)) i (single_coords p₀[ℓ] e.equivFun (e i) i (basis_single e i))

private theorem coordinates_by_columns {K H T : Type} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]
    (e : H ≃ₗ[K] T) (u : H ≃ₗ[K] (Fin n → K)) (v : T ≃ₗ[K] (Fin n → K))
    (A : Matrix (Fin n) (Fin n) K) (g : Fin n → H)
    (hg : ∀ j, u (g j) = Pi.single j 1)
    (he : ∀ j, v (e (g j)) = A.col j) (x : H) :
    v (e x) = A *ᵥ u x := by
  let f := (u.symm.trans (e.trans v)).toLinearMap
  have hf : f = Matrix.toLin' A := by
    apply (Pi.basisFun K (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply, ← hg, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, he, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, hg, Matrix.mulVec_single_one]
  have h := LinearMap.congr_fun hf (u x)
  simpa only [f, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using h

private theorem edge_coordinates (ℓ : FirstDivision M p) (e : Module.Basis (Fin n) S₀ X.carrier)
    (A : Matrix (Fin n) (Fin n) punct[ℓ]) (he : EdgeMatrix (X := X) e x₁[ℓ] A)
    (x : PullbackModule φ₀[ℓ] (PullbackModule p₀[ℓ] X.carrier)) :
    scalarCoords p₁[ℓ] e.equivFun (X.edge ℓ.v ℓ.v ℓ.hw 0 x) =
      A *ᵥ scalarCoords φ₀[ℓ] (scalarCoords p₀[ℓ] e.equivFun) x := by
  refine coordinates_by_columns _ _ _ _ (fun j =>
    PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e j)))
    (fun j => single_coords _ _ _ _ (single_coords _ _ _ _ (basis_single e j))) ?_ x
  intro j
  have hj : X.edge ℓ.v ℓ.v ℓ.hw 0 (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e j))) =
      ∑ i, PullbackModule.tmul _ (A i j) (e i) := he j
  rw [hj, map_sum, ← Finset.univ_sum_single (A.col j)]
  apply Finset.sum_congr rfl
  intro i _
  have h := single_coords p₁[ℓ] _ _ _ (basis_single e i)
  rw [← mul_one (A i j), ← PullbackModule.smul_tmul, map_smul, h,
    ← Pi.single_smul', smul_eq_mul, mul_one, Matrix.col_apply]

private theorem reduce_coordinates {O K E H W : Type} [CommRing O] [CommRing K] [Algebra O K]
    [Field E] [AddCommGroup H] [Module O H] [Module K H] [IsScalarTower O K H]
    [AddCommGroup W] [Module E W] (f : O →+* E) {L : Submodule O H}
    (ρ : L →ₛₗ[f] W) (u : H ≃ₗ[K] (Fin n → K)) (v : W ≃ₗ[E] (Fin n → E))
    (h : ∀ i, ∃ x : L, u x.val = Pi.single i 1 ∧ v (ρ x) = Pi.single i 1)
    (x : L) (a : Fin n → O) (hx : u x.val = algebraMap O K ∘ a) :
    v (ρ x) = f ∘ a := by
  choose y hy hy' using h
  have he : x = ∑ i, a i • y i := by
    apply Subtype.ext
    apply u.injective
    rw [Submodule.coe_sum, map_sum, hx, ← Finset.univ_sum_single (algebraMap O K ∘ a)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K, map_smul, hy,
      ← Pi.single_smul', smul_eq_mul, mul_one, Function.comp_apply]
  rw [he, map_sum, map_sum, ← Finset.univ_sum_single (f ∘ a)]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smulₛₗ, map_smul, hy', ← Pi.single_smul', smul_eq_mul,
    mul_one, Function.comp_apply]

-- For an inverse-image lattice the filtration is full at zero,
-- recovers the given plane at one and vanishes at two.
private theorem flag_steps {O K E H W : Type} [CommRing O] [CommRing K] [Algebra O K]
    [Field E] [AddCommGroup H] [Module O H] [Module K H] [IsScalarTower O K H]
    [AddCommGroup W] [Module E W] (f : O →+* E) [RingHomSurjective f] {L : Submodule O H}
    (ρ : L →ₛₗ[f] W) (onto : Function.Surjective ρ)
    (u : H ≃ₗ[K] (Fin n → K)) (v : W ≃ₗ[E] (Fin n → E))
    (h : ∀ i, ∃ x : L, u x.val = Pi.single i 1 ∧ v (ρ x) = Pi.single i 1)
    (t : O) (ht : f t = 0) (z : Kˣ) (hz : z.val = algebraMap O K t)
    (Λ : Submodule O H) (D : Submodule E (Fin n → E))
    (hL : ∀ x, x ∈ L ↔ ∀ i, u x i ∈ Set.range (algebraMap O K))
    (hΛ : ∀ x, x ∈ Λ ↔ u x ∈ flagLattice f z D) :
    latticeFiltration z Λ ρ 0 = ⊤ ∧ latticeFiltration z Λ ρ 2 = ⊥ ∧
    (latticeFiltration z Λ ρ 1).map v.toLinearMap = D := by
  have lift (x : L) : ∃ a, u x.val = algebraMap O K ∘ a := by
    choose a ha using (hL _).mp x.property
    exact ⟨a, (funext ha).symm⟩
  have hred (x : L) (a) (ha : u x.val = algebraMap O K ∘ a) :=
    reduce_coordinates f ρ u v h x a ha
  have hmul (a : Fin n → O) :
      z.val • (algebraMap O K ∘ a) = algebraMap O K ∘ (t • a) ∧ f ∘ (t • a) = 0 := by
    constructor
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, hz]
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, ht, zero_mul, Pi.zero_apply]
  refine ⟨top_unique ?_, bot_unique ?_, le_antisymm ?_ ?_⟩
  · intro w _
    obtain ⟨x, rfl⟩ := onto w
    obtain ⟨a, ha⟩ := lift x
    rw [mem_latticeFiltration]
    refine ⟨x, ⟨x.val, (hΛ _).mpr ⟨t • a, ?_, ?_⟩, ?_⟩, rfl⟩
    · rw [ha, (hmul a).1]
    · rw [(hmul a).2]; exact D.zero_mem
    · simp only [zpow_zero, Units.val_one, one_smul]
  · intro w hw
    obtain ⟨x, ⟨y, hy, he⟩, rfl⟩ := (mem_latticeFiltration _ _ _ _ _).mp hw
    obtain ⟨a, ha, _⟩ := (hΛ y).mp hy
    rw [Submodule.mem_bot, ← v.map_eq_zero_iff]
    refine (hred x (t • a) ?_).trans (hmul a).2
    rw [← he, map_smul, show (2 : ℤ) = 1 + 1 by decide, _root_.zpow_add,
      zpow_one, Units.val_mul, ← smul_smul, ha, (hmul a).1]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, ⟨y, hy, he⟩, rfl⟩ := (mem_latticeFiltration _ _ _ _ _).mp hw
    obtain ⟨a, ha, hd⟩ := (hΛ y).mp hy
    rw [LinearEquiv.coe_toLinearMap, hred x a (by rw [← he, map_smul, zpow_one, ha])]
    exact hd
  · intro w hw
    obtain ⟨x, hx⟩ := onto (v.symm w)
    obtain ⟨a, ha⟩ := lift x
    have he := hred x a ha
    rw [hx, LinearEquiv.apply_symm_apply] at he
    rw [Submodule.mem_map_equiv, mem_latticeFiltration]
    refine ⟨x, ⟨z⁻¹.val • x.val, (hΛ _).mpr ⟨a, ?_, he ▸ hw⟩, ?_⟩, hx⟩
    · rw [map_smul, smul_smul, Units.mul_inv, one_smul, ha]
    · rw [zpow_one, smul_smul, Units.mul_inv, one_smul]

private theorem arithmetic_steps (ℓ : FirstDivision M p)
    (e : Module.Basis (Fin n) S₀ X.carrier) (d : Fin (n+1))
    (D : Submodule ℓ.k.E (Fin n → ℓ.k.E)) (V : GL (Fin n) disc[ℓ]) (hv : ArithmeticLift ℓ d D V)
    (he : EdgeMatrix (X := X) e x₁[ℓ] ((arithmeticMatrix ℓ d V).map (algebraMap disc[ℓ] punct[ℓ])))
    (b : HodgeReduction ℓ.k X) (v : W[ℓ.k,X] ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E))
    (hvb : ∀ i, v (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e i))) = Pi.single i 1) :
    b.fil 0 = ⊤ ∧ b.fil 2 = ⊥ ∧ (b.fil 1).map v.toLinearMap = D := by
  let u := scalarCoords φ₀[ℓ] (scalarCoords p₀[ℓ] e.equivFun)
  let f := algebraMap disc[ℓ] punct[ℓ]
  have ht : ℓ.k.red t[ℓ] = 0 := RingHom.mem_ker.mp
    (ℓ.k.kernel.symm ▸ Ideal.mem_span_singleton_self _)
  refine flag_steps ℓ.k.red b.ρ b.onto u v ?_ t[ℓ] ht z₁[ℓ] (IsUnit.unit_spec _)
    (comparisonLattice X ℓ.hw 0) D (frob_coordinates ℓ e) ?_
  · intro i
    obtain ⟨x, hx, hρ⟩ := b.generators (e i)
    refine ⟨x, ?_, hρ.symm ▸ hvb i⟩
    rw [hx]
    exact single_coords _ _ _ _ (single_coords _ _ _ _ (basis_single e i))
  · intro x
    let : IsFractionRing disc[ℓ] punct[ℓ] := puncturedDivisionDisc_isFractionRing M.G ℓ.hw 1
    have hf : Function.Injective f := IsFractionRing.injective _ _
    let E := (GeneralLinearGroup.toLin (map ℓ.k.red V)).toLinearEquiv
    have hD : D = (initialPlane ℓ.k.E d).comap E.toLinearMap := by
      have h : D.map E.toLinearMap = initialPlane ℓ.k.E d := hv.1
      rw [← h, Submodule.comap_map_eq_of_injective E.injective]
    have h₁ : x ∈ comparisonLattice X ℓ.hw 0 ↔
        X.edge ℓ.v ℓ.v ℓ.hw 0 x ∈ ambientLattice X ℓ.v ℓ.v 1 := Iff.rfl
    rw [h₁, ambient_coordinates ℓ e 1, edge_coordinates ℓ e _ he, arithmeticMatrix_def,
      Matrix.map_mul, Matrix.diagonal_map (map_zero f), ← mulVec_mulVec, hD]
    simpa only [mulVec_diagonal, apply_ite, map_one, IsUnit.unit_spec] using!
      diagonal_integral ℓ.k.red t[ℓ] z₁[ℓ] hf (IsUnit.unit_spec _) ℓ.k.kernel d V (u x)

private theorem arithmetic_jumps (b : HodgeReduction ℓ.k X) (h₀ : b.fil 0 = ⊤) (h₂ : b.fil 2 = ⊥) :
    ∃ d : Fin (n+1), hodgeType X ℓ.hw 0 = shimuraMu n d := by
  obtain ⟨w, hw⟩ := hodge_jumps b
  apply ordered_binary _ (hodgeType_spec X ℓ.hw 0).1
  intro i
  have hi : w i ∈ b.fil 0 := by rw [h₀]; exact Submodule.mem_top
  rw [hw, w.self_mem_span_image] at hi
  refine ⟨hi, ?_⟩
  by_contra! h
  have hm : w i ∈ b.fil 2 := by
    rw [hw, w.self_mem_span_image]
    exact (show 2 ≤ hodgeType X ℓ.hw 0 i by omega)
  rw [h₂, Submodule.mem_bot] at hm
  exact w.ne_zero i hm

private theorem rescale_flag {O K F : Type} [CommRing O] [CommRing K] [Field F] [Algebra O K]
    (r : O →+* F) (z w : Kˣ) (a : Oˣ) (hz : z.val = algebraMap O K a.val * w.val)
    (D : Submodule F (Fin n → F)) : flagLattice r w D = flagLattice r z D := by
  have inc (u v : Kˣ) (b : Oˣ) (hb : u.val = algebraMap O K b.val * v.val) :
      flagLattice r v D ⊆ flagLattice r u D := by
    rintro x ⟨y, hy, h⟩
    refine ⟨b.val • y, ?_, ?_⟩
    · rw [hb, mul_smul, hy]
      exact funext fun i => (map_mul _ b.val (y i)).symm
    · have he : r ∘ (b.val • y) = r b.val • (r ∘ y) := funext fun i => map_mul r _ _
      rw [he]
      exact D.smul_mem _ h
  refine Set.Subset.antisymm (inc _ _ a hz) (inc _ _ a⁻¹ ?_)
  rw [hz, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

-- Both lattices are recovered from the first step. The period parameter
-- on the chosen untilt can differ from the original one by a unit.
private theorem arithmetic_rees (y : ShimuraPoint ℓ n)
    (b : HodgeReduction ℓ.k X) (s : HodgeSpecialization b)
    (c : PullbackModule ℓ.P.zp T₀[ℓ.k,X] ≃ₗ[ℓ.P.K] (Fin n → ℓ.P.K))
    (v : W[ℓ.k,X] ≃ₗ[ℓ.k.E] (Fin n → ℓ.k.E))
    (hc : ∀ t, c (PullbackModule.tmul _ 1 t) =
      ((algebraMap ℓ.P.B ℓ.P.K).comp (ℓ.P.lift ℓ.k.ι).toRingHom) ∘
        v (PullbackModule.tmul _ 1 t))
    (h₀ : b.fil 0 = ⊤) (h₂ : b.fil 2 = ⊥)
    (h : extendFlag y.U.cyclotomic ((b.fil 1).map v.toLinearMap) = y.flag) :
    inverseLegLattice y.chart = (Submodule.span y.U.Z.R
      ((fun x => y.U.b.punct ∘ ℓ.C.field ∘ c x) '' (s.pair.Ξ : Set _)) : Set (Fin n → y.U.Z.K)) := by
  obtain ⟨w, hw⟩ := hodge_jumps b
  obtain ⟨V, hV⟩ := adapted_matrix w v
  obtain ⟨z, a, W, hz, hW, ht⟩ := first_diagonal_test y.U s w hw c v hc V hV
  obtain ⟨d, hd⟩ := arithmetic_jumps b h₀ h₂
  have hf : (initialPlane y.U.C d).comap
      (GeneralLinearGroup.toLin (map y.U.red W)).toLinearEquiv.toLinearMap = y.flag := by
    rw [hW, adapted_flag _ w v d V hV]
    rw [hw, hd] at h
    exact h
  let Z := y.U.Z
  let f := algebraMap Z.R Z.K
  let t := a.val * Z.inc Z.ξ
  let : IsDomain Z.R := y.U.domain
  let : IsFractionRing Z.R Z.K := y.U.fraction
  have hi : Function.Injective f := IsFractionRing.injective Z.R Z.K
  have hz' : z.val = f t := hz.trans (map_mul f _ _).symm
  have hk : RingHom.ker y.U.red = Ideal.span {t} := by
    rw [y.U.kernel, Ideal.span_singleton_eq_span_singleton]
    exact ⟨a, mul_comm _ _⟩
  rw [(arithmetic_line y).2.2.2, rescale_flag y.U.red z _ a hz]
  ext x
  rw [SetLike.mem_coe, ht, hd, ← hf]
  symm
  simpa only [shimuraMu_def, apply_ite, zpow_one, zpow_zero, Units.val_one]
    using diagonal_integral y.U.red t z hi hz' hk d W x

end

/-- Paper: Complete proof of IV.2.9.2.1, p. 439. Sufficiency for
any lift with this reduced kernel. The other comparisons do not affect
the first flag. The conclusion includes the identification with β. -/
theorem arithmetic_lift_specializes (y : ShimuraPoint ℓ n)
    (D₀ : Submodule ℓ.k.E (Fin n → ℓ.k.E)) (h : extendFlag y.U.cyclotomic D₀ = y.flag)
    (V : GL (Fin n) disc[ℓ]) (hv : ArithmeticLift ℓ y.d D₀ V)
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) (e : Module.Basis (Fin n) S₀ X.carrier)
    (he : EdgeMatrix (X := X) e x₁[ℓ] ((arithmeticMatrix ℓ y.d V).map
      (algebraMap disc[ℓ] punct[ℓ]))) : y.FromIntegral X := by
  obtain ⟨u, hu⟩ := origin_coords (X := X) ℓ e
  obtain ⟨v, hv'⟩ := first_coordinates (X := X) ℓ u
  obtain ⟨b⟩ := hodgeReduction_exists ℓ.k X
  obtain ⟨s⟩ := specializeHodge b
  have hsingle (i) : v (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e i))) =
      Pi.single i 1 := by
    rw [hv', hu]
    funext j
    simp [Pi.single_apply]
  obtain ⟨h₀, h₂, h₁⟩ := arithmetic_steps ℓ e y.d D₀ V hv he b v hsingle
  let c := scalarCoords ℓ.P.zp u
  refine ⟨b, s, Module.Basis.ofEquivFun u, c, y.chart, ?_, rfl,
    arithmetic_rees y b s c v ?_ h₀ h₂ (by rw [h₁, h])⟩
  · intro i
    apply single_coords
    have h' := basis_single (Module.Basis.ofEquivFun u) i
    rwa [Module.Basis.equivFun_ofEquivFun] at h'
  · intro t
    rw [scalarCoords_tmul, hv']
    exact compatible_lift ℓ _

section

open Matrix

private theorem comp_single_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (i : Fin n) : (f ∘ Pi.single i 1) = Pi.single i 1 := by
  funext j
  exact (Pi.apply_single (fun _ x => f x) (fun _ => map_zero f) i 1 j).trans
    (congrFun (congrArg (Pi.single i) (map_one f)) j)

private theorem extendFlag_initialPlane {E C : Type} [Field E] [Field C] (f : E →+* C)
    (d : Fin (n+1)) :
    extendFlag f (initialPlane E d) = initialPlane C d := by
  apply le_antisymm
  · rw [extendFlag]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hw' := (initialPlane_mem d w).mp hw
    exact (initialPlane_mem d (f ∘ w)).mpr fun i hi =>
      (congrArg f (hw' i hi)).trans (map_zero f)
  · rw [initialPlane]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let j : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ d.isLt)⟩
    exact Submodule.subset_span ⟨Pi.single j 1,
      Submodule.subset_span (Set.mem_range_self i), comp_single_one f j⟩

private theorem extendFlag_finrank {E C : Type} [Field E] [Field C] (f : E →+* C)
    (D : Submodule E (Fin n → E)) :
    Module.finrank C (extendFlag f D) = Module.finrank E D := by
  have h := D.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at h
  let d : Fin (n+1) := ⟨Module.finrank E D, Nat.lt_succ_of_le h⟩
  obtain ⟨V, hV⟩ := move_to_initialPlane D d rfl
  have he := extendFlag_map_gl f V D
  rw [hV, extendFlag_initialPlane] at he
  rw [← LinearEquiv.finrank_map_eq (GeneralLinearGroup.toLin (map f V)).toLinearEquiv,
    ← he, initialPlane_finrank]

private theorem matrix_comp_on_basis {R : Type} [CommRing R] {I : Type}
    {S : I → Type} [∀ i, CommRing (S i)] (D : ModuliDiagram R I S)
    (A : D.GLProd n) (x : I) (j : Fin n) :
    D.matrixCompEquiv n A x (PullbackModule.tmul (D.sMap x) 1 (Pi.single j 1)) =
      ∑ i, PullbackModule.tmul (D.iMap x) ((A x).val i j) (Pi.single i 1) := by
  rw [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PullbackModule.piEquiv_tmul]
  simp only [one_mul]
  have hf (i : Fin n) : D.sMap x ((Pi.single j (1 : R) : Fin n → R) i) =
      (Pi.single j (1 : S x) : Fin n → S x) i :=
    congrFun (comp_single_one (D.sMap x) j) i
  have hv : (fun i : Fin n => D.sMap x ((Pi.single j (1 : R) : Fin n → R) i)) =
      (Pi.single j (1 : S x) : Fin n → S x) := funext hf
  rw [hv, gl_toLinearEquiv_apply, Matrix.mulVec_single_one,
    ← Finset.univ_sum_single ((A x).val.col j), map_sum]
  exact Finset.sum_congr rfl fun i _ => PullbackModule.piEquiv_symm_single _ _ _ _

private theorem free_shtuka_edges (A : (shtukaDiagram M.G ℤ₀).GLProd n) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) (e : Module.Basis (Fin n) S₀ X.carrier),
      ∀ x, EdgeMatrix (X := X) e x (A x).val := by
  let G := M.G
  let D := shtukaDiagram G ℤ₀
  let X := (moduliToShtukaFunctor G ℤ₀ n).obj ((D.actionToModuli n).obj ⟨A⟩)
  refine ⟨X, Pi.basisFun S₀ (Fin n), ?_⟩
  intro x j
  let f := globalToPuncturedDisc G x.v x.w ℤ₀ x.level
  let g := puncturedDiscFrob G ℤ₀ (canonicalLocalGround M.ground x.liesOver) x.level
  have he : PullbackModule.compEquiv f g (Fin n → S₀)
      (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 (Pi.single j 1))) =
      PullbackModule.tmul (D.sMap x) 1 (Pi.single j 1) := by
    rw [PullbackModule.compEquiv_tmul, map_one, mul_one]
    rfl
  change D.matrixCompEquiv n A x
      (PullbackModule.compEquiv f g _ (PullbackModule.tmul g 1
        (PullbackModule.tmul f 1 (Pi.basisFun S₀ (Fin n) j)))) =
      ∑ i, PullbackModule.tmul (D.iMap x) ((A x).val i j) (Pi.basisFun S₀ (Fin n) i)
  simp only [Pi.basisFun_apply]
  rw [he]
  exact matrix_comp_on_basis D A x j

private theorem fill_edge_matrices {I : Type} {T : PunctureIndex ℚ ℚ → Type}
    [∀ x, One (T x)] (f : I → PunctureIndex ℚ ℚ) (hf : Function.Injective f)
    (B : ∀ i, T (f i)) :
    ∃ A : ∀ x, T x, (∀ i, A (f i) = B i) ∧ ∀ x, (∀ i, x ≠ f i) → A x = 1 := by
  classical
  let A (x) : T x := if h : ∃ i, f i = x then h.choose_spec ▸ B h.choose else 1
  refine ⟨A, fun i => ?_, fun x hx => ?_⟩
  · have h : ∃ j, f j = f i := ⟨i, rfl⟩
    have hi : h.choose = i := hf h.choose_spec
    have he (j : I) (e : j = i) : (congrArg f e ▸ B j : T (f i)) = B i := by
      subst j
      rfl
    simpa only [A, dite_eq_left h] using he h.choose hi
  · have h : ¬ ∃ i, f i = x := fun ⟨i, hi⟩ => hx i hi.symm
    exact dite_eq_right h

end

/-- Paper: Complete Theorem IV.2.9.2.1, p. 439. One global free module
with one basis works for all the points, independently of the bounds
and framings. The identity is used at every unselected pair. -/
theorem simultaneous_integral_image {I : Type} [Finite I] (r : I → ℕ)
    [∀ i, Fact (r i).Prime] (distinct : Function.Injective r)
    (l : ∀ i, FirstDivision M (r i)) (y : ∀ i, ShimuraPoint (l i) n)
    (defined : ∀ i, FlagDefinedOver (y i).U.cyclotomic (y i).flag) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) (e : Module.Basis (Fin n) S₀ X.carrier),
      (∀ i, (y i).FromIntegral X ∧ hodgeType X (l i).hw 0 = (y i).D.μ ∧
        ∃ D₀ V, extendFlag (y i).U.cyclotomic D₀ = (y i).flag ∧
          ArithmeticLift (l i) (y i).d D₀ V ∧
          EdgeMatrix (X := X) e x₁[l i] ((arithmeticMatrix (l i) (y i).d V).map
            (algebraMap disc[l i] punct[l i]))) ∧
      ∀ x, (∀ i, x ≠ x₁[l i]) → EdgeMatrix (X := X) e x 1 := by
  classical
  choose D₀ hD using defined
  have hd (i) : Module.finrank (l i).k.E (D₀ i) = (y i).d.val := by
    rw [← extendFlag_finrank (y i).U.cyclotomic, hD]
    exact (arithmetic_line (y i)).2.2.1
  choose V hV using fun i => arithmetic_lift (l i) (y i).d (D₀ i) (hd i)
  let B (i) : GL (Fin n) punct[l i] := GeneralLinearGroup.mk''
    ((arithmeticMatrix (l i) (y i).d (V i)).map (algebraMap disc[l i] punct[l i])) (hV i).2.1
  have hinj : Function.Injective (fun i => x₁[l i]) := by
    intro i j hij
    apply distinct
    exact (l i).norm.symm.trans ((congrArg (fun x : PunctureIndex ℚ ℚ => x.v.asIdeal.absNorm)
      hij).trans (l j).norm)
  obtain ⟨A, ha, hrest⟩ := fill_edge_matrices
    (T := fun x => GL (Fin n) (PuncturedDivisionDisc M.G x.v x.w ℤ₀ (x.level + 1)))
    (fun i => x₁[l i]) hinj B
  obtain ⟨X, e, he⟩ := free_shtuka_edges A
  refine ⟨X, e, fun i => ?_, fun x hx => ?_⟩
  · have hmat := he x₁[l i]
    rw [ha i] at hmat
    have hX := arithmetic_lift_specializes (y i) (D₀ i) (hD i) (V i) (hV i) X e hmat
    obtain ⟨b⟩ := hodgeReduction_exists (l i).k X
    exact ⟨hX, (integral_flag_filtration (y i) X hX b).1, D₀ i, V i, hD i, hV i, hmat⟩
  · have hmat := he x
    rw [hrest x hx] at hmat
    exact hmat

/-- Paper: Complete Theorem IV.2.9.2.1 (sht:arithimage), p. 439.
The image over the integers with arbitrary framing is exactly the
locus of cyclotomic flags. -/
theorem integral_shimura_image (y : ShimuraPoint ℓ n) :
    (∃ X, y.FromIntegral X) ↔ FlagDefinedOver y.U.cyclotomic y.flag := by
  constructor
  · rintro ⟨X, hx⟩
    obtain ⟨b⟩ := hodgeReduction_exists ℓ.k X
    obtain ⟨_, _, v, _, hflag⟩ := integral_flag_filtration y X hx b
    exact ⟨(b.fil 1).map v.toLinearMap, hflag.symm⟩
  · intro hy
    let : ∀ _ : Unit, Fact p.Prime := fun _ => ‹Fact p.Prime›
    obtain ⟨X, _, hX, _⟩ := simultaneous_integral_image
      (fun _ : Unit => p) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => ℓ) (fun _ => y) (fun _ => hy)
    exact ⟨X, (hX ()).1⟩

/-- Paper: Complete IV.2.9.2, p. 439. The line with affine coordinate a
in the basis at the origin. -/
def shimuraLine {C : Type} [Field C] (a : C) : Submodule C (Fin 2 → C) :=
  Submodule.span C {![a, 1]}

/-- Paper: Complete IV.2.9.2, p. 439. The second coordinate is one. -/
theorem shimuraLine_def {C : Type} [Field C] (a : C) :
    shimuraLine a = Submodule.span C {![a, 1]} := by rfl

/-- Paper: Complete IV.2.9.2, p. 439. Put the same framed point into
the family problem of Corollary IV.2.8.2.2. -/
@[expose] def ShimuraPoint.prescribed (y : ShimuraPoint ℓ n) : PrescribedLeg M.G n x₁[ℓ] where
  p := p
  periods := ℓ.P
  base := ℓ.C
  leg := ℓ.leg
  curve := y.Y
  datum := y.D
  level := y.K
  full := y.full
  space := y.S
  test := y.U.Z
  geometric := y.U.geom
  b := y.U.b
  z := y.S.point y.chart

/-- Paper: Complete IV.2.9.2, p. 439. Generate the unramified quadratic
extension by a primitive (p²−1)-st root of unity. Any element outside
the base in that field generates it. -/
@[expose] def UnramifiedQuadraticGenerator (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) : Prop :=
  a ∉ Set.range (algebraMap ℚ_[p] ℂ_[p]) ∧
    ∃ u : ℂ_[p], IsPrimitiveRoot u (p ^ 2 - 1) ∧ a ∈ Algebra.adjoin ℚ_[p] {u}

section

open Polynomial ValuativeRel

private theorem padic_bound_iff_integral {E : Type} [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
    (e : E →ₐ[ℚ_[p]] ℂ_[p]) (x : E) : IsIntegral ℤ_[p] x ↔ ‖e x‖ ≤ 1 := by
  let v : Valuation E NNReal := NormedField.valuation.comap e.toRingHom
  let : ValuativeRel E := ValuativeRel.ofValuation v
  have hnorm (a b : E) : v a ≤ v b ↔ ‖e a‖ ≤ ‖e b‖ := by
    simp only [v, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm]
    rfl
  have hbase (a b : ℚ_[p]) : valuation ℚ_[p] a ≤ valuation ℚ_[p] b ↔ ‖a‖ ≤ ‖b‖ :=
    Padic.valuation_le_valuation_iff_norm_le
  let : ValuativeExtension ℚ_[p] E := ⟨fun {a b} => by
    rw [v.vle_iff_le, (valuation ℚ_[p]).vle_iff_le, hnorm, hbase,
      e.commutes, e.commutes, norm_algebraMap', norm_algebraMap']⟩
  have hintegers : (valuation ℚ_[p]).Integers ℤ_[p] := by
    refine ⟨IsFractionRing.injective _ _, ?_, ?_⟩
    · intro a
      rw [← (valuation ℚ_[p]).map_one, hbase, norm_one]
      exact a.norm_le_one
    · intro a ha
      rw [← (valuation ℚ_[p]).map_one, hbase, norm_one] at ha
      exact ⟨⟨a, ha⟩, rfl⟩
  exact (hintegers.isIntegral_iff_valuation_le_one x).trans
    (((ValuativeRel.isEquiv_ofValuation v).le_one_iff_le_one).symm.trans (by
      rw [← v.map_one, hnorm, map_one, norm_one]))

local notation "θ[" l "]" => DiscFields.red (FirstDivision.k l) q[l] - 1

private theorem first_root_shift_integral_minpoly (ℓ : FirstDivision M p)
    [Algebra ℤ_[p] ℓ.k.E] [IsScalarTower ℤ_[p] ℚ_[p] ℓ.k.E] :
    IsIntegral ℤ_[p] θ[ℓ] ∧
      minpoly ℤ_[p] θ[ℓ] = (cyclotomic p ℤ_[p]).comp (X + 1) := by
  have hp : p.Prime := Fact.out
  have h : IsIntegral ℤ_[p] θ[ℓ] :=
    ((first_root_primitive ℓ).isIntegral hp.pos).tower_top.sub isIntegral_one
  refine ⟨h, Polynomial.map_injective _ (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_⟩
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] h, first_root_shift_minpoly,
    map_comp, map_cyclotomic, Polynomial.map_add, map_X, Polynomial.map_one]

private theorem integral_mem_first_root_adjoin (ℓ : FirstDivision M p)
    [Algebra ℤ_[p] ℓ.k.E] [IsScalarTower ℤ_[p] ℚ_[p] ℓ.k.E] {x : ℓ.k.E}
    (hx : IsIntegral ℤ_[p] x) :
    x ∈ Algebra.adjoin ℤ_[p] {θ[ℓ]} := by
  obtain ⟨hθ, hmin⟩ := first_root_shift_integral_minpoly ℓ
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) θ[ℓ])
    (first_root_shift_adjoin ℓ)
  have hB : B.gen = θ[ℓ] := PowerBasis.ofAdjoinEqTop_gen _ _
  let c := B.basis.repr x
  obtain ⟨m, hm⟩ := Padic.exists_forall_norm_pow_mul_le_one c
  let a (i : Fin B.dim) : ℤ_[p] := ⟨(p : ℚ_[p]) ^ m * c i, hm i⟩
  have he : (p : ℤ_[p]) ^ m • x = ∑ i, a i • θ[ℓ] ^ i.val := by
    conv_lhs => rw [← B.basis.sum_repr x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hB, ← B.basis_eq_pow, ← IsScalarTower.smul_assoc, ← algebraMap_smul ℚ_[p] (a i)]
    rfl
  have hm' : (p : ℤ_[p]) ^ m • x ∈ Algebra.adjoin ℤ_[p] {θ[ℓ]} := by
    rw [he]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) i.val) (a i)
  have hei : (minpoly ℤ_[p] θ[ℓ]).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) :=
    hmin.symm ▸ (shifted_cyclotomic_data p).2.2
  rw [← hB] at hθ hm' hei ⊢
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    PadicInt.prime_p hθ hx hm' hei

private theorem first_root_shift_small (ℓ : FirstDivision M p)
    [Algebra ℤ_[p] ℓ.k.E] [IsScalarTower ℤ_[p] ℚ_[p] ℓ.k.E] :
    ‖ℓ.k.ι θ[ℓ]‖ < 1 := by
  let F := (cyclotomic p ℤ_[p]).comp (X + 1)
  obtain ⟨hm, hd, he⟩ := shifted_cyclotomic_data p
  obtain ⟨hθ, hmin⟩ := first_root_shift_integral_minpoly ℓ
  have hroot : aeval θ[ℓ] F = 0 := by
    rw [show F = minpoly ℤ_[p] θ[ℓ] from hmin.symm]
    exact minpoly.aeval ℤ_[p] θ[ℓ]
  obtain ⟨y, hy, hpow⟩ := he.isWeaklyEisensteinAt.exists_mem_adjoin_mul_eq_pow_natDegree
    hroot hm
  have hy' := (padic_bound_iff_integral ℓ.k.ι y).mp (adjoin_le_integralClosure hθ hy)
  rw [hm.natDegree_map, hd] at hpow
  have heq := congrArg (fun x => ‖ℓ.k.ι x‖) hpow
  rw [map_mul, norm_mul, map_pow, norm_pow, map_natCast, map_natCast,
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p] at heq
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd₀ : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd₀).mp
  rw [← heq]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hy').trans_lt
    (inv_lt_one_of_one_lt₀ hp)

end

/-- Paper: Complete IV.2.9.2, p. 439. The first cyclotomic extension
is totally ramified. Every integral element has the same residue as
an element of ℤₚ. The argument also applies at 2. -/
theorem first_cyclotomic_totally_ramified (U : ShimuraUntilt ℓ) :
    ∀ x : ℓ.k.E, ‖U.cyclotomic x‖ ≤ 1 →
      ∃ a : ℤ_[p], ‖U.cyclotomic x - U.rational (algebraMap ℤ_[p] ℚ_[p] a)‖ < 1 := by
  intro x hx
  let : Algebra ℤ_[p] ℓ.k.E := ((algebraMap ℚ_[p] ℓ.k.E).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] ℓ.k.E := IsScalarTower.of_algebraMap_eq' rfl
  have hx' : ‖ℓ.k.ι x‖ ≤ 1 := (U.isometry (ℓ.k.ι x)) ▸ hx
  let θ := ℓ.k.red q[ℓ] - 1
  have hint := (padic_bound_iff_integral ℓ.k.ι x).mpr hx'
  have hm := integral_mem_first_root_adjoin ℓ hint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨P, hP⟩ := hm
  refine ⟨P.coeff 0, ?_⟩
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_sub_C (p := P)
  have he := congrArg (Polynomial.aeval θ) hQ
  have hP' : Polynomial.aeval θ P = x := hP
  rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP'] at he
  have hQint : IsIntegral ℤ_[p] (Polynomial.aeval θ Q) :=
    adjoin_le_integralClosure (first_root_shift_integral_minpoly ℓ).1
      ((Algebra.adjoin_singleton_eq_range_aeval ℤ_[p] θ).symm ▸ ⟨Q, rfl⟩)
  have hr (a : ℤ_[p]) : (ℓ.k.ι (algebraMap ℤ_[p] ℓ.k.E a)) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] ℓ.k.E, ℓ.k.ι.commutes]
  have hh := congrArg ℓ.k.ι he
  rw [map_sub, map_mul, hr] at hh
  rw [ShimuraUntilt.cyclotomic, ShimuraUntilt.rational, RingHom.comp_apply, RingHom.comp_apply,
    ← map_sub, U.isometry]
  change ‖ℓ.k.ι x - algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] (P.coeff 0))‖ < 1
  rw [hh, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((padic_bound_iff_integral ℓ.k.ι _).mp hQint)).trans_lt
    (first_root_shift_small ℓ)

section

open IsLocalRing
open scoped IntermediateField

private theorem primitive_unramified_not_in_first (U : ShimuraUntilt ℓ) (x : ℓ.k.E)
    (hx : IsPrimitiveRoot (ℓ.k.ι x) (p ^ 2 - 1)) : False := by
  have hp : p.Prime := Fact.out
  have hp₁ := hp.one_lt
  have hp₂ : p < p ^ 2 := by nlinarith [hp.two_le]
  have hN : p ^ 2 - 1 ≠ 0 := by omega
  have hcop : (p ^ 2 - 1).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have h' := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) h
    exact hp.not_dvd_one (by simpa only [Nat.sub_sub_self (by omega : 1 ≤ p ^ 2)] using h')
  have hxnorm : ‖ℓ.k.ι x‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hN).mp
    rw [← norm_pow, hx.pow_eq_one, norm_one, one_pow]
  have hxU : ‖U.cyclotomic x‖ ≤ 1 := (U.isometry (ℓ.k.ι x)).trans_le hxnorm.le
  obtain ⟨a, ha⟩ := first_cyclotomic_totally_ramified U x hxU
  have hnear : ‖ℓ.k.ι x - (algebraMap ℚ_[p] ℂ_[p]) (algebraMap ℤ_[p] ℚ_[p] a)‖ < 1 := by
    rw [ShimuraUntilt.cyclotomic, ShimuraUntilt.rational, RingHom.comp_apply,
      RingHom.comp_apply, ← map_sub, U.isometry] at ha
    exact ha
  let v : Valuation ℂ_[p] NNReal := NormedField.valuation
  let O := v.integer
  let j := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict O fun b => by
    rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
    exact (PadicComplex.norm_extends' p (b : ℚ_[p])).trans_le b.norm_le_one
  let : IsLocalHom j := ⟨fun b hb => PadicInt.isUnit_iff.mpr (by
    have he := (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp hb
    rw [NormedField.valuation_apply, ← NNReal.coe_inj, coe_nnNorm] at he
    exact (PadicComplex.norm_extends' p (b : ℚ_[p])).symm.trans he)⟩
  let w : O := ⟨ℓ.k.ι x, by
    rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
    exact hxnorm.le⟩
  have hw : IsPrimitiveRoot w (p ^ 2 - 1) :=
    hx.of_map_of_injective (f := O.subtype) O.subtype_injective
  have hunit : IsUnit ((p ^ 2 - 1 : ℕ) : O) := by
    rw [← map_natCast j]
    exact (PadicInt.isUnit_natCast_of_coprime hcop.symm).map j
  have hprim := hw.map_residue hunit
  have heR : residue O w = residue O (j a) := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal]
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    rw [NormedField.valuation_apply, ← NNReal.coe_lt_one, coe_nnNorm]
    exact hnear
  have hz : (residue ℤ_[p] a) ^ p = residue ℤ_[p] a := by
    apply (PadicInt.residueField (p := p)).injective
    rw [map_pow]
    exact ZMod.pow_card _
  have hfix : (residue O w) ^ p = residue O w := by
    rw [heR, ← ResidueField.map_residue, ← map_pow, hz]
  have hnz := hprim.ne_zero hN
  have hlast : (residue O w) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ hnz
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, hfix]
  exact (not_le_of_gt (by omega : p - 1 < p ^ 2 - 1))
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hprim.dvd_of_pow_eq_one _ hlast))

private theorem quadratic_generator_contains_root (a u : ℂ_[p])
    (ha : a ∉ Set.range (algebraMap ℚ_[p] ℂ_[p]))
    (hu : IsPrimitiveRoot u (p ^ 2 - 1)) (hau : a ∈ Algebra.adjoin ℚ_[p] {u}) :
    u ∈ ℚ_[p]⟮a⟯ := by
  let L := TauCeti.unramifiedExtension ℚ_[p] ℂ_[p] 2
  have hu' : IsPrimitiveRoot u (Nat.card (ResidueField ((ValuativeRel.valuation ℚ_[p]).integer)) ^ 2 - 1) := by
    rwa [Padic.natCard_residueField]
  have hL : L = ℚ_[p]⟮u⟯ := TauCeti.unramifiedExtension_eq_adjoin_simple (by decide) hu'
  have hLa : a ∈ L := by
    rw [hL]
    exact (Algebra.adjoin_le (S := (ℚ_[p]⟮u⟯).toSubalgebra))
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ u)) hau
  let aL : L := ⟨a, hLa⟩
  have hdeg : Module.finrank ℚ_[p] L = 2 :=
    TauCeti.finrank_unramifiedExtension_of_isPrimitiveRoot (by decide) hu'
  have hp : (Module.finrank ℚ_[p] L).Prime := hdeg.symm ▸ Nat.prime_two
  have haL : ℚ_[p]⟮aL⟯ = ⊤ := by
    let : IsSimpleOrder (IntermediateField ℚ_[p] L) := IntermediateField.isSimpleOrder_of_finrank_prime _ _ hp
    refine (eq_bot_or_eq_top (ℚ_[p]⟮aL⟯)).resolve_left fun hb => ha ?_
    have hm : aL ∈ (⊥ : IntermediateField ℚ_[p] L) :=
      hb ▸ IntermediateField.mem_adjoin_simple_self _ aL
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    exact ⟨c, congrArg Subtype.val hc⟩
  have he : (ℚ_[p]⟮aL⟯).map L.val = ℚ_[p]⟮a⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← he, haL, IntermediateField.map_top, IntermediateField.fieldRange_val, hL]
  exact IntermediateField.mem_adjoin_simple_self _ _

private theorem defined_shimuraLine_mem_range {E C : Type} [Field E] [Field C]
    (f : E →+* C) (a : C) (h : FlagDefinedOver f (shimuraLine a)) : a ∈ Set.range f := by
  obtain ⟨D, hD⟩ := (flagDefinedOver_iff _ _).mp h
  have hne : ( ![a, 1] : Fin 2 → C) ≠ 0 :=
    fun h => one_ne_zero (congrFun h 1)
  have hDne : D ≠ ⊥ := by
    intro hbot
    have hx : ( ![a, 1] : Fin 2 → C) ∈ extendFlag f D := hD.symm ▸
      Submodule.subset_span (Set.mem_singleton _)
    rw [extendFlag, hbot, Submodule.bot_coe, Set.image_singleton] at hx
    have hz : (f ∘ (0 : Fin 2 → E)) = 0 := funext fun _ => map_zero f
    rw [hz, Submodule.span_zero_singleton, Submodule.mem_bot] at hx
    exact hne hx
  obtain ⟨u, hu, hu₀⟩ := (D.ne_bot_iff).mp hDne
  have hv : f ∘ u ∈ shimuraLine a := hD ▸ Submodule.subset_span ⟨u, hu, rfl⟩
  rw [shimuraLine_def, Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  have hc₀ : c ≠ 0 := by
    intro hc₀
    apply hu₀
    rw [hc₀, zero_smul] at hc
    exact funext fun i => f.injective ((congrFun hc i).symm.trans (map_zero f).symm)
  have hzero : c * a = f (u 0) := congrFun hc 0
  have hone : c = f (u 1) := by
    simpa only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_one, Function.comp_apply]
      using congrFun hc 1
  refine ⟨u 0 / u 1, ?_⟩
  rw [map_div₀, ← hzero, ← hone, mul_comm, mul_div_cancel_right₀ _ hc₀]

end

/-- Paper: Complete IV.2.9.2, p. 439. The line of an unramified quadratic
generator is not defined over the totally ramified first cyclotomic field. -/
theorem unramified_not_cyclotomic (U : ShimuraUntilt ℓ) (a : ℂ_[p])
    (ha : UnramifiedQuadraticGenerator p a) :
    U.embed a ∉ Set.range U.cyclotomic ∧
    ¬ FlagDefinedOver U.cyclotomic (shimuraLine (U.embed a)) := by
  have h : U.embed a ∉ Set.range U.cyclotomic := by
    rintro ⟨x, hx⟩
    obtain ⟨ha₀, u, hu, hau⟩ := ha
    have hx' : ℓ.k.ι x = a := U.embed.injective hx
    have hadj : IntermediateField.adjoin ℚ_[p] {a} ≤ ℓ.k.ι.fieldRange :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨x, hx'⟩)
    obtain ⟨w, hw⟩ := hadj (quadratic_generator_contains_root a u ha₀ hu hau)
    exact primitive_unramified_not_in_first U w (hw.symm ▸ hu)
  exact ⟨h, fun hD => h (defined_shimuraLine_mem_range _ _ hD)⟩

/-- Paper: Complete IV.2.9.2, p. 439. Choose b and a framing by the
classification of bundles [SW2, Theorem 13.5.4]. This very point occurs
in the matrix family but not under the first-divisor Hodge specialization. -/
theorem quadratic_family_only (U : ShimuraUntilt ℓ) (a : ℂ_[p])
    (ha : UnramifiedQuadraticGenerator p a) :
    ∃ y : ShimuraPoint ℓ 2, y.U = U ∧ y.d = 1 ∧
      y.flag = shimuraLine (y.U.embed a) ∧ (¬ ∃ X, y.FromIntegral X) ∧
      ∃ (B : MatrixParameters ℤ₀ Unit 2) (A : (fixedShtukaDiagram M.G B.R).GLProd 2),
        A x₁[ℓ] = liftedComparison M.G x₁[ℓ] (B.U ()) (B.V ()) y.D.μ ∧
        (∀ x, x ≠ x₁[ℓ] → A x = 1) ∧ y.prescribed.Realized B A () y.D.μ := by sorry

section

open scoped nonZeroDivisors
open Matrix

-- Reduction modulo the leg can be checked on Witt vectors after clearing a power of p.
private theorem leg_residue_kernel (Z : LegTest p) (r : Z.R →+* ℂ_[p])
    (i : Z.O →+* ℂ_[p]) (hi : Function.Injective i)
    (h : r.comp Z.inc = i.comp (WittVector.fontaineTheta Z.O p)) :
    RingHom.ker r = Ideal.span {Z.inc Z.ξ} := by
  have hw (a) : r (Z.inc a) = 0 ↔ Z.ξ ∣ a := by
    rw [← RingHom.comp_apply, h, RingHom.comp_apply, map_eq_zero_iff _ hi,
      ← RingHom.mem_ker, Z.kernel, Ideal.mem_span_singleton]
  have hle : Ideal.span {Z.inc Z.ξ} ≤ RingHom.ker r :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ((hw _).mpr dvd_rfl)))
  refine le_antisymm (fun x hx => ?_) hle
  let A := WittVector p (PreTilt Z.O p)
  let L := Localization.Away (p : A)
  let j := algebraMap A L
  let I := (Ideal.span {Z.ξ}).map j
  obtain ⟨e, he⟩ := Z.completion
  let g := e.toRingHom.comp (algebraMap L (AdicCompletion I L))
  have hg (a) : g (j a) = Z.inc a := he a
  have fg : I.FG := by
    rw [show I = Ideal.span {j Z.ξ} by simp only [I, Ideal.map_span, Set.image_singleton]]
    exact Submodule.fg_span_singleton _
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg 1 (e.symm x)
  have hd : x - g y ∈ Ideal.span {Z.inc Z.ξ} := by
    have hm := Ideal.mem_map_of_mem e.toRingHom hy
    simp only [I, pow_one, Ideal.map_span, Set.image_singleton,
      map_sub, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply] at hm
    rw [← hg]
    exact hm
  have hgy : r (g y) = 0 := by
    have hs := RingHom.mem_ker.mp (hle hd)
    rw [map_sub, RingHom.mem_ker.mp hx, zero_sub, neg_eq_zero] at hs
    exact hs
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : A) y
  have heq : g y * g (j p) ^ m = Z.inc a := by
    rw [← map_pow, ← map_mul, ha, hg]
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := L) (p : A)).map g
  have ha' := (hw a).mp (by rw [← heq, map_mul, hgy, zero_mul])
  apply ((Ideal.span {Z.inc Z.ξ}).sub_mem_iff_left ?_).mp hd
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow m), mul_comm, heq, Ideal.mem_span_singleton]
  exact map_dvd _ ha'

private theorem leg_dvr (Z : LegTest p) [IsDomain Z.R]
    (hm : (Ideal.span {Z.inc Z.ξ}).IsMaximal) :
    IsDiscreteValuationRing Z.R ∧ IsFractionRing Z.R Z.K := by
  let t := Z.inc Z.ξ
  have := Z.separated
  have hp : Irreducible t := ((Ideal.span_singleton_prime Z.parameter.ne_zero).mp hm.isPrime).irreducible
  have : IsLocalRing Z.R := isLocalRing_of_isAdicComplete_maximal (Ideal.span {t})
  have hpow {x : Z.R} (hx : x ≠ 0) : ∃ m : ℕ, Associated (t ^ m) x := by
    have hfin : FiniteMultiplicity t x := by
      apply FiniteMultiplicity.not_iff_forall.not_right.mpr
      intro h
      exact hx (IsHausdorff.haus (I := Ideal.span {t}) inferInstance x fun n => by
        simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] using h n)
    obtain ⟨u, hu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have hunit : IsUnit u := by
      rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hm,
        Ideal.mem_span_singleton]
    exact ⟨_, hu ▸ associated_mul_unit_right _ u hunit⟩
  refine ⟨.ofHasUnitMulPowIrreducibleFactorization ⟨t, hp, fun hx => hpow hx⟩, ?_⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers t) (nonZeroDivisors Z.R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero) fun a ha => by
      obtain ⟨m, hu⟩ := hpow (nonZeroDivisors.ne_zero ha)
      exact ⟨t ^ m, ⟨m, rfl⟩, hu.symm.dvd⟩).mp inferInstance

-- Transport the ideal through the Witt equivalence as in ModuliSpecialization.
private theorem original_leg_ideal {P : DeRhamPeriods p} (C : PeriodPoint P) :
    (Ideal.span {P.inc P.ξ}).map C.plus.toRingHom = Ideal.span {C.test.inc C.test.ξ} := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  have hθ : (WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp P.witt.toRingHom = P.θ :=
    RingHom.ext fun a => (P.theta_spec a).symm
  have hP : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) =
      Ideal.span {P.witt P.ξ} := by
    have h := Ideal.map_comap_of_surjective P.witt.toRingHom P.witt.surjective
      (RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p))
    rw [RingHom.comap_ker, hθ, P.ker_theta, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  have hk := WittVector.map_mapEquiv_ker_fontaineTheta (p := p) C.integers
  rw [hP, C.test.kernel, Ideal.map_span, Set.image_singleton] at hk
  have hw := C.witt P.ξ
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hw, Ideal.map_span,
    Set.image_singleton]
  have hm : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
    RingHom.ext (PreTilt.mapEquiv_apply C.integers)
  simp only [RingEquiv.toRingHom_eq_coe] at hm
  simpa only [Ideal.map_span, Set.image_singleton, WittVector.mapEquiv_apply, hm] using
    congrArg (Ideal.map C.test.inc) hk

private theorem original_residue_surj {P : DeRhamPeriods p} (C : PeriodPoint P)
    (r : C.test.R →+* ℂ_[p])
    (ht : r.comp C.test.inc = ((𝓞_ℂ_[p]).subtype.comp C.integers.symm.toRingHom).comp
      (WittVector.fontaineTheta C.test.O p)) : Function.Surjective r := by
  let Z := C.test
  let := P.complete
  have : IsLocalization.Away (p : 𝓞_ℂ_[p]) ℂ_[p] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) _
  intro x
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : 𝓞_ℂ_[p]) x
  obtain ⟨w, hw⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (C.integers a)
  have hr : r (Z.inc w) = (a : ℂ_[p]) := by
    rw [← RingHom.comp_apply, ht, RingHom.comp_apply, hw]
    exact congrArg Subtype.val (C.integers.symm_apply_apply a)
  have hu : IsUnit (p : Z.R) := by
    let j := C.plus.toRingHom.comp (algebraMap ℚ_[p] P.B)
    rw [← map_natCast j]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero :
      (p : ℚ_[p]) ≠ 0)).map j
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hu.pow m)
  refine ⟨Z.inc w * b, ?_⟩
  rw [map_mul, hr, ← show algebraMap 𝓞_ℂ_[p] ℂ_[p] a = (a : ℂ_[p]) from rfl, ← ha,
    map_natCast, mul_assoc, ← map_natCast r, ← map_pow, ← map_mul, hb, map_one, mul_one]

private theorem original_untilt (ℓ : FirstDivision M p) : Nonempty (ShimuraUntilt ℓ) := by
  let P := ℓ.P
  let C := ℓ.C
  let Z := C.test
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  let i := (𝓞_ℂ_[p]).subtype.comp C.integers.symm.toRingHom
  let r := P.res.toRingHom.comp C.plus.symm.toRingHom
  have hi : Function.Injective i := Subtype.val_injective.comp C.integers.symm.injective
  have ht : r.comp Z.inc = i.comp (WittVector.fontaineTheta Z.O p) := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := (P.witt.trans (WittVector.mapEquiv (PreTilt.mapEquiv p C.integers))).surjective x
    have hm : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
      RingHom.ext (PreTilt.mapEquiv_apply C.integers)
    simp only [RingEquiv.toRingHom_eq_coe] at hm
    simp only [RingEquiv.trans_apply, WittVector.mapEquiv_apply, hm, RingHom.comp_apply,
      WittVector.theta_natural, r, i, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, C.integers.symm_apply_apply,
      AlgHom.toRingHom_eq_coe, ValuationSubring.coe_subtype, Z]
    have hw := (congrArg C.plus.symm (C.witt a).symm).trans (C.plus.symm_apply_apply _)
    exact (congrArg P.res hw).trans ((P.reduce_inc a).trans (congrArg Subtype.val (P.theta_spec a)))
  have hs := original_residue_surj C r ht
  have hk := leg_residue_kernel Z r i hi ht
  let : IsDomain Z.R := Function.Injective.isDomain
    (C.field.symm.toRingHom.comp (algebraMap Z.R Z.K)) (C.field.symm.injective.comp
      (IsLocalization.injective Z.K (Submonoid.powers_le.mpr
        (isRegular_iff_mem_nonZeroDivisors.mp Z.parameter))))
  obtain ⟨hd, hf⟩ := leg_dvr Z (hk ▸ RingHom.ker_isMaximal_of_surjective r hs)
  have hparam := original_leg_ideal C
  rw [Ideal.map_span, Set.image_singleton] at hparam
  refine ⟨{ Z := Z, geom := C.geometric, b := 𝟙 Z, C := ℂ_[p], embed := RingHom.id _,
            isometry := fun _ => rfl, integral := i, faithful := hi, plus := ?_,
            base := ?_, red := r, onto := hs, kernel := hk, theta := ht, square := ?_,
            parameter := Ideal.span_singleton_eq_span_singleton.mp hparam,
            dvr := hd, fraction := hf }⟩
  · intro x
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one,
      ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v),
      (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le,
      Valuation.restrict_le_one_iff, ← Valuation.mem_valuationSubring_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact (C.integers.symm a).property
    · intro hx
      exact ⟨C.integers ⟨x, hx⟩, congrArg Subtype.val (C.integers.symm_apply_apply _)⟩
  · exact fun x => congrArg Subtype.val (C.integers.symm_apply_apply x)
  · exact RingHom.ext fun x => congrArg P.res (C.plus.symm_apply_apply x)

private def switchAxes (R : Type) [CommRing R] : GL (Fin 2) R where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem switchAxes_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) :
    map f (switchAxes R) = switchAxes T := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    (first | exact map_zero f | exact map_one f)

private theorem diagonal_map_unit {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (u : Rˣ) (a : Fin n → ℤ) :
    map f (legDiagonal u a) = legDiagonal (Units.map f.toMonoidHom u) a := by
  apply Units.ext
  change (Matrix.diagonal (fun i => (u ^ a i).val)).map f =
    Matrix.diagonal (fun i => ((Units.map f.toMonoidHom u) ^ a i).val)
  rw [Matrix.diagonal_map (map_zero f)]
  congr 1
  funext i
  rw [← map_zpow]
  rfl

private theorem diagonal_mul_unit {T : Type} [CommRing T] (u v : Tˣ) (a : Fin n → ℤ) :
    legDiagonal (u * v) a = legDiagonal u a * legDiagonal v a := by
  apply Units.ext
  simp only [legDiagonal, Units.val_mul, mul_zpow, Matrix.diagonal_mul_diagonal]

-- The argument for the degree-one chart in LocalSpaces applies to every leg map.
private theorem pull_leg_unit {Z W : LegTest p} (f : LegMap W Z) :
    ∃ u : W.Rˣ, f.dR (Z.inc Z.ξ) = u.val * W.inc W.ξ := by
  have h := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at h
  have h' := congrArg (Ideal.map W.inc) h
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h'
  have he : f.dR (Z.inc Z.ξ) = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  rw [← he] at h'
  have h₁ : f.dR (Z.inc Z.ξ) ∈ Ideal.span {W.inc W.ξ} :=
    h'.symm ▸ Ideal.mem_span_singleton_self _
  have h₂ : W.inc W.ξ ∈ Ideal.span {f.dR (Z.inc Z.ξ)} :=
    h' ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h₁
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h₂
  have hm : W.inc W.ξ * (u * v) = W.inc W.ξ * 1 := by
    rw [mul_one, ← mul_assoc, ← hu, ← hv]
  have huv : u * v = 1 := W.parameter.left hm
  exact ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _)⟩

-- Fontaine's period on one summand and the identity on the other give
-- a modification of type (1,0). Switch the source axes to place its line at (0,1).
private theorem split_chart (Y : LegCurve p) (U : ShimuraUntilt ℓ) :
    ∃ (D : ShtukaDatum p 2) (z : LocalShtukaChart Y D U.Z) (v : U.Z.Rˣ),
      D.μ = shimuraMu 2 1 ∧
      map (Y.expand U.Z) z.β = legDiagonal
        (Units.map (algebraMap U.Z.R U.Z.K).toMonoidHom v * U.Z.uniformizer) D.μ *
        switchAxes U.Z.K := by
  let Z := U.Z
  obtain ⟨t, v, ht, hv⟩ := Y.fontaineT Z U.geom
  let q : Q₀[p]ˣ := Units.mk0 (p : Q₀[p]) (WittVector.FractionRing.p_ne_zero p _)
  let a := shimuraMu 2 1
  let D : ShtukaDatum p 2 := ⟨legDiagonal q⁻¹ a, a, (shimuraMu_bound (n := 2) 1).1.1⟩
  let B := legDiagonal t a * switchAxes (Y.M Z)
  have hexp : map (Y.expand Z) B = legDiagonal
      (Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer) a * switchAxes Z.K := by
    have he : Units.map (Y.expand Z).toMonoidHom t =
        Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer := by
      apply Units.ext
      exact hv.trans (map_mul _ _ _)
    rw [map_mul, diagonal_map_unit, he, switchAxes_map]
  refine ⟨D, ⟨B, ?_, ?_⟩, v, rfl, hexp⟩
  · have ht' : Units.map (Y.φ Z).toRingHom.toMonoidHom t =
        Units.map (Y.coeff Z).toMonoidHom q * t := Units.ext ht
    dsimp only [D, B]
    rw [map_mul, diagonal_map_unit, diagonal_map_unit, switchAxes_map, ht',
      map_inv, ← mul_assoc, ← diagonal_mul_unit, inv_mul_cancel_left]
  · intro W _ f
    obtain ⟨u, hu⟩ := pull_leg_unit f
    let w := Units.map f.dR.toMonoidHom v * u
    have he : Units.map f.punct.toMonoidHom
        (Units.map (algebraMap Z.R Z.K).toMonoidHom v * Z.uniformizer) =
        Units.map (algebraMap W.R W.K).toMonoidHom w * W.uniformizer := by
      apply Units.ext
      change f.punct (algebraMap Z.R Z.K v.val * Z.uniformizer.val) =
        algebraMap W.R W.K (f.dR v.val * u.val) * W.uniformizer.val
      rw [LegTest.uniformizer, LegTest.uniformizer, IsUnit.unit_spec, IsUnit.unit_spec,
        ← map_mul, ← RingHom.comp_apply, f.square, RingHom.comp_apply,
        map_mul f.dR, hu, ← map_mul, mul_assoc]
    refine ⟨a, legDiagonal w a, switchAxes W.R, LegBound.refl D.dominant, ?_⟩
    rw [hexp, map_mul, diagonal_map_unit, he, diagonal_mul_unit, switchAxes_map,
      diagonal_map_unit, switchAxes_map]

private theorem zero_line_rank (F : Type) [Field F] :
    Module.finrank F (shimuraLine (0 : F)) = 1 := by
  rw [shimuraLine_def]
  exact finrank_span_singleton (fun h => one_ne_zero (congrFun h 1))

private theorem zero_line_extend {E F : Type} [Field E] [Field F] (f : E →+* F) :
    extendFlag f (shimuraLine 0) = shimuraLine 0 := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [shimuraLine_def, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨![0,1], ?_, ?_⟩
    · rw [shimuraLine_def]
      exact Submodule.mem_span_singleton_self _
    · funext i
      fin_cases i <;> simp
  · rw [extendFlag_finrank, zero_line_rank, zero_line_rank]

private theorem zero_line_point (U : ShimuraUntilt ℓ) :
    ∃ y : ShimuraPoint ℓ 2, y.d = 1 ∧ y.flag = shimuraLine 0 := by
  obtain ⟨Y, _, hY⟩ := minuscule_local_shimura p
  obtain ⟨D, z, v, hD, hz⟩ := split_chart Y U
  obtain ⟨S, _⟩ := hY 2 D 1 hD
  obtain ⟨K, hK⟩ := integralLevel_exists p 2
  let y : ShimuraPoint ℓ 2 := ⟨U, Y, D, 1, hD, K, hK, S K, z⟩
  refine ⟨y, rfl, Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · rw [shimuraLine_def, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨![0,1], ?_, ?_⟩
    · funext i
      fin_cases i <;> simp
    · rw [inverseLegLattice, Set.mem_ofPred_eq, gl_toLinearEquiv_apply]
      dsimp only [y]
      rw [hz, hD, GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      intro i
      have hv : (switchAxes U.Z.K).val *ᵥ (algebraMap U.Z.R U.Z.K ∘ ![0,1]) = ![1,0] := by
        funext j
        fin_cases j <;> simp [switchAxes, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hv]
      fin_cases i
      · refine ⟨v.val, ?_⟩
        simp [legDiagonal, Matrix.mulVec_diagonal, shimuraMu_def, mul_assoc]
      · exact ⟨0, by simp [legDiagonal, Matrix.mulVec_diagonal]⟩
  · rw [zero_line_rank, (arithmetic_line y).2.2.1]
    rfl

end

/-- Paper: Complete IV.2.9.2, p. 439. Joint rank-two tests of both
sides of the image criterion, with nonconstant flags and a nontrivial lift. -/
theorem integral_image_witness (p : ℕ) [Fact p.Prime] :
    ∃ (M : MultiplicativeBase) (ℓ : FirstDivision M p) (a : ℂ_[p])
      (y z : ShimuraPoint ℓ 2) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2),
      UnramifiedQuadraticGenerator p a ∧ y.d = 1 ∧ z.d = 1 ∧
      y.flag = shimuraLine 0 ∧ y.flag ≠ ⊥ ∧ y.flag ≠ ⊤ ∧
      y.FromIntegral X ∧ FlagDefinedOver y.U.cyclotomic y.flag ∧
      z.flag = shimuraLine (z.U.embed a) ∧ ¬ FlagDefinedOver z.U.cyclotomic z.flag ∧
      (¬ ∃ X', z.FromIntegral X') ∧
      ∃ V, ArithmeticLift ℓ (n := 2) 1 (shimuraLine 0) V ∧
        arithmeticMatrix ℓ 1 V ≠ 1 := by
  obtain ⟨M, hM⟩ := firstDivision_exists
  obtain ⟨ℓ⟩ := hM p
  obtain ⟨U⟩ := original_untilt ℓ
  have hp : p.Prime := Fact.out
  have hN : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (by decide))
  let : NeZero ((p ^ 2 - 1 : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hN⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ 2 - 1)
  have hgen : UnramifiedQuadraticGenerator p a := by
    refine ⟨?_, a, ha, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    rintro ⟨b, rfl⟩
    exact primitive_unramified_not_in_first U (algebraMap ℚ_[p] ℓ.k.E b)
      (by rw [ℓ.k.ι.commutes]; exact ha)
  obtain ⟨z, _, dz, hz, hnz, _⟩ := quadratic_family_only U a hgen
  obtain ⟨y, dy, hy⟩ := zero_line_point U
  have hdef : FlagDefinedOver y.U.cyclotomic y.flag :=
    ⟨_, (zero_line_extend y.U.cyclotomic).trans hy.symm⟩
  obtain ⟨X, hX⟩ := (integral_shimura_image y).mpr hdef
  obtain ⟨V, hV⟩ := arithmetic_lift ℓ (n := 2) 1 (shimuraLine 0) (zero_line_rank _)
  refine ⟨M, ℓ, a, y, z, X, hgen, dy, dz, hy, ?_, ?_, hX, hdef, hz,
    fun h => hnz ((integral_shimura_image z).mpr h), hnz, V, hV, ?_⟩
  · intro h
    have hr := (arithmetic_line y).2.2.1
    rw [h, dy, finrank_bot] at hr
    exact zero_ne_one hr
  · intro h
    have hr := (arithmetic_line y).2.2.1
    rw [h, dy, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
    exact absurd hr (by decide)
  · intro h
    have hk := hV.2.2
    have hone : Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℓ.k.E) = LinearMap.id :=
      Matrix.mulVecLin_one
    rw [h, Matrix.map_one ℓ.k.red (map_zero _) (map_one _), hone, LinearMap.ker_id] at hk
    have hr := zero_line_rank ℓ.k.E
    rw [← hk, finrank_bot] at hr
    exact zero_ne_one hr

end Masullo.PartIV.Shtukas
