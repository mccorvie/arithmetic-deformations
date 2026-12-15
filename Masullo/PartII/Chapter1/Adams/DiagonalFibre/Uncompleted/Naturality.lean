module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre.Uncompleted
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Naturality of the prime-power special fibre

Complete, Lemma II.1.3.3.1, pp. 145–146, lines 12147–12153.
The substitutions here are the chart refinements and position maps of ADIV v1,
Definition 3.1.3. We retain the map on actual fractions from the construction
in `Sec3b` and compare its completion with the existing envelope map.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {C D : DiagonalChart f} {a b : SimplexCategory} (N : Normalization G)

section

private theorem openScalars_comp_res (g : C.Refines D) :
    (X.presheaf.map (homOfLE g.subset).op).hom.comp (openScalars f C.U) = openScalars f D.U := by
  ext x
  dsimp only [openScalars, RingHom.comp_apply]
  change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE g.subset).op) x = _
  rw [← X.presheaf.map_comp]
  rfl

private theorem evaluation_comp_substitution (g : C.Refines D) (θ : a ⟶ b) :
    (D.evaluation b.len).comp (substitution g θ).toRingHom =
      (X.presheaf.map (homOfLE g.subset).op).hom.comp (C.evaluation a.len) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substitution, MvPolynomial.rename_C, evaluation, MvPolynomial.eval₂Hom_C]
    exact (DFunLike.congr_fun (openScalars_comp_res g) (Ideal.Quotient.mk G.I x)).symm
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substitution, MvPolynomial.rename_X, evaluation, MvPolynomial.eval₂Hom_X']

private theorem kernel_le_comap_substitution (g : C.Refines D) (θ : a ⟶ b) :
    C.kernel a.len ≤ (D.kernel b.len).comap (substitution g θ).toRingHom := by
  intro x hx
  rw [Ideal.mem_comap, kernel, RingHom.mem_ker]
  have h := DFunLike.congr_fun (evaluation_comp_substitution g θ) x
  simp only [RingHom.comp_apply] at h
  rw [h, RingHom.mem_ker.mp hx, map_zero]

private theorem adams_algebraMap_poly {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (n : ℕ) (x : A) :
    L.lambda.adams n (algebraMap A P x) = algebraMap A P (G.lambda.adams n x) := by
  let m : TauCeti.PreLambdaHom G.lambda L.lambda :=
    { toRingHom := algebraMap A P
      map_lambda' := fun i y => (L.map_lambda i y).symm }
  exact (m.map_adams n x).symm

private theorem substitution_comm_adams (g : C.Refines D) (θ : a ⟶ b) {n : ℕ} (hn : n ≠ 0) :
    (substitution g θ).toRingHom.comp ((C.polynomialLambda a.len N).special.adamsRingHom hn) =
      ((D.polynomialLambda b.len N).special.adamsRingHom hn).comp (substitution g θ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
    change substitution g θ ((C.polynomialLambda a.len N).lambda.adams n (algebraMap A _ x)) =
      (D.polynomialLambda b.len N).lambda.adams n (substitution g θ (algebraMap A _ x))
    rw [adams_algebraMap_poly, AlgHom.commutes, AlgHom.commutes, adams_algebraMap_poly]
  · intro i
    let n' : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
    have hC := (C.lambda_exists a.len N).exists.choose_spec n' i
    have hD := (D.lambda_exists b.len N).exists.choose_spec n'
      (θ.toOrderHom i.1, ⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val, g.members _ i.2.property⟩)
    change substitution g θ ((C.polynomialLambda a.len N).lambda.adams n'.val (MvPolynomial.X i)) =
      (D.polynomialLambda b.len N).lambda.adams n'.val (substitution g θ (MvPolynomial.X i))
    rw [polynomialLambda, polynomialLambda, hC, map_pow, substitution, MvPolynomial.rename_X, hD]

private theorem substitution_adams_apply (g : C.Refines D) (θ : a ⟶ b) (p : Nat.Primes)
    (x : MvPolynomial (Fin (a.len + 1) × C.V) A) :
    substitution g θ ((C.polynomialLambda a.len N).lambda.adams p.val x) =
      (D.polynomialLambda b.len N).lambda.adams p.val (substitution g θ x) := by
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] using
    DFunLike.congr_fun (substitution_comm_adams N g θ p.property.ne_zero) x

private theorem algHom_preserves_primeDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) (p : Nat.Primes) :
    N.primeDenoms P₁ p ≤ (N.primeDenoms P₂ p).comap φ.toRingHom := by
  rw [Normalization.primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₂ p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    exact (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
      (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem algHom_preserves_allDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) :
    N.allDenoms P₁ ≤ (N.allDenoms P₂).comap φ.toRingHom := by
  rintro _ ⟨d, hd, rfl⟩
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change φ (algebraMap A P₁ d) ∈ N.allDenoms P₂
  rw [AlgHom.commutes]
  exact ⟨d, hd, rfl⟩

private theorem prime_cast_isUnit {P : Type u} [CommRing P] [Algebra A P]
    (p : Nat.Primes) : IsUnit (p.val : Localization (N.primeDenoms P p)) := by
  rw [← map_natCast (algebraMap P (Localization (N.primeDenoms P p)))]
  exact IsLocalization.map_units (M := N.primeDenoms P p) _
    ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p) (Submonoid.mem_powers _)⟩

private theorem localized_frobenius {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (p : Nat.Primes) [Fact p.val.Prime] (x : P) :
    @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P p)) _ _
      (N.localizedDelta L p) (algebraMap P _ x) =
      algebraMap P _ (L.lambda.adams p.val x) := by
  simp only [TauCeti.DeltaRing.frobenius_apply]
  exact ((N.existsUnique_localizedDelta L p).exists.choose_spec x).symm

-- On the p-localization one can check δ-compatibility on Frobenius and then on P.
private theorem substitution_delta (g : C.Refines D) (θ : a ⟶ b) (p : Nat.Primes) :
    let σ : Localization (N.primeDenoms (MvPolynomial (Fin (a.len + 1) × C.V) A) p) →+*
        Localization (N.primeDenoms (MvPolynomial (Fin (b.len + 1) × D.V) A) p) :=
      IsLocalization.map _ (substitution g θ).toRingHom
        (algHom_preserves_primeDenoms N (substitution g θ) p)
    ∀ z, σ ((N.localizedDelta (C.polynomialLambda a.len N) p).delta z) =
      (N.localizedDelta (D.polynomialLambda b.len N) p).delta (σ z) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let P₁ := MvPolynomial (Fin (a.len + 1) × C.V) A
  let P₂ := MvPolynomial (Fin (b.len + 1) × D.V) A
  let L₁ := C.polynomialLambda a.len N
  let L₂ := D.polynomialLambda b.len N
  let h := algHom_preserves_primeDenoms N (substitution g θ) p
  let _ := N.localizedDelta L₁ p
  let _ := N.localizedDelta L₂ p
  intro σ
  have hf := (TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
    (prime_cast_isUnit (P := P₂) N p).isRegular σ).mpr (by
      apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply]
      rw [localized_frobenius N L₁, IsLocalization.map_eq h, IsLocalization.map_eq h,
        localized_frobenius N L₂]
      exact congrArg (algebraMap P₂ _) (substitution_adams_apply N g θ p x))
  exact hf.map_delta

private theorem substitution_map_primeFractions (g : C.Refines D) (θ : a ⟶ b) (p : Nat.Primes) :
    ∀ z ∈ N.primeFractions (C.polynomialLambda a.len N) (C.kernel a.len) p,
      IsLocalization.map (Localization (N.primeDenoms _ p)) (substitution g θ).toRingHom
        (algHom_preserves_primeDenoms N (substitution g θ) p) z ∈
        N.primeFractions (D.polynomialLambda b.len N) (D.kernel b.len) p := by
  set P₁ := MvPolynomial (Fin (a.len + 1) × {v // v ∈ C.V}) A
  set P₂ := MvPolynomial (Fin (b.len + 1) × {v // v ∈ D.V}) A
  set L₁ := C.polynomialLambda a.len N
  set L₂ := D.polynomialLambda b.len N
  set σ := substitution g θ
  set hpres := algHom_preserves_primeDenoms N σ p
  set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
    IsLocalization.map _ σ.toRingHom hpres
  have hfrac (x : P₁) : σp (N.fraction L₁ p x) = N.fraction L₂ p (σ x) := by
    rw [Normalization.fraction, Normalization.fraction, Localization.mk_eq_mk',
      Localization.mk_eq_mk', IsLocalization.map_mk' hpres]
    exact congrArg₂ (IsLocalization.mk' (Localization (N.primeDenoms P₂ p)))
      (substitution_adams_apply N g θ p x) (Subtype.ext (σ.commutes _))
  intro z hz
  rw [Normalization.primeFractions, Algebra.mem_sInf]
  rintro T ⟨hTfrac, hTdelta⟩
  let B : Subalgebra P₁ (Localization (N.primeDenoms P₁ p)) :=
    { (T.toSubring.comap σp) with
      algebraMap_mem' := fun x => by
        change σp (algebraMap P₁ _ x) ∈ T
        rw [IsLocalization.map_eq hpres]
        exact T.algebraMap_mem _ }
  have hB : N.primeFractions L₁ (C.kernel a.len) p ≤ B := by
    rw [Normalization.primeFractions]
    refine sInf_le ⟨?_, ?_⟩
    · intro x hx
      change σp (N.fraction L₁ p x) ∈ T
      rw [hfrac x]
      exact hTfrac (σ x) (kernel_le_comap_substitution g θ hx)
    · intro y hy
      change σp ((N.localizedDelta L₁ p).delta y) ∈ T
      rw [substitution_delta N g θ p y]
      exact hTdelta (σp y) hy
  exact hB hz

end

local notation "P₁" => MvPolynomial (Fin (a.len + 1) × C.V) A
local notation "P₂" => MvPolynomial (Fin (b.len + 1) × D.V) A
local notation "F₁" => N.fractions (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "F₂" => N.fractions (D.polynomialLambda b.len N) (D.kernel b.len)

section

private theorem substitution_fractions_mem (g : C.Refines D) (θ : a ⟶ b) :
    ∀ z ∈ F₁, IsLocalization.map (Localization (N.allDenoms P₂)) (substitution g θ).toRingHom
      (algHom_preserves_allDenoms N (substitution g θ)) z ∈ F₂ := by
  set σ := substitution g θ
  set hall := algHom_preserves_allDenoms N σ
  set σall : Localization (N.allDenoms P₁) →+* Localization (N.allDenoms P₂) :=
    IsLocalization.map _ σ.toRingHom hall
  let B : Subalgebra P₁ (Localization (N.allDenoms P₁)) :=
    { ((F₂).toSubring.comap σall) with
      algebraMap_mem' := fun x => by
        change σall (algebraMap P₁ _ x) ∈ F₂
        rw [IsLocalization.map_eq hall]
        exact (F₂).algebraMap_mem _ }
  have hle : F₁ ≤ B := by
    rw [Normalization.fractions]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨p, rfl⟩, z, hz, rfl⟩
    change σall (N.includeLocalization p z) ∈ F₂
    set hpres := algHom_preserves_primeDenoms N σ p
    set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
      IsLocalization.map _ σ.toRingHom hpres
    have hcomm : σall.comp (N.includeLocalization (P := P₁) p) =
        (N.includeLocalization (P := P₂) p).comp σp := by
      apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, Normalization.includeLocalization]
      rw [IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq hall,
        IsLocalization.map_eq hpres, IsLocalization.map_eq (N.primeDenoms_le p)]
      rfl
    rw [show σall (N.includeLocalization p z) = N.includeLocalization p (σp z) from
      DFunLike.congr_fun hcomm z]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨p, σp z, substitution_map_primeFractions N g θ p z hz, rfl⟩)
  exact fun z hz => hle hz

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Polynomial substitution acts on the prime-power
algebras before completion. At each prime, the map of localizations carries initial
fractions to initial fractions and commutes with that prime's δ-operation (p. 146). -/
def fractionMap (g : C.Refines D) (θ : a ⟶ b) : F₁ →ₐ[A] F₂ :=
  let σ := substitution g θ
  let h := algHom_preserves_allDenoms N σ
  let k : Localization (N.allDenoms P₁) →+* Localization (N.allDenoms P₂) :=
    IsLocalization.map _ σ.toRingHom h
  { toFun := fun x => ⟨k x.val, substitution_fractions_mem N g θ _ x.property⟩
    map_zero' := Subtype.ext (map_zero k)
    map_one' := Subtype.ext (map_one k)
    map_add' := fun x y => Subtype.ext (map_add k x.val y.val)
    map_mul' := fun x y => Subtype.ext (map_mul k x.val y.val)
    commutes' := fun x => Subtype.ext ((IsLocalization.map_eq h (algebraMap A P₁ x)).trans
      (congrArg (algebraMap P₂ (Localization (N.allDenoms P₂))) (σ.commutes x))) }

/-- Substitution on actual fractions restricts to the prescribed polynomial map. -/
theorem fractionMap_polynomial (g : C.Refines D) (θ : a ⟶ b) :
    (fractionMap N g θ).toRingHom.comp (algebraMap P₁ F₁) =
      (algebraMap P₂ F₂).comp (substitution g θ).toRingHom := by
  refine RingHom.ext fun x => Subtype.ext ?_
  exact IsLocalization.map_eq (algHom_preserves_allDenoms N (substitution g θ)) x

section

private theorem fractionMap_ext {l m : F₁ →ₐ[A] F₂}
    (hp : l.toRingHom.comp (algebraMap P₁ F₁) = m.toRingHom.comp (algebraMap P₁ F₁)) :
    l = m := by
  apply AlgHom.toRingHom_injective
  apply C.fraction_ext a.len N hp
  rintro ⟨_, d, hd, rfl⟩
  change IsLeftRegular (m (algebraMap A F₁ d))
  rw [m.commutes]
  have hu := IsLocalization.map_units (M := N.allDenoms P₂) (Localization (N.allDenoms P₂))
    ⟨algebraMap A P₂ d, d, hd, rfl⟩
  intro x y hxy
  exact Subtype.ext (hu.isRegular.left (congrArg Subtype.val hxy))

private theorem substitution_id (C : DiagonalChart f) (a : SimplexCategory)
    (h : C.Refines C) :
    DiagonalChart.substitution h (𝟙 a) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [DiagonalChart.substitution, MvPolynomial.rename_X, AlgHom.coe_id, id_eq]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  have hid : (homOfLE h.subset).op = 𝟙 (Opposite.op C.U) := rfl
  rw [hid, X.presheaf.map_id]
  rfl

private theorem substitution_comp {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g : C.Refines D) (h : D.Refines E) (gh : C.Refines E)
    (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.substitution gh (θ₁ ≫ θ₂) =
      (DiagonalChart.substitution h θ₂).comp (DiagonalChart.substitution g θ₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [DiagonalChart.substitution, AlgHom.comp_apply, MvPolynomial.rename_X]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  have hcomp : (homOfLE gh.subset).op = (homOfLE g.subset).op ≫ (homOfLE h.subset).op := rfl
  rw [hcomp, X.presheaf.map_comp]
  rfl


end

/-- The identity substitution fixes every element of the prime-power algebra. -/
theorem fractionMap_id (C : DiagonalChart f) (a : SimplexCategory) :
    fractionMap N (refines_refl C) (𝟙 a) = AlgHom.id A _ := by
  apply fractionMap_ext N
  rw [fractionMap_polynomial, substitution_id]
  rfl

/-- Substitution on actual fractions commutes with composition of chart refinements
and order-preserving maps of positions. -/
theorem fractionMap_comp {E : DiagonalChart f} {c : SimplexCategory}
    (g : C.Refines D) (h : D.Refines E) (θ : a ⟶ b) (η : b ⟶ c) :
    fractionMap N (g.trans h) (θ ≫ η) = (fractionMap N h η).comp (fractionMap N g θ) := by
  apply fractionMap_ext N
  rw [fractionMap_polynomial, substitution_comp g h]
  symm
  refine RingHom.ext fun x => ?_
  exact (congrArg (fractionMap N h η) (RingHom.congr_fun (fractionMap_polynomial N g θ) x)).trans
    (RingHom.congr_fun (fractionMap_polynomial N h η) (substitution g θ x))

section

private theorem fractionIdeal_map (g : C.Refines D) (θ : a ⟶ b) :
    (N.fractionIdeal (C.polynomialLambda a.len N) (C.kernel a.len)).map
      (fractionMap N g θ).toRingHom = N.fractionIdeal (D.polynomialLambda b.len N) (D.kernel b.len) := by
  simp only [Normalization.fractionIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact congrArg G.I.map (fractionMap N g θ).comp_algebraMap

end

/-- The completion of substitution on fractions is the chart map of ADIV v1,
Definition 3.1.3. The comparison intertwines the canonical maps from F to E. -/
theorem fractionCompletion_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    (envelopeMap N g θ).toRingHom.comp (C.fractionCompletion a.len N) =
      (D.fractionCompletion b.len N).comp (fractionMap N g θ).toRingHom := by
  let t := fractionMap N g θ
  have ht := Ideal.map_le_iff_le_comap.mp (fractionIdeal_map N g θ).le
  let k : C.envelope a.len N →+* D.envelope b.len N := (AdicCompletion.mapₐ t ht).toRingHom
  have hk : k.comp (C.fractionCompletion a.len N) =
      (D.fractionCompletion b.len N).comp t.toRingHom :=
    RingHom.ext fun x => AdicCompletion.mapₐ_of t ht x
  have hp : k.comp (C.polynomialMap a.len N) =
      (D.polynomialMap b.len N).comp (substitution g θ).toRingHom := by
    rw [← C.fractionCompletion_comp, ← RingHom.comp_assoc, hk, RingHom.comp_assoc,
      fractionMap_polynomial, ← RingHom.comp_assoc, D.fractionCompletion_comp]
  let k' : C.envelope a.len N →ₐ[A] D.envelope b.len N :=
    { k with
      commutes' := fun x =>
        (RingHom.congr_fun hp (algebraMap A P₁ x)).trans
          (congrArg (D.polynomialMap b.len N) ((substitution g θ).commutes x)) }
  have he : k' = envelopeMap N g θ :=
    (envelopeMap_exists N g θ).unique hp (envelopeMap_exists N g θ).exists.choose_spec
  rw [← he]
  exact hk

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The special-fibre identification on fractions
is natural for chart refinements and changes of positions. On D, the map is the
PD morphism extending the reduced polynomial substitution (p. 146). -/
theorem fractionReduction_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    (pdMap_exists g θ).exists.choose.comp (C.fractionReduction a.len N) =
      (D.fractionReduction b.len N).comp (fractionMap N g θ).toRingHom := by
  exact (congrArg (fun k => RingHom.comp k (C.fractionCompletion a.len N))
    (reduction_natural N g θ)).trans
    (congrArg (D.reduction b.len N).comp (fractionCompletion_natural N g θ))

section

private theorem kernel_pow_substitution (g : C.Refines D) (θ : a ⟶ b)
    {r s : ℕ+} (h : s ≤ r) :
    C.kernel a.len ^ r.val ≤ (D.kernel b.len ^ s.val).comap (substitution g θ).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr
    (kernel_le_comap_substitution g θ)) r.val).trans (Ideal.pow_le_pow_right h)

end

/-- Polynomial substitution induces a map of rational jets, also allowing a
decrease of the order of truncation. -/
def jetSubstitution (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    ℚ ⊗[ℤ] (P₁ ⧸ C.kernel a.len ^ r.val) →+* ℚ ⊗[ℤ] (P₂ ⧸ D.kernel b.len ^ s.val) :=
  let q := Ideal.quotientMap _ (substitution g θ).toRingHom (kernel_pow_substitution g θ h)
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q.toIntAlgHom).toRingHom

/-- The jet map acts by the same substitution on polynomial representatives. -/
theorem jetSubstitution_comp (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    (jetSubstitution g θ h).comp (C.polynomialJet a.len r) =
      (D.polynomialJet b.len s).comp (substitution g θ).toRingHom := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, polynomialJet, jetSubstitution, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, RingHom.toIntAlgHom_coe,
    Ideal.quotientMap_mk]

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The rational jets of (II.1.3.3.1) commute with
the uncompleted substitutions, allowing truncation to order s ≤ r. -/
theorem fractionJet_natural (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    (D.fractionJet b.len N s).comp (fractionMap N g θ).toRingHom =
      (jetSubstitution g θ h).comp (C.fractionJet a.len N r) := by
  apply C.fraction_ext a.len N
  · rw [RingHom.comp_assoc, fractionMap_polynomial, ← RingHom.comp_assoc,
      D.fractionJet_comp, RingHom.comp_assoc, C.fractionJet_comp, jetSubstitution_comp]
  · intro t
    have ht := RingHom.congr_fun (C.fractionJet_comp a.len N r) t.val
    exact (congrArg (jetSubstitution g θ h) ht).symm ▸
      ((C.polynomialJet_denominator_isUnit a.len N r t).map (jetSubstitution g θ h)).isRegular.left

/-- The map on F sends Mᵣ to Mₛ for every s ≤ r, before any factorial weighting. -/
theorem fractionOrderIdeal_map (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    (C.fractionOrderIdeal a.len N r).map (fractionMap N g θ).toRingHom ≤
      D.fractionOrderIdeal b.len N s := by
  rw [Ideal.map_le_iff_le_comap, fractionOrderIdeal, fractionOrderIdeal, RingHom.comap_ker,
    fractionJet_natural N g θ h]
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

section Derived

open Crystalline CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

local notation "A₀" => A ⧸ G.I
local notation "D₁" => DividedPowerRing.carrier
  (DividedPowerEnvelope.object (pdEnvelope C a.len))
local notation "D₂" => DividedPowerRing.carrier
  (DividedPowerEnvelope.object (pdEnvelope D b.len))

-- A commuting square on ordinary tensor products induces one on derived reductions.
private theorem liftReduction_natural {M₁ M₂ : ModuleCat.{u} A} {T₁ T₂ : ModuleCat.{u} A₀}
    (φ : M₁ ⟶ M₂) (ψ : T₁ ⟶ T₂)
    (k₁ : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M₁ ⟶ T₁)
    (k₂ : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M₂ ⟶ T₂)
    (h : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map φ ≫ k₂ = k₁ ≫ ψ) :
    (derivedReduction G).map ((DerivedCategory.singleFunctor _ 0).map φ) ≫ liftReduction k₂ =
      liftReduction k₁ ≫ (DerivedCategory.singleFunctor _ 0).map ψ := by
  let q := Ideal.Quotient.mk G.I
  let E := ModuleCat.extendScalars.{u,u,u} q
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let T := DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0
  let τ := (totalDerivedExtensionScalars.{u,u,0} q).comparison
  let i := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom
  let α : S ⋙ derivedReduction G ⟶ E ⋙ T :=
    Functor.whiskerLeft (CochainComplex.singleFunctor (ModuleCat.{u} A) 0) τ ≫
      Functor.whiskerRight i DerivedCategory.Q
  have hα : (derivedReduction G).map (S.map φ) ≫ α.app M₂ =
      α.app M₁ ≫ T.map (E.map φ) := α.naturality φ
  have he {M : ModuleCat.{u} A} {U : ModuleCat.{u} A₀} (k : E.obj M ⟶ U) :
      liftReduction (G := G) k = α.app M ≫ T.map k := (Category.assoc _ _ _).symm
  rw [he, he, ← Category.assoc, hα, Category.assoc, Category.assoc,
    ← T.map_comp, ← T.map_comp, h]

/-- The ordinary PD map of `pdMap_exists`, bundled over the special-fibre ring. -/
@[expose] def pdSubstitution (g : C.Refines D) (θ : a ⟶ b) :
    letI : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
    letI : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
    D₁ →ₐ[A₀] D₂ :=
  letI : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
  letI : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
  { (pdMap_exists g θ).exists.choose with
    commutes' := fun x => by
      have h₁ := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp x
      have h₂ := RingHom.congr_fun (D.pdEnvelope b.len).algebraMap_comp x
      have h := RingHom.congr_fun (pdMap_exists g θ).exists.choose_spec.2 (MvPolynomial.C x)
      exact (congrArg (pdMap_exists g θ).exists.choose h₁.symm).trans
        (h.trans ((congrArg (D.pdEnvelope b.len).algebraMap.toRingHom
          (MvPolynomial.rename_C _ x)).trans h₂)) }

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The ordinary tensor comparison intertwines
extension of scalars of the substitution on F with the substitution on D. -/
theorem fractionTensorEquiv_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    letI : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
    letI : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
    let E := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)
    let k₁ : E.obj (ModuleCat.of A F₁) ⟶ ModuleCat.of A₀ D₁ :=
      (C.fractionTensorEquiv a.len N).toLinearEquiv.toModuleIso.hom
    let k₂ : E.obj (ModuleCat.of A F₂) ⟶ ModuleCat.of A₀ D₂ :=
      (D.fractionTensorEquiv b.len N).toLinearEquiv.toModuleIso.hom
    E.map (ModuleCat.ofHom (fractionMap N g θ).toLinearMap) ≫ k₂ =
      k₁ ≫ ModuleCat.ofHom (pdSubstitution g θ).toLinearMap := by
  let : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
  let : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
  intro E k₁ k₂
  let q := Ideal.Quotient.mk G.I
  apply ((ModuleCat.extendRestrictScalarsAdj q).homEquiv
    (ModuleCat.of A F₁) (ModuleCat.of A₀ D₂)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  ext x
  change D.fractionTensorEquiv b.len N (1 ⊗ₜ[A] fractionMap N g θ x) =
    (pdMap_exists g θ).exists.choose (C.fractionTensorEquiv a.len N (1 ⊗ₜ[A] x))
  rw [fractionTensorEquiv_one_tmul, fractionTensorEquiv_one_tmul]
  exact (RingHom.congr_fun (fractionReduction_natural N g θ) x).symm

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The identification F ⊗ᴸ[A] A₀ ≃ D in degree
zero is natural in the derived category of A₀-modules for the chart substitutions
described on p. 146. -/
theorem fractionDerivedFibre_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    letI : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
    letI : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0
    (derivedReduction G).map (S.map (ModuleCat.ofHom (fractionMap N g θ).toLinearMap)) ≫
        (D.fractionDerivedFibre b.len N).hom =
      (C.fractionDerivedFibre a.len N).hom ≫
        T.map (ModuleCat.ofHom (pdSubstitution g θ).toLinearMap) := by
  let : Algebra A₀ D₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
  let : Algebra A₀ D₂ := (D.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
  exact liftReduction_natural (G := G) (ModuleCat.ofHom (fractionMap N g θ).toLinearMap)
    (ModuleCat.ofHom (pdSubstitution g θ).toLinearMap)
    (C.fractionTensorEquiv a.len N).toLinearEquiv.toModuleIso.hom
    (D.fractionTensorEquiv b.len N).toLinearEquiv.toModuleIso.hom
    (fractionTensorEquiv_natural N g θ)

end Derived

end Masullo.ADIV.DiagonalChart
