module

public import Masullo.ArithmeticDeformations.II.Sec7f_ColumnRetraction
public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialColumn_Coefficients
public import Masullo.ArithmeticDeformations.II.Sec7f_StageHomotopy

/-!
# Polynomial coordinates on the distinguished column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
For the polynomial presentation of the distinguished copy the differences
from vertex zero give coordinates already on the ordinary PD envelope.
We complete with the joint factorial filtration of the coefficient ideal and
the new variables. No condition on the surjectivity of the presentation is needed.

The argument uses `VertexPresentation A` from the stage comparison to relate
the public tensor inclusions to `vertex`, whose definition in `Sec7f_Classical`
is not exposed. Only the residue calculation needs this identification.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct PiTensorProduct

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Power(" A "," n ")" => ⨂[ℤ] (_ : Fin ((n : ℕ) + 1)), A
local notation "Poly(" d ")" => MvPolynomial (Fin d) ℤ

section Diagonal

variable (A : SmoothZ) (n : ℕ)

section

private theorem tensor_extensionality {T : Type} [CommRing T] (f g : Power(A.obj,n) →+* T)
    (he : ∀ i x, f (tensorFactor A i x) = g (tensorFactor A i x)) : f = g := by
  let u (p : Power(A.obj,n) →+* T) : Power(A.obj,n) →ₐ[ℤ] T :=
    { p with commutes' := RingHom.congr_fun (RingHom.ext_int
        (p.comp (algebraMap ℤ (Power(A.obj,n)))) (algebraMap ℤ T)) }
  have h : u f = u g := PiTensorProduct.algHom_ext fun i => AlgHom.ext (he i)
  exact congrArg AlgHom.toRingHom h

/-- Collapse is multiplication on the tensor factors. Its kernel before
enveloping is the original diagonal ideal, since all vertices have the same
residue and the diagonal itself lifts to a map with zero PD ideal. -/
private theorem diagonal_kernel (hA : VertexPresentation A) :
    ∃ p : Power(A.obj,n) →+* A.obj, (∀ i x, p (tensorFactor A i x) = x) ∧
      RingHom.ker (diagonal A n) = RingHom.ker p := by
  let E := envelope A n
  obtain ⟨b, hb⟩ := exists_collapse A n
  let p : Power(A.obj,n) →+* A.obj := b.toRingHom.comp E.algebraMap.toRingHom
  have hv (i : Fin (n+1)) (x : A.obj) :
      E.algebraMap.toRingHom (tensorFactor A i x) = vertex A i x :=
    (RingHom.congr_fun (hA n i) x).symm
  have hp (i : Fin (n+1)) (x : A.obj) : p (tensorFactor A i x) = x :=
    (congrArg b.toRingHom (hv i x)).trans (hb i x)
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · intro x hx
    exact b.ideal_comp (Ideal.mem_map_of_mem _
      (E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)))
  · have h : (RingHom.ker (diagonal A n)).map (diagonal A n) ≤ (⊥ : Ideal A.obj) :=
      Ideal.map_le_iff_le_comap.mpr fun _ hx => RingHom.mem_ker.mp hx
    obtain ⟨f, hf⟩ := exists_lift E (botDPRing A.obj) (diagonal A n) h
    let q := Ideal.Quotient.mk E.object.ideal
    have he : q.comp E.algebraMap.toRingHom = (q.comp (vertex A 0)).comp p := by
      apply tensor_extensionality
      intro i x
      exact (congrArg q (hv i x)).trans ((vertex_mod i 0 x).trans
        (congrArg (q.comp (vertex A 0)) (hp i x).symm))
    intro x hx
    have hx' : E.algebraMap.toRingHom x ∈ E.object.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (RingHom.congr_fun he x).trans
        ((congrArg (q.comp (vertex A 0)) (RingHom.mem_ker.mp hx)).trans (map_zero _))
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun hf x).symm.trans
      (show f (E.algebraMap.toRingHom x) = 0 from f.ideal_comp (Ideal.mem_map_of_mem _ hx')))

end

/-- In the mixed presentation the diagonal ideal is obtained by substituting
the image of each polynomial at the first old tensor factor. -/
theorem mixedDiagonal_ker {d : ℕ} (π : Poly(d) →+* A.obj) (hA : VertexPresentation A) :
    RingHom.ker (mixedDiagonal A n π) =
      (RingHom.ker (diagonal A n)).comap
        (substitute ((tensorFactor A (0 : Fin (n+1))).comp π)) := by
  obtain ⟨p, hp, kp⟩ := diagonal_kernel A n hA
  obtain ⟨q, hq, kq⟩ := diagonal_kernel A (n+1) hA
  let s := (tensorFactor A (0 : Fin (n+1))).comp π
  have he : q.comp (presentationMap A n π) = p.comp (substitute s) := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply tensor_extensionality
      intro i x
      change q (presentationMap A n π (tensorFactor A i x ⊗ₜ[ℤ] 1)) =
        p (substitute s (tensorFactor A i x ⊗ₜ[ℤ] 1))
      rw [presentationMap_left, oldFactors_apply, hq, substitute_left, hp]
    · apply RingHom.ext
      intro y
      change q (presentationMap A n π (1 ⊗ₜ[ℤ] y)) = p (substitute s (1 ⊗ₜ[ℤ] y))
      rw [presentationMap_right, hq, substitute_right]
      exact (hp _ _).symm
  change (RingHom.ker (diagonal A (n+1))).comap (presentationMap A n π) = _
  rw [kq, kp]
  exact congrArg RingHom.ker he

end Diagonal

section Coordinates

variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : Poly(d) →+* A.obj)

local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "M" => DividedPowerEnvelope.object (mixedEnvelope A n π)
local notation "W" => PDPoly D d

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The distinguished variable
minus its value evaluated at the first old vertex. -/
@[expose] def difference (i : Fin d) : M :=
  presentationVertex A n π (MvPolynomial.X i) - oldVertex A n π 0 (π (MvPolynomial.X i))

theorem difference_mem (hA : VertexPresentation A) (i : Fin d) :
    difference A n π i ∈ (M).ideal :=
  relativeDifference_mem (mixedEnvelope A n π) _ (mixedDiagonal_ker A n π hA) i

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The mixed envelope is a relative
PD polynomial ring over the old envelope, with joint divided powers. -/
def polynomialColumnIso (hA : VertexPresentation A) : M ≅ polynomialPD D d :=
  (exists_relativePolynomialIso (envelope A n) (mixedEnvelope A n π) _
    (mixedDiagonal_ker A n π hA)).choose

/-- The ordinary ring equivalence with the GB divided power polynomial algebra. -/
@[expose] def polynomialColumnEquiv (hA : VertexPresentation A) : M ≃+* W :=
  underlyingEquiv (polynomialColumnIso A n π hA)

/-- The entire old tensor product maps to the coefficients. -/
theorem polynomialColumnEquiv_left (hA : VertexPresentation A) (x : Power(A.obj,n)) :
    polynomialColumnEquiv A n π hA
      ((mixedEnvelope A n π).algebraMap.toRingHom (x ⊗ₜ[ℤ] 1)) =
      algebraMap D W ((envelope A n).algebraMap.toRingHom x) :=
  ((exists_relativePolynomialIso (envelope A n) (mixedEnvelope A n π) _
    (mixedDiagonal_ker A n π hA)).choose_spec.1 x).trans (polynomialCoeff_apply _ _ _)

/-- The relative variables are precisely the specified differences. -/
theorem polynomialColumnEquiv_difference (hA : VertexPresentation A) (i : Fin d) :
    polynomialColumnEquiv A n π hA (difference A n π i) = PDPoly.X D d i :=
  (exists_relativePolynomialIso (envelope A n) (mixedEnvelope A n π) _
    (mixedDiagonal_ker A n π hA)).choose_spec.2 i

/-- In the old slots the coefficients are the original vertices in the
envelope of the diagonal. -/
theorem polynomialColumnEquiv_oldVertex (hA : VertexPresentation A)
    (j : Fin (n+1)) (x : A.obj) :
    polynomialColumnEquiv A n π hA (oldVertex A n π j x) =
      algebraMap D W (vertex A j x) :=
  (polynomialColumnEquiv_left A n π hA (tensorFactor A j x)).trans
    (congrArg (algebraMap D W) (RingHom.congr_fun (hA n j) x).symm)

/-- On a generator of the last polynomial factor the forward map is translation
by its prescribed value at the first old vertex. -/
theorem polynomialColumnEquiv_presentationVertex (hA : VertexPresentation A) (i : Fin d) :
    polynomialColumnEquiv A n π hA (presentationVertex A n π (MvPolynomial.X i)) =
      PDPoly.X D d i + algebraMap D W (vertex A 0 (π (MvPolynomial.X i))) := by
  have h := polynomialColumnEquiv_difference A n π hA i
  rw [difference, map_sub, polynomialColumnEquiv_oldVertex] at h
  exact sub_eq_iff_eq_add.mp h

/-- The inverse sends each divided power variable to the actual difference. -/
theorem polynomialColumnEquiv_symm_X (hA : VertexPresentation A) (i : Fin d) :
    (polynomialColumnEquiv A n π hA).symm (PDPoly.X D d i) = difference A n π i :=
  (polynomialColumnEquiv A n π hA).symm_apply_eq.mpr
    (polynomialColumnEquiv_difference A n π hA i).symm

/-- Both maps preserve the divided powers for the joint ideal. -/
theorem polynomialColumnEquiv_isDP (hA : VertexPresentation A) :
    (M).dividedPowers.IsDPMorphism (PDPoly.Mixed.jointPowers D d)
        (polynomialColumnEquiv A n π hA).toRingHom ∧
    (PDPoly.Mixed.jointPowers D d).IsDPMorphism (M).dividedPowers
        (polynomialColumnEquiv A n π hA).symm.toRingHom :=
  ⟨(polynomialColumnIso A n π hA).hom.isDPMorphism,
    (polynomialColumnIso A n π hA).inv.isDPMorphism⟩

/-- The order on the right uses the full joint filtration, also for
coefficients of positive divided degree in the old envelope. -/
theorem polynomialColumnEquiv_level (hA : VertexPresentation A) (r : ℕ) :
    ((pdSystem (M).dividedPowers).level r).map (polynomialColumnEquiv A n π hA).toRingHom =
      PDPoly.Mixed.jointLevel D d r :=
  map_level_of_iso (polynomialColumnIso A n π hA) r

/-- The PD ideal corresponds to the sum of the extended coefficient ideal
and the augmentation ideal. -/
theorem polynomialColumnEquiv_ideal (hA : VertexPresentation A) :
    (M).ideal.map (polynomialColumnEquiv A n π hA).toRingHom =
      (D).ideal.map (algebraMap D W) ⊔ PDPoly.augIdeal D d := by
  have he := map_level_of_iso (polynomialColumnIso A n π hA) 1
  rw [factorialLevel_one, factorialLevel_one, polynomialPD_ideal] at he
  exact he

/-- The PD map from the old envelope induced by inclusion on the left. -/
@[expose] def mixedOld (hA : VertexPresentation A) : D ⟶ M :=
  polynomialCoeff D d ≫ (polynomialColumnIso A n π hA).inv

/-- The entire old envelope, including its divided powers, embeds as constants. -/
theorem polynomialColumnEquiv_mixedOld (hA : VertexPresentation A) (x : D) :
    polynomialColumnEquiv A n π hA (mixedOld A n π hA x) = algebraMap D W x :=
  ((polynomialColumnIso A n π hA).inv_hom_id_apply (polynomialCoeff D d x)).trans
    (polynomialCoeff_apply _ _ _)

/-- The map on the presentation sends x to x ⊗ 1. -/
theorem mixedOld_left (hA : VertexPresentation A) (x : Power(A.obj,n)) :
    mixedOld A n π hA ((envelope A n).algebraMap.toRingHom x) =
      (mixedEnvelope A n π).algebraMap.toRingHom (x ⊗ₜ[ℤ] 1) :=
  (polynomialColumnEquiv A n π hA).injective
    ((polynomialColumnEquiv_mixedOld A n π hA _).trans
      (polynomialColumnEquiv_left A n π hA x).symm)

theorem mixedOld_vertex (hA : VertexPresentation A) (j : Fin (n+1)) (x : A.obj) :
    mixedOld A n π hA (vertex A j x) = oldVertex A n π j x :=
  (polynomialColumnEquiv A n π hA).injective
    ((polynomialColumnEquiv_mixedOld A n π hA _).trans
      (polynomialColumnEquiv_oldVertex A n π hA j x).symm)

/-- Projecting the coefficient inclusion to the smooth column gives the
ordinary old inclusion used in the classical nerve. -/
theorem mixedOld_projection (hA : VertexPresentation A) :
    mixedOld A n π hA ≫ projection A n π =
      reindex (𝟙 A) (Fin.castSucc : Fin (n+1) → Fin (n+2)) := by
  apply vertex_ext
  intro j x
  refine (congrArg (projection A n π).toRingHom (mixedOld_vertex A n π hA j x)).trans ?_
  exact (projection_oldVertex A n π j x).trans
    ((RingHom.congr_fun (hA (n+1) j.castSucc) x).symm.trans
      (reindex_vertex (𝟙 A) Fin.castSucc j x).symm)

/-- A divided monomial in the differences, formed with the mixed envelope's
own PD structure. -/
@[expose] def columnMonomial (α : Fin d →₀ ℕ) : M :=
  ∏ i, (M).dividedPowers.dpow (α i) (difference A n π i)

theorem polynomialColumnEquiv_dpow (hA : VertexPresentation A) (i : Fin d) (k : ℕ) :
    polynomialColumnEquiv A n π hA ((M).dividedPowers.dpow k (difference A n π i)) =
      (PDPoly.gamma D d).dpow k (PDPoly.X D d i) :=
  ((polynomialColumnEquiv_isDP A n π hA).1.dpow_comp _ (difference_mem A n π hA i)).symm.trans
    ((congrArg ((polynomialPD D d).dividedPowers.dpow k)
      (polynomialColumnEquiv_difference A n π hA i)).trans (polynomial_dpow_X _ _ _ _))

theorem polynomialColumnEquiv_monomial (hA : VertexPresentation A) (α : Fin d →₀ ℕ) :
    polynomialColumnEquiv A n π hA (columnMonomial A n π α) = PDPoly.basis D d α := by
  rw [columnMonomial, map_prod, PDPoly.basis_apply]
  exact Finset.prod_congr rfl fun i _ => polynomialColumnEquiv_dpow A n π hA i _

/-- The old coefficients indexed by the divided multi-exponents. -/
@[expose] def columnCoefficients (hA : VertexPresentation A) :
    M ≃+ ((Fin d →₀ ℕ) →₀ (D).carrier) :=
  (polynomialColumnEquiv A n π hA).toAddEquiv.trans (PDPoly.basis D d).repr.toAddEquiv

/-- In the divided basis the coefficient is the given old element, without
a factorial or a binomial multiplier. -/
theorem columnCoefficients_monomial (hA : VertexPresentation A) (x : D) (α : Fin d →₀ ℕ) :
    columnCoefficients A n π hA (mixedOld A n π hA x * columnMonomial A n π α) =
      Finsupp.single α x := by
  change (PDPoly.basis D d).repr (polynomialColumnEquiv A n π hA _) = _
  rw [map_mul, polynomialColumnEquiv_mixedOld, polynomialColumnEquiv_monomial,
    ← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

end Coordinates

section Completion

variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : Poly(d) →+* A.obj)

local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "M" => DividedPowerEnvelope.object (mixedEnvelope A n π)
local notation "B" => polynomialPD D d

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The factorial-completed mixed
column as the joint completion of the PD polynomial ring over the old envelope. -/
@[expose] def completedPolynomialColumnIso (hA : VertexPresentation A) :
    pdCompletion M ≅ pdCompletion B :=
  pdCompletionFunctor.mapIso (polynomialColumnIso A n π hA)

/-- The underlying ring equivalence of the factorial completions. -/
@[expose] def completedPolynomialColumnEquiv (hA : VertexPresentation A) :
    pdCompletion M ≃+* pdCompletion B :=
  underlyingEquiv (completedPolynomialColumnIso A n π hA)

/-- The comparison on ordinary elements followed by completion. -/
theorem completedPolynomialColumnEquiv_of (hA : VertexPresentation A) (x : M) :
    completedPolynomialColumnEquiv A n π hA (toPDCompletion M x) =
      toPDCompletion B (polynomialColumnEquiv A n π hA x) :=
  liftPD_apply_of ((polynomialColumnIso A n π hA).hom ≫ toPDCompletion B) x

/-- Both directions preserve the original quotient precisions. -/
theorem completedPolynomialColumnEquiv_order (hA : VertexPresentation A)
    (r : ℕ) (x y : pdCompletion M) :
    (completedPolynomialColumnEquiv A n π hA x).val r =
      (completedPolynomialColumnEquiv A n π hA y).val r ↔ x.val r = y.val r := by
  let e := completedPolynomialColumnEquiv A n π hA
  constructor
  · intro he
    have h : (e.symm (e x)).val r = (e.symm (e y)).val r :=
      liftPD_preserves_order ((polynomialColumnIso A n π hA).inv ≫ toPDCompletion M) r _ _ he
    rwa [e.symm_apply_apply, e.symm_apply_apply] at h
  · exact liftPD_preserves_order ((polynomialColumnIso A n π hA).hom ≫ toPDCompletion B) r x y

theorem completedPolynomialColumnIso_continuous (hA : VertexPresentation A) :
    FactorialContinuous (completedPolynomialColumnIso A n π hA).hom ∧
      FactorialContinuous (completedPolynomialColumnIso A n π hA).inv :=
  ⟨liftPD_continuous ((polynomialColumnIso A n π hA).hom ≫ toPDCompletion B),
    liftPD_continuous ((polynomialColumnIso A n π hA).inv ≫ toPDCompletion M)⟩

theorem completedPolynomialColumnEquiv_difference (hA : VertexPresentation A) (i : Fin d) :
    completedPolynomialColumnEquiv A n π hA (toPDCompletion M (difference A n π i)) =
      toPDCompletion B (PDPoly.X D d i) := by
  rw [completedPolynomialColumnEquiv_of, polynomialColumnEquiv_difference]

/-- The inverse carries each completed divided monomial to the corresponding
product of divided powers of differences. -/
theorem completedPolynomialColumnEquiv_symm_basis (hA : VertexPresentation A)
    (α : Fin d →₀ ℕ) :
    (completedPolynomialColumnEquiv A n π hA).symm (toPDCompletion B (PDPoly.basis D d α)) =
      toPDCompletion M (columnMonomial A n π α) := by
  apply (completedPolynomialColumnEquiv A n π hA).symm_apply_eq.mpr
  rw [completedPolynomialColumnEquiv_of, polynomialColumnEquiv_monomial]

/-- The map from completed old coefficients to the mixed envelope. -/
@[expose] def completedMixedOld (hA : VertexPresentation A) : pdCompletion D ⟶ pdCompletion M :=
  pdCompletionFunctor.map (mixedOld A n π hA)

theorem completedMixedOld_of (hA : VertexPresentation A) (x : D) :
    completedMixedOld A n π hA (toPDCompletion D x) =
      toPDCompletion M (mixedOld A n π hA x) :=
  liftPD_apply_of (mixedOld A n π hA ≫ toPDCompletion M) x

/-- The coefficient square commutes on the whole completed old envelope. -/
theorem completedPolynomialColumnEquiv_mixedOld (hA : VertexPresentation A)
    (x : pdCompletion D) :
    completedPolynomialColumnEquiv A n π hA (completedMixedOld A n π hA x) =
      Series.completedCoeff D d x := by
  have he : mixedOld A n π hA ≫ (polynomialColumnIso A n π hA).hom = polynomialCoeff D d := by
    rw [mixedOld, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom
    ((pdCompletionFunctor.map_comp _ _).symm.trans (congrArg pdCompletionFunctor.map he)) x

/-- Projecting the completed old coefficients gives exactly the old-slot map. -/
theorem completedMixedOld_projection (hA : VertexPresentation A) :
    completedMixedOld A n π hA ≫ completedProjection A n π =
      pdCompletionFunctor.map (reindex (𝟙 A) (Fin.castSucc : Fin (n+1) → Fin (n+2))) :=
  (pdCompletionFunctor.map_comp _ _).symm.trans
    (congrArg pdCompletionFunctor.map (mixedOld_projection A n π hA))

/-- On the completed classical nerve this is the same map on all elements
as the old inclusion via the first n+1 slots. -/
theorem completedMixedOld_projection_apply (hA : VertexPresentation A)
    (x : pdCompletion D) :
    completedProjection A n π (completedMixedOld A n π hA x) =
      ClassicalCech.map (𝟙 A) (Fin.castSucc : Fin (n+1) → Fin (n+2)) x := by
  refine (ConcreteCategory.congr_hom (completedMixedOld_projection A n π hA) x).trans ?_
  exact RingHom.congr_fun (pdCompletionFunctor_map
    (reindex (𝟙 A) (Fin.castSucc : Fin (n+1) → Fin (n+2)))) x

/-- All coefficients in the mixed column, with the exact decay condition.
This identifies arbitrary completed elements, including infinite expansions. -/
@[expose] def completedColumnCoefficients (hA : VertexPresentation A) :
    pdCompletion M ≃ {c : (Fin d →₀ ℕ) → pdCompletion D // Series.Decays D c} :=
  (completedPolynomialColumnEquiv A n π hA).toEquiv.trans (Series.equiv D d)

theorem completedColumnCoefficients_apply (hA : VertexPresentation A) (x : pdCompletion M) :
    (completedColumnCoefficients A n π hA x).val =
      Series.coefficient D (completedPolynomialColumnEquiv A n π hA x) :=
  Series.equiv_apply D _

theorem completedColumnCoefficients_of (hA : VertexPresentation A) (x : M) (α : Fin d →₀ ℕ) :
    (completedColumnCoefficients A n π hA (toPDCompletion M x)).val α =
      toPDCompletion D (columnCoefficients A n π hA x α) := by
  rw [completedColumnCoefficients_apply, completedPolynomialColumnEquiv_of]
  exact Series.coefficient_of D _ α

theorem completedColumnCoefficients_add (hA : VertexPresentation A) (x y : pdCompletion M)
    (α : Fin d →₀ ℕ) :
    (completedColumnCoefficients A n π hA (x + y)).val α =
      (completedColumnCoefficients A n π hA x).val α +
      (completedColumnCoefficients A n π hA y).val α := by
  simp only [completedColumnCoefficients_apply, map_add, Series.coefficient_add]

theorem completedColumnCoefficients_mul (hA : VertexPresentation A)
    (x : pdCompletion D) (y : pdCompletion M) (α : Fin d →₀ ℕ) :
    (completedColumnCoefficients A n π hA (completedMixedOld A n π hA x * y)).val α =
      x * (completedColumnCoefficients A n π hA y).val α := by
  rw [completedColumnCoefficients_apply, map_mul, completedPolynomialColumnEquiv_mixedOld,
    Series.coefficient_mul, completedColumnCoefficients_apply]

/-- A completed coefficient times a divided monomial has exactly that coefficient
at its index and vanishes at all other indices. -/
theorem completedColumnCoefficients_monomial (hA : VertexPresentation A)
    (x : pdCompletion D) (α β : Fin d →₀ ℕ) :
    (completedColumnCoefficients A n π hA
      (completedMixedOld A n π hA x * toPDCompletion M (columnMonomial A n π α))).val β =
      if α = β then x else 0 := by
  rw [completedColumnCoefficients_mul, completedColumnCoefficients_apply,
    completedPolynomialColumnEquiv_of, polynomialColumnEquiv_monomial, Series.coefficient_of,
    Module.Basis.repr_self_apply]
  split
  · exact (congrArg (x * ·) (toPDCompletion D).toRingHom.map_one).trans (mul_one _)
  · exact (congrArg (x * ·) (toPDCompletion D).toRingHom.map_zero).trans (mul_zero _)

/-- The completed coefficient inclusion is concentrated at the zero exponent. -/
theorem completedColumnCoefficients_mixedOld (hA : VertexPresentation A)
    (x : pdCompletion D) (α : Fin d →₀ ℕ) :
    (completedColumnCoefficients A n π hA (completedMixedOld A n π hA x)).val α =
      if 0 = α then x else 0 := by
  have h : columnMonomial A n π 0 = 1 :=
    Finset.prod_eq_one fun i _ => (M).dividedPowers.dpow_zero (difference_mem A n π hA i)
  have he := completedColumnCoefficients_monomial A n π hA x 0 α
  rw [h, show toPDCompletion M 1 = 1 from (toPDCompletion M).toRingHom.map_one, mul_one] at he
  exact he

theorem completedMixedOld_injective (hA : VertexPresentation A) :
    Function.Injective (completedMixedOld A n π hA).toRingHom := by
  intro x y he
  have eq := congrArg (fun z => (completedColumnCoefficients A n π hA z).val 0)
    (show completedMixedOld A n π hA x = completedMixedOld A n π hA y from he)
  simpa only [completedColumnCoefficients_mixedOld, ite_true] using eq

/-- The old column consists exactly of the series with no nonconstant terms. -/
theorem exists_completedMixedOld_iff (hA : VertexPresentation A) (y : pdCompletion M) :
    (∃ x : pdCompletion D, completedMixedOld A n π hA x = y) ↔
      ∀ α : Fin d →₀ ℕ, α ≠ 0 → (completedColumnCoefficients A n π hA y).val α = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ α hα
    rw [completedColumnCoefficients_mixedOld, ite_eq_right (Ne.symm hα)]
  · intro h
    refine ⟨(completedColumnCoefficients A n π hA y).val 0,
      (completedColumnCoefficients A n π hA).injective (Subtype.ext (funext fun α => ?_))⟩
    rw [completedColumnCoefficients_mixedOld]
    split
    · next e => rw [e]
    · next e => exact (h α (Ne.symm e)).symm

end Completion

end Masullo.ADII.Affine.ClassicalCech.Column
