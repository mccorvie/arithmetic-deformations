module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PolynomialColumn
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldRow

/-! Proposition I.1.7.2.1, p. 50. Retraction over the whole old coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : MvPolynomial (Fin d) ℤ →+* A.obj)
local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "E" => DividedPowerEnvelope.object (envelope A (n+1))
local notation "M" => DividedPowerEnvelope.object (mixedEnvelope A n π)
local notation "T" => pdCompletion (polynomialPD D d)
local notation "vA" => vertex_eq_tensorInclusion A

/-- The chosen smooth lift and the polynomial coordinates agree on every
old coefficient, including elements of the factorial completion. -/
theorem completedSection_oldSlot (hπ : Function.Surjective π) (x : pdCompletion D) :
    completedSection A n π hπ (oldSlot A n x) = completedMixedOld A n π vA x := by
  let u := reindex (𝟙 A) (Fin.castSucc : Fin (n+1) → Fin (n+2))
  have h : pdCompletionFunctor.map u ≫ completedSection A n π hπ = completedMixedOld A n π vA := by
    apply pdCompletion_hom_ext
      ((completedSection_continuous A n π hπ).comp (liftPD_continuous (u ≫ toPDCompletion E)))
      (liftPD_continuous (mixedOld A n π vA ≫ toPDCompletion M))
    apply vertex_ext
    intro i a
    have hu : pdCompletionFunctor.map u (toPDCompletion D (vertex A i a)) =
        toPDCompletion E (tensorVertex A i.castSucc a) :=
      (liftPD_apply_of (u ≫ toPDCompletion E) _).trans
        (congrArg (toPDCompletion E).toRingHom ((reindex_vertex (𝟙 A) Fin.castSucc i a).trans
          (RingHom.congr_fun (vA (n+1) i.castSucc) a)))
    change completedSection A n π hπ (pdCompletionFunctor.map u (toPDCompletion D (vertex A i a))) =
      completedMixedOld A n π vA (toPDCompletion D (vertex A i a))
    erw [hu, completedSection_old, completedMixedOld_of, mixedOld_vertex]
  erw [oldSlot_apply A n x]
  exact (congrArg (completedSection A n π hπ).toRingHom
    (RingHom.congr_fun (pdCompletionFunctor_map u) x).symm).trans (ConcreteCategory.congr_hom h x)

/-- Paper: Proposition I.1.7.2.1, p. 50. Write the smooth column coefficients
inside the joint factorial completion of the relative PD polynomial ring. -/
@[expose] def toPolynomial (hπ : Function.Surjective π) : pdCompletion E ⟶ T :=
  completedSection A n π hπ ≫ (completedPolynomialColumnIso A n π vA).hom

/-- Return to the original column by specializing the presentation variables. -/
@[expose] def fromPolynomial : T ⟶ pdCompletion E :=
  (completedPolynomialColumnIso A n π vA).inv ≫ completedProjection A n π

theorem toPolynomial_continuous (hπ : Function.Surjective π) :
    FactorialContinuous (toPolynomial A n π hπ) :=
  (completedPolynomialColumnIso_continuous A n π vA).1.comp (completedSection_continuous A n π hπ)

theorem fromPolynomial_continuous : FactorialContinuous (fromPolynomial A n π) :=
  (completedProjection_continuous A n π).comp (completedPolynomialColumnIso_continuous A n π vA).2

theorem toPolynomial_fromPolynomial (hπ : Function.Surjective π) :
    toPolynomial A n π hπ ≫ fromPolynomial A n π = 𝟙 _ := by
  rw [toPolynomial, fromPolynomial, Category.assoc, Iso.hom_inv_id_assoc, completedSection_projection]

theorem toPolynomial_oldSlot (hπ : Function.Surjective π) (x : pdCompletion D) :
    toPolynomial A n π hπ (oldSlot A n x) = Series.completedCoeff D d x := by
  change completedPolynomialColumnEquiv A n π vA (completedSection A n π hπ (oldSlot A n x)) = _
  erw [completedSection_oldSlot, completedPolynomialColumnEquiv_mixedOld]

theorem fromPolynomial_coeff (x : pdCompletion D) :
    fromPolynomial A n π (Series.completedCoeff D d x) = oldSlot A n x := by
  erw [← completedPolynomialColumnEquiv_mixedOld A n π vA, oldSlot_apply A n x]
  let e := completedPolynomialColumnIso A n π vA
  let y := completedMixedOld A n π vA x
  change completedProjection A n π (e.inv (e.hom y)) = _
  exact (congrArg (completedProjection A n π).toRingHom
    (ConcreteCategory.congr_hom e.hom_inv_id y)).trans (completedMixedOld_projection_apply A n π vA x)

end Masullo.ADII.Affine.ClassicalCech.Column
