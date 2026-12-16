module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.DerivedCohomology
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.EtaleConstants
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Triangle

/-! Complete II.3.8.4.1. Degree zero of the towers of derived sections
on the generic fibres of a perfect prism and its tilt. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open CategoryTheory Category Limits AlgebraicGeometry TauCeti PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard enoughInjectives
universe u

/-- Degree zero of derived sections is evaluation on the identity chart. -/
public def sectionsZero (X : Scheme.{u}) :
    derivedSections X ⋙ (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0) ≅ sections X (Scheme.Etale.mk (𝟙 X)) := by
  let F := sections X (Scheme.Etale.mk (𝟙 X))
  have : PreservesFiniteLimits F := by
    unfold F sections
    infer_instance
  exact derivedValueCohomology F 0 ≪≫ F.rightDerivedZeroIsoSelf

private def compareZero (X : Scheme.{u}) (m : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).obj (value X m) ≅
    (etaleConstants X).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m))) :=
  (sectionsZero X).app (coefficients X m)

private def reduce (p : ℕ) {r s : ℕ} (h : r ≤ s) :
    ULift.{u+1} (ZMod (p^s)) →+* ULift.{u+1} (ZMod (p^r)) :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ r))).comp ULift.ringEquiv.toRingHom)

private theorem compareZero_map (X : Scheme.{u}) (p : ℕ) {r s : ℕ} (h : r ≤ s) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).map (transitionMap X p h) ≫
      (compareZero X (p^r)).hom =
    (compareZero X (p^s)).hom ≫
      (etaleConstants X).map (AddCommGrpCat.ofHom (reduce.{u} p h).toAddMonoidHom) :=
  (sectionsZero X).hom.naturality (sheafTransition X p h).τ₁

variable {p : ℕ} [hp : Fact p.Prime] {T : Type u} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation) [Fact (¬IsUnit (p : T ⧸ P.ideal))]
    (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E]
    (hb : P.IsBounded) (perf : Function.Bijective (DeltaRing.frobenius p T))

local notation "X₀" => Spec (CommRingCat.of (ModP E p))
local notation "X₁" => Spec (CommRingCat.of (Localization.Away (p : T ⧸ P.ideal)))

/-- Comparison of the two zeroth étale cohomology groups for every modulus. -/
public def genericEtaleZero (m : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).obj (value (X₀) m) ≅
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).obj (value (X₁) m) :=
  compareZero (X₀) m ≪≫ genericEtaleConstants P D E hb perf (ULift.{u+1} (ZMod m)) ≪≫
    (compareZero (X₁) m).symm

/-- The comparison commutes with every transition of the finite coefficient towers. -/
public theorem genericEtaleZero_transition {r s : ℕ} (h : r ≤ s) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).map (transitionMap (X₀) p h) ≫
      (genericEtaleZero P D E hb perf (p^r)).hom =
    (genericEtaleZero P D E hb perf (p^s)).hom ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 0).map (transitionMap (X₁) p h) := by
  apply (cancel_mono (compareZero (X₁) (p^r)).hom).mp
  simp only [genericEtaleZero, Iso.trans_hom, Iso.symm_hom, assoc,
    Iso.inv_hom_id, comp_id, compareZero_map, Iso.inv_hom_id_assoc]
  rw [← assoc, compareZero_map, assoc, genericEtaleConstants_map]

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
