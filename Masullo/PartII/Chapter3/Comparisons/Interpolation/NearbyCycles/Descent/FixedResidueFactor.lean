module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete II.3.8.4.1. Factor a comparison through an ordinary
quotient up to homotopy when the target is K-injective. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

attribute [local instance] HasDerivedCategory.standard
open DerivedCategory

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {K L P : CochainComplex A ℤ}

/-- The lifting property needed for the reduction cone. -/
public theorem factor (t : K ⟶ L) (q : K ⟶ P) [QuasiIso q] [L.IsKInjective] :
    ∃ g : P ⟶ L, Nonempty (Homotopy (q ≫ g) t) := by
  let H := HomotopyCategory.quotient A (.up ℤ)
  have : IsIso (Qh.map (H.map q)) :=
    Localization.inverts Qh (HomotopyCategory.quasiIso A _) _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff q).mpr
      (inferInstanceAs (QuasiIso q)))
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective (H.obj P) L).surjective
    (inv (Qh.map (H.map q)) ≫ Qh.map (H.map t))
  obtain ⟨f, rfl⟩ := H.map_surjective g
  refine ⟨f, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  change H.map (q ≫ f) = H.map t
  apply (IsKInjective.Qh_map_bijective (H.obj K) L).injective
  rw [Functor.map_comp, Functor.map_comp, hg, IsIso.hom_inv_id_assoc]

/-- An additive functor respects homotopy, hence the same quasi-isomorphism
test applies to the factor if the functor is exact. -/
public theorem factor_iff (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {q : K ⟶ P} [QuasiIso q] {g : P ⟶ L} {t : K ⟶ L}
    (h : Homotopy (q ≫ g) t) :
    QuasiIso ((F.mapHomologicalComplex _).map t) ↔
      QuasiIso ((F.mapHomologicalComplex _).map g) := by
  rw [← quasiIso_iff_comp_left ((F.mapHomologicalComplex _).map q) _,
    ← Functor.map_comp]
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, (F.mapHomotopy h).homologyMap_eq]

/-- On sheaf complexes the counit recovers the original quasi-isomorphism
test after forgetting the sheaf condition and sheafifying again. -/
public theorem counit_iff {F : A ⥤ B} [F.Additive] {U : B ⥤ A} [U.Additive]
    (e : U ⋙ F ≅ 𝟭 B) {K L : CochainComplex B ℤ} (f : K ⟶ L) :
    QuasiIso ((F.mapHomologicalComplex _).map ((U.mapHomologicalComplex _).map f)) ↔
      QuasiIso f := by
  let i := Functor.mapHomologicalComplexCompIso e (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso B (.up ℤ)
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (i.app K) (i.app L) (i.hom.naturality f).symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
