module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedReindex
public import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Descent for a diagram of injectives via a
homotopy retraction. The diagram obtained by enlarging the generators
does not need a new resolution. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {B : Type*} [Category* B] [Abelian B]

private theorem split_quasi {K L : CochainComplex B ℕ} (f : K ⟶ L)
    [∀ n, Injective (K.X n)] [QuasiIso f] :
    ∃ g : L ⟶ K, Nonempty (Homotopy (f ≫ g) (𝟙 K)) := by
  let e := ComplexShape.embeddingUpNat
  let P := HomotopyCategory.quotient B (.up ℤ)
  let u := extendMap f e
  have : QuasiIso u := (quasiIso_extendMap_iff f e).mpr inferInstance
  have : IsIso (DerivedCategory.Qh.map (P.map u)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso B) u).mpr inferInstance
  obtain ⟨v, hv⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (P.obj (L.extend e))
    (K.extend e)).surjective (inv (DerivedCategory.Qh.map (P.map u)))
  have h : P.map u ≫ v = 𝟙 _ := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ (K.extend e)).injective
    rw [Functor.map_comp, hv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  obtain ⟨v, rfl⟩ := P.map_surjective v
  obtain ⟨g, rfl⟩ := (e.extendFunctor B).map_surjective v
  refine ⟨g, ⟨Homotopy.ofExtend (e := e) (HomotopyCategory.homotopyOfEq _ _ ?_)⟩⟩
  change P.map ((e.extendFunctor B).map (f ≫ g)) = P.map ((e.extendFunctor B).map (𝟙 K))
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, Functor.map_comp, CategoryTheory.Functor.map_id]
  exact h

private theorem retract_iso {X Y W Z : B} (f : X ⟶ Y) (g : W ⟶ Z) [IsIso g]
    (a : X ⟶ W) (b : Y ⟶ Z) (c : W ⟶ X) (d : Z ⟶ Y)
    (hf : a ≫ g = f ≫ b) (hg : c ≫ f = g ≫ d) (hl : a ≫ c = 𝟙 _) (hr : b ≫ d = 𝟙 _) :
    IsIso f := by
  refine ⟨b ≫ inv g ≫ c, ?_, ?_⟩
  · rw [← Category.assoc, ← hf, Category.assoc, IsIso.hom_inv_id_assoc, hl]
  · rw [Category.assoc, Category.assoc, hg, IsIso.inv_hom_id_assoc, hr]

end

section
variable {A : Type u} [CommRing A] {C D : Type*} [Category* C] [Category* D]
    [HasLimitsOfShape C (ModuleCat.{u} A)] [HasLimitsOfShape D (ModuleCat.{u} A)]
    (H : D ⥤ C)

private theorem pre_nat {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ} (f : K ⟶ L) :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H ⋙ lim
    (lim.mapHomologicalComplex _).map f ≫ pre H L =
      pre H K ≫ (U.mapHomologicalComplex _).map f := by
  ext1 n
  exact limit.map_pre (f.f n) H

/-- If comparison is an isomorphism after mapping into another diagram by
a quasi-isomorphism, then it is a quasi-isomorphism on the original
termwise injective diagram. No injectivity is required on the target. -/
public theorem pre_quasi_of_iso {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}
    (hK : ∀ n, Injective (K.X n)) (f : K ⟶ L) [QuasiIso f] [IsIso (pre H L)] :
    QuasiIso (pre H K) := by
  obtain ⟨g, ⟨h⟩⟩ := split_quasi f
  let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H ⋙ lim
  let V := lim (J := C) (C := ModuleCat.{u} A)
  have : (Functor.const C (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : (Functor.const D (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : V.Additive := constLimAdj.right_adjoint_additive
  have : (lim (J := D) (C := ModuleCat.{u} A)).Additive := constLimAdj.right_adjoint_additive
  have : U.Additive := inferInstance
  let M := V.mapHomologicalComplex (.up ℕ)
  let N := U.mapHomologicalComplex (.up ℕ)
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine retract_iso _ (homologyMap (pre H L) n) (homologyMap (M.map f) n)
    (homologyMap (N.map f) n) (homologyMap (M.map g) n) (homologyMap (N.map g) n) ?_ ?_ ?_ ?_
  · rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun a => homologyMap a n) (pre_nat H f)
  · rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun a => homologyMap a n) (pre_nat H g)
  · rw [← homologyMap_comp, ← M.map_comp]
    have hh := (V.mapHomotopy h).homologyMap_eq n
    rw [CategoryTheory.Functor.map_id, homologyMap_id] at hh
    exact hh
  · rw [← homologyMap_comp, ← N.map_comp]
    have hh := (U.mapHomotopy h).homologyMap_eq n
    rw [CategoryTheory.Functor.map_id, homologyMap_id] at hh
    exact hh

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
