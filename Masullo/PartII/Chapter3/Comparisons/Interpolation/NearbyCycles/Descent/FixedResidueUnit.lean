module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Complete II.3.8.4.1. The sheafification of the canonical comparison
is the augmentation of the chosen resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

local notation "upN" => ComplexShape.up ℕ

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {F : A ⥤ B} [F.Additive] {U : B ⥤ A} [U.Additive] [U.Full] [U.Faithful]
    (adj : F ⊣ U) {M : A} (I : InjectiveResolution (F.obj M))

/-- The augmentation need only be specified in degree zero. -/
public theorem unit_quasi
    (t : (single₀ A).obj M ⟶ (U.mapHomologicalComplex upN).obj I.cocomplex)
    (h : t.f 0 = adj.unit.app M ≫ U.map (I.ι.f 0)) :
    QuasiIso ((F.mapHomologicalComplex upN).map t) := by
  let i := (singleMapHomologicalComplex F upN 0).app M
  let j := (Functor.mapHomologicalComplexCompIso (asIso adj.counit) upN ≪≫
    Functor.mapHomologicalComplexIdIso B upN).app I.cocomplex
  suffices i.inv ≫ (F.mapHomologicalComplex upN).map t ≫ j.hom = I.ι by
    exact (quasiIso_iff_of_arrow_mk_iso _ I.ι
      (Arrow.isoMk i j ((Iso.eq_inv_comp i).mp this.symm))).mpr I.quasiIso
  apply from_single_hom_ext
  rw [comp_f, comp_f]
  have hi : i.inv.f 0 = 𝟙 (F.obj M) := by
    change ((singleMapHomologicalComplex F upN 0).inv.app M).f 0 = _
    erw [singleMapHomologicalComplex_inv_app_self, single₀ObjXSelf, single₀ObjXSelf,
      Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [hi, Category.id_comp]
  have hj : j.hom.f 0 = adj.counit.app (I.cocomplex.X 0) := by
    change adj.counit.app _ ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hj]
  change F.map (t.f 0) ≫ _ = _
  rw [h, Functor.map_comp, Category.assoc]
  have hn := adj.counit.naturality (I.ι.f 0)
  change F.map (U.map _) ≫ _ = _ ≫ I.ι.f 0 at hn
  erw [hn, ← Category.assoc, adj.left_triangle_components, Category.id_comp]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
