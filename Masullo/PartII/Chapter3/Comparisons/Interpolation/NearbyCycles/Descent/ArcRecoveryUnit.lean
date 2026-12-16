module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericLocal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecovery

/-! Complete II.3.8.4.1. An affine recovery map is injective in every degree
where the original cohomology presheaf is separated. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
universe u


open CategoryTheory Limits HomologicalComplex Opposite

local notation "N" => ComplexShape.up ℕ

private theorem sheafified {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {F : A ⥤ B} [F.Additive] {U : B ⥤ A} [U.Additive] [U.Full] [U.Faithful]
    (adj : F ⊣ U) {K : CochainComplex A ℕ} {I : CochainComplex B ℕ}
    (t : (F.mapHomologicalComplex N).obj K ⟶ I) (ht : QuasiIso t) :
    QuasiIso ((F.mapHomologicalComplex N).map
      ((NatTrans.mapHomologicalComplex adj.unit N).app K ≫
        (U.mapHomologicalComplex N).map t)) := by
  let j := (Functor.mapHomologicalComplexCompIso (asIso adj.counit) N ≪≫
    Functor.mapHomologicalComplexIdIso B N).app I
  refine (quasiIso_iff_of_arrow_mk_iso _ t ?_).mpr ht
  refine Arrow.isoMk (Iso.refl _) j ?_
  ext n
  change 𝟙 _ ≫ t.f n = F.map (adj.unit.app (K.X n) ≫ U.map (t.f n)) ≫
    adj.counit.app (I.X n) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  have hn := adj.counit.naturality (t.f n)
  change F.map (U.map _) ≫ _ = _ ≫ t.f n at hn
  rw [hn, ← Category.assoc]
  erw [adj.left_triangle_components (K.X n), Category.id_comp]

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- Sheafifying the comparison with affine arc sections gives back
a quasi-isomorphism without a descent assumption. -/
public theorem unit_quasi (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) :
    QuasiIso (((presheafToSheaf (topology p) _).mapHomologicalComplex N).map
      (ArcResolution.unit t)) :=
  sheafified (sheafificationAdjunction (topology p) AddCommGrpCat.{u+1})
    (K := ArcResolution.presheaves p) t ht


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
