module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.ConstantSheafSections

/-! Complete II.3.8.4.1. The locally constant description of sections
on the small étale site commutes with the actual sheafified coefficient maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open CategoryTheory AlgebraicGeometry Opposite
universe u
variable (X : Scheme.{u}) {A B : Type (u+1)} [AddCommGroup A] [AddCommGroup B]

private def coefficientMap (g : A →+ B) :
    smallEtaleLocallyConstantMapsAb X A ⟶ smallEtaleLocallyConstantMapsAb X B where
  app T := AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom g)
  naturality T U f := by
    ext s
    rfl

private theorem coefficient_naturality (g : A →+ B) :
    haveI := Scheme.hasSheafify_smallEtaleTopology.{u,u+1} X
    ((constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1}).map
      (AddCommGrpCat.ofHom g)).hom ≫ (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u,0} X B).hom =
    (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u,0} X A).hom ≫ coefficientMap X g := by
  have := Scheme.hasSheafify_smallEtaleTopology.{u,u+1} X
  let J := Scheme.smallEtaleTopology X
  let η := (Functor.const (X.Etale)ᵒᵖ).map (AddCommGrpCat.ofHom g)
  let P := (Functor.const (X.Etale)ᵒᵖ).obj (AddCommGrpCat.of A)
  let i := (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u,0} X A).hom
  let j := (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u,0} X B).hom
  change sheafifyMap J η ≫ j = i ≫ coefficientMap X g
  apply sheafify_hom_ext J (P := P) _ _ (smallEtaleLocallyConstantMapsAb_isSheaf.{u,0} X B)
  rw [← Category.assoc, ← toSheafify_naturality]
  let Q := (Functor.const (X.Etale)ᵒᵖ).obj (AddCommGrpCat.of B)
  ext T a
  change j.app T ((toSheafify J Q).app T (g a)) =
    LocallyConstant.map g (i.app T ((toSheafify J P).app T a))
  dsimp only [i, j, J, P, Q]
  rw [smallEtaleConstantSheafIsoLocallyConstantMapsAb_unit.{u,0},
    smallEtaleConstantSheafIsoLocallyConstantMapsAb_unit.{u,0}]
  exact LocallyConstant.ext fun _ => rfl

/-- Coefficient maps on sections correspond to postcomposition of functions. -/
public theorem constantSections_map (V : X.Etale) (g : A →+ B) :
    haveI := Scheme.hasSheafify_smallEtaleTopology.{u,u+1} X
    ((constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u+1}).map
      (AddCommGrpCat.ofHom g)).hom.app (op V) ≫
      (smallEtaleConstantSheafSectionsIsoLocallyConstantMapsAb.{u,0} X B V).hom =
    (smallEtaleConstantSheafSectionsIsoLocallyConstantMapsAb.{u,0} X A V).hom ≫
      AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom g) :=
  congrArg (fun f => f.app (op V)) (coefficient_naturality X g)

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
