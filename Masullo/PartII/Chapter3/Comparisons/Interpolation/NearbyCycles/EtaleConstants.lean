module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ConstantSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericWithTorsion
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections

/-! Complete II.3.8.4.1. Étale constant sections on the two generic opens
of a perfect prism. The comparison commutes with change of coefficient ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open CategoryTheory AlgebraicGeometry Opposite TauCeti PrimeComparison.EtaleCoefficients
universe u

/-- Sections of the constant abelian sheaf on the identity chart. -/
@[expose] public def etaleConstants (X : Scheme.{u}) : AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1} :=
  constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ sections X (Scheme.Etale.mk (𝟙 X))

private def lc (X : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    (etaleConstants X).obj (AddCommGrpCat.of R) ≅ AddCommGrpCat.of (LocallyConstant X R) :=
  smallEtaleConstantSheafSectionsIsoLocallyConstantMapsAb.{u,0} X R (Scheme.Etale.mk (𝟙 X))

private theorem lc_map (X : Scheme.{u}) {R S : Type (u+1)} [CommRing R] [CommRing S] (g : R →+* S) :
    (etaleConstants X).map (AddCommGrpCat.ofHom g.toAddMonoidHom) ≫ (lc X S).hom =
      (lc X R).hom ≫ AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom g.toAddMonoidHom) :=
  constantSections_map X (Scheme.Etale.mk (𝟙 X)) _

variable {p : ℕ} [hp : Fact p.Prime] {T : Type u} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation) [Fact (¬IsUnit (p : T ⧸ P.ideal))]
    (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E]
    (hb : P.IsBounded) (perf : Function.Bijective (DeltaRing.frobenius p T))

local notation "X₀" => Spec (CommRingCat.of (ModP E p))
local notation "X₁" => Spec (CommRingCat.of (Localization.Away (p : T ⧸ P.ideal)))

/-- Tilting at the level of étale sections, including prisms with torsion in the quotient. -/
public def genericEtaleConstants (R : Type (u+1)) [CommRing R] :
    (etaleConstants (X₀)).obj (AddCommGrpCat.of R) ≅
    (etaleConstants (X₁)).obj (AddCommGrpCat.of R) :=
  lc (X₀) R ≪≫ (genericConstantsWithTorsion P D E hb perf R).toAddEquiv.toAddCommGrpIso ≪≫
    (lc (X₁) R).symm

/-- Naturality includes all the reduction maps in the tower of finite coefficients. -/
public theorem genericEtaleConstants_map {R S : Type (u+1)} [CommRing R] [CommRing S] (g : R →+* S) :
    (etaleConstants (X₀)).map (AddCommGrpCat.ofHom g.toAddMonoidHom) ≫
      (genericEtaleConstants P D E hb perf S).hom =
    (genericEtaleConstants P D E hb perf R).hom ≫
      (etaleConstants (X₁)).map (AddCommGrpCat.ofHom g.toAddMonoidHom) := by
  apply (cancel_mono (lc (X₁) S).hom).mp
  simp only [genericEtaleConstants, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, lc_map, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, lc_map, Category.assoc]
  congr 1
  ext f x
  exact DFunLike.congr_fun (genericConstantsWithTorsion_map P D E hb perf g f) x

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
