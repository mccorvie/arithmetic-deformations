module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Hyper
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Charts
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-! Explicit comparisons underlying the identification of derived chart
sections. These are the comparisons used in GlobalFibre and RelativeOperators,
retaining the morphisms rather than only existence of isomorphisms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat
variable {A : Type} [CommRing A] (X : Scheme.{0}) (ι : ℤ →+* A)
local notation "J₀" => X.smallEtaleTopology
local notation "J₁" => Scheme.AffineEtale.topology X

/-- Scalar restriction through sheafification using the comparison of
adjunctions on the affine basis and the equivalence with the small site. -/
def forgetSheafIso :
    forgetChartScalars X ι ⋙ sheafify X ℤ ≅
      sheafify X A ⋙ sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι) := by
  let U := (ModuleCat.restrictScalars.{0,0,0} ι)
  let D := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} A)
  let Z := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} ℤ)
  let p := presheafToSheaf J₁ (ModuleCat.{0} A)
  let q := presheafToSheaf J₁ (ModuleCat.{0} ℤ)
  let e := sheafComposeNatIso J₁ U (sheafificationAdjunction J₁ _) (sheafificationAdjunction J₁ _)
  let b : sheafCompose J₀ U ⋙ Z.inverse ≅ D.inverse ⋙ sheafCompose J₁ U := Iso.refl _
  refine Functor.fullyFaithfulCancelRight Z.inverse ?_
  exact Functor.isoWhiskerLeft (forgetChartScalars X ι ⋙ q) Z.unitIso.symm ≪≫ e ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft p D.unitIso) (sheafCompose J₁ U) ≪≫
    Functor.isoWhiskerLeft (p ⋙ D.functor) b.symm

private theorem homology_scalar (K : CochainComplex (ModuleCat.{0} A) ℤ) (j : ℤ) (r : A) :
    homologyMap (r • 𝟙 K) j = r • 𝟙 (K.homology j) := by
  have h : homologyMap (r • 𝟙 K) j = r • homologyMap (𝟙 K) j := by
    change ShortComplex.homologyMap
      ((shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K)) = _
    rw [show (shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K) = r •
      (shortComplexFunctor (ModuleCat.{0} A) upZ j).map (𝟙 K) by rfl]
    apply ShortComplex.homologyMap_smul
  rw [h, homologyMap_id]

private theorem scalar_restrict (K : CochainComplex (ModuleCat.{0} A) ℤ) (j : ℤ) (r : A) :
    let e := (K.sc j).mapHomologyIso (ModuleCat.restrictScalars.{0,0,0} ι)
    homologyMap (((action r ι).mapHomologicalComplex upZ).app K) j ≫ e.hom =
      e.hom ≫ (ModuleCat.restrictScalars.{0,0,0} ι).map (r • 𝟙 (K.homology j)) := by
  intro e
  rw [← homology_scalar]
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (ModuleCat.{0} A) upZ j).map (r • 𝟙 K)) (ModuleCat.restrictScalars.{0,0,0} ι)

/-- Compare homology after restricting scalars with the restricted
homology module. This one comparison respects every scalar at once. -/
def restrictHomologyIso (K : CochainComplex (ModuleCat.{0} A) ℕ) (j : ℤ) :
    let L := ((ModuleCat.restrictScalars.{0,0,0} ι).mapHomologicalComplex upN).obj K
    let M := (K.extend extN).homology j
    {e : (L.extend extN).homology j ≅ (ModuleCat.restrictScalars.{0,0,0} ι).obj M // ∀ r : A,
      homologyMap (extendMap (((action r ι).mapHomologicalComplex upN).app K) extN) j ≫ e.hom =
        e.hom ≫ (ModuleCat.restrictScalars.{0,0,0} ι).map (r • 𝟙 M)} := by
  intro L M
  let a := mapHomologicalComplexExtendIso (ModuleCat.restrictScalars.{0,0,0} ι) K extN
  let b := ((K.extend extN).sc j).mapHomologyIso (ModuleCat.restrictScalars.{0,0,0} ι)
  refine ⟨(homologyFunctor (ModuleCat.{0} ℤ) upZ j).mapIso a ≪≫ b, fun r => ?_⟩
  have h := mapHomologicalComplexExtendIso_inv_naturality_functor (ModuleCat.restrictScalars.{0,0,0} ι) K (action r ι) extN
  have he : extendMap (((action r ι).mapHomologicalComplex upN).app K) extN ≫ a.hom =
      a.hom ≫ ((action r ι).mapHomologicalComplex upZ).app (K.extend extN) := by
    rw [← cancel_epi a.inv, Iso.inv_hom_id_assoc, ← Category.assoc, ← h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  change _ ≫ homologyMap a.hom j ≫ b.hom = (homologyMap a.hom j ≫ b.hom) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, he, homologyMap_comp, Category.assoc,
    scalar_restrict, Category.assoc]

private def adjunctionIso {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : C} {K : D}
    (u : P ⟶ G.obj K)
    (hu : ∀ L, Function.Bijective (fun f : K ⟶ L => u ≫ G.map f)) :
    F.obj P ≅ K := by
  let f := (adj.homEquiv _ _).symm u
  let g := ((hu _).surjective (adj.unit.app P)).choose
  have hg := ((hu _).surjective (adj.unit.app P)).choose_spec
  have hg : u ≫ G.map g = adj.unit.app P := hg
  have hf : adj.unit.app P ≫ G.map f = u := (adj.homEquiv _ _).apply_symm_apply u
  refine ⟨f, g, (adj.homEquiv _ _).injective ?_, (hu _).injective ?_⟩
  · rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, hf, hg, G.map_id]
    exact (Category.comp_id _).symm
  · rw [Functor.map_comp, ← Category.assoc, hg, hf, G.map_id, Category.comp_id]

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)

/-- The morphism from termwise sheafification to the original sheaf
complex is adjoint to its chosen universal arrow. -/
def universalIso :
    ((sheafify X A).mapHomologicalComplex upN).obj (relChartComplex f G) ≅
      relEtaleComplex f G := by
  have : (relRestrictCharts X A).Additive := by unfold relRestrictCharts; infer_instance
  exact adjunctionIso ((chartAdj X A).mapHomologicalComplexAdjunction upN)
    (exists_relEtaleComplex f G).choose_spec.choose
    (exists_relEtaleComplex f G).choose_spec.choose_spec ≪≫
    eqToIso (relEtaleComplex_choice f G).symm

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
