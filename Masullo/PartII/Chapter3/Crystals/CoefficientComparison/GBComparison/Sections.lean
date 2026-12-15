module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Charts
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Modules
import Masullo.GeneralBases.Sec6_Zariski
import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Derived sections of the GB linear realization on the factorial charts

The acyclicity on each affine crystalline object comes from GB.
Restriction to the subcategory of charts requires the separate
contraction argument over each open.
-/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard CrystalSpace.smooth specialFibre_smooth
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts openLimits_additive lift_additive
universe u
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "σ" => Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of (A₀)))
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology B.scheme.carrier

open HomologicalComplex

section
variable {H : Situation.{u}} [Smooth H.f] {E : GlobalCris.Crystal H} {D : TensorTower (selfEmbedding H)}
  (L : LinearRealization D E) (I : InjectiveResolution L.sheaf)

private def underlyingResolution : InjectiveResolution L.sheaf.obj := by
  let G := sheafToPresheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
  have : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction _ _)
  have h : QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
    obtain ⟨v,hv,_⟩ := L.laws.coefficient
    apply (quasiIso_iff_evaluation _).mpr
    intro t
    exact crystal_resolution_sections E L.sheaf v hv I t.unop
  exact
    { cocomplex := (G.mapHomologicalComplex upN).obj I.cocomplex
      injective := fun n => G.injective_obj_of_injective (I.injective n)
      ι := (singleMapHomologicalComplex G upN 0).inv.app L.sheaf ≫
        (G.mapHomologicalComplex upN).map I.ι }
end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Derived sections of the actual GB
coefficient sheaf, computed using any injective sheaf resolution, agree
over all opens with the chosen factorial resolution after change of
base and universe. The quasi-isomorphism respects open restrictions. -/
public theorem factorial_sections (V : FactorialCharts B) (hv : V.Compatible)
    {E : GlobalCris.Crystal Sp} {D : TensorTower (selfEmbedding (Sp))} (L : LinearRealization D E)
    (I : InjectiveResolution L.sheaf) (K : InjectiveResolution (factorialDiagram V E)) :
    let G := sheafToPresheaf (zariski (Sp)) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))
    let U := (Functor.whiskeringRight B.scheme.Opensᵒᵖ _ _).obj (liftScalars σ)
    ∃ g : ((G ⋙ (closedOpen (Sp)).op.ran).mapHomologicalComplex upZ).obj I.cochainComplex ⟶
        ((openLimits (factorialProjection B) (A₀) ⋙ U).mapHomologicalComplex upZ).obj K.cochainComplex,
      QuasiIso g := by
  intro G U
  let R := factorialTest V
  let π := factorialProjection B
  let r := (closedOpen (Sp)).op
  have h (W : B.scheme.Opensᵒᵖ) (t : (GlobalCris.Object Sp)ᵒᵖ) (f : W ⟶ r.obj t) :
      ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
        Zigzag (𝟭 _) ((Functor.const _).obj o) :=
    factorial_contraction V hv W t.unop (leOfHom f.unop)
  let v : factorialDiagram V E ⋙ liftScalars σ ≅ R ⋙ L.sheaf.obj :=
    Functor.isoWhiskerLeft R (crystalModules_gb L).some
  obtain ⟨g,hg⟩ := moduleRan R π r σ (factorial_closed V hv) h v K (underlyingResolution L I)
  let a := (r.ran.mapHomologicalComplex upZ).mapIso
    (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat)
  exact ⟨a.hom ≫ g, (quasiIso_iff_comp_left a.hom g).mpr hg⟩

end Masullo.ADIV.CoefficientReduction
