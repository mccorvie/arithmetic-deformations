module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ModelDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartDescend
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartModelDescent
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartBasePost

/-! Comparison of chart restriction and genuine ambient reduction after applying derived sections. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
    (A : CrystallineThickening S) {B : CrystallineThickening T}

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "A'" => Functor.obj j A
variable (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) B)
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph
  g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
open CrystallineThickening
local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
local notation:max "ho" Z:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf Z)
local notation:max "M" Z:arg => model (ho Z)
local notation:max "abF" Z:arg => underlying (base Z) (smallTopology Z)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
variable {C : Type u} [Preorder C]
    (s : C ⥤ A.obj.thickening.target.scheme.Opensᵒᵖ)
    (t : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)

variable [IsAffine T.S.scheme]
    {R D : Type u} [CommRing R] [CommRing D] (q : R →+* D)
    (a : R ≃+* Γ(T.S.scheme, ⊤)) (b : D ≃+* Γ(S.S.scheme, ⊤))

local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation "eqn" => Eq (RingHom.comp (RingEquiv.toRingHom b) q)
  (RingHom.comp r (RingEquiv.toRingHom a))
local notation "Y" => Functor.comp t (openPDForms B a)
local notation "X" => Functor.comp s (openPDForms A b)

variable {E : Type u} [CommRing E] (m : E →+* R)
local notation:max "res" k:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars k)

/-- The prescribed geometric map between linear models agrees, after descending
and restricting scalars, with the induced map on derived chart sections. -/
theorem modelDiagramStep_descent
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop) (h : eqn)
    (hs : ∀ x : A.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (ht : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (t.obj c).unop})
    (us : ∀ c, IsAffineOpen (s.obj c).unop) (ut : ∀ c, IsAffineOpen (t.obj c).unop) :
    chartOverBase m q (chartLimitStep q (modelDiagramStep σ A g s t q a b i h)) ≫
        (res (q.comp m)).map (chartModelSectionsIso A s b hs us).hom =
      (res m).map (chartModelSectionsIso B t a ht ut).hom ≫
        overBaseMap m a.toRingHom (q.comp m) b.toRingHom r
          (scalar_base_comm q a.toRingHom b.toRingHom r m h) (descend σ A g (modelMap σ)) := by
  erw [chartModelSectionsIso_hom, chartModelSectionsIso_hom]
  exact chartBaseStep_post q a.toRingHom b.toRingHom r m h
    (restrictedDiagram σ A g s t i) (descend σ A g (modelMap σ)) _ _
    (restrictedDiagram_descent σ A g s t i hs ht)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
