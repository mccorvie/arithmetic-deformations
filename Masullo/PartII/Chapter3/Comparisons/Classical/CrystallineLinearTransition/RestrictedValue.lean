module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.RestrictedStep

/-! Comparison of the ambient map of complexes on restricted crystalline thickenings. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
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

variable [IsAffine T.S.scheme] (U : A.obj.thickening.target.scheme.Opens)
    (V : B.obj.thickening.target.scheme.Opens) (h : U ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ V)

/-- On the extended model, apply ambient reduction and the transfer between sites. -/
@[expose] def restrictedForms :
    (mc (pull g)).obj ((mc (restrictAmbient B)).obj (M T)) ⟶
      (mc (scalars Z r)).obj ((mc (restrictAmbient A)).obj (M S)) :=
  reduce g (M T) ≫ transfer σ A (modelMap σ)

/-- Evaluation of the actual extended comparison on a pair of opens. -/
@[expose] def restrictedComponent (i : ℤ) :=
  ((M T).obj.X i).obj.map (restrictOpenLE B (image_le σ A g U V h)).op ≫
    ((restrictedForms σ A g).hom.f i).hom.app (op U)

/-- The evaluation factors through the single arrow of restricted thickenings. -/
theorem restrictedComponent_eq (i : ℤ) :
    restrictedComponent σ A g U V h i =
      ((M T).obj.X i).obj.map (restrictOpenLE (A') h ≫ restrictOpenMap g.hom V).op ≫
        ((modelMap σ).hom.f i).hom.app (op (A.restrictOpen U)) := by
  unfold restrictedComponent restrictedForms
  change _ ≫ (((reduce g (M T)).hom.f i).hom.app (op U) ≫
    ((transfer σ A (modelMap σ)).hom.f i).hom.app (op U)) = _
  erw [reduce_app g (M T) i U, transfer_app σ A (modelMap σ) i U, ← changeOpen_openMap σ A g U V h]
  erw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

/-- On tensor forms this is the geometric arrow followed by the
sheafification of the base change morphism. -/
theorem restrictedComponent_value (d : ℕ) :
    (ab (base T)).map (restrictedComponent σ A g U V h (d : ℤ)) ≫
      (modelValue S d).hom.hom.app (op (A.restrictOpen U)) =
    (modelValue T d).hom.hom.app (op (B.restrictOpen V)) ≫
      (tensorDifferentialFormsSheaf (SheafOfModules.unit (structureSheaf T)) d).obj.map
        (restrictOpenLE (A') h ≫ restrictOpenMap g.hom V).op ≫
      (sheafMap σ d).hom.app (op (A.restrictOpen U)) := by
  erw [restrictedComponent_eq, Functor.map_comp, Category.assoc]
  erw [modelValue_step σ (A.restrictOpen U) d]
  have hn := (modelValue T d).hom.hom.naturality
    (restrictOpenLE (A') h ≫ restrictOpenMap g.hom V).op
  erw [← Category.assoc, hn, Category.assoc]

/-- Express a section of the tensor sheaf as a section of the extended model. -/
@[expose] def asModel (S : GlobalCrystallineSituation.{u}) (A : CrystallineThickening S)
    (d : ℕ) :=
  (modelValue S d).inv.hom.app (op A)

private theorem inverse_square {C : Type*} [Category* C] {L D N P : C}
    (e : L ≅ D) (f : N ≅ P) (a : L ⟶ N) (b : D ⟶ P) (h : a ≫ f.hom = e.hom ≫ b) :
    e.inv ≫ a = b ≫ f.inv := by
  rw [← cancel_mono f.hom, Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Evaluation on sections of the tensor sheaf computes the ambient map
on the corresponding sections of the extended model. -/
theorem restrictedComponent_apply (d : ℕ)
    (x : (tensorDifferentialFormsSheaf (SheafOfModules.unit (structureSheaf T)) d).obj.obj
      (op (B.restrictOpen V))) :
    restrictedComponent σ A g U V h (d : ℤ) (asModel T (B.restrictOpen V) d x) =
      asModel S (A.restrictOpen U) d
        ((sheafMap σ d).hom.app (op (A.restrictOpen U))
          ((tensorDifferentialFormsSheaf (SheafOfModules.unit (structureSheaf T)) d).obj.map
            (restrictOpenLE (A') h ≫ restrictOpenMap g.hom V).op x)) := by
  let e := ((sheafToPresheaf _ _).mapIso (modelValue T d)).app (op (B.restrictOpen V))
  let f := ((sheafToPresheaf _ _).mapIso (modelValue S d)).app (op (A.restrictOpen U))
  exact ConcreteCategory.congr_hom (inverse_square e f _ _
    (restrictedComponent_value σ A g U V h d)) x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
