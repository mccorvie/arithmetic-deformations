module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Terms
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Change

/-! Computing the ambient map of complexes on restricted crystalline thickenings. -/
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

/-- The image of a smaller open lies inside the upper open whenever the
smaller one is contained in its preimage. -/
theorem image_le (U : A.obj.thickening.target.scheme.Opens)
    (V : B.obj.thickening.target.scheme.Opens) (h : U ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ V) :
    (H) U ≤ V := by
  let e := IsHomeomorph.homeomorph g.hom.hom.targetHom.hom.base (Reduction.homeomorph g)
  intro x hx
  change e.symm x ∈ U at hx
  have hh : e (e.symm x) ∈ V := h hx
  rwa [e.apply_symm_apply] at hh

private theorem restrict_comp {P Q : CrystallineThickening T} (b : P ⟶ Q)
    (U₀ : P.obj.thickening.target.scheme.Opens) (V₀ : Q.obj.thickening.target.scheme.Opens)
    (i : U₀ ≤ b.hom.targetHom.hom ⁻¹ᵁ V₀) :
    (restrictOpenLE P i ≫ restrictOpenMap b V₀) ≫ Q.restrictOpenHom V₀ =
      P.restrictOpenHom U₀ ≫ b := by
  rw [Category.assoc, restrictOpenMap_restrictOpenHom, restrictOpenLE_restrictOpenHom_assoc]

/-- Change of site and the open restriction of a reduction compose to
the map of thickenings induced by the original reduction. -/
theorem changeOpen_openMap (U : A.obj.thickening.target.scheme.Opens)
    (V : B.obj.thickening.target.scheme.Opens) (h : U ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ V) :
    changeOpen σ A U ≫ openMap g U ≫ restrictOpenLE B (image_le σ A g U V h) =
      restrictOpenLE (A') h ≫ restrictOpenMap g.hom V := by
  apply (cancel_mono (B.restrictOpenHom V)).mp
  rw [Category.assoc, Category.assoc, restrictOpenLE_restrictOpenHom, openMap_comp g U,
    ← Category.assoc, changeOpen_restrictOpenHom σ A U]
  exact (restrict_comp g.hom U V h).symm

local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
local notation:max "ho" Z:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf Z)
local notation:max "M" Z:arg => model (ho Z)
local notation:max "abF" Z:arg => underlying (base Z) (smallTopology Z)

/-- Forgetting coefficients and evaluating the extended model in a
nonnegative degree gives the sheaf of tensor differential forms. -/
@[expose] def modelValue (S : GlobalCrystallineSituation.{u}) (d : ℕ) :
    (abF S).obj ((M S).obj.X (d : ℤ)) ≅
      tensorDifferentialFormsSheaf (SheafOfModules.unit (structureSheaf S)) d :=
  (abF S).mapIso (modelTerm S d) ≪≫
    (HomologicalComplex.eval _ _ d).mapIso (modelNatForget (ho S))

/-- After forgetting coefficients, the component of the map on the
extended complex acts through the geometric map of sheafified forms. -/
theorem modelValue_step [IsAffine T.S.scheme] (d : ℕ) :
    (ab (base T)).map (((modelMap σ).hom.f (d : ℤ)).hom.app (op A)) ≫
      (modelValue S d).hom.hom.app (op A) =
    (modelValue T d).hom.hom.app (op (A')) ≫ (sheafMap σ d).hom.app (op A) := by
  have h := congrArg (fun f => (ab (base T)).map (f.hom.app (op A))) (modelMap_term σ d)
  change (ab (base T)).map (_ ≫ _) = (ab (base T)).map (_ ≫ _) at h
  rw [Functor.map_comp, Functor.map_comp] at h
  change _ ≫ (ab (base S)).map ((modelTerm S d).hom.hom.app (op A)) ≫
    ((modelNatForget (ho S)).hom.f d).hom.app (op A) =
    ((ab (base T)).map ((modelTerm T d).hom.hom.app (op (A'))) ≫
      ((modelNatForget (ho T)).hom.f d).hom.app (op (A'))) ≫ _
  erw [← Category.assoc, h, Category.assoc, termMap_forget, Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
