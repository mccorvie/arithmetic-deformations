module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Action
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Projection
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Terms
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Zero

/-!
Coefficient calculation. After the two degree-zero identifications,
the chain map induced on coefficients acts by restriction of the
structure sheaf along the site functor.
-/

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

private theorem degree_zero {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (U : C ⥤ E) (V : D ⥤ E) {X Y Z K : C} {X' Y' Z' K' : D}
    (p : X ⟶ Y) (q : X' ⟶ Y') [IsIso p] [IsIso q] (a : X ≅ Z) (b : X' ≅ Z')
    (d : Z ⟶ K) (e : Z' ⟶ K') (f : U.obj Z ⟶ V.obj Z')
    (g : U.obj K ⟶ V.obj K') (i : U.obj Y ⟶ V.obj Y')
    (h : f ≫ V.map e = U.map d ≫ g)
    (hi : U.map p ≫ i = (U.map a.hom ≫ f ≫ V.map b.inv) ≫ V.map q) :
    i ≫ V.map (inv q ≫ b.hom ≫ e) = U.map (inv p ≫ a.hom ≫ d) ≫ g := by
  apply (cancel_epi (U.map p)).mp
  rw [← Category.assoc, hi, Category.assoc, ← V.map_comp, IsIso.hom_inv_id_assoc,
    Category.assoc, Category.assoc, ← V.map_comp, b.inv_hom_id_assoc, h,
    ← Category.assoc (U.map p), ← U.map_comp, IsIso.hom_inv_id_assoc, U.map_comp,
    Category.assoc]

section
variable (S : GlobalCrystallineSituation.{u})
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "ho" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)

/-- Identify the linear single complex in degree zero with the linear
sheaf of zeroth tensor forms. -/
@[expose] def coefficientTerm (hs : ActionCompatible S) :
    (single O).obj.X 0 ≅ (modelNat ho).X 0 :=
  have := projection_zero S
  (asIso ((truncation ho).hom.f 0)).symm ≪≫
    (HomologicalComplex.eval _ _ 0).mapIso
      ((ObjectProperty.ι _).mapIso (presentation S hs)) ≪≫ modelTerm S 0

/-- The underlying zero term, identified with the structure crystal. -/
@[expose] def coefficientUnit (hs : ActionCompatible S) :
    (underlying Γ(S.S.scheme, ⊤) (smallTopology S)).obj ((single O).obj.X 0) ≅ abelianSheaf O :=
  (underlying Γ(S.S.scheme, ⊤) (smallTopology S)).mapIso (coefficientTerm S hs) ≪≫
    (HomologicalComplex.eval _ _ 0).mapIso (modelNatForget ho) ≪≫
      tensorDifferentialFormsSheafZeroIso S O

/-- The degree zero comparison obtained from projection onto the coefficient
crystal agrees with the usual identification for extension by zero. -/
theorem coefficientUnit_eq (hs : ActionCompatible S) :
    (coefficientUnit S hs).hom =
      (underlying Γ(S.S.scheme, ⊤) (smallTopology S)).map ((singleExtension O).hom.f 0) := by
  let V := underlying Γ(S.S.scheme, ⊤) (smallTopology S)
  have := projection_zero S
  apply (cancel_epi (V.map ((truncation ho).hom.f 0))).mp
  have hp : V.map ((presentation S hs).hom.hom.f 0) ≫ (modelForget ho).hom.hom.f 0 =
      (complexForget ho).hom.hom.f 0 :=
    congrArg (fun z => z.hom.f 0) (presentation_forget S hs)
  erw [truncation_singleExtension, ← hp, Category.assoc, ← Category.assoc
    ((modelForget ho).hom.hom.f 0), modelForget_zero]
  change V.map ((truncation ho).hom.f 0) ≫
    V.map (inv ((truncation ho).hom.f 0) ≫ (presentation S hs).hom.hom.f 0 ≫
      (modelTerm S 0).hom) ≫ (modelNatForget ho).hom.f 0 ≫
        (tensorDifferentialFormsSheafZeroIso S O).hom = _
  erw [← Category.assoc, ← V.map_comp, IsIso.hom_inv_id_assoc, V.map_comp, Category.assoc]

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "V" => underlying R J
local notation "U" => sitePull σ
local notation:max "mc" L:arg => Functor.mapCochainComplexPlus L

private theorem term_zero :
    (V).map (termMap σ 0) ≫ (modelNatForget hO).hom.f 0 =
      ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map
        ((modelNatForget hO').hom.f 0) ≫ sheafMap σ 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun A => ?_))
  exact termMap_forget σ 0 A

variable [IsAffine T.S.scheme]

/-- The semilinear map of the actual crystalline de Rham complexes. -/
@[expose] def onComplex (ht : ActionCompatible T) (hs : ActionCompatible S) :
    (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO) :=
  (mc U).map (presentation T ht).hom ≫ modelMap σ ≫ (mc W).map (presentation S hs).inv

/-- Under the linear zero-term identifications the coefficient map is
exactly the previously constructed reduction of sheaves of zero-forms. -/
theorem onComplex_zero (ht : ActionCompatible T) (hs : ActionCompatible S) :
    (coefficientMap σ (onComplex σ ht hs)).hom.f 0 ≫ (W).map (coefficientTerm S hs).hom =
      (U).map (coefficientTerm T ht).hom ≫ termMap σ 0 := by
  have := projection_zero T
  have := projection_zero S
  have hc := congrArg (fun α : (mc U).obj (complex hO') ⟶ (mc W).obj (single O) =>
    α.hom.f 0) (coefficientMap_comm σ (onComplex σ ht hs))
  exact degree_zero U W ((truncation hO').hom.f 0) ((truncation hO).hom.f 0)
    ((HomologicalComplex.eval _ _ 0).mapIso ((ObjectProperty.ι _).mapIso (presentation T ht)))
    ((HomologicalComplex.eval _ _ 0).mapIso ((ObjectProperty.ι _).mapIso (presentation S hs)))
    (modelTerm T 0).hom (modelTerm S 0).hom ((modelMap σ).hom.f 0) (termMap σ 0)
    ((coefficientMap σ (onComplex σ ht hs)).hom.f 0) (modelMap_term σ 0) hc

/-- After identifying the underlying coefficient sheaves, reduction
is the tautological restriction of the structure crystal on the site.
The map on the left is the component of a linear chain map. -/
theorem onComplex_coefficients (ht : ActionCompatible T) (hs : ActionCompatible S) :
    (V).map ((coefficientMap σ (onComplex σ ht hs)).hom.f 0) ≫ (coefficientUnit S hs).hom =
      ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map (coefficientUnit T ht).hom := by
  have h := (V).congr_map (onComplex_zero σ ht hs)
  rw [Functor.map_comp, Functor.map_comp] at h
  simp only [coefficientUnit, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc ((V).map (termMap σ 0)),
    term_zero, Category.assoc, sheafMap_zero]
  rfl

/-- A linear map of the single complexes acts by restriction on the
underlying sheaf of sections. -/
@[expose] def RestrictsCoefficients (ht : ActionCompatible T) (hs : ActionCompatible S)
    (k : (mc U).obj (single O') ⟶ (mc W).obj (single O)) : Prop :=
  (V).map (k.hom.f 0) ≫ (coefficientUnit S hs).hom =
    ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map (coefficientUnit T ht).hom

/-- A coefficient map with this effect on sections is unique as a map of
linear complexes. Faithfulness here is only used on sheaves. -/
theorem coefficient_characterization (ht : ActionCompatible T) (hs : ActionCompatible S)
    (k : (mc U).obj (single O') ⟶ (mc W).obj (single O)) :
    RestrictsCoefficients σ ht hs k ↔ k = coefficientMap σ (onComplex σ ht hs) := by
  constructor
  · intro h
    refine ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun i => ?_))
    by_cases hi : i = 0
    · subst i
      apply (forgetAction.{u+1} J R).map_injective
      refine (cancel_mono (coefficientUnit S hs).hom).mp ?_
      exact Eq.trans h (onComplex_coefficients σ ht hs).symm
    · exact ((W).map_isZero (single_zero S i hi)).eq_of_tgt _ _
  · rintro rfl
    exact onComplex_coefficients σ ht hs

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
