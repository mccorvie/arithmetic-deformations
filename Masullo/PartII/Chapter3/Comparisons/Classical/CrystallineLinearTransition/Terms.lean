module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model

/-!
Evaluation after extension by zero. The constructed reduction has the
prescribed geometric component in every nonnegative degree.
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

section
open HomologicalComplex
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  (P : C ⥤ E) (W : D ⥤ E) [P.Additive] [W.Additive]
  (K : CochainComplex C ℕ) (L : CochainComplex D ℕ)

local notation "e" => ComplexShape.embeddingUpNat

private theorem extend_component
    (φ : (P.mapHomologicalComplex _).obj K ⟶ (W.mapHomologicalComplex _).obj L)
    (i : ℕ) :
    ((mapHomologicalComplexExtendIso P K e).inv ≫ extendMap φ e ≫
        (mapHomologicalComplexExtendIso W L e).hom).f (i : ℤ) ≫
      W.map (L.extendXIso e (i := i) (i' := (i : ℤ)) rfl).hom =
      P.map (K.extendXIso e (i := i) (i' := (i : ℤ)) rfl).hom ≫ φ.f i := by
  let q := mapHomologicalComplexExtendIso P K e
  have hi : IsIso (q.hom.f (i : ℤ)) := (HomologicalComplex.eval _ _ (i : ℤ)).map_isIso q.hom
  apply (cancel_epi (q.hom.f (i : ℤ))).mp
  have he := extendMap_mapHomologicalComplexExtendIso_f W L φ e (i := i) (i' := (i : ℤ)) rfl
  dsimp only [q]
  erw [← Category.assoc, ← comp_f, Iso.hom_inv_id_assoc, he, Category.assoc, Category.assoc,
    ← W.map_comp, Iso.inv_hom_id, W.map_id, Category.comp_id,
    mapHomologicalComplexExtendIso_hom_f P K e (i := i) (i' := (i : ℤ)) rfl, Category.assoc,
    ← Category.assoc (P.map _), ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.id_comp]

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "J" => smallTopology S
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "U" => sitePull σ

local notation "emb" => ComplexShape.embeddingUpNat

/-- The term of the explicit extended complex at a nonnegative degree. -/
@[expose] def modelTerm (S : GlobalCrystallineSituation.{u}) (i : ℕ) :
    (model (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))).obj.X (i : ℤ) ≅
      (modelNat (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))).X i :=
  HomologicalComplex.extendXIso _ emb rfl

/-- The reduction in every nonnegative degree is the map on linear forms. -/
theorem modelMap_term [IsAffine T.S.scheme] (i : ℕ) :
    (modelMap σ).hom.f (i : ℤ) ≫ (W).map (modelTerm S i).hom =
      (U).map (modelTerm T i).hom ≫ termMap σ i := by
  rw [← natMap_f]
  exact extend_component U W (modelNat hO') (modelNat hO) (natMap σ) i

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
