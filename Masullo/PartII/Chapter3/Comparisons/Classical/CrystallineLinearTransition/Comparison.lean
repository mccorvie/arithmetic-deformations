module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Ambient

/-!
A diagram chase for passing from the coefficient complexes to the
smooth comparison, and the unit criterion for the existing restriction.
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
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  (H : C ⥤ E) (L : D ⥤ E) (R : D ⥤ C) (z : R ⋙ H ≅ L)

/-- Scalar transport of a semilinear arrow through a commuting triangle
of functors. -/
@[expose] def move {X : C} {Y : D} (g : X ⟶ R.obj Y) :
    H.obj X ⟶ L.obj Y :=
  H.map g ≫ z.hom.app Y

private theorem move_square {X Y : C} {X' Y' : D} {u : X ⟶ Y} {v : X' ⟶ Y'}
    {s : X ⟶ R.obj X'} {t : Y ⟶ R.obj Y'} (eq : u ≫ t = s ≫ R.map v) :
    H.map u ≫ move H L R z t = move H L R z s ≫ L.map v := by
  rw [move, move, ← Category.assoc, ← H.map_comp, eq, H.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (z.hom.naturality v)

private theorem inverse_square {X Y : C} {X' Y' : D}
    (u : X ⟶ Y) (v : X' ⟶ Y') [IsIso u] [IsIso v]
    {s : X ⟶ R.obj X'} {t : Y ⟶ R.obj Y'} (eq : u ≫ t = s ≫ R.map v) :
    inv u ≫ s = t ≫ R.map (inv v) := by
  apply (cancel_epi u).mp
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, eq, Category.assoc, ← R.map_comp,
    IsIso.hom_inv_id, R.map_id, Category.comp_id]

/-- A comparison obtained by inverting the 07LM projection and then
restricting to the lifting commutes with changes of base if the source
map is compatible on the coefficient complex. -/
theorem comparison_square {I X Y Z : C} {I' X' Y' Z' : D}
    (s : I ⟶ X) (s' : I' ⟶ X')
    (a : Y ⟶ X) (a' : Y' ⟶ X') [IsIso a] [IsIso a']
    (p : Y ⟶ Z) (p' : Y' ⟶ Z')
    (i : H.obj I ⟶ L.obj I') (c : X ⟶ R.obj X') (d : Y ⟶ R.obj Y') (e : Z ⟶ R.obj Z')
    (hs : i ≫ L.map s' = H.map s ≫ move H L R z c)
    (ha : a ≫ c = d ≫ R.map a') (hp : p ≫ e = d ≫ R.map p') :
    i ≫ L.map ((s' ≫ inv a') ≫ p') =
      H.map ((s ≫ inv a) ≫ p) ≫ move H L R z e := by
  have h₁ := move_square H L R z (inverse_square R a a' ha)
  have h₂ := move_square H L R z hp
  rw [L.map_comp, L.map_comp, H.map_comp, H.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc, hs, Category.assoc, ← Category.assoc (move H L R z c),
    ← h₁, Category.assoc, h₂]

end

section
variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "F" => crystallineΓ S
local notation "L" => ambientΓ B
local notation "P" => restrictAmbient B
local notation "t" => (restrictSections B : F ⟶ P ⋙ L)

/-- A test on linear complexes of injectives for the value of the
imported derived restriction. -/
@[expose] def RestrictionUnit : Prop :=
  ∀ (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} R))),
    (∀ i, Injective (K.obj.as.X i)) →
    (F).rightDerivedFunctorPlusUnith.app K ≫ (restriction B).app K =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app K) ≫
        (L).rightDerivedFunctorPlusUnith.app ((P).mapHomotopyCategoryPlus.obj K)

/-- The unit test suffices to identify derived restriction on every
bounded below linear complex. -/
theorem restriction_eq (h : RestrictionUnit B) : restriction B = push P t := by
  refine compareOnInjectives _ _ ?_ ?_
  · intro K M i hi
    have : IsIso (Plus.Qh.map ((P).mapHomotopyCategoryPlus.map i)) :=
      (NatIso.isIso_map_iff (P).mapDerivedCategoryPlusFactorsh i).mp
        ((P).mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
    exact (L).rightDerivedFunctorPlus.map_isIso _
  · intro K hK
    have : IsIso ((F).rightDerivedFunctorPlusUnith.app K) := by infer_instance
    apply (cancel_epi ((F).rightDerivedFunctorPlusUnith.app K)).mp
    exact (h K hK).trans (push_unit P t K).symm

end

/-- The component formula needed from the imported derived augmentation. -/
@[expose] def ProjectionFormula (S : GlobalCrystallineSituation.{u}) : Prop :=
  augmentation S = (crystallineΓ S).rightDerivedFunctorPlus.map (Plus.Qh.map
    ((HomotopyCategory.Plus.quotient _).map
      (truncation (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)))))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
