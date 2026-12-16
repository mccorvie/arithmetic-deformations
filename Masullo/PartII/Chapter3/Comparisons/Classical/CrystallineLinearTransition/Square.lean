module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Composition

/-!
Base change for derived restriction maps along a square of sites.
The proof compares units on complexes of injectives. No faithfulness of
a forgetful functor on derived categories is used.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {C D E V : Type*} [Category* C] [Category* D] [Category* E] [Category* V]
  [Abelian C] [Abelian D] [Abelian E] [Abelian V]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ V} {G : D ⥤ V} {H : E ⥤ V} [F.Additive] [G.Additive] [H.Additive]
  {P : C ⥤ D} {Q : D ⥤ E} {R : C ⥤ E}
  [P.Additive] [Q.Additive] [R.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (α : F ⟶ P ⋙ G) (β : G ⟶ Q ⋙ H) (δ : R ⟶ P ⋙ Q) (γ : F ⟶ R ⋙ H)

local notation:max "h" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "t" α:arg => Functor.mapHomotopyCategoryPlusNatTrans α
local notation:max "uF" F:arg => Functor.rightDerivedFunctorPlusUnith F
local notation:max "RF" F:arg => Functor.rightDerivedFunctorPlus F

private theorem t_comp {J K L : C ⥤ V} [J.Additive] [K.Additive] [L.Additive]
    (a : J ⟶ K) (b : K ⟶ L) (X : HomotopyCategory.Plus C) :
    (t (a ≫ b)).app X = (t a).app X ≫ (t b).app X := by
  refine ObjectProperty.hom_ext _ ?_
  exact congrArg (fun v => NatTrans.app v X.obj) (NatTrans.mapHomotopyCategory_comp (.up ℤ) a b)

private def cell : h R ⟶ h P ⋙ h Q where
  app X := (t δ).app X
  naturality X Y i := by
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨i, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective i
    exact (t δ).naturality ((HomotopyCategory.Plus.quotient C).map i)

private theorem on_injectives
    (e : α ≫ Functor.whiskerLeft P β = γ ≫ Functor.whiskerRight δ H)
    (X : HomotopyCategory.Plus C) (hX : ∀ n, Injective (X.obj.as.X n)) :
    (push P α).app X ≫ (push Q β).app ((h P).obj X) =
      (push R γ).app X ≫ (RF H).map (Plus.Qh.map ((t δ).app X)) := by
  have : IsIso ((uF F).app X) := by infer_instance
  apply (cancel_epi ((uF F).app X)).mp
  have hn := (uF H).naturality ((t δ).app X)
  dsimp only [Functor.comp_map] at hn
  have he : (t α).app X ≫ (t β).app ((h P).obj X) =
      (t γ).app X ≫ (h H).map ((t δ).app X) := by
    have eq := congrArg (fun η => (t η).app X) e
    rw [t_comp, t_comp] at eq
    exact eq
  erw [← Category.assoc, push_unit, Category.assoc,
    push_unit, ← Category.assoc, ← Plus.Qh.map_comp, he, Plus.Qh.map_comp, Category.assoc, hn,
    ← Category.assoc ((uF F).app X), push_unit, Category.assoc]

/-- Derived restriction for a square commuting up to a transformation
from the direct pullback to the composite pullback. -/
theorem push_square
    (e : α ≫ Functor.whiskerLeft P β = γ ≫ Functor.whiskerRight δ H)
    (X : HomotopyCategory.Plus C) :
    (push P α).app X ≫ (push Q β).app ((h P).obj X) =
      (push R γ).app X ≫ (RF H).map (Plus.Qh.map ((t δ).app X)) := by
  let b := Functor.whiskerLeft (h P) (push Q β)
  let c := Functor.whiskerRight (cell δ) (Plus.Qh ⋙ RF H)
  have key : push P α ≫ b = push R γ ≫ c := by
    refine compareOnInjectives _ _ ?_ (on_injectives α β δ γ e)
    intro K L i hi
    have hiP : IsIso (Plus.Qh.map ((h P).map i)) :=
      (NatIso.isIso_map_iff P.mapDerivedCategoryPlusFactorsh i).mp
        (P.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
    have hiQ : IsIso (Plus.Qh.map ((h Q).map ((h P).map i))) :=
      (NatIso.isIso_map_iff Q.mapDerivedCategoryPlusFactorsh ((h P).map i)).mp
        (Q.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map ((h P).map i)))
    exact (RF H).map_isIso _
  exact NatTrans.congr_app key X

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
