module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Push

/-!
Composition of the derived restriction maps for two changes of sites.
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
  (α : F ⟶ P ⋙ G) (β : G ⟶ Q ⋙ H) (δ : P ⋙ Q ⟶ R) (γ : F ⟶ R ⋙ H)

local notation:max "h" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "t" α:arg => Functor.mapHomotopyCategoryPlusNatTrans α
local notation:max "uF" F:arg => Functor.rightDerivedFunctorPlusUnith F
local notation:max "RF" F:arg => Functor.rightDerivedFunctorPlus F

private theorem t_comp {J K L : C ⥤ V} [J.Additive] [K.Additive] [L.Additive]
    (a : J ⟶ K) (b : K ⟶ L) (X : HomotopyCategory.Plus C) :
    (t (a ≫ b)).app X = (t a).app X ≫ (t b).app X := by
  refine ObjectProperty.hom_ext _ ?_
  exact congrArg (fun v => NatTrans.app v X.obj) (NatTrans.mapHomotopyCategory_comp (.up ℤ) a b)

private def cell : h P ⋙ h Q ⟶ h R where
  app X := (t δ).app X
  naturality X Y i := by
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨i, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective i
    exact (t δ).naturality ((HomotopyCategory.Plus.quotient C).map i)

private theorem on_injectives
    (e : α ≫ Functor.whiskerLeft P β ≫ Functor.whiskerRight δ H = γ)
    (X : HomotopyCategory.Plus C) (hX : ∀ n, Injective (X.obj.as.X n)) :
    (push P α).app X ≫ (push Q β).app ((h P).obj X) ≫
      (RF H).map (Plus.Qh.map ((t δ).app X)) = (push R γ).app X := by
  have : IsIso ((uF F).app X) := by infer_instance
  apply (cancel_epi ((uF F).app X)).mp
  have hn := (uF H).naturality ((t δ).app X)
  dsimp only [Functor.comp_map] at hn
  have he : (t α).app X ≫ (t β).app ((h P).obj X) ≫
      (h H).map ((t δ).app X) = (t γ).app X := by
    rw [← e, t_comp, t_comp]
    rfl
  erw [← Category.assoc, push_unit, Category.assoc, ← Category.assoc ((uF G).app _),
    push_unit, Category.assoc, ← hn, ← Category.assoc, ← Category.assoc, ← Plus.Qh.map_comp,
    ← Plus.Qh.map_comp, Category.assoc, he, push_unit]

/-- Transitivity for derived restrictions, including a comparison between
the composite pullback and direct pullback which need not be invertible. -/
theorem push_comp
    (e : α ≫ Functor.whiskerLeft P β ≫ Functor.whiskerRight δ H = γ)
    (X : HomotopyCategory.Plus C) :
    (push P α).app X ≫ (push Q β).app ((h P).obj X) ≫
      (RF H).map (Plus.Qh.map ((t δ).app X)) = (push R γ).app X := by
  let b := Functor.whiskerLeft (h P) (push Q β)
  let c := Functor.whiskerRight (cell δ) (Plus.Qh ⋙ RF H)
  have key : push P α ≫ b ≫ c = push R γ := by
    refine compareOnInjectives _ _ ?_ (on_injectives α β δ γ e)
    intro K L i hi
    have hiR : IsIso (Plus.Qh.map ((h R).map i)) :=
      (NatIso.isIso_map_iff R.mapDerivedCategoryPlusFactorsh i).mp
        (R.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
    exact (RF H).map_isIso _
  exact NatTrans.congr_app key X

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
