module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ScalarUnit

/-!
Compatibility of linear derived restriction with restriction of
scalars. The comparison is checked on complexes of injectives, using
the units on both sides of the scalar change.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.Cohomology.BoundedBelowComplexes
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {C C' D D' E E' : Type*}
  [Category* C] [Category* C'] [Category* D] [Category* D'] [Category* E] [Category* E']
  [Abelian C] [Abelian C'] [Abelian D] [Abelian D'] [Abelian E] [Abelian E']
  [EnoughInjectives C] [EnoughInjectives C'] [EnoughInjectives D] [EnoughInjectives D']
  [EnoughInjectives E]
  {F : C ⥤ E} {G : D ⥤ E} {F' : C' ⥤ E'} {G' : D' ⥤ E'}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  {U : C ⥤ C'} {V : D ⥤ D'} {M : E ⥤ E'} {P : C ⥤ D} {L : C' ⥤ D'}
  [U.Additive] [V.Additive] [M.Additive] [P.Additive] [L.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "un" X:arg => Functor.rightDerivedFunctorPlusUnith X
local notation:max "rf" X:arg => Functor.rightDerivedFunctorPlus X
local notation:max "df" X:arg => Functor.mapDerivedCategoryPlus X
local notation:max "fac" X:arg => Functor.mapDerivedCategoryPlusFactorsh X
local notation:max "ti" x:arg => Functor.mapHomotopyCategoryPlusNatIso x
local notation:max "tm" x:arg => Functor.mapHomotopyCategoryPlusNatTrans x

/-- Base change evaluated on the homotopy category. -/
@[expose] def exchange (a : U ⋙ F' ≅ F ⋙ M)
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I)) :
    mh U ⋙ Plus.Qh ⋙ rf F' ≅ (Plus.Qh ⋙ rf F) ⋙ df M :=
  Functor.isoWhiskerRight (fac U).symm (rf F') ≪≫
    Functor.isoWhiskerLeft Plus.Qh (derivedBaseChangePlusIso U M F F' a ha)

private theorem exchange_unit (a : U ⋙ F' ≅ F ⋙ M)
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I)) (K : HomotopyCategory.Plus C) :
    (un F').app ((mh U).obj K) ≫ (exchange a ha).hom.app K =
      Plus.Qh.map ((ti a).hom.app K) ≫ (fac M).inv.app ((mh F).obj K) ≫
        (df M).map ((un F).app K) :=
  scalar_unit U M F F' a ha K

variable (α : F ⟶ P ⋙ G) (β : F' ⟶ L ⋙ G')
  (a : U ⋙ F' ≅ F ⋙ M) (b : V ⋙ G' ≅ G ⋙ M)
  (δ : mh U ⋙ mh L ⟶ mh P ⋙ mh V)

/-- The square on homotopy complexes before applying the units. -/
@[expose] def Aligned : Prop :=
  ∀ K, (tm β).app ((mh U).obj K) ≫ (mh G').map (δ.app K) ≫
        (ti b).hom.app ((mh P).obj K) =
      (ti a).hom.app K ≫ (mh M).map ((tm α).app K)

private theorem exchange_injective
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I))
    (hb : ∀ I, Injective I → G'.rightAcyclic (V.obj I))
    (h : ∀ K, (tm β).app ((mh U).obj K) ≫ (mh G').map (δ.app K) ≫
        (ti b).hom.app ((mh P).obj K) =
      (ti a).hom.app K ≫ (mh M).map ((tm α).app K))
    (K : HomotopyCategory.Plus C) (hK : ∀ n, Injective (K.obj.as.X n)) :
    (push L β).app ((mh U).obj K) ≫ (rf G').map (Plus.Qh.map (δ.app K)) ≫
        (exchange b hb).hom.app ((mh P).obj K) =
      (exchange a ha).hom.app K ≫ (df M).map ((push P α).app K) := by
  have : IsIso ((un F).app K) := by infer_instance
  have : IsIso ((un F').app ((mh U).obj K) ≫ (exchange a ha).hom.app K) := by
    rw [exchange_unit]
    infer_instance
  have : IsIso ((un F').app ((mh U).obj K)) :=
    IsIso.of_isIso_comp_right _ ((exchange a ha).hom.app K)
  apply (cancel_epi ((un F').app ((mh U).obj K))).mp
  have hu := (un G').naturality (δ.app K)
  have hn := (fac M).inv.naturality ((tm α).app K)
  dsimp only [Functor.comp_map] at hu hn
  erw [← Category.assoc, push_unit, Category.assoc,
    ← Category.assoc ((un G').app _), ← hu, Category.assoc, exchange_unit b hb,
    ← Category.assoc ((un F').app _), exchange_unit a ha]
  simp only [Category.assoc]
  erw [← (df M).map_comp, push_unit, (df M).map_comp,
    ← Category.assoc ((fac M).inv.app ((mh F).obj K)), ← hn, Category.assoc]
  have eq := congrArg Plus.Qh.map (h K)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at eq
  erw [← Category.assoc (Plus.Qh.map ((mh G').map _)), ← Category.assoc, eq,
    Category.assoc]
  rfl

/-- Derived base change and derived restriction commute if they do so
on the homotopy category before applying the derived-functor units. -/
theorem exchange_square
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I))
    (hb : ∀ I, Injective I → G'.rightAcyclic (V.obj I))
    (h : ∀ K, (tm β).app ((mh U).obj K) ≫ (mh G').map (δ.app K) ≫
        (ti b).hom.app ((mh P).obj K) =
      (ti a).hom.app K ≫ (mh M).map ((tm α).app K))
    (K : HomotopyCategory.Plus C) :
    (push L β).app ((mh U).obj K) ≫ (rf G').map (Plus.Qh.map (δ.app K)) ≫
        (exchange b hb).hom.app ((mh P).obj K) =
      (exchange a ha).hom.app K ≫ (df M).map ((push P α).app K) := by
  let l := Functor.whiskerLeft (mh U) (push L β) ≫
    Functor.whiskerRight δ (Plus.Qh ⋙ rf G') ≫
    Functor.whiskerLeft (mh P) (exchange b hb).hom
  let r := (exchange a ha).hom ≫ Functor.whiskerRight (push P α) (df M)
  have e : l = r := by
    refine compareOnInjectives l r ?_ (exchange_injective α β a b δ ha hb h)
    intro X Y i hi
    have : IsIso (Plus.Qh.map ((mh P).map i)) :=
      (NatIso.isIso_map_iff P.mapDerivedCategoryPlusFactorsh i).mp
        (P.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
    exact (df M).map_isIso ((rf G).map (Plus.Qh.map ((mh P).map i)))
  exact NatTrans.congr_app e K

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
