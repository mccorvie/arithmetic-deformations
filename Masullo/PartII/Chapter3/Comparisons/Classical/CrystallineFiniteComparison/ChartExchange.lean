module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartDescent

/-! Naturality of chart descent under exact change of coefficients. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "un" X:arg => Functor.rightDerivedFunctorPlusUnith X
local notation:max "rf" X:arg => Functor.rightDerivedFunctorPlus X
local notation:max "tm" x:arg => Functor.mapHomotopyCategoryPlusNatTrans x

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (V : C ⥤ D) (L : D ⥤ E) [F.Additive] [V.Additive] [L.Additive]
  (t : F ⟶ V ⋙ L)

open Linear.Transition
local notation:max "df" X:arg => Functor.mapDerivedCategoryPlus X
local notation:max "fac" X:arg => Functor.mapDerivedCategoryPlusFactorsh X
local notation:max "ti" x:arg => Functor.mapHomotopyCategoryPlusNatIso x

variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
  [Abelian C'] [Abelian D'] [Abelian E'] [EnoughInjectives C'] [EnoughInjectives D']
  [EnoughInjectives E]
  (F' : C' ⥤ E') (V' : C' ⥤ D') (L' : D' ⥤ E')
  [F'.Additive] [V'.Additive] [L'.Additive]
  (t' : F' ⟶ V' ⋙ L')
  (U : C ⥤ C') (W : D ⥤ D') (M : E ⥤ E')
  [U.Additive] [W.Additive] [M.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]

private theorem exchange_inv_unit (a : U ⋙ F' ≅ F ⋙ M)
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I)) (X : HomotopyCategory.Plus C) :
    (df M).map ((un F).app X) ≫ (exchange a ha).inv.app X =
      (fac M).hom.app ((mh F).obj X) ≫ Plus.Qh.map ((ti a).inv.app X) ≫
        (un F').app ((mh U).obj X) := by
  have h : (un F').app ((mh U).obj X) ≫ (exchange a ha).hom.app X =
      Plus.Qh.map ((ti a).hom.app X) ≫ (fac M).inv.app ((mh F).obj X) ≫
        (df M).map ((un F).app X) :=
    scalar_unit U M F F' a ha X
  apply (cancel_mono ((exchange a ha).hom.app X)).mp
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, Category.assoc,
    h, ← Category.assoc (Plus.Qh.map _), ← Functor.map_comp, Iso.inv_hom_id_app,
    Plus.Qh.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]

variable (a : U ⋙ F' ≅ F ⋙ M) (b : W ⋙ L' ≅ L ⋙ M) (δ : mh V ⋙ mh W ⟶ mh U ⋙ mh V')

/-- Naturality of chart descent for exact scalar change. The functor
evaluating on charts need not itself be exact. -/
theorem chartDescent_exchange (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    (ht' : ∀ I, Injective I → IsIso (t'.app I))
    (hv' : ∀ I, Injective I → Injective (V'.obj I))
    (ha : ∀ I, Injective I → F'.rightAcyclic (U.obj I))
    (hb : ∀ I, Injective I → L'.rightAcyclic (W.obj I))
    (h : ∀ X, (mh M).map ((tm t).app X) ≫ (ti b).inv.app ((mh V).obj X) ≫
        (mh L').map (δ.app X) = (ti a).inv.app X ≫ (tm t').app ((mh U).obj X))
    (K : HomotopyCategory.Plus C) :
    (exchange b hb).inv.app ((mh V).obj K) ≫ (rf L').map (Plus.Qh.map (δ.app K)) ≫
        (chartDescent F' V' L' t' ht' hv').app ((mh U).obj K) =
      (df M).map ((chartDescent F V L t ht hv).app K) ≫ (exchange a ha).inv.app K := by
  let l := Functor.whiskerLeft (mh V) (exchange b hb).inv ≫
    Functor.whiskerRight δ (Plus.Qh ⋙ rf L') ≫
    Functor.whiskerLeft (mh U) (chartDescent F' V' L' t' ht' hv')
  let r := Functor.whiskerRight (chartDescent F V L t ht hv) (df M) ≫ (exchange a ha).inv
  have e : l = r := by
    refine chartDescent_ext F V L t ht hv (df M) l r ?_ ?_
    · intro X Y i hi
      have : IsIso (Plus.Qh.map ((mh U).map i)) :=
        (NatIso.isIso_map_iff U.mapDerivedCategoryPlusFactorsh i).mp
          (U.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
      exact (rf F').map_isIso _
    intro X
    have hu := (un L').naturality (δ.app X)
    have hn := (fac M).hom.naturality ((tm t).app X)
    have he := congrArg Plus.Qh.map (h X)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at he
    dsimp only [Functor.comp_map] at hu hn
    dsimp only [l, r, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.comp_map]
    erw [← Category.assoc _ ((df M).map ((chartDescent F V L t ht hv).app X)),
      ← Functor.map_comp, Category.assoc _ ((un L).app _), chartDescent_unit,
      exchange_inv_unit F F' U M a ha, Functor.map_comp, Category.assoc,
      ← Category.assoc ((df M).map ((un L).app _)), exchange_inv_unit L L' W M b hb]
    simp only [Category.assoc]
    erw [← Category.assoc, hn, Category.assoc, ← Category.assoc ((un L').app _), ← hu,
      Category.assoc, ← Category.assoc (Plus.Qh.map ((ti b).inv.app _)),
      ← Category.assoc (Plus.Qh.map ((mh M).map _)), he, Category.assoc,
      chartDescent_unit]
  exact NatTrans.congr_app e K

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
