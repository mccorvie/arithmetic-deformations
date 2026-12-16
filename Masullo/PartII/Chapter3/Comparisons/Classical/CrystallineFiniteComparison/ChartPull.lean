module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartDescent

/-! Naturality of chart descent under exact change of opens. -/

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

variable {C' : Type*} [Category* C'] [Abelian C'] [EnoughInjectives C']
  (F' : C' ⥤ E) (V' : C' ⥤ D) [F'.Additive] [V'.Additive] (t' : F' ⟶ V' ⋙ L)
  (U : C ⥤ C') [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (α : F ⟶ U ⋙ F') (δ : mh V ⟶ mh U ⋙ mh V')

open Linear

/-- Pulling the sections to a new space and then computing the derived limit
agrees with descent followed by the derived restriction on sections. -/
theorem chartDescent_pull (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    (ht' : ∀ I, Injective I → IsIso (t'.app I))
    (hv' : ∀ I, Injective I → Injective (V'.obj I))
    (h : ∀ K, (tm t).app K ≫ (mh L).map (δ.app K) =
      (tm α).app K ≫ (tm t').app ((mh U).obj K))
    (K : HomotopyCategory.Plus C) :
    (rf L).map (Plus.Qh.map (δ.app K)) ≫ (chartDescent F' V' L t' ht' hv').app ((mh U).obj K) =
      (chartDescent F V L t ht hv).app K ≫ (push U α).app K := by
  let a := Functor.whiskerRight δ (Plus.Qh ⋙ rf L) ≫
    Functor.whiskerLeft (mh U) (chartDescent F' V' L t' ht' hv')
  let b := chartDescent F V L t ht hv ≫ push U α
  have e : a = b := by
    refine chartDescent_ext F V L t ht hv (𝟭 (Plus E)) a b ?_ ?_
    · intro X Y i hi
      have : IsIso (Plus.Qh.map ((mh U).map i)) :=
        (NatIso.isIso_map_iff U.mapDerivedCategoryPlusFactorsh i).mp
          (U.mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
      exact (rf F').map_isIso _
    intro X
    have hu := (un L).naturality (δ.app X)
    have he := congrArg Plus.Qh.map (h X)
    rw [Functor.map_comp, Functor.map_comp] at he
    dsimp only [Functor.comp_map] at hu
    dsimp only [Functor.id_map, a, b, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.comp_map]
    erw [Category.assoc, ← Category.assoc ((un L).app _), ← hu,
      Category.assoc, ← Category.assoc, he, Category.assoc, chartDescent_unit,
      Category.assoc, reassoc_of% (chartDescent_unit F V L t ht hv X), push_unit]
  exact NatTrans.congr_app e K


/-- Change of chart evaluations at the level of the homotopy category. -/
@[expose] def chartComparisonMap (d : V ⟶ U ⋙ V') : mh V ⟶ mh U ⋙ mh V' :=
  tm d ≫ (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ V'))).inv

/-- It suffices to check compatibility of a pullback with individual
restriction maps of sheaves to get the square of derived sections. -/
theorem chartDescent_pull_of_map (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    (ht' : ∀ I, Injective I → IsIso (t'.app I))
    (hv' : ∀ I, Injective I → Injective (V'.obj I))
    (d : V ⟶ U ⋙ V')
    (h : ∀ X, t.app X ≫ L.map (d.app X) = α.app X ≫ t'.app (U.obj X))
    (K : HomotopyCategory.Plus C) :
    (rf L).map (Plus.Qh.map ((chartComparisonMap V V' U d).app K)) ≫
        (chartDescent F' V' L t' ht' hv').app ((mh U).obj K) =
      (chartDescent F V L t ht hv).app K ≫ (push U α).app K := by
  refine chartDescent_pull F V L t F' V' t' U α _ ht hv ht' hv' ?_ K
  intro X
  have e : (tm t).app X ≫ (mh L).map ((tm d).app X) =
      (tm α).app X ≫ (tm t').app ((mh U).obj X) := by
    apply (HomotopyCategory.Plus.ι E).map_injective
    let Z := X.obj.as
    let a := (NatTrans.mapHomologicalComplex t (.up ℤ)).app Z
    let b := (L.mapHomologicalComplex (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex d (.up ℤ)).app Z)
    let c := (NatTrans.mapHomologicalComplex α (.up ℤ)).app Z
    let e := (NatTrans.mapHomologicalComplex t' (.up ℤ)).app
      ((U.mapHomologicalComplex (.up ℤ)).obj Z)
    have he : a ≫ b = c ≫ e := HomologicalComplex.hom_ext _ _ (fun n => h (Z.X n))
    let Q₀ := HomotopyCategory.quotient E (.up ℤ)
    exact (Q₀.map_comp a b).symm.trans ((congrArg Q₀.map he).trans (Q₀.map_comp c e))
  erw [chartComparisonMap, NatTrans.comp_app,
    (rfl : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ V'))).inv.app X = 𝟙 _),
    Category.comp_id]
  exact e

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
