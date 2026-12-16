module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Exchange
import Mathlib.Algebra.Homology.Factorizations.CM5a

/-! Comparison with derived chart sections when restriction to the charts is only left exact.
The map from chart cochains to global cohomology is natural on all bounded below complexes. -/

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

/-- The underived restriction followed by the two units. -/
def chartRestrictionUnit :
    mh F ⋙ Plus.Qh ⟶ Plus.Qh ⋙ rf V ⋙ rf L :=
  Functor.whiskerRight (tm t) Plus.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv Plus.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (mh V) (un L) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (un V) (rf L) ≫
    (Functor.associator _ _ _).hom

/-- The comparison between the global derived functor and iterated derived sections. -/
def chartDerivedRestriction :
    Plus.Qh ⋙ rf F ⟶ Plus.Qh ⋙ rf V ⋙ rf L :=
  Functor.whiskerLeft Plus.Qh ((rf F).rightDerivedDesc
    (un F) (HomotopyCategory.Plus.quasiIso _) _ (chartRestrictionUnit F V L t))

theorem chartDerivedRestriction_unit (K : HomotopyCategory.Plus C) :
    (un F).app K ≫ (chartDerivedRestriction F V L t).app K =
      Plus.Qh.map ((tm t).app K) ≫ (un L).app ((mh V).obj K) ≫
        (rf L).map ((un V).app K) := by
  have h : Plus.Qh.map
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (V ⋙ L))).inv.app K) = 𝟙 _ :=
    (congrArg Plus.Qh.map (rfl : (Functor.mapHomotopyCategoryPlusCompIso
      (Iso.refl (V ⋙ L))).inv.app K = 𝟙 _)).trans (Plus.Qh.map_id _)
  rw [chartDerivedRestriction, Functor.whiskerLeft_app, Functor.rightDerived_fac_app]
  simp only [chartRestrictionUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp, h, Functor.comp_obj]

private theorem projected_on_injective
    (ht : ∀ I, Injective I → IsIso (t.app I))
    (K : HomotopyCategory.Plus C) (hK : ∀ n, Injective (K.obj.as.X n)) :
    IsIso ((tm t).app K) := by
  let g := (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)).app K.obj.as
  have (j : ℤ) : IsIso (g.f j) := ht (K.obj.as.X j) (hK j)
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  have : IsIso ((HomotopyCategory.Plus.ι E).map ((tm t).app K)) :=
    (HomotopyCategory.quotient _ _).map_isIso g
  exact isIso_of_reflects_iso _ (HomotopyCategory.Plus.ι E)

theorem chartDerivedRestriction_isIso
    (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I)) (K : HomotopyCategory.Plus C) :
    IsIso ((chartDerivedRestriction F V L t).app K) := by
  have onInj (Y : HomotopyCategory.Plus C) (hY : ∀ n, Injective (Y.obj.as.X n)) :
      IsIso ((chartDerivedRestriction F V L t).app Y) := by
    have := projected_on_injective F V L t ht Y hY
    have hy (n : ℤ) : Injective (((mh V).obj Y).obj.as.X n) := hv _ (hY n)
    rw [← isIso_comp_left_iff ((un F).app Y), chartDerivedRestriction_unit]
    infer_instance
  obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨J, i, hi, hinj, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K.obj n
  let Y : CochainComplex.Plus C := ⟨J, n, hj⟩
  let j := (HomotopyCategory.Plus.quotient C).map (ObjectProperty.homMk i : K ⟶ Y)
  have hq : HomotopyCategory.Plus.quasiIso C j := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hi
  have : IsIso (Plus.Qh.map j) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso C) j hq
  have := onInj ((HomotopyCategory.Plus.quotient _).obj Y) hinj
  have e := (chartDerivedRestriction F V L t).naturality j
  dsimp only [Functor.comp_map] at e
  exact IsIso.of_isIso_fac_right e.symm

/-- Canonical map from the derived sections on charts to global cohomology,
with no acyclicity hypothesis on the input complex. -/
def chartDescent (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I)) :
    mh V ⋙ Plus.Qh ⋙ rf L ⟶ Plus.Qh ⋙ rf F :=
  have := chartDerivedRestriction_isIso F V L t ht hv
  have : IsIso (chartDerivedRestriction F V L t) :=
    NatIso.isIso_of_isIso_app _
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (un V) (rf L) ≫
    (Functor.associator _ _ _).hom ≫ inv (chartDerivedRestriction F V L t)

/-- The restriction followed by descent agrees with the ordinary derived unit. -/
theorem chartDescent_unit (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I)) (K : HomotopyCategory.Plus C) :
    Plus.Qh.map ((tm t).app K) ≫ (un L).app ((mh V).obj K) ≫
      (chartDescent F V L t ht hv).app K = (un F).app K := by
  have := chartDerivedRestriction_isIso F V L t ht hv
  have : IsIso (chartDerivedRestriction F V L t) :=
    NatIso.isIso_of_isIso_app _
  simp only [chartDescent, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
  erw [← reassoc_of% (chartDerivedRestriction_unit F V L t K), ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app, Category.comp_id]

/-- A complex computed by restricting before resolving satisfies descent. -/
theorem chartDescent_isIso (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    (K : CochainComplex.Plus C)
    (hk : ∀ (I : CochainComplex.Plus C) (a : K.obj ⟶ I.obj), QuasiIso a →
      (∀ n, Injective (I.obj.X n)) → QuasiIso ((V.mapHomologicalComplex (.up ℤ)).map a)) :
    IsIso ((chartDescent F V L t ht hv).app ((HomotopyCategory.Plus.quotient _).obj K)) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨J, i, hi, hinj, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K.obj n
  let Y : CochainComplex.Plus C := ⟨J, n, hj⟩
  let j := (HomotopyCategory.Plus.quotient C).map (ObjectProperty.homMk i : K ⟶ Y)
  have hq : HomotopyCategory.Plus.quasiIso C j := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hi
  have hq' : HomotopyCategory.Plus.quasiIso D ((mh V).map j) := by
    change HomotopyCategory.Plus.quasiIso D ((HomotopyCategory.Plus.quotient _).map
      (V.mapCochainComplexPlus.map (ObjectProperty.homMk i : K ⟶ Y)))
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hk Y i hi hinj
  have : IsIso (Plus.Qh.map j) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso C) j hq
  have : IsIso (Plus.Qh.map ((mh V).map j)) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso D) _ hq'
  have := chartDerivedRestriction_isIso F V L t ht hv
  have : IsIso (chartDerivedRestriction F V L t) := NatIso.isIso_of_isIso_app _
  have hy (n : ℤ) : Injective (((HomotopyCategory.Plus.quotient _).obj Y).obj.as.X n) := hinj n
  have : IsIso ((chartDescent F V L t ht hv).app ((HomotopyCategory.Plus.quotient _).obj Y)) := by
    simp only [chartDescent, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Functor.comp_obj]
    infer_instance
  have e := (chartDescent F V L t ht hv).naturality j
  dsimp only [Functor.comp_map] at e
  exact IsIso.of_isIso_fac_right e.symm


/-- Compare maps out of the chart complex by checking the ordinary restriction
on complexes of injectives before applying the derived unit. -/
theorem chartDescent_ext (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    {B : Type*} [Category* B] (M : Plus E ⥤ B)
    {T : HomotopyCategory.Plus C ⥤ B}
    (a b : (mh V ⋙ Plus.Qh ⋙ rf L) ⋙ M ⟶ T)
    (hT : ∀ {X Y} (i : X ⟶ Y), IsIso (Plus.Qh.map i) → IsIso (T.map i))
    (h : ∀ K, M.map (Plus.Qh.map ((tm t).app K) ≫ (un L).app ((mh V).obj K)) ≫ a.app K =
      M.map (Plus.Qh.map ((tm t).app K) ≫ (un L).app ((mh V).obj K)) ≫ b.app K) :
    a = b := by
  refine Linear.compareOnInjectives a b hT (fun K hK => ?_)
  have := projected_on_injective F V L t ht K hK
  have hy (n : ℤ) : Injective (((mh V).obj K).obj.as.X n) := hv _ (hK n)
  exact (cancel_epi (M.map (Plus.Qh.map ((tm t).app K) ≫ (un L).app ((mh V).obj K)))).mp (h K)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
