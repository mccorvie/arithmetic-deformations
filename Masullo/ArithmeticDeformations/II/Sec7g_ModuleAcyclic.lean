module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Masullo.ArithmeticDeformations.II.Sec7g_ModuleAcyclic_Imports

/-!
# Evaluating an injective resolution on an acyclic étale object

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 951).

The proof uses affine vanishing separately for each sheaf of forms. Given this
vanishing for the underlying abelian sheaf, we compare sections in degree zero
with the sections of any nonnegative injective resolution of the ℤ-module sheaf.
The comparison map commutes with restriction even on objects where the higher
groups need not vanish.
-/

public section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry
open HomologicalComplex

local notation "upN" => ComplexShape.up ℕ
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "AbCat" => (AddCommGrpCat : Type 1)
local notation "forgetZ" => forget₂ ModZ AbCat

section Helpers

/-- An inverse equivalence of coefficient categories gives an inverse on sheaves
by postcomposition. In particular, forgetting the ℤ-action preserves injectives. -/
private theorem sheafCompose_equivalence {C A B : Type*} [Category* C] [Category* A]
    [Category* B] (J : GrothendieckTopology C) (T : A ⥤ B) [T.IsEquivalence]
    [J.HasSheafCompose T] [J.HasSheafCompose T.inv] :
    (sheafCompose J T).IsEquivalence := by
  have : (sheafCompose J T).EssSurj := by
    refine ⟨fun F => ⟨(sheafCompose J T.inv).obj F, ⟨?_⟩⟩⟩
    exact ObjectProperty.isoMk _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.obj T.asEquivalence.counitIso ≪≫ Functor.rightUnitor F.obj)
  exact {}

/-- Left exactness identifies the degree-zero cycles with the image of the
resolved object. This computes the map on homology for the given augmentation. -/
private theorem quasiIsoAt_zero_sections {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {M : A} (I : InjectiveResolution M) (G : A ⥤ B)
    [G.Additive] [PreservesFiniteLimits G]
    (φ : (CochainComplex.single₀ B).obj (G.obj M) ⟶ (G.mapHomologicalComplex upN).obj I.cocomplex)
    (h : φ.f 0 = G.map (I.ι.f 0)) : QuasiIsoAt φ 0 := by
  let K := (CochainComplex.single₀ B).obj (G.obj M)
  have hK : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 1 (by simp) (single_obj_d _ _ _ _ _)
  have he : cyclesMap φ 0 = K.iCycles 0 ≫ I.toRightDerivedZero' G := by
    rw [← cancel_mono (((G.mapHomologicalComplex upN).obj I.cocomplex).iCycles 0),
      cyclesMap_i, Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles, h]
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : IsIso (K.homologyπ 0 ≫ homologyMap φ 0) := by
    rw [homologyπ_naturality, he]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.homologyπ 0) _

end Helpers

variable {X : Scheme.{0}} {F : Sheaf X.smallEtaleTopology ModZ}
    (I : InjectiveResolution F) (U : X.Etale)

local notation "Γₘ" => sheafSections X.smallEtaleTopology ModZ

/-- Paper: Theorem 7.3.1, p. 16. The homology of the evaluated resolution,
viewed as an abelian group, computes sheaf cohomology over `U`. The `Ext`
universe is the one used by `isZero_sheafCohomology_succ_smallEtaleAffine`. -/
noncomputable def moduleResolutionHomologyIso (n : ℕ) :
    (forgetZ).obj (((((Γₘ).obj (op U)).mapHomologicalComplex upN).obj I.cocomplex).homology n) ≅
      Sheaf.H'.{0} ((sheafCompose X.smallEtaleTopology forgetZ).obj F) n U := by
  let T := sheafCompose X.smallEtaleTopology forgetZ
  have : T.IsEquivalence := sheafCompose_equivalence _ _
  have : T.Additive := ⟨by intros; rfl⟩
  let G := sheafToPresheaf X.smallEtaleTopology AbCat ⋙ (evaluation _ _).obj (op U)
  let L := (Γₘ).obj (op U)
  exact ((forgetZ).mapHomologicalComplexHomologyIso upN n).symm.app
      ((L.mapHomologicalComplex upN).obj I.cocomplex) ≪≫
    ((T.mapInjectiveResolution I).isoRightDerivedObj G n).symm ≪≫
    Stacks.Cohomology.FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
      X.smallEtaleTopology (T.obj F) n U

/-- Paper: Theorem 7.3.1, p. 16. The canonical cochain map from `F(U)[0]`
to the sections of the chosen injective resolution over `U`. -/
@[expose] noncomputable def moduleResolutionSectionsMap :
    (CochainComplex.single₀ ModZ).obj (F.obj.obj (op U)) ⟶
      (((Γₘ).obj (op U)).mapHomologicalComplex upN).obj I.cocomplex :=
  let G := (Γₘ).obj (op U)
  (singleMapHomologicalComplex G upN 0).inv.app F ≫ (G.mapHomologicalComplex upN).map I.ι

/-- Paper: Theorem 7.3.1, p. 16. In degree zero the comparison is the
resolution map evaluated at `U`. -/
@[simp] theorem moduleResolutionSectionsMap_f_zero :
    (moduleResolutionSectionsMap I U).f 0 = (I.ι.f 0).hom.app (op U) := by
  simp only [moduleResolutionSectionsMap, comp_f, singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  rfl

/-- Paper: Theorem 7.3.1, p. 16. The comparison commutes with restriction
along every morphism of étale objects. -/
theorem moduleResolutionSectionsMap_naturality {U W : X.Etale} (f : W ⟶ U) :
    (CochainComplex.single₀ ModZ).map (F.obj.map f.op) ≫ moduleResolutionSectionsMap I W =
      moduleResolutionSectionsMap I U ≫
        (((Γₘ).map f.op).mapHomologicalComplex upN).app I.cocomplex := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, moduleResolutionSectionsMap_f_zero, moduleResolutionSectionsMap_f_zero,
    CochainComplex.single₀_map_f_zero]
  exact (I.ι.f 0).hom.naturality f.op

/-- Paper: Theorem 7.3.1, p. 16. If the underlying abelian sheaf has zero
higher cohomology over `U`, the canonical map from sections in degree zero
to the evaluated resolution is a quasi-isomorphism of complexes of ℤ-modules. -/
theorem quasiIso_moduleResolutionSectionsMap
    (h : ∀ n : ℕ, 0 < n →
      IsZero (Sheaf.H'.{0} ((sheafCompose X.smallEtaleTopology forgetZ).obj F) n U)) :
    QuasiIso (moduleResolutionSectionsMap I U) := by
  rw [quasiIso_iff]
  rintro (_ | n)
  · exact quasiIsoAt_zero_sections I
      (sheafToPresheaf X.smallEtaleTopology ModZ ⋙ (evaluation _ _).obj (op U)) _
      (moduleResolutionSectionsMap_f_zero I U)
  · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n),
      exactAt_iff_isZero_homology]
    have h' := (h (n + 1) (Nat.succ_pos _)).of_iso (moduleResolutionHomologyIso I U (n + 1))
    exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h')

/-- Paper: Theorem 7.3.1, p. 16. The same quasi-isomorphism with source
given by evaluating the single sheaf complex itself. -/
theorem quasiIso_map_moduleResolution_ι
    (h : ∀ n : ℕ, 0 < n →
      IsZero (Sheaf.H'.{0} ((sheafCompose X.smallEtaleTopology forgetZ).obj F) n U)) :
    QuasiIso ((((Γₘ).obj (op U)).mapHomologicalComplex upN).map I.ι) := by
  let G := (Γₘ).obj (op U)
  have : QuasiIso ((singleMapHomologicalComplex G upN 0).inv.app F ≫
      (G.mapHomologicalComplex upN).map I.ι) := quasiIso_moduleResolutionSectionsMap I U h
  exact quasiIso_of_comp_left ((singleMapHomologicalComplex G upN 0).inv.app F)
    ((G.mapHomologicalComplex upN).map I.ι)

/-- Paper: Theorem 7.3.1, p. 16. It suffices to know vanishing for an
isomorphic abelian sheaf. This form accepts vanishing in any `Ext` universe,
including the larger universe of objects of the small étale site. -/
theorem quasiIso_moduleResolutionSectionsMap_of_iso.{w}
    [HasExt.{w} (Sheaf X.smallEtaleTopology AbCat)]
    {A : Sheaf X.smallEtaleTopology AbCat}
    (e : (sheafCompose X.smallEtaleTopology forgetZ).obj F ≅ A)
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{w} A n U)) :
    QuasiIso (moduleResolutionSectionsMap I U) := by
  apply quasiIso_moduleResolutionSectionsMap
  intro n hn
  have h₀ : IsZero (Sheaf.H'.{0} A n U) := by
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    have := AddCommGrpCat.isZero_iff_subsingleton.mp (h n hn)
    refine Equiv.subsingleton (β := ToType (Sheaf.H'.{w} A n U)) ?_
    exact Abelian.Ext.chgUniv.symm
  exact h₀.of_iso (((Sheaf.cohomologyPresheafFunctor.{0} X.smallEtaleTopology n) ⋙
    (evaluation _ _).obj (op U)).mapIso e)

end Masullo.ADII.Descent
