module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Limits
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-! # Transport of the chart resolution through an exact change of coefficients -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts HasDerivedCategory.standard

variable {I O : Type u} [SmallCategory I] [SmallCategory O] [Quiver.IsThin O]
  {D : Type (u+1)} [Category.{u} D] (R : I ⥤ D) (π : I ⥤ O) (r : D ⥤ O)
  {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasLimitsOfSize.{u,u} B] [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
  [HasLimitsOfSize.{u,u+1} A] [HasLimitsOfSize.{u+1,u+1} A]
  [EnoughInjectives A] [EnoughInjectives B]
  [∀ S : Type u, HasExactLimitsOfShape (Discrete S) A]
  [∀ S : Type (u+1), HasExactLimitsOfShape (Discrete S) A]
  (U : B ⥤ A) [U.Additive] [U.PreservesInjectiveObjects] [PreservesLimitsOfSize.{u,u} U]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

local notation "upZ" => ComplexShape.up ℤ

private theorem compareAugmentations {X : I ⥤ B} {Y : D ⥤ A}
    (v : X ⋙ U ≅ R ⋙ Y) (K : InjectiveResolution X) (H : InjectiveResolution Y) :
    let P := (Functor.whiskeringLeft _ _ A).obj R
    let W := (Functor.whiskeringRight I _ _).obj U
    ∃ f : (P.mapHomologicalComplex upZ).obj H.cochainComplex ⟶
        (W.mapHomologicalComplex upZ).obj K.cochainComplex, QuasiIso f := by
  intro P W
  have : W.PreservesInjectiveObjects := whisker_injectives U
  let J : CochainComplex (I ⥤ A) ℤ := (W.mapHomologicalComplex upZ).obj K.cochainComplex
  have (n : ℤ) : Injective (J.X n) := W.injective_obj _
  have : J.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => W.map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  let a := (P.mapHomologicalComplex upZ).map H.ι'
  let b := (singleMapHomologicalComplex P upZ 0).hom.app Y ≫
    (single _ upZ 0).map v.inv ≫ (singleMapHomologicalComplex W upZ 0).inv.app X ≫
    (W.mapHomologicalComplex upZ).map K.ι'
  have : QuasiIso a := by unfold a; infer_instance
  have : QuasiIso ((W.mapHomologicalComplex upZ).map K.ι') := by
    apply (quasiIso_iff_evaluation _).mpr
    intro i
    let ψ := (((evaluation I B).obj i).mapHomologicalComplex upZ).map K.ι'
    have : QuasiIso ψ := (quasiIso_iff_evaluation K.ι').mp inferInstance i
    exact inferInstanceAs (QuasiIso ((U.mapHomologicalComplex upZ).map ψ))
  have : QuasiIso b := by unfold b; infer_instance
  obtain ⟨f,⟨hf⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso a b).1
  refine ⟨f, (quasiIso_iff_comp_left a f).mp ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.Q_map_eq_of_homotopy _ hf]
  infer_instance

/-- For any chosen resolution of the small diagram, its derived limits
on all opens agree with those computed by the large presheaf resolution.
The comparison is a single map of complexes of presheaves. -/
theorem resolvedRan (e : R ⋙ r ≅ π)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o))
    {X : I ⥤ B} {Y : D ⥤ A} (v : X ⋙ U ≅ R ⋙ Y)
    (K : InjectiveResolution X) (H : InjectiveResolution Y) :
    ∃ g : (r.ran.mapHomologicalComplex upZ).obj H.cochainComplex ⟶
        ((π.ran ⋙ (Functor.whiskeringRight O _ _).obj U).mapHomologicalComplex upZ).obj
          K.cochainComplex, QuasiIso g := by
  let W := (Functor.whiskeringRight I _ _).obj U
  have : W.PreservesInjectiveObjects := whisker_injectives U
  let J : CochainComplex (I ⥤ A) ℤ := (W.mapHomologicalComplex upZ).obj K.cochainComplex
  have (n : ℤ) : Injective (J.X n) := W.injective_obj _
  have : J.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => W.map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨f,hf⟩ := compareAugmentations R U v K H
  have hf' := chartRan_quasiIso R π r e h (J := J) f
  let a := (NatIso.mapHomologicalComplex (chartRanIso R π r (A := A) e h) upZ).app
    H.cochainComplex
  let b := (NatIso.mapHomologicalComplex (Functor.ranCompIsoOfPreserves U π) upZ).app
    K.cochainComplex
  exact ⟨a.hom ≫ (π.ran.mapHomologicalComplex upZ).map f ≫ b.inv,
    inferInstance⟩

end Masullo.ADIV.CoefficientReduction
