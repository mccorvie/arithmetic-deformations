module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Cover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Computing a derived limit on a cover

Compare an injective resolution of a sheaf with the single diagram of
sections when the sheaf is acyclic on all opens of the family. The
comparison with the right derived functor uses the same acyclic resolution
argument as ADIV §3, now for the functor taking the limit.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace DerivedCategory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

local notation "eN" => ComplexShape.embeddingUpNat

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

/-- A bounded-below limit-acyclic resolution computes the derived limit. -/
public theorem derivedRow_acyclic (D : I ⥤ ModuleCat.{u} R)
    (K : CochainComplex (I ⥤ ModuleCat.{u} R) ℤ)
    (hb : CochainComplex.plus _ K) (ha : ∀ n, lim.rightAcyclic (K.X n))
    (e : (singleFunctor _ 0).obj D ≅ Q.obj K) :
    Nonempty (derivedRow D ≅ Q.obj ((lim.mapHomologicalComplex _).obj K)) := by
  let T := lim (J := I) (C := ModuleCat.{u} R)
  let P := (HomotopyCategory.Plus.quotient _).obj ⟨K, hb⟩
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic P ha
  let a : (Plus.singleFunctor _ 0).obj D ≅ Plus.Qh.obj P :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso _ 0).app D ≪≫ e ≪≫ (quotientCompQhIso _).symm.app K)
  exact ⟨Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso a ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app P)).symm) ≪≫ T.mapHomologicalComplexQhIso hb⟩

end

section

variable {Y : TopCat.{u}} {I : Type u} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)
    {R : Type u} [CommRing R] (O : TopCat.Sheaf RingCat.{u} Y)
    (φ : R →+* O.obj.obj (op ⊤))

local notation "V" => coverEvaluation r O φ

private instance cover_additive : (V).Additive := ⟨by intros; rfl⟩
private instance top_additive : (_root_.SheafOfModules.evaluation.{u} O (op ⊤) ⋙ ModuleCat.restrictScalars φ).Additive := ⟨by intros; rfl⟩
private instance sheaf_inj : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
private instance eval_additive (W : (Opens Y)ᵒᵖ) :
    (_root_.SheafOfModules.evaluation.{u} O W).Additive := ⟨by intros; rfl⟩

variable (M : _root_.SheafOfModules.{u} O) (J : CochainComplex (_root_.SheafOfModules.{u} O) ℕ)

private theorem cover_quasi
    (ha : ∀ i, (_root_.SheafOfModules.evaluation.{u} O (r.obj i)).rightAcyclic M)
    (hJ : ∀ n, Injective (J.X n)) (t : (CochainComplex.single₀ _).obj M ⟶ J) [QuasiIso t] :
    QuasiIso (((V).mapHomologicalComplex _).map t) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro i
  let F := _root_.SheafOfModules.evaluation.{u} O (r.obj i)
  have h (p : ℕ) : F.rightAcyclic (((CochainComplex.single₀ _).obj M).X p) := by
    by_cases hp : p = 0
    · subst p
      exact F.rightAcyclic.prop_of_iso (singleObjXSelf (.up ℕ) 0 M).symm (ha i)
    exact Stacks.Cohomology.Leray.rightAcyclic_of_injective F _
      (isZero_single_obj_X (.up ℕ) 0 M p hp).injective
  have hq : QuasiIso ((F.mapHomologicalComplex _).map t) := by
    refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    exact @Stacks.AcyclicQuasiIso.isIso_homologyMap_map _ _ _ _ _ _ _ _ _ F _ _ _ _ t
      inferInstance h (fun p => Stacks.Cohomology.Leray.rightAcyclic_of_injective F _ (hJ p)) n
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat _) Ab)).mp
  exact quasiIso_map_of_preservesHomology ((F.mapHomologicalComplex _).map t)
    (forget₂ (ModuleCat _) Ab)

/-- Compute the derived limit of the sections of a locally acyclic sheaf
on a family of opens with filtered refinements. The right hand side uses
any specified nonnegative injective resolution of the sheaf. -/
public theorem cover_descent [EnoughInjectives (_root_.SheafOfModules.{u} O)]
    (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (ha : ∀ i, let F := _root_.SheafOfModules.evaluation.{u} O (r.obj i)
      letI : F.Additive := ⟨by intros; rfl⟩
      F.rightAcyclic M)
    (hJ : ∀ n, Injective (J.X n)) (t : (CochainComplex.single₀ _).obj M ⟶ J) [QuasiIso t] :
    let F := _root_.SheafOfModules.evaluation.{u} O (op ⊤) ⋙ ModuleCat.restrictScalars φ
    letI : F.Additive := ⟨by intros; rfl⟩
    Nonempty (derivedRow ((V).obj M) ≅ Q.obj ((F.mapHomologicalComplex _).obj (J.extend eN))) := by
  intro F
  let K := ((V).mapHomologicalComplex (.up ℤ)).obj (J.extend eN)
  have hb : CochainComplex.plus _ K := ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (V).map_isZero (CochainComplex.isZero_of_isStrictlyGE (J.extend eN) 0 i hi)⟩
  have inj (i : ℤ) : Injective ((J.extend eN).X i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact Injective.of_iso (J.extendXIso _ (i := j) rfl).symm (hJ j)
    exact (CochainComplex.isZero_of_isStrictlyGE (J.extend eN) 0 i (lt_of_not_ge h)).injective
  let a := coverLimitIso r O φ hf
  refine ⟨(derivedRow_acyclic _ K hb
    (fun n => cover_injective_acyclic r O φ hf _ (inj n)) ?_).some ≪≫
      Q.mapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app (J.extend eN)).symm⟩
  have := cover_quasi r O φ M J ha hJ t
  let b := ((V).mapHomologicalComplex _).map t
  have : QuasiIso (extendMap b eN) := (quasiIso_extendMap_iff b eN).mpr this
  exact (singleFunctorIsoCompQ _ 0).app _ ≪≫
    Q.mapIso ((extendSingleIso eN _ 0 0 rfl).symm ≪≫
      ((eN).extendFunctor _).mapIso ((singleMapHomologicalComplex (V) (.up ℕ) 0).app M).symm) ≪≫
    asIso (Q.map (extendMap b eN)) ≪≫ Q.mapIso (mapHomologicalComplexExtendIso (V) J eN)

end

end Masullo.ADIV.Interpolation.HodgeTateSpectral
