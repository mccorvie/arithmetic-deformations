module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveNormalization
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Normalization at the integral fibre

ADII v1, Theorem 10.5.1, p. 37 (`thm:hab-rat`, lines 2922–2925) and
Complete, Theorem I.3.1.3.1, p. 76 (`1:thm:hab-rat`, lines 5620–5625).

The classical comparison in ADII Proposition 7.2.2 starts with normalized
cochains. Factor the dual Dold–Kan projector through the joint kernels used
in §7.1. Its homotopy to the identity survives extension of scalars at
`q = 1`, so alternating cochains give the same diagram after reduction.
-/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory Limits AlgebraicTopology Masullo.ADII.Affine
open scoped Simplicial

namespace Descent

section Projector

open DoldKan Opposite

variable {C : Type*} [Category* C] [Preadditive C] (X : CosimplicialObject C)

-- Dualizing the alternating face complex gives the same coface signs.
private def alternatingUnopIso :
    (alternatingCofaceMapComplex C).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

private def cochainProjector :
    (alternatingCofaceMapComplex C).obj X ⟶ (alternatingCofaceMapComplex C).obj X :=
  ((alternatingUnopIso X).hom ≫
    (HomologicalComplex.unopFunctor C (.down ℕ)).map (PInfty (X := X.op)).op) ≫
      (alternatingUnopIso X).inv

private theorem cochainProjector_f (n : ℕ) :
    (cochainProjector X).f n = ((PInfty (X := X.op)).f n).unop :=
  (Category.comp_id (𝟙 _ ≫ ((PInfty (X := X.op)).f n).unop)).trans (Category.id_comp _)

private def cochainProjectorHomotopy : Homotopy (cochainProjector X) (𝟙 _) := by
  let e := alternatingUnopIso X
  let H := ((homotopyPInftyToId X.op).unop.compLeft e.hom).compRight e.inv
  refine H.trans (Homotopy.ofEq ?_)
  rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id, e.hom_inv_id]

private theorem cochainProjector_naturality {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    (alternatingCofaceMapComplex C).map f ≫ cochainProjector Y =
      cochainProjector X ≫ (alternatingCofaceMapComplex C).map f := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cochainProjector_f, cochainProjector_f]
  exact congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f)).symm

private theorem cochainProjector_σ {n : ℕ} (i : Fin (n + 1)) :
    (cochainProjector X).f (n + 1) ≫ X.σ i = 0 := by
  rw [cochainProjector_f]
  exact (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem cochainProjector_fixed {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (ha : DegeneraciesVanish (X := X.op) (n := n) a.op) :
    a ≫ (cochainProjector X).f n = a := by
  rw [cochainProjector_f]
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp ha
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

end Projector

section Retraction

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "U" =>
  (forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh))
local notation "incl" => (normalizationInclusion : normalization ⟶ alternatingModuleCochains)

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

private theorem mem_normalized_succ (n : ℕ) (x : D.obj ⦋n + 1⦌) :
    x ∈ normalizedTerm D (n + 1) ↔ ∀ i : Fin (n + 1), D.map (SimplexCategory.σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem inclusion_mono_f (n : ℕ) : Mono (((incl).app D).f n) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  exact Subtype.ext ((normalizationInclusion_apply D n x).symm.trans
    (hxy.trans (normalizationInclusion_apply D n y)))

private theorem projector_mem (n : ℕ) (x : D.obj ⦋n⦌) :
    (cochainProjector (D ⋙ U)).f n x ∈ normalizedTerm D n := by
  cases n with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule Sh (D.obj ⦋0⦌)))
  | succ n =>
    apply (mem_normalized_succ D n _).mpr
    intro i
    exact ConcreteCategory.congr_hom (cochainProjector_σ (D ⋙ U) i) x

private def retractTerm (n : ℕ) :
    (alternatingModuleCochains.obj D).X n ⟶ (normalization.obj D).X n :=
  ModuleCat.ofHom (((cochainProjector (D ⋙ U)).f n).hom.codRestrict
    (normalizedTerm D n) (projector_mem D n))

private theorem retractTerm_inclusion (n : ℕ) :
    retractTerm D n ≫ ((incl).app D).f n = (cochainProjector (D ⋙ U)).f n :=
  ModuleCat.hom_ext (LinearMap.ext fun x => normalizationInclusion_apply D n (retractTerm D n x))

-- Check the differential and naturality after the termwise monomorphism.
private def retractCochains : alternatingModuleCochains.obj D ⟶ normalization.obj D where
  f := retractTerm D
  comm' i j _ := by
    have := inclusion_mono_f D j
    rw [← cancel_mono (((incl).app D).f j), Category.assoc, ← ((incl).app D).comm,
      ← Category.assoc, retractTerm_inclusion, Category.assoc, retractTerm_inclusion]
    exact (cochainProjector (D ⋙ U)).comm i j

private theorem retractCochains_inclusion :
    retractCochains D ≫ (incl).app D = cochainProjector (D ⋙ U) :=
  HomologicalComplex.hom_ext _ _ (retractTerm_inclusion D)

/-- The natural projection from alternating cochains to the joint kernels of
the codegeneracies, with the normalization convention of ADII §7.1. -/
def normalizationRetraction : alternatingModuleCochains ⟶ normalization where
  app := retractCochains
  naturality D E f := by
    have := HomologicalComplex.mono_of_mono_f ((incl).app E) (inclusion_mono_f E)
    rw [← cancel_mono ((incl).app E), Category.assoc, retractCochains_inclusion,
      Category.assoc, (incl).naturality, ← Category.assoc, retractCochains_inclusion]
    exact cochainProjector_naturality (Functor.whiskerRight f U)

private theorem inclusion_fixed :
    (incl).app D ≫ cochainProjector (D ⋙ U) = (incl).app D := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f]
  apply cochainProjector_fixed (D ⋙ U)
  cases n with
  | zero => exact (DoldKan.degeneraciesVanish_zero_iff_true _).mpr trivial
  | succ n =>
    apply (DoldKan.degeneraciesVanish_succ_iff _).mpr
    intro i
    let X : CosimplicialObject (ModuleCat.{0} Sh) := D ⋙ U
    have hz : ((incl).app D).f (n + 1) ≫ X.σ i = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (congrArg (X.σ i).hom (normalizationInclusion_apply D (n + 1) x)).trans
        ((mem_normalized_succ D n x.val).mp x.property i)
    exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)

/-- Including a normalized cochain and projecting it back is strictly the identity. -/
theorem normalizationInclusion_retraction :
    normalizationInclusion ≫ normalizationRetraction = 𝟙 normalization := by
  apply NatTrans.ext
  funext D
  have := HomologicalComplex.mono_of_mono_f ((incl).app D) (inclusion_mono_f D)
  change (incl).app D ≫ retractCochains D = 𝟙 _
  erw [← cancel_mono ((incl).app D), Category.assoc, retractCochains_inclusion,
    inclusion_fixed, Category.id_comp]

/-- On all alternating cochains the reverse composite is homotopic to the identity. -/
def normalizationRetractionHomotopy :
    Homotopy (normalizationRetraction.app D ≫ normalizationInclusion.app D) (𝟙 _) :=
  (Homotopy.ofEq (retractCochains_inclusion D)).trans (cochainProjectorHomotopy (D ⋙ U))

end Retraction

end Descent

namespace Hab

open Masullo.ADII.Descent

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "baseChange" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) (ComplexShape.up ℕ)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. At `m = 1`, project the
reduced alternating cochains of the common algebra onto the reduced normalized
cochains of Proposition 7.2.2, naturally in smooth `ℤ`-algebras. -/
@[expose] def atOneNormalization :
    (commonFunctor ⋙ alternatingModuleCochains) ⋙ baseChange ⟶ reduced :=
  Functor.whiskerRight (Functor.whiskerLeft commonFunctor normalizationRetraction) baseChange

/-- The inclusion in the other direction, reduced along the same augmentation. -/
@[expose] def atOneNormalizationInclusion :
    reduced ⟶ (commonFunctor ⋙ alternatingModuleCochains) ⋙ baseChange :=
  Functor.whiskerRight (Functor.whiskerLeft commonFunctor normalizationInclusion) baseChange

/-- The retraction identity holds as an equality of integral cochain diagrams. -/
theorem atOneNormalizationInclusion_comp :
    atOneNormalizationInclusion ≫ atOneNormalization = 𝟙 reduced := by
  apply NatTrans.ext
  funext A
  have he := NatTrans.congr_app normalizationInclusion_retraction (commonFunctor.obj A)
  exact ((baseChange).map_comp _ _).symm.trans
    ((congrArg (baseChange).map he).trans ((baseChange).map_id _))

/-- The projection and inclusion are inverse up to cochain homotopy at every
smooth algebra. Extension of scalars preserves the homotopy by additivity. -/
@[expose] def atOneNormalizationHomotopyEquiv (A : SmoothZ) :
    HomotopyEquiv (((commonFunctor ⋙ alternatingModuleCochains) ⋙ baseChange).obj A)
      (reduced.obj A) where
  hom := atOneNormalization.app A
  inv := atOneNormalizationInclusion.app A
  homotopyHomInvId := by
    letI : (ModuleCat.extendScalars.{0} completedBaseAug).Additive := by
      exact (ModuleCat.extendRestrictScalarsAdj.{0} completedBaseAug).left_adjoint_additive
    let H := (ModuleCat.extendScalars completedBaseAug).mapHomotopy
      (normalizationRetractionHomotopy (commonFunctor.obj A))
    exact (Homotopy.ofEq ((baseChange).map_comp _ _).symm).trans
      (H.trans (Homotopy.ofEq ((baseChange).map_id _)))
  homotopyInvHomId := Homotopy.ofEq (NatTrans.congr_app atOneNormalizationInclusion_comp A)

/-- The reduced normalization map is an objectwise quasi-isomorphism. -/
theorem quasiIso_atOneNormalization (A : SmoothZ) : QuasiIso (atOneNormalization.app A) :=
  (atOneNormalizationHomotopyEquiv A).quasiIso_hom

/-- The reduced normalization inclusion is an objectwise quasi-isomorphism. -/
theorem quasiIso_atOneNormalizationInclusion (A : SmoothZ) :
    QuasiIso (atOneNormalizationInclusion.app A) :=
  (atOneNormalizationHomotopyEquiv A).quasiIso_inv

/-- Paper: Complete Proposition I.1.7.2.1, p. 50 and Theorem 10.5.1, p. 37.
The natural integral comparison with de Rham cochains also starts from the
alternating complex of the common algebra reduced at `q = 1`. -/
theorem atOne_reduction_as_diagrams :
    ∃ (W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : (commonFunctor ⋙ alternatingModuleCochains) ⋙ baseChange ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)) := by
  obtain ⟨W, i, j, hi, hj⟩ := reduction_as_diagrams
  refine ⟨W, atOneNormalization ≫ i, j, fun A => ?_, hj⟩
  exact quasiIso_comp (hφ := quasiIso_atOneNormalization A) (hφ' := hi A) _ _

end Hab
end Masullo.ADII
