module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Base
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Colimit
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms.Reduction
public import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Complete I.3.5.5.1. The augmentation on the chosen strict complexes
and its reduction. The source carries the action through baseMap R E. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)
variable (G : CompatibleFrame F E)

local notation "A" => Ah(R)
local notation "C" => Ah(E.obj)
local notation "N₀(" a ")" => (Functor.obj (Functor.obj (specialNerve F) E) a : CommAlgCat R)

open HomologicalComplex SimplexCategory
local notation "M" => Functor.obj (relativeModules F) E
local notation "M₀" => Functor.obj (specialModules F) E
local notation "J" => RelFrame.relCoeff R E.obj
local notation "J₀" => ModuleCat.of R E.obj
local notation "single" => CochainComplex.single₀
open scoped Pointwise
local notation "res" => ModuleCat.restrictScalars (constAug R)
local notation "resK" => Functor.mapHomologicalComplex (res) (ComplexShape.up ℕ)
local notation "hA" => algebraMap S (A) h
variable (V : generators F E)

section
variable {B : Type} [CommRing B] (Y : CosimplicialObject (ModuleCat.{0} B))
  (T : ModuleCat.{0} B) (u : T →ₗ[B] Y.obj ⦋0⦌)

private def cycleMap
    (hu : ∀ x, Y.δ (0 : Fin 2) (u x) = Y.δ (1 : Fin 2) (u x)) :
    (single _).obj T ⟶ normalized Y :=
  (CochainComplex.fromSingle₀Equiv _ T).symm
    ⟨ModuleCat.ofHom (u.codRestrict (term Y 0) (fun _ => Submodule.mem_top)), by
      rw [normalized_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      refine (step_val Y 0 _).trans ?_
      change ∑ i : Fin 2, (-1 : ℤ)^i.val • Y.δ i (u x) = 0
      rw [Fin.sum_univ_two, hu]
      simp⟩

private theorem cycleMap_val
    (hu : ∀ x, Y.δ (0 : Fin 2) (u x) = Y.δ (1 : Fin 2) (u x)) (x : T) :
    (show term Y 0 from (cycleMap Y T u hu).f 0 x).val = u x := by
  erw [cycleMap, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

end

private def linear : (J) →ₗ[(A)] (M).obj ⦋0⦌ where
  toFun := lift F E G V ⦋0⦌
  map_add' := map_add _
  map_smul' r x := by
    change lift F E G V ⦋0⦌ (baseMap R E.obj r * (show C from x)) =
      r • lift F E G V ⦋0⦌ x
    rw [map_mul, lift_scalars, Algebra.smul_def]

private theorem linear_cycle (x : J) :
    (M).δ (0 : Fin 2) (linear F E G V x) = (M).δ (1 : Fin 2) (linear F E G V x) :=
  (lift_simplex F E G V (δ (0 : Fin 2)) x).trans
    (lift_simplex F E G V (δ (1 : Fin 2)) x).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The actual augmentation
from the completed chart in degree zero to the strict relative totalization. -/
def augmentation : (single _).obj J ⟶ (relativeComplex F).obj E :=
  cycleMap M J (linear F E G V) (linear_cycle F E G V) ≫ (relativeNormalizationIso F).hom.app E

/-- In normalized coordinates the augmentation is the étale lift. -/
theorem augmentation_val (x : C) :
    (((relativeNormalizationIso F).inv.app E).f 0 ((augmentation F E G V).f 0 x)).val =
      lift F E G V ⦋0⦌ x := by
  let i := (relativeNormalizationIso F).app E
  let f := cycleMap M J (linear F E G V) (linear_cycle F E G V)
  have h : augmentation F E G V ≫ i.inv = f := by
    change (f ≫ i.hom) ≫ _ = _
    erw [Category.assoc, i.hom_inv_id, Category.comp_id]
  exact (congrArg (fun z : term M 0 => z.val)
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h 0) x)).trans
      (cycleMap_val M J _ (linear_cycle F E G V) x)

/-- The augmentation is independent of the finite presentation used. -/
theorem augmentation_independent (W : generators F E) :
    augmentation F E G V = augmentation F E G W := by
  apply from_single_hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (HomologicalComplex.Hom.isoApp ((relativeNormalizationIso F).symm.app E) 0).toLinearEquiv.injective
  exact Subtype.ext ((augmentation_val F E G V x).trans
    ((RingHom.congr_fun (lift_independent F E G V W ⦋0⦌) x).trans
      (augmentation_val F E G W x).symm))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The literal coefficient
of the augmentation at h = 0 is the finite PD section in the filtered nerve. -/
theorem specialize_lift (a : SimplexCategory) (x : E.obj) :
    specializeAt F E a (lift F E G V a (constIncl E.obj x)) =
      includeStage F E V a (sectionPD F E G V a x) := by
  let i := (RelativeNerve.inclusion F V).app a
  let t := stageLift (chart F E G V a) (constIncl E.obj x)
  have he := ConcreteCategory.congr_hom (residue.naturality i) t
  refine (congrArg (specializeAt F E a) (lift_apply F E G V a _)).trans (he.trans ?_)
  rw [sectionPD_apply]
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective
    (show (toric F V a).habiroEnvelope ⧸ fibreIdeal _ from residue.app _ t)
  exact (congrArg (habiroFibre.map i) hz.symm).trans
    ((includeStage_specialize F E V a z).symm.trans
      (congrArg (fun w => includeStage F E V a (stagePD F V a w)) hz))

private def special (a : SimplexCategory) : E.obj →+* N₀(a) :=
  (specializeAt F E a).comp ((lift F E G V a).comp (constIncl E.obj))

private theorem special_map {a b : SimplexCategory} (g : a ⟶ b) (x : E.obj) :
    ((specialNerve F).obj E).map g (special F E G V a x) = special F E G V b x := by
  let y := lift F E G V a (constIncl E.obj x)
  exact (ConcreteCategory.congr_hom (residue.naturality ((nerve F E).map g)).symm y).trans
    (congrArg (specializeAt F E b) (lift_simplex F E G V g (constIncl E.obj x)))

private theorem special_scalar (r : R) :
    special F E G V ⦋0⦌ (algebraMap R E.obj r) = algebraMap R N₀(⦋0⦌) r := by
  let f := lift F E G V ⦋0⦌
  have e := (congrArg f (baseMap_constIncl R E.obj r).symm).trans
    (lift_scalars F E G V ⦋0⦌ (constIncl R r))
  exact congrArg (specializeAt F E ⦋0⦌) e

private def specialLinear : (J₀) →ₗ[R] (M₀).obj ⦋0⦌ where
  toFun := special F E G V ⦋0⦌
  map_add' := map_add _
  map_smul' r x := by
    change special F E G V ⦋0⦌ (r • (show E.obj from x)) = r • special F E G V ⦋0⦌ x
    rw [Algebra.smul_def, map_mul, special_scalar, Algebra.smul_def]

private theorem special_cycle (x : J₀) :
    (M₀).δ (0 : Fin 2) (specialLinear F E G V x) =
      (M₀).δ (1 : Fin 2) (specialLinear F E G V x) :=
  (special_map F E G V (δ (0 : Fin 2)) x).trans
    (special_map F E G V (δ (1 : Fin 2)) x).symm

/-- The section of the special fibre as a map of normalized complexes. -/
def specialAugmentation : (single _).obj J₀ ⟶ normalized M₀ :=
  cycleMap M₀ J₀ (specialLinear F E G V) (special_cycle F E G V)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Reduction of the actual
étale lift gives a quasi-isomorphism on the special fibre. -/
theorem specialAugmentation_quasiIso : QuasiIso (specialAugmentation F E G V) :=
  special_quasiIso F E G V _ fun x =>
    (cycleMap_val M₀ J₀ _ (special_cycle F E G V) x).trans (specialize_lift F E G V ⦋0⦌ x)

private theorem specialize_lift_all (x : C) :
    specializeAt F E ⦋0⦌ (lift F E G V ⦋0⦌ x) = special F E G V ⦋0⦌ (constAug E.obj x) := by
  have hz : specializeAt F E ⦋0⦌ (lift F E G V ⦋0⦌ (algebraMap S (C) h)) = 0 := by
    rw [← (baseMap R E.obj).commutes, lift_scalars, relativeNerve_algebraMap,
      specializeAt_scalars, constAug_h, map_zero]
    rfl
  obtain ⟨y, hy⟩ := constAug_decomposition E.obj x
  conv_lhs => rw [hy]
  rw [map_add, map_mul, map_add, map_mul, hz, zero_mul, add_zero]
  rfl

/-- The coefficient map used in reduction. -/
def reduceLinear : J ⟶ (res).obj J₀ :=
  ModuleCat.ofHom (X := J) (Y := (res).obj J₀)
    { toFun := fun x => constAug E.obj x
      map_add' := fun x y => map_add (constAug E.obj) x y
      map_smul' := fun r x => by
        change constAug E.obj (baseMap R E.obj r * (show C from x)) =
          constAug R r • constAug E.obj x
        rw [map_mul, constAug_baseMap, Algebra.smul_def] }

/-- Evaluation at h = 0 on the complex concentrated in degree zero. -/
def reduceSingle :
    (single _).obj J ⟶ (resK).obj ((single _).obj J₀) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨reduceLinear E, by
      erw [Functor.mapHomologicalComplex_obj_d, single_obj_d, Functor.map_zero, Limits.comp_zero]⟩

theorem reduceSingle_zero : (reduceSingle E).f 0 = reduceLinear E := by
  erw [reduceSingle, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The reduction square
commutes as an equality of maps of complexes over the completed base. -/
theorem augmentation_reduce :
    augmentation F E G V ≫ (reduceCochains F).app E =
      reduceSingle E ≫ (resK).map (specialAugmentation F E G V) := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, reduceSingle_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (reduceCochains_val F E 0 _).trans ?_
  refine (congrArg (specializeAt F E ⦋0⦌) (augmentation_val F E G V x)).trans ?_
  exact (specialize_lift_all F E G V x).trans
    (cycleMap_val M₀ J₀ _ (special_cycle F E G V) (constAug E.obj x)).symm

theorem h_reduceSingle : (hA • 𝟙 _) ≫ reduceSingle E = 0 := by
  apply from_single_hom_ext
  rw [comp_f, reduceSingle_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (reduceLinear E).hom (hA • (show J from x)) = 0
  rw [map_smul, ModuleCat.restrictScalars.smul_def, constAug_h, zero_smul]
  rfl

/-- The short exact multiplication sequence on the completed chart. -/
theorem single_exact :
    (ShortComplex.mk (hA • 𝟙 _) (reduceSingle E) (h_reduceSingle E)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  rintro (_ | n)
  · apply ModuleCat.shortComplex_shortExact
    · intro x
      change (reduceSingle E).f 0 x = 0 ↔ ∃ y : J, hA • y = x
      rw [reduceSingle_zero]
      let z : C := x
      change constAug E.obj z = 0 ↔ ∃ y : C, baseMap R E.obj hA * y = z
      rw [← RingHom.mem_ker, Scholze.ker_constAug, Ideal.mem_span_singleton, AlgHom.commutes]
      exact exists_congr fun y => eq_comm
    · intro x y he
      change baseMap R E.obj hA * (show C from x) = baseMap R E.obj hA * (show C from y) at he
      erw [AlgHom.commutes] at he
      exact (parameter_regular E.obj).left he
    · intro x
      refine ⟨constIncl E.obj x, ?_⟩
      change (reduceSingle E).f 0 _ = _
      rw [reduceSingle_zero]
      exact Scholze.constAug_constIncl E.obj x
  · have h₁ := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_single_obj_X (.up ℕ) 0 (J) (n+1) (Nat.succ_ne_zero _))
    have h₂ := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_single_obj_X (.up ℕ) 0 (J₀) (n+1) (Nat.succ_ne_zero _))
    exact ModuleCat.shortComplex_shortExact _
      (fun x => ⟨fun _ => ⟨0, @Subsingleton.elim _ h₁ _ _⟩, fun _ => @Subsingleton.elim _ h₂ _ _⟩)
      (fun _ _ _ => @Subsingleton.elim _ h₁ _ _) (fun _ => ⟨0, @Subsingleton.elim _ h₂ _ _⟩)

end Masullo.ADII.Scholze.RelativeTotal.Framed
