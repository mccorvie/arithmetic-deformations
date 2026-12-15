module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Comparison
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! A strict Taylor model for Complete (I.3.5.5.1), p. 107.
We first prove regularity on the filtered nerve. Only then do we compare
its termwise ordinary completion with the two derived limits. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits Pretriangulated Hab
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)

local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "J(" A ")" => Ideal.span {algebraMap Habiro A H}
local notation "hat(" A ")" => AdicCompletion J(A) A
local notation "U" => Taylor.underlying

section
variable {A B : CommAlgCat.{0} Habiro}

theorem map_ideal (f : A ⟶ B) : J(A) ≤ (J(B)).comap f.hom := by
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change f.hom (algebraMap Habiro A H) ∈ J(B)
  rw [AlgHom.commutes]
  exact Ideal.mem_span_singleton_self _

/-- Ordinary h-adic completion of a Habiro algebra. -/
@[expose] def completeAlgebra : CommAlgCat.{0} Habiro ⥤ CommAlgCat.{0} Habiro where
  obj A := CommAlgCat.of Habiro (hat(A))
  map f := CommAlgCat.ofHom (AdicCompletion.mapₐ f.hom (map_ideal f))
  map_id A := by
    apply CommAlgCat.hom_ext
    exact AdicCompletion.mapₐ_id (map_ideal (𝟙 A))
  map_comp f g := by
    apply CommAlgCat.hom_ext
    exact (AdicCompletion.mapₐ_comp g.hom (map_ideal g) f.hom (map_ideal f)).symm

/-- The canonical maps to the h-adic completions. -/
@[expose] def expand : 𝟭 (CommAlgCat.{0} Habiro) ⟶ completeAlgebra where
  app A := CommAlgCat.ofHom (IsScalarTower.toAlgHom Habiro A (hat(A)))
  naturality A B f := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => (AdicCompletion.mapₐ_of f.hom (map_ideal f) x).symm

theorem completeAlgebra_complete (A : CommAlgCat.{0} Habiro) :
    IsAdicComplete (Ideal.span {H}) (completeAlgebra.obj A) := by
  change IsAdicComplete (Ideal.span {H}) (hat(A))
  rw [← IsAdicComplete.map_algebraMap_iff (S := A), Ideal.map_span, Set.image_singleton]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

theorem completeAlgebra_ker (A : CommAlgCat.{0} Habiro) :
    RingHom.ker (AdicCompletion.evalOneₐ J(A)).toRingHom =
      Ideal.span {algebraMap Habiro (hat(A)) H} := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun y : hat(A) => Ideal.span {y})
    (IsScalarTower.algebraMap_apply Habiro A (hat(A)) H).symm

private theorem regular_hat (ha : IsSMulRegular A H) : IsSMulRegular (hat(A)) H := by
  have hr : IsSMulRegular A (algebraMap Habiro A H) := by
    intro x y he
    apply ha
    change H • x = H • y
    rw [Algebra.smul_def, Algebra.smul_def]
    exact he
  intro x y he
  apply hr.adicCompletion
  simpa only [← IsScalarTower.algebraMap_smul A H] using he

/-- The canonical map is a regular reduction equivalence, before any
derived functor is applied. -/
theorem expand_reduction (A : CommAlgCat.{0} Habiro) (ha : IsSMulRegular A H) :
    Reduction H ((U).map (expand.app A)) := by
  let π := (AdicCompletion.evalOneₐ J(A)).toRingHom
  have hz (x : hat(A)) : π x = 0 ↔ ∃ z : hat(A), x = H • z := by
    rw [← RingHom.mem_ker, completeAlgebra_ker, Ideal.mem_span_singleton]
    exact exists_congr fun z => by rw [Algebra.smul_def]
  refine ⟨ha, regular_hat ha, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (π y)
    refine ⟨x, (hz _).mp ?_⟩
    exact (map_sub π y (AdicCompletion.of J(A) A x)).trans (sub_eq_zero.mpr hx.symm)
  · intro x y he
    have hx : Ideal.Quotient.mk J(A) x = 0 := (hz _).mpr ⟨y, he⟩
    obtain ⟨z, hz'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact ⟨z, hz'.trans (Algebra.smul_def H z).symm⟩

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
open RelativeNerve
open scoped Simplicial

local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat

/-- Regularity of h survives passage to the actual filtered colimit. -/
theorem nerve_regular (E : Sm) (a : SimplexCategory) :
    IsSMulRegular ((nerve F E).obj a) H := by
  intro x y he
  obtain ⟨V, x, rfl⟩ := exists_representative F a x
  obtain ⟨W, y, rfl⟩ := exists_representative F a y
  have eq : (RelativeNerve.inclusion F V).app a (H • x) =
      (RelativeNerve.inclusion F W).app a (H • y) := by
    exact ((RelativeNerve.inclusion F V).app a).hom.toLinearMap.map_smul H x |>.trans
      (he.trans (((RelativeNerve.inclusion F W).app a).hom.toLinearMap.map_smul H y).symm)
  obtain ⟨Z, u, v, hZ⟩ := (inclusion_eq_iff F V W a _ _).mp eq
  refine (inclusion_eq_iff F V W a x y).mpr ⟨Z, u, v, ?_⟩
  apply (Taylor.reduction (toric F Z a)).left
  exact ((((stages F E).map u).app a).hom.toLinearMap.map_smul H x).symm.trans
    (hZ.trans ((((stages F E).map v).app a).hom.toLinearMap.map_smul H y))

/-- The termwise completed cosimplicial algebra. -/
@[expose] def expandedNerve : Sm ⥤ SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  nerveFunctor F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj completeAlgebra

/-- The map of cosimplicial modules induced by expansion. -/
@[expose] def expandNerve : modules F ⟶
    expandedNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (U) :=
  Functor.whiskerLeft (nerveFunctor F)
    ((Functor.whiskeringRight SimplexCategory _ _).map (Functor.whiskerRight expand (U)))


local notation "L" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro) ⋙
  DerivedCategory.Q)
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

/-- Strict nonnegative representative of the Taylor object. -/
@[expose] def strict : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  expandedNerve F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (U) ⋙
    normalization Habiro

/-- The strict expansion is defined on normalized terms. -/
@[expose] def strictUnit : cochains F ⟶ strict F :=
  Functor.whiskerRight (expandNerve F) (normalization Habiro)

/-- The derived image of the strict representative. -/
@[expose] def model : Sm ⥤ D := strict F ⋙ L

/-- The comparison from the normalized total. -/
@[expose] def modelUnit : total F ⟶ model F := Functor.whiskerRight (strictUnit F) (L)

section
open HomologicalComplex DerivedCompleteRecurrence

private theorem inclusion_iso (X : CosimplicialObject (ModuleCat.{0} Habiro)) :
    IsIso ((L).map ((inclusion Habiro).app X)) := by
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((quasiIso_extendMap_iff _ (emb)).mpr (inclusion_quasiIso X))

private theorem normalized_complete (X : CosimplicialObject (ModuleCat.{0} Habiro))
    (hc : ∀ n : ℕ, IsAdicComplete (Ideal.span {H}) (X.obj ⦋n⦌)) :
    IsDerivedCompleteAt ((L).obj (normalized X)) H := by
  have := inclusion_iso X
  refine (isDerivedCompleteAt_iff_of_iso (asIso ((L).map ((inclusion Habiro).app X))) H).mpr ?_
  exact FramedCompletion.derived_of_terms (Ideal.span {H}) ((Alt).obj X) hc H
    (Ideal.mem_span_singleton_self _)

private theorem normalized_reduction {X Y : CosimplicialObject (ModuleCat.{0} Habiro)}
    (f : X ⟶ Y) (hf : ∀ n : ℕ, Reduction H (f.app ⦋n⦌)) :
    IsIso ((derivedReduction H).map ((L).map ((normalization Habiro).map f))) := by
  have hi : IsIso ((derivedReduction H).map ((L).map ((Alt).map f))) := by
    apply (isIso_derivedReduction_map_iff
      (DerivedCategory.mappingCone_triangle_distinguished (extendMap ((Alt).map f) (emb)))
      (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
    exact Reduction.cone (g := (Alt).map f) hf
  have := inclusion_iso X
  have := inclusion_iso Y
  rw [← isIso_comp_right_iff _ ((derivedReduction H).map
      ((L).map ((inclusion Habiro).app Y))), ← Functor.map_comp, ← Functor.map_comp,
    (inclusion Habiro).naturality, Functor.map_comp, Functor.map_comp]
  infer_instance

end

/-- The strict model is derived h-complete even without finite generation
of the normalized terms. -/
theorem model_complete (E : Sm) : IsDerivedCompleteAt ((model F).obj E) H :=
  normalized_complete (((expandedNerve F).obj E) ⋙ (U))
    (fun n => completeAlgebra_complete ((nerve F E).obj ⦋n⦌))

/-- The map from Tot is a derived equivalence modulo h. -/
theorem modelUnit_mod_h (E : Sm) :
    IsIso ((derivedReduction H).map ((modelUnit F).app E)) :=
  normalized_reduction ((expandNerve F).app E)
    (fun n => expand_reduction _ (nerve_regular F E ⦋n⦌))

/-- The strict comparison identifies the full diagram of polynomial
reductions, before passage to either limit. -/
theorem modelUnit_tower :
    IsIso (Functor.whiskerRight (modelUnit F) (tensorTower polynomialTower)) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact fun E => polynomial_map_iso (modelUnit_mod_h F E)

/-- The universal comparison out of the successive derived completions. -/
theorem model_comparison :
    ∃! e : taylor F ≅ model F, (cyclotomicUnit F ≫ taylorUnit F) ≫ e.hom = modelUnit F :=
  existsUnique_taylorComparisonIso (F := total F) (modelUnit F) (model_complete F)
    (modelUnit_mod_h F)

/-- The strict model computes both derived Taylor limits and also computes
the Taylor limit starting with the strict cyclotomic complex. -/
theorem model_limits (E : Sm) :
    IsTaylorCompletion ((total F).obj E) ((model F).obj E) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E)) ((model F).obj E) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj
      (DerivedCategory.Q.obj ((crystallineComplex F).obj E))) ((model F).obj E) := by
  obtain ⟨e, _⟩ := (model_comparison F).exists
  obtain ⟨c, _⟩ := (crystallineComplex_comparison F).exists
  exact ⟨transportLimit (Iso.refl _) (e.symm.app E) (direct_limit F E),
    transportLimit (Iso.refl _) (e.symm.app E) (taylor_limit F E),
    transportLimit ((tensorTower polynomialTower).mapIso (c.app E)) (e.symm.app E)
      (taylor_limit F E)⟩

end Masullo.ADII.Scholze.RelativeTotal
