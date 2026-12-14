module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalResolution_Imports

/-!
# A projective resolution for diagonal cochains

Paper: ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).
The proof passes to the totalization of a hypercover diagram. This module supplies
an additive construction for that comparison. In simplicial degree `n`, `P R` is
the free covariant representable at `(⦋n⦌, ⦋n⦌)`. Its augmentation is a
quasi-isomorphism by a contraction after evaluating at each pair of simplices.

`cochainsNatIso` identifies Hom out of `resolution R` with the alternating
cochains of the diagonal, naturally in the bicosimplicial module.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent.DiagonalResolution

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

local notation "B" => SimplexCategory × SimplexCategory

variable (R : Type) [CommRing R]

/-- The covariant free representables on pairs of simplices, contravariant in the pair. -/
@[expose, implicit_reducible] def representable : Bᵒᵖ ⥤ B ⥤ ModuleCat.{0} R :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)

/-- The diagonal simplicial diagram of free representables. -/
@[expose] def P : SimplicialObject (B ⥤ ModuleCat.{0} R) :=
  (Functor.diag SimplexCategory).op ⋙ representable R

/-- In degree `n` the basis is the set of pairs of simplices of dimension `n`. -/
theorem P_obj_obj (n : ℕ) (a : B) :
    ((P R).obj (op ⦋n⦌)).obj a =
      (ModuleCat.free R).obj ((⦋n⦌ ⟶ a.1) × (⦋n⦌ ⟶ a.2)) := rfl

/-- The simplicial structure precomposes both simplices by the same map. -/
theorem P_map_apply (a : B) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (f : (⦋n⦌, ⦋n⦌) ⟶ a) :
    ((P R).map g.op).app a (ModuleCat.freeMk f) =
      ModuleCat.freeMk (show (⦋m⦌, ⦋m⦌) ⟶ a from (g ≫ f.1, g ≫ f.2)) :=
  ModuleCat.free_map_apply ((coyoneda.map ((Functor.diag _).map g).op).app a) f

section Yoneda

variable {R} (a : B) (F : B ⥤ ModuleCat.{0} R)

private theorem map_generator {b c : B} (f : b ⟶ c) (g : a ⟶ b) :
    ((representable R).obj (op a)).map f (ModuleCat.freeMk g) =
      ModuleCat.freeMk (g ≫ f) :=
  ModuleCat.free_map_apply ((coyoneda.obj (op a)).map f) g

private def liftElement (x : F.obj a) : (representable R).obj (op a) ⟶ F where
  app b := ModuleCat.freeDesc (↾fun f : a ⟶ b ↦ F.map f x)
  naturality b c f := by
    apply ModuleCat.free_hom_ext
    intro g
    rw [ModuleCat.comp_apply, map_generator, ModuleCat.freeDesc_apply, ModuleCat.comp_apply,
      ModuleCat.freeDesc_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_comp g f)) x

private theorem eval_generator (α : (representable R).obj (op a) ⟶ F) {b : B} (f : a ⟶ b) :
    α.app b (ModuleCat.freeMk f) = F.map f (α.app a (ModuleCat.freeMk (𝟙 a))) := by
  rw [← NatTrans.naturality_apply, map_generator, Category.id_comp]

/-- Linear Yoneda equivalence for the free covariant representable at any pair. -/
def yonedaEquiv : ((representable R).obj (op a) ⟶ F) ≃ₗ[R] F.obj a where
  toFun α := α.app a (ModuleCat.freeMk (𝟙 a))
  invFun := liftElement a F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := by
    apply NatTrans.ext
    funext b
    apply ModuleCat.free_hom_ext
    intro f
    dsimp only [liftElement]
    rw [ModuleCat.freeDesc_apply]
    exact (eval_generator a F α f).symm
  right_inv x := by
    dsimp only [liftElement]
    rw [ModuleCat.freeDesc_apply]
    change F.map (𝟙 a) x = x
    rw [F.map_id]
    rfl

theorem yonedaEquiv_apply (α : (representable R).obj (op a) ⟶ F) :
    yonedaEquiv a F α = α.app a (ModuleCat.freeMk (𝟙 a)) := by rfl

theorem yonedaEquiv_symm_apply (x : F.obj a) (b : B) (f : a ⟶ b) :
    ((yonedaEquiv a F).symm x).app b (ModuleCat.freeMk f) = F.map f x := by
  rw [eval_generator a F, ← yonedaEquiv_apply, LinearEquiv.apply_symm_apply]

theorem yonedaEquiv_naturality {G : B ⥤ ModuleCat.{0} R}
    (α : (representable R).obj (op a) ⟶ F) (u : F ⟶ G) :
    yonedaEquiv a G (α ≫ u) = u.app a (yonedaEquiv a F α) := by rfl

theorem yonedaEquiv_precomp {b : B} (f : a ⟶ b)
    (α : (representable R).obj (op a) ⟶ F) :
    yonedaEquiv b F ((representable R).map f.op ≫ α) = F.map f (yonedaEquiv a F α) := by
  rw [yonedaEquiv_apply, NatTrans.comp_app, ModuleCat.comp_apply]
  change α.app b ((ModuleCat.free R).map ((coyoneda.map f.op).app b)
    (ModuleCat.freeMk (𝟙 b))) = _
  rw [ModuleCat.free_map_apply]
  change α.app b (ModuleCat.freeMk (f ≫ 𝟙 b)) = _
  rw [Category.comp_id]
  exact eval_generator a F α f

end Yoneda

/-- Free representables are projective since evaluation takes epis to surjections. -/
theorem projective_representable (R : Type) [CommRing R] (a : B) :
    Projective ((representable R).obj (op a)) where
  factors {E X} f e _ := by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (e.app a)).mp inferInstance
      (yonedaEquiv a X f)
    refine ⟨(yonedaEquiv a E).symm x, (yonedaEquiv a X).injective ?_⟩
    rw [yonedaEquiv_naturality, LinearEquiv.apply_symm_apply]
    exact hx

/-- The augmentation evaluates every pair of simplices at the scalar one. -/
@[expose] def augmentation :
    P R ⟶ (SimplicialObject.const _).obj ((Functor.const B).obj (ModuleCat.of R R)) where
  app n := (yonedaEquiv (n.unop, n.unop) ((Functor.const B).obj (ModuleCat.of R R))).symm (1 : R)
  naturality m n f := by
    let F := (Functor.const B).obj (ModuleCat.of R R)
    let g := (Functor.diag SimplexCategory).map f.unop
    change (representable R).map g.op ≫ (yonedaEquiv _ F).symm (1 : R) =
      (yonedaEquiv _ F).symm (1 : R) ≫ 𝟙 F
    apply (yonedaEquiv _ F).injective
    rw [Category.comp_id, yonedaEquiv_precomp, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl

theorem augmentation_apply (n : ℕ) (a : B) (f : (⦋n⦌, ⦋n⦌) ⟶ a) :
    ((augmentation R).app (op ⦋n⦌)).app a (ModuleCat.freeMk f) = (1 : R) :=
  yonedaEquiv_symm_apply _ ((Functor.const B).obj (ModuleCat.of R R)) (1 : R) a f

/-- Augment the diagonal simplicial diagram to the constant diagram at the base ring. -/
@[expose] def augmented : SimplicialObject.Augmented (B ⥤ ModuleCat.{0} R) :=
  { left := P R
    right := (Functor.const B).obj (ModuleCat.of R R)
    hom := augmentation R }

section Shift

open SimplexCategory SSet.Augmented.StandardSimplex

variable {a : SimplexCategory} {n : ℕ}

private theorem shift_δ_one (f : ⦋0⦌ ⟶ a) :
    δ 1 ≫ shift f = SimplexCategory.const ⦋0⦌ a 0 := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  fin_cases j
  rfl

private theorem shift_δ_zero (f : ⦋n⦌ ⟶ a) : δ 0 ≫ shift f = f := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change shiftFun f.toOrderHom ((0 : Fin (n + 2)).succAbove j) = _
  rw [Fin.zero_succAbove, shiftFun_succ]

private theorem shift_δ_succ (f : ⦋n + 1⦌ ⟶ a) (i : Fin (n + 2)) :
    δ i.succ ≫ shift f = shift (δ i ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change shiftFun f.toOrderHom (i.succ.succAbove j) = shiftFun (δ i ≫ f).toOrderHom j
  cases j using Fin.cases
  · rw [Fin.succ_succAbove_zero, shiftFun_zero, shiftFun_zero]
  · rw [Fin.succ_succAbove_succ, shiftFun_succ, shiftFun_succ]
    rfl

private theorem shift_σ_succ (f : ⦋n⦌ ⟶ a) (i : Fin (n + 1)) :
    σ i.succ ≫ shift f = shift (σ i ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change shiftFun f.toOrderHom (i.succ.predAbove j) = shiftFun (σ i ≫ f).toOrderHom j
  cases j using Fin.cases
  · rw [Fin.predAbove_right_zero, shiftFun_zero, shiftFun_zero]
  · rw [Fin.succ_predAbove_succ, shiftFun_succ, shiftFun_succ]
    rfl

end Shift

section Contraction

open SSet.Augmented.StandardSimplex SimplicialObject.Augmented

variable (a : B)

/-- The augmented simplicial module obtained by evaluating at a fixed pair. -/
@[expose, implicit_reducible] def pointwise : SimplicialObject.Augmented (ModuleCat.{0} R) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj ((evaluation _ _).obj a)).obj (augmented R)

private def pullPair {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    ((⦋n⦌, ⦋n⦌) ⟶ a) ⟶ ((⦋m⦌, ⦋m⦌) ⟶ a) :=
  ↾fun f ↦ (g ≫ f.1, g ≫ f.2)

private def shiftPair (n : ℕ) :
    ((⦋n⦌, ⦋n⦌) ⟶ a) ⟶ ((⦋n + 1⦌, ⦋n + 1⦌) ⟶ a) :=
  ↾fun f ↦ (shift f.1, shift f.2)

private theorem free_square {W X Y Z : Type} (f : W ⟶ X) (g : X ⟶ Z)
    (h : W ⟶ Y) (k : Y ⟶ Z) (e : ∀ x, g (f x) = k (h x)) :
    (ModuleCat.free R).map f ≫ (ModuleCat.free R).map g =
      (ModuleCat.free R).map h ≫ (ModuleCat.free R).map k := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (ModuleCat.free R).map (by ext x; exact e x)

private theorem free_retract {X Y : Type} (f : X ⟶ Y) (g : Y ⟶ X)
    (e : ∀ x, g (f x) = x) :
    (ModuleCat.free R).map f ≫ (ModuleCat.free R).map g = 𝟙 _ := by
  rw [← Functor.map_comp, ← (ModuleCat.free R).map_id X]
  exact congrArg (ModuleCat.free R).map (by ext x; exact e x)

private theorem pointwise_ε (f : (⦋0⦌, ⦋0⦌) ⟶ a) :
    (pointwise R a).hom.app (op ⦋0⦌) (ModuleCat.freeMk f) = (1 : R) :=
  augmentation_apply R 0 a f

private theorem pointwise_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (f : (⦋n⦌, ⦋n⦌) ⟶ a) :
    (pointwise R a).left.map g.op (ModuleCat.freeMk f) =
      ModuleCat.freeMk (show (⦋m⦌, ⦋m⦌) ⟶ a from (g ≫ f.1, g ≫ f.2)) :=
  P_map_apply R a g f

/-- At each pair, prepend the two initial vertices. The resulting contraction is
only needed after evaluation since simplex maps need not preserve initial vertices. -/
def extraDegeneracy : ExtraDegeneracy (pointwise R a) where
  s' := ModuleCat.ofHom (LinearMap.toSpanSingleton R _
    (ModuleCat.freeMk (R := R) (show (⦋0⦌, ⦋0⦌) ⟶ a from
      (SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0))))
  s n := (ModuleCat.free R).map (shiftPair a n)
  s'_comp_ε := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one]
    exact pointwise_ε R a _
  s₀_comp_δ₁ := by
    apply ModuleCat.free_hom_ext
    intro f
    erw [ModuleCat.comp_apply, ModuleCat.free_map_apply, ModuleCat.comp_apply]
    dsimp only [SimplicialObject.δ]
    erw [pointwise_map, pointwise_ε, shift_δ_one, shift_δ_one]
    symm
    apply LinearMap.toSpanSingleton_apply_one R ((ModuleCat.free R).obj ((⦋0⦌, ⦋0⦌) ⟶ a))
  s_comp_δ₀ n :=
    free_retract R (shiftPair a n) (pullPair a (SimplexCategory.δ 0))
      (fun f ↦ Prod.ext (shift_δ_zero f.1) (shift_δ_zero f.2))
  s_comp_δ n i :=
    free_square R (shiftPair a (n + 1)) (pullPair a (SimplexCategory.δ i.succ))
      (pullPair a (SimplexCategory.δ i)) (shiftPair a n)
      (fun f ↦ Prod.ext (shift_δ_succ f.1 i) (shift_δ_succ f.2 i))
  s_comp_σ n i :=
    free_square R (shiftPair a n) (pullPair a (SimplexCategory.σ i.succ))
      (pullPair a (SimplexCategory.σ i)) (shiftPair a (n + 1))
      (fun f ↦ Prod.ext (shift_σ_succ f.1 i) (shift_σ_succ f.2 i))

theorem extraDegeneracy_s_apply (n : ℕ) (f : (⦋n⦌, ⦋n⦌) ⟶ a) :
    (extraDegeneracy R a).s n (ModuleCat.freeMk f) =
      ModuleCat.freeMk (show (⦋n + 1⦌, ⦋n + 1⦌) ⟶ a from (shift f.1, shift f.2)) :=
  ModuleCat.free_map_apply (shiftPair a n) f

theorem extraDegeneracy_s'_one :
    (extraDegeneracy R a).s' (1 : R) =
      ModuleCat.freeMk (show (⦋0⦌, ⦋0⦌) ⟶ a from
        (SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 0)) := by
  apply LinearMap.toSpanSingleton_apply_one R ((ModuleCat.free R).obj ((⦋0⦌, ⦋0⦌) ⟶ a))

end Contraction

section Exactness

open SimplicialObject.Augmented HomologicalComplex

private theorem quasiIso_map_ε {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    (X : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((SimplicialObject.Augmented.whiskering C D).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) := by
  let Y := ((SimplicialObject.Augmented.whiskering C D).obj F).obj X
  let i : (F.mapHomologicalComplex _).obj (AlternatingFaceMapComplex.obj (drop.obj X)) ≅
      AlternatingFaceMapComplex.obj (drop.obj Y) :=
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left
  let j : (F.mapHomologicalComplex _).obj ((ChainComplex.single₀ C).obj (point.obj X)) ≅
      (ChainComplex.single₀ D).obj (point.obj Y) :=
    (singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app X.right
  have h : (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫ j.hom =
      i.hom ≫ ed.homotopyEquiv.hom := by
    apply HomologicalComplex.to_single_hom_ext
    change F.map ((AlternatingFaceMapComplex.ε.app X).f 0) ≫ 𝟙 _ =
      𝟙 _ ≫ (AlternatingFaceMapComplex.ε.app Y).f 0
    rw [AlternatingFaceMapComplex.ε_app_f_zero, AlternatingFaceMapComplex.ε_app_f_zero,
      Category.id_comp]
    rfl
  apply quasiIso_of_comp_right _ j.hom (hφφ' := ?_)
  rw [h]
  infer_instance

/-- Pointwise contractions make the augmentation a quasi-isomorphism of diagrams. -/
theorem quasiIso_ε : QuasiIso (AlternatingFaceMapComplex.ε.app (augmented R)) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro a
  exact quasiIso_map_ε ((evaluation _ _).obj a) (augmented R) (extraDegeneracy R a)

end Exactness

/-- The alternating face complex of the diagonal simplices resolves the constant
diagram at the rank-one free module. -/
@[expose] def resolution :
    ProjectiveResolution ((Functor.const B).obj (ModuleCat.of R R)) where
  complex := (alternatingFaceMapComplex _).obj (P R)
  projective n := projective_representable R (⦋n⦌, ⦋n⦌)
  π := AlternatingFaceMapComplex.ε.app (augmented R)
  quasiIso := quasiIso_ε R

theorem resolution_X (n : ℕ) :
    (resolution R).complex.X n = (representable R).obj (op (⦋n⦌, ⦋n⦌)) := rfl

theorem resolution_d (n : ℕ) :
    (resolution R).complex.d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (P R).δ i :=
  AlternatingFaceMapComplex.obj_d_eq (P R) n

theorem resolution_π_f_zero :
    (resolution R).π.f 0 = (augmentation R).app (op ⦋0⦌) :=
  AlternatingFaceMapComplex.ε_app_f_zero (augmented R)

section Diagonal

variable {R} (F : B ⥤ ModuleCat.{0} R)

/-- Evaluation at the pair of identity simplices in degree `n`. -/
def diagonalEquiv (n : ℕ) :
    ((resolution R).complex.X n ⟶ F) ≃ₗ[R] F.obj (⦋n⦌, ⦋n⦌) :=
  yonedaEquiv (⦋n⦌, ⦋n⦌) F

theorem diagonalEquiv_apply (n : ℕ) (α : (resolution R).complex.X n ⟶ F) :
    diagonalEquiv F n α = α.app (⦋n⦌, ⦋n⦌) (ModuleCat.freeMk (𝟙 (⦋n⦌, ⦋n⦌))) :=
  yonedaEquiv_apply _ F α

theorem diagonalEquiv_symm_apply (n : ℕ) (x : F.obj (⦋n⦌, ⦋n⦌))
    (a : B) (f : (⦋n⦌, ⦋n⦌) ⟶ a) :
    ((diagonalEquiv F n).symm x).app a (ModuleCat.freeMk f) = F.map f x :=
  yonedaEquiv_symm_apply _ F x a f

theorem diagonalEquiv_naturality {G : B ⥤ ModuleCat.{0} R} (u : F ⟶ G)
    (n : ℕ) (α : (resolution R).complex.X n ⟶ F) :
    diagonalEquiv G n (α ≫ u) = u.app (⦋n⦌, ⦋n⦌) (diagonalEquiv F n α) :=
  yonedaEquiv_naturality _ F α u

theorem diagonalEquiv_face (n : ℕ) (i : Fin (n + 2)) (α : (resolution R).complex.X n ⟶ F) :
    diagonalEquiv F (n + 1) ((P R).δ i ≫ α) =
      (Functor.diag SimplexCategory ⋙ F).map (SimplexCategory.δ i) (diagonalEquiv F n α) :=
  yonedaEquiv_precomp _ F ((Functor.diag _).map (SimplexCategory.δ i)) α

/-- Precomposing with the resolution differential applies the alternating coface
sum in both variables simultaneously. -/
theorem diagonalEquiv_d (n : ℕ) (α : (resolution R).complex.X n ⟶ F) :
    diagonalEquiv F (n + 1) ((resolution R).complex.d (n + 1) n ≫ α) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (Functor.diag SimplexCategory ⋙ F).map (SimplexCategory.δ i) (diagonalEquiv F n α) := by
  erw [resolution_d, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, map_zsmul, diagonalEquiv_face]

private theorem diagonal_d_apply (n : ℕ) (x : F.obj (⦋n⦌, ⦋n⦌)) :
    (((alternatingCofaceMapComplex _).obj (Functor.diag SimplexCategory ⋙ F)).d
      n (n + 1)) x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (Functor.diag SimplexCategory ⋙ F).map (SimplexCategory.δ i) x := by
  let D := Functor.diag SimplexCategory ⋙ F
  change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD D) n (n + 1)).hom x = _
  rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

/-- The diagonal cochain complex is represented by the projective resolution,
with Mathlib's unsigned precomposition convention for `linearYonedaObj`. -/
def cochainsIso :
    (resolution R).complex.linearYonedaObj R F ≅
      (alternatingCofaceMapComplex _).obj (Functor.diag SimplexCategory ⋙ F) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (diagonalEquiv F n).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change (((alternatingCofaceMapComplex _).obj (Functor.diag SimplexCategory ⋙ F)).d
    i (i + 1)) (diagonalEquiv F i α) =
    diagonalEquiv F (i + 1) ((resolution R).complex.d (i + 1) i ≫ α)
  rw [diagonal_d_apply, diagonalEquiv_d]

theorem cochainsIso_hom_f_apply (n : ℕ) (α : (resolution R).complex.X n ⟶ F) :
    (cochainsIso F).hom.f n α = diagonalEquiv F n α := by rfl

theorem cochainsIso_inv_f_apply (n : ℕ) (x : F.obj (⦋n⦌, ⦋n⦌)) :
    (cochainsIso F).inv.f n x = (diagonalEquiv F n).symm x := by rfl

end Diagonal

/-- Applying `Hom(K, -)` to coefficient diagrams, with postcomposition on maps. -/
@[expose] def homCochains (K : ChainComplex (B ⥤ ModuleCat.{0} R) ℕ) :
    (B ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj F := K.linearYonedaObj R F
  map u :=
    { f := fun n ↦ ((linearYoneda R _).map u).app (op (K.X n))
      comm' := fun i j _ ↦ (((linearYoneda R _).map u).naturality (K.d j i).op).symm }
  map_id F := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact NatTrans.congr_app ((linearYoneda R _).map_id F) (op (K.X n))
  map_comp u v := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact NatTrans.congr_app ((linearYoneda R _).map_comp u v) (op (K.X n))

section Naturality

variable {R} {F G : B ⥤ ModuleCat.{0} R}

theorem homCochains_map_f_apply (K : ChainComplex (B ⥤ ModuleCat.{0} R) ℕ)
    (u : F ⟶ G) (n : ℕ) (α : K.X n ⟶ F) :
    ((homCochains R K).map u).f n α = α ≫ u := rfl

/-- Postcomposition on the Hom complex acts on the diagonal by the corresponding
coefficient map in every degree. -/
theorem cochainsIso_naturality (u : F ⟶ G) :
    (homCochains R (resolution R).complex).map u ≫ (cochainsIso G).hom =
      (cochainsIso F).hom ≫ (alternatingCofaceMapComplex _).map
        (Functor.whiskerLeft (Functor.diag SimplexCategory) u) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact diagonalEquiv_naturality F u n α

end Naturality

/-- Natural identification of the Hom complex of the resolution with the
alternating cochains of the diagonal of a bicosimplicial module. -/
@[expose] def cochainsNatIso :
    homCochains R (resolution R).complex ≅
      (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategory) ⋙
        alternatingCofaceMapComplex (ModuleCat.{0} R) :=
  NatIso.ofComponents cochainsIso (fun u ↦ cochainsIso_naturality u)

end Masullo.ADII.Descent.DiagonalResolution
