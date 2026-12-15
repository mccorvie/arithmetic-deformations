module

public import Masullo.Supplement.HabiroTests.RationalSplitting
import Masullo.Supplement.HabiroConjectures.PresentationCategories_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.8 (opening), p. 43 (TeX lines 3532–3542); Definition 7.1.1, p. 13. The
categories on which the conjectures of §10.8 are tested: the wider category of constant
polynomial presentations of smooth `ℤ`-algebras (`ConstPresentation`) with simplex maps and
labelled substitutions (`LabelledMap`), and the stage diagram of Definition 7.1.1, which §10.8
names, with arrows `StageArrow`. The wider candidates are in `Sec10p`, the candidates on the stage diagram in
`Sec10q`, the conjectures in `Sec10` and `Sec10r`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### Constant presentations and labelled maps -/

/-- Paper: ADII §10.7 (end) and §10.8 (opening), p. 43; Definition 7.1.1, p. 13. A presentation
of `S ⊗ A`, `A` a smooth `ℤ`-algebra, is constant when every variable is sent to the
constant lift `1 ⊗ a` of an element of `A`. ("Here the ring `R` varies with `q`. The
conjectures below concern constant presentations.") -/
@[expose] def IsConstantPresentation {e : ℕ} (A : SmoothZ)
    (U : ToricPresentation e (S ⊗[ℤ] A.obj)) : Prop :=
  ∀ i : Fin e, ∃ a : A.obj, U.ε (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] a

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Non-vacuity of `IsConstantPresentation`: the stage
presentations of Definition 7.1.1 are constant. -/
theorem isConstantPresentation_stage (A : SmoothZ) (V : generatingSets A.obj) :
    IsConstantPresentation A (stage A V) :=
  fun i => ⟨_, stage_eval A V i⟩

/-- Paper: ADII §10.8 (opening), p. 43; Definition 7.1.1, p. 13. A constant polynomial
presentation of a smooth `ℤ`-algebra. -/
structure ConstPresentation where
  /-- The smooth `ℤ`-algebra `A`. -/
  A : SmoothZ
  /-- The number of variables. -/
  e : ℕ
  /-- The toric presentation `P = S[T_1, …, T_e] ↠ S ⊗ A`. -/
  U : ToricPresentation e (S ⊗[ℤ] A.obj)
  /-- Every variable is sent to a constant lift `1 ⊗ a`. -/
  const : IsConstantPresentation A U

namespace ConstPresentation

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Definition 7.1.1, p. 13. The tensor-power presentations
`P(a)` of a constant presentation are constant. -/
theorem blocks_isConstant (U : ConstPresentation) (a : ℕ) :
    IsConstantPresentation U.A (U.U.blocks a) := by
  intro t
  obtain ⟨x, hx⟩ := U.const (finProdFinEquiv.symm t).2
  refine ⟨x, ?_⟩
  simp only [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X, hx]

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The constant presentation `P(a)` on `a + 1` blocks. -/
@[expose] def blocks (U : ConstPresentation) (a : ℕ) : ConstPresentation where
  A := U.A
  e := (a + 1) * U.e
  U := U.U.blocks a
  const := U.blocks_isConstant a

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The constant presentation indexed by a generating set. -/
@[expose] def stage (A : SmoothZ) (V : generatingSets A.obj) : ConstPresentation where
  A := A
  e := V.val.card
  U := _root_.Masullo.ADII.Affine.stage A V
  const := isConstantPresentation_stage A V

/-- Paper: ADII Conjecture 10.8.1, p. 43. The empty presentation `(S ⊗ A, 0)` of `S ⊗ A`. For
`A = ℤ` it is the presentation `(S, 0)` of the point. -/
@[expose] def empty (A : SmoothZ) (U₀ : ToricPresentation 0 (S ⊗[ℤ] A.obj)) :
    ConstPresentation where
  A := A
  e := 0
  U := U₀
  const i := i.elim0

end ConstPresentation

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity of `A` acts identically on `S ⊗ A`. -/
theorem tensorMap_id_apply (A : SmoothZ) (x : S ⊗[ℤ] A.obj) :
    Algebra.TensorProduct.map (AlgHom.id S S) (𝟙 A : A ⟶ A).hom.hom.toIntAlgHom x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul p y =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- Paper: ADII §10.8 (opening), p. 43; Definition 7.1.1, p. 13. A simplex map or labelled
substitution between constant presentations: an algebra map `φ : A → A'` and a relabelling
`v` of the variables with `(S ⊗ φ)(ε(T_i)) = ε'(T_{v(i)})`. -/
@[ext] structure LabelledMap (U V : ConstPresentation) where
  /-- The map of smooth `ℤ`-algebras. -/
  φ : U.A ⟶ V.A
  /-- The relabelling of the variables. -/
  v : Fin U.e → Fin V.e
  /-- Compatibility with the evaluations. -/
  eval_eq : ∀ i : Fin U.e,
    Algebra.TensorProduct.map (AlgHom.id S S) φ.hom.hom.toIntAlgHom (U.U.ε (MvPolynomial.X i)) =
      V.U.ε (MvPolynomial.X (v i))

/-- Paper: Complete §I.3.2.1. The labelling which applies `v` inside every block. -/
@[expose] def blockLabels {e k : ℕ} (v : Fin e → Fin k) (a : ℕ) (t : Fin ((a + 1) * e)) :
    Fin ((a + 1) * k) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)

section BlockHelpers

private theorem blockIndex_id' {e : ℕ} (a : SimplexCategory) :
    ToricPresentation.blockIndex (e := e) (SimplexCategory.Hom.toOrderHom (𝟙 a)) = _root_.id := by
  funext t
  simp only [ToricPresentation.blockIndex, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
    id_eq, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem blockIndex_comp' {e : ℕ} {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    ToricPresentation.blockIndex (e := e) (SimplexCategory.Hom.toOrderHom (f ≫ g)) =
      ToricPresentation.blockIndex g.toOrderHom ∘ ToricPresentation.blockIndex f.toOrderHom := by
  funext t
  simp only [Function.comp_apply, ToricPresentation.blockIndex, Equiv.symm_apply_apply,
    SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]

private theorem blockLabels_blockIndex' {e k : ℕ} (v : Fin e → Fin k) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    blockLabels v b ∘ ToricPresentation.blockIndex f =
      ToricPresentation.blockIndex f ∘ blockLabels v a := by
  funext t
  simp only [Function.comp_apply, blockLabels, ToricPresentation.blockIndex,
    Equiv.symm_apply_apply]

private theorem blockLabels_id' {e : ℕ} (a : ℕ) :
    blockLabels (_root_.id : Fin e → Fin e) a = _root_.id := by
  funext t
  simp only [blockLabels, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem blockLabels_comp' {e k l : ℕ} (v : Fin e → Fin k) (w : Fin k → Fin l) (a : ℕ) :
    blockLabels (w ∘ v) a = blockLabels w a ∘ blockLabels v a := by
  funext t
  simp only [Function.comp_apply, blockLabels, Equiv.symm_apply_apply]

private theorem blocks_eval_X' {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (a : ℕ) (t : Fin ((a + 1) * e)) :
    (U.blocks a).ε (MvPolynomial.X t) = U.ε (MvPolynomial.X (finProdFinEquiv.symm t).2) := by
  simp only [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X]

private theorem labelMap_value' {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    (W.val.equivFin.symm (labelMap f V W hw i)).val = f.hom.hom (V.val.equivFin.symm i).val :=
  congrArg Subtype.val (Equiv.symm_apply_apply _ _)

private theorem labelMap_id_comp' {A : SmoothZ} (V W Z : generatingSets A.obj)
    (hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val)
    (hz : ∀ x ∈ W.val, (𝟙 A : A ⟶ A).hom.hom x ∈ Z.val)
    (hvz : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ Z.val) :
    labelMap (𝟙 A) V Z hvz = labelMap (𝟙 A) W Z hz ∘ labelMap (𝟙 A) V W hw := by
  funext i
  apply Z.val.equivFin.symm.injective
  apply Subtype.ext
  rw [Function.comp_apply, labelMap_value', labelMap_value', labelMap_value']
  rfl

end BlockHelpers

namespace LabelledMap

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity labelled substitution. -/
@[expose] def id (U : ConstPresentation) : LabelledMap U U where
  φ := 𝟙 U.A
  v := _root_.id
  eval_eq i := by
    obtain ⟨a, ha⟩ := U.const i
    simp only [ha, _root_.id, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Composition of labelled substitutions. -/
@[expose] def comp {U V W : ConstPresentation} (g : LabelledMap V W) (f : LabelledMap U V) :
    LabelledMap U W where
  φ := f.φ ≫ g.φ
  v := g.v ∘ f.v
  eval_eq i := by
    obtain ⟨a, ha⟩ := U.const i
    have hf := f.eval_eq i
    have hg := g.eval_eq (f.v i)
    rw [ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hf ⊢
    change (1 : S) ⊗ₜ[ℤ] g.φ.hom.hom (f.φ.hom.hom a) = W.U.ε (MvPolynomial.X (g.v (f.v i)))
    rw [← hg, ← hf, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The substitution `T_i ↦ T_{v(i)}` of polynomial
algebras. -/
@[expose] def toRingHom {U V : ConstPresentation} (g : LabelledMap U V) : P[U.e] →+* P[V.e] :=
  (MvPolynomial.rename g.v (R := S)).toRingHom

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The simplex map `P(a) → P(b)` attached to
a monotone `f : [a] → [b]`, the substitution `T_{j,v} ↦ T_{f(j),v}`. Only order-preserving
`f` arise as simplex maps; a non-monotone relabelling such as `i ↦ i.rev` on two blocks is
not a composite of the blockwise substitutions and simplex operators of Definition 7.1.1. -/
@[expose] def block (U : ConstPresentation) {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    LabelledMap (U.blocks a) (U.blocks b) where
  φ := 𝟙 U.A
  v := ToricPresentation.blockIndex (e := U.e) f
  eval_eq t := (tensorMap_id_apply U.A _).trans (U.U.blockIndex_eval f t).symm

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The identity simplex gives the identity map. -/
theorem block_id (U : ConstPresentation) (a : SimplexCategory) :
    block U (SimplexCategory.Hom.toOrderHom (𝟙 a)) = LabelledMap.id (U.blocks a.len) := by
  exact LabelledMap.ext rfl (blockIndex_id' a)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. Simplex maps compose. -/
theorem block_comp (U : ConstPresentation) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    block U (SimplexCategory.Hom.toOrderHom (f ≫ g)) =
      (block U g.toOrderHom).comp (block U f.toOrderHom) := by
  exact LabelledMap.ext (Category.comp_id _).symm (blockIndex_comp' f g)

/-- Paper: Complete §I.3.2.1. A labelled substitution acts on the tensor-power presentations
by relabelling every block. -/
@[expose] def onBlocks {U V : ConstPresentation} (g : LabelledMap U V) (a : ℕ) :
    LabelledMap (U.blocks a) (V.blocks a) where
  φ := g.φ
  v := blockLabels g.v a
  eval_eq t := by
    have h1 := blocks_eval_X' U.U a t
    have h2 := blocks_eval_X' V.U a (blockLabels g.v a t)
    have h3 : (finProdFinEquiv.symm (blockLabels g.v a t)).2 = g.v (finProdFinEquiv.symm t).2 := by
      simp only [blockLabels, Equiv.symm_apply_apply]
    rw [h3] at h2
    exact (congrArg (Algebra.TensorProduct.map (AlgHom.id S S) g.φ.hom.hom.toIntAlgHom) h1).trans
      ((g.eval_eq _).trans h2.symm)

/-- Paper: Complete §I.3.2.1. Relabelling every block commutes with the simplex maps. -/
theorem onBlocks_block {U V : ConstPresentation} (g : LabelledMap U V) {a b : ℕ}
    (f : Fin (a + 1) →o Fin (b + 1)) :
    (g.onBlocks b).comp (block U f) = (block V f).comp (g.onBlocks a) := by
  refine LabelledMap.ext ?_ (blockLabels_blockIndex' g.v f)
  change 𝟙 U.A ≫ g.φ = g.φ ≫ 𝟙 V.A
  rw [Category.id_comp, Category.comp_id]

/-- Paper: Complete §I.3.2.1. The identity relabels every block identically. -/
theorem onBlocks_id (U : ConstPresentation) (a : ℕ) :
    (LabelledMap.id U).onBlocks a = LabelledMap.id (U.blocks a) := by
  exact LabelledMap.ext rfl (blockLabels_id' a)

/-- Paper: Complete §I.3.2.1. Relabelling every block is compatible with composition. -/
theorem onBlocks_comp {U V W : ConstPresentation} (f : LabelledMap U V) (g : LabelledMap V W)
    (a : ℕ) : (g.comp f).onBlocks a = (g.onBlocks a).comp (f.onBlocks a) := by
  exact LabelledMap.ext rfl (blockLabels_comp' f.v g.v a)

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The labelled substitution attached to an algebra map
`f : A → B` and a target generating set containing the images of the source labels. -/
@[expose] def ofAlgHom {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    LabelledMap (ConstPresentation.stage A V) (ConstPresentation.stage B W) where
  φ := f
  v := labelMap f V W hw
  eval_eq := stage_eval_labelMap f V W hw

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity of a generating set gives the identity. -/
theorem ofAlgHom_id {A : SmoothZ} (V : generatingSets A.obj)
    (hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ V.val) :
    ofAlgHom (𝟙 A) V V hw = LabelledMap.id _ := by
  refine LabelledMap.ext rfl ?_
  funext i
  change V.val.equivFin (V.val.equivFin.symm i) = i
  exact Equiv.apply_symm_apply _ _

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Inclusions of generating sets compose. -/
theorem ofAlgHom_id_comp {A : SmoothZ} (V W Z : generatingSets A.obj)
    (hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val)
    (hz : ∀ x ∈ W.val, (𝟙 A : A ⟶ A).hom.hom x ∈ Z.val)
    (hvz : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ Z.val) :
    ofAlgHom (𝟙 A) V Z hvz = (ofAlgHom (𝟙 A) W Z hz).comp (ofAlgHom (𝟙 A) V W hw) := by
  exact LabelledMap.ext (Category.comp_id _).symm (labelMap_id_comp' V W Z hw hz hvz)

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The map from the empty presentation. -/
@[expose] def fromEmpty (U : ConstPresentation) (U₀ : ToricPresentation 0 (S ⊗[ℤ] U.A.obj)) :
    LabelledMap (ConstPresentation.empty U.A U₀) U where
  φ := 𝟙 U.A
  v := Fin.elim0
  eval_eq i := i.elim0

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. Adjoining a redundant variable: a presentation `V`
with one more variable `T_e` whose other variables have the values of those of `U`, and the
labelled substitution `T_i ↦ T_i`. -/
@[expose] def addVariable (U : ConstPresentation)
    (V : ToricPresentation (U.e + 1) (S ⊗[ℤ] U.A.obj)) (hV : IsConstantPresentation U.A V)
    (hv : ∀ i, U.U.ε (MvPolynomial.X i) = V.ε (MvPolynomial.X (Fin.castSucc i))) :
    LabelledMap U ⟨U.A, U.e + 1, V, hV⟩ where
  φ := 𝟙 U.A
  v := Fin.castSucc
  eval_eq i := (tensorMap_id_apply U.A _).trans (hv i)

end LabelledMap

/-- Paper: Complete Definition I.1.6.4.1, p. 45; §10.8 (opening), p. 43. An arrow
`(A,V,[a]) → (B,W,[b])` of the literal stage diagram of Definition 7.1.1: an algebra map
`f : A → B` sending the finite generating subset `V` into `W`, together with a simplex map
`θ : [a] → [b]`. Its realization on polynomial presentations is `StageArrow.asMap`: the same
substitution in every block followed by the simplex map. -/
structure StageArrow {A B : SmoothZ} (V : generatingSets A.obj)
    (W : generatingSets B.obj) (a b : SimplexCategory) where
  /-- The map of smooth `ℤ`-algebras. -/
  f : A ⟶ B
  /-- The labels of `V` are sent into `W`. -/
  hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val
  /-- The simplex map. -/
  θ : a ⟶ b

/-- Paper: Complete Definition I.1.6.4.1, p. 45; Equation (I.1.6.1.2), p. 32. The labelled map
`P_V(a) → P_W(b)` realizing a stage arrow: the substitution `ofAlgHom f` in every block,
followed by the simplex map `θ`. -/
@[expose] def StageArrow.asMap {A B : SmoothZ} {V : generatingSets A.obj}
    {W : generatingSets B.obj} {a b : SimplexCategory}
    (g : StageArrow (A := A) (B := B) V W a b) :
    LabelledMap ((ConstPresentation.stage A V).blocks a.len)
      ((ConstPresentation.stage B W).blocks b.len) :=
  (LabelledMap.block (ConstPresentation.stage B W) g.θ.toOrderHom).comp
    ((LabelledMap.ofAlgHom g.f V W g.hw).onBlocks a.len)

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Non-vacuity of `StageArrow`: every object `(A,V,[a])`
has an identity arrow. -/
theorem stageArrow_id (A : SmoothZ) (V : generatingSets A.obj) (a : SimplexCategory) :
    Nonempty (StageArrow (A := A) (B := A) V V a a) :=
  ⟨⟨𝟙 A, fun _ h => h, 𝟙 a⟩⟩

/-- Paper: ADII Conjecture 10.8.1(1),(3), p. 43. Joint non-vacuity of the point tests: there are
an empty presentation `U₀` of the point `S ⊗ ℤ` and a constant one-variable presentation `V`
of the point with the label `T ↦ 1 ⊗ 2`, together with the labelled map from the empty
presentation to `V`. -/
theorem point_pair :
    ∃ (U₀ : ToricPresentation 0 (S ⊗[ℤ] pointZ.obj))
      (V : ToricPresentation 1 (S ⊗[ℤ] pointZ.obj)) (hV : IsConstantPresentation pointZ V),
      V.ε (MvPolynomial.X 0) = (1 : S) ⊗ₜ[ℤ] (2 : pointZ.obj) ∧
      Nonempty (LabelledMap (ConstPresentation.empty pointZ U₀)
        ⟨pointZ, 1, V, hV⟩) := by
  have onto : ∀ {n : ℕ} (f : P[n] →ₐ[S] S ⊗[ℤ] pointZ.obj), Function.Surjective f := by
    intro n f x
    let e : (S ⊗[ℤ] pointZ.obj) ≃ₐ[S] S := Algebra.TensorProduct.rid ℤ S S
    refine ⟨algebraMap S P[n] (e x), ?_⟩
    apply e.injective
    rw [f.commutes, e.commutes, Algebra.algebraMap_self_apply]
  have sm : Algebra.Smooth S (S ⊗[ℤ] pointZ.obj) := by
    have : Algebra.Smooth ℤ pointZ.obj := pointZ.property
    infer_instance
  obtain ⟨U₀, _⟩ :=
    ToricPresentation.exists_of_eval (e := 0) sm (MvPolynomial.aeval fun _ => 0) (onto _)
  obtain ⟨V, hV⟩ := ToricPresentation.exists_of_eval (e := 1) sm
    (MvPolynomial.aeval fun _ => (1 : S) ⊗ₜ[ℤ] (2 : pointZ.obj)) (onto _)
  have hc : IsConstantPresentation pointZ V := fun i => ⟨2, by rw [hV, MvPolynomial.aeval_X]⟩
  refine ⟨U₀, V, hc, ?_, ⟨LabelledMap.fromEmpty ⟨pointZ, 1, V, hc⟩ U₀⟩⟩
  rw [hV, MvPolynomial.aeval_X]

end Masullo.ADII.Hab
