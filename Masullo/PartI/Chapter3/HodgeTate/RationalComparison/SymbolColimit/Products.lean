module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.Labels
import Mathlib.Algebra.Group.Submonoid.Membership

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

A generating set generates the algebra, so at a fixed stage the
coefficients of forms are linear combinations of monomials in the
labels. We handle surjectivity using just generation by the corresponding
cohomology classes. No formula on transitions is an input.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolColimit

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
open TangentNerve (label cotangentLabel)

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "B[" m "," A "]" => (k[m] ⊗[ℤ] (ObjectProperty.FullSubcategory.obj A : CommRingCat))
local notation "Forms[" m "," A "," n "]" => (⋀[B[m,A]]^n Ω[B[m,A]⁄k[m]])
local notation "F[" ν "," A "]" => (Masullo.ADII.Hab.stages (enlargedData ν) A)
local notation "L[" ν "," A "," W "," n "]" =>
  (Masullo.System.limit (ToricPresentation.GνSystem (ToricPresentation.blocks (stage A W) n) ν))
local notation "H[" ν "," A "," W "," m "," n "]" =>
  (Functor.obj (cohomology m n) (Functor.obj F[ν,A] W) : ModuleCat k[m])
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "t[" m "]" => (algebraMap S Habiro (cycl m))
local notation "K[" ν "," A "," hm "]" =>
  (bockstein (algebraMap S Habiro (cycl _)) E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl _)))
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "T[" ν "," A "," m "," hm "," n "]" =>
  (HomologicalComplex.X (Functor.obj G[m] K[ν,A,hm]) (n : ℤ) : ModuleCat k[m])
local notation "e[" ν "," m "]" => PowerDescent.exponent ν m

section Products

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m] (n : ℕ)

/-- The field-linear span of classes of products with monomial coefficients.
It is defined directly in the cohomology of the one completed stage. -/
def productSpan : Submodule k[m] H[ν,A,W,m,n] :=
  Submodule.span k[m] { y | ∃ j u l, Edges ν A W m n j u ∧
    Represents ((fibre m).obj (F[ν,A].obj W)) n
      (reduce m (F[ν,A].obj W) n (weightedProduct ν A W m n j u l)) y }

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 77–78. A calculation
at one fixed generating set. The coefficient formula is needed only on
monomials. Our application uses only stages containing a label for one. -/
@[expose] def StageCalculation : Prop :=
  ∃ φ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,W,m,n], ProductRule ν A W m n φ

/-- The empty list recovers the prescribed calculation on single labels. -/
theorem StageCalculation.labels (h : StageCalculation ν A W m n) :
    ∃ φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,W,m,n], Function.Injective φ ∧ LabelRule ν A W m n φ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.toLinearMap, φ.injective, fun j => ?_⟩
  obtain ⟨u, hu, hr⟩ := hφ j
  refine ⟨u, hu, ?_⟩
  have h := hr []
  rw [weightedProduct, weightedForm, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
    one_mul, one_smul] at h
  exact h

/-- A coefficient-linear equivalence needs only the single-label formula.
Here the coefficient action on stage cohomology is specified on reduced
representatives by multiplication at the initial vertex. -/
theorem stageCalculation_of_linear [Module B[m,A] H[ν,A,W,m,n]]
    [IsScalarTower k[m] B[m,A] H[ν,A,W,m,n]]
    (φ : Forms[m,A,n] ≃ₗ[B[m,A]] H[ν,A,W,m,n])
    (hφ : LabelRule ν A W m n (φ.toLinearMap.restrictScalars k[m]))
    (hact : ∀ (i : Fin W.val.card) (a : L[ν,A,W,n]) (y : H[ν,A,W,m,n]),
      Represents ((fibre m).obj (F[ν,A].obj W)) n (reduce m (F[ν,A].obj W) n a) y →
      Represents ((fibre m).obj (F[ν,A].obj W)) n
        (reduce m (F[ν,A].obj W) n (labelPower ν A W n e[ν,m] 0 i * a))
        (label k[m] A W i • y)) :
    StageCalculation ν A W m n := by
  refine ⟨φ.restrictScalars k[m], fun j => ?_⟩
  obtain ⟨u, hu, hr⟩ := hφ j
  refine ⟨u, hu, fun l => ?_⟩
  induction l with
  | nil =>
    rw [weightedProduct, weightedForm, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      one_mul, one_smul]
    exact hr
  | cons i l ih =>
    rw [weightedProduct, weightedForm, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      mul_assoc, mul_smul, LinearEquiv.restrictScalars_apply, map_smul]
    exact hact i _ _ ih

end Products

section Generation

attribute [local instance high] Ring.toIntAlgebra

variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m] (n : ℕ)

private theorem monomial (a : A.obj) (ha : a ∈ Submonoid.closure (W.val : Set A.obj)) :
    ∃ l : List (Fin W.val.card), (l.map (label k[m] A W)).prod = (1 : k[m]) ⊗ₜ[ℤ] a := by
  induction ha using Submonoid.closure_induction_left with
  | one => exact ⟨[], Algebra.TensorProduct.one_def⟩
  | mul_left x hx y _ hy =>
    obtain ⟨l, hl⟩ := hy
    let i := W.val.equivFin ⟨x, hx⟩
    have hi : label k[m] A W i = (1 : k[m]) ⊗ₜ[ℤ] x := by simp only [label, i, Equiv.symm_apply_apply]
    exact ⟨i :: l, by rw [List.map_cons, List.prod_cons, hi, hl,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩

private theorem coefficient_mem (N : Submodule k[m] Forms[m,A,n]) (ω : Forms[m,A,n])
    (h : ∀ l : List (Fin W.val.card), (l.map (label k[m] A W)).prod • ω ∈ N)
    (b : B[m,A]) : b • ω ∈ N := by
  refine tensor_mem A m n N ω (fun a => ?_) b
  let ι : A.obj →ₐ[ℤ] B[m,A] := Algebra.TensorProduct.includeRight
  change ι a • ω ∈ N
  have ha : a ∈ Submodule.span ℤ (Submonoid.closure (W.val : Set A.obj) : Set A.obj) := by
    rw [← Algebra.adjoin_eq_span, W.property]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := monomial A W m x hx
    rw [← show (l.map (label k[m] A W)).prod = ι x from hl]
    exact h l
  | zero => rw [map_zero, zero_smul]; exact N.zero_mem
  | add _ _ _ _ hx hy => rw [map_add, add_smul]; exact N.add_mem hx hy
  | smul z x _ hx =>
    rw [map_zsmul, smul_assoc]
    exact N.smul_of_tower_mem z hx

/-- At a stage containing a label for one the monomial forms span over
the field, even when the single-label forms have proper span. -/
theorem weightedForm_mem (hW : 1 ∈ W.val) (N : Submodule k[m] Forms[m,A,n])
    (h : ∀ j l, weightedForm A W m n j l ∈ N) (x : Forms[m,A,n]) : x ∈ N := by
  refine forms_mem A m n W N (fun j b => coefficient_mem A W m n N _ (fun l => ?_) b) x
  let i := W.val.equivFin ⟨1, hW⟩
  have hi : label k[m] A W i = 1 := by
    simp only [label, i, Equiv.symm_apply_apply, Algebra.TensorProduct.one_def]
  simpa only [weightedForm, stageForm, Fin.cons_zero, Fin.cons_succ, hi, one_smul] using!
    h (Fin.cons i j) l

/-- With one among the labels, equality on weighted forms detects
equality of linear maps into any module over the field. -/
theorem weightedForm_ext (hW : 1 ∈ W.val) {Y : Type} [AddCommGroup Y] [Module k[m] Y]
    (φ ψ : Forms[m,A,n] →ₗ[k[m]] Y)
    (h : ∀ j l, φ (weightedForm A W m n j l) = ψ (weightedForm A W m n j l)) :
    φ = ψ := by
  exact LinearMap.ext (weightedForm_mem A W m n hW (LinearMap.eqLocus φ ψ) h)

/-- The fixed-stage equivalence with its polynomial formula implies generation. -/
theorem StageCalculation.span (ν : Enlargement) (hW : 1 ∈ W.val) (h : StageCalculation ν A W m n) :
    productSpan ν A W m n = ⊤ := by
  obtain ⟨φ, hφ⟩ := h
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := φ.surjective y
  refine weightedForm_mem A W m n hW ((productSpan ν A W m n).comap φ.toLinearMap) ?_ x
  intro j l
  obtain ⟨u, hu, hr⟩ := hφ j
  exact Submodule.subset_span ⟨j, u, l, hu, hr l⟩

end Generation

section Surjectivity

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 78. Compatibility
of arbitrary choices of fixed-stage equivalences follows from their
polynomial representatives at just the two stages involved. -/
theorem ProductRule.transition (hm : 1 < m) (n : ℕ) {V W : generatingSets A.obj}
    (hV : 1 ∈ V.val) (f : V ⟶ W)
    {φ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,V,m,n]} {ψ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,W,m,n]}
    (hφ : ProductRule ν A V m n φ) (hψ : ProductRule ν A W m n ψ) :
    ((cohomology m n).map (F[ν,A].map f)).hom.comp φ.toLinearMap = ψ.toLinearMap :=
  weightedForm_ext A V m n hV _ _ (transition_weighted ν A f hm n φ ψ hφ hψ)

/-- Multiplying the initial coefficient repeatedly before specialization
agrees with the coefficient action on the common Bockstein quotient. -/
theorem weightedProduct_lift (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj)
    (j : Fin (n+1) → Fin W.val.card) (u : Fin n → L[ν,A,W,n]) (hu : Edges ν A W m n j u)
    (l : List (Fin W.val.card)) :
    ∃ x : decalageCycles t[m] E[ν,A] n,
      x.val = stageClass ν A W n (weightedProduct ν A W m n j u l) ∧
      symbolFormMap ν A hm n (weightedForm A W m n j l) = (1 : k[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel t[m] E[ν,A] n) x) := by
  induction l with
  | nil =>
    rw [weightedProduct, weightedForm, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      one_mul, one_smul]
    exact product_lift ν A hm n W j u hu
  | cons i l ih =>
    obtain ⟨x, hx, he⟩ := ih
    obtain ⟨y, hy, hc⟩ := symbolAction_mk ν A hm W n i (PowerDescent.exponent_spec ν m)
      _ x hx
    have hp : weightedProduct ν A W m n j u (i :: l) =
        labelPower ν A W n e[ν,m] 0 i * weightedProduct ν A W m n j u l := by
      rw [weightedProduct, List.map_cons, List.prod_cons, mul_assoc]
      rfl
    have hf : weightedForm A W m n j (i :: l) = label k[m] A W i • weightedForm A W m n j l := by
      rw [weightedForm, List.map_cons, List.prod_cons, mul_smul]
      rfl
    refine ⟨y, by rw [hp]; exact hy, ?_⟩
    rw [hf, symbolFormMap_smul, he]
    exact hc

/-- A fixed-stage equivalence with the polynomial rule factors the
global comparison on every form as soon as the stage contains one. -/
theorem ProductRule.fromStage_comp (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj)
    (hW : 1 ∈ W.val) {φ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,W,m,n]}
    (hφ : ProductRule ν A W m n φ) :
    (fromStage ν A hm n W).comp φ.toLinearMap = symbolFormMap ν A hm n := by
  refine weightedForm_ext A W m n hW _ _ fun j l => ?_
  obtain ⟨u, hu, hr⟩ := hφ j
  obtain ⟨x, hx, hθ⟩ := weightedProduct_lift ν A hm n W j u hu l
  exact (fromStage_mk ν A hm n W _ x hx _ (hr l)).trans hθ.symm

/-- All cohomology classes in the polynomial span land in the image of
the comparison, with no assumption on any stage computation. -/
theorem productSpan_le (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) :
    productSpan ν A W m n ≤ (LinearMap.range (symbolFormMap ν A hm n)).comap
      (fromStage ν A hm n W) := by
  rw [productSpan, Submodule.span_le]
  rintro y ⟨j, u, l, hu, hy⟩
  obtain ⟨x, hx, hθ⟩ := weightedProduct_lift ν A hm n W j u hu l
  exact ⟨weightedForm A W m n j l, hθ.trans (fromStage_mk ν A hm n W _ x hx y hy).symm⟩

/-- Every class is represented at a stage containing a label for one. -/
theorem fromStage_surjective_one (hm : 1 < m) (n : ℕ) (x : T[ν,A,m,hm,n]) :
    ∃ W : generatingSets A.obj, 1 ∈ W.val ∧
      ∃ y : H[ν,A,W,m,n], fromStage ν A hm n W y = x := by
  classical
  obtain ⟨V, y, hy⟩ := fromStage_surjective ν A hm n x
  have h : V.val ⊆ insert 1 V.val := Finset.subset_insert _ _
  let W : generatingSets A.obj := ⟨insert 1 V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono h))⟩
  let f : V ⟶ W := homOfLE h
  exact ⟨W, Finset.mem_insert_self _ _, _, (fromStage_transition ν A hm n f y).trans hy⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. For surjectivity only
generation is needed on the cofinal family containing one. -/
theorem surjective_of_span (hm : 1 < m) (n : ℕ)
    (h : ∀ W : generatingSets A.obj, 1 ∈ W.val → productSpan ν A W m n = ⊤) :
    Function.Surjective (symbolFormMap ν A hm n) := by
  intro x
  obtain ⟨W, hW, y, rfl⟩ := fromStage_surjective_one ν A hm n x
  exact productSpan_le ν A hm n W (show y ∈ productSpan ν A W m n by rw [h W hW]; trivial)

end Surjectivity

end Masullo.ADII.Hab.SymbolColimit
