module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.Fibre
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Labels

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

The fixed-stage label rule alone implies injectivity. A single stage
contains the finitely many labels needed to express a form, including
its coefficients. On their span we prove compatibility with transition
maps using the actual substitution and regularity before reduction.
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

section Symbols

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj)
    (m : ℕ) [NeZero m] (n : ℕ)

/-- The form underlying `labelForm`, in natural degree. -/
@[expose] def stageForm (j : Fin (n+1) → Fin W.val.card) : Forms[m,A,n] :=
  label k[m] A W (j 0) • exteriorPower.ιMulti B[m,A] n
    (fun i => cotangentLabel k[m] A W (j i.succ))

/-- The prescribed divided differences in the completed stage, before reduction. -/
@[expose] def Edges (j : Fin (n+1) → Fin W.val.card) (u : Fin n → L[ν,A,W,n]) : Prop :=
  let Y := labelPower ν A W n e[ν,m]
  let U := (stage A W).blocks n
  ∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
    Y i.succ (j i.succ) - Y i.castSucc (j i.succ)

/-- The integral product whose class is specified by the label rule. -/
@[expose] def product (j : Fin (n+1) → Fin W.val.card) (u : Fin n → L[ν,A,W,n]) :
    L[ν,A,W,n] :=
  labelPower ν A W n e[ν,m] 0 (j 0) * ∏ i, u i

/-- A fixed-stage calculation on single labels. No other stages appear here. -/
@[expose] def LabelRule (φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,W,m,n]) : Prop :=
  ∀ j, ∃ u, Edges ν A W m n j u ∧
    Represents ((fibre m).obj (F[ν,A].obj W)) n
      (reduce m (F[ν,A].obj W) n (product ν A W m n j u)) (φ (stageForm A W m n j))

/-- Multiplication by a monomial in the initial vertex labels. The empty
list gives exactly the single-label convention of `symbolMap_label`. -/
@[expose] def weightedProduct (j : Fin (n+1) → Fin W.val.card) (u : Fin n → L[ν,A,W,n])
    (l : List (Fin W.val.card)) : L[ν,A,W,n] :=
  (l.map (labelPower ν A W n e[ν,m] 0)).prod * product ν A W m n j u

/-- The form with the same extra factors in its coefficient. -/
@[expose] def weightedForm (j : Fin (n+1) → Fin W.val.card) (l : List (Fin W.val.card)) :
    Forms[m,A,n] :=
  (l.map (label k[m] A W)).prod • stageForm A W m n j

/-- The polynomial representative rule for a given fixed-stage equivalence,
including all monomials in the initial labels. -/
@[expose] def ProductRule (φ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,W,m,n]) : Prop :=
  ∀ j, ∃ u, Edges ν A W m n j u ∧ ∀ l : List (Fin W.val.card),
    Represents ((fibre m).obj (F[ν,A].obj W)) n
      (reduce m (F[ν,A].obj W) n (weightedProduct ν A W m n j u l))
      (φ (weightedForm A W m n j l))

end Symbols

section Comparison

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Send a fixed-stage class into the specialized Bockstein term by
the actual cocone map and the inverse of the representative comparison. -/
def fromStage (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) : H[ν,A,W,m,n] →ₗ[k[m]] T[ν,A,m,hm,n] :=
  ((cohomology m n).map (colimit.ι F[ν,A] W) ≫ (comparison ν A hm n).choose.inv).hom

/-- The cocone maps to the Bockstein term are jointly surjective. -/
theorem fromStage_surjective (hm : 1 < m) (n : ℕ) (x : T[ν,A,m,hm,n]) :
    ∃ W, ∃ y : H[ν,A,W,m,n], fromStage ν A hm n W y = x := by
  have := generatingSets_filtered A
  let ρ := (comparison ν A hm n).choose
  obtain ⟨W, y, hy⟩ := exists_stage F[ν,A] m n (ρ.hom x)
  exact ⟨W, y, (congrArg ρ.inv hy).trans (ModuleCat.inv_hom_apply ρ x)⟩

/-- Transition followed by passage to the common Bockstein term. -/
theorem fromStage_transition (hm : 1 < m) (n : ℕ) {V W : generatingSets A.obj} (f : V ⟶ W)
    (x : H[ν,A,V,m,n]) :
    fromStage ν A hm n W ((cohomology m n).map (F[ν,A].map f) x) =
      fromStage ν A hm n V x := by
  let H := cohomology m n
  let ρ := (comparison ν A hm n).choose
  have h : H.map (F[ν,A].map f) ≫ H.map (colimit.ι F[ν,A] W) = H.map (colimit.ι F[ν,A] V) := by
    rw [← H.map_comp, colimit.w]
  exact congrArg ρ.inv (ConcreteCategory.congr_hom h x)

/-- A class vanishing in the Bockstein term vanishes at a finite enlargement. -/
theorem fromStage_zero (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) (x : H[ν,A,W,m,n])
    (h : fromStage ν A hm n W x = 0) :
    ∃ (Z : generatingSets A.obj) (f : W ⟶ Z), (cohomology m n).map (F[ν,A].map f) x = 0 := by
  have := generatingSets_filtered A
  let ρ := (comparison ν A hm n).choose
  apply eventually_zero F[ν,A] m n W x
  apply (ModuleCat.mono_iff_injective ρ.inv).mp inferInstance
  exact h.trans (map_zero ρ.inv.hom).symm

/-- On a specified lift the Bockstein class is computed before passing
to the colimit and extending the alternating complex by zero. -/
theorem fromStage_mk (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) (a : L[ν,A,W,n])
    (x : decalageCycles t[m] E[ν,A] n) (hx : x.val = stageClass ν A W n a)
    (y : H[ν,A,W,m,n])
    (hy : Represents ((fibre m).obj (F[ν,A].obj W)) n (reduce m (F[ν,A].obj W) n a) y) :
    fromStage ν A hm n W y = (1 : k[m]) ⊗ₜ[Habiro,zetaHom m]
      (Submodule.Quotient.mk (p := bocksteinRel t[m] E[ν,A] n) x) := by
  let ρ := (comparison ν A hm n).choose
  let ι := colimit.ι F[ν,A] W
  have h := (comparison ν A hm n).choose_spec x ((ι.app ⦋n⦌).hom a) hx
  exact (congrArg ρ.inv ((map_representative ι hy).unique h)).trans
    (ModuleCat.inv_hom_apply ρ _)

/-- The divided differences are unique already before specialization. -/
theorem Edges.unique (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) {j : Fin (n+1) → Fin W.val.card}
    {u v : Fin n → L[ν,A,W,n]} (hu : Edges ν A W m n j u) (hv : Edges ν A W m n j v) :
    u = v := by
  have ht := enlargedEnvelope_regular ((stage A W).blocks n) ν hm (isCyclOrQInt_cycl m)
  exact funext fun i => ht ((hu i).trans (hv i).symm)

/-- The explicit polynomial product is a lift for the actual comparison on forms. -/
theorem product_lift (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj) (j : Fin (n+1) → Fin W.val.card)
    (u : Fin n → L[ν,A,W,n]) (hu : Edges ν A W m n j u) :
    ∃ x : decalageCycles t[m] E[ν,A] n, x.val = stageClass ν A W n (product ν A W m n j u) ∧
      symbolFormMap ν A hm n (stageForm A W m n j) = (1 : k[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel t[m] E[ν,A] n) x) := by
  obtain ⟨v, x, hv, hx, hθ⟩ := symbolMap_label ν A hm W n j e[ν,m] (PowerDescent.exponent_spec ν m)
  have huv := Edges.unique ν A hm n W hu hv
  subst v
  exact ⟨x, hx, (symbolMap_f ν A hm n (stageForm A W m n j)).symm.trans hθ⟩

/-- On the labelled forms in a stage its comparison factors the global one. -/
theorem fromStage_label (hm : 1 < m) (n : ℕ) (W : generatingSets A.obj)
    (φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,W,m,n])
    (h : LabelRule ν A W m n φ) (j : Fin (n+1) → Fin W.val.card) :
    fromStage ν A hm n W (φ (stageForm A W m n j)) = symbolFormMap ν A hm n (stageForm A W m n j) := by
  obtain ⟨u, hu, hr⟩ := h j
  obtain ⟨x, hx, hθ⟩ := product_lift ν A hm n W j u hu
  exact (fromStage_mk ν A hm n W _ x hx _ hr).trans hθ.symm

end Comparison

section Transition

open ToricPresentation

private theorem coordinate_map {r s : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation r R} {W : ToricPresentation s R'}
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J)
    (ν : Enlargement) (e : ℕ) (i : Fin r) (j : Fin s)
    (h : g.toRingHom (MvPolynomial.X i) = MvPolynomial.X j) :
    ((enlargedData ν).map g hg).hom ((U.GνSystem ν).of (ofPν U ν (MvPolynomial.X i ^ e))) =
      (W.GνSystem ν).of (ofPν W ν (MvPolynomial.X j ^ e)) := by
  refine ((U.GνSystem ν).map_of (W.GνSystem ν) (enlargedMap g hg ν) id monotone_id
    (enlargedMap_Gν g hg ν) _).trans (congrArg (W.GνSystem ν).of (Subtype.ext ?_))
  let x := (MvPolynomial.X i ^ e : MvPolynomial (Fin r) S)
  have hu : (ofPν U ν x : Localization (commonDenominators r)) = algebraMap _ _ x :=
    U.toCommon.commutes x
  have hw : (ofPν W ν (g.toRingHom x) : Localization (commonDenominators s)) =
      algebraMap _ _ (g.toRingHom x) := W.toCommon.commutes _
  change ToricPresentation.commonMap g (ofPν U ν x) =
    (ofPν W ν (MvPolynomial.X j ^ e) : Localization (commonDenominators s))
  rw [hu, ← h, ← map_pow, hw]
  exact IsLocalization.map_eq (commonDenominators_le_comap g) x

variable (ν : Enlargement) (A : SmoothZ) {V W : generatingSets A.obj} (f : V ⟶ W)

private def reindex (i : Fin V.val.card) : Fin W.val.card :=
  labelMap (𝟙 A) V W (fun _ hx => leOfHom f hx) i

private theorem label_reindex (m : ℕ) [NeZero m] (i : Fin V.val.card) :
    label k[m] A W (reindex A f i) = label k[m] A V i := by
  simp only [label, reindex, labelMap, Equiv.symm_apply_apply]
  rfl

private theorem form_reindex (m : ℕ) [NeZero m] (n : ℕ) (j : Fin (n+1) → Fin V.val.card) :
    stageForm A W m n (reindex A f ∘ j) = stageForm A V m n j := by
  simp only [stageForm, cotangentLabel, Function.comp_apply, label_reindex]
  rfl

private theorem power_reindex (n e : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    ((F[ν,A].map f).app ⦋n⦌).hom (labelPower ν A V n e b i) =
      labelPower ν A W n e b (reindex A f i) := by
  let iA : A ⟶ A := 𝟙 A
  let hw := fun x (hx : x ∈ V.val) => leOfHom f hx
  obtain ⟨g, hg, hg', hφ⟩ := substitution_app (enlargedData ν) (stage A V) (stage A W)
    (Algebra.TensorProduct.map (AlgHom.id S S) iA.hom.hom.toIntAlgHom)
    (reindex A f) (stage_eval_labelMap (𝟙 A) V W hw) ⦋n⦌
  refine (ConcreteCategory.congr_hom hφ (labelPower ν A V n e b i)).trans ?_
  refine coordinate_map g hg ν e (finProdFinEquiv (b, i)) (finProdFinEquiv (b, reindex A f i)) ?_
  rw [hg']
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    Equiv.symm_apply_apply]

private theorem scalar_reindex (n : ℕ) (c : S) :
    ((F[ν,A].map f).app ⦋n⦌).hom ((((stage A V).blocks n).GνSystem ν).of (algebraMap S _ c)) =
      (((stage A W).blocks n).GνSystem ν).of (algebraMap S _ c) := by
  have h (Z : generatingSets A.obj) :
      algebraMap Habiro ((F[ν,A].obj Z).obj ⦋n⦌) (algebraMap S Habiro c) =
        (((stage A Z).blocks n).GνSystem ν).of (algebraMap S _ c) :=
    habiroSystem.map_of _ _ id monotone_id _ c
  exact (congrArg ((F[ν,A].map f).app ⦋n⦌).hom (h V).symm).trans
    ((((F[ν,A].map f).app ⦋n⦌).hom.commutes _).trans (h W))

private theorem product_reindex {m : ℕ} [NeZero m] (hm : 1 < m) (n : ℕ)
    (j : Fin (n+1) → Fin V.val.card) (u : Fin n → L[ν,A,V,n]) (v : Fin n → L[ν,A,W,n])
    (hu : Edges ν A V m n j u) (hv : Edges ν A W m n (reindex A f ∘ j) v) :
    ((F[ν,A].map f).app ⦋n⦌).hom (product ν A V m n j u) =
      product ν A W m n (reindex A f ∘ j) v := by
  let g : L[ν,A,V,n] →+* L[ν,A,W,n] := ((F[ν,A].map f).app ⦋n⦌).hom.toRingHom
  have hY := power_reindex ν A f n e[ν,m]
  have h (b i) : g (labelPower ν A V n e[ν,m] b i) =
      labelPower ν A W n e[ν,m] b (reindex A f i) := hY b i
  have ht : g ((((stage A V).blocks n).GνSystem ν).of (algebraMap S _ (cycl m))) =
      (((stage A W).blocks n).GνSystem ν).of (algebraMap S _ (cycl m)) :=
    scalar_reindex ν A f n (cycl m)
  have he : (fun i => g (u i)) = v := by
    refine Edges.unique ν A hm n W ?_ hv
    intro i
    have hi := congrArg g (hu i)
    rw [map_mul, ht, g.map_sub, h, h] at hi
    exact hi
  change g (product ν A V m n j u) = _
  rw [product, map_mul, map_prod, h, he]
  rfl

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Arbitrary comparisons
with the label rule commute with enlargement on the original labels. -/
theorem transition_label {m : ℕ} [NeZero m] (hm : 1 < m) (n : ℕ)
    (φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,V,m,n]) (ψ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,W,m,n])
    (hφ : LabelRule ν A V m n φ) (hψ : LabelRule ν A W m n ψ)
    (j : Fin (n+1) → Fin V.val.card) :
    (cohomology m n).map (F[ν,A].map f) (φ (stageForm A V m n j)) =
      ψ (stageForm A V m n j) := by
  obtain ⟨u, hu, hx⟩ := hφ j
  obtain ⟨v, hv, hy⟩ := hψ (reindex A f ∘ j)
  have h := map_representative (F[ν,A].map f) hx
  rw [product_reindex ν A f hm n j u v hu hv] at h
  rw [form_reindex] at hy
  exact h.unique hy

/-- The polynomial representative rule is preserved on each weighted
form by the cohomology map of the actual substitution. -/
theorem transition_weighted {m : ℕ} [NeZero m] (hm : 1 < m) (n : ℕ)
    (φ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,V,m,n]) (ψ : Forms[m,A,n] ≃ₗ[k[m]] H[ν,A,W,m,n])
    (hφ : ProductRule ν A V m n φ) (hψ : ProductRule ν A W m n ψ)
    (j : Fin (n+1) → Fin V.val.card) (l : List (Fin V.val.card)) :
    (cohomology m n).map (F[ν,A].map f) (φ (weightedForm A V m n j l)) =
      ψ (weightedForm A V m n j l) := by
  obtain ⟨u, hu, hx⟩ := hφ j
  obtain ⟨v, hv, hy⟩ := hψ (reindex A f ∘ j)
  let g : L[ν,A,V,n] →+* L[ν,A,W,n] := ((F[ν,A].map f).app ⦋n⦌).hom.toRingHom
  have hp : ((F[ν,A].map f).app ⦋n⦌).hom (weightedProduct ν A V m n j u l) =
      weightedProduct ν A W m n (reindex A f ∘ j) v (l.map (reindex A f)) := by
    have h (i) : g (labelPower ν A V n e[ν,m] 0 i) =
        labelPower ν A W n e[ν,m] 0 (reindex A f i) := power_reindex ν A f n _ 0 i
    have he : g (product ν A V m n j u) = product ν A W m n (reindex A f ∘ j) v :=
      product_reindex ν A f hm n j u v hu hv
    change g _ = _
    rw [weightedProduct, weightedProduct, map_mul, he, map_list_prod, List.map_map, List.map_map,
      show g ∘ labelPower ν A V n e[ν,m] 0 =
        labelPower ν A W n e[ν,m] 0 ∘ reindex A f from funext h]
  have hl : label k[m] A W ∘ reindex A f = label k[m] A V := funext (label_reindex A f m)
  have h := map_representative (F[ν,A].map f) (hx l)
  rw [hp] at h
  specialize hy (l.map (reindex A f))
  rw [weightedForm, List.map_map, hl, form_reindex] at hy
  exact h.unique hy

end Transition

section Spanning

attribute [local instance high] Ring.toIntAlgebra

variable (A : SmoothZ) (m : ℕ) [NeZero m] (n : ℕ)

/-- To contain all forms, a field subspace need only contain the wedges
from any one presentation with arbitrary coefficients in the algebra. -/
theorem forms_mem (V : generatingSets A.obj) (N : Submodule k[m] Forms[m,A,n])
    (h : ∀ (j : Fin n → Fin V.val.card) (b : B[m,A]),
      b • exteriorPower.ιMulti B[m,A] n (fun i => cotangentLabel k[m] A V (j i)) ∈ N)
    (x : Forms[m,A,n]) : x ∈ N := by
  suffices hh : ∀ a : B[m,A], a • x ∈ N by simpa only [one_smul] using hh 1
  have mem : x ∈ Submodule.span B[m,A] (exteriorPower.ιMulti B[m,A] n ''
      {v : Fin n → Ω[B[m,A]⁄k[m]] | Set.range v ⊆ Set.range (cotangentLabel k[m] A V)}) := by
    rw [exteriorPower.ιMulti_span_of_span _ n _ (TangentNerve.span_labels k[m] A V)]
    trivial
  induction mem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    choose j hj using fun i => hv (Set.mem_range_self i)
    intro b
    have hv : (fun i => cotangentLabel k[m] A V (j i)) = v := funext hj
    rw [← hv]
    exact h j b
  | zero => intro b; rw [smul_zero]; exact N.zero_mem
  | add _ _ _ _ hx hy => intro b; rw [smul_add]; exact N.add_mem (hx b) (hy b)
  | smul a _ _ hx => intro b; rw [← mul_smul]; exact hx _

/-- Extending the scalar test on a wedge from integral to arbitrary coefficients. -/
theorem tensor_mem (N : Submodule k[m] Forms[m,A,n]) (ω : Forms[m,A,n])
    (h : ∀ a : A.obj, ((1 : k[m]) ⊗ₜ[ℤ] a) • ω ∈ N) (b : B[m,A]) : b • ω ∈ N := by
  induction b using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[ℤ] a = c • ((1 : k[m]) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, smul_assoc]
    exact N.smul_mem c (h a)
  | add _ _ hx hy => rw [add_smul]; exact N.add_mem hx hy

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 78. Every form is a
field-linear combination of single-label forms at some finite stage. -/
theorem exists_span (x : Forms[m,A,n]) :
    ∃ V : generatingSets A.obj, 1 ∈ V.val ∧ x ∈ Submodule.span k[m] (Set.range (stageForm A V m n)) := by
  classical
  let := generatingSets_filtered A
  let P (V : generatingSets A.obj) := Submodule.span k[m] (Set.range (stageForm A V m n))
  have mono (V W : generatingSets A.obj) (f : V ⟶ W) : P V ≤ P W := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨_, form_reindex A f m n j⟩
  have hd : Directed (· ≤ ·) P := fun V W => ⟨IsFiltered.max V W,
    mono _ _ (IsFiltered.leftToMax V W), mono _ _ (IsFiltered.rightToMax V W)⟩
  have hn := (generatingSets_filtered A).nonempty
  let V := Classical.choice hn
  suffices hx : x ∈ iSup P by
    obtain ⟨U, hU⟩ := (Submodule.mem_iSup_of_directed P hd).mp hx
    have hi : U.val ⊆ insert 1 U.val := Finset.subset_insert _ _
    let W : generatingSets A.obj := ⟨insert 1 U.val,
      top_unique (U.property.symm.trans_le (Algebra.adjoin_mono hi))⟩
    exact ⟨W, Finset.mem_insert_self _ _, mono U W (homOfLE hi) hU⟩
  apply forms_mem A m n V
  intro j b
  refine tensor_mem A m n _ _ (fun a => ?_) b
  have h : V.val ⊆ insert a V.val := Finset.subset_insert _ _
  let W : generatingSets A.obj := ⟨insert a V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono h))⟩
  let f : V ⟶ W := homOfLE h
  let i := W.val.equivFin ⟨a, Finset.mem_insert_self _ _⟩
  have hi : label k[m] A W i = (1 : k[m]) ⊗ₜ[ℤ] a := by
    simp only [label, i, Equiv.symm_apply_apply]
  apply (le_iSup P W : P W ≤ iSup P)
  apply Submodule.subset_span
  refine ⟨Fin.cons i (reindex A f ∘ j), ?_⟩
  simp only [stageForm, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, hi, cotangentLabel,
    label_reindex]
  rfl

end Spanning

private theorem fromStage_span (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m] (hm : 1 < m)
    (n : ℕ) (V : generatingSets A.obj) (φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,V,m,n])
    (hφ : LabelRule ν A V m n φ) {x : Forms[m,A,n]}
    (hV : x ∈ Submodule.span k[m] (Set.range (stageForm A V m n))) :
    fromStage ν A hm n V (φ x) = symbolFormMap ν A hm n x := by
  refine LinearMap.eqOn_span (f := (fromStage ν A hm n V).comp φ)
    (g := symbolFormMap ν A hm n) ?_ hV
  rintro _ ⟨j, rfl⟩
  exact fromStage_label ν A hm n V φ hφ j

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. For injectivity it suffices
to have injective fixed-stage maps satisfying only the single-label rule.
Compatibility away from the span of those labels is unnecessary. -/
theorem injective_of_labels (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m] (hm : 1 < m)
    (n : ℕ) (h : ∀ W : generatingSets A.obj, 1 ∈ W.val →
      ∃ φ : Forms[m,A,n] →ₗ[k[m]] H[ν,A,W,m,n],
      Function.Injective φ ∧ LabelRule ν A W m n φ) :
    Function.Injective (symbolFormMap ν A hm n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨V, h1, hV⟩ := exists_span A m n x
  obtain ⟨φ, _, hφ⟩ := h V h1
  have hy := (fromStage_span ν A hm n V φ hφ hV).trans hx
  obtain ⟨W, f, hf⟩ := fromStage_zero ν A hm n V (φ x) hy
  obtain ⟨ψ, hi, hψ⟩ := h W (leOfHom f h1)
  apply hi
  rw [map_zero]
  refine Eq.trans (LinearMap.eqOn_span (f := ψ)
    (g := ((cohomology m n).map (F[ν,A].map f)).hom.comp φ) ?_ hV) hf
  rintro _ ⟨j, rfl⟩
  exact (transition_label ν A f hm n φ ψ hφ hψ j).symm

section Criterion

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Intrinsic span of classes of single-label products at a stage.
This subspace does not depend on any choice of equivalence. -/
def labelSpan (W : generatingSets A.obj) (m : ℕ) [NeZero m] (n : ℕ) :
    Submodule k[m] H[ν,A,W,m,n] :=
  Submodule.span k[m] {y | ∃ j u, Edges ν A W m n j u ∧
    Represents ((fibre m).obj (F[ν,A].obj W)) n
      (reduce m (F[ν,A].obj W) n (product ν A W m n j u)) y}

private theorem reindexed_mem (hm : 1 < m) (n : ℕ) {V W : generatingSets A.obj} (f : V ⟶ W)
    (j : Fin (n+1) → Fin V.val.card) (u : Fin n → L[ν,A,V,n]) (hu : Edges ν A V m n j u)
    (y : H[ν,A,W,m,n]) (hy : Represents ((fibre m).obj (F[ν,A].obj W)) n
      (reduce m (F[ν,A].obj W) n (((F[ν,A].map f).app ⦋n⦌).hom (product ν A V m n j u))) y) :
    y ∈ labelSpan ν A W m n := by
  let j' := reindex A f ∘ j
  choose v hv using fun i : Fin n => labelPower_difference ν A hm W n i.castSucc i.succ
    (j' i.succ) (PowerDescent.exponent_spec ν m)
  rw [product_reindex ν A f hm n j u v hu hv] at hy
  exact Submodule.subset_span ⟨j', v, hv, hy⟩

/-- The intrinsic spans of labelled cohomology classes form a subdiagram. -/
theorem labelSpan_map (hm : 1 < m) (n : ℕ) {V W : generatingSets A.obj} (f : V ⟶ W)
    {y : H[ν,A,V,m,n]} (hy : y ∈ labelSpan ν A V m n) :
    (cohomology m n).map (F[ν,A].map f) y ∈ labelSpan ν A W m n := by
  suffices h : labelSpan ν A V m n ≤
      (labelSpan ν A W m n).comap ((cohomology m n).map (F[ν,A].map f)).hom from h hy
  rw [labelSpan, Submodule.span_le]
  rintro z ⟨j, u, hu, hz⟩
  exact reindexed_mem ν A hm n f j u hu _ (map_representative (F[ν,A].map f) hz)

/-- Every value of the symbol map comes from a linear combination of
labelled classes at a single finite stage, without a stage calculation. -/
theorem exists_labelSpan (hm : 1 < m) (n : ℕ) (x : Forms[m,A,n]) :
    ∃ (W : generatingSets A.obj) (y : H[ν,A,W,m,n]),
      y ∈ labelSpan ν A W m n ∧ fromStage ν A hm n W y = symbolFormMap ν A hm n x := by
  let := generatingSets_filtered A
  obtain ⟨V, _, hx⟩ := exists_span A m n x
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    choose u hu using fun i : Fin n => labelPower_difference ν A hm V n i.castSucc i.succ
      (j i.succ) (PowerDescent.exponent_spec ν m)
    obtain ⟨z, hz, hθ⟩ := product_lift ν A hm n V j u hu
    let b := product ν A V m n j u
    have hr := (comparison ν A hm n).choose_spec z (((colimit.ι F[ν,A] V).app ⦋n⦌).hom b) hz
    obtain ⟨W, f, y, hy, he⟩ := eventually_represents F[ν,A] m n V
      (reduce m (F[ν,A].obj V) n b) _ hr
    refine ⟨W, y, reindexed_mem ν A hm n f j u hu y hy, ?_⟩
    let ρ := (comparison ν A hm n).choose
    exact (congrArg ρ.inv he).trans ((ModuleCat.inv_hom_apply ρ _).trans hθ.symm)
  | zero => exact ⟨V, 0, (labelSpan ν A V m n).zero_mem, (map_zero _).trans (map_zero _).symm⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨W, y, hy, he⟩ := ha
    obtain ⟨U, z, hz, hd⟩ := hb
    let f := IsFiltered.leftToMax W U
    let g := IsFiltered.rightToMax W U
    refine ⟨IsFiltered.max W U, _, (labelSpan ν A _ m n).add_mem
      (labelSpan_map ν A hm n f hy) (labelSpan_map ν A hm n g hz), ?_⟩
    rw [map_add, fromStage_transition, fromStage_transition, he, hd, map_add]
  | smul c _ _ ha =>
    obtain ⟨W, y, hy, he⟩ := ha
    refine ⟨W, c • y, (labelSpan ν A W m n).smul_mem c hy, ?_⟩
    rw [map_smul, he, map_smul]

private theorem common_image (hm : 1 < m) (n : ℕ) (V W : generatingSets A.obj)
    (x : H[ν,A,V,m,n]) (y : H[ν,A,W,m,n])
    (h : fromStage ν A hm n V x = fromStage ν A hm n W y) :
    ∃ (Z : generatingSets A.obj) (f : V ⟶ Z) (g : W ⟶ Z),
      (cohomology m n).map (F[ν,A].map f) x = (cohomology m n).map (F[ν,A].map g) y := by
  let := generatingSets_filtered A
  let ρ := (comparison ν A hm n).choose
  have he : (cohomology m n).map (colimit.ι F[ν,A] V) x =
      (cohomology m n).map (colimit.ι F[ν,A] W) y :=
    (ModuleCat.mono_iff_injective ρ.inv).mp inferInstance h
  let hc := isColimitOfPreserves (forget _) (cohomologyColimit F[ν,A] m n)
  exact (Types.FilteredColimit.isColimit_eq_iff _ hc (i := V) (j := W)).mp he

/-- For a single class the exact condition for membership in the image
is that it be expressible by single-label products after some enlargement.
No fixed-stage calculation is assumed. -/
theorem mem_range_iff_eventually (hm : 1 < m) (n : ℕ)
    (W : generatingSets A.obj) (y : H[ν,A,W,m,n]) :
    fromStage ν A hm n W y ∈ LinearMap.range (symbolFormMap ν A hm n) ↔
      ∃ (Z : generatingSets A.obj) (g : W ⟶ Z),
        (cohomology m n).map (F[ν,A].map g) y ∈ labelSpan ν A Z m n := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨V, z, hz, he⟩ := exists_labelSpan ν A hm n x
    obtain ⟨Z, f, g, hfg⟩ := common_image ν A hm n V W z y (he.trans hx)
    refine ⟨Z, g, ?_⟩
    rw [← hfg]
    exact labelSpan_map ν A hm n f hz
  · rintro ⟨Z, g, hy⟩
    have hle : labelSpan ν A Z m n ≤
        (LinearMap.range (symbolFormMap ν A hm n)).comap (fromStage ν A hm n Z) := by
      rw [labelSpan, Submodule.span_le]
      rintro z ⟨j, u, hu, hz⟩
      obtain ⟨x, hx, hθ⟩ := product_lift ν A hm n Z j u hu
      exact ⟨_, hθ.trans (fromStage_mk ν A hm n Z _ x hx z hz).symm⟩
    rw [← fromStage_transition ν A hm n g]
    exact hle hy

/-- Eventual generation by labelled products is necessary and sufficient
for surjectivity. The condition on the right refers solely to finite stages. -/
theorem surjective_iff_eventually (hm : 1 < m) (n : ℕ) :
    Function.Surjective (symbolFormMap ν A hm n) ↔
      ∀ (W : generatingSets A.obj) (y : H[ν,A,W,m,n]),
        ∃ (Z : generatingSets A.obj) (g : W ⟶ Z),
          (cohomology m n).map (F[ν,A].map g) y ∈ labelSpan ν A Z m n := by
  constructor
  · exact fun hs W y => (mem_range_iff_eventually ν A hm n W y).mp (hs _)
  · intro hs x
    obtain ⟨W, y, rfl⟩ := fromStage_surjective ν A hm n x
    exact (mem_range_iff_eventually ν A hm n W y).mpr (hs W y)

end Criterion

end Masullo.ADII.Hab.SymbolColimit
