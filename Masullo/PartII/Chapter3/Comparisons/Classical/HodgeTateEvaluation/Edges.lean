module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Chain
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
On successive edges the alternating evaluation is the determinant of
the velocities, hence exactly the exterior product. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateCartier TrivSqZeroExt Set.powersetCard

universe u

section Products

variable {Z R W : Type u} [CommRing Z] [CommRing R] [Algebra Z R] {n : ℕ}
local notation "b" => algebraMap Z R

/-- Values of an Alexander–Whitney monomial on one tuple, with a coefficient
at its initial vertex. -/
@[expose] def edges (a : R)
    (F : Fin n → (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M)
    (M : DividedPowerRing.{u}) (f : Points Z R n M) : M :=
  f.pt 0 a * ∏ i, F i M (f.pt i.castSucc) (f.pt i.succ)

theorem edges_natural (a : R)
    {F : Fin n → (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : ∀ i, IsPDPath (b) (F i)) : Natural (Z := Z) (edges a F) := by
  intro M N t ht f
  rw [edges, edges, map_mul, map_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    (hF i).2 M N t ht _ _ (f.near _ _))

private theorem reversed (d : Derivation Z R R)
    {F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : IsPDPath (b) F) (M : DividedPowerRing.{u}) (f : R →+* M) :
    F (infinitesimal M) (step (M := M) d f) ((inlHom M M).comp f) =
      -(inr (f (velocity F d)) : DualNumber M) := by
  let l := (inlHom M M).comp f
  let g := step (M := M) d f
  have hn : Near (b) (infinitesimal M) l g := by
    refine ⟨fun z => TrivSqZeroExt.ext rfl ?_,fun x => ?_⟩
    · change 0 = f (d (b z))
      rw [Derivation.map_algebraMap, map_zero]
    · change f x - f x ∈ M.ideal
      rw [sub_self]
      exact M.ideal.zero_mem
  have hr : Near (b) (infinitesimal M) g l :=
    ⟨fun _ => (hn.1 _).symm, fun x => by
      rw [← neg_sub]
      exact (infinitesimal M).ideal.neg_mem (hn.2 x)⟩
  have h := hF.1 _ _ _ _ hn hr
  erw [path_self _ hF, velocity_apply hF d _ l g _ (outer_step M) (fun x => by
      apply TrivSqZeroExt.ext
      · change f x = f x + f (d x) * 0
        rw [mul_zero, add_zero]
      · change f (d x) = 0 + (f (d x) * 1 + 0 * 0)
        rw [zero_add, mul_one, zero_mul, add_zero])] at h
  have he : l (velocity F d) * inr (1 : M) = (inr (f (velocity F d)) : DualNumber M) := by
    simp only [l, RingHom.comp_apply, inlHom_apply, inl_mul_inr, smul_eq_mul, mul_one]
  erw [he] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem edge_mul {A : Type u} [CommRing A] (x : DualNumber A) (y z : A) :
    -(x * (-(inr y : DualNumber A) * inl z)).snd = x.fst * y * z := by
  simp only [DualNumber.snd_mul, fst_mul, snd_inl, fst_inl, snd_neg, fst_inr,
    snd_inr, zero_mul, zero_add, mul_zero, add_zero, neg_mul, mul_neg, neg_neg, mul_assoc]

private theorem cut_edges (d : Derivation Z R R) (a : R)
    {F : Fin (n+1) → (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : ∀ i, IsPDPath (b) (F i)) :
    cut d (edges a F) = edges (Z := Z) (a * velocity (F 0) d) (Fin.tail F) := by
  funext M f
  let L := infinitesimal M
  let l := inlHom M M
  let z := ∏ i : Fin n, F i.succ M (f.pt i.castSucc) (f.pt i.succ)
  have ht : (∏ i : Fin n, F i.succ L ((f.insert d).pt i.succ.castSucc)
      ((f.insert d).pt i.succ.succ)) = l z := by
    unfold z
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ((hF i.succ).2 M L l (infinitesimal_inl M) _ _ (f.near i.castSucc i.succ)).symm
  have hh : F 0 L ((f.insert d).pt (0 : Fin (n+1)).castSucc)
      ((f.insert d).pt (0 : Fin (n+1)).succ) =
      -(inr (f.pt 0 (velocity (F 0) d)) : DualNumber M) := reversed d (hF 0) M _
  unfold cut edges
  erw [Fin.prod_univ_succ, ht, hh, map_mul]
  exact edge_mul (step (M := M) d (f.pt 0) a) (f.pt 0 (velocity (F 0) d)) z

variable [LinearOrder W] (D : W → Derivation Z R R)

/-- No normalization factor occurs in the determinant on successive edges. -/
theorem evaluate_edges (a : R)
    {F : Fin n → (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : ∀ i, IsPDPath (b) (F i)) (s : Set.powersetCard W n) :
    evaluate D n (edges a F) s = a *
      (Matrix.of fun i k => velocity (F i) (D (ofFinEmbEquiv.symm s k))).det := by
  induction n generalizing a with
  | zero =>
    rw [evaluate_zero, Matrix.det_isEmpty, edges, Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ n ih =>
    rw [evaluate_succ, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cut_edges _ _ hF, ih _ (F := Fin.tail F) (fun i => hF i.succ), Matrix.of_apply]
    have he : (Matrix.of fun i l => velocity (F i.succ)
        (D (ofFinEmbEquiv.symm (omitIndex s k) l))) =
        (Matrix.of fun i l => velocity (F i) (D (ofFinEmbEquiv.symm s l))).submatrix
          Fin.succ k.succAbove := by
      ext i l
      rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.of_apply, omitIndex_apply]
    change _ * (a * _ * (Matrix.of fun i l => velocity (F i.succ)
      (D (ofFinEmbEquiv.symm (omitIndex s k) l))).det) = _
    erw [he]
    ring

end Products

section Boundary

universe v
variable {A : Type v} {R : Type u} [CommRing R] {n : ℕ}

private def product (F : Fin n → A → A → R) (v : Fin (n+1) → A) : R :=
  ∏ i, F i (v i.castSucc) (v i.succ)

private theorem product_head (F : Fin (n+1) → A → A → R) (v : Fin (n+2) → A) :
    product F v = F 0 (v 0) (v 1) * product (fun i => F i.succ) (v ∘ Fin.succ) := by
  rw [product, Fin.prod_univ_succ]
  rfl

private theorem product_delete (F : Fin n → A → A → R) (v : Fin (n+2) → A)
    (h : ∀ i j k l, F i (v j) (v k) + F i (v k) (v l) = F i (v j) (v l)) :
    ∑ k : Fin (n+1), (-1 : R)^k.val * product F (v ∘ k.succ.succAbove) =
      product F (v ∘ Fin.succ) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
    simp only [product, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    let G (i : Fin n) := F i.succ
    let w := v ∘ Fin.succ
    have h₀ : product F (v ∘ (0 : Fin (n+2)).succ.succAbove) =
        F 0 (v 0) (w 1) * product G (w ∘ Fin.succ) := by
      rw [product_head]
      rfl
    have hs (k : Fin (n+1)) : product F (v ∘ k.succ.succ.succAbove) =
        F 0 (v 0) (w 0) * product G (w ∘ k.succ.succAbove) := by
      rw [product_head]
      have hv : (v ∘ k.succ.succ.succAbove) ∘ Fin.succ = w ∘ k.succ.succAbove :=
        funext fun i => congrArg v (Fin.succ_succAbove_succ k.succ i)
      rw [hv, Function.comp_apply, Function.comp_apply, Fin.succ_succAbove_zero,
        Fin.succ_succAbove_one, Fin.succ_succAbove_zero]
      rfl
    have ht := ih G w (fun i j k l => h i.succ j.succ k.succ l.succ)
    rw [Fin.sum_univ_succ, h₀, Fin.val_zero, pow_zero, one_mul, product_head F (v ∘ Fin.succ)]
    simp only [hs, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
      mul_left_comm ((-1 : R)^_) (F 0 (v 0) (w 0)), ← Finset.mul_sum, ht]
    change F 0 (v 0) (w 1) * _ + -(F 0 (v 0) (w 0) * _) =
      F 0 (w 0) (w 1) * product G (w ∘ Fin.succ)
    rw [← show F 0 (v 0) (w 0) + F 0 (w 0) (w 1) = F 0 (v 0) (w 1) from h 0 0 _ _]
    ring

/-- In an alternating sum on successive edges only the difference of
the initial coefficients survives. This identity applies in the PD
envelope itself as well as on test points. -/
theorem alternating_product (F : Fin n → A → A → R) (v : Fin (n+2) → A)
    (h : ∀ i j k l, F i (v j) (v k) + F i (v k) (v l) = F i (v j) (v l))
    (a : Fin (n+2) → R) :
    ∑ k : Fin (n+2), (-1 : ℤ)^k.val • (a (k.succAbove 0) *
      ∏ i, F i (v (k.succAbove i.castSucc)) (v (k.succAbove i.succ))) =
      (a 1 - a 0) * ∏ i, F i (v i.castSucc.succ) (v i.succ.succ) := by
  change ∑ k : Fin (n+2), (-1 : ℤ)^k.val •
    (a (k.succAbove 0) * product F (v ∘ k.succAbove)) =
      (a 1 - a 0) * product F (v ∘ Fin.succ)
  rw [Fin.sum_univ_succ]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_succAbove_zero,
    Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
    mul_left_comm ((-1 : R)^_) (a 0), ← Finset.mul_sum, product_delete F v h,
    add_mul, sub_eq_add_neg]

theorem coboundary_edges {Z : Type u} [CommRing Z] [Algebra Z R] (a : R)
    {F : Fin n → (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : ∀ i, IsPDPath (algebraMap Z R) (F i)) (M : DividedPowerRing.{u})
    (f : Points Z R (n+1) M) :
    coboundary (edges a F) M f = (f.pt 1 a - f.pt 0 a) *
      ∏ i, F i M (f.pt i.castSucc.succ) (f.pt i.succ.succ) :=
  alternating_product (fun i => F i M) f.pt
    (fun i j k l => (hF i).1 M _ _ _ (f.near j k) (f.near k l)) (fun i => f.pt i a)

end Boundary

section Forms

open MvPolynomial

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
    (p : ℕ) [hp : Fact p.Prime] (y : W → Z) {n : ℕ}
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "Ω" j:arg => (⋀[U]^j (KaehlerDifferential Z U))

/-- Evaluation as an actual relative Kähler form on the root algebra. -/
def evaluateForm (hz : (p : Z) = 0) (n : ℕ) : ((M : DividedPowerRing.{u}) → Points Z U n M → M) →+ Ω n :=
  (wedgeCoefficients p y hz n).symm.toLinearMap.toAddMonoidHom.comp (evaluate (partials p y hz) n)

theorem coefficients_evaluateForm (hz : (p : Z) = 0) (F : (M : DividedPowerRing.{u}) → Points Z U n M → M) :
    wedgeCoefficients p y hz n (evaluateForm p y hz n F) = evaluate (partials p y hz) n F :=
  (wedgeCoefficients p y hz n).apply_symm_apply _

/-- The chain identity on exterior powers, with the canonical partials. -/
theorem evaluateForm_coboundary (hz : (p : Z) = 0) {F : (M : DividedPowerRing.{u}) → Points Z U n M → M}
    (hF : Natural F) :
    evaluateForm p y hz (n+1) (coboundary F) = formDTo p y (partials p y hz) hz (n+1)
      (evaluateForm p y hz n F) := by
  apply (wedgeCoefficients p y hz (n+1)).injective
  rw [coefficients_evaluateForm, wedgeCoefficients_formDTo]
  change _ = dTo (partials p y hz) (n+1) (wedgeCoefficients p y hz n (evaluateForm p y hz n F))
  rw [coefficients_evaluateForm,
    evaluate_coboundary _ (root_commute p y (partials p y hz) (partials_apply p y hz)) hF]

/-- The form of a one-cocycle, specified by its velocities. -/
def edgeForm (hz : (p : Z) = 0) (F : (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M) :
    KaehlerDifferential Z U :=
  (rootKaehlerBasis p y hz).equivFun.symm (fun i => velocity F (partials p y hz i))

theorem edgeForm_repr (hz : (p : Z) = 0) (F : (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M)
    (i : W) : (rootKaehlerBasis p y hz).repr (edgeForm p y hz F) i = velocity F (partials p y hz i) :=
  congrFun ((rootKaehlerBasis p y hz).equivFun.apply_symm_apply
    (fun j => velocity F (partials p y hz j))) i

/-- Alexander–Whitney on one-cocycles gives the pure exterior product. -/
theorem evaluateForm_edges (hz : (p : Z) = 0) (a : U)
    {F : Fin n → (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M}
    (hF : ∀ i, IsPDPath (algebraMap Z U) (F i)) :
    evaluateForm p y hz n (edges a F) =
      a • exteriorPower.ιMulti U n (fun i => edgeForm p y hz (F i)) := by
  apply (wedgeCoefficients p y hz n).injective
  rw [coefficients_evaluateForm, map_smul]
  funext s
  rw [evaluate_edges _ a hF, Pi.smul_apply, smul_eq_mul, wedgeCoefficients_apply,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  refine congrArg (a * ·) (congrArg Matrix.det ?_)
  ext i k
  rw [Matrix.of_apply, Matrix.of_apply, Module.Basis.coord_apply, edgeForm_repr]

/-- With a variable initial coefficient the boundary differentiates just
that coefficient, inserting its differential on the left. -/
theorem evaluateForm_edges_boundary (hz : (p : Z) = 0) (a : U)
    {F : Fin n → (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M}
    (hF : ∀ i, IsPDPath (algebraMap Z U) (F i)) :
    evaluateForm p y hz (n+1) (coboundary (edges a F)) =
      exteriorPower.ιMulti U (n+1) (Fin.cons (KaehlerDifferential.D Z U a)
        (fun i => edgeForm p y hz (F i))) := by
  let L := fun (M : DividedPowerRing.{u}) (f g : U →+* M) => g a - f a
  have hL : IsPDPath (algebraMap Z U) L := by
    constructor
    · intro M f g t _ _
      unfold L
      abel
    · intro M N t _ f g _
      exact map_sub _ _ _
  let G : Fin (n+1) → (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M :=
    Fin.cons L F
  have hG (i) : IsPDPath (algebraMap Z U) (G i) := by
    induction i using Fin.cases with
    | zero => exact hL
    | succ i => exact hF i
  have he : coboundary (edges (Z := Z) a F) = edges 1 G := by
    funext M f
    rw [coboundary_edges a hF, edges, map_one, one_mul, Fin.prod_univ_succ]
    rfl
  rw [he, evaluateForm_edges p y hz 1 hG, one_smul]
  apply congrArg (exteriorPower.ιMulti U (n+1))
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    apply (rootKaehlerBasis p y hz).repr.injective
    ext j
    rw [edgeForm_repr, rootKaehlerBasis_repr_D p y hz (partials p y hz) (partials_apply p y hz)]
    change (graph (partials p y hz j) a - inl a : DualNumber U).snd = _
    exact sub_zero _
  | succ i => rfl

end Forms

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
