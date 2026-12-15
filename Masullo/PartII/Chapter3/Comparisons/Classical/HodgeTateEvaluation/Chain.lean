module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Points
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.DeRham
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Fin

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Chain comparison on near PD points. Removing the initial vertex gives
zero after evaluation. The other cofaces satisfy a recursion under
`cut`. Its extra term is a symmetric second derivative and cancels under
alternation, including in characteristic two. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateCartier TrivSqZeroExt

universe u

variable {Z R W : Type u} [CommRing Z] [CommRing R] [Algebra Z R] {n : ℕ}

section Cofaces

/-- The alternating coface sum on near tuples, with the usual omission order. -/
@[expose] def coboundary (F : (P : DividedPowerRing.{u}) → Points Z R n P → P)
    (P : DividedPowerRing.{u}) (f : Points Z R (n+1) P) : P :=
  ∑ k : Fin (n+2), (-1 : ℤ)^k.val • F P (f.reindex k.succAbove)

private def later (F : (P : DividedPowerRing.{u}) → Points Z R n P → P)
    (P : DividedPowerRing.{u}) (f : Points Z R (n+1) P) : P :=
  -∑ k : Fin (n+1), (-1 : ℤ)^k.val • F P (f.reindex k.succ.succAbove)

private theorem coboundary_apply (F : (P : DividedPowerRing.{u}) → Points Z R n P → P)
    (P : DividedPowerRing.{u}) (f : Points Z R (n+1) P) :
    coboundary F P f = F P (f.reindex Fin.succ) + later F P f := by
  rw [coboundary, Fin.sum_univ_succ, later]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib]

private theorem cut_coboundary (d : Derivation Z R R)
    {F : (P : DividedPowerRing.{u}) → Points Z R n P → P} (hF : Natural F) :
    cut d (coboundary F) = cut d (later F) := by
  funext M f
  have eq : (f.insert d).reindex Fin.succ =
      f.map (N := infinitesimal M) (inlHom M M) (infinitesimal_inl M) := by
    apply Points.ext
    funext i
    rfl
  unfold cut
  erw [coboundary_apply, eq, ← hF _ (infinitesimal_inl M), snd_add,
    inlHom_apply, snd_inl, zero_add]

private theorem insert_drop (d : Derivation Z R R) (M : DividedPowerRing.{u})
    (f : Points Z R (n+1) M) (i : Fin (n+1)) :
    (f.insert d).reindex i.succ.succ.succAbove = (f.reindex i.succ.succAbove).insert d := by
  apply Points.ext
  funext j
  change (f.insert d).pt (i.succ.succ.succAbove j) = _
  induction j using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero]
    change step (M := M) d (f.pt 0) = step (M := M) d (f.pt (i.succ.succAbove 0))
    rw [Fin.succ_succAbove_zero]
  | succ j =>
    rw [Fin.succ_succAbove_succ]
    simp only [Points.insert, Fin.cons_succ]
    rfl

private theorem cut_later (d : Derivation Z R R) (F : (P : DividedPowerRing.{u}) → Points Z R (n+1) P → P) :
    cut d (later F) = front d F - later (cut d F) := by
  funext M f
  let L := infinitesimal M
  let x (k : Fin (n+2)) : DualNumber M := F L ((f.insert d).reindex k.succ.succAbove)
  change -(-(∑ k, (-1 : ℤ)^k.val • x k)).snd = front d F M f - later (cut d F) M f
  rw [snd_neg, neg_neg, Fin.sum_univ_succ, snd_add, Fin.val_zero, pow_zero, one_smul,
    later, sub_neg_eq_add]
  refine congrArg (front d F M f + ·) ?_
  rw [snd_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, snd_neg]
  unfold x cut
  rw [insert_drop, smul_neg]
  exact congrArg Neg.neg (map_zsmul (sndHom M M).toAddMonoidHom _ _)

private theorem cut_later_zero (d : Derivation Z R R) (F : (P : DividedPowerRing.{u}) → Points Z R 0 P → P) :
    cut d (later F) = front d F := by
  funext M f
  unfold cut later
  erw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, snd_neg, neg_neg]
  rfl

end Cofaces

section Alternation

variable [LinearOrder W]

private def alt (F : W → Finset W → R) (s : Finset W) : R :=
  ∑ i ∈ s, wedgeSign R s i * F i (s.erase i)

private theorem alt_sub (F G : W → Finset W → R) :
    alt (fun i => F i - G i) = alt F - alt G := by
  funext s
  simp only [alt, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem sign_erase {s : Finset W} {i : W} (hi : i ∈ s) (j : W) :
    wedgeSign R (s.erase i) j = if i < j then -wedgeSign R s j else wedgeSign R s j := by
  let t := s.erase i
  have e : wedgeSign R (insert i t) j = if i < j then -wedgeSign R t j else wedgeSign R t j := by
    unfold wedgeSign
    rw [Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (fun h => Finset.notMem_erase i s
        (Finset.mem_filter.mp h).1), pow_succ, mul_neg_one]
    · rfl
  rw [show insert i t = s from Finset.insert_erase hi] at e
  rw [e]
  split <;> simp only [neg_neg, t]

private theorem signs {s : Finset W} {i j : W} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    wedgeSign R s i * wedgeSign R (s.erase i) j =
      -(wedgeSign R s j * wedgeSign R (s.erase j) i) := by
  rw [sign_erase hi, sign_erase hj]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, neg_neg, mul_comm]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, mul_comm]

private theorem alt_alt (A : W → W → Finset W → R) (h : ∀ i j, A i j = A j i) :
    alt (fun i => alt (A i)) = 0 := by
  funext s
  simp only [alt, Finset.mul_sum, ← mul_assoc, Pi.zero_apply]
  rw [Finset.sum_sigma' (σ := fun _ => W)]
  refine Finset.sum_involution (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hm
    obtain ⟨hi,hne,hj⟩ := (show i ∈ s ∧ j ≠ i ∧ j ∈ s by
      simpa only [Finset.mem_sigma, Finset.mem_erase] using hm)
    dsimp only
    rw [signs hi hj hne, h i j, Finset.erase_right_comm, neg_mul, neg_add_cancel]
  · rintro ⟨i,j⟩ hm _ e
    exact Finset.ne_of_mem_erase (Finset.mem_sigma.mp hm).2 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_erase] at hm ⊢
    exact ⟨hm.2.2, hm.2.1.symm, hm.1⟩
  · intro e _
    rfl

variable (D : W → Derivation Z R R)

private theorem d_alt_eq (a : Finset W → R) : d D a = alt (fun i s => D i (a s)) := by
  funext s
  simp only [d_apply, alt, wedgeSign, Algebra.smul_def, map_pow, map_neg, map_one]

private theorem derivative_alt (F : W → Finset W → R) (i : W) (s : Finset W) :
    D i (alt F s) = alt (fun j t => D i (F j t)) s := by
  have h (j : W) (x : R) : D i (wedgeSign R s j * x) = wedgeSign R s j * D i x := by
    have he : algebraMap Z R (wedgeSign Z s j) = wedgeSign R s j := by
      rw [wedgeSign, wedgeSign, map_pow, map_neg, map_one]
    rw [← he, ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul_of_tower]
  simp only [alt, map_sum, h]

private theorem d_alt (F : W → Finset W → R) :
    d D (alt F) = -alt (fun i => d D (F i)) := by
  have h := alt_alt (fun i j s => D i (F j s) + D j (F i s))
    (fun i j => funext fun _ => add_comm _ _)
  apply eq_neg_of_add_eq_zero_left
  simp only [d_alt_eq, derivative_alt]
  funext s
  simpa only [alt, mul_add, Finset.sum_add_distrib, Pi.add_apply] using congrFun h s

end Alternation

section Evaluation

variable [LinearOrder W] (D : W → Derivation Z R R)

-- Working on all finite sets during the recursion avoids dependent
-- transports in the cancellation of the two initial coordinates.
private def coeff : (n : ℕ) → ((P : DividedPowerRing.{u}) → Points Z R n P → P) → Finset W → R
  | 0, F => fun _ => F (botDPRing R) (origin Z R)
  | n+1, F => alt fun i => coeff n (cut (D i) F)

private theorem coeff_add (F G : (P : DividedPowerRing.{u}) → Points Z R n P → P) :
    coeff D n (F + G) = coeff D n F + coeff D n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (i) : cut (D i) (F + G) = cut (D i) F + cut (D i) G := by
      funext M f
      change -((_ + _ : DualNumber M).snd) = -_ + -_
      erw [snd_add, neg_add]
    funext s
    simp only [coeff, h, ih, alt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem coeff_sub (F G : (P : DividedPowerRing.{u}) → Points Z R n P → P) :
    coeff D n (F - G) = coeff D n F - coeff D n G := by
  rw [eq_sub_iff_add_eq, ← coeff_add, sub_add_cancel]

private theorem coeff_later (hc : ∀ i j, Function.Commute (D i) (D j))
    {F : (P : DividedPowerRing.{u}) → Points Z R n P → P} (hF : Natural F) :
    coeff D (n+1) (later F) = d D (coeff D n F) := by
  induction n with
  | zero =>
    rw [d_alt_eq]
    simp only [cut_later_zero, coeff, front_zero _ hF]
  | succ n ih =>
    rw [coeff]
    simp only [cut_later, coeff_sub, ih (cut_natural _ hF)]
    rw [alt_sub]
    simp only [coeff]
    rw [d_alt]
    have h := alt_alt (fun i j => coeff D n (cut (D j) (front (D i) F)))
      (fun i j => congrArg (coeff D n) (cut_front _ _ (hc j i) hF))
    rw [h, zero_sub]

/-- Evaluate alternating cochains on successively infinitesimal tuples.
The coefficients are indexed by the increasing exterior basis. -/
def evaluate (n : ℕ) :
    ((P : DividedPowerRing.{u}) → Points Z R n P → P) →+ (Set.powersetCard W n → R) :=
  AddMonoidHom.mk' (fun F s => coeff D n F s.val)
    fun F G => funext fun s => congrFun (coeff_add D F G) s.val

theorem evaluate_zero (F : (P : DividedPowerRing.{u}) → Points Z R 0 P → P) (s : Set.powersetCard W 0) :
    evaluate D 0 F s = F (botDPRing R) (origin Z R) := by
  change coeff D 0 F s.val = _
  rw [coeff]

/-- The alternating coface sum is sent to the coordinate de Rham differential. -/
theorem evaluate_coboundary (hc : ∀ i j, Function.Commute (D i) (D j))
    {F : (P : DividedPowerRing.{u}) → Points Z R n P → P} (hF : Natural F) :
    evaluate D (n+1) (coboundary F) = dTo D (n+1) (evaluate D n F) := by
  funext s
  change coeff D (n+1) (coboundary F) s.val = _
  have he : coeff D (n+1) (coboundary F) = coeff D (n+1) (later F) := by
    simp only [coeff, cut_coboundary _ hF]
  rw [he, coeff_later D hc hF, d_apply, dTo_apply, ← s.val.sum_attach]
  rfl

open Set.powersetCard

private theorem wedgeSign_ordered (s : Set.powersetCard W n) (k : Fin n) :
    wedgeSign R s.val (ofFinEmbEquiv.symm s k) = (-1 : R)^k.val := by
  let e := ofFinEmbEquiv.symm s
  have he : Finset.univ.map e.toEmbedding = s.val :=
    s.val.map_orderEmbOfFin_univ s.prop
  have hfilter : Finset.univ.filter ((· < e k) ∘ e.toEmbedding) = Finset.Iio k := by
    ext l
    rw [Finset.mem_filter, Finset.mem_Iio, and_iff_right (Finset.mem_univ _)]
    exact e.lt_iff_lt
  change (-1 : R)^(s.val.filter (· < e k)).card = _
  rw [← he, Finset.filter_map, hfilter, Finset.card_map, Fin.card_Iio]

/-- Recursion in increasing wedge order. -/
theorem evaluate_succ (F : (P : DividedPowerRing.{u}) → Points Z R (n+1) P → P)
    (s : Set.powersetCard W (n+1)) :
    evaluate D (n+1) F s = ∑ k : Fin (n+1), (-1 : R)^k.val *
      evaluate D n (cut (D (ofFinEmbEquiv.symm s k)) F) (omitIndex s k) := by
  change coeff D (n+1) F s.val = _
  rw [coeff, alt, ← s.val.sum_attach, Finset.attach_eq_univ]
  symm
  refine Fintype.sum_equiv (s.val.orderIsoOfFin s.prop).toEquiv _ _ fun k => ?_
  rw [← wedgeSign_ordered s k]
  rfl

end Evaluation

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
