module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Division
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import TauCeti.RingTheory.DeltaRing.Free
import Mathlib.Tactic.Ring

/-! Complete I.3.5.7, p. 112. A closed q-PD ideal from the
Frobenius preimage of the prism ideal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing
variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [DeltaRing p B] {q : B}

private theorem delta_product (hq : delta p q = 0) (w : B) :
    DeltaRing.frobenius p B w - delta p (QCrys.qInteger q p * w) ∈
      Ideal.span {QCrys.qInteger q p} := by
  let a := QCrys.qInteger q p
  have he : DeltaRing.frobenius p B w - delta p (a * w) =
      (1 - delta p a) * DeltaRing.frobenius p B w - a ^ p * delta p w := by
    rw [delta_mul, DeltaRing.frobenius_apply]
    ring
  rw [show QCrys.qInteger q p = a from rfl, he]
  apply Ideal.sub_mem
  · apply Ideal.mul_mem_right
    rw [← neg_sub]
    exact neg_mem (QCrys.delta_pAnalog_sub_one_mem hq)
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _)
      p (Fact.out : p.Prime).pos)

/-- Stability follows from δ([p]) ≡ 1 modulo [p] and δφ = φδ.
No cancellation of p modulo the prism ideal is used. -/
theorem gamma_preimage (hq : delta p q = 0) {x : B}
    (hx : x ∈ QCrys.frobeniusPreimageIdeal p q) :
    QCrys.gamma p q x ∈ QCrys.frobeniusPreimageIdeal p q := by
  have h := delta_product hq (QCrys.gamma p q x + delta p x)
  rw [QCrys.pAnalog_mul_gamma hx, map_add, delta_frobenius, add_sub_cancel_right] at h
  exact QCrys.mem_frobeniusPreimageIdeal.mpr (Ideal.mem_span_singleton.mp h)

local notation "I" => Ideal.span {(p : B), q - 1}

theorem preimage_closed (hq : delta p q = 0) [IsAdicComplete I B]
    (h : DivisionBound I (QCrys.qInteger q p)) :
    (⨅ n : ℕ, QCrys.frobeniusPreimageIdeal p q ⊔ I ^ n) =
      QCrys.frobeniusPreimageIdeal p q := by
  let f := DeltaRing.frobenius p B
  have hf : (I).map f ≤ I := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert ..), ?_⟩
    rw [show f (q-1) = _ from QCrys.frobenius_sub_one_of_delta_eq_zero hq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  intro x hx
  rw [QCrys.mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton]
  change f x ∈ Ideal.span {QCrys.qInteger q p}
  rw [← closed_of_divisionBound _ _ h]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ((Ideal.mem_iInf.mp hx) n)
  have hm : (I ^ n).map f ≤ I ^ n := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf _
  rw [QCrys.mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton] at ha
  rw [map_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right (hm (Ideal.mem_map_of_mem _ hb)))

end Masullo.ADII.Scholze.TaylorCrystal.Relative
