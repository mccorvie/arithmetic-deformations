module

public import Masullo.AppendixA.Primewise.Envelope
public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerPresentation
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerEnvelope
import StacksFrontier.RingTheory.Koszul.H1RegularRingEquiv
import StacksFrontier.RingTheory.Koszul.Localization
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Flat.AdicComplete
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Ideal

/-! Complete, Appendix A.

ADI v1, Lemma 4.1.6, pp. 41–42. Work directly in the fractional algebra.
After reduction by h, the recursion (4.1.10) gives generators. The relations between
them are detected in the rational fibre by cancellation of p. This avoids having
to compare finite stages of the full δ-presentation (4.1.9) before reduction. -/

noncomputable section
namespace Masullo.ADI.Primewise.KoszulReduction

open Masullo.ADII (Ambient h qInt qInt_eq_sum)
open PrimePowerPresentation PrimePowerEnvelope TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local instance primeFactKoszulReduction (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Saturation
open MvPolynomial

-- The prefix hypothesis in PrimePowerPresentation.cancel_divisionIdeal need not
-- hold here. Adapt its finite calculation, retaining the entire coefficient list
-- even when only a few of the relations occur in a given polynomial identity.
variable {A : Type} [CommRing A] {σ : Type}

private theorem coeff_and_variable_powers {n m : ℕ} (f : Fin n → A) (hf : Koszul.IsKoszulRegular f)
    (v : Fin m ↪ σ) (p : ℕ) (hp : 0 < p) :
    Koszul.IsH1Regular (Fin.append (fun i => (C (f i) : MvPolynomial σ A) ^ p)
      (fun i => (X (v i)) ^ p)) := by
  let b := fun i => f i ^ p
  let I := Ideal.span (Set.range b)
  let F := fun i => (C (f i) : MvPolynomial σ A) ^ p
  have hb : Koszul.IsH1Regular F := by
    simpa only [F, b, MvPolynomial.algebraMap_eq, map_pow] using
      (Koszul.isKoszulRegular_map_of_flat («S» := MvPolynomial σ A) b (reg_powers f hf p hp)).isH1Regular
  apply Koszul.isH1Regular_append F _ hb
  have he : I.map (C : A →+* MvPolynomial σ A) = Ideal.span (Set.range F) := by
    rw [Ideal.map_span, ← Set.range_comp]
    simp only [F, b, Function.comp_def, map_pow]
  let e := (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans (Ideal.quotEquivOfEq he)
  have hX (i : σ) : e (X i) = Ideal.Quotient.mk _ (X i) := by
    change Ideal.quotEquivOfEq he ((quotientEquivQuotientMvPolynomial I) (X i)) = _
    have hv : quotientEquivQuotientMvPolynomial (σ := σ) I (X i) =
        Ideal.Quotient.mk (I.map C) (X i) := eval₂Hom_X' ..
    rw [hv, Ideal.quotEquivOfEq_mk]
  let W := MvPolynomial σ (A ⧸ I)
  have hreg : RingTheory.Sequence.IsWeaklyRegular W
      (List.ofFn fun i => (X (v i) : W)) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      isWeaklyRegular_map_X (R := A ⧸ I) (List.ofFn v) (List.nodup_ofFn.mpr v.injective)
  have hy := (reg_powers _ ((Koszul.isKoszulRegularOn_self_iff _).mp
    ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := W)).1 hreg)) p hp).isH1Regular
  simpa only [map_pow, hX] using isH1Regular_map_ringEquiv e _ hy

private def lowerRelation (p : ℕ) (x : A) (i : σ) : MvPolynomial σ A := C x ^ p - (p : MvPolynomial σ A) * X i
private def upperRelation (p : ℕ) (i j : σ) : MvPolynomial σ A := X i ^ p - (p : MvPolynomial σ A) * X j

/-- Modulo p the first equations become coefficient powers and the remaining
equations become powers of distinct variables. H₁-regularity then cancels p. -/
private theorem cancel_finite {p : ℕ} (hp : 0 < p) (hr : IsRegular (p : A)) {n m : ℕ}
    (x : Fin n → A) (hreg : Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p : A)}) (x i)))
    (z : Fin n → σ) (v : Fin m ↪ σ) (w : Fin m → σ) :
    let f := Fin.append (fun i => lowerRelation p (x i) (z i)) (fun j => upperRelation p (v j) (w j))
    ∀ y : MvPolynomial σ A, (p : MvPolynomial σ A) * y ∈ Ideal.span (Set.range f) →
      y ∈ Ideal.span (Set.range f) := by
  let I : Ideal A := Ideal.span {(p : A)}
  let W := MvPolynomial σ A
  let q := Ideal.Quotient.mk I
  let F := Fin.append (fun i => lowerRelation p (x i) (z i)) (fun j => upperRelation p (v j) (w j))
  have he : I.map (C : A →+* W) = Ideal.span {(p : W)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e := (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans (Ideal.quotEquivOfEq he)
  let π := Ideal.Quotient.mk (Ideal.span {(p : W)})
  let g := map (σ := σ) q
  have hcomp (a : W) : e (g a) = π a := by
    change Ideal.quotEquivOfEq he ((quotientEquivQuotientMvPolynomial I) ((map q) a)) = π a
    have hf : (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.toRingHom.comp g =
        Ideal.Quotient.mk (I.map C) := by
      apply ringHom_ext'
      · apply RingHom.ext
        intro y
        change quotientEquivQuotientMvPolynomial I (map q (C y)) = _
        rw [map_C]
        exact eval₂Hom_C ..
      · intro i
        change quotientEquivQuotientMvPolynomial I ((map q) (X i)) = _
        rw [map_X]
        exact eval₂Hom_X' ..
    rw [show (quotientEquivQuotientMvPolynomial I) ((map q) a) = _ from RingHom.congr_fun hf a,
      Ideal.quotEquivOfEq_mk]
  have hp0 : (p : A ⧸ I) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hp0' : (p : MvPolynomial σ (A ⧸ I)) = 0 := by
    rw [← map_natCast (C : A ⧸ I →+* _), hp0, map_zero]
  have hF : (fun i => g (F i)) =
      Fin.append (fun i => (C (q (x i)) : MvPolynomial σ (A ⧸ I)) ^ p) (fun j => X (v j) ^ p) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [F, Fin.append_left, Fin.append_right, lowerRelation, upperRelation,
        g, map_sub, map_mul, map_natCast, map_pow, map_C, map_X, hp0', zero_mul, sub_zero]
  have hg := coeff_and_variable_powers (fun i => q (x i)) hreg v p hp
  rw [← hF] at hg
  have hF' := isH1Regular_map_ringEquiv e _ hg
  simp only [hcomp] at hF'
  have hpW : IsRegular (p : W) := by
    rw [← map_natCast (C : A →+* W), C_apply]
    exact hr.monomial
  exact fun y => cancel_mod_span hpW F hF'

private theorem range_fin_append {A : Type*} {n m : ℕ} (f : Fin n → A) (g : Fin m → A) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨_, (Fin.append_left ..).symm⟩
    · exact Or.inr ⟨_, (Fin.append_right ..).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd n i, Fin.append_right ..⟩

private theorem cancel_full {r p : ℕ} (hp : 0 < p) (hr : IsRegular (p : A))
    (x : Set.Iio r → A)
    (hx : Koszul.IsKoszulRegular (fun i : Fin r =>
      Ideal.Quotient.mk (Ideal.span {(p : A)}) (x ⟨i.val, i.isLt⟩)))
    (y : MvPolynomial (Set.Iio r × ℕ) A) (hy : (p : MvPolynomial _ A) * y ∈ divisionIdeal p x) :
    y ∈ divisionIdeal p x := by
  classical
  let l (i : Fin r) : Set.Iio r := ⟨i.val, i.isLt⟩
  let lo := fun s => lowerRelation p (x s) (s, 0)
  let hi := fun j : Set.Iio r × ℕ => upperRelation (A := A) p j (j.1, j.2+1)
  have finite_support {z} (hz : z ∈ divisionIdeal p x) :
      ∃ G : Finset (Set.Iio r × ℕ), z ∈ Ideal.span (Set.range (lo ∘ l) ∪ hi '' (G : Set _)) := by
    induction hz using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨s, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨∅, Ideal.subset_span (Or.inl ⟨⟨s.val,s.property⟩,rfl⟩)⟩
      · exact ⟨{j}, Ideal.subset_span (Or.inr ⟨j, Finset.mem_singleton_self _, rfl⟩)⟩
    | zero => exact ⟨∅, Ideal.zero_mem _⟩
    | add a b _ _ ia ib =>
      obtain ⟨G, hG⟩ := ia
      obtain ⟨H, hH⟩ := ib
      exact ⟨G ∪ H, Ideal.add_mem _
        (Ideal.span_mono (Set.union_subset_union le_rfl (Set.image_mono Finset.subset_union_left)) hG)
        (Ideal.span_mono (Set.union_subset_union le_rfl (Set.image_mono Finset.subset_union_right)) hH)⟩
    | smul a b _ ih =>
      obtain ⟨G, hG⟩ := ih
      exact ⟨G, Ideal.mul_mem_left _ _ hG⟩
  obtain ⟨G, hG⟩ := finite_support hy
  let v := (Fintype.equivFin G).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ G))
  let fs := Fin.append (lo ∘ l) (hi ∘ v)
  have hmem : (p : MvPolynomial _ A) * y ∈ Ideal.span (Set.range fs) := by
    apply Ideal.span_mono _ hG
    rw [range_fin_append]
    refine Set.union_subset_union le_rfl ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨Fintype.equivFin G ⟨j, hj⟩, congrArg hi (congrArg Subtype.val
      ((Fintype.equivFin G).symm_apply_apply ⟨j, hj⟩))⟩
  have hcan := cancel_finite hp hr (x ∘ l) hx (fun i => (l i, 0)) v
    (fun i => ((v i).1, (v i).2 + 1)) y hmem
  apply Ideal.span_mono _ hcan
  rw [range_fin_append]
  exact Set.union_subset_union (Set.range_comp_subset_range l lo) (Set.range_comp_subset_range v hi)

end Saturation

section Division
open DeltaRing
variable {P : Type} [CommRing P] [Algebra S P]

-- The δ-recursion is the one in ADII §2 (Sec2, DivisionTowers). It does not
-- require cancelling p in the quotient in which the recursion takes place.
section
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

private theorem delta_mul_frobenius (x y : A) :
    delta p (x * y) = x ^ p * delta p y + delta p x * frobenius p A y := by
  rw [delta_mul, frobenius_apply]
  ring

private theorem delta_pow_of_division {x b v : A}
    (hf : frobenius p A x = p * b) (hx : x ^ p = p * v) (hd : delta p x = b - v) (n : ℕ) :
    delta p (x ^ (n+1)) = (p : A) ^ n * (b ^ (n+1) - v ^ (n+1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n+1), delta_mul_frobenius, ih, ← pow_mul, Nat.mul_comm (n+1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ (p : A) n, pow_succ b (n+1), pow_succ v (n+1)]
    ring

private theorem frobenius_next_division {x b : A} (hx : frobenius p A x = p * b) :
    let v := b - delta p x
    x ^ p = p * v ∧ frobenius p A v = p * ((p : A) ^ (p - 2) * b ^ p) := by
  let v := b - delta p x
  have hv : x ^ p = (p : A) * v := by
    rw [frobenius_apply] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := delta_pow_of_division hx hv (show delta p x = b - v by dsimp [v]; ring) (p-1)
  rw [hp1, hv, delta_mul_frobenius, delta_natCast_self, frobenius_apply] at hd
  change frobenius p A v = _
  rw [frobenius_apply]
  have he : (p : A) ^ p = (p : A) ^ (p-1) * p := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : (p : A) ^ (p-1) = p * (p : A) ^ (p-2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

/-- Paper: Complete Lemma A.4.1.6, p. 507. Starting from φ(x) = p b, keep the next divided power and its Frobenius
divided by p together. This computes (4.1.10) before proving p-regularity. -/
private def divisions (x b : A) : ℕ → A × A
  | 0 => (x, b)
  | n+1 => let t := divisions x b n
           (t.2 - delta p t.1, (p : A) ^ (p-2) * t.2 ^ p)

private theorem divisions_spec (x b : A) (h : frobenius p A x = p * b) (n : ℕ) :
    frobenius p A (divisions (p := p) x b n).1 = p * (divisions (p := p) x b n).2 ∧
    (divisions (p := p) x b n).1 ^ p = p * (divisions (p := p) x b (n+1)).1 := by
  have hf : ∀ j, frobenius p A (divisions (p := p) x b j).1 = p * (divisions (p := p) x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (frobenius_next_division ih).2
  exact ⟨hf n, (frobenius_next_division (hf n)).1⟩

end

section
private theorem fraction_h_delta_stable (L : Ambient P) (p : Nat.Primes) :
    letI := L.deltaRing p
    delta p.val (algebraMap S P h) ∈ Ideal.span {algebraMap S P h} := by
  let := L.deltaRing p
  let q := algebraMap S P Polynomial.X
  let t := algebraMap S P h
  have hqt : q = t + 1 := by dsimp [q, t, h]; rw [map_sub, map_one, sub_add_cancel]
  have hf : frobenius p.val P q = q ^ p.val :=
    (L.frobenius_deltaRing p q).trans (L.adams_q _ p.property.ne_zero)
  have hd : delta p.val q = 0 := (L.prime_regular p).left (by
    change (p.val : P) * delta p.val q = (p.val : P) * 0
    rw [mul_zero, ← frobenius_sub_pow, hf, sub_self])
  rw [hqt, delta_add, delta_one, add_zero] at hd
  change delta p.val t ∈ Ideal.span {t}
  rw [eq_neg_of_add_eq_zero_left hd]
  exact (Ideal.span {t}).neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self t))

/-- Paper: Complete Lemma A.4.1.6, p. 507. Modulo h the recursive divided powers generate the actual fractional algebra.
The range of their evaluation map contains the original fractions and is δ-stable. -/
private theorem divided_generators (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    {D : Set ℕ} (v : D → P) (hv : ∀ s, v s ∈ J)
    (hgen : Algebra.adjoin P {z | ∃ x ∈ Set.range v, ∃ j, L.fractionIterate p x j = z} =
      L.Ef J p) :
    let i := algebraMap P (L.Ef J p)
    let H := Ideal.span {i (algebraMap S P h)}
    let T := L.Ef J p ⧸ H
    let c := (Ideal.Quotient.mk H).comp i
    ∃ w : D → ℕ → T, (∀ s, c (v s) ^ p.val = p.val * w s 0) ∧
      (∀ s n, w s n ^ p.val = p.val * w s (n+1)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom c (fun j : D × ℕ => w j.1 j.2)) := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let i := algebraMap P (L.Ef J p)
  let H := Ideal.span {i (algebraMap S P h)}
  let T := L.Ef J p ⧸ H
  let r := Ideal.Quotient.mk H
  let c := r.comp i
  have hi : IsDeltaMap p.val i := (L.localizationCoeff_isDeltaMap p).codRestrict
    (L.Ef J p).toSubring (L.delta_mem_Ef J p) (fun x => (L.Ef J p).algebraMap_mem x)
  have hstable : ∀ y ∈ H, delta p.val y ∈ H := by
    rw [forall_delta_mem_span_iff]
    rintro y ⟨⟩
    rw [← hi.map_delta]
    exact Ideal.mem_span_singleton.mpr (map_dvd i (Ideal.mem_span_singleton.mp
      (fraction_h_delta_stable L p)))
  let : DeltaRing p.val T := quotient _ hstable
  have hr : IsDeltaMap p.val r := isDeltaMap_quotient_mk hstable
  have hc := hr.comp hi
  let b (s : D) := r (L.fractionGenerator J p (v s) (hv s) 0)
  have hbase (s : D) : frobenius p.val T (c (v s)) = p.val * b s := by
    have hq : (c.comp (algebraMap S P)) Polynomial.X = 1 := sub_eq_zero.mp (by
      have hh : (c.comp (algebraMap S P)) h = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simpa only [h, map_sub, map_one] using hh)
    have he : (c.comp (algebraMap S P)) (qInt p.val) = (p.val : T) := by
      simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_one]
    have hm : i (algebraMap S P (qInt p.val)) * L.fractionGenerator J p (v s) (hv s) 0 =
        i (L.lambda.adams p.val (v s)) := by
      apply Subtype.ext
      let d : L.denoms p := ⟨algebraMap S P (qInt p.val), (le_sup_right :
        Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
      exact (congrArg (algebraMap P _ d.val * ·)
        (Localization.mk_eq_mk'_apply (L.lambda.adams p.val (v s)) d)).trans
        (IsLocalization.mk'_spec' _ _ d)
    calc
      _ = c (frobenius p.val P (v s)) := (RingHom.congr_fun hc.comp_frobenius _).symm
      _ = c (L.lambda.adams p.val (v s)) := congrArg c (L.frobenius_deltaRing p _)
      _ = _ := by rw [← he]; exact (congrArg r hm.symm).trans (map_mul r _ _)
  let w (s : D) (n : ℕ) := (divisions (p := p.val) (c (v s)) (b s) n).1
  let G := MvPolynomial.eval₂Hom c (fun j : D × ℕ => w j.1 (j.2+1))
  refine ⟨fun s n => w s (n+1), fun s => (divisions_spec _ _ (hbase s) 0).2,
    fun s n => (divisions_spec _ _ (hbase s) (n+1)).2, ?_⟩
  have hw (x : D) (n : ℕ) : w x (n+1) ∈ G.range :=
    ⟨MvPolynomial.X (x,n), MvPolynomial.eval₂Hom_X' ..⟩
  have coeff (z : P) : c z ∈ G.range := ⟨MvPolynomial.C z, MvPolynomial.eval₂Hom_C ..⟩
  have hb (x : D) : b x ∈ G.range := by
    have he : b x = w x 1 + c (delta p.val (v x)) := by
      change b x = b x - delta p.val (c (v x)) + c (delta p.val (v x))
      rw [hc.map_delta, sub_add_cancel]
    rw [he]
    exact G.range.add_mem (hw x 0) (coeff _)
  have hβ (x : D) (n : ℕ) : (divisions (p := p.val) (c (v x)) (b x) n).2 ∈ G.range := by
    induction n with
    | zero => exact hb x
    | succ n ih => exact G.range.mul_mem (G.range.pow_mem (natCast_mem G.range _) _) (G.range.pow_mem ih _)
  have hδ (z : T) (hz : z ∈ G.range) : delta p.val z ∈ G.range := by
    obtain ⟨poly, rfl⟩ := hz
    induction poly using MvPolynomial.induction_on with
    | C z =>
      rw [show G (MvPolynomial.C z) = c z from MvPolynomial.eval₂Hom_C .., ← hc.map_delta]
      exact coeff _
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, delta_add]
      exact G.range.add_mem (G.range.add_mem h₁ h₂) ⟨_, map_addCorrection G v₁ v₂⟩
    | mul_X _ k ih =>
      obtain ⟨x,n⟩ := k
      have hd : delta p.val (w x (n+1)) ∈ G.range := by
        have he : w x (n+1+1) = (divisions (p := p.val) (c (v x)) (b x) (n+1)).2 - delta p.val (w x (n+1)) := rfl
        rw [show delta p.val (w x (n+1)) = (divisions (p := p.val) (c (v x)) (b x) (n+1)).2 -
          w x (n+1+1) by rw [he]; abel]
        exact G.range.sub_mem (hβ x (n+1)) (hw x (n+1))
      rw [map_mul, show G (MvPolynomial.X (x,n)) = w x (n+1) from MvPolynomial.eval₂Hom_X' .., delta_mul]
      exact G.range.add_mem (G.range.add_mem (G.range.mul_mem (G.range.pow_mem ⟨_, rfl⟩ _) hd)
        (G.range.mul_mem (G.range.pow_mem (hw x n) _) ih))
        (G.range.mul_mem (G.range.mul_mem (natCast_mem G.range _) ih) hd)
  intro z
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) z
  have ha' := hgen.symm ▸ ha
  suffices ∀ hmem : a ∈ L.Ef J p, r ⟨a,hmem⟩ ∈ G.range from this ha
  clear ha
  induction ha' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨_, ⟨s,rfl⟩, j, rfl⟩ := hx
    intro hmem
    change r (L.fractionGenerator J p (v s) (hv s) j) ∈ G.range
    clear hmem
    induction j with
    | zero => exact hb s
    | succ j ih =>
      have he : L.fractionGenerator J p (v s) (hv s) (j+1) =
          delta p.val (L.fractionGenerator J p (v s) (hv s) j) :=
        Subtype.ext ((Function.iterate_succ_apply' (L.localizationDelta p).delta j
          (L.fraction p (v s))).trans (coe_delta_subring (L.Ef J p).toSubring
            (L.delta_mem_Ef J p) (L.fractionGenerator J p (v s) (hv s) j)).symm)
      rw [he, hr.map_delta]
      exact hδ _ ih
  | algebraMap x => exact fun _ => coeff x
  | add x y hx hy h₁ h₂ =>
    intro _
    rw [hgen] at hx hy
    change r ((⟨x,hx⟩ : L.Ef J p) + ⟨y,hy⟩) ∈ G.range
    rw [map_add]
    exact G.range.add_mem (h₁ hx) (h₂ hy)
  | mul x y hx hy h₁ h₂ =>
    intro _
    rw [hgen] at hx hy
    change r ((⟨x,hx⟩ : L.Ef J p) * ⟨y,hy⟩) ∈ G.range
    rw [map_mul]
    exact G.range.mul_mem (h₁ hx) (h₂ hy)

end
end Division

section Fibre
open Crystalline
variable {A P : Type} [CommRing A] [CommRing P] [Algebra S P]

/-- The rectangular quotient is the ordinary p-power quotient after killing t. -/
private theorem doubleQuot (p : Nat.Primes) (t : A) (a : ℕ) :
    let J := Ideal.span {t}
    let K := Ideal.span {(p.val : A) ^ a, t}
    let B := A ⧸ J
    ∃ e : (A ⧸ K) ≃+* B ⧸ Ideal.span {(p.val : B) ^ a}, ∀ x : A,
      e (Ideal.Quotient.mk K x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk J x) := by
  let J := Ideal.span {t}
  let I := Ideal.span {(p.val : A) ^ a}
  have hj : Ideal.span {(p.val : A) ^ a, t} = J ⊔ I :=
    (Ideal.span_insert _ _).trans (sup_comm _ _)
  have hi : I.map (Ideal.Quotient.mk J) = Ideal.span {(p.val : A ⧸ J) ^ a} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  refine ⟨(Ideal.quotEquivOfEq hj).trans ((DoubleQuot.quotQuotEquivQuotSup J I).symm.trans
    (Ideal.quotEquivOfEq hi)), fun x => ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingEquiv.trans_apply,
    DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk]
  exact Ideal.quotEquivOfEq_mk _ _

private theorem koszul_reduction (p : Nat.Primes) (t : A) {r : ℕ} (v : Fin r → A)
    (hph : Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p.val : A),t}) (v i))) :
    let B := A ⧸ Ideal.span {t}
    Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p.val : B)})
      (Ideal.Quotient.mk (Ideal.span {t}) (v i))) := by
  obtain ⟨d,hd⟩ := doubleQuot p t 1
  have h₁ : Ideal.span {(p.val : A),t} = Ideal.span {(p.val : A) ^ 1,t} := by rw [pow_one]
  have h₂ : Ideal.span {(p.val : A ⧸ Ideal.span {t}) ^ 1} =
      Ideal.span {(p.val : A ⧸ Ideal.span {t})} := by rw [pow_one]
  let e := (Ideal.quotEquivOfEq h₁).trans (d.trans (Ideal.quotEquivOfEq h₂))
  have he (z : A) : e (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {t}) z) := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingEquiv.trans_apply, hd,
      Ideal.quotEquivOfEq_mk]
  let := e.toRingHom.toAlgebra
  have : Module.Flat (A ⧸ Ideal.span {(p.val : A),t})
      ((A ⧸ Ideal.span {t}) ⧸ Ideal.span {(p.val : A ⧸ Ideal.span {t})}) :=
    RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective
  have hmap := Koszul.isKoszulRegular_map_of_flat
    («S» := (A ⧸ Ideal.span {t}) ⧸ Ideal.span {(p.val : A ⧸ Ideal.span {t})}) _ hph
  change Koszul.IsKoszulRegular (fun i => e (Ideal.Quotient.mk _ (v i))) at hmap
  simpa only [he] using hmap

-- As in ADII §2, flat base change and evaluation q = 1 give integral flatness.
private theorem special_coefficient_flat (U : Ambient P) :
    Module.Flat ℤ (P ⧸ Ideal.span {algebraMap S P h}) := by
  let I : Ideal S := Ideal.span {h}
  have he : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by dsimp only [I, h]; rw [map_one]
  let e := (Ideal.quotEquivOfEq he).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv e.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat S P := U.flat
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] P) := Module.Flat.baseChange S (S ⧸ I) P
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] P) := Module.Flat.trans ℤ (S ⧸ I) _
  have he' : Ideal.span {algebraMap S P h} =
      I.map (algebraMap S P) := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]
  let e' := (Ideal.quotEquivOfEq he').trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor P I).toRingEquiv
  exact Module.Flat.of_linearEquiv e'.toIntAlgEquiv.toLinearEquiv

private theorem orbit_qInt_eq_sum (L : Ambient P) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
  let q := algebraMap S P Polynomial.X
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val :=
    L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ q = q ^ p.val :=
    (congrFun hφ q).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change φ ((q ^ (p.val ^ j)) ^ i) = (q ^ (p.val ^ (j + 1))) ^ i
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem rational_natCast_isUnit {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (p : Nat.Primes) : IsUnit (p.val : Q) := by
  have hp : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ Q)

private theorem denoms_le_comap_units {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (L : Ambient P) (p : Nat.Primes) (f : P →+* Q)
    (hq : f (algebraMap S P Polynomial.X) = 1) :
    L.denoms p ≤ (IsUnit.submonoid Q).comap f := by
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
    change IsUnit (f (n : P))
    rw [map_intCast]
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hn').map (algebraMap ℚ Q)
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsUnit (f ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))))
    rw [orbit_qInt_eq_sum, map_sum]
    simp only [map_pow, hq, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    exact rational_natCast_isUnit p


private theorem rational_evaluation (L : Ambient P) (p : Nat.Primes) (J : Ideal P) :
    let i := algebraMap P (L.Ef J p)
    let t := algebraMap S P h
    let B := P ⧸ Ideal.span {t}
    let H := Ideal.span {i t}
    ∃ k : (L.Ef J p ⧸ H) →+* ℚ ⊗[ℤ] B, ∀ z : P,
      k (Ideal.Quotient.mk H (i z)) =
        Algebra.TensorProduct.includeRight (Ideal.Quotient.mk (Ideal.span {t}) z) := by
  let i := algebraMap P (L.Ef J p)
  let t := algebraMap S P h
  let B := P ⧸ Ideal.span {t}
  let H := Ideal.span {i t}
  let f : P →+* ℚ ⊗[ℤ] B :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {t}))
  have ht : f t = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self t), map_zero]
  have hq : f (algebraMap S P Polynomial.X) = 1 := by
    simpa only [t, h, map_sub, map_one, sub_eq_zero] using ht
  let g : Localization (L.denoms p) →+* ℚ ⊗[ℤ] B :=
    IsLocalization.lift (M := L.denoms p) (g := f)
      (fun s => denoms_le_comap_units L p f hq s.property)
  refine ⟨Ideal.Quotient.lift H (g.comp (L.Ef J p).val.toRingHom) ?_, fun _ =>
    IsLocalization.lift_eq _ _⟩
  intro y hy
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [map_mul]
  change g (algebraMap P _ t) * _ = 0
  rw [show g (algebraMap P _ t) = f t from IsLocalization.lift_eq _ _, ht, zero_mul]

/-- The ordinary envelope has the same presentation by successive divisions.
Prime-to-p integers are already invertible, so the tower generates all PD powers. -/
private theorem pd_presentation [Module.Flat ℤ A] (p : Nat.Primes) {r : ℕ}
    (x : Set.Iio r → A) (hu : ∀ n : ℕ, ¬ p.val ∣ n → IsUnit (n : A))
    {J : Ideal A} (hx : Ideal.span (Set.range x) = J)
    {hb : (botDPRing A).ideal.map (RingHom.id A) ≤ J}
    (D : DividedPowerEnvelope (botDPRing A) (RingHom.id A) J hb)
    (hsat : ∀ f : MvPolynomial (Set.Iio r × ℕ) A,
      (p.val : MvPolynomial _ A) * f ∈ divisionIdeal p.val x → f ∈ divisionIdeal p.val x) :
    ∃ e : (MvPolynomial (Set.Iio r × ℕ) A ⧸ divisionIdeal p.val x) ≃+* D.object,
      ∀ a : A, e (Ideal.Quotient.mk _ (MvPolynomial.C a)) = D.algebraMap.toRingHom a := by
  let c : A →+* D.object := D.algebraMap.toRingHom
  let δ := D.object.dividedPowers
  let w (s : Set.Iio r) (n : ℕ) := pdTower δ p.val (c (x s)) (n+1)
  let G := MvPolynomial.eval₂Hom c (fun j : Set.Iio r × ℕ => w j.1 j.2)
  have hmem (s) : c (x s) ∈ D.object.ideal :=
    D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (hx ▸ Ideal.mem_span_range_self))
  have hc (a : A) : c a ∈ G.range := ⟨MvPolynomial.C a, MvPolynomial.eval₂Hom_C ..⟩
  have ht (s) (n : ℕ) : pdTower δ p.val (c (x s)) n ∈ G.range := by
    cases n with
    | zero => exact hc _
    | succ n => exact ⟨MvPolynomial.X (s,n), MvPolynomial.eval₂Hom_X' ..⟩
  have hcancel (k : ℕ) (hk : ¬ p.val ∣ k) (y : D.object) (hy : (k : D.object) * y ∈ G.range) :
      y ∈ G.range := by
    obtain ⟨u, hu'⟩ := hu k hk
    have he : c (↑u⁻¹ : A) * (k : D.object) = 1 := by
      rw [← map_natCast c, ← map_mul, ← hu', Units.inv_mul, map_one]
    simpa only [← mul_assoc, he, one_mul] using G.range.mul_mem (hc (↑u⁻¹ : A)) hy
  have hsurj : Function.Surjective G :=
    envelope_generated (botDPRing A) D x (hx.symm.trans (bot_sup_eq _).symm) G.range hc
      (fun s n => dpow_mem_of_tower δ p (RingHom.id _) G.range hcancel (hmem s) (ht s) n 0)
  obtain ⟨k,hk⟩ := envelope_rational_map D
  have hinj : Function.Injective (k.comp c) := by
    rw [show k.comp c = _ from hk]
    exact Module.Flat.tensorProduct_mk_injective ℤ A ℚ
  obtain ⟨e,_,he⟩ := division_quotient_embedding p.val x c w
    (fun s => pdTower_pow δ p.property.pos (hmem s) 0)
    (fun s n => pdTower_pow δ p.property.pos (hmem s) (n+1)) hsurj k hinj hsat
  exact ⟨e, fun a => (he (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C ..)⟩

/-- Both evaluations of the division algebra are injective by clearing powers
of p and using the common embedding of the coefficient ring into ℚ ⊗ A. -/
private theorem fibre_equiv (p : Nat.Primes) [Module.Flat ℤ A] {r : ℕ} (x : Set.Iio r → A)
    (hu : ∀ n : ℕ, ¬ p.val ∣ n → IsUnit (n : A))
    (hph : Koszul.IsKoszulRegular (fun i : Fin r =>
      Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (x ⟨i.val,i.isLt⟩)))
    {J : Ideal A} (hx : Ideal.span (Set.range x) = J)
    {hb : (botDPRing A).ideal.map (RingHom.id A) ≤ J}
    (D : DividedPowerEnvelope (botDPRing A) (RingHom.id A) J hb)
    {T : Type} [CommRing T] (c : A →+* T) (w : Set.Iio r → ℕ → T)
    (h₀ : ∀ s, c (x s) ^ p.val = (p.val : T) * w s 0)
    (hw : ∀ s n, w s n ^ p.val = (p.val : T) * w s (n+1))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom c (fun j : Set.Iio r × ℕ => w j.1 j.2)))
    (k : T →+* ℚ ⊗[ℤ] A) (hk : k.comp c = Algebra.TensorProduct.includeRight.toRingHom) :
    IsRegular (p.val : T) ∧
      ∃ e : T ≃+* D.object, ∀ a : A, e (c a) = D.algebraMap.toRingHom a := by
  have hpA : IsRegular (p.val : A) := by
    apply isLeftRegular_iff_isRegular.mp
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using
      Module.Flat.isSMulRegular_of_isRegular (M := A)
        (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
  have hsat := cancel_full p.property.pos hpA x hph
  obtain ⟨e,hi,he⟩ := division_quotient_embedding p.val x c w h₀ hw hsurj k
    (by rw [hk]; exact Module.Flat.tensorProduct_mk_injective ℤ A ℚ) hsat
  obtain ⟨g,hg⟩ := pd_presentation p x hu hx D hsat
  refine ⟨isLeftRegular_iff_isRegular.mp ?_, e.symm.trans g, fun a => ?_⟩
  · intro y z hyz
    apply hi
    have eq := congrArg k hyz
    rw [map_mul, map_mul, map_natCast] at eq
    exact (rational_natCast_isUnit p).mul_left_cancel eq
  · have he' : e (Ideal.Quotient.mk _ (MvPolynomial.C a)) = c a :=
      (he _).trans (MvPolynomial.eval₂Hom_C ..)
    rw [RingEquiv.trans_apply, ← he', e.symm_apply_apply, hg]

/-- Paper: Complete Lemma A.4.1.6, p. 507. The algebraic fibre embeds in its rationalization, and the two sets of
recursive generators give an equivalence fixing the reduced coefficients. -/
private theorem algebraic_fibre (L : Ambient P) (p : Nat.Primes) (J : Ideal P)
    {r : ℕ} (v : Fin r → P) (hv : Ideal.span (Set.range v) = J)
    (hgen : Algebra.adjoin P {z | ∃ x ∈ Set.range v, ∃ j, L.fractionIterate p x j = z} =
      L.Ef J p)
    (hph : Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (phIdeal p P) (v i)))
    (hu : ∀ n : ℕ, ¬ p.val ∣ n → IsUnit (n : P)) :
    let i := algebraMap P (L.Ef J p)
    let t := algebraMap S P h
    let B := P ⧸ Ideal.span {t}
    let H := Ideal.span {i t}
    let D := ordinaryEnvelope (botDPRing B) (RingHom.id B)
      (J.map (Ideal.Quotient.mk (Ideal.span {t}))) ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
    IsRegular (p.val : L.Ef J p ⧸ H) ∧
      ∃ e : (L.Ef J p ⧸ H) ≃+* D.object, ∀ a : P,
        e (Ideal.Quotient.mk H (i a)) = D.algebraMap.toRingHom (Ideal.Quotient.mk _ a) := by
  let i := algebraMap P (L.Ef J p)
  let t := algebraMap S P h
  let B := P ⧸ Ideal.span {t}
  let π := Ideal.Quotient.mk (Ideal.span {t})
  let H := Ideal.span {i t}
  let T := L.Ef J p ⧸ H
  let D := ordinaryEnvelope (botDPRing B) (RingHom.id B)
    (J.map π) ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
  let c : B →+* T := Ideal.quotientMap H i (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_span, Set.image_singleton])
  have hc (a : P) : c (π a) = Ideal.Quotient.mk H (i a) := Ideal.quotientMap_mk
  let u (s : Set.Iio r) := v ⟨s.val,s.property⟩
  have hu' : Set.range u = Set.range v := by
    ext a
    exact ⟨fun ⟨s,h⟩ => ⟨⟨s.val,s.property⟩,h⟩, fun ⟨s,h⟩ => ⟨⟨s.val,s.isLt⟩,h⟩⟩
  have huJ (s) : u s ∈ J := by
    rw [← hv, ← hu']
    exact Ideal.mem_span_range_self
  obtain ⟨w,h₀,hw,hs⟩ := divided_generators L J p u huJ (by rw [hu']; exact hgen)
  let x := π ∘ u
  have hx : Ideal.span (Set.range x) = J.map π := by
    rw [Set.range_comp, hu', ← Ideal.map_span, hv]
  have hux (n : ℕ) (hn : ¬ p.val ∣ n) : IsUnit (n : B) := by
    simpa only [map_natCast] using (hu n hn).map π
  have hs' : Function.Surjective (MvPolynomial.eval₂Hom c
      (fun j : Set.Iio r × ℕ => w j.1 j.2)) := by
    intro z
    obtain ⟨y,hy⟩ := hs z
    refine ⟨MvPolynomial.map π y, ?_⟩
    rw [MvPolynomial.eval₂Hom_map_hom, show c.comp π = (Ideal.Quotient.mk H).comp i
      from RingHom.ext hc]
    exact hy
  obtain ⟨k,hk⟩ := rational_evaluation L p J
  have hk' : k.comp c = Algebra.TensorProduct.includeRight.toRingHom := by
    ext a
    exact (congrArg k (hc a)).trans (hk a)
  have : Module.Flat ℤ B := special_coefficient_flat L
  obtain ⟨hp,e,he⟩ := fibre_equiv p x hux (koszul_reduction p t v hph) hx D c w
    (fun s => by rw [show x s = π (u s) from rfl, hc]; exact h₀ s) hw hs' k hk'
  exact ⟨hp,e,fun a => (congrArg e (hc a)).symm.trans (he (π a))⟩

end Fibre

section Specialization
variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The two nonzerodivisor statements and the
coefficient-compatible identification before p-adic completion. -/
public theorem regular_and_fibre {e r : ℕ} (I : Ideal Pₚ[e]) (v : Fin r → Pₚ[e])
    (hv : Ideal.span (Set.range v) = I)
    (hgen : Algebra.adjoin Pₚ[e] {z | ∃ x ∈ Set.range v, ∃ j,
      (toricAmbient p e).fractionIterate p x j = z} = envelopeAlg p I)
    (hph : Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (phIdeal p Pₚ[e]) (v i))) :
    let A := envelopeAlg p I
    let t := algebraMap S A h
    let J := Ideal.span {algebraMap S Pₚ[e] h}
    let D := ordinaryEnvelope (Crystalline.botDPRing (Pₚ[e] ⧸ J)) (RingHom.id _)
      (I.map (Ideal.Quotient.mk J)) ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
    IsRegular t ∧ IsRegular (p.val : A ⧸ Ideal.span {t}) ∧
      ∃ g : (A ⧸ Ideal.span {t}) ≃+* D.object, ∀ a : Pₚ[e],
        g (Ideal.Quotient.mk _ (algebraMap Pₚ[e] A a)) =
          D.algebraMap.toRingHom (Ideal.Quotient.mk J a) := by
  let L := toricAmbient p e
  let Q := Localization (L.denoms p)
  have : Module.Flat S Pₚ[e] := L.flat
  have : Module.Flat Pₚ[e] Q := IsLocalization.flat Q (L.denoms p)
  have : Module.Flat S Q := Module.Flat.trans S Pₚ[e] Q
  have hr : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  have hQ : IsSMulRegular Q h := Module.Flat.isSMulRegular_of_isRegular hr
  refine ⟨isLeftRegular_iff_isRegular.mp ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply hQ
    simp only [Algebra.smul_def]
    exact congrArg Subtype.val hxy
  · have hu (n : ℕ) (hn : ¬ p.val ∣ n) : IsUnit (n : Pₚ[e]) := by
      simpa only [map_intCast, Int.cast_natCast, map_natCast] using
        (isUnit_intCast_Sp p n (fun hn' => hn (Int.natCast_dvd_natCast.mp hn'))).map
          (algebraMap (Sp p) Pₚ[e])
    exact algebraic_fibre L p I v hv hgen hph hu

end Specialization

section Representatives
variable {A : Type} [CommRing A]

private theorem rep_compat (F : System A) (x : F.limit) {i j : ℕ} (hij : i ≤ j)
    {z : A} (hz : Ideal.Quotient.mk (F.level j) z = x.val j) :
    Ideal.Quotient.mk (F.level i) z = x.val i := by
  rw [← F.compat x hij, ← hz, Ideal.Quotient.factor_mk]

private theorem assemble (F : System A) (u : ℕ → A)
    (hu : ∀ n, u (n+1) - u n ∈ F.level n) :
    ∃ y : F.limit, ∀ n, y.val n = Ideal.Quotient.mk (F.level n) (u n) := by
  refine ⟨⟨fun n => Ideal.Quotient.mk _ (u n), TauCeti.mem_ringTowerLimit.mpr ?_⟩, fun _ => rfl⟩
  intro n
  exact (Ideal.Quotient.factor_mk _ _).trans (Ideal.Quotient.eq.mpr (hu n))

end Representatives

section Towers
variable (p : Nat.Primes) (A : Type) [CommRing A] [Algebra S A]
local notation "F" => diagSystem p A
local notation "t" => algebraMap S A h

private def row (m : ℕ) : (F).limit →+* (rectSystem p A m).limit :=
  (F).map (rectSystem p A m) (RingHom.id _) (· + m) (fun _ _ h => Nat.add_le_add_right h m)
    fun a => rectIdeal_anti p A (Nat.le_add_right a m) (Nat.le_add_left m a)

private theorem row_val (m a : ℕ) (x : (F).limit) {z : A}
    (hz : Ideal.Quotient.mk ((F).level (a+m)) z = x.val (a+m)) :
    (row p A m x).val a = Ideal.Quotient.mk (rectIdeal p A a m) z := by
  have hl : (F).level (a+m) ≤ (rectIdeal p A a m).comap (RingHom.id A) :=
    rectIdeal_anti p A (Nat.le_add_right a m) (Nat.le_add_left m a)
  change Ideal.quotientMap _ (RingHom.id _) hl (x.val (a+m)) = _
  rw [← hz, Ideal.quotientMap_mk, RingHom.id_apply]

private theorem row_of (m : ℕ) (z : A) :
    row p A m ((F).of z) = (rectSystem p A m).of z :=
  Subtype.ext (funext fun a => row_val p A m a _ rfl)

private theorem rep_diff (x : (F).limit) (d : ℕ) (u : ℕ → A)
    (hu : ∀ n, Ideal.Quotient.mk ((F).level (n+d)) (u n) = x.val (n+d)) (n : ℕ) :
    u (n+1) - u n ∈ rectIdeal p A (n+d) (n+d) :=
  Ideal.Quotient.eq.mp ((rep_compat F x (Nat.add_le_add_right (Nat.le_succ n) d)
    (hu (n+1))).trans (hu n).symm)

/-- Begin at diagonal precision a + m. At the n-th step, the error terms
remain divisible by pⁿ and hⁿ after factoring off pᵃ and hᵐ respectively.
Their partial sums therefore define two elements of the diagonal limit. -/
private theorem split_rep (x : (F).limit) (a m : ℕ) (hx : (row p A m x).val a = 0) :
    ∃ y z : (F).limit, y * (p.val : (F).limit) ^ a + z * (F).of t ^ m = x := by
  choose u hu using fun n : ℕ => Ideal.Quotient.mk_surjective (x.val (n+(a+m)))
  have hu₀ : u 0 ∈ rectIdeal p A a m := by
    have he := hu 0
    rw [zero_add] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((row_val p A m a _ he).symm.trans hx)
  obtain ⟨b,c,hbc⟩ := Ideal.mem_span_pair.mp hu₀
  choose f g hfg using fun n => Ideal.mem_span_pair.mp (rep_diff p A x _ u hu n)
  let v (n : ℕ) := b + ∑ j ∈ Finset.range n, f j * (p.val : A) ^ (j+m)
  let w (n : ℕ) := c + ∑ j ∈ Finset.range n, g j * t ^ (j+a)
  have hv (n) : v (n+1) = v n + f n * (p.val : A) ^ (n+m) := by
    simp only [v, Finset.sum_range_succ, add_assoc]
  have hw (n) : w (n+1) = w n + g n * t ^ (n+a) := by
    simp only [w, Finset.sum_range_succ, add_assoc]
  have he (n) : v n * (p.val : A) ^ a + w n * t ^ m = u n := by
    induction n with
    | zero => simpa only [v, w, Finset.range_zero, Finset.sum_empty, add_zero] using hbc
    | succ n ih =>
      rw [hv, hw, add_mul (v n), add_mul (w n), add_add_add_comm, ih, mul_assoc, mul_assoc,
        ← pow_add, ← pow_add, show n + m + a = n + (a + m) by omega, Nat.add_assoc, hfg]
      exact add_sub_cancel _ _
  obtain ⟨y,hy⟩ := assemble F v (fun n => by
    rw [hv, add_sub_cancel_left, pow_add, mul_comm ((p.val : A) ^ n), ← mul_assoc]
    exact Ideal.mem_span_pair.mpr ⟨f n * (p.val : A) ^ m, 0, by rw [zero_mul, add_zero]⟩)
  obtain ⟨z,hz⟩ := assemble F w (fun n => by
    rw [hw, add_sub_cancel_left, pow_add, mul_comm (t ^ n), ← mul_assoc]
    exact Ideal.mem_span_pair.mpr ⟨0, g n * t ^ a, by rw [zero_mul, zero_add]⟩)
  refine ⟨y,z,Subtype.ext (funext fun n => ?_)⟩
  rw [← map_natCast (F).of, ← map_pow, ← map_pow]
  change y.val n * Ideal.Quotient.mk _ ((p.val : A) ^ a) +
    z.val n * Ideal.Quotient.mk _ (t ^ m) = x.val n
  rw [hy, hz, ← map_mul, ← map_mul, ← map_add, he]
  exact rep_compat F x (Nat.le_add_right n (a+m)) (hu n)

private theorem rect_result (a m : ℕ) (f : (F).limit →+* A ⧸ rectIdeal p A a m)
    (hf : ∀ x, f x = (row p A m x).val a) :
    Function.Surjective f ∧ RingHom.ker f = Ideal.span {(p.val : (F).limit) ^ a, (F).of t ^ m} := by
  have he (z : A) : f ((F).of z) = Ideal.Quotient.mk _ z := by rw [hf, row_of]; rfl
  constructor
  · intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨(F).of z, he z⟩
  · refine le_antisymm (fun x hx => Ideal.mem_span_pair.mpr
      (split_rep p A x a m ((hf x).symm.trans hx))) ?_
    rw [← map_natCast (F).of, ← map_pow, ← map_pow, Ideal.span_le,
      Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · rw [SetLike.mem_coe, RingHom.mem_ker, he, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, RingHom.mem_ker, he, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Lift a row by subtracting the accumulated h-power errors from its representatives. -/
private theorem row_surjective (m : ℕ) : Function.Surjective (row p A m) := by
  intro x
  let G := rectSystem p A m
  choose u hu using fun n => Ideal.Quotient.mk_surjective (x.val n)
  have hd (n : ℕ) : u (n+1) - u n ∈ rectIdeal p A n m :=
    Ideal.Quotient.eq.mp ((rep_compat G x (Nat.le_succ n) (hu (n+1))).trans (hu n).symm)
  choose f g hfg using fun n => Ideal.mem_span_pair.mp (hd n)
  let w (n : ℕ) := u n - (∑ j ∈ Finset.range n, g j) * t ^ m
  obtain ⟨y,hy⟩ := assemble F w (fun n => by
    apply Ideal.mem_span_pair.mpr
    refine ⟨f n,0,?_⟩
    dsimp only [w]
    rw [Finset.sum_range_succ, zero_mul, add_zero]
    linear_combination hfg n)
  refine ⟨y,Subtype.ext (funext fun a => ?_)⟩
  rw [row_val p A m a _ (hy (a+m)).symm, ← rep_compat G x (Nat.le_add_right a m) (hu (a+m))]
  apply Ideal.Quotient.eq.mpr
  refine Ideal.mem_span_pair.mpr ⟨0,-(∑ j ∈ Finset.range (a+m), g j),?_⟩
  dsimp only [w]
  ring

/-- Regularity of h and of p modulo h lets us cancel h while losing just one
unit of h-precision, with no loss in p-precision. -/
private theorem cancel_h (ht : IsRegular t) (hp : IsRegular (p.val : A ⧸ Ideal.span {t}))
    (a n m : ℕ) (z : A) (hz : z * t ^ m ∈ rectIdeal p A a (n+m)) :
    z ∈ rectIdeal p A a n := by
  induction m with
  | zero => simpa only [pow_zero, mul_one, Nat.add_zero] using hz
  | succ m ih =>
    obtain ⟨b,c,he⟩ := Ideal.mem_span_pair.mp hz
    rw [← Nat.add_assoc, pow_succ t (n+m), pow_succ t m] at he
    have hb : b ∈ Ideal.span {t} := by
      let π := Ideal.Quotient.mk (Ideal.span {t})
      have he' := congrArg π he
      have ht0 : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp only [map_add, map_mul, map_pow, map_natCast, ht0, mul_zero, add_zero] at he'
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (hp.pow a).right (he'.trans (zero_mul _).symm)
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton'.mp hb
    apply ih
    refine Ideal.mem_span_pair.mpr ⟨d,c,ht.right ?_⟩
    dsimp only
    rw [add_mul, mul_right_comm d, mul_assoc c, mul_assoc z]
    exact he

private theorem row_kernel (ht : IsRegular t) (hp : IsRegular (p.val : A ⧸ Ideal.span {t}))
    (m : ℕ) : RingHom.ker (row p A m) = Ideal.span {(F).of t ^ m} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : row p A m x = 0 := hx
    choose u hu using fun n : ℕ => Ideal.Quotient.mk_surjective (x.val (n+m))
    have hmem (n) : u n ∈ rectIdeal p A n m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← row_val p A m n x (hu n), hx']
      rfl
    choose f g hfg using fun n => Ideal.mem_span_pair.mp (hmem n)
    have hg (n) : g (n+1) - g n ∈ (F).level n := by
      apply cancel_h p A ht hp n n m
      obtain ⟨b,c,he⟩ := Ideal.mem_span_pair.mp (rep_diff p A x m u hu n)
      refine Ideal.mem_span_pair.mpr ⟨b * (p.val : A) ^ m - f (n+1) * p.val + f n, c, ?_⟩
      rw [pow_add] at he
      have hs := hfg (n+1)
      rw [pow_succ] at hs
      linear_combination he - hs + hfg n
    obtain ⟨y,hy⟩ := assemble F g hg
    refine Ideal.mem_span_singleton'.mpr ⟨y,Subtype.ext (funext fun n => ?_)⟩
    rw [← map_pow]
    change y.val n * Ideal.Quotient.mk _ (t ^ m) = x.val n
    rw [hy, ← map_mul, ← rep_compat F x (Nat.le_add_right n m) (hu n)]
    apply Ideal.Quotient.eq.mpr
    refine Ideal.mem_span_pair.mpr ⟨-f n,0,?_⟩
    linear_combination -(hfg n)
  · rw [← map_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, row_of]
    apply Subtype.ext
    funext a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show t ^ m ∈ rectIdeal p A a m from
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem diag_h_regular (ht : IsRegular t) (hp : IsRegular (p.val : A ⧸ Ideal.span {t})) :
    IsRegular ((F).of t) := by
  apply isRightRegular_iff_isRegular.mp
  intro x y hxy
  apply Subtype.ext
  funext n
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
  rw [← rep_compat F x (Nat.le_succ n) hu, ← rep_compat F y (Nat.le_succ n) hv]
  apply Ideal.Quotient.eq.mpr
  apply cancel_h p A ht hp n n 1
  apply rectIdeal_anti p A (Nat.le_succ n) le_rfl
  change (u - v) * t ^ 1 ∈ (F).level (n+1)
  rw [pow_one, sub_mul, ← Ideal.Quotient.eq, map_mul, map_mul, hu, hv]
  exact congrArg (fun z : (F).limit => z.val (n+1)) hxy

private theorem row_p_regular (hp : IsRegular (p.val : A ⧸ Ideal.span {t})) :
    IsRegular (p.val : (rectSystem p A 1).limit) := by
  let G := rectSystem p A 1
  apply isRightRegular_iff_isRegular.mp
  intro x y hxy
  apply Subtype.ext
  funext n
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
  have hmem : (u - v) * (p.val : A) ∈ rectIdeal p A (n+1) 1 := by
    change (u - v) * (p.val : A) ∈ (rectSystem p A 1).level (n+1)
    rw [sub_mul, ← Ideal.Quotient.eq, map_mul, map_mul, hu, hv]
    have he : (p.val : G.limit) = G.of p.val := (map_natCast G.of _).symm
    rw [he] at hxy
    exact congrArg (fun z : G.limit => z.val (n+1)) hxy
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hmem
  have hdiv : u - v - a * (p.val : A) ^ n ∈ Ideal.span {t} := by
    let π := Ideal.Quotient.mk (Ideal.span {t})
    have he' := congrArg π he
    have ht0 : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simp only [map_add, map_mul, map_pow, map_natCast, ht0, mul_zero, add_zero,
      pow_succ, ← mul_assoc] at he'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_natCast, sub_eq_zero]
    exact (hp.right he').symm
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hdiv
  rw [← rep_compat G x (Nat.le_succ n) hu, ← rep_compat G y (Nat.le_succ n) hv]
  apply Ideal.Quotient.eq.mpr
  exact Ideal.mem_span_pair.mpr ⟨a,c,by rw [pow_one, hc, add_sub_cancel]⟩

private theorem row_diag (n : ℕ) (x : (F).limit) :
    (row p A n x).val n = x.val n := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+n))
  exact (row_val p A n n _ ha).trans (rep_compat F x (Nat.le_add_right n n) ha)

/-- An h-adic Cauchy sequence stabilizes on each row. Taking the diagonal
of these stable rows constructs its limit. -/
private theorem diag_complete (ht : IsRegular t) (hp : IsRegular (p.val : A ⧸ Ideal.span {t})) :
    IsAdicComplete (Ideal.span {(F).of t}) (F).limit := by
  let I := Ideal.span {(F).of t}
  have he (n : ℕ) (x y : (F).limit) :
      x ≡ y [SMOD I ^ n • (⊤ : Ideal (F).limit)] ↔ row p A n x = row p A n y := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      ← row_kernel p A ht hp, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply Subtype.ext
    funext n
    rw [← row_diag p A n x, (he n x 0).mp (hx n), map_zero]
    rfl
  · intro x hx
    have hs {a b : ℕ} (hab : a ≤ b) : row p A a (x a) = row p A a (x b) :=
      (he a _ _).mp (hx hab)
    have hd (n : ℕ) : (x n).val n = (x (n+1)).val n := by
      rw [← row_diag p A n (x n), hs (Nat.le_succ n), row_diag]
    let y : (F).limit := ⟨fun n => (x n).val n, TauCeti.mem_ringTowerLimit.mpr
      fun n => ((F).compat (x (n+1)) (Nat.le_succ n)).trans (hd n).symm⟩
    refine ⟨y,fun n => (he n _ _).mpr (Subtype.ext (funext fun a => ?_))⟩
    rw [hs (Nat.le_add_left n a)]
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((x (a+n)).val (a+n))
    exact (row_val p A n a _ hb).trans (row_val p A n a y hb).symm

end Towers

section Flat
variable (p : Nat.Primes) {B : Type} [CommRing B]

private theorem padic_flat (f : ℤ_[p.val] →+* B) (hp : IsRegular (p.val : B)) : f.Flat := by
  let := f.toAlgebra
  have : Module.IsTorsionFree ℤ_[p.val] B := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    have hr : IsRegular (f a) := by
      rw [PadicInt.unitCoeff_spec ha, map_mul, map_pow, map_natCast]
      exact ((PadicInt.unitCoeff ha).isUnit.map f).isRegular.mul (hp.pow _)
    change f a * b = 0 at hab
    exact Or.inr (hr.left (hab.trans (mul_zero _).symm))
  exact (inferInstance : Module.Flat ℤ_[p.val] B)

private theorem constant_flat
    (f : (PowerSeries ℤ_[p.val] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p.val])}) →+* B)
    (hp : IsRegular (p.val : B)) : f.Flat := by
  let c : PowerSeries ℤ_[p.val] →+* ℤ_[p.val] := PowerSeries.constantCoeff
  have hc : Function.Surjective c := fun z => ⟨PowerSeries.C z, PowerSeries.constantCoeff_C z⟩
  have hk : Ideal.span {PowerSeries.X} = RingHom.ker c := by
    ext y
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let e := (Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hc)
  have hf := (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp
    (padic_flat p (f.comp e.symm.toRingHom) hp)
  have he : (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
    RingHom.ext fun x => congrArg f (e.symm_apply_apply x)
  rwa [he] at hf

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] (h : R)
    [Module.Flat (R ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap R T)
  have he : h • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem powerSeries_flat (f : PowerSeries ℤ_[p.val] →+* B) {b : B}
    (hf : f PowerSeries.X = b) (hb : IsRegular b) (hc : IsAdicComplete (Ideal.span {b}) B)
    (hp : IsRegular (p.val : B ⧸ Ideal.span {b})) : f.Flat := by
  let R := PowerSeries ℤ_[p.val]
  let X : R := PowerSeries.X
  let I := Ideal.span {X}
  let := f.toAlgebra
  have hI : I.map f = Ideal.span {b} := by rw [Ideal.map_span, Set.image_singleton, hf]
  have hC : IsAdicComplete I B := (IsAdicComplete.map_algebraMap_iff I B).mp (by
    change IsAdicComplete (I.map f) B
    rwa [hI])
  have hreg : IsSMulRegular B X := by
    change IsLeftRegular (f PowerSeries.X)
    rw [hf]
    exact hb.left
  have hp' : IsRegular (p.val : B ⧸ I.map f) := by rwa [hI]
  have hflat : Module.Flat (R ⧸ I) (B ⧸ I.map (algebraMap R B)) :=
    RingHom.flat_algebraMap_iff.mp (constant_flat p _ hp')
  have : Module.Flat (R ⧸ I) (QuotSMulTop X B) := flat_quotSMulTop_of_flat_quotient X
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hreg

end Flat

section Applications
variable (p : Nat.Primes) {A : Type} [CommRing A] [Algebra S A]

private theorem diag_flat (ht : IsRegular (algebraMap S A h))
    (hp : IsRegular (p.val : A ⧸ Ideal.span {algebraMap S A h}))
    (f : (diagSystem p S).limit →+* (diagSystem p A).limit)
    (hf : f ((diagSystem p S).of h) = (diagSystem p A).of (algebraMap S A h)) :
    f.Flat := by
  let B := (diagSystem p A).limit
  let b : B := (diagSystem p A).of (algebraMap S A h)
  have hk : RingHom.ker (row p A 1) = Ideal.span {b} := by
    rw [row_kernel p A ht hp, pow_one]
  let g := (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (row_surjective p A 1))
  have hp' : IsRegular (p.val : B ⧸ Ideal.span {b}) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y hxy
    apply g.injective
    have he := congrArg g hxy
    rw [map_mul, map_mul, map_natCast] at he
    exact (row_p_regular p A hp).left he
  obtain ⟨e,he⟩ := exists_apEquiv p
  have he' : e.symm PowerSeries.X = (diagSystem p S).of h := by
    rw [← toAp_h p, ← he, e.symm_apply_apply]
  have hflat := powerSeries_flat p (f.comp e.symm.toRingHom)
    ((congrArg f he').trans hf) (diag_h_regular p A ht hp) (diag_complete p A ht hp) hp'
  have hcomp := (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hflat
  have heq : (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
    RingHom.ext fun x => congrArg f (e.symm_apply_apply x)
  rwa [heq] at hcomp

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.6, p. 507. Use the principal adic flatness criterion at h,
with p-torsion-freeness on the completed first row. -/
public theorem flat (ht : IsRegular (algebraMap S (envelopeAlg p I) h))
    (hp : IsRegular (p.val : envelopeAlg p I ⧸ Ideal.span {algebraMap S (envelopeAlg p I) h})) :
    (apToEnvelope p I).Flat := by
  apply diag_flat p ht hp (apToEnvelope p I)
  exact Subtype.ext (funext fun _ => Ideal.quotientMap_mk)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The finite rectangular projection is a quotient for every ideal I. -/
public theorem rect (a m : ℕ) :
    let f := (hPrecToRect p I m a).comp (completeToHPrec p I m)
    Function.Surjective f ∧ RingHom.ker f = rectIdeal p (envelopeComplete p I) a m :=
  rect_result p (envelopeAlg p I) a m _ (fun _ => rfl)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The quotient modulo hᵐ is the m-th row of the rectangular system. -/
public theorem hprec (ht : IsRegular (algebraMap S (envelopeAlg p I) h))
    (hp : IsRegular (p.val : envelopeAlg p I ⧸ Ideal.span {algebraMap S (envelopeAlg p I) h}))
    (m : ℕ) :
    Function.Surjective (completeToHPrec p I m) ∧
      RingHom.ker (completeToHPrec p I m) = Ideal.span {algebraMap S (envelopeComplete p I) h ^ m} :=
  ⟨row_surjective p (envelopeAlg p I) m, row_kernel p (envelopeAlg p I) ht hp m⟩

end Applications

section CompletionEquiv
variable {A B : Type} [CommRing A] [CommRing B]

private theorem limit_equiv (F : System A) (G : System B) (f : A →+* B)
    (he : ∀ n, ∃ e : (A ⧸ F.level n) ≃+* B ⧸ G.level n, ∀ a,
      e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a)) :
    ∃ e : F.limit ≃+* G.limit, ∀ a : A, e (F.of a) = G.of (f a) := by
  choose e h using he
  have hc (n : ℕ) (z : A ⧸ F.level (n+1)) :
      G.step n (e (n+1) z) = e n (F.step n z) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [h, System.step, System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, h]
  let g : F.limit →+* G.limit :=
    { toFun := fun x => ⟨fun n => e n (x.val n), TauCeti.mem_ringTowerLimit.mpr
        (fun n => (hc n _).trans (congrArg (e n) (F.compat x (Nat.le_succ n))))⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (e n))
      map_one' := Subtype.ext (funext fun n => map_one (e n))
      map_add' := fun x y => Subtype.ext (funext fun n => map_add (e n) _ _)
      map_mul' := fun x y => Subtype.ext (funext fun n => map_mul (e n) _ _) }
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      exact Subtype.ext (funext fun n => (e n).injective
        (congrArg (fun z : G.limit => z.val n) hxy))
    · intro y
      let x := fun n => (e n).symm (y.val n)
      have hx (n) : e n (x n) = y.val n := (e n).apply_symm_apply _
      refine ⟨⟨x,TauCeti.mem_ringTowerLimit.mpr ?_⟩,Subtype.ext (funext hx)⟩
      intro n
      apply (e n).injective
      rw [← hc, hx, hx]
      exact G.compat y (Nat.le_succ n)
  exact ⟨RingEquiv.ofBijective g hg,fun a => Subtype.ext (funext fun n => h n a)⟩

/-- Paper: Complete Lemma A.4.1.6, p. 507. A coefficient-compatible identification modulo h
induces one on the p-complete first row. -/
public theorem special [Algebra S A] (p : Nat.Primes)
    (e : (A ⧸ Ideal.span {algebraMap S A h}) ≃+* B) (G : System B)
    (hG : ∀ n, G.level n = Ideal.span {(p.val : B) ^ n}) :
    ∃ g : (rectSystem p A 1).limit ≃+* G.limit, ∀ a : A,
      g ((rectSystem p A 1).of a) = G.of (e (Ideal.Quotient.mk _ a)) := by
  apply limit_equiv _ _ (e.toRingHom.comp (Ideal.Quotient.mk _))
  intro n
  let t := algebraMap S A h
  have h₁ : (rectSystem p A 1).level n = Ideal.span {(p.val : A) ^ n, t} := by
    change rectIdeal p A n 1 = _
    rw [rectIdeal, pow_one]
  let J := Ideal.span {(p.val : A ⧸ Ideal.span {t}) ^ n}
  have h₂ : G.level n = J.map e.toRingHom := by
    rw [hG, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  obtain ⟨d,hd⟩ := doubleQuot p t n
  refine ⟨(Ideal.quotEquivOfEq h₁).trans (d.trans (Ideal.quotientEquiv J _ e h₂)), fun a => ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingEquiv.trans_apply, hd]
  exact Ideal.quotientEquiv_mk _ _ _ _ _

end CompletionEquiv

end Masullo.ADI.Primewise.KoszulReduction
