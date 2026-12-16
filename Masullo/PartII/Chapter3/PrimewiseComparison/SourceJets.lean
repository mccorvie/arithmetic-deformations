module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Division
public import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
public import TauCeti.RingTheory.Prismatic.Orientation
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets_Imports
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Approximation

/-!
# Raw source equations on the closed fibre

Theorem II.3.7.1.2, pp. 202–204.
For the source the numerator is the lifted equation itself. Work with actual
δ-iterates, allowing the new coordinate jets in the coefficients. The leading
coefficient at order `n+1` is the image of `δ(d)^(p^n)`. An orientation gives a
unit. Normalization on the crystalline fibre gives one.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

section
variable {A T : Type*} [CommRing A] [CommRing T] (p : ℕ) [DeltaRing p A]
    (f : A →+* T) (K : Subring T)

private theorem correction_closed (S : Subring A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    addCorrection p x y ∈ S := by
  rw [addCorrection_def]
  apply S.neg_mem
  exact S.sum_mem fun _ _ =>
    S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)

/-- The elements whose first n jets land in K. This does not require δ on T. -/
private def jetRing : ℕ → Subring A
  | 0 => ⊤
  | n+1 =>
    let R := jetRing n
    { carrier := {x | x ∈ R ∧ f x ∈ K ∧ delta p x ∈ R}
      zero_mem' := ⟨R.zero_mem, by rw [map_zero]; exact K.zero_mem,
        by rw [delta_zero]; exact R.zero_mem⟩
      one_mem' := ⟨R.one_mem, by rw [map_one]; exact K.one_mem,
        by rw [delta_one]; exact R.zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, fx, dx⟩ ⟨hy, fy, dy⟩
        exact ⟨R.add_mem hx hy, by rw [map_add]; exact K.add_mem fx fy,
          by rw [delta_add]; exact R.add_mem (R.add_mem dx dy) (correction_closed p R hx hy)⟩
      neg_mem' := by
        rintro x ⟨hx, fx, dx⟩
        refine ⟨R.neg_mem hx, by rw [map_neg]; exact K.neg_mem fx, ?_⟩
        rw [delta_neg]
        exact R.sub_mem (R.neg_mem dx) (correction_closed p R hx (R.neg_mem hx))
      mul_mem' := by
        rintro x y ⟨hx, fx, dx⟩ ⟨hy, fy, dy⟩
        refine ⟨R.mul_mem hx hy, by rw [map_mul]; exact K.mul_mem fx fy, ?_⟩
        rw [delta_mul]
        exact R.add_mem (R.add_mem (R.mul_mem (R.pow_mem hx _) dy)
          (R.mul_mem (R.pow_mem hy _) dx)) (R.mul_mem (R.mul_mem (natCast_mem R _) dx) dy) }

private theorem jetRing_succ {n : ℕ} {x : A} :
    x ∈ jetRing p f K (n+1) ↔
      x ∈ jetRing p f K n ∧ f x ∈ K ∧ delta p x ∈ jetRing p f K n := by
  rw [jetRing]
  rfl

private theorem mem_jetRing {n : ℕ} {x : A} :
    x ∈ jetRing p f K n ↔ ∀ i < n, f ((delta p)^[i] x) ∈ K := by
  induction n generalizing x with
  | zero => simp [jetRing]
  | succ n ih =>
    rw [jetRing_succ, ih, ih]
    constructor
    · rintro ⟨_, h, h'⟩ (_ | i) hi
      · exact h
      · rw [Function.iterate_succ_apply]
        exact h' i (Nat.lt_of_succ_lt_succ hi)
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h 0 n.succ_pos,
        fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

/-- Adding a term controlled through order n only changes the n-th jet by a
coefficient, provided the lower jets of the original term are controlled. -/
private theorem jet_add (n : ℕ) {x y : A} (hx : x ∈ jetRing p f K n)
    (hy : y ∈ jetRing p f K (n+1)) :
    f ((delta p)^[n] (x + y)) - f ((delta p)^[n] x) ∈ K := by
  induction n generalizing x y with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, map_add, add_sub_cancel_left]
    exact ((jetRing_succ p f K).mp hy).2.1
  | succ n ih =>
    obtain ⟨_, _, dx⟩ := (jetRing_succ p f K).mp hx
    obtain ⟨hy', _, dy⟩ := (jetRing_succ p f K).mp hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, delta_add, add_assoc]
    exact ih dx ((jetRing p f K (n+1)).add_mem dy (correction_closed p _ hx hy'))

private theorem jet_add_both (n : ℕ) {x y : A} (hx : x ∈ jetRing p f K n)
    (hy : y ∈ jetRing p f K n) :
    f ((delta p)^[n] (x + y)) - (f ((delta p)^[n] x) + f ((delta p)^[n] y)) ∈ K := by
  induction n generalizing x y with
  | zero => simp only [Function.iterate_zero_apply, map_add, sub_self, K.zero_mem]
  | succ n ih =>
    have dx := ((jetRing_succ p f K).mp hx).2.2
    have dy := ((jetRing_succ p f K).mp hy).2.2
    have hc := jet_add p f K n ((jetRing p f K n).add_mem dx dy) (correction_closed p _ hx hy)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      delta_add, ← sub_add_sub_cancel _ (f ((delta p)^[n] (delta p x + delta p y)))]
    exact K.add_mem hc (ih dx dy)

variable [hp : Fact p.Prime]

private theorem jet_frobenius (h : (p : T) = 0) {n : ℕ} {x : A}
    (hx : x ∈ jetRing p f K n) :
    frobenius p A x ∈ jetRing p f K n := by
  rw [mem_jetRing] at hx ⊢
  intro i hi
  have hc : Function.Commute (frobenius p A) (delta p) := fun a => (delta_frobenius a).symm
  rw [← hc.iterate_right i x, frobenius_apply, map_add, map_pow, map_mul, map_natCast, h,
    zero_mul, add_zero]
  exact K.pow_mem (hx i hi) _

/-- Multiplication by d delays the first uncontrolled jet by one step. Applying
the same induction to p times δz controls the p-th power in the product rule. -/
private theorem jet_mul (h : (p : T) = 0) (n : ℕ) {d z : A} (hd : f d = 0)
    (hd' : d ∈ jetRing p f K (n+2)) (hz : z ∈ jetRing p f K n) :
    d * z ∈ jetRing p f K (n+1) ∧
    f ((delta p)^[n+1] (d * z)) - f (delta p d) ^ (p^n) * f ((delta p)^[n] z) ^ p ∈ K := by
  induction n generalizing d z with
  | zero =>
    constructor
    · rw [mem_jetRing]
      intro i hi
      rw [Nat.lt_one_iff.mp hi, Function.iterate_zero_apply, map_mul, hd, zero_mul]
      exact K.zero_mem
    · simp only [Function.iterate_one, Function.iterate_zero_apply, delta_mul, map_add, map_mul,
        map_pow, map_natCast, h, hd, zero_pow hp.out.ne_zero, zero_mul, zero_add, add_zero,
        pow_zero, pow_one, mul_comm (f z ^ p), sub_self, K.zero_mem]
  | succ n ih =>
    have hf (a : A) : f (frobenius p A a) = f a ^ p := by
      rw [frobenius_apply, map_add, map_pow, map_mul, map_natCast, h, zero_mul, add_zero]
    obtain ⟨hd₁, _, hd₂⟩ := (jetRing_succ p f K).mp hd'
    have dz := ((jetRing_succ p f K).mp hz).2.2
    obtain ⟨hl, he⟩ := ih (show f (frobenius p A d) = 0 by
      rw [hf, hd, zero_pow hp.out.ne_zero]) (jet_frobenius p f K h hd₁) dz
    have hz' : z ^ p ∈ jetRing p f K (n+2) := by
      obtain ⟨hm, htop⟩ := ih ((map_natCast f p).trans h) (natCast_mem _ p) dz
      have hs := (jetRing p f K (n+1)).sub_mem (jet_frobenius p f K h hz) hm
      rw [frobenius_apply, add_sub_cancel_right] at hs
      have hc := jet_add_both p f K (n+1) hs hm
      have hφ : Function.Commute (frobenius p A) (delta p) := fun a => (delta_frobenius a).symm
      rw [← frobenius_apply, ← hφ.iterate_right (n+1) z, hf] at hc
      rw [delta_natCast_self, map_sub, map_one, map_pow, map_natCast, h,
        zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero, one_pow, one_mul,
        ← Function.iterate_succ_apply] at htop
      rw [mem_jetRing]
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact (mem_jetRing p f K).mp hs i hlt
      have hh := K.neg_mem (K.add_mem hc htop)
      convert hh using 1
      ring
    have hr := (jetRing p f K (n+2)).mul_mem hd₂ hz'
    have eq : delta p (d * z) = frobenius p A d * delta p z + delta p d * z ^ p := by
      rw [delta_mul, frobenius_apply]
      ring
    constructor
    · rw [mem_jetRing]
      rintro (_ | i) hi
      · rw [Function.iterate_zero_apply, map_mul, hd, zero_mul]
        exact K.zero_mem
      · rw [Function.iterate_succ_apply, eq]
        exact (mem_jetRing p f K).mp
          ((jetRing p f K (n+1)).add_mem hl ((jetRing_succ p f K).mp hr).1) i
          (Nat.lt_of_succ_lt_succ hi)
    · rw [delta_frobenius, hf, ← pow_mul, ← pow_succ', ← Function.iterate_succ_apply] at he
      have ha := K.add_mem (jet_add p f K (n+1) hl hr) he
      rw [sub_add_sub_cancel, ← eq, ← Function.iterate_succ_apply] at ha
      exact ha

end

universe u
section
open MvPolynomial (aeval)
variable (p : ℕ) [hp : Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "c" => algebraMap B P
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "Z" => fun e : E => (FreeDeltaAlgebra.X (Sum.inr e) 0 : P)

/-- The raw equation of order n, before saturation or completion. -/
@[expose] def sourceJet (e : E) (n : ℕ) : P :=
  (delta p)^[n] (c d * Z e - aeval Y (g e))

/-- The ideal of all raw jets is the δ-stabilization of the division equations. -/
theorem sourceJet_span :
    Ideal.span (Set.range fun j : E × ℕ => sourceJet p d g j.1 j.2) =
      deltaStabilization p (divisionRelations p d g) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨e, n⟩, rfl⟩
    exact iterate_delta_mem_deltaStabilization (Ideal.subset_span (Set.mem_range_self e)) n
  · apply ClosureOperator.closure_min
    · apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      exact Ideal.subset_span ⟨(e, 0), rfl⟩
    · rw [isClosed_deltaStabilization_iff, forall_delta_mem_span_iff]
      rintro _ ⟨⟨e, n⟩, rfl⟩
      exact Ideal.subset_span ⟨(e, n+1), Function.iterate_succ_apply' _ _ _⟩

/-- Only containment into the saturated ideal is automatic. -/
theorem sourceJet_le_saturation :
    deltaStabilization p (divisionRelations p d g) ≤
      deltaSaturation p (c d) (divisionRelations p d g) :=
  ClosureOperator.closure_min (le_deltaSaturation p _ _)
    (isClosed_deltaStabilization_iff.mpr (delta_mem_deltaSaturation p _ _))

variable {T : Type*} [CommRing T] (f : FreeDeltaAlgebra p B (V ⊕ E) →+* T)

/-- The initial equation on d = 0 is the negative of the given polynomial. -/
theorem sourceJet_zero (hd : f (c d) = 0) (e : E) :
    f (sourceJet p d g e 0) = -f (aeval Y (g e)) := by
  rw [sourceJet, Function.iterate_zero_apply, map_sub, map_mul, hd, zero_mul, zero_sub]

/-- The first jet retains δ of the negative numerator, including the sign correction at 2. -/
theorem sourceJet_one (h : (p : T) = 0) (hd : f (c d) = 0) (e : E) :
    f (sourceJet p d g e 1) =
      f (c (delta p d)) * f (Z e) ^ p + f (delta p (-aeval Y (g e))) := by
  rw [sourceJet, Function.iterate_one, sub_eq_add_neg, delta_add, delta_mul]
  simp only [map_add, map_mul, map_pow, map_natCast, map_addCorrection, hd, h,
    zero_pow hp.out.ne_zero, zero_mul, zero_add, add_zero, addCorrection_zero_left,
    FreeDeltaAlgebra.delta_algebraMap, mul_comm (f (Z e) ^ p)]

private theorem jets_scalar (K : Subring T) (hc : ∀ b, f (c b) ∈ K) (n : ℕ) (b : B) :
    c b ∈ jetRing p f K n := by
  induction n generalizing b with
  | zero => rw [jetRing]; trivial
  | succ n ih =>
    rw [jetRing_succ, FreeDeltaAlgebra.delta_algebraMap]
    exact ⟨ih b, hc b, ih _⟩

private theorem jets_numerator (K : Subring T) (hc : ∀ b, f (c b) ∈ K) (n : ℕ)
    (hy : ∀ i : V, ∀ j < n, f (FreeDeltaAlgebra.X (.inl i) j) ∈ K)
    (a : MvPolynomial V B) : aeval Y a ∈ jetRing p f K n := by
  induction a using MvPolynomial.induction_on with
  | C b => rw [MvPolynomial.aeval_C]; exact jets_scalar p f K hc n b
  | add a b ha hb => rw [map_add]; exact (jetRing p f K n).add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.aeval_X]
    apply (jetRing p f K n).mul_mem ha
    rw [mem_jetRing]
    intro j hj
    rw [FreeDeltaAlgebra.delta_iterate_X, zero_add]
    exact hy i j hj

/-- Triangularity on V(p,d) in the actual free δ-algebra. The subring K can be
generated by scalars, y-jets through order n+1 and the indicated z-jets below n.
The tail contains no lower positive powers of the new variable. -/
theorem sourceJet_fibre (h : (p : T) = 0) (hd : f (c d) = 0)
    (K : Subring T) (hc : ∀ b, f (c b) ∈ K) (e : E) (n : ℕ)
    (hy : ∀ i : V, ∀ j ≤ n+1, f (FreeDeltaAlgebra.X (.inl i) j) ∈ K)
    (hz : ∀ j < n, f (FreeDeltaAlgebra.X (.inr e) j) ∈ K) :
    f (sourceJet p d g e n) ∈ K ∧ ∃ b ∈ K, f (sourceJet p d g e (n+1)) =
      f (c (delta p d)) ^ (p^n) * f (FreeDeltaAlgebra.X (.inr e) n) ^ p + b := by
  have hZ : Z e ∈ jetRing p f K n := by
    rw [mem_jetRing]
    intro j hj
    rw [FreeDeltaAlgebra.delta_iterate_X, zero_add]
    exact hz j hj
  obtain ⟨hm, ht⟩ := jet_mul p f K h n hd (jets_scalar p f K hc _ d) hZ
  have hb := jets_numerator p f K hc (n+2) (fun i j hj => hy i j (Nat.le_of_lt_succ hj)) (g e)
  constructor
  · exact (mem_jetRing p f K).mp ((jetRing p f K (n+1)).sub_mem hm
      ((jetRing_succ p f K).mp hb).1) n (Nat.lt_succ_self _)
  · have ha := K.add_mem (jet_add p f K (n+1) hm ((jetRing p f K (n+2)).neg_mem hb)) ht
    rw [sub_add_sub_cancel, ← sub_eq_add_neg, FreeDeltaAlgebra.delta_algebraMap,
      FreeDeltaAlgebra.delta_iterate_X, zero_add] at ha
    exact ⟨_, ha, (add_sub_cancel ..).symm⟩

/-- Testing with zₙ as the indeterminate gives a monic polynomial of degree p
when the image of δd is one. The coefficient ring need not be reduced. -/
theorem sourceJet_monic {L : Type*} [CommRing L] [Nontrivial L]
    (q : P →+* Polynomial L) (h : (p : L) = 0)
    (hd : q (c d) = 0) (hδ : q (c (delta p d)) = 1)
    (hc : ∀ b, q (c b) ∈ Polynomial.C.range) (e : E) (n : ℕ)
    (hy : ∀ i : V, ∀ j ≤ n+1, q (FreeDeltaAlgebra.X (.inl i) j) ∈ Polynomial.C.range)
    (hz : ∀ j < n, q (FreeDeltaAlgebra.X (.inr e) j) ∈ Polynomial.C.range)
    (hx : q (FreeDeltaAlgebra.X (.inr e) n) = Polynomial.X) :
    (q (sourceJet p d g e (n+1))).Monic ∧
      (q (sourceJet p d g e (n+1))).natDegree = p := by
  have h' : (p : Polynomial L) = 0 :=
    (map_natCast Polynomial.C p).symm.trans ((congrArg Polynomial.C h).trans (map_zero _))
  obtain ⟨b, ⟨a, ha⟩, he⟩ := (sourceJet_fibre p d g q h' hd _ hc e n hy hz).2
  rw [he, hδ, one_pow, one_mul, hx, ← ha]
  exact ⟨Polynomial.monic_X_pow_add_C _ hp.out.ne_zero, Polynomial.natDegree_X_pow_add_C⟩

/-- At order two, z₀ is allowed in the constant term, and the coefficient of
z₁^p is the p-th power of the first leading coefficient. -/
theorem sourceJet_two (h : (p : T) = 0) (hd : f (c d) = 0)
    (K : Subring T) (hc : ∀ b, f (c b) ∈ K) (e : E)
    (hy : ∀ i : V, ∀ j ≤ 2, f (FreeDeltaAlgebra.X (.inl i) j) ∈ K)
    (hz : f (Z e) ∈ K) :
    ∃ b ∈ K, f (sourceJet p d g e 2) =
      f (c (delta p d)) ^ p * f (FreeDeltaAlgebra.X (.inr e) 1) ^ p + b := by
  simpa only [pow_one] using (sourceJet_fibre p d g f h hd K hc e 1 hy
    (fun j hj => (Nat.lt_one_iff.mp hj).symm ▸ hz)).2

end

section
open MvPolynomial (aeval)
variable {B : Type u} [CommRing B] [DeltaRing 2 B] {V E : Type*}
local notation "P" => FreeDeltaAlgebra 2 B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)

/-- In characteristic two, the quadratic correction for the negative numerator
must be retained. This calculation is before imposing the initial equation. -/
theorem sourceJet_one_at_two (d : B) (g : E → MvPolynomial V B) {T : Type*} [CommRing T]
    (f : P →+* T) (h : (2 : T) = 0) (hd : f (algebraMap B P d) = 0) (e : E) :
    let b := aeval Y (g e)
    f (sourceJet 2 d g e 1) =
      f (algebraMap B P (delta 2 d)) * f (FreeDeltaAlgebra.X (.inr e) 0) ^ 2 +
        (-f (delta 2 b) - f b ^ 2) := by
  intro b
  have hc : addCorrection 2 b (-b) = b ^ 2 := by
    rw [addCorrection_def, show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton,
      show (2 : ℕ).choose 1 / 2 = 1 by decide, Nat.cast_one, mul_one, pow_one,
      show 2 - 1 = (1 : ℕ) by rfl, pow_one, mul_neg, neg_neg, sq]
  rw [sourceJet_one 2 d g f (by simpa only [Nat.cast_ofNat] using h) hd e,
    delta_neg, hc, map_sub, map_neg, map_pow]

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "d" => algebraMap A B (N.d p)
local notation "IB" => G.I.map (algebraMap A B)
local instance sec5_sourcePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- At a prime over (p,d), the normalized orientation on the completed base
has δ-residue one. The passage through IB uses equality of radicals. -/
theorem sourceJet_delta_residue [DeltaRing p.val (CompletedBase G p)]
    (hδ : ∀ b : B, delta p.val b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
    (a : Ideal B) [ha : a.IsPrime] (hp : (p.val : B) ∈ a) (hd : d ∈ a) :
    Ideal.Quotient.mk a (delta p.val d) = 1 := by
  let m := a.comap (algebraMap A B)
  have hm : m.IsPrime := Ideal.comap_isPrime _ _
  have hle : Ideal.span {(p.val : A)} ⊔ G.J p ≤ m := by
    rw [← N.generates, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨show algebraMap A B (p.val : A) ∈ a by rwa [map_natCast], hd⟩
  have hI : IB ≤ a := by
    apply Ideal.map_le_iff_le_comap.mpr
    refine (le_sup_right : G.I ≤ Ideal.span {(p.val : A)} ⊔ G.I).trans (Ideal.le_radical.trans ?_)
    rw [G.radical_eq]
    exact (Ideal.radical_mono hle).trans hm.isRadical.radical.le
  obtain ⟨D, hD⟩ := crystallineBase_delta N p
  let := D
  let l := Ideal.Quotient.factor hI
  have h₀ : Ideal.Quotient.mk IB d = (p.val : B ⧸ IB) := by
    let r := Ideal.quotientMap IB (algebraMap A B) (Ideal.le_comap_map)
    exact (congrArg r (N.residue p)).trans (map_natCast r p.val)
  have he : Ideal.Quotient.mk IB (delta p.val d) =
      delta p.val (Ideal.Quotient.mk IB d) := by rw [hδ]; exact (hD _).symm
  rw [← Ideal.Quotient.factor_mk hI, he, h₀, delta_natCast_self, map_sub, map_one,
    map_pow, map_natCast, show (p.val : B ⧸ a) = 0 by
      simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hp),
    zero_pow (Nat.sub_ne_zero_of_lt p.property.one_lt), sub_zero]

end

section
open MvPolynomial
variable (p : ℕ) (B : Type u) [CommRing B] (S : Type*)

/-- The ordinary polynomial coordinates of the free δ-algebra. -/
def sourceJetEquiv : FreeDeltaAlgebra p B S ≃ₐ[B] MvPolynomial (S × ℕ) B :=
  (FreeDeltaAlgebra.equivTensorProduct p B S).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
      (FreeDeltaRing.equivMvPolynomial p S).toIntAlgEquiv).trans (algebraTensorAlgEquiv ℤ B))

/-- The coordinates are the δ-iterates themselves. -/
theorem sourceJetEquiv_X (i : S) (j : ℕ) :
    sourceJetEquiv p B S (FreeDeltaAlgebra.X i j) = X (i, j) := by
  rw [sourceJetEquiv, AlgEquiv.trans_apply, FreeDeltaAlgebra.equivTensorProduct_X,
    AlgEquiv.trans_apply]
  change algebraTensorAlgEquiv ℤ B
    (TensorProduct.tmul ℤ (1 : B) (FreeDeltaRing.equivMvPolynomial p S (FreeDeltaRing.X i j))) = _
  rw [FreeDeltaRing.equivMvPolynomial_X, algebraTensorAlgEquiv_tmul, map_X, one_smul]

/-- Keep the coordinates of orders 0 through n, setting all others to zero. -/
def sourceJetBox (n : ℕ) :
    FreeDeltaAlgebra p B S →ₐ[B] MvPolynomial (S × Fin (n+1)) B :=
  (aeval (fun j : S × ℕ => if h : j.2 ≤ n then X (j.1, (⟨j.2, Nat.lt_succ_of_le h⟩ : Fin (n+1))) else 0)).comp
    (sourceJetEquiv p B S).toAlgHom

/-- On the retained variables the box projection is just reindexing. -/
theorem sourceJetBox_X (n : ℕ) (i : S) (j : ℕ) (hj : j ≤ n) :
    sourceJetBox p B S n (FreeDeltaAlgebra.X i j) = X (i, ⟨j, Nat.lt_succ_of_le hj⟩) := by
  rw [sourceJetBox, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, sourceJetEquiv_X,
    aeval_X, dite_eq_left hj]

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)

/-- Each equation in a finite box lifts back to the original raw jet. This
also bounds the coordinate jets needed before taking the fibre. -/
theorem sourceJetBox_lift (n : ℕ) (e : E) (m : ℕ) (hm : m ≤ n) :
    rename (fun j : (V ⊕ E) × Fin (n+1) => (j.1, j.2.val))
      (sourceJetBox p B (V ⊕ E) n (sourceJet p d g e m)) =
        sourceJetEquiv p B (V ⊕ E) (sourceJet p d g e m) := by
  let L := (rename (fun j : (V ⊕ E) × Fin (n+1) => (j.1, j.2.val))).comp
    (sourceJetBox p B (V ⊕ E) n)
  let R := sourceJetEquiv p B (V ⊕ E)
  let K := L.toRingHom.eqLocus R.toRingHom
  let f := RingHom.id P
  have hc (b : B) : f (algebraMap B P b) ∈ K := (L.commutes b).trans (R.commutes b).symm
  have hx (i : V ⊕ E) (j : ℕ) (hj : j < m+1) : f (FreeDeltaAlgebra.X i j) ∈ K := by
    change L (FreeDeltaAlgebra.X i j) = R (FreeDeltaAlgebra.X i j)
    rw [AlgHom.comp_apply, sourceJetBox_X p B _ _ _ _ ((Nat.le_of_lt_succ hj).trans hm),
      rename_X, sourceJetEquiv_X]
  have hz : (FreeDeltaAlgebra.X (Sum.inr e) 0 : P) ∈ jetRing p f K (m+1) := by
    rw [mem_jetRing]
    intro j hj
    rw [FreeDeltaAlgebra.delta_iterate_X, zero_add]
    exact hx _ j hj
  exact (mem_jetRing p f K).mp
    ((jetRing p f K (m+1)).sub_mem
      ((jetRing p f K (m+1)).mul_mem (jets_scalar p f K hc _ d) hz)
      (jets_numerator p f K hc _ (fun i => hx (.inl i)) (g e))) m (Nat.lt_succ_self _)

end

section
variable {E : Type*}

/-- List the equations by increasing order, in chart order within each row. -/
@[expose] def sourceJetIndices (es : List E) : ℕ → List (E × ℕ)
  | 0 => es.map (fun e => (e, 0))
  | m+1 => sourceJetIndices es m ++ es.map (fun e => (e, m+1))

/-- A box contains exactly the requested equations through the given order. -/
theorem mem_sourceJetIndices (es : List E) (n : ℕ) (j : E × ℕ) :
    j ∈ sourceJetIndices es n ↔ j.1 ∈ es ∧ j.2 ≤ n := by
  rcases j with ⟨e, t⟩
  induction n with
  | zero => simp [sourceJetIndices, eq_comm]
  | succ n ih =>
    simp only [sourceJetIndices, List.mem_append, ih, List.mem_map, Prod.mk.injEq,
      Nat.le_succ_iff, and_or_left]
    simp [eq_comm]

private theorem jet_indices_induction (es : List E) (hd : es.Nodup) (n : ℕ)
    (Q : List (E × ℕ) → Prop) (h₀ : Q (sourceJetIndices es 0))
    (step : ∀ m < n, ∀ e : E, ∀ js, Q js → (∀ j ∈ js, ∀ t < j.2, (j.1, t) ≠ (e, m)) →
      Q (js ++ [(e, m+1)])) : Q (sourceJetIndices es n) := by
  suffices h : ∀ b ≤ n, Q (sourceJetIndices es b) from h _ le_rfl
  intro b
  induction b with
  | zero => exact fun _ => h₀
  | succ b ih =>
    intro hb
    have row (ys : List E) (hy : ys.Nodup) :
        Q (sourceJetIndices es b ++ ys.map (fun i => (i, b+1))) := by
      induction ys using List.reverseRecOn with
      | nil => simpa only [List.map_nil, List.append_nil] using ih (Nat.le_of_succ_le hb)
      | append_singleton ys i ih' =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        apply step b hb i _ (ih' (List.nodup_append'.mp hy).1)
        rintro ⟨v, j⟩ h t ht he
        obtain ⟨hvi, htb⟩ := Prod.mk.inj he
        subst i t
        rcases List.mem_append.mp h with h|h
        · exact (Nat.not_lt_of_ge ((mem_sourceJetIndices es b (v, j)).mp h).2) ht
        · obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
          exact (List.nodup_append'.mp hy).2.2 hw (List.mem_singleton.mpr (congrArg Prod.fst eq))
    exact row es hd

end

section
open MvPolynomial
variable {R T σ : Type*} [CommRing R] [CommRing T] [DecidableEq σ]

/-- Probe a single variable, leaving all others at their quotient values. -/
private def sourceProbe (q : MvPolynomial σ R →+* T) (k : σ) :
    MvPolynomial σ R →+* Polynomial T :=
  eval₂Hom (Polynomial.C.comp (q.comp C))
    (fun i => if i = k then Polynomial.X else Polynomial.C (q (X i)))

private theorem sourceProbe_eval (q : MvPolynomial σ R →+* T) (k : σ) :
    (Polynomial.evalRingHom (q (X k))).comp (sourceProbe q k) = q := by
  apply ringHom_ext
  · intro a
    change Polynomial.eval _ (eval₂Hom _ _ (C a)) = _
    rw [eval₂Hom_C]
    exact Polynomial.eval_C
  · intro i
    change Polynomial.eval _ (eval₂Hom _ _ (X i)) = _
    rw [eval₂Hom_X']
    split_ifs with h
    · subst i; exact Polynomial.eval_X
    · exact Polynomial.eval_C

private theorem sourceProbe_regular (J : Ideal (MvPolynomial σ R)) (k : σ)
    (r : MvPolynomial σ R) (hc : J ≤ RingHom.ker (sourceProbe (Ideal.Quotient.mk J) k))
    (hr : IsRegular (sourceProbe (Ideal.Quotient.mk J) k r)) :
    IsRegular (Ideal.Quotient.mk J r) := by
  let q := Ideal.Quotient.mk J
  let G := Ideal.Quotient.lift J (sourceProbe q k) (fun _ hx => hc hx)
  have hG : Function.Injective G := by
    apply Function.LeftInverse.injective (g := Polynomial.eval (q (X k)))
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
    exact RingHom.congr_fun (sourceProbe_eval q k) x
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  apply hG
  apply hr.left
  exact (map_mul G _ y).symm.trans ((congrArg G hyz).trans (map_mul G _ z))

private theorem sourceProbe_constant (J : Ideal (MvPolynomial σ R)) (k : σ)
    {r : MvPolynomial σ R} (hr : r ∈ J)
    (hc : sourceProbe (Ideal.Quotient.mk J) k r ∈ Polynomial.C.range) :
    sourceProbe (Ideal.Quotient.mk J) k r = 0 := by
  obtain ⟨a, ha⟩ := hc
  have he := RingHom.congr_fun (sourceProbe_eval (Ideal.Quotient.mk J) k) r
  change Polynomial.eval _ (sourceProbe _ _ r) = _ at he
  rw [← ha, Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr] at he
  rw [← ha, he, map_zero]

private theorem regular_unit_leading {u : T} (hu : IsUnit u) {p : ℕ} (hp : p ≠ 0) (b : T) :
    IsRegular (Polynomial.C u * Polynomial.X ^ p + Polynomial.C b) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have he : Polynomial.C u * Polynomial.X ^ p + Polynomial.C b =
      Polynomial.C u * (Polynomial.X ^ p + Polynomial.C (v * b)) := by
    rw [mul_add, ← map_mul, ← mul_assoc u v, hv, one_mul]
  rw [he]
  exact (hu.map Polynomial.C).isRegular.mul (Polynomial.monic_X_pow_add_C _ hp).isRegular

end

section
open MvPolynomial
variable (p : ℕ) [hp : Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B) (n : ℕ)
local notation "S" => (V ⊕ E) × Fin (n+1)
local notation "R" => MvPolynomial S B
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "box" => sourceJetBox p B (V ⊕ E) n

/-- Realize a raw equation in the polynomial ring on the finite range of orders. -/
def boxedSourceJet (j : E × ℕ) : R := box (sourceJet p d g j.1 j.2)

private theorem probe_box_X [DecidableEq ((V ⊕ E) × Fin (n+1))]
    {T : Type*} [CommRing T] (q : MvPolynomial ((V ⊕ E) × Fin (n+1)) B →+* T)
    (e : E) (m : Fin (n+1)) (i : V ⊕ E) (j : ℕ) (hne : (i, j) ≠ (Sum.inr e, m.val)) :
    sourceProbe q (Sum.inr e, m) (box (FreeDeltaAlgebra.X i j)) ∈ Polynomial.C.range := by
  rw [sourceJetBox, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, sourceJetEquiv_X, aeval_X]
  split_ifs with hj
  · have hne' : (i, (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n+1))) ≠ (Sum.inr e, m) :=
      fun h => hne (congrArg (fun a => (a.1, a.2.val)) h)
    rw [sourceProbe, eval₂Hom_X', ite_eq_right hne']
    exact RingHom.mem_range_self _ _
  · rw [map_zero]
    exact Subring.zero_mem _

/-- After any prefix avoiding the fresh variable, the next raw equation is
regular modulo the fibre ideal and that prefix. -/
theorem boxedSourceJet_regular_step (a : Ideal B) (ha : (p : B) ∈ a) (hd : d ∈ a)
    (hu : IsUnit (Ideal.Quotient.mk a (delta p d))) (js : List (E × ℕ)) (e : E)
    (m : ℕ) (hm : m < n) (hprev : ∀ j ∈ js, ∀ t < j.2, (j.1, t) ≠ (e, m)) :
    let r := boxedSourceJet p d g n
    IsRegular (Ideal.Quotient.mk (a.map C ⊔ Ideal.ofList (js.map r)) (r (e, m+1))) := by
  classical
  intro r
  let J : Ideal R := a.map C ⊔ Ideal.ofList (js.map r)
  let T := R ⧸ J
  let q := Ideal.Quotient.mk J
  let k : S := (Sum.inr e, ⟨m, Nat.lt_succ_of_lt hm⟩)
  let probe := sourceProbe q k
  let f := probe.comp (box).toRingHom
  let K := (Polynomial.C : T →+* Polynomial T).range
  have coeff (b : B) :
      f (algebraMap B P b) = Polynomial.C (q (C b)) := by
    change probe (box (algebraMap B P b)) = _
    rw [show box (algebraMap B P b) = C b from (box).commutes b]
    exact eval₂Hom_C ..
  have base (b : B) (hb : b ∈ a) : q (C b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : a.map C ≤ J) (Ideal.mem_map_of_mem C hb))
  have hf (b : B) (hb : b ∈ a) : f (algebraMap B P b) = 0 := by
    rw [coeff, base b hb, map_zero]
  have h : (p : Polynomial T) = 0 := by simpa only [map_natCast] using hf _ ha
  have hc (b : B) : f (algebraMap B P b) ∈ K := ⟨_, (coeff b).symm⟩
  have hy (i : V) (j : ℕ) : f (FreeDeltaAlgebra.X (.inl i) j) ∈ K :=
    probe_box_X p n q e k.2 _ _ (by simp)
  have hz (i : E) (j : ℕ) (hne : (i,j) ≠ (e,m)) :
      f (FreeDeltaAlgebra.X (.inr i) j) ∈ K := by
    apply probe_box_X p n q e k.2
    simpa only [ne_eq, Prod.mk.injEq, Sum.inr.injEq, k] using hne
  apply sourceProbe_regular J k
  · apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      change probe (C b) = 0
      exact (show probe (C b) = Polynomial.C (q (C b)) from eval₂Hom_C ..).trans
        (by rw [base b hb, map_zero])
    · apply Ideal.span_le.mpr
      intro y hy'
      apply sourceProbe_constant J k ((le_sup_right : Ideal.ofList (js.map r) ≤ J)
        (Ideal.subset_span hy'))
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show y ∈ js.map r from hy')
      exact (sourceJet_fibre p d g f h (hf d hd) K hc j.1 j.2 (fun i t _ => hy i t)
        (fun t ht => hz _ _ (hprev j hj t ht))).1
  · obtain ⟨b, ⟨b', hb⟩, he⟩ := (sourceJet_fibre p d g f h (hf d hd) K hc e m
      (fun i t _ => hy i t) (fun t ht => hz e t (fun eq => ht.ne (congrArg Prod.snd eq)))).2
    have self : f (FreeDeltaAlgebra.X (.inr e) m) = Polynomial.X := by
      change probe (box (FreeDeltaAlgebra.X (.inr e) m)) = _
      rw [sourceJetBox_X p B _ _ _ _ hm.le]
      change eval₂Hom _ _ (X k) = _
      rw [eval₂Hom_X', ite_eq_left rfl]
    change IsRegular (f (sourceJet p d g e (m+1)))
    rw [he, self, coeff, ← map_pow, ← hb]
    let u := Ideal.Quotient.lift a (q.comp C) base
    exact regular_unit_leading ((hu.map u).pow _) hp.out.ne_zero _

end

-- Flat transport and the local criterion follow the argument in the local comparison in §II.3.6.
section
open RingTheory.Sequence

private theorem jets_flat_quotient_compare {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) {J : Ideal C} (h : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

private theorem jets_flat_push_regular {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (x : B) (h : IsRegular x) : IsRegular (f x) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (S := C) (show IsSMulRegular B x from h.left))

/-- For the finite model, regularity modulo the base ideal and the previous equations
survives flat extension to the local fibre. -/
private theorem jets_append_on_fibre {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) (fs : List B) (x : B)
    (h₁ : RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      (fs.map ((Ideal.Quotient.mk (I.map f)).comp f)))
    (h₂ : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) x)) :
    RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      ((fs ++ [x]).map ((Ideal.Quotient.mk (I.map f)).comp f)) := by
  let π := Ideal.Quotient.mk (I.map f)
  rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h₁, ?_⟩
  let J := Ideal.ofList fs
  have h : (I ⊔ J).map f = I.map f ⊔ J.map f := Ideal.map_sup ..
  let g := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp h.le)
  let e := (DoubleQuot.quotQuotEquivQuotSup (I.map f) (J.map f)).symm
  have hr := jets_flat_push_regular g (jets_flat_quotient_compare f hf _ h) _ h₂
  have hr' := jets_flat_push_regular e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ hr
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ← Ideal.map_map]
  exact hr'.left

private theorem jets_neg_weak {R : Type*} [CommRing R] (xs : List R)
    (hr : IsWeaklyRegular R xs) : IsWeaklyRegular R (xs.map Neg.neg) := by
  have hi (ys : List R) : Ideal.ofList (ys.map Neg.neg) = Ideal.ofList ys := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      rw [List.map_cons, Ideal.ofList_cons, Ideal.span_singleton_neg, ih, Ideal.ofList_cons]
  induction xs using List.reverseRecOn with
  | nil => exact hr
  | append_singleton xs x ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hr
    rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, hi]
    refine ⟨ih hr.1, ?_⟩
    intro u v huv
    apply hr.2
    simpa only [neg_smul, neg_inj] using huv

end

section
open MvPolynomial RingTheory.Sequence
variable (p : ℕ) [hp : Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B) (n : ℕ)
local notation "S" => (V ⊕ E) × Fin (n+1)
local notation "R" => MvPolynomial S B
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "box" => sourceJetBox p B (V ⊕ E) n
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "y₀" => fun i : V => ((Sum.inl i, 0) : S)

private theorem box_initial {T : Type*} [CommRing T] (l : R →+* T) (hd : l (C d) = 0)
    (e : E) : l (boxedSourceJet p d g n (e, 0)) = -l (rename y₀ (g e)) := by
  have he : (box).comp (aeval Y) = rename y₀ := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, rename_X, sourceJetBox_X p B _ n _ 0 (Nat.zero_le n)]
    rfl
  have h : (l.comp (box).toRingHom) (algebraMap B P d) = 0 :=
    (congrArg l ((box).commutes d)).trans hd
  exact (sourceJet_zero p d g _ h e).trans (congrArg (fun x => -l x) (DFunLike.congr_fun he (g e)))

/-- Fibrewise regularity of every finite list of raw jets, in increasing order.
One may localize the polynomial box before testing regularity of the initial list.
Only the ambient map l is assumed flat. -/
theorem boxedSourceJets_weaklyRegular (a : Ideal B) (ha : (p : B) ∈ a) (hd : d ∈ a)
    (hu : IsUnit (Ideal.Quotient.mk a (delta p d))) (es : List E) (hes : es.Nodup)
    {T : Type*} [CommRing T] (l : R →+* T) (hl : l.Flat) :
    let I := (a.map C).map l
    let π := (Ideal.Quotient.mk I).comp l
    IsWeaklyRegular (T ⧸ I) (es.map (fun e => π (rename y₀ (g e)))) →
      IsWeaklyRegular (T ⧸ I)
        (((sourceJetIndices es n).map (boxedSourceJet p d g n)).map π) := by
  intro I π h₀
  let r := boxedSourceJet p d g n
  apply jet_indices_induction es hes n (fun js => IsWeaklyRegular (T ⧸ I) ((js.map r).map π))
  · have h : π (C d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem l (Ideal.mem_map_of_mem C hd))
    have hneg := jets_neg_weak _ h₀
    rw [sourceJetIndices, List.map_map, List.map_map]
    rw [List.map_map] at hneg
    simpa only [Function.comp_def, r, box_initial p d g n π h] using hneg
  · intro m hm e js hprev hbefore
    rw [List.map_append, List.map_singleton]
    exact jets_append_on_fibre l hl (a.map C) (js.map r) (r (e, m+1)) hprev
      (boxedSourceJet_regular_step p d g n a ha hd hu js e m hm hbefore)

end

section
open RingTheory.Sequence
variable {R T : Type*} [CommRing R] [CommRing T]

/-- Weak regularity of a list after localizing at z and reducing by I. -/
@[expose] def sourceFibreRegularAt (I z : Ideal R) [z.IsPrime] (xs : List R) : Prop :=
  let l := algebraMap R (Localization.AtPrime z)
  IsWeaklyRegular (Localization.AtPrime z ⧸ I.map l) (xs.map ((Ideal.Quotient.mk (I.map l)).comp l))

private theorem jets_local_map (f : R →+* T) (hf : f.Flat) (I : Ideal R)
    (z : Ideal T) [z.IsPrime] (xs : List R)
    (h : sourceFibreRegularAt I (z.comap f) xs) :
    sourceFibreRegularAt (I.map f) z (xs.map f) := by
  let y := z.comap f
  let l := algebraMap R (Localization.AtPrime y)
  let k := algebraMap T (Localization.AtPrime z)
  let u := Localization.localRingHom y z f rfl
  have hu : u.Flat := hf.localRingHom _ _ rfl
  have he : (I.map l).map u = (I.map f).map k := by
    rw [Ideal.map_map, Ideal.map_map, show u.comp l = k.comp f from
      RingHom.ext (Localization.localRingHom_to_map y z f rfl)]
  let v := Ideal.quotientMap _ u (Ideal.map_le_iff_le_comap.mp he.le)
  let := v.toAlgebra
  have : Module.Flat _ _ := show v.Flat from jets_flat_quotient_compare u hu _ he
  let π := (Ideal.Quotient.mk (I.map l)).comp l
  have hh : IsWeaklyRegular _ ((xs.map π).map v) :=
    (show IsWeaklyRegular (Localization.AtPrime y ⧸ I.map l) (xs.map π) from h).of_flat
  unfold sourceFibreRegularAt
  dsimp only
  rw [List.map_map]
  rw [List.map_map] at hh
  convert hh using 1
  apply List.map_congr_left
  exact fun x _ => congrArg (Ideal.Quotient.mk _) (Localization.localRingHom_to_map y z f rfl x).symm

private theorem jets_local_regular (I z : Ideal R) [hz : z.IsPrime] (hI : I ≤ z)
    (xs : List R) (hx : ∀ x ∈ xs, x ∈ z) (h : sourceFibreRegularAt I z xs) :
    let l := algebraMap R (Localization.AtPrime z)
    RingTheory.Sequence.IsRegular (Localization.AtPrime z ⧸ I.map l)
      (xs.map ((Ideal.Quotient.mk (I.map l)).comp l)) := by
  intro l
  let W := Localization.AtPrime z
  have hle : I.map l ≤ IsLocalRing.maximalIdeal W := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal z W]
    exact Ideal.map_mono hI
  have : Nontrivial (W ⧸ I.map l) := Ideal.Quotient.nontrivial_iff.mpr
    (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal W).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (I.map l)) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (I.map l)) Ideal.Quotient.mk_surjective
  refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ ?_ h
  rintro _ hx'
  obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hx'
  change l x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk (I.map l))
  rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal z W]
  exact Ideal.mem_map_of_mem l (hx x hmem)

end

section
open MvPolynomial RingTheory.Sequence
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B) (n : ℕ)
local notation "S" => (V ⊕ E) × Fin (n+1)
local notation "R" => MvPolynomial S B
local notation "y₀" => fun i : V => ((Sum.inl i, 0) : S)

private theorem jets_initial_box {σ : Type*} (v : V → σ) (hi : Function.Injective v)
    (es : List E) (z : Ideal (MvPolynomial σ B)) [z.IsPrime] (a : Ideal B)
    (h₀ : sourceFibreRegularAt (a.map C) (z.comap (rename v).toRingHom) (es.map g)) :
    sourceFibreRegularAt (a.map C) z (es.map (fun e => rename v (g e))) := by
  let ρ : MvPolynomial V B →ₐ[B] MvPolynomial σ B := rename v
  have hf : ρ.toRingHom.Flat := flat_rename hi
  have h := jets_local_map ρ.toRingHom hf (a.map C) z (es.map g) h₀
  have he : ρ.toRingHom.comp C = C := RingHom.ext (fun b => ρ.commutes b)
  rw [Ideal.map_map, he, List.map_map] at h
  exact h

/-- On the common zero locus, regularity of the initial list in the original
coordinate ring on the local fibre suffices for regularity of the entire box. -/
theorem boxedSourceJets_regularAt (es : List E) (hes : es.Nodup)
    (z : Ideal R) [z.IsPrime] (a : Ideal B) (hbase : a.map C ≤ z)
    (ha : (p : B) ∈ a) (hd : d ∈ a) (hu : IsUnit (Ideal.Quotient.mk a (delta p d)))
    (h₀ : sourceFibreRegularAt (a.map C) (z.comap (rename y₀).toRingHom) (es.map g)) :
    let xs := (sourceJetIndices es n).map (boxedSourceJet p d g n)
    let l := algebraMap R (Localization.AtPrime z)
    let I := (a.map C).map l
    (∀ x ∈ xs, x ∈ z) →
      RingTheory.Sequence.IsRegular (Localization.AtPrime z ⧸ I)
        (xs.map ((Ideal.Quotient.mk I).comp l)) := by
  intro xs l I hx
  refine jets_local_regular (a.map C) z hbase xs hx ?_
  have hi : Function.Injective y₀ := fun i j h => Sum.inl.inj (congrArg Prod.fst h)
  have h := jets_initial_box g y₀ hi es z a h₀
  dsimp only [sourceFibreRegularAt] at h
  rw [List.map_map] at h
  exact boxedSourceJets_weaklyRegular p d g n a ha hd hu es hes l
    (RingHom.flat_algebraMap_iff.mpr inferInstance) h

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B) (n : ℕ)
local notation "S" => (V ⊕ E) × Fin (n+1)
local notation "R" => MvPolynomial S B
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "y₀" => fun i : V => ((Sum.inl i, 0) : S)

/-- Flatness over B at a point of a finite stage above V(p,d). The initial
regularity assumption is on the polynomial ring in the y₀ coordinates alone. -/
theorem boxedSourceJets_flatAt_of_regularFibre [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (z : Ideal R) [z.IsPrime] :
    let a := z.comap C
    let xs := (sourceJetIndices es n).map (boxedSourceJet p d g n)
    let l := algebraMap R (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (rename y₀).toRingHom) (es.map g) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp C)).Flat := by
  intro a xs l ha hd hu h₀ hx
  exact FibreCriterion.flat_polynomial_of_regular (B := B) z xs
    (boxedSourceJets_regularAt p d g n es hes z a Ideal.map_comap_le ha hd hu h₀ hx)

/-- Flatness over B at a point of a finite stage above V(p,d). The initial
regularity assumption is on the polynomial ring in the y₀ coordinates alone. -/
theorem boxedSourceJets_flatAt [IsNoetherianRing B] [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (z : Ideal R) [z.IsPrime] :
    let a := z.comap C
    let xs := (sourceJetIndices es n).map (boxedSourceJet p d g n)
    let l := algebraMap R (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (rename y₀).toRingHom) (es.map g) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp C)).Flat :=
  boxedSourceJets_flatAt_of_regularFibre p d g n es hes z

/-- Inclusion of a polynomial box into the free δ-algebra. -/
def sourceJetBoxInclusion (p : ℕ) (B : Type u) [CommRing B] (W : Type*) (n : ℕ) :
    MvPolynomial (W × Fin (n+1)) B →ₐ[B] FreeDeltaAlgebra p B W :=
  (sourceJetEquiv p B W).symm.toAlgHom.comp (rename fun j => (j.1, j.2.val))

local notation "ρ" => sourceJetBoxInclusion p B (V ⊕ E) n

private theorem jets_inclusion_flat (p : ℕ) (B : Type u) [CommRing B] (W : Type*) (n : ℕ) :
    (sourceJetBoxInclusion p B W n).toRingHom.Flat := by
  have hi : Function.Injective (fun j : W × Fin (n+1) => (j.1, j.2.val)) := by
    intro i j hij
    exact Prod.ext (Prod.mk.inj hij).1 (Fin.ext (Prod.mk.inj hij).2)
  have hf : (rename (fun j : W × Fin (n+1) => (j.1, j.2.val)) :
      MvPolynomial (W × Fin (n+1)) B →ₐ[B] MvPolynomial (W × ℕ) B).toRingHom.Flat :=
    flat_rename hi
  exact hf.comp (RingHom.Flat.of_bijective
    (f := (sourceJetEquiv p B W).symm.toRingHom) (sourceJetEquiv p B W).symm.bijective)

/-- Order-zero coordinates included through a box are the original free lifts. -/
theorem sourceJetBoxInclusion_initial :
    (ρ).comp (rename y₀) =
      aeval (fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, rename_X, aeval_X, sourceJetBoxInclusion, AlgHom.comp_apply,
    rename_X, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_eq, sourceJetEquiv_X]
  rfl

/-- Including a retained equation recovers exactly the raw jet. -/
theorem sourceJetBoxInclusion_jet (j : E × ℕ) (hj : j.2 ≤ n) :
    ρ (boxedSourceJet p d g n j) = sourceJet p d g j.1 j.2 := by
  rw [sourceJetBoxInclusion, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_eq]
  exact sourceJetBox_lift p d g n j.1 j.2 hj

end

section
variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T]

private theorem jets_push_flat (b : A →+* R) (f : R →+* T) (hf : f.Flat)
    (z : Ideal T) [z.IsPrime] (xs : List R) :
    let y := z.comap f
    let l := algebraMap R (Localization.AtPrime y)
    let k := algebraMap T (Localization.AtPrime z)
    ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp b)).Flat →
    ((Ideal.Quotient.mk ((Ideal.ofList (xs.map f)).map k)).comp (k.comp (f.comp b))).Flat := by
  intro y l k h
  let u := Localization.localRingHom y z f rfl
  have hu : u.Flat := hf.localRingHom _ _ rfl
  let I := (Ideal.ofList xs).map l
  let J := (Ideal.ofList (xs.map f)).map k
  have he : I.map u = J := by
    dsimp only [I, J]
    rw [← Ideal.map_ofList, Ideal.map_map, Ideal.map_map, show u.comp l = k.comp f from
      RingHom.ext (Localization.localRingHom_to_map y z f rfl)]
  let v := Ideal.quotientMap _ u (Ideal.map_le_iff_le_comap.mp he.le)
  have hv : v.comp ((Ideal.Quotient.mk I).comp (l.comp b)) =
      (Ideal.Quotient.mk J).comp (k.comp (f.comp b)) :=
    RingHom.ext fun x => congrArg (Ideal.Quotient.mk J)
      (Localization.localRingHom_to_map y z f rfl (b x))
  exact hv ▸ h.comp (jets_flat_quotient_compare u hu I he)

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "r" => fun j : E × ℕ => sourceJet p d g (Prod.fst j) (Prod.snd j)

/-- Extend the finite-stage flatness result along the inclusion of the polynomial
box. The infinitely many unused coordinates are free. -/
theorem sourceJets_flatAt_of_regularFibre [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (n : ℕ) (z : Ideal P) [z.IsPrime] :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    let xs := (sourceJetIndices es n).map r
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp (algebraMap B P))).Flat := by
  intro a l xs ha hd hu h₀ hx
  let S := (V ⊕ E) × Fin (n+1)
  let ρ := sourceJetBoxInclusion p B (V ⊕ E) n
  let y := z.comap ρ.toRingHom
  let ys := (sourceJetIndices es n).map (boxedSourceJet p d g n)
  have he : ys.map ρ.toRingHom = xs := by
    dsimp only [ys, xs]
    rw [List.map_map]
    apply List.map_congr_left
    exact fun j hj => sourceJetBoxInclusion_jet p d g n j ((mem_sourceJetIndices es n j).mp hj).2
  have hy : ∀ x ∈ ys, x ∈ y := fun x h =>
    hx (ρ x) (he ▸ List.mem_map_of_mem (f := ρ.toRingHom) h)
  have hc : ρ.toRingHom.comp C = algebraMap B P := RingHom.ext (fun b => ρ.commutes b)
  have hb : y.comap C = a := by rw [Ideal.comap_comap, hc]
  have hY : y.comap (rename (fun i : V => ((Sum.inl i, 0) : S))).toRingHom =
      z.comap (aeval Y).toRingHom := by
    rw [Ideal.comap_comap]
    exact congrArg (fun f : MvPolynomial V B →ₐ[B] P => z.comap f.toRingHom)
      (sourceJetBoxInclusion_initial p (B := B) (V := V) (E := E) n)
  have hf := boxedSourceJets_flatAt_of_regularFibre p d g n es hes y
  dsimp only at hf
  rw [hb] at hf
  simp only [hY] at hf
  have result := jets_push_flat C ρ.toRingHom (jets_inclusion_flat p B _ n) z ys
    (hf ha hd hu h₀ hy)
  rw [he, hc] at result
  exact result

/-- Extend the finite-stage flatness result along the inclusion of the polynomial
box. The infinitely many unused coordinates are free. -/
theorem sourceJets_flatAt [IsNoetherianRing B] [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (n : ℕ) (z : Ideal P) [z.IsPrime] :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    let xs := (sourceJetIndices es n).map r
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
    (∀ x ∈ xs, x ∈ z) →
      ((Ideal.Quotient.mk ((Ideal.ofList xs).map l)).comp (l.comp (algebraMap B P))).Flat :=
  sourceJets_flatAt_of_regularFibre p d g es hes n z

end

section

-- As in Sec2b, every finite linear relation descends to one stage.
private theorem jets_flat_quotient_iSup {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (J : ℕ → Ideal B) (hm : Monotone J) (hf : ∀ n, ((Ideal.Quotient.mk (J n)).comp f).Flat) :
    ((Ideal.Quotient.mk (⨆ n, J n)).comp f).Flat := by
  let := f.toAlgebra
  let K := ⨆ n, J n
  let π (I : Ideal B) := (Ideal.Quotient.mkₐ A I).toLinearMap
  apply Module.Flat.of_forall_isTrivialRelation (R := A) (M := B ⧸ K)
  intro l a x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have h0 : π K (∑ i, a i • y i) = 0 := by
    rw [map_sum]
    simpa only [map_smul, π, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hy] using hx
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hrel : ∑ i, a i • π (J n) (y i) = 0 := by
    have he : π (J n) (∑ i, a i • y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa only [map_sum, map_smul] using he
  have : Module.Flat A (B ⧸ J n) := hf n
  obtain ⟨k, b, z, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := a) (x := fun i => π (J n) (y i)) hrel
  let g := (Ideal.quotientMapₐ K (AlgHom.id A B) (show J n ≤ K from le_iSup J n)).toLinearMap
  refine ⟨k, b, fun j => g (z j), fun i => ?_, hz⟩
  calc x i = g (π (J n) (y i)) := (hy i).symm
    _ = _ := by
      have h : π (J n) (y i) = _ := he i
      rw [h, map_sum]
      simp only [map_smul]

end

section
variable {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [DeltaRing p A]

/-- At a prime above p, regularity of d on the localized raw quotient suffices
to identify the localized raw and saturated ideals. The contraction of the
localized raw ideal is δ-stable since φ preserves the complement of the prime. -/
theorem deltaSaturation_map_atPrime (d : A) (J z : Ideal A) [hz : z.IsPrime]
    (ha : (p : A) ∈ z) :
    let l := algebraMap A (Localization.AtPrime z)
    let I := (deltaStabilization p J).map l
    IsLeftRegular (Ideal.Quotient.mk I (l d)) →
      (deltaSaturation p d J).map l = I := by
  intro l I hreg
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    refine sInf_le (show J ≤ I.comap l ∧ (∀ x ∈ I.comap l, delta p x ∈ I.comap l) ∧
      ∀ x, d * x ∈ I.comap l → x ∈ I.comap l from ⟨?_, ?_, ?_⟩)
    · exact ((deltaStabilization p).le_closure J).trans Ideal.le_comap_map
    · intro x hx
      obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        z.primeCompl (Localization.AtPrime z) (deltaStabilization p J) x).mp hx
      have hφ : frobenius p A s ∈ z.primeCompl := by
        intro he
        rw [frobenius_apply] at he
        have hs' : s ^ p ∈ z := (z.add_mem_iff_left (z.mul_mem_right _ ha)).mp he
        exact hs (hz.mem_of_pow_mem _ hs')
      have hδ := Ideal.mem_map_of_mem l (delta_mem_deltaStabilization hsx)
      have he : delta p (s * x) = frobenius p A s * delta p x + x ^ p * delta p s := by
        rw [delta_mul, frobenius_apply]
        ring
      rw [he, map_add, map_mul, map_mul, map_pow] at hδ
      have hpow : l x ^ p ∈ I := I.pow_mem_of_mem hx _ (Fact.out : p.Prime).pos
      exact (I.unit_mul_mem_iff_mem (IsLocalization.map_units (Localization.AtPrime z)
        (⟨_, hφ⟩ : z.primeCompl))).mp ((I.add_mem_iff_left (I.mul_mem_right _ hpow)).mp hδ)
    · intro x hx
      change l x ∈ I
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply hreg
      dsimp only
      rw [mul_zero, ← map_mul, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · exact Ideal.map_mono (ClosureOperator.closure_min (le_deltaSaturation p _ _)
      (isClosed_deltaStabilization_iff.mpr (delta_mem_deltaSaturation p _ _)))

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "r" => fun j : E × ℕ => sourceJet p d g (Prod.fst j) (Prod.snd j)
local notation "J" => divisionRelations p d g
local notation "raw" => deltaStabilization p J
local notation "sat" => deltaSaturation p (algebraMap B P d) J

private theorem jets_stages (es : List E) (hall : ∀ e, e ∈ es) :
    let F := fun n => Ideal.ofList ((sourceJetIndices es n).map r)
    Monotone F ∧ raw = ⨆ n, F n := by
  intro F
  constructor
  · intro m n h
    apply Ideal.span_mono
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show x ∈ (sourceJetIndices es m).map r from hx)
    exact List.mem_map.mpr ⟨j, (mem_sourceJetIndices es n j).mpr
      ⟨hall _, ((mem_sourceJetIndices es m j).mp hj).2.trans h⟩, rfl⟩
  · rw [← sourceJet_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (le_iSup F j.2) (Ideal.subset_span
        (show r j ∈ (sourceJetIndices es j.2).map r from List.mem_map_of_mem
          ((mem_sourceJetIndices es j.2 j).mpr ⟨hall _, le_rfl⟩)))
    · refine iSup_le fun n => Ideal.span_mono ?_
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (show x ∈ (sourceJetIndices es n).map r from hx)
      exact ⟨j, rfl⟩

/-- Local flatness of the full raw quotient on a regular chart over V(p,d).
The presentation is a directed union of finite lists of relations. -/
theorem rawSourceJets_flatAt_of_regularFibre [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) (z : Ideal P) [z.IsPrime]
    (hz : raw ≤ z) :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      ((Ideal.Quotient.mk ((raw).map l)).comp (l.comp (algebraMap B P))).Flat := by
  intro a l ha hd hu h₀
  let F := fun n => Ideal.ofList ((sourceJetIndices es n).map r)
  obtain ⟨hm, he⟩ := jets_stages p d g es hall
  rw [he, Ideal.map_iSup]
  apply jets_flat_quotient_iSup _ _ (fun _ _ h => Ideal.map_mono (hm h))
  intro n
  apply sourceJets_flatAt_of_regularFibre p d g es hes n z ha hd hu h₀
  exact fun _ hx => hz (he.symm ▸ (le_iSup F n) (Ideal.subset_span hx))

/-- Local flatness of the full raw quotient on a regular chart over V(p,d).
The presentation is a directed union of finite lists of relations. -/
theorem rawSourceJets_flatAt [IsNoetherianRing B] [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) (z : Ideal P) [z.IsPrime]
    (hz : raw ≤ z) :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      ((Ideal.Quotient.mk ((raw).map l)).comp (l.comp (algebraMap B P))).Flat :=
  rawSourceJets_flatAt_of_regularFibre p d g es hes hall z hz

/-- For a regular orientation and a regular list, saturation changes nothing
locally above (p,d). Consequently the saturated presentation is flat there. -/
theorem sourceJets_saturation_flatAt_of_regularFibre [Finite V] [Finite E]
    (hdreg : IsLeftRegular d) (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (z : Ideal P) [z.IsPrime] (hz : raw ≤ z) :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      (sat).map l = (raw).map l ∧
      ((Ideal.Quotient.mk ((sat).map l)).comp (l.comp (algebraMap B P))).Flat := by
  intro a l ha hd hu h₀
  have hf := rawSourceJets_flatAt_of_regularFibre p d g es hes hall z hz ha hd hu h₀
  have hreg := jets_flat_push_regular _ hf d (isLeftRegular_iff_isRegular.mp hdreg)
  have h : (p : P) ∈ z := by
    change algebraMap B P (p : B) ∈ z at ha
    rwa [map_natCast] at ha
  have he := deltaSaturation_map_atPrime p (algebraMap B P d) J z h hreg.left
  exact ⟨he, by rw [he]; exact hf⟩

/-- For a regular orientation and a regular list, saturation changes nothing
locally above (p,d). Consequently the saturated presentation is flat there. -/
theorem sourceJets_saturation_flatAt [IsNoetherianRing B] [Finite V] [Finite E]
    (hdreg : IsLeftRegular d) (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (z : Ideal P) [z.IsPrime] (hz : raw ≤ z) :
    let a := z.comap (algebraMap B P)
    let l := algebraMap P (Localization.AtPrime z)
    (p : B) ∈ a → d ∈ a → IsUnit (Ideal.Quotient.mk a (delta p d)) →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      (sat).map l = (raw).map l ∧
      ((Ideal.Quotient.mk ((sat).map l)).comp (l.comp (algebraMap B P))).Flat :=
  sourceJets_saturation_flatAt_of_regularFibre p d g hdreg es hes hall z hz

end

section

private theorem jets_quotient_flat_atPrime {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) (I : Ideal R) (q : Ideal (R ⧸ I)) [q.IsPrime] :
    let z := q.comap (Ideal.Quotient.mk I)
    let l := algebraMap R (Localization.AtPrime z)
    ((Ideal.Quotient.mk (I.map l)).comp (l.comp f)).Flat →
      ((algebraMap (R ⧸ I) (Localization.AtPrime q)).comp ((Ideal.Quotient.mk I).comp f)).Flat := by
  intro z l hf
  let V := Localization.AtPrime z ⧸ I.map l
  let L := Localization.AtPrime q
  have : IsLocalization.AtPrime V q := isLocalization_atPrime_quotient z (Localization.AtPrime z) I q rfl
  let e := IsLocalization.algEquiv q.primeCompl V L
  have he : e.toRingHom.comp ((Ideal.Quotient.mk (I.map l)).comp (l.comp f)) =
      (algebraMap (R ⧸ I) L).comp ((Ideal.Quotient.mk I).comp f) :=
    RingHom.ext fun x => e.commutes (Ideal.Quotient.mk I (f x))
  rw [← he]
  exact hf.comp (RingHom.Flat.of_bijective e.bijective)

end

section
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {D : Prism p B} (o : D.Orientation) {V E : Type*} (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "I" => deltaSaturation p (algebraMap B P o.gen) (divisionRelations p o.gen g)
local notation "U" => P ⧸ I

/-- On a regular chart the actual saturated quotient of `Sec5_Division` is flat
at primes above (p,d). The orientation supplies both regularity of d and the
unit leading coefficient. No boundedness or flatness of the quotient is assumed. -/
theorem orientedSourceJets_flatAt_of_regularFibre [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) (q : Ideal U) [q.IsPrime] :
    let a := q.comap (algebraMap B U)
    let z := q.comap (Ideal.Quotient.mk I)
    (p : B) ∈ a → o.gen ∈ a →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat := by
  intro a z ha hd h₀
  have hu := (isDistinguished_iff.mp o.isDistinguished).map (Ideal.Quotient.mk a)
  have hz : I ≤ z := fun _ hx =>
    Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ q.zero_mem)
  have hf := sourceJets_saturation_flatAt_of_regularFibre p o.gen g o.isRegular.left es hes hall z
    ((sourceJet_le_saturation p o.gen g).trans hz) ha hd hu h₀
  exact jets_quotient_flat_atPrime (algebraMap B P) I q hf.2

/-- On a regular chart the actual saturated quotient of `Sec5_Division` is flat
at primes above (p,d). The orientation supplies both regularity of d and the
unit leading coefficient. No boundedness or flatness of the quotient is assumed. -/
theorem orientedSourceJets_flatAt [IsNoetherianRing B] [Finite V] [Finite E]
    (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) (q : Ideal U) [q.IsPrime] :
    let a := q.comap (algebraMap B U)
    let z := q.comap (Ideal.Quotient.mk I)
    (p : B) ∈ a → o.gen ∈ a →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat :=
  orientedSourceJets_flatAt_of_regularFibre o g es hes hall q

end

section
open MvPolynomial
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "d" => algebraMap A B (N.d p)
attribute [local instance] sec5_sourcePrime
variable [DeltaRing p.val (CompletedBase G p)] {V E : Type*} (g : E → MvPolynomial V (CompletedBase G p))
local notation "P" => FreeDeltaAlgebra p.val B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "I" => deltaSaturation p.val (algebraMap B P d) (divisionRelations p.val d g)
local notation "U" => P ⧸ I

/-- Specialization to the normalized base of §II.3.7.1 with the δ-structure supplied by
`completedBase_delta`. At every point over (p,d) where the lifted equations
form a regular chart, the saturated algebra is flat over both B and A. -/
theorem normalizedSourceJets_flatAt [Finite V] [Finite E]
    (hδ : ∀ b : B, delta p.val b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
    (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) (q : Ideal U) [q.IsPrime] :
    let a := q.comap (algebraMap B U)
    let z := q.comap (Ideal.Quotient.mk I)
    let f := (algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)
    (p.val : B) ∈ a → d ∈ a →
    sourceFibreRegularAt (a.map C) (z.comap (aeval Y).toRingHom) (es.map g) →
      f.Flat ∧ (f.comp (algebraMap A B)).Flat := by
  intro a z f ha hd h₀
  have : IsNoetherianRing A := N.noetherian
  let e := (completedBaseEquiv G p).symm
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have hb : (algebraMap A B).Flat := by
    rw [← e.toAlgHom.comp_algebraMap]
    exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
      (RingHom.Flat.of_bijective e.bijective)
  have hr : IsLeftRegular d := (jets_flat_push_regular _ hb (N.d p)
    (isLeftRegular_iff_isRegular.mp (N.denom_regular p 0))).left
  have hu : IsUnit (Ideal.Quotient.mk a (delta p.val d)) := by
    rw [sourceJet_delta_residue N p hδ a ha hd]
    exact isUnit_one
  have hz : I ≤ z := fun _ hx =>
    Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ q.zero_mem)
  have hf := sourceJets_saturation_flatAt p.val d g hr es hes hall z
    ((sourceJet_le_saturation p.val d g).trans hz) ha hd hu h₀
  have h : f.Flat := jets_quotient_flat_atPrime (algebraMap B P) I q hf.2
  exact ⟨h, hb.comp h⟩

end

end Masullo.ADIV.PrimeComparison
