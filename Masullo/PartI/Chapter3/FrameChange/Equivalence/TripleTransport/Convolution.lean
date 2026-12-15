module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Complete (2026-12-13), (I.3.5.7.2), p. 112.

Simultaneous evaluation of three Newton series. Take the graph of the first
pair's specialization as coefficient ring and adjoin the third variable.
The Frobenius translates of its fractions relative to the two earlier
variables differ by elements of the coefficient ring. Thus at each
cyclotomic factor only one monic relation is needed. This extends the
one-pair argument of Sec9h_PDCoefficients_Specialize to a common ring in
which the polynomial convolution identity can be evaluated integrally. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PDNewton
open Polynomial TauCeti QCrys DeltaRing

namespace Triple

section Chart

variable {D B L : Type} [CommRing D] [CommRing B] [Field L]
  (φ : D →+* L) (r : D[X] →+* B) (w : L[X]) (b : B)
local notation "j" => mapRingHom φ

-- Polynomials in one additional fraction with coefficients in D[X].
private inductive Chart : L[X] → B → Prop
  | base (a : D[X]) : Chart (j a) (r a)
  | cons (a : D[X]) {f z} : Chart f z → Chart (j a + w * f) (r a + b * z)

variable {φ r w b} {f g : L[X]} {z z' : B}

private theorem chart_add_const (h : Chart φ r w b f z) (a : D[X]) :
    Chart φ r w b (f + j a) (z + r a) := by
  cases h with
  | base c => rw [← map_add, ← map_add]; exact .base _
  | cons c ht =>
    rw [add_right_comm, add_right_comm (r c), ← map_add, ← map_add]; exact .cons _ ht

private theorem chart_add (h : Chart φ r w b f z) (k : Chart φ r w b g z') :
    Chart φ r w b (f + g) (z + z') := by
  induction h generalizing g z' with
  | base c => rw [add_comm, add_comm (r c)]; exact chart_add_const k c
  | cons a h ih =>
    cases k with
    | base c => exact chart_add_const (.cons _ h) c
    | cons c k =>
      rw [add_add_add_comm, add_add_add_comm (r a), ← map_add, ← map_add,
        ← mul_add, ← mul_add]
      exact .cons _ (ih k)

private theorem chart_scale (h : Chart φ r w b f z) (a : D[X]) :
    Chart φ r w b (j a * f) (r a * z) := by
  induction h with
  | base c => rw [← map_mul, ← map_mul]; exact .base _
  | cons c _ ih =>
    rw [mul_add, mul_add, mul_left_comm (j a) w, mul_left_comm (r a) b,
      ← map_mul, ← map_mul]
    exact .cons _ ih

private theorem chart_mul (h : Chart φ r w b f z) (k : Chart φ r w b g z') :
    Chart φ r w b (f*g) (z*z') := by
  induction h with
  | base a => exact chart_scale k a
  | cons a _ ih =>
    rw [add_mul, add_mul, mul_assoc w, mul_assoc b]
    exact chart_add (chart_scale k a) (by simpa only [map_zero, zero_add] using Chart.cons 0 ih)

/-- Eliminate the constant term by monic division, then drop a power of the fraction. -/
private theorem chart_zero (hi : Function.Injective φ) {d : D} {N : D[X]} (hd : d ≠ 0) (hN : N.Monic)
    (hw : C (φ d) * w = j N) (hb : r (C d) * b = r N)
    (h : Chart φ r w b f z) (hf : f = 0) : z = 0 := by
  have := φ.domain_nontrivial
  have ji := Polynomial.map_injective φ hi
  have hw0 : w ≠ 0 := fun e => hN.ne_zero (ji (hw.symm.trans (by rw [e, mul_zero, Polynomial.map_zero])))
  suffices ∀ a : D[X], j a + f = 0 → r a + z = 0 by
    simpa using this 0 (by simp [hf])
  clear hf
  induction h with
  | base c =>
    intro a h
    rw [← map_add] at h ⊢
    rw [ji (h.trans (map_zero j).symm), map_zero]
  | @cons c g y _ ih =>
    intro a h
    rw [← add_assoc, ← map_add] at h ⊢
    have hdiv : N ∣ a+c := by
      apply (Polynomial.map_dvd_map φ hi hN).mp
      change j N ∣ j (a+c)
      rw [← hw, eq_neg_of_add_eq_zero_left h]
      refine ⟨-(C (φ d)⁻¹ * g), ?_⟩
      rw [mul_neg, mul_comm (C (φ d)) w, mul_assoc, ← mul_assoc (C (φ d)),
        ← map_mul, mul_inv_cancel₀ ((map_ne_zero_iff φ hi).mpr hd),
        map_one, one_mul]
    obtain ⟨l, hl⟩ := hdiv
    rw [hl, map_mul, ← hw, mul_comm (C (φ d)), mul_assoc, ← mul_add] at h
    have hk : j (C d*l) + g = 0 := by
      rw [map_mul, coe_mapRingHom, map_C]
      exact (mul_eq_zero.mp h).resolve_left hw0
    have h' := ih _ hk
    rw [map_mul] at h'
    rw [hl, map_mul, ← hb, mul_comm (r (C d)), mul_assoc, ← mul_add, h', mul_zero]

end Chart

section Extension

variable {D B L : Type} [CommRing D] [CommRing B] [Field L]
  (φ : D →+* L) (ρ : D →+* B) (t : B) (U : ℕ → L[X]) (b : ℕ → B)

/-- Extend the coefficient specialization by one variable and a family of
fractions. Cancellation is allowed only for regular images of coefficients. -/
private inductive Extends : L[X] → B → Prop
  | const (a : D) : Extends (C (φ a)) (ρ a)
  | var : Extends X t
  | orbit (i : ℕ) : Extends (U i) (b i)
  | add {f g z y} : Extends f z → Extends g y → Extends (f+g) (z+y)
  | neg {f z} : Extends f z → Extends (-f) (-z)
  | mul {f g z y} : Extends f z → Extends g y → Extends (f*g) (z*y)
  | cancel {f z} (a : D) : IsRegular (ρ a) →
      Extends (C (φ a) * f) (ρ a * z) → Extends f z

local notation "ev" => eval₂RingHom ρ t
local notation "chart(" i ")" => Chart φ (ev) (U i) (b i)

private theorem chart_const
    (i : ℕ) (a : D) : chart(i) (C (φ a)) (ρ a) := by
  simpa using (Chart.base (φ := φ) (r := ev) (w := U i) (b := b i) (C a))

private theorem chart_var
    (i : ℕ) : chart(i) X t := by
  simpa using (Chart.base (φ := φ) (r := ev) (w := U i) (b := b i) X)

variable {φ ρ t U b}
variable {d : ℕ → D} {N : ℕ → D[X]}

private theorem clear_chart
    (hU : ∀ k, C (φ (d k)) * U k = mapRingHom φ (N k))
    (hb : ∀ k, ρ (d k) * b k = ev (N k))
    (i : ℕ) (P : B → Prop) (hs : ∀ a z, P z → P (ρ a * z))
    (hk : ∀ k, k ≠ i → ∀ z, P z → ρ (d k) * z = 0 → z = 0)
    {f z} (h : Extends φ ρ t U b f z) :
    ∃ a : D, (∀ y, P y → ρ a * y = 0 → y = 0) ∧ chart(i) (C (φ a) * f) (ρ a * z) := by
  let good := fun a : D => ∀ y, P y → ρ a * y = 0 → y = 0
  have h1 : good 1 := by intro y _ e; simpa using e
  have hmul {a b} (ha : good a) (hb : good b) : good (a*b) := by
    intro y hy e
    rw [map_mul, mul_assoc] at e
    exact hb y hy (ha _ (hs b _ hy) e)
  have base := chart_const φ ρ t U b i
  induction h with
  | const a => exact ⟨1, h1, by simpa using base a⟩
  | var => exact ⟨1, h1, by simpa using chart_var φ ρ t U b i⟩
  | orbit k =>
    by_cases hki : k = i
    · subst k
      have e : chart(i) 1 1 := by simpa using base 1
      exact ⟨1, h1, by simpa using Chart.cons 0 e⟩
    · refine ⟨d k, hk k hki, ?_⟩
      rw [hU, hb]
      exact .base _
  | @add f g y z _ _ ih ij =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨c, hc, hc'⟩ := ij
    refine ⟨a*c, hmul ha hc, ?_⟩
    have hsum := chart_add (chart_mul (base c) ha') (chart_mul (base a) hc')
    simp only [map_mul]
    convert hsum using 1 <;> ring
  | neg _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    exact ⟨a, ha, by simpa using chart_mul (base (-1)) ha'⟩
  | mul _ _ ih ij =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨c, hc, hc'⟩ := ij
    refine ⟨a*c, hmul ha hc, ?_⟩
    simp only [map_mul]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (ρ a)]
    exact chart_mul ha' hc'
  | cancel a h _ ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    have ha : good a := fun y _ e => h.left (e.trans (mul_zero _).symm)
    refine ⟨c*a, hmul hc ha, ?_⟩
    simpa only [map_mul, mul_assoc] using hc'

/-- A value of zero killed by the i-th denominator vanishes by using
the i-th chart and disjointness of the kernels. Thus every denominator
acts injectively on the values of zero, and any chart detects them. -/
private theorem Extends.unique
    (hi : Function.Injective φ) (hd : ∀ i, d i ≠ 0) (hN : ∀ i, (N i).Monic)
    (hU : ∀ i, C (φ (d i)) * U i = mapRingHom φ (N i))
    (hb : ∀ i, ρ (d i) * b i = ev (N i))
    (hpair : ∀ i k, i ≠ k → ∀ z, ρ (d i) * z = 0 → ρ (d k) * z = 0 → z = 0)
    {f z y} (h : Extends φ ρ t U b f z) (h' : Extends φ ρ t U b f y) : z = y := by
  have detect (i : ℕ) (P : B → Prop) (hs : ∀ a z, P z → P (ρ a * z))
      (hk : ∀ k, k ≠ i → ∀ z, P z → ρ (d k) * z = 0 → z = 0)
      {x} (hx : Extends φ ρ t U b 0 x) (hP : P x) : x = 0 := by
    obtain ⟨a, ha, hc⟩ := clear_chart hU hb i P hs hk hx
    apply ha x hP
    apply chart_zero hi (hd i) (hN i) (hU i) _ hc (mul_zero _)
    rw [coe_eval₂RingHom, eval₂_C]
    exact hb i
  have hzero : Extends φ ρ t U b 0 (z-y) := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using h.add h'.neg
  apply sub_eq_zero.mp
  refine detect 0 (Extends φ ρ t U b 0) ?_ ?_ hzero hzero
  · intro a x hx
    simpa only [mul_zero] using (Extends.const a).mul hx
  intro i _ x hx he
  refine detect i (fun s => ρ (d i) * s = 0) ?_ ?_ hx he
  · intro a s hs
    rw [mul_left_comm, hs, mul_zero]
  exact fun k hk => hpair i k (Ne.symm hk)

private theorem Extends.sum {I : Type} (s : Finset I) {F : I → L[X]} {Z : I → B}
    (h : ∀ i, Extends φ ρ t U b (F i) (Z i)) :
    Extends φ ρ t U b (∑ i ∈ s, F i) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Extends.const (φ := φ) (ρ := ρ) (t := t) (U := U) (b := b) 0)
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end Extension

local notation "R₀" => Polynomial ℤ
local notation "A" => Polynomial R₀
local notation "K" => FractionRing A
local notation "L" => FractionRing K[X]
local notation "ι" => algebraMap A K
local notation "j" => algebraMap K[X] L
local notation "Q" => (X : A)
local notation "x₀" => (C (X : R₀) : A)
local notation "q" => ι Q
local notation "x" => ι x₀
local notation "incl" => RingHom.comp (j) (C : K →+* K[X])
local notation "orbit(" p "," i ")" => (polyFrob p)^[i] (seed p)

variable {p : ℕ} [hp : Fact p.Prime] {T : PDTest p} {u v w : T.B}

section Graph

private def graph (T : PDTest p) (u v : T.B) : Subring (K[X] × T.B) where
  carrier := {e | Specializes T u v e.1 e.2}
  one_mem' := by
    change Specializes T u v 1 1
    simpa using (Specializes.const (T := T) (u := u) (v := v) 1)
  zero_mem' := by
    change Specializes T u v 0 0
    simpa using (Specializes.const (T := T) (u := u) (v := v) 0)
  add_mem' := fun {_ _} h k => Specializes.add h k
  neg_mem' := fun {_} h => Specializes.neg h
  mul_mem' := fun {_ _} h k => Specializes.mul h k

private def embed (T : PDTest p) (u v : T.B) : graph T u v →+* L :=
  (j).comp ((RingHom.fst K[X] T.B).comp (graph T u v).subtype)

private def reduce (T : PDTest p) (u v : T.B) : graph T u v →+* T.B :=
  (RingHom.snd K[X] T.B).comp (graph T u v).subtype

private theorem embed_inj (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) :
    Function.Injective (embed T u v) := by
  rintro ⟨⟨f,z⟩, hf⟩ ⟨⟨g,y⟩, hg⟩ he
  obtain rfl : f = g := IsFractionRing.injective K[X] L he
  exact Subtype.ext (Prod.ext rfl (Specializes.unique hu hv hm hf hg))

private def base (T : PDTest p) (u v : T.B) (a : A) : graph T u v :=
  ⟨(C (ι a), coeffMap T u a), Specializes.const a⟩

private theorem embed_base (a : A) : embed T u v (base T u v a) = j (C (ι a)) := rfl

private theorem reduce_base (a : A) : reduce T u v (base T u v a) = coeffMap T u a := rfl

end Graph

local notation "rel" => Extends (embed T u v) (reduce T u v) w
  (fun i => mapRingHom (incl) (orbit(p,i)))
  (fun i => (frobenius p T.B)^[i] (initial T u w))

section Detection

private def den (p i : ℕ) : A := qInteger (Q^(p^i)) p

private theorem den_ne (i : ℕ) : den p i ≠ 0 := by
  apply (map_ne_zero_iff ι (IsFractionRing.injective A K)).mp
  rw [den, map_qInteger, map_pow]
  exact (orbit_mul (p := p) i).1

private theorem den_pair {i k : ℕ} (hik : i < k) : den p i ∣ den p k - (p : A) := by
  have hd : den p i ∣ Q ^ (p^k) - 1 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hik)
    rw [hl, pow_add, pow_mul, pow_succ, pow_mul]
    exact dvd_trans ⟨_, (qInteger_mul_sub_one _ _).symm⟩ (sub_one_dvd_pow_sub_one _ (p^l))
  conv_rhs => lhs; rw [den, qInteger_eq_sum]
  have h : (p : A) = ∑ _j ∈ Finset.range p, (1 : A) := by simp
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun l _ => hd.trans (sub_one_dvd_pow_sub_one _ _)

private theorem den_inj_lt (T : PDTest p) (u : T.B) {i k : ℕ} (hik : i < k)
    (z : T.B) (hi : coeffMap T u (den p i) * z = 0)
    (hk : coeffMap T u (den p k) * z = 0) : z = 0 := by
  obtain ⟨c, hc⟩ := den_pair (p := p) hik
  have h := congrArg (fun a => coeffMap T u a * z) hc
  simp only [map_sub, map_natCast, map_mul, sub_mul, hk, mul_right_comm _ (coeffMap T u c) z,
    hi, zero_mul, zero_sub, neg_eq_zero] at h
  exact T.preg.left (h.trans (mul_zero _).symm)

private theorem orbit_value (hu : delta p u = 0) (hw : delta p w = 0) (hm : w-u ∈ T.J)
    (i : ℕ) :
    coeffMap T u (den p i) * (frobenius p T.B)^[i] (initial T u w) =
      w^(p^(i+1)) - u^(p^(i+1)) := by
  have h (i : ℕ) : frobenius p T.B (coeffMap T u (den p i)) = coeffMap T u (den p (i+1)) := by
    simp only [den, map_qInteger, map_pow, coeffMap_Q, frobenius_apply_of_delta_eq_zero T.toric,
      ← pow_mul, ← pow_succ']
  induction i with
  | zero =>
    simp only [den, pow_zero, Nat.zero_add, pow_one, map_qInteger, coeffMap_Q, Function.iterate_zero_apply]
    rw [initial_spec hm, map_sub, frobenius_apply_of_delta_eq_zero hu,
      frobenius_apply_of_delta_eq_zero hw]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← h, ← map_mul, ih, map_sub, map_pow, map_pow,
      frobenius_apply_of_delta_eq_zero hu, frobenius_apply_of_delta_eq_zero hw,
      ← pow_mul, ← pow_mul, ← pow_succ']

private theorem unique (hu : delta p u = 0) (hv : delta p v = 0) (hw : delta p w = 0)
    (huv : v-u ∈ T.J) (huw : w-u ∈ T.J) {f z y} (h : rel f z) (k : rel f y) : z = y := by
  let d := fun i => base T u v (den p i)
  let N := fun i : ℕ => X^(p^(i+1)) - C (base T u v x₀ ^ (p^(i+1)))
  refine Extends.unique (d := d) (N := N) (embed_inj hu hv huv) ?_ ?_ ?_ ?_ ?_ h k
  · intro i he
    have h0 := congrArg (embed T u v) he
    unfold d at h0
    rw [map_zero, embed_base, map_eq_zero_iff j (IsFractionRing.injective K[X] L),
      C_eq_zero, map_eq_zero_iff ι (IsFractionRing.injective A K)] at h0
    exact den_ne i h0
  · exact fun i => monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero)
  · intro i
    simpa only [d, den, N, embed_base, map_mul, map_qInteger, map_pow, map_sub, coe_mapRingHom,
      map_C, map_X, RingHom.comp_apply] using
      congrArg (mapRingHom (incl)) (orbit_mul (p := p) i).2
  · intro i
    simp only [d, N, reduce_base, orbit_value hu hw huw, map_sub, map_pow,
      coe_eval₂RingHom, eval₂_X, eval₂_C, coeffMap_x]
  · intro i k hik z hi hk
    rcases hik.lt_or_gt with hlt | hlt
    · exact den_inj_lt T u hlt z hi hk
    · exact den_inj_lt T u hlt z hk hi

end Detection

section Coordinates

private def exchange : A →+* K[X] :=
  eval₂RingHom (mapRingHom (Int.castRingHom K)) (C q)

private theorem exchange_x : exchange x₀ = X := by simp [exchange]
private theorem exchange_Q : exchange Q = C q := eval₂_X ..

private theorem exchange_injective : Function.Injective exchange := by
  have e : (evalRingHom x).comp exchange = ι := by
    apply Polynomial.ringHom_ext
    · intro a
      induction a using Polynomial.induction_on' with
      | add i k hi hk => rw [map_add, map_add, map_add, hi, hk]
      | monomial i z =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show (C z : R₀) = (z : R₀) from map_intCast C z, map_intCast (C : R₀ →+* A), map_mul, map_mul,
          map_pow, map_pow, map_intCast, map_intCast]
        simp only [RingHom.comp_apply, exchange_x, coe_evalRingHom, eval_X]
    · simp only [RingHom.comp_apply, exchange_Q, coe_evalRingHom, eval_C]
  intro a b h
  apply IsFractionRing.injective A K
  rw [← e, RingHom.comp_apply, RingHom.comp_apply, h]

private def middle : K →+* L :=
  IsFractionRing.lift (g := (j).comp exchange)
    ((IsFractionRing.injective K[X] L).comp exchange_injective)

private theorem middle_ι (a : A) : middle (ι a) = j (exchange a) :=
  IsFractionRing.lift_algebraMap _ _

private theorem middle_q : middle q = j (C q) := by rw [middle_ι, exchange_Q]

private theorem middle_x : middle x = j X := by rw [middle_ι, exchange_x]

private theorem spec_exchange (a : A) : Specializes T u v (exchange a) (coeffMap T v a) := by
  have hq : Specializes T u v (exchange Q) (coeffMap T v Q) := by
    rw [exchange_Q, coeffMap_Q, ← coeffMap_Q T u]
    exact .const _
  induction a using Polynomial.induction_on' with
  | add i k hi hk => rw [map_add, map_add]; exact hi.add hk
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    refine Specializes.mul ?_ (hq.pow i)
    induction a using Polynomial.induction_on' with
    | add i k hi hk => rw [map_add, map_add, map_add]; exact hi.add hk
    | monomial i z =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow,
        exchange_x, coeffMap_x]
      refine Specializes.mul ?_ (Specializes.var.pow i)
      simp only [show (C z : R₀) = (z : R₀) from map_intCast C z, map_intCast]
      simpa using (Specializes.const (T := T) (u := u) (v := v) (z : A))

private theorem orbit_sub (i : ℕ) :
    mapRingHom middle (orbit(p,i)) =
      mapRingHom (incl) (orbit(p,i)) - C (j (orbit(p,i))) := by
  obtain ⟨hn, he⟩ := orbit_mul (p := p) i
  apply mul_left_cancel₀ (C_ne_zero.mpr ((map_ne_zero_iff middle middle.injective).mpr hn))
  have h := congrArg (mapRingHom middle) he
  have k := congrArg (mapRingHom (incl)) he
  have l := congrArg (C.comp (j) : K[X] →+* L[X]) he
  simp only [map_mul, map_sub, map_pow, coe_mapRingHom, map_C, map_X, map_qInteger,
    middle_q, middle_x, RingHom.comp_apply] at h k l ⊢
  rw [mul_sub, h, k, l]
  ring

private theorem initial_sub (huv : v-u ∈ T.J) (hvw : w-v ∈ T.J) (huw : w-u ∈ T.J) (i : ℕ) :
    (frobenius p T.B)^[i] (initial T v w) =
      (frobenius p T.B)^[i] (initial T u w) - (frobenius p T.B)^[i] (initial T u v) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply]
    apply T.regular.left
    beta_reduce
    rw [mul_sub, initial_spec huv, initial_spec hvw, initial_spec huw, ← map_sub, sub_sub_sub_cancel_right]
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem first_pair {f z} (h : Specializes T u v f z) : rel (C (j f)) z :=
  .const (⟨(f,z), h⟩ : graph T u v)

private theorem lift_pair {s : T.B} (e : K →+* L)
    (hc : ∀ a, ∃ d, embed T u v d = e (ι a) ∧ reduce T u v d = coeffMap T s a)
    (ho : ∀ i, rel (mapRingHom e (orbit(p,i))) ((frobenius p T.B)^[i] (initial T s w)))
    {f z} (h : Specializes T s w f z) : rel (mapRingHom e f) z := by
  induction h with
  | const a =>
    obtain ⟨d, hd, hr⟩ := hc a
    simp only [coe_mapRingHom, map_C, ← hd, ← hr]
    exact .const d
  | var => simp only [coe_mapRingHom, map_X]; exact .var
  | orbit i => exact ho i
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | neg _ ih => rw [map_neg]; exact ih.neg
  | mul _ _ ih ik => rw [map_mul]; exact ih.mul ik
  | @cancel f z a ha _ ih =>
    obtain ⟨d, hd, hr⟩ := hc a
    refine Extends.cancel d ?_ ?_
    · rw [hr]
      rcases ha with rfl | ha
      · rw [map_natCast]; exact T.preg
      · exact (localUnit_isUnit T s ha).isRegular
    · rw [hd, hr]
      simp only [map_mul, coe_mapRingHom, map_C] at ih
      exact ih

private theorem long_pair {f z} (h : Specializes T u w f z) : rel (mapRingHom (incl) f) z :=
  lift_pair (incl) (fun a => ⟨base T u v a, rfl, rfl⟩) (fun i => .orbit i) h

private theorem second_pair (huv : v-u ∈ T.J) (hvw : w-v ∈ T.J) (huw : w-u ∈ T.J)
    {f z} (h : Specializes T v w f z) : rel (mapRingHom middle f) z := by
  refine lift_pair middle ?_ ?_ h
  · intro a
    refine ⟨⟨(exchange a, coeffMap T v a), spec_exchange a⟩, (middle_ι a).symm, rfl⟩
  · intro i
    rw [orbit_sub, initial_sub huv hvw huw, sub_eq_add_neg, sub_eq_add_neg]
    exact (Extends.orbit i).add (first_pair (Specializes.orbit i)).neg

end Coordinates

section Identity

open Finset

variable {B : Type} [CommRing B] {r s t a : B} {f g : ℕ → B}

private theorem q_add (r : B) (m n : ℕ) :
    qInteger r (m+n) = qInteger r n + r^n*qInteger r m := by
  rw [add_comm m n]
  simp only [qInteger_eq_sum, sum_range_add, pow_add, mul_sum]

/-- In the convolution recurrence the middle coordinate cancels. -/
private theorem conv_step
    (hf : ∀ i, qInteger r (i+1) * f (i+1) = (t-r^i*s) * f i)
    (hg : ∀ i, qInteger r (i+1) * g (i+1) = (a-r^i*t) * g i) (n : ℕ) :
    qInteger r (n+1) * (∑ e ∈ antidiagonal (n+1), f e.1 * g e.2) =
      (a-r^n*s) * ∑ e ∈ antidiagonal n, f e.1 * g e.2 := by
  let F := fun e : ℕ × ℕ => r^e.2 * (qInteger r e.1 * f e.1) * g e.2
  let G := fun e : ℕ × ℕ => f e.1 * (qInteger r e.2 * g e.2)
  have hh : qInteger r (n+1) * (∑ e ∈ antidiagonal (n+1), f e.1 * g e.2) =
      (∑ e ∈ antidiagonal (n+1), F e) + ∑ e ∈ antidiagonal (n+1), G e := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun e he => ?_)
    rw [← mem_antidiagonal.mp he, q_add]
    unfold F G
    ring
  have h0 : qInteger r 0 = 0 := by simp [qInteger_eq_sum]
  rw [hh, Nat.sum_antidiagonal_succ (f := F), Nat.sum_antidiagonal_succ' (f := G),
    show F (0,n+1) = 0 by simp only [F, h0, zero_mul, mul_zero],
    show G (n+1,0) = 0 by simp only [G, h0, zero_mul, mul_zero],
    zero_add, zero_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  simp only [F, G, hf, hg]
  rw [← mem_antidiagonal.mp he, pow_add]
  ring

private theorem polynomial_cocycle (n : ℕ) :
    ∑ e ∈ antidiagonal n, C (j (weight e.1)) * mapRingHom middle (weight e.2) =
      mapRingHom (incl) (weight n) := by
  let r := C (j (C q))
  let s := C (j (C x))
  let t := C (j X)
  have hne (i : ℕ) : qInteger r (i+1) ≠ 0 := by
    have hn : qInteger Q (i+1) ≠ 0 := by
      intro h
      apply qFactorial_X_ne_zero (R := R₀) (i+1)
      rw [qFactorial_succ, ← qInteger_eq_sum, h, mul_zero]
    unfold r
    rw [← map_qInteger, ← map_qInteger, ← map_qInteger, ← map_qInteger]
    exact C_ne_zero.mpr ((map_ne_zero_iff j (IsFractionRing.injective K[X] L)).mpr
      (C_ne_zero.mpr ((map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr hn)))
  have hf (i : ℕ) : qInteger r (i+1) * C (j (weight (i+1))) =
      (t-r^i*s) * C (j (weight i)) := by
    simpa only [r, t, s, map_mul, map_sub, map_pow, map_qInteger] using
      congrArg (fun f : K[X] => C (j f)) (weight_succ i)
  have hg (i : ℕ) : qInteger r (i+1) * mapRingHom middle (weight (i+1)) =
      (X-r^i*t) * mapRingHom middle (weight i) := by
    simpa only [r, t, map_mul, map_sub, map_pow, map_qInteger, coe_mapRingHom, map_C, map_X,
      middle_q, middle_x] using congrArg (mapRingHom middle) (weight_succ i)
  induction n with
  | zero => simp [weight_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (hne n)
    rw [conv_step (f := fun i => C (j (weight i))) (g := fun i => mapRingHom middle (weight i))
      hf hg, ih]
    symm
    simpa only [r, s, map_mul, map_sub, map_pow, map_qInteger, coe_mapRingHom, map_C, map_X,
      RingHom.comp_apply] using congrArg (mapRingHom (incl)) (weight_succ n)

end Identity

end Triple

open Triple

/-- Paper: Complete (I.3.5.7.2), p. 112. The full one-variable convolution
law in a q-PD test, with no regularity assumption on higher q-integers. -/
theorem value_cocycle {p : ℕ} [Fact p.Prime] {T : PDTest p} {u v w : T.B}
    (hu : delta p u = 0) (hv : delta p v = 0) (hw : delta p w = 0)
    (huv : v-u ∈ T.J) (hvw : w-v ∈ T.J) (huw : w-u ∈ T.J) (n : ℕ) :
    ∑ e ∈ Finset.antidiagonal n, value T u v hu hv huv e.1 * value T v w hv hw hvw e.2 =
      value T u w hu hw huw n := by
  have h := Extends.sum (Finset.antidiagonal n) (fun e : ℕ × ℕ =>
    (first_pair (value_spec T u v hu hv huv e.1)).mul
      (second_pair huv hvw huw (value_spec T v w hv hw hvw e.2)))
  rw [polynomial_cocycle] at h
  exact Triple.unique hu hv hw huv huw h (long_pair (value_spec T u w hu hw huw n))

end Masullo.ADII.Scholze.PDNewton

namespace Masullo.ADII.Scholze

open TauCeti Finset PDNewton
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b c : Ah(R) →+* T.B}

private theorem diff_mem (ab : Endpoints T F F a b) (i : Fin d) :
    b (F.lift.t i) - a (F.lift.t i) ∈ T.J := by
  rw [← neg_sub]
  exact neg_mem (ab.agree _)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110, and Complete (I.3.5.7.2), p. 112.
Coefficient convolution for three lifts of a common frame in one integral test. -/
theorem pdTaylorCoeff_cocycle (ab : Endpoints T F F a b) (bc : Endpoints T F F b c)
    (ac : Endpoints T F F a c) (ν : Fin d → ℕ) :
    ∑ z ∈ Fintype.piFinset (fun i => antidiagonal (ν i)),
      pdTaylorCoeff T a b ab (fun i => (z i).1) * pdTaylorCoeff T b c bc (fun i => (z i).2) =
        pdTaylorCoeff T a c ac ν := by
  let f := fun i : Fin d => fun e : ℕ × ℕ =>
    value T (a (F.lift.t i)) (b (F.lift.t i)) (ab.x i) (ab.y i) (diff_mem ab i) e.1 *
      value T (b (F.lift.t i)) (c (F.lift.t i)) (bc.x i) (bc.y i) (diff_mem bc i) e.2
  calc
    _ = ∏ i, ∑ e ∈ antidiagonal (ν i), f i e := by
      rw [prod_univ_sum]
      refine sum_congr rfl (fun z _ => ?_)
      rw [pdTaylorCoeff, pdTaylorCoeff, ← prod_mul_distrib]
    _ = _ := prod_congr rfl fun i _ =>
      value_cocycle (ab.x i) (ab.y i) (bc.y i) (diff_mem ab i) (diff_mem bc i) (diff_mem ac i) _

end Masullo.ADII.Scholze
