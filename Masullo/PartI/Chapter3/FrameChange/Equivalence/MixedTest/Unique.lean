module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Coproduct
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.Nilpotent.Basic

/-! Complete, Part I, Chapter 3.

ADII v1 Lemma 9.5.1, p. 30, Complete I.3.5.7.1, pp. 112–113.
Uniqueness of bounded evaluation. Compare all Frobenius iterates simultaneously.
This allows cancellation of the q-fractions even though the ordinary diagonal
does not commute with the two Frobenius lifts. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₀(" p "," R ")" => pc(p, R ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

namespace MixedTest

local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}

section Bounded

variable {L C A : Type} [CommRing L] [CommRing C] [CommRing A] [Algebra L C]

/-- A bounded image is p-adically separated. This argument uses only the
image of L and works even if L has p-torsion. -/
private theorem lattice_separated [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]
    {c : C} (hc : ∀ n : ℕ, ∃ x, c = (p : C) ^ n * algebraMap L C x) : c = 0 := by
  let D := LinearMap.range (Algebra.linearMap L C)
  have : Module.Finite L D := inferInstanceAs (Module.Finite L (LinearMap.range (Algebra.linearMap L C)))
  have hd : IsAdicComplete (pI(p, L)) D := IsAdicComplete.of_finite _ _
  obtain ⟨x, hx⟩ := hc 0
  rw [pow_zero, one_mul] at hx
  let d : D := ⟨c, x, hx.symm⟩
  suffices d = 0 from congrArg Subtype.val this
  apply IsHausdorff.haus hd.toIsHausdorff
  intro n
  rw [SModEq.sub_mem, sub_zero]
  obtain ⟨y, hy⟩ := hc n
  have he : d = (p : L) ^ n • (⟨algebraMap L C y, y, rfl⟩ : D) := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_pow, map_natCast]
    exact hy
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial

/-- The explicit continuity estimate used to extend equalities from
algebraic functions to the completed envelope. -/
public theorem bound_on_power (p : ℕ) (q : A) (f : A →+* C)
    {m N : ℕ} (hq : (f q - 1) ^ m = 0)
    (hb : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (n : ℕ) {x : A} (hx : x ∈ ph(p, A, q) ^ (n + m)) :
    ∃ y, (p : C) ^ N * f x = (p : C) ^ n * algebraMap L C y := by
  rw [Ideal.span_insert] at hx
  have hm : x ∈ pI(p, A) ^ n ⊔ Ideal.span {q - 1} ^ m := Ideal.sup_pow_add_le_pow_sup_pow hx
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb'
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb'
  obtain ⟨y, hy⟩ := hb a
  refine ⟨y, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_sub, map_one, hq, zero_mul, add_zero,
    map_natCast, mul_left_comm, hy]

private theorem bounded_closed (L : Type) [CommRing L] [Algebra L C] [IsNoetherianRing L]
    [IsAdicComplete (pI(p, L)) L] (hp : IsUnit (p : C)) (q : A) (f g : A →+* C)
    (hq : f q = g q) (hn : IsNilpotent (f q - 1))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y)
    (x : A) (hx : ∀ n : ℕ, ∃ y, f y = g y ∧ x - y ∈ ph(p, A, q) ^ n) : f x = g x := by
  obtain ⟨m, hm⟩ := hn
  apply sub_eq_zero.mp
  apply (hp.pow (M + N)).mul_left_cancel
  rw [mul_zero]
  apply lattice_separated (L := L) (p := p)
  intro n
  obtain ⟨y, hy, hxy⟩ := hx (n + m)
  obtain ⟨a, ha⟩ := bound_on_power p q f hm hf n hxy
  obtain ⟨b, hb⟩ := bound_on_power p q g (by rwa [← hq]) hg n hxy
  refine ⟨p ^ M * a - p ^ N * b, ?_⟩
  rw [show f x - g x = f (x-y) - g (x-y) by rw [map_sub, map_sub, hy, sub_sub_sub_cancel_right],
    mul_sub, pow_add, mul_assoc, ha, mul_comm ((p : C) ^ M) ((p : C) ^ N), mul_assoc, hb,
    map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast, mul_sub,
    mul_left_comm ((p : C) ^ M), mul_left_comm ((p : C) ^ N)]

private theorem q_unit (hp : IsUnit (p : C)) (q : C) (hn : IsNilpotent (q - 1)) :
    IsUnit (QCrys.qInteger q p) := by
  let I := Ideal.span {q - 1}
  let π := Ideal.Quotient.mk I
  have hq : π q = 1 := by
    rw [← map_one π, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  have he : QCrys.qInteger q p - p ∈ I := by
    rw [← Ideal.Quotient.eq, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, map_natCast]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp he
  have hu := ((Commute.all _ x).isNilpotent_mul_right hn).isUnit_add_right_of_commute hp
    (Commute.all _ _)
  rwa [← hx, sub_add_cancel] at hu

end Bounded


section Orbit

variable {T : PDTest p} {C : Type} [CommRing C]

private def orbit (T : PDTest p) (f g : T.B →+* C) : Subring T.B where
  carrier := {x | ∀ k : ℕ, f ((DeltaRing.frobenius p T.B ^ k) x) =
    g ((DeltaRing.frobenius p T.B ^ k) x)}
  zero_mem' := fun k => by rw [map_zero, map_zero, map_zero]
  one_mem' := fun k => by rw [map_one, map_one, map_one]
  add_mem' := fun hx hy k => by rw [map_add, map_add, map_add, hx k, hy k]
  mul_mem' := fun hx hy k => by rw [map_mul, map_mul, map_mul, hx k, hy k]
  neg_mem' := fun hx k => by rw [map_neg, map_neg, map_neg, hx k]

private theorem orbit_delta (hp : IsUnit (p : C)) (f g : T.B →+* C)
    (x : T.B) (hx : x ∈ orbit T f g) : DeltaRing.delta p x ∈ orbit T f g := by
  intro k
  have he := hx (k + 1)
  rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, DeltaRing.frobenius_apply,
    map_add, map_add, map_add, map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    map_natCast, map_natCast, map_natCast, hx k, add_right_inj] at he
  exact hp.mul_left_cancel he

private theorem orbit_q (f : T.B →+* C) (k : ℕ) :
    f ((DeltaRing.frobenius p T.B ^ k) T.q) = f T.q ^ (p ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ k ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply,
      DeltaRing.frobenius_apply_of_delta_eq_zero T.toric, map_pow, map_pow, ih, pow_succ, pow_mul]

private theorem orbit_nil (f : T.B →+* C) (hn : IsNilpotent (f T.q - 1)) (k : ℕ) :
    IsNilpotent (f ((DeltaRing.frobenius p T.B ^ k) T.q) - 1) := by
  rw [orbit_q (T := T), ← QCrys.qInteger_mul_sub_one]
  exact (Commute.all _ _).isNilpotent_mul_left hn

private theorem orbit_gamma (hp : IsUnit (p : C)) (f g : T.B →+* C)
    (hq : f T.q = g T.q) (hn : IsNilpotent (f T.q - 1))
    (x : T.B) (hx : x ∈ orbit T f g) (hj : x ∈ T.J) :
    QCrys.gamma p T.q x ∈ orbit T f g := by
  intro k
  let φ := DeltaRing.frobenius p T.B
  have he : f ((φ ^ k) (φ x)) = g ((φ ^ k) (φ x)) := by
    have he := hx (k+1)
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply] at he
    exact he
  have hy := QCrys.pAnalog_mul_gamma (T.pre hj)
  rw [← show QCrys.qInteger T.q p * (QCrys.gamma p T.q x + DeltaRing.delta p x) =
        φ x from hy, map_mul, map_mul, map_mul, map_add, map_add, map_add,
    QCrys.map_qInteger, QCrys.map_qInteger, QCrys.map_qInteger,
    orbit_q (T := T) f, orbit_q (T := T) g, ← hq, orbit_delta hp f g x hx k] at he
  have hu : IsUnit (QCrys.qInteger (f T.q ^ (p ^ k)) p) := by
    apply q_unit hp
    rw [← orbit_q (T := T) f k]
    exact orbit_nil (T := T) f hn k
  exact add_right_cancel (hu.mul_left_cancel he)

private theorem agrees_lift (f g : T.B →+* C) (hq : f T.q = g T.q)
    (hn : IsNilpotent (f T.q - 1)) (a : Ah(R) →+* T.B) (ha : a Q(R) = T.q)
    (hc : ∀ x, a (constIncl R x) ∈ orbit T f g) (x : Ah(R)) :
    a x ∈ orbit T f g := by
  intro k
  let φ := DeltaRing.frobenius p T.B ^ k
  let I := Ideal.span {f (φ T.q) - 1}
  have : IsHausdorff I C := by
    obtain ⟨m, hm⟩ := orbit_nil (T := T) f hn k
    constructor
    intro c h
    have hbot : I ^ m = ⊥ := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
      exact hm
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hbot, sub_zero, Ideal.mem_bot]
      using h m
  refine RingHom.congr_fun (lift_ext (a := (f.comp φ).comp a) (b := (g.comp φ).comp a)
    I ?_ ?_ (fun r => hc r k)) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, ha]
    exact Ideal.mem_span_singleton_self _
  · simp only [RingHom.comp_apply, ha, φ, orbit_q (T := T), hq]

end Orbit

section Uniqueness

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]
  [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L] {T : PDTest p}
  {F : ZFrame d R} {G : ZFrame e R}

/-- Agreement at every Frobenius iterate is closed for the intrinsic topology
of the test. The composed maps retain the original denominator bounds. -/
private theorem orbit_closed (hp : IsUnit (p : C)) (f g : T.B →+* C)
    (hq : f T.q = g T.q) (hn : IsNilpotent (f T.q - 1))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y)
    (x : T.B) (hx : ∀ n : ℕ, ∃ y ∈ orbit T f g, x - y ∈ ph(p, T.B, T.q) ^ n) :
    x ∈ orbit T f g := by
  intro k
  let φ := DeltaRing.frobenius p T.B ^ k
  refine bounded_closed L hp T.q (f.comp φ) (g.comp φ) ?_ (orbit_nil (T := T) f hn k)
    (fun z => hf (φ z)) (fun z => hg (φ z)) x ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, orbit_q (T := T), orbit_q (T := T), hq]
  · intro n
    obtain ⟨y, hy, he⟩ := hx n
    exact ⟨y, hy k, he⟩

private theorem ambient_orbit (E : MixedTest F G p) (f g : E.test.B →+* C)
    (ha : f.comp E.ambient = g.comp E.ambient) (x : P₀(p, R)) :
    E.ambient x ∈ orbit E.test f g := by
  obtain ⟨δ, _, _, hd⟩ := E.ambient_delta
  intro k
  induction k generalizing x with
  | zero => rw [pow_zero]; exact RingHom.congr_fun ha x
  | succ k ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ← hd.map_frobenius]
    exact ih _

/-- Paper: ADII Lemma 9.5.1, p. 30, Complete I.3.5.7.1, p. 113.
A bounded map out of the mixed envelope into a rational lattice with
nilpotent image of h is determined by its values on q and both constant
factors. The two maps may have different denominator bounds. -/
public theorem bounded_ext (E : MixedTest F G p) (hp : IsUnit (p : C))
    {f g : E.test.B →+* C} (hq : f E.test.q = g E.test.q)
    (hn : IsNilpotent (f E.test.q - 1))
    (hl : ∀ x, f (E.left (constIncl R x)) = g (E.left (constIncl R x)))
    (hr : ∀ x, f (E.right (constIncl R x)) = g (E.right (constIncl R x)))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y) :
    f = g := by
  let ι := algebraMap (R ⊗[ℤ] R) P₀(p, R)
  have he : (f.comp E.ambient).comp ι = (g.comp E.ambient).comp ι := by
    apply Algebra.TensorProduct.ringHom_ext
    · refine RingHom.ext fun x => ?_
      change f (E.ambient (first p R x)) = g (E.ambient (first p R x))
      rw [E.ambient_first, hl]
    · refine RingHom.ext fun x => ?_
      change f (E.ambient (second p R x)) = g (E.ambient (second p R x))
      rw [E.ambient_second, hr]
  have ha : f.comp E.ambient = g.comp E.ambient := by
    refine RingHom.ext fun x => bounded_closed L hp E.test.q f g hq hn hf hg (E.ambient x) ?_
    intro n
    obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton _) n x
    refine ⟨E.ambient (ι y), RingHom.congr_fun he y, ?_⟩
    have hm := Ideal.mem_map_of_mem E.ambient hy
    rw [Ideal.map_map, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast, map_sub] at hm
    exact Ideal.pow_right_mono (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _))) n hm
  have hgen := E.generated (orbit E.test f g)
    (agrees_lift f g hq hn E.left E.endpoints.first
      (fun x => E.ambient_first x ▸ ambient_orbit E f g ha (first p R x)))
    (agrees_lift f g hq hn E.right E.endpoints.second
      (fun x => E.ambient_second x ▸ ambient_orbit E f g ha (second p R x)))
    (orbit_delta hp f g) (orbit_gamma hp f g hq hn) (orbit_closed hp f g hq hn hf hg)
  refine RingHom.ext fun x => ?_
  have hx := hgen x 0
  rw [pow_zero] at hx
  exact hx

end Uniqueness

end MixedTest
end Masullo.ADII.Scholze
