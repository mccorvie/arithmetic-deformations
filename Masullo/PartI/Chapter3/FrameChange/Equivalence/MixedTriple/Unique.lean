module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coproduct
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.Nilpotent.Basic

/-! ADII v1 Lemma 9.5.1, pp. 29–30, Complete I.3.5.7.1, pp. 112–113.
The orbit argument of Sec9h_MixedTest_Unique applied to a δ-stable
ambient ring. All bounded maps agree as soon as their three ordinary
substitutions and their values on q agree.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct

-- Keep the ℤ-module on the inner tensor product induced by its tensor algebra.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}
local notation "D(" p "," P ")" =>
  AdicCompletion (ph(p, Polynomial P, Polynomial.X)) (Polynomial P)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace PDTest.IsEnvelope
section Bounded

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]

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


end Orbit

section Uniqueness

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]
  [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L] {T : PDTest p}

private theorem orbit_closed (f g : T.B →+* C)
    (hq : f T.q = g T.q) (hn : IsNilpotent (f T.q - 1))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y)
    (x : T.B) (hx : ∀ n : ℕ, ∃ y ∈ orbit T f g, x - y ∈ ph(p, T.B, T.q) ^ n) :
    x ∈ orbit T f g := by
  intro k
  let φ := DeltaRing.frobenius p T.B ^ k
  obtain ⟨m, hm⟩ := orbit_nil (T := T) f hn k
  have h₁ : (f.comp φ) (T.q - 1) ^ m = 0 := by
    rw [map_sub, map_one]
    exact hm
  have h₂ : (g.comp φ) (T.q - 1) ^ m = 0 := by
    rw [map_sub, map_one, RingHom.comp_apply, show φ = DeltaRing.frobenius p T.B ^ k from rfl, orbit_q (T := T), ← hq,
      ← orbit_q (T := T)]
    exact hm
  apply sub_eq_zero.mp
  apply lattice_separated (L := L) (p := p)
  intro n
  obtain ⟨z, hz, he⟩ := hx (n + N + M + m)
  obtain ⟨a, ha⟩ := MixedJets.continuous_mixed_of_bound (f.comp φ) h₁ (fun t => hf (φ t)) n _
    (Ideal.pow_le_pow_right (by omega : n + N + m ≤ n + N + M + m) he)
  obtain ⟨b, hb⟩ := MixedJets.continuous_mixed_of_bound (g.comp φ) h₂ (fun t => hg (φ t)) n _
    (Ideal.pow_le_pow_right (by omega : n + M + m ≤ n + N + M + m) he)
  refine ⟨a - b, ?_⟩
  rw [← map_natCast (algebraMap L C), ← map_pow, ← map_mul, mul_sub, map_sub, ← ha, ← hb,
    map_sub, map_sub, show (f.comp φ) z = (g.comp φ) z from hz k, sub_sub_sub_cancel_right]
  rfl

/-- Two bounded maps to a rational lattice with nilpotent h coincide
when they agree on the ambient δ-ring. -/
public theorem bounded_ext {A : Type} [CommRing A] [DeltaRing p A] {q : A} {I : Ideal A}
    {j : A →+* T.B} (E : IsEnvelope p q I T j) (hp : IsUnit (p : C))
    {f g : T.B →+* C} (hn : IsNilpotent (f T.q - 1)) (he : f.comp j = g.comp j)
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y) :
    f = g := by
  have hq : f T.q = g T.q := by rw [← E.parameter]; exact RingHom.congr_fun he q
  have ha (x : A) : j x ∈ orbit T f g := by
    intro k
    induction k generalizing x with
    | zero => rw [pow_zero]; exact RingHom.congr_fun he x
    | succ k ih =>
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ← E.delta.map_frobenius]
      exact ih _
  have hgen := E.generated (orbit T f g) ha (orbit_delta hp f g) (orbit_gamma hp f g hq hn)
    (orbit_closed f g hq hn hf hg)
  refine RingHom.ext fun x => ?_
  have hx := hgen x 0
  rw [pow_zero] at hx
  exact hx

end Uniqueness
end PDTest.IsEnvelope

namespace MixedTriple

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]
  [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]

private theorem formal_bounded_ext {P : Type} [CommRing P] {f g : D(p, P) →+* C}
    (hq : f (MixedTest.formalQ p P) = g (MixedTest.formalQ p P))
    (hn : IsNilpotent (f (MixedTest.formalQ p P) - 1))
    (hc : f.comp (MixedTest.coeff p P) = g.comp (MixedTest.coeff p P))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y) : f = g := by
  obtain ⟨m, hm⟩ := hn
  refine MixedJets.mixed_completion_ext (Polynomial.X - 1 : Polynomial P) f g
    ⟨_, hf⟩ ⟨_, hg⟩ (m := m) ?_ (Polynomial.ringHom_ext (RingHom.congr_fun hc) hq)
  rw [map_sub, map_one, map_sub, map_one]
  exact hm

/-- Paper: ADII Lemma 9.5.1, p. 30. On the mixed triple envelope one
can check a bounded specialization on q and the three constant factors. -/
public theorem bounded_ext (E : MixedTriple F G H p) (hp : IsUnit (p : C))
    {f g : E.test.B →+* C} (hq : f E.test.q = g E.test.q)
    (hn : IsNilpotent (f E.test.q - 1))
    (ha : ∀ x, f (E.left (constIncl R x)) = g (E.left (constIncl R x)))
    (hb : ∀ x, f (E.middle (constIncl R x)) = g (E.middle (constIncl R x)))
    (hc : ∀ x, f (E.right (constIncl R x)) = g (E.right (constIncl R x)))
    {N M : ℕ} (hf : ∀ x, ∃ y, (p : C) ^ N * f x = algebraMap L C y)
    (hg : ∀ x, ∃ y, (p : C) ^ M * g x = algebraMap L C y) : f = g := by
  obtain ⟨δ, δ', j, _, _, _, _, _, hj, he, _⟩ := E.formal_envelope
  refine hj.bounded_ext hp hn (formal_bounded_ext ?_ ?_ ?_ (fun x => hf (j x))
    (fun x => hg (j x))) hf hg
  · rw [RingHom.comp_apply, RingHom.comp_apply, hj.parameter, hq]
  · rw [RingHom.comp_apply, hj.parameter]
    exact hn
  rw [RingHom.comp_assoc, RingHom.comp_assoc, he]
  let a := onConstants E.test E.left E.middle E.right
  have h := onConstants_spec E.test E.left E.middle E.right
  refine MixedJets.completion_ext ⟨_, fun x => hf (a x)⟩ ⟨_, fun x => hg (a x)⟩
    (Algebra.TensorProduct.ringHom_ext (Algebra.TensorProduct.ringHom_ext ?_ ?_) ?_)
  · refine RingHom.ext fun x => ?_
    change f (a (first p R x)) = g (a (first p R x))
    rw [show a _ = _ from (h x).1, ha]
  · refine RingHom.ext fun x => ?_
    change f (a (second p R x)) = g (a (second p R x))
    rw [show a _ = _ from (h x).2.1, hb]
  · refine RingHom.ext fun x => ?_
    change f (a (third p R x)) = g (a (third p R x))
    rw [show a _ = _ from (h x).2.2, hc]

end MixedTriple
end Masullo.ADII.Scholze
