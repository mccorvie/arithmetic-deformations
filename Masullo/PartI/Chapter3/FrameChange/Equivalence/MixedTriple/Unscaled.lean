module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Envelope
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Fractions
import TauCeti.RingTheory.DeltaRing.Completion

/-! ADII v1 Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, p. 113.
An unscaled integrality argument. Record the values of an evaluation
after all Frobenius iterates. The shift is Frobenius on this rational
sequence ring. In the largest δ-subring with integral zeroth component,
ordinary division of x^p by p is allowed when its zeroth component is
zero. For m < p the q-integer is p times a unit in that very subring.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
local notation "pI(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}
variable {p m : ℕ} [Fact p.Prime]

namespace PDTest.IsEnvelope

section Subrings

variable {A C : Type} [CommRing A] [CommRing C]

private theorem correction (U : Subring A) {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
    DeltaRing.addCorrection p x y ∈ U := by
  rw [← show U.subtype (DeltaRing.addCorrection p (⟨x, hx⟩ : U) ⟨y, hy⟩) =
      DeltaRing.addCorrection p x y from DeltaRing.map_addCorrection _ _ _]
  exact Subtype.property _

variable (p : ℕ) [Fact p.Prime] [DeltaRing p A]

private def step (U : Subring A) : Subring A where
  carrier := {x | x ∈ U ∧ DeltaRing.delta p x ∈ U}
  zero_mem' := ⟨U.zero_mem, by rw [DeltaRing.delta_zero]; exact U.zero_mem⟩
  one_mem' := ⟨U.one_mem, by rw [DeltaRing.delta_one]; exact U.zero_mem⟩
  add_mem' := fun hx hy => ⟨U.add_mem hx.1 hy.1, by
    rw [DeltaRing.delta_add]
    exact U.add_mem (U.add_mem hx.2 hy.2) (correction U hx.1 hy.1)⟩
  neg_mem' := fun hx => ⟨U.neg_mem hx.1, by
    rw [DeltaRing.delta_neg]
    exact U.sub_mem (U.neg_mem hx.2) (correction U hx.1 (U.neg_mem hx.1))⟩
  mul_mem' := fun hx hy => ⟨U.mul_mem hx.1 hy.1, by
    rw [DeltaRing.delta_mul]
    exact U.add_mem (U.add_mem (U.mul_mem (U.pow_mem hx.1 _) hy.2)
      (U.mul_mem (U.pow_mem hy.1 _) hx.2))
      (U.mul_mem (U.mul_mem (natCast_mem U p) hx.2) hy.2)⟩

private def stage (U : Subring A) : ℕ → Subring A
  | 0 => U
  | n + 1 => step p (stage U n)

private def core (U : Subring A) : Subring A := ⨅ n, stage p U n

variable {p}

private theorem mem_core {x : A} {U : Subring A} : x ∈ core p U ↔ ∀ n, x ∈ stage p U n :=
  Subring.mem_iInf

private theorem in_base {x : A} {U : Subring A} (hx : x ∈ core p U) : x ∈ U :=
  mem_core.mp hx 0

private theorem core_delta (U : Subring A) (x : A) (hx : x ∈ core p U) :
    DeltaRing.delta p x ∈ core p U :=
  mem_core.mpr fun n => (show x ∈ step p (stage p U n) from mem_core.mp hx (n+1)).2

private theorem core_map [DeltaRing p C] {U : Subring C} (i : A →+* C)
    (hi : DeltaRing.IsDeltaMap p i) (h : ∀ x, i x ∈ U) (x : A) : i x ∈ core p U := by
  apply mem_core.mpr
  intro n
  induction n generalizing x with
  | zero => exact h _
  | succ n ih =>
    change i x ∈ step p (stage p U n)
    exact ⟨ih x, (hi.map_delta x) ▸ ih (DeltaRing.delta p x)⟩

private theorem core_comap [DeltaRing p C] (U : Subring C) (i : A →+* C)
    (hi : DeltaRing.IsDeltaMap p i) (x : A) : x ∈ core p (U.comap i) ↔ i x ∈ core p U := by
  rw [mem_core, mem_core]
  apply forall_congr'
  intro n
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (_ ∧ DeltaRing.delta p x ∈ stage p (U.comap i) n) ↔
      (_ ∧ DeltaRing.delta p (i x) ∈ stage p U n)
    rw [← hi.map_delta]
    exact and_congr (ih _) (ih _)

private theorem divided_frob (hp : IsUnit (p : A)) (D : Subring A) {x y : A}
    (he : x ^ p = p * y) (hy : y ∈ D) (hd : DeltaRing.delta p x ∈ D) :
    ∃ z ∈ D, DeltaRing.frobenius p A y = p * z := by
  have hx : DeltaRing.frobenius p A x = p * (y + DeltaRing.delta p x) := by
    rw [DeltaRing.frobenius_apply, he, mul_add]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  have h := congrArg (DeltaRing.frobenius p A) he
  rw [map_pow, map_mul, map_natCast, hx, mul_pow,
    show (p : A) ^ p = p * (p * (p : A) ^ r) by rw [← mul_assoc, ← pow_two, ← pow_add, ← hr],
    mul_assoc, mul_assoc] at h
  exact ⟨_, D.mul_mem (D.pow_mem (natCast_mem D p) r) (D.pow_mem (D.add_mem hy hd) p),
    hp.mul_left_cancel h.symm⟩

/-- Ordinary divided powers inside the successive integrality conditions. -/
private theorem stage_divided (hp : IsUnit (p : A)) (v : A →+* C) (U : Subring C)
    (n : ℕ) (x y : A) (hx : x ∈ stage p (U.comap v) n)
    (hz : v x ^ p = 0) (he : x ^ p = p * y) : y ∈ stage p (U.comap v) n := by
  have hy : v y = 0 := by
    apply (hp.map v).mul_left_cancel
    rw [← map_mul, ← he, map_pow, hz, mul_zero]
  induction n generalizing x y with
  | zero =>
    change v y ∈ U
    rw [hy]
    exact U.zero_mem
  | succ n ih =>
    let D := stage p (U.comap v) n
    change x ∈ step p D at hx
    change y ∈ step p D
    have hm : y ∈ D := ih x y hx.1 hz he hy
    obtain ⟨z, hz', hf⟩ := divided_frob hp D he hm hx.2
    obtain ⟨w, hw⟩ := hp.dvd (a := y ^ p)
    have hzero : v y ^ p = 0 := by rw [hy, zero_pow (Fact.out : p.Prime).ne_zero]
    have hw' : v w = 0 := by
      apply (hp.map v).mul_left_cancel
      rw [← map_mul, ← hw, map_pow, hzero, mul_zero]
    have hv : w ∈ D := ih y w hm hzero hw hw'
    have h := DeltaRing.frobenius_sub_pow (p := p) y
    rw [hf, hw, ← mul_sub] at h
    exact ⟨hm, (hp.mul_left_cancel h) ▸ D.sub_mem hz' hv⟩

private theorem core_divided (hp : IsUnit (p : A)) (v : A →+* C) (U : Subring C)
    (x : A) (hx : x ∈ core p (U.comap v)) (hz : v x ^ p = 0) :
    ∃ y ∈ core p (U.comap v), x ^ p = p * y := by
  obtain ⟨y, he⟩ := hp.dvd (a := x ^ p)
  exact ⟨y, mem_core.mpr fun n => stage_divided hp v U n x y (mem_core.mp hx n) hz he, he⟩

end Subrings

section Gamma

variable {A C : Type} [CommRing A] [CommRing C] [DeltaRing p A]

private theorem unscaled_gamma (hp : IsUnit (p : A)) (v : A →+* C) (U : Subring C)
    {q x y : A} (hq : q ∈ core p (U.comap v)) (hn : (q - 1) ^ m = 0) (hm : m < p)
    (hx : x ∈ core p (U.comap v)) (hz : v x ^ p = 0)
    (he : QCrys.qInteger q p * (y + DeltaRing.delta p x) = DeltaRing.frobenius p A x) :
    y ∈ core p (U.comap v) := by
  let D := core p (U.comap v)
  let t : D := ⟨q, hq⟩
  have ht : (t - 1) ^ m = 0 := by
    apply Subtype.ext
    exact hn
  obtain ⟨u, hu, heq⟩ := MixedJets.unscaled_unit (Fact.out : p.Prime) (t - 1) ht hm
  rw [add_sub_cancel] at heq
  have hq' := congrArg D.subtype heq
  rw [QCrys.map_qInteger, map_mul, map_natCast] at hq'
  obtain ⟨b, hb, hxb⟩ := core_divided hp v U x hx hz
  have hd := core_delta _ _ hx
  have hd' : b + DeltaRing.delta p x ∈ D := D.add_mem hb hd
  rw [show QCrys.qInteger q p = _ from hq', DeltaRing.frobenius_apply, hxb, ← mul_add,
    mul_assoc] at he
  obtain ⟨w, hw⟩ := hu.dvd (a := (⟨_, hd'⟩ : D))
  have hval : b + DeltaRing.delta p x = D.subtype u * D.subtype w :=
    (congrArg D.subtype hw).trans (map_mul _ _ _)
  have hh : y + DeltaRing.delta p x = D.subtype w :=
    (hu.map D.subtype).mul_left_cancel ((hp.mul_left_cancel he).trans hval)
  rw [← add_sub_cancel_right y (DeltaRing.delta p x), hh]
  exact D.sub_mem w.property hd

variable {T : PDTest p}

private def ghosts (f : T.B →+* C) : T.B →+* (ℕ → C) :=
  RingHom.pi fun k => f.comp (DeltaRing.frobenius p T.B ^ k)

private theorem ghosts_delta (hp : IsUnit (p : C)) (f : T.B →+* C) :
    ∃ _ : DeltaRing p (ℕ → C), DeltaRing.IsDeltaMap p (ghosts (T := T) f) := by
  have hu : IsUnit (p : ℕ → C) := by
    rw [← map_natCast (Pi.constRingHom ℕ C)]
    exact hp.map _
  let φ : (ℕ → C) →+* (ℕ → C) := RingHom.pi fun k => Pi.evalRingHom _ (k+1)
  have hφ : DeltaRing.IsFrobeniusLift p φ := ⟨fun _ => hu.dvd⟩
  let δ := DeltaRing.ofFrobeniusLift hu.isRegular φ hφ
  refine ⟨δ, ?_⟩
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular, DeltaRing.frobenius_ofFrobeniusLift]
  ext x k
  change f ((DeltaRing.frobenius p T.B ^ k) (DeltaRing.frobenius p T.B x)) =
    f ((DeltaRing.frobenius p T.B ^ (k+1)) x)
  rw [pow_succ, RingHom.mul_def, RingHom.comp_apply]

private theorem ghosts_nil (f : T.B →+* C) (hn : (f T.q - 1) ^ m = 0) :
    (ghosts (T := T) f T.q - 1) ^ m = 0 := by
  ext k
  change (f ((DeltaRing.frobenius p T.B ^ k) T.q) - 1) ^ m = 0
  have h : f ((DeltaRing.frobenius p T.B ^ k) T.q) = f T.q ^ (p ^ k) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ k ih =>
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply,
        DeltaRing.frobenius_apply_of_delta_eq_zero T.toric, map_pow, map_pow, ih, pow_succ, pow_mul]
  rw [h, ← QCrys.qInteger_mul_sub_one, mul_pow, hn, mul_zero]

private theorem core_gamma (hp : IsUnit (p : C)) (f : T.B →+* C) (U : Subring C)
    (hq : T.q ∈ core p (U.comap f)) (hn : (f T.q - 1) ^ m = 0) (hm : m < p)
    (x : T.B) (hx : x ∈ core p (U.comap f)) (hj : x ∈ T.J) (hz : f x ^ p = 0) :
    QCrys.gamma p T.q x ∈ core p (U.comap f) := by
  let i := ghosts (T := T) f
  let v : (ℕ → C) →+* C := Pi.evalRingHom _ 0
  obtain ⟨δ, hi⟩ := ghosts_delta (T := T) hp f
  have huv : IsUnit (p : ℕ → C) := by
    rw [← map_natCast (Pi.constRingHom ℕ C)]
    exact hp.map _
  have hv (y : T.B) : v (i y) = f y := by
    change f ((DeltaRing.frobenius p T.B ^ 0) y) = f y
    rw [pow_zero]
    rfl
  have hcore (y : T.B) : y ∈ core p (U.comap f) ↔ i y ∈ core p (U.comap v) := by
    rw [← core_comap _ _ hi, Subring.comap_comap, show v.comp i = f from RingHom.ext hv]
  apply (hcore _).mpr
  refine unscaled_gamma huv v U ((hcore _).mp hq) (ghosts_nil (T := T) f hn) hm
    ((hcore _).mp hx) (by rw [hv, hz]) ?_
  have he := congrArg i (QCrys.pAnalog_mul_gamma (T.pre hj))
  rw [map_mul, QCrys.map_qInteger, map_add, hi.map_delta, hi.map_frobenius] at he
  exact he

end Gamma

section Closed

variable {A C : Type} [CommRing A] [CommRing C] [DeltaRing p A]

private theorem core_closed (q : A) (D : Subring A)
    (hc : ∀ x, (∀ n : ℕ, ∃ y ∈ D, x - y ∈ ph(p, A, q) ^ n) → x ∈ D)
    (x : A) (hx : ∀ n : ℕ, ∃ y ∈ core p D, x - y ∈ ph(p, A, q) ^ n) : x ∈ core p D := by
  apply mem_core.mpr
  intro k
  induction k generalizing x with
  | zero =>
    apply hc
    intro n
    obtain ⟨y, hy, he⟩ := hx n
    exact ⟨y, in_base hy, he⟩
  | succ k ih =>
    change x ∈ step p (stage p D k)
    refine ⟨ih x hx, ih _ fun n => ?_⟩
    obtain ⟨y, hy, he⟩ := hx (n+1)
    exact ⟨_, core_delta _ _ hy,
      DeltaRing.delta_sub_delta_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) he⟩

/-- Paper: ADII Lemma 9.5.1, p. 30. Integrality propagates from the
ambient ring to the completed q-PD envelope at unscaled precision m < p
if the image of the test ideal has vanishing p-th powers. -/
public theorem integral_unscaled {q : A} {I : Ideal A} {T : PDTest p} {j : A →+* T.B}
    (E : IsEnvelope p q I T j) (hp : IsUnit (p : C)) (f : T.B →+* C) (U : Subring C)
    (hn : (f T.q - 1) ^ m = 0) (hm : m < p) (ha : ∀ x, f (j x) ∈ U)
    (hz : ∀ x ∈ T.J, f x ^ p = 0)
    (hc : ∀ x, (∀ n : ℕ, ∃ y : T.B, f y ∈ U ∧ x - y ∈ ph(p, T.B, T.q) ^ n) → f x ∈ U)
    (x : T.B) : f x ∈ U := by
  let D := U.comap f
  have hamb := core_map (U := D) j E.delta ha
  have hq : T.q ∈ core p D := E.parameter ▸ hamb q
  exact in_base (U := D) (x := x) (p := p) (E.generated (core p D) hamb (core_delta D)
    (fun y hy hj => core_gamma hp f U hq hn hm y hy hj (hz y hj))
    (core_closed T.q D hc) x)

end Closed

end PDTest.IsEnvelope
end Masullo.ADII.Scholze
