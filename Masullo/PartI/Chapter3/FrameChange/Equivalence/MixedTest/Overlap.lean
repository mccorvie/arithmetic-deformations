module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Evaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Unique
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part I, Chapter 3.

ADII v1 Lemma 9.5.1, pp. 29–30, Complete I.3.5.7.1, pp. 112–113.
The ordinary diagonal on a fixed mixed envelope at all precisions.
The universal map to any other test with a bounded evaluation identifies
that evaluation with this one. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}

namespace MixedTest

local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Ordinary diagonal at jet order zero. -/
public def diagonal (E : MixedTest F G p) (m : ℕ) : E.test.B →+* C(R, m, p) :=
  (E.evaluation m).choose

/-- The map from the factorial localization into the rational overlap. -/
public def openMap (E : MixedTest F G p) (m : ℕ) : Bm(R, m) →+* C(R, m, p) :=
  (E.evaluation m).choose_spec.choose

/-- Both legs and the open comparison restrict to the canonical substitution. -/
public theorem diagonal_spec (E : MixedTest F G p) (m : ℕ) :
    (E.diagonal m).comp E.left = r(R, m, p) ∧ (E.diagonal m).comp E.right = r(R, m, p) ∧
      (E.openMap m).comp (precMap R m) = r(R, m, p) ∧
      ∀ z, ∃ y, (p : C(R, m, p)) ^ (2 * (m - 1)) * E.diagonal m z = ι(R, m, p) y :=
  (E.evaluation m).choose_spec.choose_spec

private theorem diagonal_nil (E : MixedTest F G p) (m : ℕ) :
    (E.diagonal m E.test.q - 1) ^ m = 0 := by
  have hq : E.diagonal m E.test.q = r(R, m, p) Q(R) :=
    (congrArg (E.diagonal m) E.endpoints.first).symm.trans (RingHom.congr_fun (E.diagonal_spec m).1 _)
  let u := r(R, m, p)
  have hπ : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m) ((Q(R) - 1) ^ m) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.pow_mem_pow
    rw [← map_one (algebraMap S Ah(R)), ← map_sub]
    exact Ideal.mem_span_singleton_self _
  rw [hq, ← map_one u, ← map_sub, ← map_pow, RingHom.comp_apply, RingHom.comp_apply,
    hπ, map_zero, map_zero]

/-- A quantitative continuity estimate for the ordinary diagonal in
the topology defined by the lattice L. -/
public theorem diagonal_continuous (E : MixedTest F G p) (m n : ℕ) {x : E.test.B}
    (hx : x ∈ Ideal.span {(p : E.test.B), E.test.q - 1} ^ (n + m + 2 * (m - 1))) :
    ∃ y, E.diagonal m x = (p : C(R, m, p)) ^ n * ι(R, m, p) y := by
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast ι(R, m, p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [Nat.add_right_comm] at hx
  obtain ⟨y, hy⟩ := bound_on_power p _ _ (E.diagonal_nil m) (E.diagonal_spec m).2.2.2
    (n + 2 * (m - 1)) hx
  refine ⟨y, (hp.pow (2 * (m - 1))).mul_left_cancel ?_⟩
  rw [hy, pow_add, mul_comm ((p : C(R, m, p)) ^ n), mul_assoc]

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Uniqueness with an arbitrary uniform
denominator bound, including one obtained by a different PD model. -/
public theorem diagonal_unique (E : MixedTest F G p) (m : ℕ) (g : E.test.B →+* C(R, m, p))
    (hl : g.comp E.left = r(R, m, p)) (hr : g.comp E.right = r(R, m, p))
    {N : ℕ} (hb : ∀ z, ∃ y, (p : C(R, m, p)) ^ N * g z = ι(R, m, p) y) :
    g = E.diagonal m := by
  have := noetherian F m p
  have := complete_p p Am(R, m)
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast ι(R, m, p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨ha, ha', _, h⟩ := E.diagonal_spec m
  have ha := RingHom.congr_fun (ha.trans hl.symm)
  have ha' := RingHom.congr_fun (ha'.trans hr.symm)
  exact (E.bounded_ext hp (by rw [← E.endpoints.first]; exact ha _) ⟨m, E.diagonal_nil m⟩
    (fun _ => ha _) (fun _ => ha' _) h hb).symm

/-- The open-side map is also determined by its values on the lift. -/
public theorem openMap_unique (E : MixedTest F G p) (m : ℕ) (k : Bm(R, m) →+* C(R, m, p))
    (hk : k.comp (precMap R m) = r(R, m, p)) : k = E.openMap m := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((m + 1).factorial : Am(R, m)))
  exact Ideal.Quotient.ringHom_ext (hk.trans (E.diagonal_spec m).2.2.1.symm)

/-- Any bounded mixed test on the overlap receives a unique map from
the universal one, and that map respects the ordinary diagonal. -/
public theorem diagonal_factor (E : MixedTest F G p) (m : ℕ)
    (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F G a b)
    (g : T.B →+* C(R, m, p)) (ha : g.comp a = r(R, m, p)) (hb : g.comp b = r(R, m, p))
    {N : ℕ} (hg : ∀ z, ∃ y, (p : C(R, m, p)) ^ N * g z = ι(R, m, p) y) :
    ∃! f : E.test.B →+* T.B, DeltaRing.IsDeltaMap p f ∧ E.test.J ≤ T.J.comap f ∧
      f.comp E.left = a ∧ f.comp E.right = b ∧ g.comp f = E.diagonal m := by
  obtain ⟨f, ⟨hf, hj, hl, hr⟩, hu⟩ := E.universal T a b c
  refine ⟨f, ⟨hf, hj, hl, hr, E.diagonal_unique m _ ?_ ?_ (fun z => hg (f z))⟩, ?_⟩
  · rw [RingHom.comp_assoc, hl, ha]
  · rw [RingHom.comp_assoc, hr, hb]
  · rintro f' ⟨hf', hj', hl', hr', _⟩
    exact hu _ ⟨hf', hj', hl', hr'⟩

section Truncation

variable {m n : ℕ}

private theorem map_completion (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (a : A →+* B) :
    ∃ t : pc(p, A) →+* pc(p, B),
      t.comp (algebraMap A pc(p, A)) = (algebraMap B pc(p, B)).comp a := by
  have := complete_p p B
  let u := (algebraMap B pc(p, B)).comp a
  have hu : (pI(p, A)).map u ≤ pI(p, pc(p, B)) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨AdicCompletion.liftOfComplete u hu,
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap u hu)⟩

private theorem map_away (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (t : A →+* B) :
    let K := Localization.Away (p : A)
    let L := Localization.Away (p : B)
    ∃ u : K →+* L, u.comp (algebraMap A K) = (algebraMap B L).comp t := by
  intro K L
  let b := (algebraMap B L).comp t
  have hb : IsUnit (b (p : A)) := by
    rw [map_natCast, ← map_natCast (algebraMap B L)]
    exact IsLocalization.Away.algebraMap_isUnit _
  let u : K →+* L := IsLocalization.Away.lift (p : A) hb
  exact ⟨u, RingHom.ext fun x => IsLocalization.Away.lift_eq («S» := K) (p : A) hb x⟩

private theorem map_bound {A B U V W : Type} [CommRing A] [CommRing B]
    [CommRing U] [CommRing V] [CommRing W] {t : A →+* B} {u : U →+* V}
    {i : A →+* U} {j : B →+* V} (hu : u.comp i = j.comp t) {g : W →+* U}
    {p N : ℕ} (hg : ∀ x, ∃ y, (p : U) ^ N * g x = i y) (x : W) :
    ∃ y, (p : V) ^ N * (u.comp g) x = j y := by
  obtain ⟨y, hy⟩ := hg x
  have h := congrArg u hy
  rw [map_mul, map_pow, map_natCast] at h
  exact ⟨t y, h.trans (RingHom.congr_fun hu y)⟩

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Reducing h-precision commutes with the
canonical bounded diagonal on the same integral test. The reduction on
the rational overlaps is induced by the reduction on the lattices. -/
public theorem diagonal_truncate (E : MixedTest F G p) (hmn : m ≤ n) :
    ∃ (t : L(R, n, p) →+* L(R, m, p)) (u : C(R, n, p) →+* C(R, m, p)),
      t.comp π(R, n, p) = π(R, m, p) ∧
      u.comp ι(R, n, p) = (ι(R, m, p)).comp t ∧ u.comp (E.diagonal n) = E.diagonal m := by
  obtain ⟨t, he⟩ := map_completion p (Ideal.Quotient.factorPow (hIdeal(Ah(R))) hmn)
  have ht : t.comp π(R, n, p) = π(R, m, p) := by
    rw [← RingHom.comp_assoc, he]
    exact RingHom.ext fun _ => rfl
  obtain ⟨u, hu⟩ := map_away p t
  have hr : u.comp r(R, n, p) = r(R, m, p) := by
    rw [← RingHom.comp_assoc, hu, RingHom.comp_assoc, ht]
  obtain ⟨hl, hr', _, hd⟩ := E.diagonal_spec n
  refine ⟨t, u, ht, hu, E.diagonal_unique m _ ?_ ?_ (map_bound hu hd)⟩
  · rw [RingHom.comp_assoc, hl, hr]
  · rw [RingHom.comp_assoc, hr', hr]

end Truncation

end MixedTest
end Masullo.ADII.Scholze
