module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Unique
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! ADII v1 Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
Rescale once for the three endpoints, using the finite lattice generated
by h/p² as in Sec9h_MixedTest_Evaluation. The resulting map specializes
the entire integral triple test with a uniform denominator bound.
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
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

namespace MixedTriple

open MixedTest (complete_p noetherian lift_ext)

local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X

section Rescale

variable {B : Type} [CommRing B] [IsAdicComplete (pI(p, B)) B]

/-- The rescaled specialization works on any p-complete p-torsion-free
target. In particular it works at p = 2. -/
public theorem evaluate_rescaled (E : MixedTriple F G H p) (hp : IsRegular (p : B))
    (r : Ah(R) →+* B) (z : B) (hz : r Q(R) = 1 + p * (p * z)) :
    ∃ g : E.test.B →+* B, g.comp E.left = r ∧ g.comp E.middle = r ∧ g.comp E.right = r := by
  let a := r.comp (constIncl R)
  let m := join p a a a
  obtain ⟨δ, hF, hG, hH, _⟩ := joint_delta F G H p
  obtain ⟨T, f, v, hf, hJ, hv, hq⟩ := MixedTest.rescaled_test hp m z
  have hag (x y) (he : m x = m y) : f x - f y ∈ T.J := by
    rw [← map_sub]
    apply hJ
    rw [map_sub, he, sub_self]
    exact Ideal.zero_mem _
  obtain ⟨l, t, w, lt, tw, hl, ht, hw⟩ := endpoints_of_constants T F G H
    (f.comp (first p R)) (f.comp (second p R)) (f.comp (third p R))
    (fun x => hag _ _ ((join_first p a a a x).trans (join_second p a a a x).symm))
    (fun x => hag _ _ ((join_second p a a a x).trans (join_third p a a a x).symm))
    (fun i => (hf.map_delta _).symm.trans (by rw [hF, map_zero]))
    (fun i => (hf.map_delta _).symm.trans (by rw [hG, map_zero]))
    (fun i => (hf.map_delta _).symm.trans (by rw [hH, map_zero]))
  obtain ⟨s, ⟨_, _, hs₁, hs₂, hs₃⟩, _⟩ := E.universal T l t w lt tw
  have hmem : r Q(R) - 1 ∈ pI(p, B) := by
    rw [hz, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine ⟨v.comp s, ?_, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hs₁]
    symm
    refine lift_ext _ hmem ?_ (fun x => ?_)
    · rw [RingHom.comp_apply, lt.first, hq, hz]
    · rw [RingHom.comp_apply, hl]
      exact ((RingHom.congr_fun hv (first p R x)).trans (join_first p a a a x)).symm
  · rw [RingHom.comp_assoc, hs₂]
    symm
    refine lift_ext _ hmem ?_ (fun x => ?_)
    · rw [RingHom.comp_apply, lt.second, hq, hz]
    · rw [RingHom.comp_apply, ht]
      exact ((RingHom.congr_fun hv (second p R x)).trans (join_second p a a a x)).symm
  · rw [RingHom.comp_assoc, hs₃]
    symm
    refine lift_ext _ hmem ?_ (fun x => ?_)
    · rw [RingHom.comp_apply, tw.second, hq, hz]
    · rw [RingHom.comp_apply, hw]
      exact ((RingHom.congr_fun hv (third p R x)).trans (join_third p a a a x)).symm

end Rescale

section Bound

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]

private theorem power_bound {m j : ℕ} (hj : j < m) (p : ℕ) (x : L) (u : C)
    (hu : algebraMap L C x = p * (p * u)) :
    ∃ y : L, (p : C) ^ (2 * (m - 1)) * u ^ j = algebraMap L C y := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j ≤ m - 1 by omega)
  refine ⟨(p : L) ^ (2 * k) * x ^ j, ?_⟩
  rw [map_mul, map_pow, map_pow, map_natCast, hu, hk, mul_add, pow_add,
    pow_mul, pow_two, ← mul_assoc (p : C) (p : C) u, mul_pow ((p : C) * p) u]
  rw [mul_assoc, mul_left_comm]

private theorem adjoin_bound {m : ℕ} (p : ℕ) (x : L) (u : C)
    (hu : algebraMap L C x = p * (p * u)) (hn : u ^ m = 0)
    (z : C) (hz : z ∈ Algebra.adjoin L {u}) :
    ∃ y : L, (p : C) ^ (2 * (m - 1)) * z = algebraMap L C y := by
  classical
  have he : Polynomial.aeval u ((Polynomial.X : Polynomial L) ^ m) = 0 := by
    rw [map_pow, Polynomial.aeval_X, hn]
  change z ∈ (Algebra.adjoin L {u}).toSubmodule at hz
  rw [← Submodule.span_range_natDegree_eq_adjoin (Polynomial.monic_X_pow m) he] at hz
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hj' := Finset.mem_range.mp hj
    exact power_bound (lt_of_lt_of_le hj' (Polynomial.natDegree_X_pow_le m)) p x u hu
  | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v+w, by rw [mul_add, hv, hw, map_add]⟩
  | smul r a _ ha =>
    obtain ⟨v, hv⟩ := ha
    exact ⟨r*v, by rw [Algebra.smul_def, mul_left_comm, hv, map_mul]⟩

private theorem adjoin_complete {m : ℕ} [IsNoetherianRing L]
    (p : ℕ) [IsAdicComplete (pI(p, L)) L] (u : C) (hn : u ^ m = 0) :
    let B := Algebra.adjoin L {u}
    IsAdicComplete (pI(p, B)) B := by
  intro B
  have hi : IsIntegral L u := ⟨Polynomial.X ^ m, Polynomial.monic_X_pow m, by
    rw [← Polynomial.aeval_def, map_pow, Polynomial.aeval_X, hn]⟩
  have : Module.Finite L B := Algebra.finite_adjoin_simple_of_isIntegral hi
  have hp : (pI(p, L)).map (algebraMap L B) = pI(p, B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hp, IsAdicComplete.map_algebraMap_iff]
  exact IsAdicComplete.of_finite _ _

private theorem adjoin_regular (L : Type) [CommRing L] [Algebra L C] (p : ℕ)
    (hp : IsUnit (p : C)) (u : C) : IsRegular (p : Algebra.adjoin L {u}) := by
  let B := Algebra.adjoin L {u}
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y hxy
  apply Subtype.ext
  apply hp.mul_left_cancel
  have he := congrArg B.val hxy
  rw [map_mul, map_mul, map_natCast] at he
  exact he

end Bound

/-- Evaluate at a nilpotent h in any complete Noetherian lattice. The bound
depends only on the nilpotence exponent and also works when p = 2. -/
public theorem evaluate_nilpotent (E : MixedTriple F G H p) {L : Type} [CommRing L]
    [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L] (r : Ah(R) →+* L) {m : ℕ}
    (hm : (r Q(R) - 1) ^ m = 0) :
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    ∃ g : E.test.B →+* C, g.comp E.left = ι.comp r ∧ g.comp E.middle = ι.comp r ∧ g.comp E.right = ι.comp r ∧
      ∀ z, ∃ y, (p : C) ^ (2 * (m - 1)) * g z = ι y := by
  intro C ι
  have hp : IsUnit (p : C) := by
    rw [← map_natCast ι]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨u, hu⟩ := (hp.mul hp).dvd (a := ι (r Q(R) - 1))
  rw [mul_assoc] at hu
  have hn : u ^ m = 0 := by
    have h := congrArg ι hm
    rw [map_pow, hu, mul_pow, mul_pow, map_zero] at h
    exact (hp.pow m).mul_left_cancel ((hp.pow m).mul_left_cancel (h.trans
      (by rw [mul_zero, mul_zero])))
  let B := Algebra.adjoin L {u}
  have hc : IsAdicComplete (pI(p, B)) B := adjoin_complete p u hn
  let b := (algebraMap L B).comp r
  let t : B := ⟨u, Algebra.subset_adjoin rfl⟩
  have he : b Q(R) = 1 + p * (p * t) := by
    apply Subtype.ext
    change B.val (b Q(R)) = B.val (1 + p * (p * t))
    rw [map_add, map_one, map_mul, map_natCast, map_mul, map_natCast, show B.val t = u from rfl]
    change ι (r Q(R)) = _
    rw [← hu, map_sub, map_one, add_comm, sub_add_cancel]
  obtain ⟨f, hf, hf', hf''⟩ := E.evaluate_rescaled (adjoin_regular L p hp u) b t he
  refine ⟨B.val.toRingHom.comp f, ?_, ?_, ?_, fun z => adjoin_bound p _ u hu hn _ (f z).property⟩
  · rw [RingHom.comp_assoc, hf]
    rfl
  · rw [RingHom.comp_assoc, hf']
    rfl
  · rw [RingHom.comp_assoc, hf'']
    rfl

/-- Paper: ADII Lemma 9.5.1, pp. 29–30, Complete I.3.5.7.1, pp. 112–113.
A bounded ordinary diagonal evaluation on the same universal test for every
precision. The exponent 2(m−1) suffices for the boundedness clause. -/
public theorem evaluation (E : MixedTriple F G H p) (m : ℕ) :
    let L := L(R, m, p)
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ (g : E.test.B →+* C) (k : Bm(R, m) →+* C),
      g.comp E.left = r ∧ g.comp E.middle = r ∧ g.comp E.right = r ∧ k.comp (precMap R m) = r ∧
      ∀ z, ∃ y, (p : C) ^ (2 * (m - 1)) * g z = ι y := by
  intro L C ι r
  let π := Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)
  let u := (algebraMap Am(R, m) L).comp π
  have := noetherian F m p
  have := complete_p p Am(R, m)
  have hn : (u Q(R) - 1) ^ m = 0 := by
    rw [← map_one u, ← map_sub, ← map_pow, RingHom.comp_apply]
    have hπ : π ((Q(R) - 1) ^ m) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.pow_mem_pow
      rw [← map_one (algebraMap S Ah(R)), ← map_sub]
      exact Ideal.mem_span_singleton_self _
    rw [hπ, map_zero]
  obtain ⟨g, hg, hg', hg'', hb⟩ := E.evaluate_nilpotent u hn
  obtain ⟨_, k, _, _, hk, _⟩ := (mixedTest F G p).evaluation m
  exact ⟨g, k, hg, hg', hg'', hk, hb⟩

/-- Paper: ADII Lemma 9.5.1, pp. 29–30. Ordinary diagonal at jet order zero. -/
public def diagonal (E : MixedTriple F G H p) (m : ℕ) : E.test.B →+* C(R, m, p) :=
  (E.evaluation m).choose

/-- The map from the factorial localization into the rational overlap. -/
public def openMap (E : MixedTriple F G H p) (m : ℕ) : Bm(R, m) →+* C(R, m, p) :=
  (E.evaluation m).choose_spec.choose

/-- All three legs and the open comparison restrict to the canonical substitution. -/
public theorem diagonal_spec (E : MixedTriple F G H p) (m : ℕ) :
    (E.diagonal m).comp E.left = r(R, m, p) ∧ (E.diagonal m).comp E.middle = r(R, m, p) ∧
      (E.diagonal m).comp E.right = r(R, m, p) ∧
      (E.openMap m).comp (precMap R m) = r(R, m, p) ∧
      ∀ z, ∃ y, (p : C(R, m, p)) ^ (2 * (m - 1)) * E.diagonal m z = ι(R, m, p) y :=
  (E.evaluation m).choose_spec.choose_spec

private theorem diagonal_nil (E : MixedTriple F G H p) (m : ℕ) :
    (E.diagonal m E.test.q - 1) ^ m = 0 := by
  have hq : E.diagonal m E.test.q = r(R, m, p) Q(R) :=
    (congrArg (E.diagonal m) E.ab.first).symm.trans (RingHom.congr_fun (E.diagonal_spec m).1 _)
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
public theorem diagonal_continuous (E : MixedTriple F G H p) (m n : ℕ) {x : E.test.B}
    (hx : x ∈ Ideal.span {(p : E.test.B), E.test.q - 1} ^ (n + m + 2 * (m - 1))) :
    ∃ y, E.diagonal m x = (p : C(R, m, p)) ^ n * ι(R, m, p) y := by
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast ι(R, m, p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [Nat.add_right_comm] at hx
  obtain ⟨y, hy⟩ := MixedTest.bound_on_power p _ _ (E.diagonal_nil m) (E.diagonal_spec m).2.2.2.2
    (n + 2 * (m - 1)) hx
  refine ⟨y, (hp.pow (2 * (m - 1))).mul_left_cancel ?_⟩
  rw [hy, pow_add, mul_comm ((p : C(R, m, p)) ^ n), mul_assoc]

/-- Paper: ADII Lemma 9.5.1, p. 30. Uniqueness with an arbitrary uniform
denominator bound, including one obtained by a different PD model. -/
public theorem diagonal_unique (E : MixedTriple F G H p) (m : ℕ) (g : E.test.B →+* C(R, m, p))
    (hl : g.comp E.left = r(R, m, p)) (hc : g.comp E.middle = r(R, m, p))
    (hr : g.comp E.right = r(R, m, p))
    {N : ℕ} (hb : ∀ z, ∃ y, (p : C(R, m, p)) ^ N * g z = ι(R, m, p) y) :
    g = E.diagonal m := by
  have := noetherian F m p
  have := complete_p p Am(R, m)
  have hp : IsUnit (p : C(R, m, p)) := by
    rw [← map_natCast ι(R, m, p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨ha, hc', ha', _, h⟩ := E.diagonal_spec m
  have ha := RingHom.congr_fun (ha.trans hl.symm)
  have hmid := RingHom.congr_fun (hc'.trans hc.symm)
  have ha' := RingHom.congr_fun (ha'.trans hr.symm)
  exact (E.bounded_ext hp (by rw [← E.ab.first]; exact ha _) ⟨m, E.diagonal_nil m⟩
    (fun _ => ha _) (fun _ => hmid _) (fun _ => ha' _) h hb).symm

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

/-- Paper: ADII Lemma 9.5.1, p. 30. Reducing h-precision commutes with the
canonical bounded diagonal on the same integral test. The reduction on
the rational overlaps is induced by the reduction on the lattices. -/
public theorem diagonal_truncate (E : MixedTriple F G H p) (hmn : m ≤ n) :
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
  obtain ⟨hl, hc, hr', _, hd⟩ := E.diagonal_spec n
  refine ⟨t, u, ht, hu, E.diagonal_unique m _ ?_ ?_ ?_ (map_bound hu hd)⟩
  · rw [RingHom.comp_assoc, hl, hr]
  · rw [RingHom.comp_assoc, hc, hr]
  · rw [RingHom.comp_assoc, hr', hr]

end Truncation

end MixedTriple
end Masullo.ADII.Scholze
