module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Ambient
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Envelope
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! ADII v1 §9.5, p. 29, Complete §I.3.5.7, pp. 111–112.
The actual completed envelope of (h, ker multiplication) is the coproduct
of the three distinct lifts. The formal ambient ring is the (p,h)-completion
of P⁰[q], as in the pair construction.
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

namespace MixedTriple

open MixedTest (formalQ coeff)

/-- Paper: ADII §9.5, p. 29. The mixed ideal in the triple formal ambient ring. -/
@[expose] public def formalIdeal (p : ℕ) (R : Type) [CommRing R] : Ideal D(p, P₃(p, R)) :=
  Ideal.span {formalQ p P₃(p, R) - 1} ⊔ (RingHom.ker (multiply p R)).map (coeff p P₃(p, R))

/-- The coefficient map of three endpoints. -/
public def onConstants (T : PDTest p) (a b c : Ah(R) →+* T.B) : P₃(p, R) →+* T.B :=
  have := MixedTest.test_complete_p T
  join p (a.comp (constIncl R)) (b.comp (constIncl R)) (c.comp (constIncl R))

/-- Restriction to each copy of R. -/
public theorem onConstants_spec (T : PDTest p) (a b c : Ah(R) →+* T.B) (x : R) :
    onConstants T a b c (first p R x) = a (constIncl R x) ∧
    onConstants T a b c (second p R x) = b (constIncl R x) ∧
    onConstants T a b c (third p R x) = c (constIncl R x) := by
  have := MixedTest.test_complete_p T
  exact ⟨join_first p _ _ _ x, join_second p _ _ _ x, join_third p _ _ _ x⟩

end MixedTriple

open MixedTest (formalQ coeff)
open MixedTriple

/-- Paper: ADII §9.5, pp. 29–30, Complete §I.3.5.7, pp. 111–112.
Three lifts on one integral test, together with its presentation as the
completed q-PD envelope. The frame dimensions are independent. -/
public structure MixedTriple (F : ZFrame d R) (G : ZFrame e R) (H : ZFrame k R)
    (p : ℕ) [Fact p.Prime] where
  /-- The common completed q-PD test. -/
  test : PDTest p
  /-- The a endpoint. -/
  left : Ah(R) →+* test.B
  /-- The b endpoint. -/
  middle : Ah(R) →+* test.B
  /-- The c endpoint. -/
  right : Ah(R) →+* test.B
  /-- The first two endpoints are compatible. -/
  ab : Endpoints test F G left middle
  /-- The last two endpoints are compatible. -/
  bc : Endpoints test G H middle right
  /-- The δ-structures on coefficients and on the formal ambient ring,
  with the universal property over the full mixed ideal. -/
  formal_envelope :
    let P := P₃(p, R)
    ∃ (_ : DeltaRing p P) (_ : DeltaRing p D(p, P)) (j : D(p, P) →+* test.B),
      (∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (third p R (H.x (MvPolynomial.X i))) = 0) ∧
      DeltaRing.IsDeltaMap p (coeff p P) ∧ DeltaRing.delta p (formalQ p P) = 0 ∧
      PDTest.IsEnvelope p (formalQ p P) (formalIdeal p R) test j ∧
      j.comp (coeff p P) = onConstants test left middle right ∧
      ∀ (T : PDTest p) (a b c : Ah(R) →+* T.B), Endpoints T F G a b →
        Endpoints T G H b c → DeltaRing.IsDeltaMap p (onConstants T a b c)

namespace MixedTriple

/-- The outer endpoints agree by transitivity modulo the closed ideal. -/
public theorem ac (E : MixedTriple F G H p) : Endpoints E.test F H E.left E.right := by
  refine ⟨E.ab.first, E.bc.second, fun x => ?_, E.ab.x, E.bc.y⟩
  simpa only [sub_add_sub_cancel] using E.test.J.add_mem (E.ab.agree x) (E.bc.agree x)

section Constants

local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X

private theorem lift_eq {T : PDTest p} {a b : Ah(R) →+* T.B}
    (ha : a Q(R) = T.q) (hb : b Q(R) = T.q)
    (he : ∀ x, a (constIncl R x) = b (constIncl R x)) : a = b := by
  have := T.complete
  refine MixedTest.lift_ext (ph(p, T.B, T.q)) ?_ (ha.trans hb.symm) he
  rw [ha]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Construct endpoints from the three ordinary coefficient maps. In
particular the two appearances of the middle endpoint coincide. -/
public theorem endpoints_of_constants (T : PDTest p) (F : ZFrame d R) (G : ZFrame e R)
    (H : ZFrame k R) (u v w : R →+* T.B) (huv : ∀ x, u x - v x ∈ T.J)
    (hvw : ∀ x, v x - w x ∈ T.J)
    (hu : ∀ i, DeltaRing.delta p (u (F.x (MvPolynomial.X i))) = 0)
    (hv : ∀ i, DeltaRing.delta p (v (G.x (MvPolynomial.X i))) = 0)
    (hw : ∀ i, DeltaRing.delta p (w (H.x (MvPolynomial.X i))) = 0) :
    ∃ a b c : Ah(R) →+* T.B, Endpoints T F G a b ∧ Endpoints T G H b c ∧
      (∀ x, a (constIncl R x) = u x) ∧ (∀ x, b (constIncl R x) = v x) ∧
      (∀ x, c (constIncl R x) = w x) := by
  obtain ⟨a, b, ab, ha, hb⟩ := MixedTest.endpoints_of_constants T F G u v huv hu hv
  obtain ⟨b', c, bc, hb', hc⟩ := MixedTest.endpoints_of_constants T G H v w hvw hv hw
  have he := lift_eq (T := T) ab.second bc.first (fun x => (hb x).trans (hb' x).symm)
  subst b'
  exact ⟨a, b, c, ab, bc, ha, hb, hc⟩

private theorem exists_mixed (F : ZFrame d R) (G : ZFrame e R) (H : ZFrame k R)
    (p : ℕ) [Fact p.Prime] : Nonempty (MixedTriple F G H p) := by
  let P := P₃(p, R)
  obtain ⟨δ, hF, hG, hH, hd⟩ := joint_delta F G H p
  obtain ⟨δ', hc, hx⟩ := MixedTest.formal_delta (joint_regular F p)
  obtain ⟨T, j, hj⟩ := PDTest.IsEnvelope.exists_envelope p (formalQ p P) (formalIdeal p R)
  let i := j.comp (coeff p P)
  have hi : DeltaRing.IsDeltaMap p i := hj.delta.comp hc
  have hI : RingHom.ker (multiply p R) ≤ T.J.comap i := by
    rw [show i = j.comp (coeff p P) from rfl, ← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap]
    exact le_sup_right.trans hj.ideal
  have hab (x : R) : i (first p R x) - i (second p R x) ∈ T.J := by
    rw [← map_sub]
    apply hI
    rw [RingHom.mem_ker, map_sub, (multiply_spec p x).1, (multiply_spec p x).2.1, sub_self]
  have hbc (x : R) : i (second p R x) - i (third p R x) ∈ T.J := by
    rw [← map_sub]
    apply hI
    rw [RingHom.mem_ker, map_sub, (multiply_spec p x).2.1, (multiply_spec p x).2.2, sub_self]
  obtain ⟨a, b, c, ab, bc, ha, hb, hr⟩ := endpoints_of_constants T F G H
    (i.comp (first p R)) (i.comp (second p R)) (i.comp (third p R)) hab hbc
    (fun _ => (hi.map_delta _).symm.trans (by rw [hF, map_zero]))
    (fun _ => (hi.map_delta _).symm.trans (by rw [hG, map_zero]))
    (fun _ => (hi.map_delta _).symm.trans (by rw [hH, map_zero]))
  refine ⟨⟨T, a, b, c, ab, bc, δ, δ', j, hF, hG, hH, hc, hx, hj, ?_, hd⟩⟩
  have := MixedTest.test_complete_p T
  exact joint_ext p (fun x => ((onConstants_spec T a b c x).1.trans (ha x)).symm)
    (fun x => ((onConstants_spec T a b c x).2.1.trans (hb x)).symm)
    (fun x => ((onConstants_spec T a b c x).2.2.trans (hr x)).symm)

end Constants

end MixedTriple

/-- Paper: ADII §9.5, p. 29, Complete §I.3.5.7, p. 112. The mixed triple
coproduct at an arbitrary prime, including two. -/
public def mixedTriple (F : ZFrame d R) (G : ZFrame e R) (H : ZFrame k R) (p : ℕ)
    [Fact p.Prime] : MixedTriple F G H p := Classical.choice (MixedTriple.exists_mixed F G H p)

namespace MixedTriple


section Formal
variable {P : Type} [CommRing P]
open Polynomial

variable {B : Type} [CommRing B]

private theorem formal_ext (I : Ideal B) [IsHausdorff I B] {f g : D(p, P) →+* B}
    (hp : (p : B) ∈ I) (hh : f (formalQ p P) - 1 ∈ I)
    (hq : f (formalQ p P) = g (formalQ p P)) (hc : f.comp (coeff p P) = g.comp (coeff p P)) :
    f = g := by
  have hmap (u : D(p, P) →+* B) (hu : u (formalQ p P) - 1 ∈ I) :
      (ph(p, Polynomial P, X)).map (algebraMap (Polynomial P) D(p, P)) ≤ I.comap u := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton, map_natCast, map_sub, map_one, Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr hu)
  refine AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
    (hmap f hh) (hmap g (hq ▸ hh)) (Polynomial.ringHom_ext ?_ hq)
  exact RingHom.congr_fun hc

private theorem formal_map [DeltaRing p P] [DeltaRing p D(p, P)]
    (hc : DeltaRing.IsDeltaMap p (coeff p P)) (hx : DeltaRing.delta p (formalQ p P) = 0)
    (T : PDTest p) (a : P →+* T.B) (ha : DeltaRing.IsDeltaMap p a) :
    ∃ f : D(p, P) →+* T.B, DeltaRing.IsDeltaMap p f ∧
      f (formalQ p P) = T.q ∧ f.comp (coeff p P) = a := by
  let I := ph(p, T.B, T.q)
  let u := eval₂RingHom a T.q
  have hm : (ph(p, Polynomial P, X)).map u ≤ I := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, map_sub, map_one,
      show u X = T.q from eval₂_X _ _]
  have := T.complete
  let f := AdicCompletion.liftOfComplete u hm
  have hq : f (formalQ p P) = T.q :=
    (AdicCompletion.liftOfComplete_algebraMap u hm X).trans (eval₂_X _ _)
  have he : f.comp (coeff p P) = a := RingHom.ext fun x =>
    (AdicCompletion.liftOfComplete_algebraMap u hm (C x)).trans (eval₂_C _ _)
  refine ⟨f, ?_, hq, he⟩
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius T.preg]
  refine formal_ext I (Ideal.subset_span (Set.mem_insert _ _)) ?_ ?_ ?_
  · rw [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero hx, map_pow, hq,
      ← QCrys.qInteger_mul_sub_one]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [RingHom.comp_apply, RingHom.comp_apply, hq,
      DeltaRing.frobenius_apply_of_delta_eq_zero hx, map_pow, hq,
      DeltaRing.frobenius_apply_of_delta_eq_zero T.toric]
  · rw [RingHom.comp_assoc, ← hc.comp_frobenius, ← RingHom.comp_assoc, he,
      RingHom.comp_assoc, he, ha.comp_frobenius]

end Formal

private theorem quotient_separated (T : PDTest p) :
    IsHausdorff (pI(p, T.B ⧸ T.J)) (T.B ⧸ T.J) := by
  constructor
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, ← T.closed]
  apply (Submodule.mem_iInf _).mpr
  intro n
  obtain ⟨y, hy⟩ := hx n
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_natCast (Ideal.Quotient.mk T.J), ← map_pow, ← map_mul, Ideal.Quotient.eq] at hy
  exact Submodule.mem_sup.mpr ⟨_, hy, _,
    Ideal.mul_mem_right b _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n),
    sub_add_cancel _ _⟩

/-- Agreement on the endpoints sends the entire completed diagonal ideal
to the test ideal. -/
public theorem diagonal_le {T : PDTest p} {a b c : Ah(R) →+* T.B}
    (ab : Endpoints T F G a b) (bc : Endpoints T G H b c) :
    RingHom.ker (multiply p R) ≤ T.J.comap (onConstants T a b c) := by
  have := MixedTest.test_complete_p T
  have := quotient_separated T
  let l := b.comp (constIncl R)
  have hm : (pI(p, R)).map l ≤ pI(p, T.B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let f := AdicCompletion.liftOfComplete l hm
  let π := Ideal.Quotient.mk T.J
  have hf (x : R) : f (algebraMap R pc(p, R) x) = b (constIncl R x) :=
    AdicCompletion.liftOfComplete_algebraMap _ _ _
  have he : π.comp (onConstants T a b c) = (π.comp f).comp (multiply p R) := by
    apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, (onConstants_spec T a b c x).1, RingHom.comp_apply,
        (multiply_spec p x).1, RingHom.comp_apply, hf]
      exact Ideal.Quotient.eq.mpr (ab.agree _)
    · intro x
      rw [RingHom.comp_apply, (onConstants_spec T a b c x).2.1, RingHom.comp_apply,
        (multiply_spec p x).2.1, RingHom.comp_apply, hf]
    · intro x
      rw [RingHom.comp_apply, (onConstants_spec T a b c x).2.2, RingHom.comp_apply,
        (multiply_spec p x).2.2, RingHom.comp_apply, hf]
      exact (Ideal.Quotient.eq.mpr (bc.agree _)).symm
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.congr_fun he x).trans (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

private theorem constants_ext {U T : PDTest p} {a b c : Ah(R) →+* T.B}
    {l m r : Ah(R) →+* U.B} (ab : Endpoints T F G a b) (bc : Endpoints T G H b c)
    (lm : Endpoints U F G l m) (mr : Endpoints U G H m r) (f : T.B →+* U.B)
    (hq : f T.q = U.q) :
    f.comp (onConstants T a b c) = onConstants U l m r ↔
      f.comp a = l ∧ f.comp b = m ∧ f.comp c = r := by
  have := MixedTest.test_complete_p U
  have he := onConstants_spec T a b c
  have he' := onConstants_spec U l m r
  constructor
  · intro h
    refine ⟨lift_eq (T := U) ((congrArg f ab.first).trans hq) lm.first ?_,
      lift_eq (T := U) ((congrArg f ab.second).trans hq) lm.second ?_,
      lift_eq (T := U) ((congrArg f bc.second).trans hq) mr.second ?_⟩
    · intro x
      rw [RingHom.comp_apply, ← (he x).1, ← RingHom.comp_apply, h, (he' x).1]
    · intro x
      rw [RingHom.comp_apply, ← (he x).2.1, ← RingHom.comp_apply, h, (he' x).2.1]
    · intro x
      rw [RingHom.comp_apply, ← (he x).2.2, ← RingHom.comp_apply, h, (he' x).2.2]
  rintro ⟨rfl, rfl, rfl⟩
  apply joint_ext p
  · intro x
    rw [RingHom.comp_apply, (he x).1, (he' x).1, RingHom.comp_apply]
  · intro x
    rw [RingHom.comp_apply, (he x).2.1, (he' x).2.1, RingHom.comp_apply]
  · intro x
    rw [RingHom.comp_apply, (he x).2.2, (he' x).2.2, RingHom.comp_apply]

/-- Paper: ADII §9.5, p. 29, Complete §I.3.5.7, pp. 111–112.
The completed envelope represents compatible triples of toric endpoints. -/
public theorem universal (E : MixedTriple F G H p) (U : PDTest p)
    (a b c : Ah(R) →+* U.B) (ab : Endpoints U F G a b) (bc : Endpoints U G H b c) :
    ∃! f : E.test.B →+* U.B, DeltaRing.IsDeltaMap p f ∧ E.test.J ≤ U.J.comap f ∧
      f.comp E.left = a ∧ f.comp E.middle = b ∧ f.comp E.right = c := by
  let P := P₃(p, R)
  obtain ⟨δ, δ', j, _, _, _, hd, hx, hj, he, hu⟩ := E.formal_envelope
  obtain ⟨u, hδ, hq, hi⟩ := formal_map hd hx U _ (hu U a b c ab bc)
  have hI : formalIdeal p R ≤ U.J.comap u := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · rw [Ideal.mem_comap, map_sub, map_one, hq]
      exact U.base
    · rw [Ideal.comap_comap, hi]
      exact diagonal_le ab bc
  obtain ⟨f, ⟨hf, hJ, hfu⟩, huniq⟩ := hj.universal U u hδ hq hI
  have hfq : f E.test.q = U.q := by rw [← hj.parameter, ← RingHom.comp_apply, hfu, hq]
  refine ⟨f, ⟨hf, hJ, (constants_ext E.ab E.bc ab bc f hfq).mp ?_⟩, ?_⟩
  · rw [← he, ← RingHom.comp_assoc, hfu, hi]
  rintro g ⟨hg, hgj, ha, hb, hc⟩
  have hgq := (congrArg g E.ab.first).symm.trans ((RingHom.congr_fun ha _).trans ab.first)
  apply huniq
  have := U.complete
  refine ⟨hg, hgj, formal_ext (ph(p, U.B, U.q)) (Ideal.subset_span (Set.mem_insert _ _))
    ?_ ?_ ?_⟩
  · rw [RingHom.comp_apply, hj.parameter, hgq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [RingHom.comp_apply, hj.parameter, hgq, hq]
  · rw [RingHom.comp_assoc, he, hi]
    exact (constants_ext E.ab E.bc ab bc g hgq).mpr ⟨ha, hb, hc⟩

end MixedTriple
end Masullo.ADII.Scholze
