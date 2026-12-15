module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Coproduct
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! Complete, Part I, Chapter 3.

ADII v1 §9.5, p. 29, Complete I.3.5.7, p. 111.
Use the (p,q−1)-adic completion of P⁰[q] as the joint formal ambient ring.
Give q and the two frames their separate toric Frobenius rules. The mixed
test is the completed q-PD envelope of the extension of (h,I).
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTest
open TauCeti
open scoped TensorProduct

local notation "pc(" p "," B ")" => AdicCompletion (Ideal.span {((p : ℕ) : B)}) B
local notation "P₀(" p "," R ")" => pc(p, R ⊗[ℤ] R)
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}
local notation "D(" p "," P ")" =>
  AdicCompletion (ph(p, Polynomial P, Polynomial.X)) (Polynomial P)

variable {p d e : ℕ} [Fact p.Prime] {R P : Type} [CommRing R] [CommRing P]

/-- The coefficient inclusion in the (p,h)-completed polynomial model. -/
@[expose] public def coeff (p : ℕ) (P : Type) [CommRing P] : P →+* D(p, P) :=
  (algebraMap (Polynomial P) D(p, P)).comp Polynomial.C

/-- The image of q in the completed polynomial model. -/
@[expose] public def formalQ (p : ℕ) (P : Type) [CommRing P] : D(p, P) :=
  algebraMap (Polynomial P) D(p, P) Polynomial.X

section Formal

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

private theorem polynomial_delta [DeltaRing p P] (hp : IsRegular (p : P)) :
    ∃ _ : DeltaRing p (Polynomial P), DeltaRing.IsDeltaMap p (C : P →+* Polynomial P) ∧
      DeltaRing.delta p (X : Polynomial P) = 0 := by
  let σ := DeltaRing.frobenius p P
  let φ := eval₂RingHom (C.comp σ) (X ^ p)
  have hφ : DeltaRing.IsFrobeniusLift p φ := by
    apply DeltaRing.isFrobeniusLift_of_closure_eq_top (s := Set.range C ∪ {X})
    · rw [← algebraMap_eq (R := P), ← Algebra.adjoin_eq_ring_closure, adjoin_X]
      exact Algebra.top_toSubring
    rintro _ (⟨x, rfl⟩ | rfl)
    · rw [show φ (C x) = C (σ x) from eval₂_C _ _]
      simpa only [map_natCast, map_sub, map_pow] using
        map_dvd C ((DeltaRing.isFrobeniusLift_frobenius p P).dvd_sub_pow x)
    · rw [show φ X = X ^ p from eval₂_X _ _, sub_self]
      exact dvd_zero _
  have hr : IsRegular (p : Polynomial P) := by
    rw [← map_natCast (algebraMap P (Polynomial P))]
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro x y hxy
    apply Module.Flat.isSMulRegular_of_isRegular (M := Polynomial P) hp
    beta_reduce
    rwa [Algebra.smul_def, Algebra.smul_def]
  let δ := DeltaRing.ofFrobeniusLift hr φ hφ
  refine ⟨δ, ?_, ?_⟩
  · rw [DeltaRing.isDeltaMap_iff_comp_frobenius hr, DeltaRing.frobenius_ofFrobeniusLift]
    exact RingHom.ext fun x => (show φ (C x) = C (σ x) from eval₂_C _ _).symm
  · apply hr.left
    beta_reduce
    rw [DeltaRing.natCast_mul_delta_ofFrobeniusLift, show φ X = X ^ p from eval₂_X _ _,
      sub_self, mul_zero]

/-- Paper: Complete §I.3.5.7. The δ-structure on coefficients extends to the
joint formal ring with q toric, i.e. Frobenius carrying q to q^p. -/
public theorem formal_delta [DeltaRing p P] (hp : IsRegular (p : P)) :
    ∃ _ : DeltaRing p D(p, P), DeltaRing.IsDeltaMap p (coeff p P) ∧
      DeltaRing.delta p (formalQ p P) = 0 := by
  obtain ⟨δ, hc, hx⟩ := polynomial_delta hp
  have hm : (p : Polynomial P) ∈ ph(p, Polynomial P, X) := Ideal.subset_span (Set.mem_insert _ _)
  let : DeltaRing p D(p, P) := DeltaRing.adicCompletion hm
  have ha : DeltaRing.IsDeltaMap p (algebraMap (Polynomial P) D(p, P)) :=
    ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap hm x).symm⟩
  exact ⟨inferInstance, ha.comp hc, (ha.map_delta X).symm.trans (by rw [hx, map_zero])⟩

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

private theorem sub_one_comap (f : P →+* B) (J : Ideal B) {x : P} {y : B}
    (he : f x = y) (hy : y - 1 ∈ J) : x - 1 ∈ J.comap f := by
  rwa [Ideal.mem_comap, map_sub, map_one, he]

end Formal

/-- Paper: Complete §I.3.5.7. The ideal (h,I) in the joint formal ambient ring,
where I is the kernel of completed multiplication. -/
@[expose] public def formalIdeal (p : ℕ) (R : Type) [CommRing R] : Ideal D(p, P₀(p, R)) :=
  Ideal.span {formalQ p P₀(p, R) - 1} ⊔ (RingHom.ker (multiply p R)).map (coeff p P₀(p, R))

variable {F : ZFrame d R} {G : ZFrame e R}

/-- Paper: ADII §9.5, p. 29, Complete I.3.5.7, p. 111.
The structural map on the full completed ambient ring realizes the universal
property of the mixed q-PD envelope of (h,I) in the category of PD tests. -/
public theorem formal_envelope (E : MixedTest F G p) :
    let P := P₀(p, R)
    ∃ (_ : DeltaRing p P) (_ : DeltaRing p D(p, P)) (j : D(p, P) →+* E.test.B),
      (∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0) ∧
      DeltaRing.IsDeltaMap p (coeff p P) ∧ DeltaRing.delta p (formalQ p P) = 0 ∧
      DeltaRing.IsDeltaMap p j ∧ j (formalQ p P) = E.test.q ∧ j.comp (coeff p P) = E.ambient ∧
      formalIdeal p R ≤ E.test.J.comap j ∧
      ∀ (T : PDTest p) (u : D(p, P) →+* T.B), DeltaRing.IsDeltaMap p u →
        u (formalQ p P) = T.q → formalIdeal p R ≤ T.J.comap u →
        ∃! f : E.test.B →+* T.B, DeltaRing.IsDeltaMap p f ∧ E.test.J ≤ T.J.comap f ∧
          f.comp j = u := by
  intro P
  obtain ⟨δ, hF, hG, ha⟩ := E.ambient_delta
  obtain ⟨δ', hc, hx⟩ := formal_delta (joint_regular F p)
  obtain ⟨j, hj, hq, he⟩ := formal_map hc hx E.test E.ambient ha
  refine ⟨δ, δ', j, hF, hG, hc, hx, hj, hq, he, ?_, ?_⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · exact sub_one_comap j _ hq E.test.base
    · rw [Ideal.comap_comap, he]
      exact E.diagonal_le
  intro T u hu huq hI
  have hker : RingHom.ker (multiply p R) ≤ T.J.comap (u.comp (coeff p P)) := by
    rw [← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap]
    exact le_sup_right.trans hI
  obtain ⟨f, ⟨hf, hJ, hfq, hfa⟩, huniq⟩ :=
    E.universal_ambient hF hG T _ (hu.comp hc) hker
  refine ⟨f, ⟨hf, hJ, ?_⟩, ?_⟩
  · have := T.complete
    refine formal_ext (ph(p, T.B, T.q)) (Ideal.subset_span (Set.mem_insert _ _)) ?_ ?_ ?_
    · rw [RingHom.comp_apply, hq, hfq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [RingHom.comp_apply, hq, hfq, huq]
    · rw [RingHom.comp_assoc, he, hfa]
  · rintro g ⟨hg, hJg, hgj⟩
    apply huniq
    refine ⟨hg, hJg, ?_, ?_⟩
    · rw [← hq, ← RingHom.comp_apply, hgj, huq]
    · rw [← he, ← RingHom.comp_assoc, hgj]

end Masullo.ADII.Scholze.MixedTest
