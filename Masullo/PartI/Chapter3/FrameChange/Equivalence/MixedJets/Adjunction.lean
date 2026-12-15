module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Fractions
public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
public import TauCeti.RingTheory.DeltaRing.Quotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Comparing the two ordinary evaluations on completed q-adjunctions

ADII v1, Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, pp. 112–113.
Work with the explicit equations adjoining toric q and the fractions for I.
After δ-stabilization, complete at (p,q-1). This comparison concerns the
equations themselves and requires no identification with a site coproduct.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedJets.Adjunction

open Crystalline TauCeti TauCeti.QCrys TauCeti.DeltaRing

local notation "pI(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "padic(" p "," R ")" => AdicCompletion (pI(p, R)) R

variable {P : Type} [CommRing P] {p : ℕ} [Fact p.Prime] [DeltaRing p P]

local notation "free(" p "," P "," I ")" => FreeDeltaAlgebra p P (Option ↥I)

/-- The initial equations `δq = 0` and `[p]_q Z_f = φ(f)` for all `f ∈ I`.
The base fraction for `q-1` already equals `q-1`. -/
public def relations (p : ℕ) [Fact p.Prime] [DeltaRing p P] (I : Ideal P) :
    Ideal (free(p, P, I)) :=
  let F := free(p, P, I)
  let X := (FreeDeltaAlgebra.X : Option I → ℕ → F)
  Ideal.span (insert (X none 1) (Set.range fun z : I =>
    qInteger (X none 0) p * X (some z) 0 - algebraMap P F (frobenius p P z)))

local notation "rel(" p "," I ")" => deltaStabilization p (relations p I)
local notation "alg(" p "," P "," I ")" => free(p, P, I) ⧸ rel(p, I)

/-- The parameter `q-1` on the algebraic adjunction. -/
public def parameter (p : ℕ) [Fact p.Prime] [DeltaRing p P] (I : Ideal P) : alg(p, P, I) :=
  Ideal.Quotient.mk (rel(p, I)) (FreeDeltaAlgebra.X none 0) - 1

local notation "mixed(" p "," I ")" => Ideal.span {(p : alg(p, _, I)), parameter p I}
local notation "comp(" p "," P "," I ")" => AdicCompletion (mixed(p, I)) (alg(p, P, I))

section Lift

variable {T : Type} [CommRing T]

private theorem algebraic_lift (I : Ideal P) [DeltaRing p T]
    (a : P →+* T) (ha : IsDeltaMap p a) (q : T) (hq : delta p q = 0)
    (hd : I.map a ≤ frobeniusPreimageIdeal p q) :
    ∃ l : alg(p, P, I) →+* T, l.comp (algebraMap P _) = a ∧ l (parameter p I) = q - 1 := by
  let F := free(p, P, I)
  let : Algebra P T := a.toAlgebra
  have hf (z : I) : qInteger q p ∣ a (frobenius p P z) := by
    rw [ha.map_frobenius]
    exact mem_frobeniusPreimageIdeal.mp (hd (Ideal.mem_map_of_mem a z.property))
  choose u hu using hf
  let t : Option I → T := fun s => Option.elim s q u
  let b := FreeDeltaAlgebra.lift p P (Option I) ha t
  have h0 (x : Option I) : b.val (FreeDeltaAlgebra.X x 0) = t x :=
    FreeDeltaAlgebra.lift_apply_X ha t x 0
  have hq' : b.val (FreeDeltaAlgebra.X none 0) = q := h0 none
  have hrel : relations p I ≤ RingHom.ker b.val.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨z, rfl⟩)
    · exact RingHom.mem_ker.mpr ((FreeDeltaAlgebra.lift_apply_X ha t none 1).trans hq)
    · apply RingHom.mem_ker.mpr
      change b.val (_ - _) = 0
      rw [map_sub, map_mul, map_qInteger, hq', h0, b.val.commutes]
      exact sub_eq_zero.mpr (hu z).symm
  have hker : rel(p, I) ≤ RingHom.ker b.val.toRingHom :=
    ClosureOperator.closure_min (c := deltaStabilization p) hrel
      (isClosed_deltaStabilization_iff.mpr b.property.delta_mem_ker)
  let l := Ideal.Quotient.lift _ b.val.toRingHom hker
  have he (x : F) : l (Ideal.Quotient.mk (rel(p, I)) x) = b.val x :=
    Ideal.Quotient.lift_mk _ b.val.toRingHom hker
  refine ⟨l, RingHom.ext fun x => ?_, ?_⟩
  · exact (he (algebraMap P F x)).trans (b.val.commutes x)
  · rw [parameter, map_sub, map_one, he, hq']

/-- Extend a δ-substitution admitting the fractions to the entire mixed
completion, including the case of a nilpotent unscaled parameter. -/
public theorem lift (I : Ideal P) [DeltaRing p T] [IsAdicComplete (pI(p, T)) T]
    (a : P →+* T) (ha : IsDeltaMap p a) (q : T) (hq : delta p q = 0)
    (hd : I.map a ≤ frobeniusPreimageIdeal p q)
    (hv : (p : T) ∣ q - 1 ∨ IsNilpotent (q - 1)) :
    let i := algebraMap (alg(p, P, I)) (comp(p, P, I))
    ∃ g : comp(p, P, I) →+* T, (g.comp i).comp (algebraMap P _) = a ∧
      g (i (parameter p I)) = q - 1 := by
  intro i
  obtain ⟨l, hl, hlv⟩ := algebraic_lift I a ha q hq hd
  let J := pI(p, T) ⊔ Ideal.span {q - 1}
  have : IsAdicComplete J T := by
    rcases hv with hv | ⟨m, hm⟩
    · exact IsAdicComplete.sup_span_singleton_of_pow_mem
        (k := 1) (by rw [pow_one, Ideal.mem_span_singleton]; exact hv)
    · exact IsAdicComplete.sup_span_singleton_of_pow_mem
        (k := m) (by rw [hm]; exact Ideal.zero_mem _)
  have hmap : (mixed(p, I)).map l ≤ J := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, hlv,
      Ideal.span_insert]
  let g := AdicCompletion.liftOfComplete l hmap
  have hg : g.comp i = l := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap l hmap)
  exact ⟨g, by rw [hg, hl], (RingHom.congr_fun hg _).trans hlv⟩

end Lift

section Uniqueness

variable {C : Type} [CommRing C]

private theorem iterates {Q : Type} [CommRing Q] [DeltaRing p Q]
    (a : P →+* Q) (ha : IsDeltaMap p a) (I : Ideal P)
    (X : Option I → ℕ → Q) (hX : ∀ z n, delta p (X z n) = X z (n + 1))
    (hq : delta p (X none 0) = 0)
    (hz : ∀ z : I, qInteger (X none 0) p * X (some z) 0 = a (frobenius p P z))
    (hp : IsUnit (p : C)) (z : Option I) (n : ℕ)
    (g k : Q →+* C) (he : g.comp a = k.comp a) (ht : g (X none 0) = k (X none 0))
    (hn : IsNilpotent (g (X none 0) - 1)) : g (X z n) = k (X z n) := by
  induction n generalizing g k with
  | zero =>
    cases z with
    | none => exact ht
    | some z =>
      apply (qInteger_unit_of_nilpotent hp hn).mul_left_cancel
      rw [← map_qInteger, ← map_mul, hz, map_qInteger, ht, ← map_qInteger, ← map_mul, hz]
      exact RingHom.congr_fun he _
  | succ n ih =>
    let F := frobenius p Q
    have hF : F (X none 0) = X none 0 ^ p := frobenius_apply_of_delta_eq_zero hq
    have he' : (g.comp F).comp a = (k.comp F).comp a := by
      apply RingHom.ext
      intro x
      change g (frobenius p Q (a x)) = k (frobenius p Q (a x))
      rw [← ha.map_frobenius, ← RingHom.comp_apply, he]
      rfl
    have ht' : g (F (X none 0)) = k (F (X none 0)) := by rw [hF, map_pow, map_pow, ht]
    have hn' : IsNilpotent (g (F (X none 0)) - 1) := by
      rw [hF, map_pow]
      obtain ⟨b, hb⟩ := sub_one_dvd_pow_sub_one (g (X none 0)) p
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, by rw [hb, mul_pow, hm, zero_mul]⟩
    have eqF : g (F (X z n)) = k (F (X z n)) := ih (g.comp F) (k.comp F) he' ht' hn'
    have ed (l : Q →+* C) (x : Q) : (p : C) * l (delta p x) = l (F x) - l x ^ p := by
      rw [← map_natCast l, ← map_mul, ← frobenius_sub_pow, map_sub, map_pow]
    apply hp.mul_left_cancel
    rw [← hX, ed, ed, eqF, ih g k he ht hn]

private theorem algebraic_ext (hp : IsUnit (p : C)) (I : Ideal P)
    (g k : alg(p, P, I) →+* C) (he : g.comp (algebraMap P _) = k.comp (algebraMap P _))
    (ht : g (parameter p I) = k (parameter p I)) (hn : IsNilpotent (g (parameter p I))) :
    g = k := by
  let F := free(p, P, I)
  let Q := alg(p, P, I)
  let π := Ideal.Quotient.mk (rel(p, I))
  let a := π.comp (algebraMap P F)
  let X (z : Option I) (n : ℕ) := π (FreeDeltaAlgebra.X z n)
  have ha : IsDeltaMap p a := (isDeltaMap_mk_deltaStabilization _).comp
    FreeDeltaAlgebra.isDeltaMap_algebraMap
  have hX (z : Option I) (n : ℕ) : delta p (X z n) = X z (n + 1) := by
    dsimp [X, π]
    rw [delta_mk_deltaStabilization, FreeDeltaAlgebra.delta_X]
  have hq : delta p (X none 0) = 0 := by
    rw [hX]
    exact mk_deltaStabilization_eq_zero (Ideal.subset_span (Set.mem_insert _ _))
  have hz (z : I) : qInteger (X none 0) p * X (some z) 0 = a (frobenius p P z) := by
    apply sub_eq_zero.mp
    dsimp [X, a]
    rw [← map_qInteger, ← map_mul, ← map_sub]
    exact mk_deltaStabilization_eq_zero (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨z, rfl⟩))
  rw [parameter, map_sub, map_one, map_sub, map_one, sub_left_inj] at ht
  rw [parameter, map_sub, map_one] at hn
  let : Algebra P C := (g.comp a).toAlgebra
  let u : F →ₐ[P] C := { g.comp π with commutes' := fun _ => rfl }
  let v : F →ₐ[P] C := { k.comp π with commutes' := fun x => RingHom.congr_fun he.symm x }
  have huv : u = v := FreeDeltaAlgebra.algHom_ext fun z n =>
    iterates a ha I X hX hq hz hp z n g k he ht hn
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun x => DFunLike.congr_fun huv x

/-- A bounded rational jet on the completion is determined by its values
on the coefficients and on the nilpotent parameter. This also accounts for
every iterated δ-generator of each fraction. -/
public theorem ext {L : Type} [CommRing L] [Algebra L C] [IsNoetherianRing L]
    [IsAdicComplete (pI(p, L)) L] (hp : IsUnit (p : C)) (I : Ideal P)
    (g k : comp(p, P, I) →+* C)
    (hg : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (hk : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * k z = algebraMap L C y) :
    let i := algebraMap (alg(p, P, I)) (comp(p, P, I))
    (g.comp i).comp (algebraMap P _) = (k.comp i).comp (algebraMap P _) →
      g (i (parameter p I)) = k (i (parameter p I)) →
      IsNilpotent (g (i (parameter p I))) → g = k := by
  rintro i he ht ⟨m, hm⟩
  exact mixed_completion_ext _ g k hg hk hm
    (algebraic_ext hp I (g.comp i) (k.comp i) he ht ⟨m, hm⟩)

end Uniqueness

end Masullo.ADII.Scholze.MixedJets.Adjunction
