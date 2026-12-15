module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal
import TauCeti.RingTheory.AdicCompletion.Finite
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Complete, Part I, Chapter 3.

ADII Lemma 9.5.1 at jet order zero. For a bound sufficient for
`MixedTransport`, enlarge L to the finite subalgebra L[h/p²] inside
L[1/p]. Now h/p belongs to p times this enlarged lattice, so the
rescaled test applies. Since h^m = 0 we need at most p^(2(m-1)). -/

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
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))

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

variable {F : ZFrame d R} {G : ZFrame e R}

/-- Evaluate at a nilpotent h in any complete Noetherian lattice. The bound
depends only on the nilpotence exponent and also works when p = 2. -/
public theorem evaluate_nilpotent (E : MixedTest F G p) {L : Type} [CommRing L]
    [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L] (r : Ah(R) →+* L) {m : ℕ}
    (hm : (r Q(R) - 1) ^ m = 0) :
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    ∃ g : E.test.B →+* C, g.comp E.left = ι.comp r ∧ g.comp E.right = ι.comp r ∧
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
  obtain ⟨f, hf, hf'⟩ := E.evaluate_rescaled (adjoin_regular L p hp u) b t he
  refine ⟨B.val.toRingHom.comp f, ?_, ?_, fun z => adjoin_bound p _ u hu hn _ (f z).property⟩
  · rw [RingHom.comp_assoc, hf]
    rfl
  · rw [RingHom.comp_assoc, hf']
    rfl


/-- The precision lattice is Noetherian by the étale chart and completion. -/
public theorem noetherian (F : ZFrame d R) (m p : ℕ) : IsNoetherianRing L(R, m, p) := by
  let A := S ⊗[ℤ] R
  have hA : IsNoetherianRing A := by
    let P := MvPolynomial (Fin d) S
    let : Algebra P A := F.lift.g.toRingHom.toAlgebra
    have : Algebra.Etale P A := F.lift.etale
    exact Algebra.FiniteType.isNoetherianRing P A
  have hAh : IsNoetherianRing Ah(R) :=
    (completion_noetherian A (hIdeal(A)) inferInstance (Submodule.fg_span_singleton _)).1
  exact (completion_noetherian Am(R, m) (pI(p, Am(R, m))) inferInstance
    (Submodule.fg_span_singleton _)).1

/-- Paper: ADII Lemma 9.5.1, pp. 29–30, Complete I.3.5.7.1, pp. 112–113.
A bounded ordinary diagonal evaluation on the same universal test for every
precision. The exponent 2(m−1) suffices for the boundedness clause. -/
public theorem evaluation (E : MixedTest F G p) (m : ℕ) :
    let L := L(R, m, p)
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ (g : E.test.B →+* C) (k : Bm(R, m) →+* C),
      g.comp E.left = r ∧ g.comp E.right = r ∧ k.comp (precMap R m) = r ∧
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
  obtain ⟨g, hg, hg', hb⟩ := E.evaluate_nilpotent u hn
  obtain ⟨_, _, _, _, k, _, hk, _⟩ := exists_self_diagonal_test F p m
  exact ⟨g, k, hg, hg', hk, hb⟩

end MixedTest
end Masullo.ADII.Scholze
