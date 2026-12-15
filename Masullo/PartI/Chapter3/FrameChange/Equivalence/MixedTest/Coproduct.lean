module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete, Part I, Chapter 3.

ADII v1 §9.5, p. 29, Complete I.3.5.7, p. 111. Universal property
in terms of P⁰ and the kernel of multiplication. The q variable is
recorded separately, as in `PDTest`. -/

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

variable {F : ZFrame d R} {G : ZFrame e R}

/-- Paper: Complete §I.3.5.7. The map P⁰ → Rₚ multiplying the two factors. -/
public def multiply (p : ℕ) (R : Type) [CommRing R] : P₀(p, R) →+* pc(p, R) :=
  have := complete_p p R
  join p (algebraMap R _) (algebraMap R _)

/-- The joint coefficient map P⁰ → E. Its image together with q determines
the map on P⁰⟦h⟧ by adic completeness. -/
public def ambient (E : MixedTest F G p) : P₀(p, R) →+* E.test.B :=
  have := test_complete_p E.test
  join p (E.left.comp (constIncl R)) (E.right.comp (constIncl R))

/-- The first factor is the first endpoint on constants. -/
public theorem ambient_first (E : MixedTest F G p) (x : R) :
    E.ambient (first p R x) = E.left (constIncl R x) := by
  have := test_complete_p E.test
  exact join_first p (E.left.comp (constIncl R)) (E.right.comp (constIncl R)) x

/-- The second factor is the second endpoint on constants. -/
public theorem ambient_second (E : MixedTest F G p) (x : R) :
    E.ambient (second p R x) = E.right (constIncl R x) := by
  have := test_complete_p E.test
  exact join_second p (E.left.comp (constIncl R)) (E.right.comp (constIncl R)) x

/-- Toric δ-structure on the two factors, and δ-linearity of the structure map. -/
public theorem ambient_delta (E : MixedTest F G p) :
    ∃ _ : DeltaRing p P₀(p, R),
      (∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0) ∧
      DeltaRing.IsDeltaMap p E.ambient := by
  obtain ⟨δ, hf, hg⟩ := joint_delta F G p
  exact ⟨δ, hf, hg, joint_isDeltaMap F G hf hg E.endpoints⟩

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

/-- Multiplication takes the first factor to its ordinary completion map. -/
public theorem multiply_first (p : ℕ) (x : R) :
    multiply p R (first p R x) = algebraMap R pc(p, R) x := by
  have := complete_p p R
  exact join_first p (algebraMap R _) (algebraMap R _) x

/-- Multiplication takes the second factor to its ordinary completion map. -/
public theorem multiply_second (p : ℕ) (x : R) :
    multiply p R (second p R x) = algebraMap R pc(p, R) x := by
  have := complete_p p R
  exact join_second p (algebraMap R _) (algebraMap R _) x

/-- The full completed diagonal ideal goes into the closed q-PD ideal. -/
public theorem diagonal_le (E : MixedTest F G p) :
    RingHom.ker (multiply p R) ≤ E.test.J.comap E.ambient := by
  have := test_complete_p E.test
  have := quotient_separated E.test
  let l := E.left.comp (constIncl R)
  have hm : (pI(p, R)).map l ≤ pI(p, E.test.B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let f := AdicCompletion.liftOfComplete l hm
  let π := Ideal.Quotient.mk E.test.J
  have he : π.comp E.ambient = (π.comp f).comp (multiply p R) := by
    apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, E.ambient_first, RingHom.comp_apply, multiply_first,
        RingHom.comp_apply, show f (algebraMap R _ x) = l x from
          AdicCompletion.liftOfComplete_algebraMap _ _ _]
      rfl
    · intro x
      rw [RingHom.comp_apply, E.ambient_second, RingHom.comp_apply, multiply_second,
        RingHom.comp_apply, show f (algebraMap R _ x) = l x from
          AdicCompletion.liftOfComplete_algebraMap _ _ _]
      exact (Ideal.Quotient.eq.mpr (E.endpoints.agree _)).symm
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.congr_fun he x).trans (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

/-- Paper: ADII §9.5, p. 29, Complete I.3.5.7, p. 111. The saturated envelope
property for a δ-map on P⁰ carrying the diagonal ideal into the test ideal.
The image of the power series variable h is prescribed by the image of q. -/
public theorem universal_ambient (E : MixedTest F G p) [DeltaRing p P₀(p, R)]
    (hF : ∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0)
    (hG : ∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0)
    (T : PDTest p) (u : P₀(p, R) →+* T.B) (hu : DeltaRing.IsDeltaMap p u)
    (hI : RingHom.ker (multiply p R) ≤ T.J.comap u) :
    ∃! f : E.test.B →+* T.B, DeltaRing.IsDeltaMap p f ∧ E.test.J ≤ T.J.comap f ∧
      f E.test.q = T.q ∧ f.comp E.ambient = u := by
  have := test_complete_p T
  have := T.complete
  have hab (x : R) : u (first p R x) - u (second p R x) ∈ T.J := by
    rw [← map_sub]
    apply hI
    rw [RingHom.mem_ker, map_sub, multiply_first, multiply_second, sub_self]
  obtain ⟨a, b, c, ha, hb⟩ := endpoints_of_constants T F G (u.comp (first p R))
    (u.comp (second p R)) hab
    (fun i => (hu.map_delta _).symm.trans (by rw [hF, map_zero]))
    (fun i => (hu.map_delta _).symm.trans (by rw [hG, map_zero]))
  obtain ⟨f, ⟨hf, hj, hl, hr⟩, huniq⟩ := E.universal T a b c
  have hq : f E.test.q = T.q :=
    (congrArg f E.endpoints.first).symm.trans ((RingHom.congr_fun hl _).trans c.first)
  refine ⟨f, ⟨hf, hj, hq, ?_⟩, ?_⟩
  · apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, E.ambient_first, ← RingHom.comp_apply, hl, ha]
      rfl
    · intro x
      rw [RingHom.comp_apply, E.ambient_second, ← RingHom.comp_apply, hr, hb]
      rfl
  · rintro g ⟨hg, hgj, hgq, hgu⟩
    have hq' : T.q - 1 ∈ Ideal.span {(p : T.B), T.q - 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    apply huniq
    refine ⟨hg, hgj, ?_, ?_⟩
    · symm
      apply lift_ext (Ideal.span {(p : T.B), T.q - 1}) (by rw [c.first]; exact hq')
      · rw [c.first, RingHom.comp_apply, E.endpoints.first, hgq]
      · intro x
        rw [ha, RingHom.comp_apply, RingHom.comp_apply, ← E.ambient_first]
        exact (RingHom.congr_fun hgu _).symm
    · symm
      apply lift_ext (Ideal.span {(p : T.B), T.q - 1}) (by rw [c.second]; exact hq')
      · rw [c.second, RingHom.comp_apply, E.endpoints.second, hgq]
      · intro x
        rw [hb, RingHom.comp_apply, RingHom.comp_apply, ← E.ambient_second]
        exact (RingHom.congr_fun hgu _).symm

end MixedTest
end Masullo.ADII.Scholze
