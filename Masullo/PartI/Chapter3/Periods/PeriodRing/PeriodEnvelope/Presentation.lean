module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Adjunction

/-! ADII v1, Theorem 9.2.1, p. 24. Compatibility of the envelope
adjunction with the original presentation and its fractions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes) {P : Type u} [CommRing P] [Algebra S P]
  {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)
local instance factPresentation : Fact p.val.Prime := ⟨p.property⟩

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "L" => RingHom.ker (V.primeFactorAug p)

section Ambient

variable {T : Type*} [CommRing T] [DeltaRing p.val T]

/-- Uniqueness of the map on completed coefficients already follows
from its restriction to P, with continuity forced by the image of h. -/
theorem extend_ambient (U : Ambient P) {I : Ideal T} [IsAdicComplete I T]
    (hp : (p.val : T) ∈ I) (b : P →+* T)
    (hb : letI := U.deltaRing p
          IsDeltaMap p.val b) (hh : b (algebraMap S P h) ∈ I) :
    letI := U.deltaRing p
    letI := primeCompletionDelta p P₀
    ∃ g : Ph →+* T, IsDeltaMap p.val g ∧ g.comp (algebraMap P Ph) = b ∧
      ∀ k : Ph →+* T, k.comp (algebraMap P Ph) = b → k = g := by
  let := U.deltaRing p
  let := primeCompletionDelta p P₀
  let J : Ideal P := primeIdeal p P₀
  have hj : J.map b ≤ I := by
    change Ideal.map b (Ideal.span {(p.val : P), algebraMap S P h}) ≤ I
    rw [Ideal.map_span, Set.image_pair, map_natCast, Ideal.span_le, Set.pair_subset_iff]
    exact ⟨hp, hh⟩
  have fg : J.FG := Submodule.fg_span (Set.toFinite _)
  have hpJ : (p.val : P) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨AdicCompletion.liftOfComplete b hj, delta_lift fg hpJ hb hj,
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap b hj), fun k hk => ?_⟩
  refine AdicCompletion.liftOfComplete_unique fg b hj (g := k) ?_ hk
  change J.map (algebraMap P Ph) ≤ I.comap k
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hk]
  exact hj

/-- The original ambient ring maps by a δ-map to the completed p-factor. -/
theorem factor_delta :
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p E
    IsDeltaMap p.val (algebraMap P F) := by
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p E
  let j : E →+* F := algebraMap E (AdicCompletion (primeIdeal p E) E)
  have hd : IsDeltaMap p.val j :=
    delta_of (show (p.val : E) ∈ primeIdeal p E from Ideal.subset_span (Set.mem_insert _ _))
  exact hd.comp (V.coeff_isDeltaMap p)

/-- Any Λ-map of presentations is a δ-map for the selected prime. -/
theorem presentation_delta {P' : Type*} [CommRing P'] [Algebra S P']
    {U : Ambient P} {U' : Ambient P'} {J : Ideal P} {J' : Ideal P'}
    (f : PresentationMap U J U' J') :
    letI := U.deltaRing p
    letI := U'.deltaRing p
    IsDeltaMap p.val f.toRingHom := by
  let := U.deltaRing p
  let := U'.deltaRing p
  rw [isDeltaMap_iff_comp_frobenius (U'.prime_regular p)]
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, U.frobenius_deltaRing, U'.frobenius_deltaRing]
  exact f.toPreLambdaHom.map_adams p.val x

end Ambient

section BaseChange

variable {A T : Type*} [CommRing A] [DeltaRing p.val A] [CommRing T] [DeltaRing p.val T]
  (ξ : A)
local notation "D" => AdicCompletion (tensorIdeal Dp p.val ξ F) (A ⊗[Dp] F)
local notation "l₁" => left Dp p.val ξ F
local notation "r₁" => right Dp p.val ξ F
local notation "M₁" => jointIdeal p.val ξ l₁ r₁ L

/-- Maps into complete targets can be tested on the uncompleted presentation
P. Uniqueness includes the two successive adic extensions. -/
theorem presentation_universal (β : Dp →+* A) (hfin : V.indices.Finite)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β)
    (hμ : β PowerSeries.X ∈ Ideal.span {ξ})
    (hcof : Ideal.span {(p.val : A), ξ} ^ p.val ≤ Ideal.span {(p.val : A), β PowerSeries.X})
    (a : A →+* T) (b : P →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a (β qₚ)) (a ξ) K)
    (ha : IsDeltaMap p.val a)
    (hb : letI := V.toAmbient.deltaRing p
          IsDeltaMap p.val b)
    (hh : b (algebraMap S P h) = a (β PowerSeries.X))
    (hξ : a ξ ∈ K)
    (hx : ∀ s, b (V.x s) ∈ K) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := β.toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    ∃! f : D →+* T, IsDeltaMap p.val f ∧ f.comp l₁ = a ∧
      (f.comp r₁).comp (algebraMap P F) = b ∧ M₁ ≤ K.comap f := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let : Algebra Dp A := β.toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
  let I := Ideal.span {(p.val : T), a ξ}
  have hc := ht.1
  have hm : b (algebraMap S P h) ∈ I := by
    rw [hh]
    exact Ideal.mem_of_dvd _ (map_dvd a (Ideal.mem_span_singleton.mp hμ))
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨g, hg, he, hu⟩ := extend_ambient p V.toAmbient (I := I)
    (Ideal.subset_span (Set.mem_insert _ _)) b hb hm
  have hgh : g (parameter Ph) = a (β PowerSeries.X) :=
    (RingHom.congr_fun he _).trans hh
  have hgx (s : V.indices) : g (algebraMap P Ph (V.x s)) ∈ K := by
    rw [← RingHom.comp_apply, he]
    exact hx s
  have he' : (coeff p V).comp (algebraMap P Ph) = algebraMap P F :=
    RingHom.ext (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes
  obtain ⟨f, ⟨hf, hfa, hfg, hfK⟩, huniq⟩ :=
    baseChange_universal p V ξ β hfin hβ hμ hcof a g K ht ha hg hgh hξ hgx
  refine ⟨f, ⟨hf, hfa, ?_, hfK⟩, ?_⟩
  · rw [← he', ← RingHom.comp_assoc, hfg, he]
  · rintro k ⟨hk, hka, hkb, hkK⟩
    refine huniq k ⟨hk, hka, hu _ ?_, hkK⟩
    rw [RingHom.comp_assoc, he', hkb]

end BaseChange

section Generators

variable {T : Type*} [CommRing T] [DeltaRing p.val T]

/-- The image of the actual fraction and of all its δ-iterates is forced in
any target with regular denominator. -/
theorem generator_image (g : F →+* T)
    (hg : letI := primeCompletionDelta p E
          IsDeltaMap p.val g)
    (q : T) (hq : g (algebraMap P F (algebraMap S P Polynomial.X)) = q)
    (hr : IsRegular (QCrys.qInteger q p.val)) (s : V.indices) (n : ℕ) :
    let t := g (algebraMap P F (V.x s))
    g (algebraMap E (AdicCompletion (primeIdeal p E) E)
      ((delta p.val)^[n] (V.generator p s))) =
      (delta p.val)^[n] (QCrys.gamma p.val q t + delta p.val t) := by
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p E
  let j : E →+* F := algebraMap E (AdicCompletion (primeIdeal p E) E)
  have hj : IsDeltaMap p.val j :=
    delta_of (show (p.val : E) ∈ primeIdeal p E from Ideal.subset_span (Set.mem_insert _ _))
  have hd := hg.comp hj
  intro t
  have he : (g.comp j) (V.generator p s) = QCrys.gamma p.val q t + delta p.val t := by
    have hqd : g (algebraMap P F (algebraMap S P (qInt p.val))) = QCrys.qInteger q p.val := by
      rw [qInt_eq_sum, QCrys.qInteger_eq_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow, map_pow, hq]
    have hf := (hg.comp (factor_delta p V)).map_frobenius (V.x s)
    rw [V.toAmbient.frobenius_deltaRing] at hf
    have hmul : QCrys.qInteger q p.val * (g.comp j) (V.generator p s) =
        DeltaRing.frobenius p.val T t := by
      rw [← hqd]
      refine Eq.trans ?_ hf
      have hm := congrArg (g.comp j) (V.mul_generator p s)
      rw [map_mul] at hm
      exact hm
    have hN : t ∈ QCrys.frobeniusPreimageIdeal p.val q :=
      QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_, hmul.symm⟩
    exact hr.left (hmul.trans (QCrys.pAnalog_mul_gamma hN).symm)
  have hi : Function.Semiconj (g.comp j) (delta p.val) (delta p.val) := hd.map_delta
  exact (hi.iterate_right n _).trans (congrArg _ he)

end Generators
end Masullo.ADII.Scholze.PeriodEnvelope
