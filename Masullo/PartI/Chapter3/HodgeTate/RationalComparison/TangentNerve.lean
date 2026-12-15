module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Labels
public import Masullo.PartI.Chapter1.TaylorModel.TangentNerve.Homotopy
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2938–3084).
Complete, Theorems I.1.6.3.1, pp. 44–45 (1:thm:hab-independence, lines 3124–3176)
and I.3.1.3.1, pp. 77–78 (1:thm:hab-rat, lines 5680–5773).

The imported modules prove the normalized calculation on the reduced normal
model in all degrees. The signed insertion sum in `prism` yields `homotopy_zero`
and `homotopy_succ` directly in the symmetric algebras. The cohomology equivalence
`functionEquiv` is natural by `functionEquiv_natural`, and
`labelEquiv` specializes it to exterior powers of Kähler differentials.

Here we use the actual translation variables of `PowerDescent`. The input
from the fractional stage is a degree-zero reduction on the chart, with its
values on the original labels. All higher variables are sent to differences
by the proved polynomial presentation of the quotient nerve.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open _root_.Masullo.ADII.Affine
open PowerDescent
open scoped TensorProduct ChangeOfRings

attribute [local instance] rootPrime
local notation "S" => _root_.Polynomial ℤ
local notation "F" => FractionRing S
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "D[" A "," W "," m "]" => (chart V[m] A W (algebraMap S F (cycl m)))

variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]

/-- The ambient generator at the initial vertex in the fractional chart. -/
def generator (j : Fin W.val.card) : D[A,W,m].ring 0 :=
  ⟨MvPolynomial.X (finProdFinEquiv ((0 : Fin (0+1)), j)), D[A,W,m].hasX 0 _⟩

section Stage

variable {K T : Type*} [CommRing K] [AddCommGroup T] [Module K T]
variable (i : T →ₗ[K] (Fin W.val.card → K))
local notation "N[" r "]" => ((Fin ((r)+1) → (Fin W.val.card → K)) ⧸ diagonal i (r))
local notation "O[" r "]" => SymmetricAlgebra K (Module.Dual K N[r])

/-- The unique polynomial extension using the supplied reduction at the
initial vertex and the linear differences on all successive edges. -/
def chartMap (ρ : D[A,W,m].ring 0 →+* O[0]) (r : ℕ) :
    D[A,W,m].ring r →+* O[r] :=
  (translationEquiv i r).toAlgHom.toRingHom.comp ((MvPolynomial.map ρ).comp
    (stageTranslation A W m r).symm.toAlgHom.toRingHom)

theorem chartMap_translation (ρ : D[A,W,m].ring 0 →+* O[0]) (r : ℕ)
    (w : MvPolynomial (Fin r × Fin W.val.card) (D[A,W,m].ring 0)) :
    chartMap A W m i ρ r (stageTranslation A W m r w) =
      translationEquiv i r (MvPolynomial.map ρ w) := by
  change translationEquiv i r (MvPolynomial.map ρ ((stageTranslation A W m r).symm
    (stageTranslation A W m r w))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem chartMap_surjective (ρ : D[A,W,m].ring 0 →+* O[0]) (hρ : Function.Surjective ρ) (r : ℕ) :
    Function.Surjective (chartMap A W m i ρ r) := by
  intro y
  obtain ⟨w, rfl⟩ := (translationEquiv i r).surjective y
  obtain ⟨x, rfl⟩ := MvPolynomial.map_surjective ρ hρ w
  exact ⟨_, chartMap_translation A W m i ρ r x⟩

local notation "Dₘ[" r "]" => (PolynomialNerve.ring D[A,W,m] (r))
local notation "tₘ[" r "]" => (algebraMap V[m] Dₘ[r] (algebraMap S V[m] (cycl m)))

/-- The principal kernel propagates in all degrees since the translation
variables are independent over the degree-zero chart on both sides. -/
theorem chartMap_ker (ρ : Dₘ[0] →+* O[0]) (ht : RingHom.ker ρ = Ideal.span {tₘ[0]}) (r : ℕ) :
    RingHom.ker (chartMap A W m i ρ r) = Ideal.span {tₘ[r]} := by
  have h (z : Dₘ[0]) : ρ z = 0 ↔ tₘ[0] ∣ z := by
    rw [← RingHom.mem_ker, ht, Ideal.mem_span_singleton]
  ext z
  obtain ⟨x, rfl⟩ := (stageTranslation A W m r).surjective z
  have he : stageTranslation A W m r (MvPolynomial.C tₘ[0]) = tₘ[r] := by
    exact (stageTranslation A W m r).commutes _
  rw [RingHom.mem_ker, chartMap_translation, Ideal.mem_span_singleton, ← he, map_dvd_iff,
    MvPolynomial.C_dvd_iff_map_hom_eq_zero ρ _ h, map_eq_zero_iff _ (translationEquiv i r).injective]

/-- Given the degree-zero identification, the actual reduced chart is the
coordinate ring of the orbit module, in every arity. -/
def reducedEquiv (ρ : Dₘ[0] →+* O[0]) (hρ : Function.Surjective ρ)
    (ht : RingHom.ker ρ = Ideal.span {tₘ[0]}) (r : ℕ) :
    (Dₘ[r] ⧸ Ideal.span {tₘ[r]}) ≃+* O[r] :=
  (Ideal.quotEquivOfEq (chartMap_ker A W m i ρ ht r).symm).trans
    (RingHom.quotientKerEquivOfSurjective (chartMap_surjective A W m i ρ hρ r))

theorem reducedEquiv_mk (ρ : Dₘ[0] →+* O[0]) (hρ : Function.Surjective ρ)
    (ht : RingHom.ker ρ = Ideal.span {tₘ[0]}) (r : ℕ) (z : Dₘ[r]) :
    reducedEquiv A W m i ρ hρ ht r (Ideal.Quotient.mk _ z) = chartMap A W m i ρ r z := by
  rw [reducedEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem chartMap_velocity (ρ : D[A,W,m].ring 0 →+* O[0]) {r : ℕ} (a : Fin r)
    (j : Fin W.val.card) :
    chartMap A W m i ρ r (stageTranslation A W m r (MvPolynomial.X (a,j))) =
      coordinate i a (LinearMap.proj j) := by
  rw [chartMap_translation, MvPolynomial.map_X, translationEquiv_X]

/-- The only coefficient needed for a chart symbol is the value at vertex zero. -/
theorem chartMap_symbol (ρ : D[A,W,m].ring 0 →+* O[0]) (r : ℕ)
    (j : Fin (r+1) → Fin W.val.card) (c : K)
    (hc : ρ (generator A W m (j 0)) = algebraMap K _ c) :
    chartMap A W m i ρ r (chartSymbol A W m r j) =
      symbol i c (fun a : Fin r => LinearMap.proj (j a.succ)) := by
  rw [← stageTranslation_symbol, chartMap_translation]
  simp only [map_mul, map_prod, MvPolynomial.map_C, MvPolynomial.map_X,
    translationEquiv_C, translationEquiv_X]
  rw [generator] at hc
  rw [hc, AlgHom.commutes]
  rfl

/-- A property of the chart symbol after any degree-zero reduction
sending the presentation generators to their given base values. -/
@[expose] def AfterReduction (c : Fin W.val.card → K) (r : ℕ)
    (j : Fin (r+1) → Fin W.val.card) (P : O[r] → Prop) : Prop :=
  ∀ ρ : D[A,W,m].ring 0 →+* O[0], (∀ a, ρ (generator A W m a) = algebraMap K _ (c a)) →
    P (chartMap A W m i ρ r (chartSymbol A W m r j))

private theorem transport (c : Fin W.val.card → K) (r : ℕ)
    (j : Fin (r+1) → Fin W.val.card) (P : O[r] → Prop)
    (hs : P (symbol i (c (j 0)) (fun a : Fin r => LinearMap.proj (j a.succ)))) :
    AfterReduction A W m i c r j P := by
  intro ρ hρ
  rw [chartMap_symbol A W m i ρ r j _ (hρ (j 0))]
  exact hs

end Stage

section Labels

variable (k : Type) [CommRing k] [Algebra ℚ k]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Given reduction of
the initial chart with the stated values of the original variables, the
actual chart symbol gives a normalized cocycle whose image is the labelled
exterior form. No comparison on cohomology is a hypothesis. -/
theorem chartSymbol_form (r : ℕ) (j : Fin (r+1) → Fin W.val.card) :
    AfterReduction A W m (labelTangent k A W) (label k A W) r j
      (fun z => RepresentsForm k A W r z (labelForm k A W r j)) :=
  transport A W m (labelTangent k A W) (label k A W) r j
    (fun z => RepresentsForm k A W r z (labelForm k A W r j)) (labelComparison_symbol k A W r j)

end Labels

section Cyclotomic

local notation "L" => (CyclotomicField m ℚ)
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

/-- The same downstairs representative computes the labelled form in the
normal nerve and maps to the completed symbol in power descent. -/
theorem symbol_comparison (ν : Enlargement) (hm : 1 < m) {e : ℕ}
    (he : (e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))
    (r : ℕ) (j : Fin (r+1) → Fin W.val.card) :
    let U := ToricPresentation.blocks (stage A W) r
    let t := algebraMap S Habiro (cycl m)
    let w := chartSymbol A W m r j
    AfterReduction A W m (labelTangent L A W) (label L A W) r j
      (fun a => RepresentsForm L A W r a (labelForm L A W r j)) ∧
    ∃ (z : (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] r),
      ((stagePullback ν A W hm he).f r).hom w = (1 : V[m]) ⊗ₜ[S] z ∧
      x.val = stageClass ν A W r z ∧
      (symbolMap ν A hm).f r (labelForm L A W r j) =
        (1 : L) ⊗ₜ[Habiro,zetaHom m] (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] r) x) := by
  exact ⟨chartSymbol_form A W m L r j, symbolMap_pullback ν A W hm he r j⟩

end Cyclotomic

end Masullo.ADII.Hab.TangentNerve
