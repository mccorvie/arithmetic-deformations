module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Adjunction

/-! ADII Theorem 9.2.1, p. 24 and Complete Theorem I.3.5.3.1, p. 102.
The ambient ring after completed extension of coefficients. The ideal before
forming the envelope is generated topologically by the equations of the
presentation and ξ. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes) {P : Type u} [CommRing P] [Algebra S P]
  {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)
local instance factAmbient : Fact p.val.Prime := ⟨p.property⟩

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "L" => RingHom.ker (V.primeFactorAug p)

variable {A : Type*} [CommRing A] [DeltaRing p.val A] (ξ : A)

local notation "D₀" => AdicCompletion (tensorIdeal Dp p.val ξ Ph) (A ⊗[Dp] Ph)
local notation "l₀" => left Dp p.val ξ Ph
local notation "r₀" => right Dp p.val ξ Ph
local notation "M₀" => jointIdeal p.val ξ l₀ (RingHom.comp r₀ (algebraMap P Ph)) V.toPresentation.J
local notation "D₁" => AdicCompletion (tensorIdeal Dp p.val ξ F) (A ⊗[Dp] F)
local notation "l₁" => left Dp p.val ξ F
local notation "r₁" => right Dp p.val ξ F
local notation "M₁" => jointIdeal p.val ξ l₁ r₁ L

section Map

/-- Existence and uniqueness of the map from the completed ambient tensor
induced by the original completed coefficient map. -/
theorem exists_ambientMap (β : Dp →+* A)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := β.toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    ∃! f : D₀ →+* D₁, IsDeltaMap p.val f ∧ f.comp l₀ = l₁ ∧
      f.comp r₀ = (r₁).comp (coeff p V) := by
  let := DeltaRing.qDeRham p.val
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p P₀
  let := primeCompletionDelta p E
  let : Algebra Dp A := β.toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
  let := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
  have := complete Dp p.val ξ F
  obtain ⟨hl, hr⟩ := delta_factors Dp p.val ξ F hβ (factorBase_delta p V)
  exact tensor_universal Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
    l₁ ((r₁).comp (coeff p V)) hl (hr.comp (V.primeFactor_coeff_isDeltaMap p))
    (balance Dp p.val ξ F)

/-- Canonical map from the completed ambient tensor to the completed tensor
of the p-factor. -/
def ambientMap (β : Dp →+* A)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β) :
    letI : Algebra Dp A := β.toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    D₀ →+* D₁ :=
  (exists_ambientMap p V ξ β hβ).exists.choose

/-- The canonical map is a δ-map and restricts to the specified maps on
both factors. -/
theorem ambientMap_spec (β : Dp →+* A)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := β.toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    let f := ambientMap p V ξ β hβ
    IsDeltaMap p.val f ∧ f.comp l₀ = l₁ ∧ f.comp r₀ = (r₁).comp (coeff p V) :=
  (exists_ambientMap p V ξ β hβ).exists.choose_spec

/-- The canonical map sends the closed ideal of equations and ξ into
the closure of the sum of the old augmentation ideal and (ξ). -/
theorem ambientMap_ideal (β : Dp →+* A)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β) (hfin : V.indices.Finite) :
    letI : Algebra Dp A := β.toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    M₀ ≤ (M₁).comap (ambientMap p V ξ β hβ) := by
  let : Algebra Dp A := β.toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  let f := ambientMap p V ξ β hβ
  obtain ⟨_, hl, hr⟩ := ambientMap_spec p V ξ β hβ
  rw [jointIdeal_le_iff _ _ _ _ _ f l₁ hl M₁ (close_close _ _)]
  refine ⟨le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), ?_⟩
  rw [Presentation.J, ← V.generates, Ideal.span_le, ← RingHom.comp_assoc, hr]
  rintro _ ⟨s, rfl⟩
  have he : coeff p V (algebraMap P Ph (V.x s)) = algebraMap P F (V.x s) :=
    (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes _
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, RingHom.comp_apply, he]
  exact equations p V ξ β hfin s

end Map

section Universal

variable {T : Type*} [CommRing T] [DeltaRing p.val T]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The adjunction in terms of
the completed ambient tensor. A map of pairs out of it has a unique δ-map
of pairs extending it across the base changed envelope. -/
theorem completed_universal (β : Dp →+* A)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β) (hfin : V.indices.Finite)
    (hμ : β PowerSeries.X ∈ Ideal.span {ξ})
    (hcof : Ideal.span {(p.val : A), ξ} ^ p.val ≤ Ideal.span {(p.val : A), β PowerSeries.X})
    (K : Ideal T) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := β.toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    ∀ b : D₀ →+* T, IsDeltaMap p.val b → M₀ ≤ K.comap b →
      IsTarget p.val (b (l₀ (β qₚ))) (b (l₀ ξ)) K →
      ∃! f : D₁ →+* T, IsDeltaMap p.val f ∧ f.comp (ambientMap p V ξ β hβ) = b ∧
        M₁ ≤ K.comap f := by
  let := DeltaRing.qDeRham p.val
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p P₀
  let := primeCompletionDelta p E
  let : Algebra Dp A := β.toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
  let := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
  intro b hb hK ht
  let a := b.comp l₀
  have hc : IsAdicComplete (Ideal.span {(p.val : T), a ξ}) T := ht.1
  obtain ⟨hl, hr⟩ := delta_factors Dp p.val ξ Ph hβ (ambientBase_delta p V.toAmbient)
  have hh : b.comp r₀ (parameter Ph) = a (β PowerSeries.X) := by
    rw [← ambientBase_X]
    exact congrArg b (RingHom.congr_fun (balance Dp p.val ξ Ph).symm PowerSeries.X)
  obtain ⟨hξ, hJ⟩ := (jointIdeal_le_iff _ _ _ _ _ b a rfl K ht.2.1).mp hK
  have hx (s : V.indices) : b.comp r₀ (algebraMap P Ph (V.x s)) ∈ K := by
    apply hJ
    rw [Presentation.J, ← V.generates]
    exact Ideal.subset_span (Set.mem_range_self s)
  obtain ⟨f, ⟨hf, hfa, hfb, hfK⟩, hu⟩ := baseChange_universal p V ξ β hfin hβ hμ hcof
    a (b.comp r₀) K ht (hb.comp hl) (hb.comp hr) hh hξ hx
  obtain ⟨_, h₁, h₂⟩ := ambientMap_spec p V ξ β hβ
  refine ⟨f, ⟨hf, ?_, hfK⟩, ?_⟩
  · apply hom_ext Dp p.val ξ Ph a _ rfl
    · rw [RingHom.comp_assoc, h₂, ← RingHom.comp_assoc, hfb]
    · rw [RingHom.comp_assoc, h₁, hfa]
  · rintro g ⟨hg, hgb, hgK⟩
    refine hu g ⟨hg, ?_, ?_, hgK⟩
    · rw [← h₁, ← RingHom.comp_assoc, hgb]
    · rw [RingHom.comp_assoc, ← h₂, ← RingHom.comp_assoc, hgb]

end Universal
end Masullo.ADII.Scholze.PeriodEnvelope
