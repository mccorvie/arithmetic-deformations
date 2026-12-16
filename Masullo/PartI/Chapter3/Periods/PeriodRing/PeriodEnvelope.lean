module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Ambient
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Presentation
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.QPD
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodPrism
import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat

/-!
# The degreewise period q-PD envelope

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1517–1537).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7923–7953).

For each finite setup take the ordinary tensor of the completed p-factor
with A_inf over D_p along `periodPadicBase`, then complete for (p,ξ).
The closed extended pair satisfies the q-PD adjunction of §4 over the
completed ambient tensor. The equation ξ contributes fraction one since
the denominator is φ(ξ). This leaf concerns rings in individual degrees.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

attribute [local instance] periodDeltaRing
local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes)
local instance factPeriodEnvelope : Fact p.val.Prime := ⟨p.property⟩

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "uε" => WittVector.teichmuller p.val ε
local notation "μ" => mu p.val C ε
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "δβ(" e ")" => periodPadicBase_isDeltaMap p.val C ε e

section PeriodBase

/-- The two constructions of the p-adic period homomorphism agree.
In particular the δ-map used in the tensor product is flat. -/
theorem padicBase_flat (hε : IsRootSystem p.val C ε) : (β(hε)).Flat := by
  rw [periodBaseDp_unique p.val C ε hε _ (periodPadicBase_X p.val C ε hε)]
  exact periodBaseDp_flat p.val C ε hε

private theorem base_mem (hε : IsRootSystem p.val C ε) :
    β(hε) PowerSeries.X ∈ Ideal.span {ξ(hε)} := by
  rw [periodPadicBase_X]
  exact Ideal.mem_span_singleton.mpr ⟨_, (xi_spec p.val C ε hε).symm⟩

private theorem cofinal (hε : IsRootSystem p.val C ε) :
    Ideal.span {(p.val : Ainf), ξ(hε)} ^ p.val ≤ Ideal.span {(p.val : Ainf), β(hε) PowerSeries.X} := by
  rw [periodPadicBase_X]
  exact (topologies_agree p.val C ε hε).2

/-- The period coefficients with the Fontaine ideal form a target for
the (p,ξ)-adic adjunction. -/
theorem period_target (hε : IsRootSystem p.val C ε) :
    IsTarget p.val uε ξ(hε) (Ideal.span {ξ(hε)}) := by
  refine ⟨period_isAdicComplete p.val C ε hε, ?_, period_qInteger_regular p.val C ε hε,
    (period_frobeniusPreimageIdeal p.val C ε hε).ge, period_gamma_mem p.val C ε hε⟩
  refine le_antisymm (le_trans ?_ (periodPrism_closed p.val C ε hε).le) (le_close _ _)
  refine le_iInf fun n => (iInf_le _ (p.val * n)).trans (sup_le_sup_left ?_ _)
  rw [pow_mul]
  exact Ideal.pow_right_mono (topologies_agree p.val C ε hε).2 n

end PeriodBase

variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
  (V : Setup P R)

local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "L" => RingHom.ker (V.primeFactorAug p)
local notation "D₀(" e ")" => AdicCompletion (tensorIdeal Dp p.val ξ(e) Ph) (Ainf ⊗[Dp] Ph)
local notation "l₀(" e ")" => left Dp p.val ξ(e) Ph
local notation "r₀(" e ")" => right Dp p.val ξ(e) Ph
local notation "M₀(" e ")" =>
  jointIdeal p.val ξ(e) l₀(e) (RingHom.comp r₀(e) (algebraMap P Ph)) V.toPresentation.J
local notation "D₁(" e ")" => AdicCompletion (tensorIdeal Dp p.val ξ(e) F) (Ainf ⊗[Dp] F)
local notation "l₁(" e ")" => left Dp p.val ξ(e) F
local notation "r₁(" e ")" => right Dp p.val ξ(e) F
local notation "M₁(" e ")" => jointIdeal p.val ξ(e) l₁(e) r₁(e) L
local notation "ι(" e ")" => ambientMap p V ξ(e) β(e) δβ(e)

section Structure

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. On the actual completed
tensor the two maps are δ-maps over D_p, and h maps to μ. -/
theorem period_scalars (hε : IsRootSystem p.val C ε) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    IsDeltaMap p.val l₁(hε) ∧ IsDeltaMap p.val r₁(hε) ∧
      (l₁(hε)).comp β(hε) = (r₁(hε)).comp (factorBase p V) ∧
      r₁(hε) (parameter F) = l₁(hε) μ := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  obtain ⟨hl, hr⟩ := delta_factors Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  refine ⟨hl, hr, balance Dp p.val ξ(hε) F, ?_⟩
  rw [right_parameter p V ξ(hε) β(hε), periodPadicBase_X]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The (p,ξ)-completion of
A_inf ⊗[D_p] F has regular denominator, is complete, and the closed ideal
generated by ξ and the original augmentation ideal is a q-PD ideal. -/
theorem period_qPD (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    IsTarget p.val (l₁(hε) uε) (l₁(hε) ξ(hε)) M₁(hε) := by
  have hd : QCrys.qInteger (β(hε) qₚ) p.val = DeltaRing.frobenius p.val Ainf ξ(hε) := by
    rw [periodPadicBase_q]
    exact (mul_one _).symm.trans ((period_xi_fraction p.val C ε hε 1).mpr rfl)
  have hγ : QCrys.gamma p.val (β(hε) qₚ) ξ(hε) ∈ Ideal.span {ξ(hε)} := by
    rw [periodPadicBase_q]
    exact period_gamma_xi_mem p.val C ε hε
  have ht := baseChange_qPD p V ξ(hε) β(hε) hfin δβ(hε)
    (padicBase_flat p C ε hε) (base_mem p C ε hε) hd hγ
  rw [periodPadicBase_q] at ht
  exact ht

/-- The canonical δ-map from the completed ambient tensor carries the
closed ideal of the equations and ξ into the new q-PD ideal. -/
theorem period_ambient (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) Ph δβ(hε) (ambientBase_delta p V.toAmbient)
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    IsDeltaMap p.val ι(hε) ∧ (ι(hε)).comp l₀(hε) = l₁(hε) ∧
      (ι(hε)).comp r₀(hε) = (r₁(hε)).comp (coeff p V) ∧ M₀(hε) ≤ (M₁(hε)).comap ι(hε) := by
  obtain ⟨hf, hl, hr⟩ := ambientMap_spec p V ξ(hε) β(hε) δβ(hε)
  exact ⟨hf, hl, hr, ambientMap_ideal p V ξ(hε) β(hε) δβ(hε) hfin⟩

end Structure

section Adjunction

variable {T : Type*} [CommRing T] [DeltaRing p.val T]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The completed tensor
represents compatible maps on the period coefficients and the original
completed ambient ring. The equations are tested individually along with ξ. -/
theorem period_universal (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite)
    (a : Ainf →+* T) (b : Ph →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a uε) (a ξ(hε)) K)
    (ha : IsDeltaMap p.val a)
    (hb : letI := V.toAmbient.deltaRing p
          letI := primeCompletionDelta p P₀
          IsDeltaMap p.val b)
    (hh : b (parameter Ph) = a μ) (hξ : a ξ(hε) ∈ K)
    (hx : ∀ s, b (algebraMap P Ph (V.x s)) ∈ K) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    ∃! f : D₁(hε) →+* T, IsDeltaMap p.val f ∧ f.comp l₁(hε) = a ∧
      (f.comp r₁(hε)).comp (coeff p V) = b ∧ M₁(hε) ≤ K.comap f := by
  apply baseChange_universal p V ξ(hε) β(hε) hfin δβ(hε)
    (base_mem p C ε hε) (cofinal p C ε hε) a b K _ ha hb _ hξ hx
  · rwa [periodPadicBase_q]
  · rwa [periodPadicBase_X]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The degreewise adjunction
over A_inf, with both ambient and envelope tensors completed for (p,ξ).
Every δ-map of pairs to a complete q-PD target extends uniquely. -/
theorem period_completed_universal (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite)
    (K : Ideal T) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) Ph δβ(hε) (ambientBase_delta p V.toAmbient)
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    ∀ b : D₀(hε) →+* T, IsDeltaMap p.val b → M₀(hε) ≤ K.comap b →
      IsTarget p.val (b (l₀(hε) uε)) (b (l₀(hε) ξ(hε))) K →
      ∃! f : D₁(hε) →+* T, IsDeltaMap p.val f ∧ f.comp ι(hε) = b ∧ M₁(hε) ≤ K.comap f := by
  have hu := completed_universal p V ξ(hε) β(hε) δβ(hε) hfin
    (base_mem p C ε hε) (cofinal p C ε hε) K
  rw [periodPadicBase_q] at hu
  exact hu

end Adjunction

section Coefficients

/-- Specialization of the adjunction to the Fontaine pair. The map back
to A_inf splits the coefficient inclusion, and intertwines δ. -/
theorem period_specialize (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite)
    (b : Ph →+* Ainf)
    (hb : letI := V.toAmbient.deltaRing p
          letI := primeCompletionDelta p P₀
          IsDeltaMap p.val b)
    (hh : b (parameter Ph) = μ)
    (hx : ∀ s, b (algebraMap P Ph (V.x s)) ∈ Ideal.span {ξ(hε)}) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    ∃! f : D₁(hε) →+* Ainf, IsDeltaMap p.val f ∧ f.comp l₁(hε) = RingHom.id Ainf ∧
      (f.comp r₁(hε)).comp (coeff p V) = b ∧ M₁(hε) ≤ (Ideal.span {ξ(hε)}).comap f :=
  period_universal p C ε V hε hfin (RingHom.id Ainf) b _ (period_target p C ε hε)
    (isDeltaMap_id _ _) hb hh (Ideal.mem_span_singleton_self _) hx

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. In the completed tensor
itself, the extra fraction for ξ exists and equals one uniquely. -/
theorem period_fraction_one (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    ∀ y : D₁(hε), QCrys.qInteger (l₁(hε) uε) p.val * y =
      DeltaRing.frobenius p.val D₁(hε) (l₁(hε) ξ(hε)) ↔ y = 1 := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  intro y
  have hr := (period_qPD p C ε V hε hfin).2.2.1
  have hl := (period_scalars p C ε V hε).1
  have he := congrArg l₁(hε) ((period_xi_fraction p.val C ε hε 1).mpr rfl)
  rw [map_mul, map_one, QCrys.map_qInteger, hl.map_frobenius] at he
  rw [← he]
  exact hr.left.eq_iff

end Coefficients

section Presentation

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Equivalent formulation on
P itself. A δ-map sending h to μ over A_inf and carrying the presentation
equations into K extends uniquely as a map of the completed pairs. -/
theorem period_presentation_universal (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite)
    {T : Type*} [CommRing T] [DeltaRing p.val T]
    (a : Ainf →+* T) (b : P →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a uε) (a ξ(hε)) K)
    (ha : IsDeltaMap p.val a)
    (hb : letI := V.toAmbient.deltaRing p
          IsDeltaMap p.val b)
    (hh : b (algebraMap S P h) = a μ) (hξ : a ξ(hε) ∈ K)
    (hx : ∀ s, b (V.x s) ∈ K) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    ∃! f : D₁(hε) →+* T, IsDeltaMap p.val f ∧ f.comp l₁(hε) = a ∧
      (f.comp r₁(hε)).comp (algebraMap P F) = b ∧ M₁(hε) ≤ K.comap f := by
  apply presentation_universal p V ξ(hε) β(hε) hfin δβ(hε)
    (base_mem p C ε hε) (cofinal p C ε hε) a b K _ ha hb _ hξ hx
  · rwa [periodPadicBase_q]
  · rwa [periodPadicBase_X]

/-- The original ideal (h,J) maps into the new ideal of the tensor. -/
theorem period_carries (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    V.toPresentation.a ≤ (M₁(hε)).comap ((r₁(hε)).comp (algebraMap P F)) := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  intro x hx
  have hk := (V.primeFactor_qPD p hfin).2.1 (Ideal.mem_map_of_mem (algebraMap P F) hx)
  exact le_close _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem r₁(hε) hk))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. In the completed period
tensor the original generators and all their δ-iterates are the iterates
of the fractions γ(x) + δ(x) for the corresponding equations. -/
theorem period_generator (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite)
    (s : V.indices) (n : ℕ) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    let t := r₁(hε) (algebraMap P F (V.x s))
    r₁(hε) (algebraMap E (AdicCompletion (primeIdeal p E) E)
      ((delta p.val)^[n] (V.generator p s))) =
      (delta p.val)^[n] (QCrys.gamma p.val (l₁(hε) uε) t + delta p.val t) := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  have ht := period_qPD p C ε V hε hfin
  have hs := period_scalars p C ε V hε
  apply generator_image p V r₁(hε) hs.2.1 _ _ ht.2.2.1
  have he : factorBase p V qₚ = algebraMap P F (algebraMap S P Polynomial.X) := by
    rw [factorBase, RingHom.comp_apply, ambientBase_q]
    exact (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes _
  rw [← he, ← RingHom.comp_apply, ← hs.2.2.1, RingHom.comp_apply, periodPadicBase_q]

end Presentation

end Masullo.ADII.Scholze.PeriodEnvelope
