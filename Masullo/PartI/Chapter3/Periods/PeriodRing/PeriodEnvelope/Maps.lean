module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope

/-! ADII v1 Theorem 9.2.1, p. 24, and Complete Theorem I.3.5.3.1, p. 102
(`1:thm:s2-period`, lines 7923–7940). Functoriality for substitutions
of finite presentations, including maps preserving the ideals modulo h. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

attribute [local instance] periodDeltaRing
local notation "S" => Polynomial ℤ
variable (p : Nat.Primes)
local instance factMaps : Fact p.val.Prime := ⟨p.property⟩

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

variable {P : Type*} [CommRing P] [Algebra S P] {R : Type*} [CommRing R] [Algebra S R]
  (V : Setup P R)
local notation "EV" => CommAlgCat.of P (V.E p)
local notation "FV" => primeCompletion p EV
local notation "DV(" e ")" => AdicCompletion (tensorIdeal Dp p.val ξ(e) FV) (Ainf ⊗[Dp] FV)
local notation "iV(" e ")" => left Dp p.val ξ(e) FV
local notation "jV(" e ")" => right Dp p.val ξ(e) FV
local notation "bV(" e ")" => RingHom.comp jV(e) (algebraMap P FV)
local notation "MV(" e ")" => jointIdeal p.val ξ(e) iV(e) jV(e) (RingHom.ker (V.primeFactorAug p))

variable {P' : Type*} [CommRing P'] [Algebra S P'] {R' : Type*} [CommRing R'] [Algebra S R']
  (W : Setup P' R')
local notation "EW" => CommAlgCat.of P' (W.E p)
local notation "FW" => primeCompletion p EW
local notation "DW(" e ")" => AdicCompletion (tensorIdeal Dp p.val ξ(e) FW) (Ainf ⊗[Dp] FW)
local notation "iW(" e ")" => left Dp p.val ξ(e) FW
local notation "jW(" e ")" => right Dp p.val ξ(e) FW
local notation "bW(" e ")" => RingHom.comp jW(e) (algebraMap P' FW)
local notation "MW(" e ")" => jointIdeal p.val ξ(e) iW(e) jW(e) (RingHom.ker (W.primeFactorAug p))

variable {P'' : Type*} [CommRing P''] [Algebra S P''] {R'' : Type*} [CommRing R''] [Algebra S R'']
  (U : Setup P'' R'')
local notation "EU" => CommAlgCat.of P'' (U.E p)
local notation "FU" => primeCompletion p EU
local notation "DU(" e ")" => AdicCompletion (tensorIdeal Dp p.val ξ(e) FU) (Ainf ⊗[Dp] FU)
local notation "iU(" e ")" => left Dp p.val ξ(e) FU
local notation "jU(" e ")" => right Dp p.val ξ(e) FU
local notation "bU(" e ")" => RingHom.comp jU(e) (algebraMap P'' FU)
local notation "MU(" e ")" => jointIdeal p.val ξ(e) iU(e) jU(e) (RingHom.ker (U.primeFactorAug p))

local notation "VtoW" =>
  PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J
local notation "WtoU" =>
  PresentationMap W.toAmbient W.toPresentation.J U.toAmbient U.toPresentation.J

/-- A substitution of finite presentations extends uniquely to a δ-map
of the closed pairs over A_inf. In particular an error term divisible
by h in an equation is allowed. -/
theorem exists_substitution (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := (β(hε)).toAlgebra
    letI := DeltaRing.qDeRham p.val
    letI := (factorBase p V).toAlgebra
    letI := primeCompletionDelta p EV
    letI := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
    letI := (factorBase p W).toAlgebra
    letI := primeCompletionDelta p EW
    letI := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
    ∃! g : DV(hε) →+* DW(hε), IsDeltaMap p.val g ∧ g.comp iV(hε) = iW(hε) ∧
      g.comp bV(hε) = (bW(hε)).comp f.toRingHom ∧ MV(hε) ≤ (MW(hε)).comap g := by
  let := (β(hε)).toAlgebra
  let := DeltaRing.qDeRham p.val
  let := (factorBase p V).toAlgebra
  let := primeCompletionDelta p EV
  let := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
  let := (factorBase p W).toAlgebra
  let := primeCompletionDelta p EW
  let := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
  let := V.toAmbient.deltaRing p
  let := W.toAmbient.deltaRing p
  obtain ⟨hl, hr, _, hh⟩ := period_scalars p C ε W hε
  have hb : IsDeltaMap p.val ((bW(hε)).comp f.toRingHom) :=
    (hr.comp (factor_delta p W)).comp (presentation_delta p f)
  have he : (bW(hε)).comp f.toRingHom (algebraMap S P h) = iW(hε) μ := by
    rw [RingHom.comp_apply, f.over]
    exact hh
  have hx (s : V.indices) : (bW(hε)).comp f.toRingHom (V.x s) ∈ MW(hε) := by
    have hs : V.x s ∈ V.toPresentation.J := by
      rw [Presentation.J, ← V.generates]
      exact Ideal.subset_span (Set.mem_range_self s)
    exact period_carries p C ε W hε hw (f.carries (Ideal.mem_sup_left hs))
  exact period_presentation_universal p C ε V hε hv iW(hε) ((bW(hε)).comp f.toRingHom)
    MW(hε) (period_qPD p C ε W hε hw) hl hb he
    (le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))) hx

/-- The induced substitution on degreewise period envelopes. -/
def substitution (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := (factorBase p W).toAlgebra
    DV(hε) →+* DW(hε) :=
  (exists_substitution p C ε V W hε hv hw f).exists.choose

/-- The induced substitution respects the period δ-map, the presentation
map on coefficients, and the closed ideals. -/
theorem substitution_spec (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := (β(hε)).toAlgebra
    letI := DeltaRing.qDeRham p.val
    letI := (factorBase p V).toAlgebra
    letI := primeCompletionDelta p EV
    letI := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
    letI := (factorBase p W).toAlgebra
    letI := primeCompletionDelta p EW
    letI := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
    let g := substitution p C ε V W hε hv hw f
    IsDeltaMap p.val g ∧ g.comp iV(hε) = iW(hε) ∧
      g.comp bV(hε) = (bW(hε)).comp f.toRingHom ∧ MV(hε) ≤ (MW(hε)).comap g :=
  (exists_substitution p C ε V W hε hv hw f).exists.choose_spec

/-- Identities induce identities. -/
theorem substitution_id (hε : IsRootSystem p.val C ε) (hv : V.indices.Finite) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    substitution p C ε V V hε hv hv (PresentationMap.id _ _) = RingHom.id DV(hε) := by
  let := (β(hε)).toAlgebra
  let := DeltaRing.qDeRham p.val
  let := (factorBase p V).toAlgebra
  let := primeCompletionDelta p EV
  let := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
  refine (exists_substitution p C ε V V hε hv hv (PresentationMap.id _ _)).unique
    (substitution_spec p C ε V V hε hv hv _) ⟨isDeltaMap_id _ _, rfl, ?_, le_rfl⟩
  refine RingHom.ext fun x => ?_
  change bV(hε) x = bV(hε) ((PreLambdaHom.id V.lambda).toRingHom x)
  rw [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]

/-- Composing substitutions of presentations gives the composite on period
envelopes. This applies to every compatible system of finite setups. -/
theorem substitution_comp (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (hu : U.indices.Finite)
    (g : WtoU) (f : VtoW) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := (factorBase p W).toAlgebra
    letI := (factorBase p U).toAlgebra
    substitution p C ε V U hε hv hu (g.comp f) =
      (substitution p C ε W U hε hw hu g).comp (substitution p C ε V W hε hv hw f) := by
  let := (β(hε)).toAlgebra
  let := DeltaRing.qDeRham p.val
  let := (factorBase p V).toAlgebra
  let := primeCompletionDelta p EV
  let := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
  let := (factorBase p W).toAlgebra
  let := primeCompletionDelta p EW
  let := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
  let := (factorBase p U).toAlgebra
  let := primeCompletionDelta p EU
  let := tensorDelta Dp p.val ξ(hε) FU δβ(hε) (factorBase_delta p U)
  obtain ⟨hf, hfl, hfr, hfK⟩ := substitution_spec p C ε V W hε hv hw f
  obtain ⟨hg, hgl, hgr, hgK⟩ := substitution_spec p C ε W U hε hw hu g
  apply (exists_substitution p C ε V U hε hv hu (g.comp f)).unique
    (substitution_spec p C ε V U hε hv hu _)
  refine ⟨hg.comp hf, ?_, ?_, fun _ hx => hgK (hfK hx)⟩
  · rw [RingHom.comp_assoc, hfl, hgl]
  · rw [RingHom.comp_assoc, hfr, ← RingHom.comp_assoc, hgr]
    refine RingHom.ext fun x => ?_
    change bU(hε) (g.toRingHom (f.toRingHom x)) =
      bU(hε) ((g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x)
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

/-- Substituting in an equation carries every δ-iterate of its fraction to
the corresponding iterate of the fraction of the substituted equation. -/
theorem substitution_generator (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) (s : V.indices) (n : ℕ) :
    letI := (β(hε)).toAlgebra
    letI := DeltaRing.qDeRham p.val
    letI := (factorBase p V).toAlgebra
    letI := primeCompletionDelta p EV
    letI := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
    letI := (factorBase p W).toAlgebra
    letI := primeCompletionDelta p EW
    letI := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
    let g := substitution p C ε V W hε hv hw f
    let t := bW(hε) (f.toRingHom (V.x s))
    g (jV(hε) (algebraMap EV (AdicCompletion (primeIdeal p EV) EV)
      ((delta p.val)^[n] (V.generator p s)))) =
        (delta p.val)^[n] (QCrys.gamma p.val (iW(hε) uε) t + delta p.val t) := by
  let := (β(hε)).toAlgebra
  let := DeltaRing.qDeRham p.val
  let := (factorBase p V).toAlgebra
  let := primeCompletionDelta p EV
  let := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
  let := (factorBase p W).toAlgebra
  let := primeCompletionDelta p EW
  let := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
  intro g t
  obtain ⟨hg, hl, hb, _⟩ := substitution_spec p C ε V W hε hv hw f
  have hr := (period_qPD p C ε W hε hw).2.2.1
  have hv' := period_scalars p C ε V hε
  have hq : (g.comp jV(hε)) (algebraMap P FV (algebraMap S P Polynomial.X)) = iW(hε) uε := by
    have he : factorBase p V qₚ = algebraMap P FV (algebraMap S P Polynomial.X) := by
      rw [factorBase, RingHom.comp_apply, ambientBase_q]
      exact (primeCompletionMap p (A := CommAlgCat.of P P) (A' := EV) (Algebra.ofId P EV)).commutes _
    rw [← he, RingHom.comp_apply, ← RingHom.comp_apply (jV(hε)), ← hv'.2.2.1,
      RingHom.comp_apply, periodPadicBase_q]
    exact RingHom.congr_fun hl _
  have ht : (g.comp jV(hε)) (algebraMap P FV (V.x s)) = t := RingHom.congr_fun hb _
  have hi := generator_image p V (g.comp jV(hε)) (hg.comp hv'.2.1) _ hq hr s n
  dsimp only at hi
  rw [ht] at hi
  exact hi

end Masullo.ADII.Scholze.PeriodEnvelope
