module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Maps
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! ADII Theorem 9.2.1 and Complete Theorem I.3.5.3.1, p. 102.
Substitutions on period envelopes agree with completed scalar extension
of the substitutions between the original p-factors. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

attribute [local instance] periodDeltaRing
local notation "S" => Polynomial ℤ
variable (p : Nat.Primes)
local instance factNaturality : Fact p.val.Prime := ⟨p.property⟩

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

local notation "VtoW" =>
  PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J
local notation "LV" => RingHom.ker (V.primeFactorAug p)
local notation "LW" => RingHom.ker (W.primeFactorAug p)
local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀

section Before

/-- The substitution between the p-factors is a δ-map over the entire
Taylor base, uniquely determined by the given map of presentations. -/
theorem exists_factorSubstitution (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := primeCompletionDelta p EV
    letI := primeCompletionDelta p EW
    ∃! g : FV →+* FW, IsDeltaMap p.val g ∧ g.comp (factorBase p V) = factorBase p W ∧
      g.comp (algebraMap P FV) = (algebraMap P' FW).comp f.toRingHom ∧ LV ≤ (LW).comap g := by
  let := primeCompletionDelta p EV
  let := primeCompletionDelta p EW
  let := V.toAmbient.deltaRing p
  let := W.toAmbient.deltaRing p
  let := primeCompletionDelta p P₀
  let b := (algebraMap P' FW).comp f.toRingHom
  let I := primeIdeal p FW
  have hb : IsDeltaMap p.val b := (factor_delta p W).comp (presentation_delta p f)
  have hc : IsAdicComplete I FW := by
    have ht := AdicCompletion.isAdicComplete_self (primeIdeal p EW) (Submodule.fg_span (Set.toFinite _))
    rw [primeIdeal, Ideal.map_span, Set.image_pair, map_natCast] at ht
    exact ht
  have hh : b (algebraMap S P h) = parameter FW := by rw [RingHom.comp_apply, f.over]; rfl
  have hm : b (algebraMap S P h) ∈ I := by
    rw [hh]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨a, ha, he, hu⟩ := extend_ambient p V.toAmbient (I := I)
    (Ideal.subset_span (Set.mem_insert _ _)) b hb hm
  have hcV : (coeff p V).comp (algebraMap P Ph) = algebraMap P FV :=
    RingHom.ext (primeCompletionMap p (A := P₀) (A' := EV) (Algebra.ofId P EV)).commutes
  have ha' : a (parameter Ph) = parameter FW := (RingHom.congr_fun he _).trans hh
  have hq : b (algebraMap S P Polynomial.X) = algebraMap P' FW (algebraMap S P' Polynomial.X) := by
    rw [RingHom.comp_apply, f.over]
  obtain ⟨hr, hK, hn, hγ, hcl⟩ := W.primeFactor_qPD p hw
  have hk : V.toPresentation.a ≤ (LW).comap b :=
    fun _ hx => hK (Ideal.mem_map_of_mem _ (f.carries hx))
  have hmap : (factorBase p W) = a.comp (ambientBase p P) := by
    apply agree p (factorBase p W) (RingHom.id FW) a (parameter FW) hc.toIsHausdorff
    · rw [factorBase_X]
      exact Ideal.mem_span_singleton_self _
    · rw [factorBase_X]
      exact ha'
  have hex := V.primeFactor_universal p hv FW LW a ha
  dsimp only at hex
  rw [he, hh, hq] at hex
  obtain ⟨g, ⟨hg, hg₁, hg₂⟩, hg₃⟩ := hex hc hcl hr hn hγ hk
  change g.comp (coeff p V) = a at hg₁
  refine ⟨g, ⟨hg, ?_, ?_, hg₂⟩, ?_⟩
  · rw [hmap, factorBase, ← RingHom.comp_assoc, hg₁]
  · rw [← hcV, ← RingHom.comp_assoc, hg₁, he]
  · rintro k ⟨hδ, _, hkb, hkK⟩
    refine hg₃ k ⟨hδ, hu (k.comp (coeff p V)) ?_, hkK⟩
    rw [RingHom.comp_assoc, hcV, hkb]

/-- The canonical map between the original completed p-factors. -/
def factorSubstitution (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    FV →+* FW :=
  (exists_factorSubstitution p V W hv hw f).exists.choose

/-- Equations characterizing the p-factor substitution before period base change. -/
theorem factorSubstitution_spec (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := primeCompletionDelta p EV
    letI := primeCompletionDelta p EW
    let g := factorSubstitution p V W hv hw f
    IsDeltaMap p.val g ∧ g.comp (factorBase p V) = factorBase p W ∧
      g.comp (algebraMap P FV) = (algebraMap P' FW).comp f.toRingHom ∧ LV ≤ (LW).comap g :=
  (exists_factorSubstitution p V W hv hw f).exists.choose_spec

end Before

section After

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A substitution on the
period envelope restricts on the whole completed p-factor to the
original substitution, with the identity on A_inf. -/
theorem substitution_baseChange (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := (factorBase p W).toAlgebra
    let g := substitution p C ε V W hε hv hw f
    g.comp iV(hε) = iW(hε) ∧
      g.comp jV(hε) = (jW(hε)).comp (factorSubstitution p V W hv hw f) := by
  let := (β(hε)).toAlgebra
  let := DeltaRing.qDeRham p.val
  let := (factorBase p V).toAlgebra
  let := primeCompletionDelta p EV
  let := tensorDelta Dp p.val ξ(hε) FV δβ(hε) (factorBase_delta p V)
  let := (factorBase p W).toAlgebra
  let := primeCompletionDelta p EW
  let := tensorDelta Dp p.val ξ(hε) FW δβ(hε) (factorBase_delta p W)
  let g := substitution p C ε V W hε hv hw f
  let k := factorSubstitution p V W hv hw f
  obtain ⟨hk, hkb, hkc, hkI⟩ := factorSubstitution_spec p V W hv hw f
  obtain ⟨hi, hj, hbal, _⟩ := period_scalars p C ε W hε
  have hc := complete Dp p.val ξ(hε) FW
  have he : (iW(hε)).comp β(hε) = ((jW(hε)).comp k).comp (factorBase p V) := by
    rw [RingHom.comp_assoc, hkb, hbal]
  obtain ⟨d, ⟨hd, hdi, hdj⟩, _⟩ := tensor_universal Dp p.val ξ(hε) FV δβ(hε)
    (factorBase_delta p V) iW(hε) ((jW(hε)).comp k) hi (hj.comp hk) he
  have hdc : d.comp bV(hε) = (bW(hε)).comp f.toRingHom := by
    rw [← RingHom.comp_assoc, hdj, RingHom.comp_assoc, hkc, RingHom.comp_assoc]
  have hdI : MV(hε) ≤ (MW(hε)).comap d := by
    rw [jointIdeal_le_iff _ _ _ _ _ d iW(hε) hdi MW(hε) (close_close _ _), hdj]
    refine ⟨le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)), ?_⟩
    exact fun _ h => le_close _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem jW(hε) (hkI h)))
  have hdg : d = g := (exists_substitution p C ε V W hε hv hw f).unique
    ⟨hd, hdi, hdc, hdI⟩ (substitution_spec p C ε V W hε hv hw f)
  rw [hdg] at hdi hdj
  exact ⟨hdi, hdj⟩

/-- The completed substitution on the image of a pure tensor. -/
theorem substitution_tmul (hε : IsRootSystem p.val C ε)
    (hv : V.indices.Finite) (hw : W.indices.Finite) (f : VtoW) (a : Ainf) (z : FV) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := (factorBase p W).toAlgebra
    substitution p C ε V W hε hv hw f (algebraMap (Ainf ⊗[Dp] FV) DV(hε) (a ⊗ₜ[Dp] z)) =
      algebraMap (Ainf ⊗[Dp] FW) DW(hε) (a ⊗ₜ[Dp] factorSubstitution p V W hv hw f z) := by
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := (factorBase p W).toAlgebra
  let g := substitution p C ε V W hε hv hw f
  obtain ⟨hi, hj⟩ := substitution_baseChange p C ε V W hε hv hw f
  have he : algebraMap (Ainf ⊗[Dp] FV) DV(hε) (a ⊗ₜ[Dp] z) = iV(hε) a * jV(hε) z := by
    change _ = algebraMap _ DV(hε) (a ⊗ₜ[Dp] (1 : FV)) * algebraMap _ DV(hε) ((1 : Ainf) ⊗ₜ[Dp] z)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [he, map_mul, ← RingHom.comp_apply, hi, ← RingHom.comp_apply g jV(hε), hj]
  let w := factorSubstitution p V W hv hw f z
  change algebraMap _ DW(hε) (a ⊗ₜ[Dp] (1 : FW)) * algebraMap _ DW(hε) ((1 : Ainf) ⊗ₜ[Dp] w) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end After

end Masullo.ADII.Scholze.PeriodEnvelope
