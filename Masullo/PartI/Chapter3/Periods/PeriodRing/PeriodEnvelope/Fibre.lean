module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Augmentation

/-!
# The common quotient after period base change

ADII Theorem 9.2.1, p. 24, and Complete Theorem I.3.5.3.1, p. 102.
Both closed ideals are kernels of the augmentation to the p-adic
completion of 𝒪 ⊗[ℤ] (R/h). The map on the base is Fontaine's θ.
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
local instance factFibre : Fact p.val.Prime := ⟨p.property⟩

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


local notation "R₀" => R ⧸ level (algebraMap S R h) 1
local notation "W" => AdicCompletion (Ideal.span {(p.val : R₀)}) R₀
local notation "v₀" => RingHom.comp (Ideal.Quotient.mk (level (algebraMap S R h) 1)) V.ε.toRingHom
local notation "O" => valuationRing C
local notation "θ" => WittVector.fontaineTheta O p.val
local notation "U" => O ⊗[ℤ] R₀
local notation "T" => AdicCompletion (Ideal.span {(p.val : U)}) U
local notation "l" => RingHom.comp (algebraMap U T)
  (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := O) (B := R₀))
local notation "r" => RingHom.comp (algebraMap U T)
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := O) (B := R₀)))

private theorem closed_zero {D : Type*} [CommRing D] (I : Ideal D) [IsHausdorff I D] :
    close I ⊥ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  apply Ideal.mem_bot.mpr
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  simpa only [bot_sup_eq] using Ideal.mem_iInf.mp hx n

private theorem theta_xi (hε : IsRootSystem p.val C ε) : θ ξ(hε) = 0 := by
  rw [← RingHom.mem_ker, (fontaineTheta_ker p.val C ε hε).2]
  exact Ideal.mem_span_singleton_self _

private theorem beta_mem (hε : IsRootSystem p.val C ε) :
    β(hε) PowerSeries.X ∈ Ideal.span {ξ(hε)} := by
  rw [periodPadicBase_X]
  exact Ideal.mem_span_singleton.mpr ⟨_, (xi_spec p.val C ε hε).symm⟩

private theorem exists_augmentation (hε : IsRootSystem p.val C ε) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    ∃ f : D₁(hε) →+* T, M₁(hε) ≤ RingHom.ker f ∧ f.comp l₁(hε) = (l).comp θ ∧
      f.comp ((r₁(hε)).comp (algebraMap P F)) = (r).comp v₀ := by
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  have := padic_complete p.val U
  obtain ⟨b, hb⟩ := padic_lift p.val r
  let a := (l).comp θ
  let d := b.comp (V.primeFactorAug p)
  have hx : a ξ(hε) = 0 := by rw [RingHom.comp_apply, theta_xi, map_zero]
  have ht : IsAdicComplete (Ideal.span {(p.val : T), a ξ(hε)}) T := by
    rw [hx, Ideal.span_pair_zero]
    exact padic_complete p.val U
  have he : a.comp β(hε) = d.comp (factorBase p V) := by
    rw [factorBase, ← RingHom.comp_assoc]
    apply agree p β(hε) a _ ξ(hε) ht.toIsHausdorff (beta_mem p C ε hε)
    have hz : θ (β(hε) PowerSeries.X) = 0 := RingHom.mem_ker.mp (by
      rw [(fontaineTheta_ker p.val C ε hε).2]
      exact beta_mem p C ε hε)
    change b (V.primeFactorAug p (coeff p V (parameter Ph))) = l (θ (β(hε) PowerSeries.X))
    have hc : coeff p V (parameter Ph) = parameter F :=
      (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes _
    rw [hc, factorAug_h, hz, map_zero, map_zero]
  obtain ⟨f, ha, hd⟩ := tensor_lift_zero Dp p.val ξ(hε) a d he hx
  refine ⟨f, ?_, ha, ?_⟩
  · change M₁(hε) ≤ (⊥ : Ideal T).comap f
    rw [jointIdeal_le_iff p.val ξ(hε) l₁(hε) r₁(hε) L f a ha ⊥
      (closed_zero (Ideal.span {(p.val : T), a ξ(hε)})), hd]
    refine ⟨Ideal.mem_bot.mpr hx, fun x hx' => ?_⟩
    change b (V.primeFactorAug p x) = 0
    rw [RingHom.mem_ker.mp hx', map_zero]
  · rw [← RingHom.comp_assoc, hd]
    change (b.comp (V.primeFactorAug p)).comp (algebraMap P F) = _
    rw [RingHom.comp_assoc, factorAug_coeff, ← RingHom.comp_assoc, hb]

private theorem factor_quotient (hε : IsRootSystem p.val C ε) :
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    ∀ f : D₁(hε) →+* T, M₁(hε) ≤ RingHom.ker f → f.comp l₁(hε) = (l).comp θ →
      f.comp ((r₁(hε)).comp (algebraMap P F)) = (r).comp v₀ →
      Function.Surjective f ∧ RingHom.ker f = M₁(hε) := by
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  intro f hf hi hj
  have := complete Dp p.val ξ(hε) F
  have hx : l₁(hε) ξ(hε) ∈ M₁(hε) :=
    le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hk : L ≤ (M₁(hε)).comap r₁(hε) :=
    fun _ h => le_close _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h))
  obtain ⟨hθ, hker⟩ := fontaineTheta_ker p.val C ε hε
  refine fibre_quotient p.val θ v₀ hθ (Ideal.Quotient.mk_surjective.comp V.onto)
    ξ(hε) hker l₁(hε) ((r₁(hε)).comp (algebraMap P F)) M₁(hε) (close_close _ _) hx ?_
      f hf hi hj ?_
  · intro x h
    apply hk
    rw [RingHom.mem_ker, ← RingHom.comp_apply, factorAug_coeff, RingHom.comp_apply,
      RingHom.mem_ker.mp h, map_zero]
  · intro π g hg gl gr
    have := closed_quotient_complete p.val (l₁(hε) ξ(hε)) M₁(hε) (close_close _ _) hx
    have hs : IsHausdorff (Ideal.span {(p.val : D₁(hε) ⧸ M₁(hε)), (π.comp l₁(hε)) ξ(hε)})
        (D₁(hε) ⧸ M₁(hε)) := by
      rw [RingHom.comp_apply, show π (l₁(hε) ξ(hε)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        Ideal.span_pair_zero]
      infer_instance
    apply hom_ext Dp p.val ξ(hε) F (π.comp l₁(hε)) gl rfl
    apply factorAug_ext p V
    · exact fun _ h => hg (hk h)
    · exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hk h)
    · exact gr

private theorem ambient_quotient (hε : IsRootSystem p.val C ε) :
    letI := (β(hε)).toAlgebra
    letI := (ambientBase p P).toAlgebra
    ∀ f : D₀(hε) →+* T, M₀(hε) ≤ RingHom.ker f → f.comp l₀(hε) = (l).comp θ →
      f.comp ((r₀(hε)).comp (algebraMap P Ph)) = (r).comp v₀ →
      Function.Surjective f ∧ RingHom.ker f = M₀(hε) := by
  let := (β(hε)).toAlgebra
  let := (ambientBase p P).toAlgebra
  intro f hf hi hj
  have := complete Dp p.val ξ(hε) Ph
  have hx : l₀(hε) ξ(hε) ∈ M₀(hε) :=
    le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hh : r₀(hε) (parameter Ph) ∈ M₀(hε) := by
    have he : r₀(hε) (parameter Ph) = l₀(hε) (β(hε) PowerSeries.X) := by
      rw [← ambientBase_X]
      exact RingHom.congr_fun (balance Dp p.val ξ(hε) Ph).symm PowerSeries.X
    rw [he]
    exact Ideal.mem_of_dvd _ (map_dvd l₀(hε) (Ideal.mem_span_singleton.mp
      (beta_mem p C ε hε))) hx
  obtain ⟨hθ, hker⟩ := fontaineTheta_ker p.val C ε hε
  refine fibre_quotient p.val θ v₀ hθ (Ideal.Quotient.mk_surjective.comp V.onto)
    ξ(hε) hker l₀(hε) ((r₀(hε)).comp (algebraMap P Ph)) M₀(hε) (close_close _ _) hx ?_
      f hf hi hj ?_
  · rw [special_kernel, Presentation.a, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    exact ⟨fun _ h => le_close _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h)), hh⟩
  · intro π g _ gl gr
    have := closed_quotient_complete p.val (l₀(hε) ξ(hε)) M₀(hε) (close_close _ _) hx
    have hs : IsHausdorff (Ideal.span {(p.val : D₀(hε) ⧸ M₀(hε)), (π.comp l₀(hε)) ξ(hε)})
        (D₀(hε) ⧸ M₀(hε)) := by
      rw [RingHom.comp_apply, show π (l₀(hε) ξ(hε)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        Ideal.span_pair_zero]
      infer_instance
    apply hom_ext Dp p.val ξ(hε) Ph (π.comp l₀(hε)) gl rfl
    exact ambient_zero_ext p gr (Ideal.Quotient.eq_zero_iff_mem.mpr hh)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The closed equation ideal
and the closed q-PD ideal are the exact kernels of the two surjections
onto the p-completion of 𝒪 ⊗[ℤ] (R/h). The canonical ambient map commutes
with these augmentations, with θ on the left and the presentation on P. -/
theorem period_augmentation (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := (β(hε)).toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    ∃ f : D₁(hε) →+* T, Function.Surjective f ∧ RingHom.ker f = M₁(hε) ∧
      Function.Surjective (f.comp ι(hε)) ∧ RingHom.ker (f.comp ι(hε)) = M₀(hε) ∧
      f.comp l₁(hε) = (l).comp θ ∧ f.comp ((r₁(hε)).comp (algebraMap P F)) = (r).comp v₀ := by
  let := (β(hε)).toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  obtain ⟨f, hf, hi, hj⟩ := exists_augmentation p C ε V hε
  obtain ⟨hs, hk⟩ := factor_quotient p C ε V hε f hf hi hj
  refine ⟨f, hs, hk, ?_⟩
  obtain ⟨_, hl, hr⟩ := ambientMap_spec p V ξ(hε) β(hε) δβ(hε)
  have h₀ : M₀(hε) ≤ RingHom.ker (f.comp ι(hε)) :=
    fun _ h => hf (ambientMap_ideal p V ξ(hε) β(hε) δβ(hε) hfin h)
  have hi₀ : (f.comp ι(hε)).comp l₀(hε) = (l).comp θ := by
    rw [RingHom.comp_assoc, hl, hi]
  have hj₀ : (f.comp ι(hε)).comp ((r₀(hε)).comp (algebraMap P Ph)) = (r).comp v₀ := by
    have hc : (coeff p V).comp (algebraMap P Ph) = algebraMap P F :=
      RingHom.ext fun x => (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes x
    rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ r₀(hε), hr, RingHom.comp_assoc, hc, hj]
  obtain ⟨hs₀, hk₀⟩ := ambient_quotient p C ε V hε _ h₀ hi₀ hj₀
  exact ⟨hs₀, hk₀, hi, hj⟩

/-- The map of pairs defining the period adjunction induces an isomorphism
on their quotients. In particular its inverse image of the q-PD ideal is
exactly the closed ideal of the original equations and ξ. -/
theorem period_quotient (hε : IsRootSystem p.val C ε) (hfin : V.indices.Finite) :
    letI := (β(hε)).toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    (M₁(hε)).comap ι(hε) = M₀(hε) ∧
      ∃ e : D₀(hε) ⧸ M₀(hε) ≃+* D₁(hε) ⧸ M₁(hε),
        ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ι(hε) x) := by
  let := (β(hε)).toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  obtain ⟨f, hs, hk, hs₀, hk₀, _⟩ := period_augmentation p C ε V hε hfin
  rw [← hk, ← hk₀]
  let e₀ := RingHom.quotientKerEquivOfSurjective hs₀
  let e₁ := RingHom.quotientKerEquivOfSurjective hs
  refine ⟨rfl, e₀.trans e₁.symm, fun x => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
  exact (RingHom.quotientKerEquivOfSurjective_apply_mk hs₀ x).trans
    (RingHom.quotientKerEquivOfSurjective_apply_mk hs (ι(hε) x)).symm

end Masullo.ADII.Scholze.PeriodEnvelope
