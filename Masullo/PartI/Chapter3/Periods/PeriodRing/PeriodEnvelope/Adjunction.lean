module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Base
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.NumberTheory.Padics.RingHoms

/-! ADII Theorem 9.2.1, p. 24, and Complete Theorem I.3.5.3.1, p. 102.
Extension across the p-factor after changing coefficients. The ideal on
the tensor product is the closure of the sum of the two extended ideals. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

section Ideals

variable {A B D T : Type*} [CommRing A] [CommRing B] [CommRing D] [CommRing T]

/-- Adic closure for the ideal I. -/
@[expose] def close (I L : Ideal D) : Ideal D := ⨅ n : ℕ, L ⊔ I ^ n

/-- The ideal of a completed pair, using both the new base equation ξ and
the old ideal L. -/
@[expose] def jointIdeal (p : ℕ) (ξ : A) (i : A →+* D) (j : B →+* D) (L : Ideal B) :
    Ideal D := close (Ideal.span {(p : D), i ξ}) (Ideal.span {i ξ} ⊔ L.map j)

/-- The conditions on a target pair in the completed adjunction of §4. -/
@[expose] def IsTarget (p : ℕ) [Fact p.Prime] [DeltaRing p T] (q x : T) (K : Ideal T) : Prop :=
  let I := Ideal.span {(p : T), x}
  IsAdicComplete I T ∧ close I K = K ∧ IsRegular (QCrys.qInteger q p) ∧
    K ≤ QCrys.frobeniusPreimageIdeal p q ∧ (∀ z ∈ K, QCrys.gamma p q z ∈ K)

/-- Closure contains the original ideal. -/
theorem le_close (I L : Ideal D) : L ≤ close I L := le_iInf fun _ => le_sup_left

/-- Adic closure is idempotent. -/
theorem close_close (I L : Ideal D) : close I (close I L) = close I L := by
  refine le_antisymm (le_iInf fun n => ?_) (le_close _ _)
  exact (iInf_le _ n).trans (sup_le (iInf_le _ n) le_sup_right)

/-- Testing a map against a closed ideal only requires the two sets of
generators, including ξ itself. -/
theorem jointIdeal_le_iff (p : ℕ) (ξ : A) (i : A →+* D) (j : B →+* D) (L : Ideal B)
    (f : D →+* T) (a : A →+* T) (hf : f.comp i = a) (K : Ideal T)
    (hc : close (Ideal.span {(p : T), a ξ}) K = K) :
    jointIdeal p ξ i j L ≤ K.comap f ↔ a ξ ∈ K ∧ L ≤ K.comap (f.comp j) := by
  let I := Ideal.span {(p : D), i ξ}
  let M := Ideal.span {i ξ} ⊔ L.map j
  have hm : M ≤ K.comap f ↔ a ξ ∈ K ∧ L ≤ K.comap (f.comp j) := by
    rw [← hf, show M = _ from rfl, sup_le_iff, Ideal.span_singleton_le_iff_mem,
      Ideal.map_le_iff_le_comap]
    rfl
  rw [← hm]
  refine ⟨fun h => (le_close I M).trans h, fun h x hx => ?_⟩
  have hi : I.map f = Ideal.span {(p : T), a ξ} := by
    rw [← hf, Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  rw [Ideal.mem_comap, ← hc, close, Ideal.mem_iInf]
  intro n
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  rw [map_add, ← hi, ← Ideal.map_pow]
  exact Submodule.add_mem_sup (h hy) (Ideal.mem_map_of_mem f hz)

/-- Transport the two inclusions of ideals of definition along any ring map. -/
theorem cofinal_map (p : ℕ) (x y : A)
    (h₁ : Ideal.span {(p : A), x} ≤ Ideal.span {(p : A), y})
    (h₂ : Ideal.span {(p : A), y} ^ p ≤ Ideal.span {(p : A), x}) (a : A →+* T) :
    Ideal.span {(p : T), a x} ≤ Ideal.span {(p : T), a y} ∧
    Ideal.span {(p : T), a y} ^ p ≤ Ideal.span {(p : T), a x} := by
  simpa only [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast] using
    And.intro (Ideal.map_mono (f := a) h₁) (Ideal.map_mono (f := a) h₂)

/-- The same target conditions hold for a cofinal smaller ideal of definition. -/
theorem IsTarget.restrict {p : ℕ} [Fact p.Prime] [DeltaRing p T] {q y : T} {K : Ideal T}
    (ht : IsTarget p q y K) {x : T}
    (h₁ : Ideal.span {(p : T), x} ≤ Ideal.span {(p : T), y})
    (h₂ : Ideal.span {(p : T), y} ^ p ≤ Ideal.span {(p : T), x}) :
    IsTarget p q x K := by
  have := ht.1
  refine ⟨IsAdicComplete.of_pow_le_of_pow_le ((pow_one _).le.trans h₁) h₂, ?_, ht.2.2⟩
  refine le_antisymm (le_trans ?_ ht.2.1.le) (le_close _ _)
  exact iInf_mono fun n => sup_le_sup_left (Ideal.pow_right_mono h₁ n) _

end Ideals

local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes)
local instance factAdjunction : Fact p.val.Prime := ⟨p.property⟩
variable {P : Type u} [CommRing P] [Algebra S P]
  {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "L" => RingHom.ker (V.primeFactorAug p)

section Restriction

variable {A T : Type*} [CommRing A] [CommRing T]

/-- Agreement on h forces agreement on D_p, including the p-adic constants.
Only separation for (p,ξ) is needed. -/
theorem agree (β : Dp →+* A) (a : A →+* T) (b : Ph →+* T) (ξ : A)
    (hc : IsHausdorff (Ideal.span {(p.val : T), a ξ}) T)
    (hμ : β PowerSeries.X ∈ Ideal.span {ξ})
    (hh : b (parameter Ph) = a (β PowerSeries.X)) :
    a.comp β = b.comp (ambientBase p P) := by
  let I := Ideal.span {(p.val : T), a ξ}
  have : IsHausdorff (Ideal.span {(p.val : T)}) T :=
    IsHausdorff.of_le (I := I) ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span (Set.mem_insert _ _)))
  apply PowerSeries.ringHom_ext_of_mem (I := I) (PadicInt.ringHom_eq_of_isHausdorff _ _)
  · rw [RingHom.comp_apply, RingHom.comp_apply, ambientBase_X, hh]
  · exact Ideal.mem_of_dvd _ (map_dvd a (Ideal.mem_span_singleton.mp hμ))
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

variable [DeltaRing p.val A] [DeltaRing p.val T]

/-- Restriction of the base change problem to §4. Mapping the individual
equations into K suffices, since h maps to a multiple of ξ. -/
theorem restrict_universal (hfin : V.indices.Finite) (β : Dp →+* A) (ξ : A)
    (hμ : β PowerSeries.X ∈ Ideal.span {ξ})
    (hcof : Ideal.span {(p.val : A), ξ} ^ p.val ≤ Ideal.span {(p.val : A), β PowerSeries.X})
    (a : A →+* T) (b : Ph →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a (β qₚ)) (a ξ) K)
    (hb : letI := V.toAmbient.deltaRing p
          letI := primeCompletionDelta p P₀
          IsDeltaMap p.val b)
    (hh : b (parameter Ph) = a (β PowerSeries.X))
    (hξ : a ξ ∈ K)
    (hx : ∀ s, b (algebraMap P Ph (V.x s)) ∈ K) :
    letI := primeCompletionDelta p E
    ∃! g : F →+* T, IsDeltaMap p.val g ∧ g.comp (coeff p V) = b ∧ L ≤ K.comap g := by
  let := primeCompletionDelta p E
  have hle : Ideal.span {(p.val : A), β PowerSeries.X} ≤ Ideal.span {(p.val : A), ξ} := by
    rw [Ideal.span_insert, Ideal.span_insert (p.val : A) {ξ}]
    exact sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hμ) _
  obtain ⟨h₁, h₂⟩ := cofinal_map p.val _ _ hle hcof a
  have ht' := ht.restrict h₁ h₂
  have hq : b (algebraMap P Ph (algebraMap S P Polynomial.X)) = a (β qₚ) := by
    rw [← ambientBase_q, ← RingHom.comp_apply, ← agree p β a b ξ ht.1.toIsHausdorff hμ hh]
    rfl
  have ha : V.toPresentation.a ≤ K.comap (b.comp (algebraMap P Ph)) := by
    rw [Presentation.a, Presentation.J, ← V.generates, sup_le_iff, Ideal.span_le,
      Ideal.span_singleton_le_iff_mem]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hx s
    · change b (parameter Ph) ∈ K
      rw [hh]
      exact Ideal.mem_of_dvd K (map_dvd a (Ideal.mem_span_singleton.mp hμ)) hξ
  have ht'' : IsTarget p.val (b (algebraMap P Ph (algebraMap S P Polynomial.X)))
      (b (parameter Ph)) K := by rwa [hq, hh]
  obtain ⟨hc, hcl, hr, hf, hg⟩ := ht''
  exact V.primeFactor_universal p hfin T K b hb hc hcl hr hf hg ha

end Restriction

section Change

variable {A T : Type*} [CommRing A] [DeltaRing p.val A] [CommRing T] [DeltaRing p.val T]
  (ξ : A)

local notation "D" => AdicCompletion (tensorIdeal Dp p.val ξ F) (A ⊗[Dp] F)
local notation "l₁" => left Dp p.val ξ F
local notation "r₁" => right Dp p.val ξ F

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The degreewise mapping
property after extension by β and (p,ξ)-adic completion. Existence and
uniqueness are for δ-maps preserving the closed extended ideal. -/
theorem baseChange_universal (β : Dp →+* A) (hfin : V.indices.Finite)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β)
    (hμ : β PowerSeries.X ∈ Ideal.span {ξ})
    (hcof : Ideal.span {(p.val : A), ξ} ^ p.val ≤ Ideal.span {(p.val : A), β PowerSeries.X})
    (a : A →+* T) (b : Ph →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a (β qₚ)) (a ξ) K)
    (ha : IsDeltaMap p.val a)
    (hb : letI := V.toAmbient.deltaRing p
          letI := primeCompletionDelta p P₀
          IsDeltaMap p.val b)
    (hh : b (parameter Ph) = a (β PowerSeries.X))
    (hξ : a ξ ∈ K)
    (hx : ∀ s, b (algebraMap P Ph (V.x s)) ∈ K) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := RingHom.toAlgebra β
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    ∃! f : D →+* T, IsDeltaMap p.val f ∧ f.comp l₁ = a ∧
      (f.comp r₁).comp (coeff p V) = b ∧ jointIdeal p.val ξ l₁ r₁ L ≤ K.comap f := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let : Algebra Dp A := RingHom.toAlgebra β
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
  have := ht.1
  obtain ⟨g, ⟨hg, hgb, hgK⟩, hu⟩ :=
    restrict_universal p V hfin β ξ hμ hcof a b K ht hb hh hξ hx
  have hbal : a.comp β = g.comp (factorBase p V) := by
    rw [factorBase, ← RingHom.comp_assoc, hgb]
    exact agree p β a b ξ ht.1.toIsHausdorff hμ hh
  obtain ⟨f, ⟨hf, hfa, hfg⟩, _⟩ :=
    tensor_universal Dp p.val ξ F hβ (factorBase_delta p V) a g ha hg hbal
  refine ⟨f, ⟨hf, hfa, by rw [hfg, hgb], ?_⟩, ?_⟩
  · rw [jointIdeal_le_iff p.val ξ l₁ r₁ L f a hfa K ht.2.1, hfg]
    exact ⟨hξ, hgK⟩
  · rintro k ⟨hk, hka, hkb, hkK⟩
    rw [jointIdeal_le_iff p.val ξ l₁ r₁ L k a hka K ht.2.1] at hkK
    have hr := (delta_factors Dp p.val ξ F hβ (factorBase_delta p V)).2
    exact hom_ext Dp p.val ξ F a hka hfa
      ((hu (k.comp r₁) ⟨hk.comp hr, hkb, hkK.2⟩).trans hfg.symm)

/-- Both factor maps see the same q. The h coordinate on the right is
the image of the power series variable under β. -/
theorem right_parameter (β : Dp →+* A) :
    letI : Algebra Dp A := RingHom.toAlgebra β
    letI := (factorBase p V).toAlgebra
    r₁ (parameter F) = l₁ (β PowerSeries.X) := by
  let : Algebra Dp A := RingHom.toAlgebra β
  let := (factorBase p V).toAlgebra
  rw [← factorBase_X]
  exact RingHom.congr_fun (balance Dp p.val ξ F).symm PowerSeries.X

/-- The presentation equations map into the new closed ideal. -/
theorem equations (β : Dp →+* A) (hfin : V.indices.Finite) :
    letI : Algebra Dp A := RingHom.toAlgebra β
    letI := (factorBase p V).toAlgebra
    ∀ s, r₁ (algebraMap P F (V.x s)) ∈ jointIdeal p.val ξ l₁ r₁ L := by
  let : Algebra Dp A := RingHom.toAlgebra β
  let := (factorBase p V).toAlgebra
  intro s
  have he : V.x s ∈ V.toPresentation.J := by
    rw [Presentation.J, ← V.generates]
    exact Ideal.subset_span (Set.mem_range_self s)
  have hk : algebraMap P F (V.x s) ∈ L :=
    (V.primeFactor_qPD p hfin).2.1 (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left he))
  exact le_close _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem r₁ hk))

end Change

end Masullo.ADII.Scholze.PeriodEnvelope
