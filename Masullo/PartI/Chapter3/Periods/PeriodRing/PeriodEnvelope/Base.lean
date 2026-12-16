module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Tensor
public import TauCeti.RingTheory.Prismatic.QDeRham
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology

/-! ADII Proposition 4.2.1, p. 8 and Theorem 9.2.1, p. 24.
The power series base of the two completed algebras in the q-PD adjunction.
The scalar maps are constructed from the polynomial coefficient maps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes)

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "m" => Ideal.span ({(p.val : S), h} : Set S)
local notation "C₀" => AdicCompletion m S

local instance factBase : Fact p.val.Prime := ⟨p.property⟩

section Polynomial

@[instance_reducible] private def polyDelta : DeltaRing p.val S :=
  empty_setup.choose.toAmbient.deltaRing p

private theorem delta_polynomial {T : Type*} [CommRing T] [DeltaRing p.val T]
    (hp : IsRegular (p.val : T)) (f : S →+* T)
    (hf : DeltaRing.frobenius p.val T (f Polynomial.X) = f Polynomial.X ^ p.val) :
    letI := polyDelta p
    IsDeltaMap p.val f := by
  let := polyDelta p
  rw [isDeltaMap_iff_comp_frobenius hp]
  apply Polynomial.ringHom_ext
  · intro a
    rw [show (Polynomial.C a : S) = (a : S) from eq_intCast Polynomial.C a, map_intCast,
      map_intCast]
  · have he : DeltaRing.frobenius p.val S Polynomial.X = Polynomial.X ^ p.val := by
      exact (empty_setup.choose.toAmbient.frobenius_deltaRing p Polynomial.X).trans
        (empty_setup.choose.adams_q _ p.property.ne_zero)
    rw [RingHom.comp_apply, RingHom.comp_apply, he, map_pow, hf]

private def baseEquiv : C₀ ≃+* Dp := (prime_base_powerSeries p).choose

private theorem baseEquiv_q : baseEquiv p (algebraMap S C₀ Polynomial.X) = qₚ :=
  (prime_base_powerSeries p).choose_spec

private theorem delta_baseEquiv :
    letI := polyDelta p
    letI := DeltaRing.adicCompletion (show (p.val : S) ∈ m from Ideal.subset_span (Set.mem_insert _ _))
    letI := DeltaRing.qDeRham p.val
    IsDeltaMap p.val (baseEquiv p).symm.toRingHom := by
  let := polyDelta p
  have hp : (p.val : S) ∈ m := Ideal.subset_span (Set.mem_insert _ _)
  let := DeltaRing.adicCompletion hp
  let := DeltaRing.qDeRham p.val
  let e := baseEquiv p
  let J := (m).map (algebraMap S C₀)
  have hm : (m).FG := Submodule.fg_span (Set.toFinite _)
  have hc : IsAdicComplete (J.map e) Dp :=
    (IsAdicComplete.congr_ringEquiv J e).mpr (AdicCompletion.isAdicComplete_self _ hm)
  have he : IsDeltaMap p.val e.toRingHom := by
    apply delta_ext hm hp _ (J := J.map e) (Ideal.le_comap_map (f := e) (I := J))
    have hr : (p.val : Dp) ≠ 0 := by
      intro h0
      have hc' := congrArg PowerSeries.constantCoeff h0
      rw [map_natCast, map_zero] at hc'
      exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hc'
    apply delta_polynomial p (IsRegular.of_ne_zero hr)
    change DeltaRing.frobenius p.val Dp (baseEquiv p (algebraMap S C₀ Polynomial.X)) =
      baseEquiv p (algebraMap S C₀ Polynomial.X) ^ p.val
    rw [baseEquiv_q, frobenius_one_add_X_qDeRham]
  apply (he.comp_iff_of_surjective e.surjective).mp
  have hi : (baseEquiv p).symm.toRingHom.comp e.toRingHom = RingHom.id C₀ :=
    RingHom.ext e.symm_apply_apply
  rw [hi]
  exact isDeltaMap_id _ _

end Polynomial

section AmbientBase

variable (P : Type u) [CommRing P] [Algebra S P]
local notation "P₀" => CommAlgCat.of P P
local notation "Ph" => primeCompletion p P₀
local notation "iP" => RingHom.comp (algebraMap P Ph) (algebraMap S P)
local notation "J₀" => Ideal.map iP m

private theorem ambient_complete : IsAdicComplete J₀ Ph := by
  have he : (m).map (algebraMap S P) = primeIdeal p P₀ := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  rw [← Ideal.map_map, he]
  exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span (Set.toFinite _))

/-- The actual map from the p-adic Taylor ring to the (p,h)-completed
ambient ring of the presentation. -/
def ambientBase : Dp →+* Ph :=
  letI := ambient_complete p P
  (AdicCompletion.liftOfComplete iP (I := m) (J := J₀) le_rfl).comp (baseEquiv p).symm.toRingHom

/-- The completed scalar map sends the q-coordinate to the original q. -/
theorem ambientBase_q :
    ambientBase p P qₚ = algebraMap P Ph (algebraMap S P Polynomial.X) := by
  have := ambient_complete p P
  rw [ambientBase, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    ← baseEquiv_q p, RingEquiv.symm_apply_apply, AdicCompletion.liftOfComplete_algebraMap]
  rfl

/-- The series variable is the parameter h of the ambient completion. -/
theorem ambientBase_X : ambientBase p P PowerSeries.X = parameter Ph := by
  have he := ambientBase_q p P
  rw [map_add, map_one] at he
  rw [parameter, h, map_sub, map_one, map_sub, map_one, ← he, add_sub_cancel_left]

variable {P}


/-- The ambient scalar map preserves δ for the Adams operation of the
given Λ-algebra and the q-de Rham δ-structure on the power series. -/
theorem ambientBase_delta (L : Ambient P) :
    letI := DeltaRing.qDeRham p.val
    letI := L.deltaRing p
    letI := primeCompletionDelta p P₀
    IsDeltaMap p.val (ambientBase p P) := by
  let := DeltaRing.qDeRham p.val
  let := L.deltaRing p
  let := primeCompletionDelta p P₀
  let := polyDelta p
  have hp : (p.val : S) ∈ m := Ideal.subset_span (Set.mem_insert _ _)
  let := DeltaRing.adicCompletion hp
  have := ambient_complete p P
  have h₁ : IsDeltaMap p.val (algebraMap S P) :=
    delta_polynomial p (L.prime_regular p) _ ((L.frobenius_deltaRing p _).trans
      (L.adams_q _ p.property.ne_zero))
  have h₂ : IsDeltaMap p.val (algebraMap P Ph) :=
    delta_of (show (p.val : P) ∈ primeIdeal p P₀ from Ideal.subset_span (Set.mem_insert _ _))
  exact (delta_lift (Submodule.fg_span (Set.toFinite _)) hp (h₂.comp h₁)
    (J := J₀) le_rfl).comp (delta_baseEquiv p)

variable {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)

local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E

/-- The completed map from the ambient ring to the original p-factor. -/
@[expose] def coeff : Ph →+* F :=
  (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).toRingHom

/-- Scalar extension on the original p-factor factors through the ambient map. -/
@[expose] def factorBase : Dp →+* F := (coeff p V).comp (ambientBase p P)

/-- The Taylor variable maps to the p-factor's original parameter. -/
theorem factorBase_X : factorBase p V PowerSeries.X = parameter F := by
  rw [factorBase, RingHom.comp_apply, ambientBase_X]
  exact (primeCompletionMap p (A := P₀) (A' := E) (Algebra.ofId P E)).commutes _

/-- The p-factor scalar map preserves δ. -/
theorem factorBase_delta :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    IsDeltaMap p.val (factorBase p V) := by
  let := DeltaRing.qDeRham p.val
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p P₀
  let := primeCompletionDelta p E
  exact (V.primeFactor_coeff_isDeltaMap p).comp (ambientBase_delta p V.toAmbient)

end AmbientBase
end Masullo.ADII.Scholze.PeriodEnvelope
