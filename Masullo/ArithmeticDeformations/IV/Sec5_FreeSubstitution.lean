module

public import Masullo.ArithmeticDeformations.IV.Sec5_FreePD
public import TauCeti.RingTheory.DeltaRing.Basic
import Masullo.ArithmeticDeformations.IV.Sec5_FreeSubstitution_Imports

/-! ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).

Substitution on the free envelope uses a map of **completed** toric envelopes
on the coefficients. Only the positive iterates are polynomial variables, and
the relabelling of vertices may identify variables.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline MvPolynomial TauCeti TauCeti.DeltaRing

universe u

variable (p : ℕ)

local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

section Completion

private theorem substitution_complete (A : Type u) [CommRing A] :
    IsAdicComplete (pI (hat A)) (hat A) := by
  rw [← Ideal.map_span_natCast (k A) p, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem substitution_ext {A B : Type u} [CommRing A] [CommRing B]
    {g h : hat A →+* hat B} (he : ∀ a, g (k A a) = h (k A a)) : g = h := by
  have := substitution_complete p B
  have le (f : hat A →+* hat B) : (pI A).map (k A) ≤ (pI (hat B)).comap f := by
    rw [Ideal.map_span_natCast]
    exact Ideal.span_natCast_le_comap
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le g) (le h) (RingHom.ext he)

end Completion

variable (S : DividedPowerRing.{u}) {V W : Type u} (J : Ideal (MvPolynomial V S))

local notation:max "tor" I:arg => ambientEnvelope S C
  (Ideal.map (AlgHom.toRingHom (rename (R := S.carrier) id)) I)
local notation:max "free" I:arg => ambientEnvelope S C
  (Ideal.map (AlgHom.toRingHom (rename (R := S.carrier) (fun i => (i, (0 : ℕ))))) I)
local notation:max "Dt" I:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (tor I))
local notation:max "Df" I:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (free I))
local notation:max "baseMap" D:arg =>
  DividedPowers.DPMorphism.toRingHom (DividedPowerEnvelope.structureMap D)
local notation:max "polyMap" D:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap D)
local notation:max "bt" I:arg => RingHom.comp (k (Dt I)) (baseMap (tor I))
local notation:max "bf" I:arg => RingHom.comp (k (Df I)) (baseMap (free I))
local notation:max "xt" I:arg i:arg => k (Dt I) (polyMap (tor I) (X i))
local notation:max "xf" I:arg i:arg j:arg => k (Df I) (polyMap (free I) (X (i, j)))

section Coefficients

private theorem substitution_section_base (s : S) :
    freePDSectionHat p S J (bt J s) = bf J s := by
  refine (RingHom.congr_fun (freePDSectionHat_comp p S J) ((tor J).structureMap s)).trans ?_
  apply congrArg (k (Df J))
  apply (freePDEquiv S J).injective
  exact (freePDEquiv_section S J _).trans (freePDEquiv_structureMap S J s).symm

private theorem substitution_section_zero (i : V) :
    freePDSectionHat p S J (xt J i) = xf J i 0 := by
  refine (RingHom.congr_fun (freePDSectionHat_comp p S J)
    ((tor J).algebraMap.toRingHom (X i))).trans ?_
  apply congrArg (k (Df J))
  apply (freePDEquiv S J).injective
  rw [freePDEquiv_section, freePDEquiv_X_zero]

end Coefficients

variable (K : Ideal (MvPolynomial W S)) (ρ : V → W)

local notation "toricMap" => hat (Dt J) →+* hat (Dt K)
local notation:max "coeffs" t:arg => RingHom.comp (freePDSectionHat p S K)
  (RingHom.comp t (k (Dt J)))
local notation "jets" => fun ij : V × ℕ => xf K (ρ (Prod.fst ij)) (Prod.snd ij + 1)
local notation:max "evalSub" t:arg => RingHom.comp (eval₂Hom (coeffs t) (jets))
  (RingEquiv.toRingHom (freePDEquiv S J))

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. Extend the substitution on toric
coefficients by relabelling each positive iterate at its original order. -/
def freePDSubstitution (t : toricMap) : hat (Df J) →+* hat (Df K) :=
  letI := substitution_complete p (Df K)
  let f := evalSub t
  AdicCompletion.liftOfComplete f (Ideal.map_span_natCast f p).le

local notation:max "g" t:arg => freePDSubstitution p S J K ρ t

section

private theorem substitution_apply (t : toricMap) (a : Df J) :
    g t (k (Df J) a) = eval₂Hom (coeffs t) (jets) (freePDEquiv S J a) :=
  letI := substitution_complete p (Df K)
  let f := evalSub t
  AdicCompletion.liftOfComplete_algebraMap f (Ideal.map_span_natCast f p).le a

end

/-- The section commutes with substitution on every completed toric coefficient. -/
theorem freePDSubstitution_section (t : toricMap) (z : hat (Dt J)) :
    g t (freePDSectionHat p S J z) = freePDSectionHat p S K (t z) := by
  suffices (g t).comp (freePDSectionHat p S J) = (freePDSectionHat p S K).comp t from
    RingHom.congr_fun this z
  apply substitution_ext p
  intro a
  have hs : freePDSectionHat p S J (k (Dt J) a) = k (Df J) (freePDSection S J a) :=
    RingHom.congr_fun (freePDSectionHat_comp p S J) a
  rw [RingHom.comp_apply, hs, substitution_apply, freePDEquiv_section, eval₂Hom_C]
  rfl

/-- A substitution over the base on the toric side is over the same base on the free side. -/
theorem freePDSubstitution_structureMap (t : toricMap) (ht : t.comp (bt J) = bt K) :
    (g t).comp (bf J) = bf K := by
  apply RingHom.ext
  intro s
  have hs : t (bt J s) = bt K s := RingHom.congr_fun ht s
  rw [RingHom.comp_apply, ← substitution_section_base, freePDSubstitution_section,
    hs, substitution_section_base]

/-- On unraised toric coordinates the given map prescribes the relabelling.
It then holds at every order on the free envelope. -/
theorem freePDSubstitution_X (t : toricMap) (ht : ∀ i, t (xt J i) = xt K (ρ i)) (i : V) (j : ℕ) :
    g t (xf J i j) = xf K (ρ i) j := by
  cases j with
  | zero => rw [← substitution_section_zero, freePDSubstitution_section, ht, substitution_section_zero]
  | succ j => rw [substitution_apply, freePDEquiv_X_succ, eval₂Hom_X']

/-- Modulo p, apply the induced toric map to coefficients and relabel the
positive variables. The input can be any element of the completed ring. -/
theorem freePDSubstitution_modP (t : toricMap)
    (t₀ : hat (Dt J) ⧸ pI (hat (Dt J)) →+* hat (Dt K) ⧸ pI (hat (Dt K)))
    (ht₀ : ∀ a, t₀ (π (hat (Dt J)) a) = π (hat (Dt K)) (t a)) (z : hat (Df J)) :
    freePDModPEquiv p S K (π (hat (Df K)) (g t z)) =
      rename (Prod.map ρ id) (MvPolynomial.map t₀ (freePDModPEquiv p S J (π (hat (Df J)) z))) := by
  obtain ⟨a, ha⟩ := completion_modP_surjective (A := Df J) p (π (hat (Df J)) z)
  rw [RingHom.comp_apply] at ha
  have hg := congrArg (Ideal.quotientMap (pI (hat (Df K))) (g t) Ideal.span_natCast_le_comap) ha
  rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk] at hg
  rw [← hg, ← ha, substitution_apply, freePDModPEquiv_apply]
  induction freePDEquiv S J a using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂Hom_C, RingHom.comp_apply, freePDModPEquiv_section, map_C, rename_C, ht₀]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X x ij hx =>
    obtain ⟨i, j⟩ := ij
    simp only [map_mul, hx, eval₂Hom_X', freePDModPEquiv_X_succ, map_X, rename_X,
      Prod.map_apply, id_eq]

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. For the shift δ-structures the same
substitution is a δ-map. Only the target needs p-regularity. -/
theorem freePDSubstitution_isDeltaMap (t : toricMap) [Fact p.Prime] [δS : DeltaRing p S]
    [δJ : DeltaRing p (hat (Df J))] [δK : DeltaRing p (hat (Df K))]
    (ht : t.comp (bt J) = bt K) (hx : ∀ i, t (xt J i) = xt K (ρ i))
    (hr : IsLeftRegular (p : hat (Df K)))
    (hb : IsDeltaMap p (bf J)) (hb' : IsDeltaMap p (bf K))
    (hd : ∀ i j, delta p (xf J i j) = xf J i (j + 1))
    (hd' : ∀ i j, delta p (xf K i j) = xf K i (j + 1)) :
    IsDeltaMap p (g t) := by
  have := substitution_complete p (Df K)
  apply completedPD_isDeltaMap (free J) hr (g t) hb
  · rw [freePDSubstitution_structureMap p S J K ρ t ht]
    exact hb'
  · rintro ⟨i, j⟩
    have h := freePDSubstitution_X p S J K ρ t hx i
    dsimp only
    rw [hd, h, h, hd']

end Masullo.ADIV.PrimeComparison
