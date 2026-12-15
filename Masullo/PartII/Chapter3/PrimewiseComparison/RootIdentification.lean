module

public import Masullo.PartII.Chapter3.PrimewiseComparison.FreePD
public import Masullo.PartII.Chapter3.PrimewiseComparison.RelativeFrob
public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
import Masullo.PartII.Chapter3.PrimewiseComparison.RootIdentification_Imports

/-!
# Relative Frobenius and the completed free divided power envelope

Theorem II.3.7.1.2, pp. 202–204.
In one degree on the crystalline fibre, `R` is the reduced marked source and
`J` is the ideal of the untwisted polynomial presentation. The relative
Frobenius extension `U` and the completed free PD envelope `L` have the same
coordinates. Their identification carries the coefficient inclusion to the
given evaluation `β`, so the root presentation modulo p uses this same map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.RelativeFrob

open Crystalline MvPolynomial TauCeti TauCeti.DeltaRing

universe u

section Identification

variable (p : ℕ) [Fact p.Prime] (S : DividedPowerRing.{u}) [DeltaRing p S]
    {V : Type u} (J : Ideal (MvPolynomial V S))
    {R : Type u} [CommRing R] [DeltaRing p R] (c : S →+* R) (y : V → R)

local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation "r" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "free" => ambientEnvelope S C (J.map (r))
local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation "L" => AdicCompletion (pI D) D
local notation "k" => algebraMap D L
local notation "b" => RingHom.comp (k)
  (DividedPowers.DPMorphism.toRingHom (DividedPowerEnvelope.structureMap free))
local notation:max "x" i:arg j:arg =>
  k (IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap free) (X (i, j)))
local notation "U₀" => MvPolynomial (V × ℕ) R ⧸ relations p y
local notation "U" => AdicCompletion (pI U₀) U₀

section

-- Frobenius after evaluation on the zeroth variables twists precisely the
-- coefficients of S. The positive variables do not enter the equations in J.
private theorem dvd_frobenius_eval (hS : S.ideal = pI S) (hc : IsDeltaMap p c)
    (hJ : ∀ z ∈ J, (p : R) ∣ eval₂Hom (c.comp (DeltaRing.frobenius p S)) y z)
    {T : Type u} [CommRing T] [DeltaRing p T] (a : R →+* T) (ha : IsDeltaMap p a)
    (t : V × ℕ → T) (ht : ∀ i, DeltaRing.frobenius p T (t (i, 0)) = a (y i)) :
    ∀ z ∈ J.map (r) ⊔ S.ideal.map (C : S →+* MvPolynomial (V × ℕ) S),
      (p : T) ∣ DeltaRing.frobenius p T (eval₂Hom (a.comp c) t z) := by
  let f := (DeltaRing.frobenius p T).comp (eval₂Hom (a.comp c) t)
  have he : f.comp (r) = a.comp (eval₂Hom (c.comp (DeltaRing.frobenius p S)) y) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_C, eval₂Hom_C, hc.map_frobenius, ha.map_frobenius]
    · intro i
      simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        rename_X, eval₂Hom_X', ht]
  have hm : J.map (r) ⊔ S.ideal.map C ≤ (pI T).comap f := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, he]
      intro z hz
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, RingHom.comp_apply]
      simpa only [map_natCast] using map_dvd a (hJ z hz)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hS, Ideal.map_span,
        Set.image_singleton, map_natCast]
  exact fun _ hz => Ideal.mem_span_singleton.mp (hm hz)

private theorem freePD_to_completion [DeltaRing p L]
    (hS : S.ideal = pI S) (hR : IsLeftRegular (p : R))
    (hb : IsDeltaMap p (b)) (hx : ∀ i j, delta p (x i j) = x i (j + 1))
    (hc : IsDeltaMap p c)
    (hJ : ∀ z ∈ J, (p : R) ∣ eval₂Hom (c.comp (DeltaRing.frobenius p S)) y z) :
    letI := completionDeltaRing p y hR
    ∃ g : L →+* U, IsDeltaMap p g ∧ g.comp (b) = (coeffMap p y).comp c ∧
      ∀ i j, g (x i j) = variableAt p y i j := by
  let := completionDeltaRing p y hR
  have := complete p y
  have hu := regular_completion p y hR
  have ha := isDeltaMap_coeffMap p y hR
  let t : V × ℕ → U := fun w => variableAt p y w.1 w.2
  have hd := dvd_frobenius_eval p S J c y hS hc hJ (coeffMap p y) ha t
    (fun i => frobenius_variableAt p y hR i 0)
  obtain ⟨g, hg, _⟩ := (completedPD_lift_iff (free) hu _).mpr hd
  have hgb : g.comp (b) = (coeffMap p y).comp c := by
    rw [← (free).algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hg]
    exact RingHom.ext (eval₂Hom_C _ _)
  have hgx (i j) : g (x i j) = variableAt p y i j :=
    (RingHom.congr_fun hg (X (i, j))).trans (eval₂Hom_X' _ _ _)
  refine ⟨g, completedPD_isDeltaMap (free) hu g hb ?_ ?_, hgb, hgx⟩
  · rw [hgb]
    exact ha.comp hc
  · rintro ⟨i, j⟩
    exact (congrArg g (hx i j)).trans (by rw [hgx, hgx, delta_variableAt p y hR])

end

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.9), pp. 203–204. Relative Frobenius identifies the
completed extension of the marked source with the completed free PD envelope.
The residue condition uses Frobenius on the base. The uniqueness condition on
the marked source is needed only for maps into the completed extension itself. -/
theorem exists_freePDEquiv [DeltaRing p L]
    (hS : S.ideal = pI S) (hR : IsLeftRegular (p : R)) (hL : IsLeftRegular (p : L))
    (hb : IsDeltaMap p (b)) (hx : ∀ i j, delta p (x i j) = x i (j + 1))
    (hc : IsDeltaMap p c) (β : R →+* L) (hβ : IsDeltaMap p β)
    (hβc : β.comp c = (b)) (hβy : ∀ i, β (y i) = DeltaRing.frobenius p L (x i 0))
    (hJ : ∀ z ∈ J, (p : R) ∣ eval₂Hom (c.comp (DeltaRing.frobenius p S)) y z)
    (hext : letI := completionDeltaRing p y hR
      ∀ g h : R →+* U, IsDeltaMap p g → IsDeltaMap p h →
        g.comp c = h.comp c → (∀ i, g (y i) = h (y i)) → g = h) :
    letI := completionDeltaRing p y hR
    ∃ e : U ≃+* L, IsDeltaMap p e.toRingHom ∧ IsDeltaMap p e.symm.toRingHom ∧
      e.toRingHom.comp (coeffMap p y) = β ∧ (∀ i j, e (variableAt p y i j) = x i j) ∧
      e.symm.toRingHom.comp β = coeffMap p y ∧ ∀ i j, e.symm (x i j) = variableAt p y i j := by
  let := completionDeltaRing p y hR
  have := complete p y
  have hl : IsAdicComplete (pI L) L := by
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
      AdicCompletion.isAdicComplete_self (pI D) (Submodule.fg_span_singleton _)
  obtain ⟨f, ⟨hf, hfa, hfx₀⟩, _⟩ :=
    existsUnique_lift p y hR β hβ (fun i => x i 0) (fun i => (hβy i).symm)
  have hfx (i j) : f (variableAt p y i j) = x i j := by
    induction j with
    | zero => exact hfx₀ i
    | succ j ih => rw [← delta_variableAt p y hR, hf.map_delta, ih, hx]
  obtain ⟨g, hg, hgb, hgx⟩ := freePD_to_completion p S J c y hS hR hb hx hc hJ
  -- Compare the two maps out of the marked source before testing the composite on U.
  have hgβ : g.comp β = coeffMap p y := by
    apply hext _ _ (hg.comp hβ) (isDeltaMap_coeffMap p y hR)
    · rw [RingHom.comp_assoc, hβc, hgb]
    · intro i
      rw [RingHom.comp_apply, hβy, hg.map_frobenius, hgx]
      exact frobenius_variableAt p y hR i 0
  have hgf : g.comp f = RingHom.id U := by
    apply hom_ext p y
    · rw [RingHom.comp_assoc, hfa, hgβ, RingHom.id_comp]
    · intro i j
      rw [RingHom.comp_apply, hfx, hgx, RingHom.id_apply]
  have hfg : f.comp g = RingHom.id L := by
    apply completedPD_ext (free) hL
    apply MvPolynomial.ringHom_ext
    · have he : (f.comp g).comp (b) = (b) := by
        rw [RingHom.comp_assoc, hgb, ← RingHom.comp_assoc, hfa, hβc]
      rw [← (free).algebraMap_comp] at he
      exact RingHom.congr_fun he
    · rintro ⟨i, j⟩
      exact (congrArg f (hgx i j)).trans (hfx i j)
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, hf, hg, hfa, hfx, hgβ, hgx⟩

end Identification

section Reduction

variable (p : ℕ) {R : Type u} [CommRing R] [DeltaRing p R] {V : Type u} (y : V → R)

local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation:max "π" T:arg => Ideal.Quotient.mk (pI T)
local notation "U₀" => MvPolynomial (V × ℕ) R ⧸ relations p y
local notation "U" => AdicCompletion (pI U₀) U₀
local notation "I" => rootIdeal p (ybar p y)

variable {T : Type u} [CommRing T]

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Transport the special fibre along
`exists_freePDEquiv` to the quotient with the restricted monomial basis
`rootBasis p (ybar p y)`. -/
def rootQuotientEquiv (e : U ≃+* T) :
    T ⧸ pI T ≃+* MvPolynomial (V × ℕ) (R ⧸ pI R) ⧸ I :=
  (Ideal.quotientEquiv (pI T) (pI U) e.symm (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans (modPEquiv p y)

/-- Reduction of an arbitrary element via the inverse identification. -/
theorem rootQuotientEquiv_apply (e : U ≃+* T) (z : T) :
    rootQuotientEquiv p y e (π T z) = modPEquiv p y (π U (e.symm z)) := by
  rw [rootQuotientEquiv]
  rfl

/-- The source map becomes ordinary inclusion of the reduced coefficients. -/
theorem rootQuotientEquiv_coeff (e : U ≃+* T) {β : R →+* T}
    (hβ : e.symm.toRingHom.comp β = coeffMap p y) (a : R) :
    rootQuotientEquiv p y e (π T (β a)) = Ideal.Quotient.mk I (C (π R a)) := by
  have ha : e.symm (β a) = coeffMap p y a := RingHom.congr_fun hβ a
  rw [rootQuotientEquiv_apply, ha]
  exact modPEquiv_coeff p y a

/-- Each coordinate of the free δ-algebra becomes the corresponding root. -/
theorem rootQuotientEquiv_variable (e : U ≃+* T) {x : V → ℕ → T}
    (hx : ∀ i j, e.symm (x i j) = variableAt p y i j) (i : V) (j : ℕ) :
    rootQuotientEquiv p y e (π T (x i j)) = Ideal.Quotient.mk I (X (i, j)) := by
  rw [rootQuotientEquiv_apply, hx]
  exact modPEquiv_variable p y i j

end Reduction

end Masullo.ADIV.PrimeComparison.RelativeFrob
