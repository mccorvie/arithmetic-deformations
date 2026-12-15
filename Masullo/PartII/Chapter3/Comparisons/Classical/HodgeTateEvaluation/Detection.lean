module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Symbols

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Residue detectors on the reduced PD envelopes. On any collection of
coordinates that lift to the specified independent roots, the symbols
are independent modulo coboundaries. No independence of a redundant
list of generators is required. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation.Frame

open Crystalline HodgeTateForms HodgeTateCartier MvPolynomial Set.powersetCard

universe u

variable {S : DividedPowerRing.{u}} {V Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
    (p : ℕ) [Fact p.Prime] (y : W → Z)
    (B : Frame S V Z (MvPolynomial W Z ⧸ rootIdeal p y)) {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n+1) × V) S)}
    {J : Ideal (MvPolynomial (Fin (n+2) × V) S)}

local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "r" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation:max "pI" p:arg T:arg => Ideal.span {(p : T)}
local notation:max "obj" E:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation:max "bar" p:arg E:arg => (obj E ⧸ pI p (obj E))
local notation:max "q" p:arg E:arg => Ideal.Quotient.mk (pI p (obj E))

/-- Compose the chain comparison with the Cartier coefficient projection. -/
def detect
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) :
    bar p E →+ (Set.powersetCard W n → Z) :=
  (residueAt p y n).toAddMonoidHom.comp
    ((wedgeCoefficients p y hz n).toLinearMap.toAddMonoidHom.comp (B.compare p y E hz h))

theorem detect_apply
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (w : bar p E) :
    B.detect p y E hz h w =
      residueAt p y n (wedgeCoefficients p y hz n (B.compare p y E hz h w)) := by
  unfold detect
  rfl

/-- The detector annihilates every reduced PD coboundary. -/
theorem detect_coboundary
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (hz : (p : Z) = 0) (h : B.Valid I) (k : B.Valid J)
    (e : Fin (n+2) → E.object →+* H.object)
    (he : ∀ i, Reindex E H i.succAbove (e i)) (w : bar p E) :
    B.detect p y H hz k (∑ i, (-1 : ℤ)^i.val • modMap E H p (e i) w) = 0 := by
  rw [detect_apply, B.compare_coboundary p y E H hz h k e he, wedgeCoefficients_formDTo,
    residueAt_dTo p y _ hz (partials_apply p y hz)]

/-- The comparison on an increasing coordinate symbol is the chosen
closed representative of its inverse Cartier class. -/
theorem compare_coordinate
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (hd : Diagonal E)
    (v : W → V) (hv : ∀ i, B.coord (v i) = r i) (s : Set.powersetCard W n) :
    wedgeCoefficients p y hz n
      (B.compare p y E hz h (q p E (symbol p E (v ∘ ofFinEmbEquiv.symm s)))) =
        (cartierGenerator p y (partials p y hz) (partials_apply p y hz) n s).val := by
  have e := B.compare_symbol p y E hz h hd (v ∘ ofFinEmbEquiv.symm s) 1 1
    (by intro M f; rw [map_one, map_one]; rfl)
  rw [one_mul, one_smul] at e
  rw [e, cartierGenerator_wedge p y _ hz]
  simp only [Function.comp_apply, hv, exteriorPower.ιMulti_family]
  rfl

/-- In cohomology the evaluated PD symbol is precisely the image of
the original basis wedge under `inverseCartier`. -/
theorem coordinate_inverseCartier
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (hd : Diagonal E)
    (v : W → V) (hv : ∀ i, B.coord (v i) = r i) (s : Set.powersetCard W n) :
    ∃ c : cycles (partials p y hz) n,
      c.val = wedgeCoefficients p y hz n
        (B.compare p y E hz h (q p E (symbol p E (v ∘ ofFinEmbEquiv.symm s)))) ∧
      Submodule.Quotient.mk c =
        inverseCartier p y (partials p y hz) hz (partials_apply p y hz) n
          (exteriorPower.ιMulti_family Z n (Pi.basisFun Z W) s) :=
  ⟨_, (B.compare_coordinate p y E hz h hd v hv s).symm,
    (inverseCartier_wedge p y _ hz (partials_apply p y hz) n s).symm⟩

/-- Compute every coefficient of a sum at once. The scalar lifts may be
arbitrary elements of the reduced envelope with the specified values on
test tuples. -/
theorem detect_symbols
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (hd : Diagonal E)
    (v : W → V) (hv : ∀ i, B.coord (v i) = r i)
    (z : Set.powersetCard W n → Z) (a : Set.powersetCard W n → bar p E)
    (ha : ∀ s (M : DividedPowerRing.{u}) (f : Points Z U n M),
      B.pull E h p hz (a s) M f = f.pt 0 (algebraMap Z U (z s))) :
    B.detect p y E hz h
      (∑ s, a s * q p E (symbol p E (v ∘ ofFinEmbEquiv.symm s))) = z := by
  rw [detect_apply, map_sum]
  have e : ∑ s, B.compare p y E hz h (a s * q p E (symbol p E (v ∘ ofFinEmbEquiv.symm s))) =
      cartierForm p y n z := by
    rw [cartierForm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [B.compare_symbol p y E hz h hd _ _ _ (ha s), algebraMap_smul]
    simp only [Function.comp_apply, hv, exteriorPower.ιMulti_family]
    rfl
  rw [e, wedgeCoefficients_cartierForm, residueAt_representativeAt]

/-- Linear independence in positive degree, stated as the vanishing
of all scalar coefficients in any actual PD coboundary relation. -/
theorem symbols_independent
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (hz : (p : Z) = 0) (h : B.Valid I) (k : B.Valid J)
    (hd : Diagonal H) (e : Fin (n+2) → E.object →+* H.object)
    (he : ∀ i, Reindex E H i.succAbove (e i)) (v : W → V) (hv : ∀ i, B.coord (v i) = r i)
    (z : Set.powersetCard W (n+1) → Z) (a : Set.powersetCard W (n+1) → bar p H)
    (ha : ∀ s (M : DividedPowerRing.{u}) (f : Points Z U (n+1) M),
      B.pull H k p hz (a s) M f = f.pt 0 (algebraMap Z U (z s)))
    (w : bar p E)
    (hw : ∑ s, a s * q p H (symbol p H (v ∘ ofFinEmbEquiv.symm s)) =
      ∑ i, (-1 : ℤ)^i.val • modMap E H p (e i) w) : z = 0 := by
  rw [← B.detect_symbols p y H hz k hd v hv z a ha, hw]
  exact B.detect_coboundary p y E H hz h k e he w

/-- Base scalars automatically satisfy the tuple condition, in any
degree of the same presentation. -/
theorem pull_base
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (hz : (p : Z) = 0) (h : B.Valid I) (a : S)
    (M : DividedPowerRing.{u}) (f : Points Z U n M) :
    B.pull E h p hz (q p E (E.structureMap.toRingHom a)) M f =
      f.pt 0 (algebraMap Z U (B.base a)) := by
  rw [pull_mk]
  exact RingHom.congr_fun (B.tuple_base E h M f) a

/-- Multiplying a Cartesian symbol by a base coefficient still gives
an actual cocycle in the reduced envelope. -/
theorem scalar_symbol_closed
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (h : Diagonal E) (k : Diagonal H)
    (e : Fin (n+2) → E.object →+* H.object) (he : ∀ i, Reindex E H i.succAbove (e i))
    (a : S) (v : Fin n → V) :
    ∑ i, (-1 : ℤ)^i.val • modMap E H p (e i)
      (q p E (E.structureMap.toRingHom a) * q p E (symbol p E v)) = 0 := by
  have ha (i) : modMap E H p (e i) (q p E (E.structureMap.toRingHom a)) =
      q p H (H.structureMap.toRingHom a) := by
    rw [modMap_mk]
    exact congrArg (q p H) (RingHom.congr_fun (he i).2.1 a)
  simp only [map_mul, ha, ← mul_smul_comm, ← Finset.mul_sum, mod_symbol_closed p E H h k e he,
    mul_zero]

/-- Direct form of independence with base coefficients. For any boundary
relation modulo p the coefficients vanish under the base specialization. -/
theorem base_symbols_independent
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (hz : (p : Z) = 0) (h : B.Valid I) (k : B.Valid J)
    (hd : Diagonal H) (e : Fin (n+2) → E.object →+* H.object)
    (he : ∀ i, Reindex E H i.succAbove (e i)) (v : W → V) (hv : ∀ i, B.coord (v i) = r i)
    (a : Set.powersetCard W (n+1) → S) (w : bar p E)
    (hw : ∑ s, q p H (H.structureMap.toRingHom (a s)) *
        q p H (symbol p H (v ∘ ofFinEmbEquiv.symm s)) =
      ∑ i, (-1 : ℤ)^i.val • modMap E H p (e i) w) :
    ∀ s, B.base (a s) = 0 :=
  fun s => congrFun (B.symbols_independent p y E H hz h k hd e he v hv
    (fun s => B.base (a s)) _ (fun s => B.pull_base p y H hz k (a s)) w hw) s

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation.Frame
