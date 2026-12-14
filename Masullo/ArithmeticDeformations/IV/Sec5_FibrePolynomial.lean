module

public import Masullo.ArithmeticDeformations.IV.Sec5_FreePD
public import Masullo.ArithmeticDeformations.IV.Sec5_RootBasis
import Mathlib.Algebra.MvPolynomial.Equiv

/-! ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).

Transport the modulo `p` polynomial description `freePDModPEquiv` of the completed free divided
power envelope along a ring equivalence `e : D ≃+* hat Dt` from a reduced diagonal ring `D` to
the completed toric envelope, prove naturality under variable reindexing, and bridge the
resulting polynomial ring to a root quotient presentation. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open Crystalline MvPolynomial

universe u

section Helpers

private def modPQuotientEquiv (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    A ⧸ Ideal.span {(p : A)} ≃+* B ⧸ Ideal.span {(p : B)} :=
  Ideal.quotientEquiv (Ideal.span {(p : A)}) (Ideal.span {(p : B)}) e
    (by rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, map_natCast])

private theorem modPQuotientEquiv_eq (p : ℕ) {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (e₀ : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)})
    (he₀ : ∀ x, e₀ (Ideal.Quotient.mk (Ideal.span {(p : A)}) x) =
      Ideal.Quotient.mk (Ideal.span {(p : B)}) (e x)) :
    (modPQuotientEquiv p e).toRingHom = e₀ := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  exact (he₀ x).symm

end Helpers

section FibrePolynomial

variable (p : ℕ) (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))

local notation "r₀" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "t₀" => AlgHom.toRingHom (rename (R := S.carrier) (id : V → V))
local notation "tor" => ambientEnvelope S C (J.map (t₀))
local notation "free" => ambientEnvelope S C (J.map (r₀))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

variable {D : Type u} [CommRing D]

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. Modulo `p`, transport the polynomial presentation
`freePDModPEquiv` of the completed free divided power envelope along `e.symm` to coefficients
in `D / (p)`. -/
def fibrePolynomialEquiv (e : D ≃+* hat Dt) :
    (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) (D ⧸ (pI D)) :=
  (freePDModPEquiv p S J).trans (MvPolynomial.mapEquiv (V × ℕ) (modPQuotientEquiv p e.symm))

/-- Action of `fibrePolynomialEquiv` in terms of any ring map implementing `e.symm` modulo `p`. -/
theorem fibrePolynomialEquiv_eq_map (e : D ≃+* hat Dt)
    (e₀ : (hat Dt) ⧸ (pI (hat Dt)) →+* D ⧸ (pI D))
    (he₀ : ∀ x, e₀ (π (hat Dt) x) = π D (e.symm x))
    (z : (hat Df) ⧸ (pI (hat Df))) :
    fibrePolynomialEquiv p S J e z = MvPolynomial.map e₀ (freePDModPEquiv p S J z) := by
  change MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom (freePDModPEquiv p S J z) = _
  rw [modPQuotientEquiv_eq p e.symm e₀ he₀]

/-- Completed base coefficients in `S` map to constant polynomials over `D / (p)`. -/
theorem fibrePolynomialEquiv_structureMap (e : D ≃+* hat Dt) (s : S) :
    fibrePolynomialEquiv p S J e (π (hat Df) (k Df ((free).structureMap s))) =
      C (π D (e.symm (k Dt ((tor).structureMap s)))) := by
  change MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
    (freePDModPEquiv p S J (π (hat Df) (k Df ((free).structureMap s)))) = _
  rw [freePDModPEquiv_structureMap, map_C]
  rfl

/-- Unraised coordinates (`j = 0`) map to constant polynomials over `D / (p)`. -/
theorem fibrePolynomialEquiv_X_zero (e : D ≃+* hat Dt) (i : V) :
    fibrePolynomialEquiv p S J e (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, 0))))) =
      C (π D (e.symm (k Dt ((tor).algebraMap.toRingHom (X i))))) := by
  change MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
    (freePDModPEquiv p S J (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, 0)))))) = _
  rw [freePDModPEquiv_X_zero, map_C]
  rfl

/-- Each positive iterate (`j + 1`) maps to the polynomial variable `(i, j)`. -/
theorem fibrePolynomialEquiv_X_succ (e : D ≃+* hat Dt) (i : V) (j : ℕ) :
    fibrePolynomialEquiv p S J e
        (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j + 1))))) =
      X (i, j) := by
  change MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
    (freePDModPEquiv p S J (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j + 1)))))) = _
  rw [freePDModPEquiv_X_succ, map_X]

/-- Evaluation at zero recovers the completed specialization transported along `e.symm`. -/
theorem fibrePolynomialEquiv_eval_zero (e : D ≃+* hat Dt) (z : hat Df) :
    eval 0 (fibrePolynomialEquiv p S J e (π (hat Df) z)) =
      π D (e.symm (freePDSpecializationHat p S J z)) := by
  change eval 0 (MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
    (freePDModPEquiv p S J (π (hat Df) z))) = _
  rw [eval_zero, constantCoeff_map, ← eval_zero, ← freePDModPEquiv_specialization p S J z]
  rfl

/-- On completed toric elements, the completed section reduces to inclusion of constants. -/
theorem fibrePolynomialEquiv_section (e : D ≃+* hat Dt) (x : hat Dt) :
    fibrePolynomialEquiv p S J e (π (hat Df) (freePDSectionHat p S J x)) =
      C (π D (e.symm x)) := by
  change MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
    (freePDModPEquiv p S J (π (hat Df) (freePDSectionHat p S J x))) = _
  rw [freePDModPEquiv_section, map_C]
  rfl

/-- On elements of `D`, transporting through `e` and the completed section gives constants. -/
theorem fibrePolynomialEquiv_section_apply (e : D ≃+* hat Dt) (x : D) :
    fibrePolynomialEquiv p S J e (π (hat Df) (freePDSectionHat p S J (e x))) = C (π D x) := by
  rw [fibrePolynomialEquiv_section, e.symm_apply_apply]

/-- Inverse formula on constant polynomials. -/
theorem fibrePolynomialEquiv_symm_C (e : D ≃+* hat Dt) (x : D) :
    (fibrePolynomialEquiv p S J e).symm (C (π D x)) =
      π (hat Df) (freePDSectionHat p S J (e x)) :=
  (fibrePolynomialEquiv p S J e).symm_apply_eq.mpr
    (fibrePolynomialEquiv_section_apply p S J e x).symm

/-- Inverse formula on polynomial indeterminates. -/
theorem fibrePolynomialEquiv_symm_X (e : D ≃+* hat Dt) (i : V) (j : ℕ) :
    (fibrePolynomialEquiv p S J e).symm (X (i, j)) =
      π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j + 1)))) :=
  (fibrePolynomialEquiv p S J e).symm_apply_eq.mpr
    (fibrePolynomialEquiv_X_succ p S J e i j).symm

end FibrePolynomial

section Naturality

variable (p : ℕ) (S : DividedPowerRing.{u}) {V W : Type u}
    (J : Ideal (MvPolynomial V S)) (K : Ideal (MvPolynomial W S))

local notation "incFree" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "incTor" => AlgHom.toRingHom (rename (R := S.carrier) (id : V → V))
local notation "tor" => ambientEnvelope S C (J.map (incTor))
local notation "free" => ambientEnvelope S C (J.map (incFree))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)

local notation "incFree'" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : W => (i, (0 : ℕ))))
local notation "incTor'" => AlgHom.toRingHom (rename (R := S.carrier) (id : W → W))
local notation "tor'" => ambientEnvelope S C (K.map (incTor'))
local notation "free'" => ambientEnvelope S C (K.map (incFree'))
local notation "Dt'" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor')
local notation "Df'" => DividedPowerRing.carrier (DividedPowerEnvelope.object free')

local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

/-- Naturality of `fibrePolynomialEquiv` under a variable map `ρ : V → W` and compatible
maps on the diagonal, completed toric, and completed free envelopes. -/
theorem fibrePolynomialEquiv_natural
    (ρ : V → W) {D D' : Type u} [CommRing D] [CommRing D']
    (e : D ≃+* hat Dt) (e' : D' ≃+* hat Dt')
    (a : D →+* D') (t : hat Dt →+* hat Dt') (g : hat Df →+* hat Df')
    (hae : ∀ x : D, t (e x) = e' (a x))
    (a₀ : D ⧸ (pI D) →+* D' ⧸ (pI D'))
    (ha₀ : ∀ x : D, a₀ (π D x) = π D' (a x))
    (t₀ : (hat Dt) ⧸ (pI (hat Dt)) →+* (hat Dt') ⧸ (pI (hat Dt')))
    (ht₀ : ∀ y : hat Dt, t₀ (π (hat Dt) y) = π (hat Dt') (t y))
    (hg : ∀ z : hat Df, freePDModPEquiv p S K (π (hat Df') (g z)) =
      rename (Prod.map ρ id) (MvPolynomial.map t₀ (freePDModPEquiv p S J (π (hat Df) z))))
    (z : hat Df) :
    fibrePolynomialEquiv p S K e' (π (hat Df') (g z)) =
      rename (Prod.map ρ id)
        (MvPolynomial.map a₀ (fibrePolynomialEquiv p S J e (π (hat Df) z))) := by
  have hsq : (modPQuotientEquiv p e'.symm).toRingHom.comp t₀ =
      a₀.comp (modPQuotientEquiv p e.symm).toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    ext y
    have hy : t y = e' (a (e.symm y)) := by
      have h1 := hae (e.symm y)
      rwa [e.apply_symm_apply] at h1
    rw [RingHom.comp_apply, RingHom.comp_apply, ht₀, hy]
    change π D' (e'.symm (e' (a (e.symm y)))) = a₀ (π D (e.symm y))
    rw [e'.symm_apply_apply, ha₀]
  change MvPolynomial.map (modPQuotientEquiv p e'.symm).toRingHom
    (freePDModPEquiv p S K (π (hat Df') (g z))) =
      rename (Prod.map ρ id) (MvPolynomial.map a₀
        (MvPolynomial.map (modPQuotientEquiv p e.symm).toRingHom
          (freePDModPEquiv p S J (π (hat Df) z))))
  rw [hg z, map_rename, map_map, map_map, hsq]

/-- Naturality of `fibrePolynomialEquiv` expressed on an induced quotient map modulo `p`. -/
theorem fibrePolynomialEquiv_natural_quotient
    (ρ : V → W) {D D' : Type u} [CommRing D] [CommRing D']
    (e : D ≃+* hat Dt) (e' : D' ≃+* hat Dt')
    (a : D →+* D') (t : hat Dt →+* hat Dt') (g : hat Df →+* hat Df')
    (hae : ∀ x : D, t (e x) = e' (a x))
    (a₀ : D ⧸ (pI D) →+* D' ⧸ (pI D'))
    (ha₀ : ∀ x : D, a₀ (π D x) = π D' (a x))
    (t₀ : (hat Dt) ⧸ (pI (hat Dt)) →+* (hat Dt') ⧸ (pI (hat Dt')))
    (ht₀ : ∀ y : hat Dt, t₀ (π (hat Dt) y) = π (hat Dt') (t y))
    (g₀ : (hat Df) ⧸ (pI (hat Df)) →+* (hat Df') ⧸ (pI (hat Df')))
    (hg₀ : ∀ z : hat Df, g₀ (π (hat Df) z) = π (hat Df') (g z))
    (hg : ∀ z : hat Df, freePDModPEquiv p S K (π (hat Df') (g z)) =
      rename (Prod.map ρ id) (MvPolynomial.map t₀ (freePDModPEquiv p S J (π (hat Df) z))))
    (u : (hat Df) ⧸ (pI (hat Df))) :
    fibrePolynomialEquiv p S K e' (g₀ u) =
      rename (Prod.map ρ id) (MvPolynomial.map a₀ (fibrePolynomialEquiv p S J e u)) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [hg₀ z]
  exact fibrePolynomialEquiv_natural p S J K ρ e e' a t g hae a₀ ha₀ t₀ ht₀ hg z

end Naturality

section RootBridge

variable (p : ℕ) (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))

local notation "incFree" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "incTor" => AlgHom.toRingHom (rename (R := S.carrier) (id : V → V))
local notation "tor" => ambientEnvelope S C (J.map (incTor))
local notation "free" => ambientEnvelope S C (J.map (incFree))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

variable {D : Type u} [CommRing D]
variable {R : Type u} [CommRing R] {w : V × ℕ → R}

/-- Equivalence bridging the transported polynomial ring over `D / (p)` to a root quotient
presentation `R[X_{i,j}] / (X_{i,j}^p - w_{i,j})`. -/
def fibreRootEquiv (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w) :
    MvPolynomial (V × ℕ) (D ⧸ (pI D)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w :=
  (fibrePolynomialEquiv p S J e).symm.trans r

/-- Coefficient map `R →+* (D/(p))[X_{i,j}]` obtained by pulling back the canonical inclusion
of constants into the root quotient along `fibreRootEquiv`. -/
def fibreRootCoeff (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w) :
    R →+* MvPolynomial (V × ℕ) (D ⧸ (pI D)) :=
  (fibreRootEquiv p S J e r).symm.toRingHom.comp
    ((Ideal.Quotient.mk (rootIdeal p w)).comp C)

/-- Composing `fibrePolynomialEquiv` with `fibreRootEquiv` recovers the root equivalence. -/
theorem fibreRootEquiv_fibrePolynomialEquiv (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w)
    (u : (hat Df) ⧸ (pI (hat Df))) :
    fibreRootEquiv p S J e r (fibrePolynomialEquiv p S J e u) = r u := by
  change r ((fibrePolynomialEquiv p S J e).symm (fibrePolynomialEquiv p S J e u)) = r u
  rw [(fibrePolynomialEquiv p S J e).symm_apply_apply]

/-- `fibreRootEquiv` sends the coefficient map `fibreRootCoeff` to the canonical inclusion of
constants in the root quotient. -/
theorem fibreRootEquiv_coeff (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w) (x : R) :
    fibreRootEquiv p S J e r (fibreRootCoeff p S J e r x) =
      Ideal.Quotient.mk (rootIdeal p w) (C x) :=
  (fibreRootEquiv p S J e r).apply_symm_apply _

/-- Whenever `r (π z)` is the class of `C x`, `fibreRootCoeff` sends `x` to `E (π z)`. -/
theorem fibreRootCoeff_eq_of_mk_C (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w)
    {x : R} {z : hat Df} (hz : r (π (hat Df) z) = Ideal.Quotient.mk (rootIdeal p w) (C x)) :
    fibreRootCoeff p S J e r x = fibrePolynomialEquiv p S J e (π (hat Df) z) := by
  apply (fibreRootEquiv p S J e r).injective
  rw [fibreRootEquiv_coeff, fibreRootEquiv_fibrePolynomialEquiv, hz]

/-- `fibreRootEquiv` sends the transported zeroth toric variable to the root variable `(i, 0)`. -/
theorem fibreRootEquiv_C_X_zero (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w)
    {i : V}
    (hr : r (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, 0))))) =
      Ideal.Quotient.mk (rootIdeal p w) (X (i, 0))) :
    fibreRootEquiv p S J e r (C (π D (e.symm (k Dt ((tor).algebraMap.toRingHom (X i)))))) =
      Ideal.Quotient.mk (rootIdeal p w) (X (i, 0)) := by
  rw [← fibrePolynomialEquiv_X_zero p S J e i, fibreRootEquiv_fibrePolynomialEquiv, hr]

/-- `fibreRootEquiv` sends the polynomial indeterminate `(i, j)` to the root variable
`(i, j + 1)`. -/
theorem fibreRootEquiv_X (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w)
    {i : V} {j : ℕ}
    (hr : r (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j + 1))))) =
      Ideal.Quotient.mk (rootIdeal p w) (X (i, j + 1))) :
    fibreRootEquiv p S J e r (X (i, j)) =
      Ideal.Quotient.mk (rootIdeal p w) (X (i, j + 1)) := by
  rw [← fibrePolynomialEquiv_X_succ p S J e i j, fibreRootEquiv_fibrePolynomialEquiv, hr]

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. Package the bridge between the polynomial model over
`D / (p)` and the root quotient model over `R`: returns the coefficient map `j` and the ring
equivalence `φ` together with the four compatibility formulas on `j`, representatives, zeroth
variables, and positive variables. -/
theorem exists_fibreRootBridge (e : D ≃+* hat Dt)
    (r : (hat Df) ⧸ (pI (hat Df)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w)
    (hr : ∀ (i : V) (j : ℕ),
      r (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j))))) =
        Ideal.Quotient.mk (rootIdeal p w) (X (i, j))) :
    ∃ (j : R →+* MvPolynomial (V × ℕ) (D ⧸ (pI D)))
      (φ : MvPolynomial (V × ℕ) (D ⧸ (pI D)) ≃+* MvPolynomial (V × ℕ) R ⧸ rootIdeal p w),
      (∀ x : R, φ (j x) = Ideal.Quotient.mk (rootIdeal p w) (C x)) ∧
      (∀ (x : R) (z : hat Df),
        r (π (hat Df) z) = Ideal.Quotient.mk (rootIdeal p w) (C x) →
          j x = fibrePolynomialEquiv p S J e (π (hat Df) z)) ∧
      (∀ i : V, φ (C (π D (e.symm (k Dt ((tor).algebraMap.toRingHom (X i)))))) =
        Ideal.Quotient.mk (rootIdeal p w) (X (i, 0))) ∧
      (∀ (i : V) (n : ℕ), φ (X (i, n)) = Ideal.Quotient.mk (rootIdeal p w) (X (i, n + 1))) :=
  ⟨fibreRootCoeff p S J e r, fibreRootEquiv p S J e r,
    fibreRootEquiv_coeff p S J e r,
    fun _ _ hz => fibreRootCoeff_eq_of_mk_C p S J e r hz,
    fun i => fibreRootEquiv_C_X_zero p S J e r (hr i 0),
    fun i n => fibreRootEquiv_X p S J e r (hr i (n + 1))⟩

end RootBridge

end Masullo.ADIV.PrimeComparison
