module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Evaluation
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Taylor

/-! ADII 9.3.1, Complete I.3.5.5.1, p. 108. Identify each stage
modulo h with the factorial completion of its classical PD envelope
and compute rational jets on divided powers. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

open Affine.ClassicalCech
variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)

local notation "J(" B ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier B) H}
local notation "D" => ToricPresentation.habiroEnvelope U

/-- Paper: ADII (4.1.2), p. 8, used in (9.3.1), p. 27. The actual Habiro
coefficient ring at h = 0 is the completed classical PD envelope. -/
def residueIso : (↥(D) ⧸ J(D)) ≃+* pdCompletion U.specialEnvelope.object :=
  habiroPD U

theorem residueIso_poly (p : P[e]) :
    residueIso U (Ideal.Quotient.mk _ (U.toHabiroEnvelope (algebraMap _ _ p))) =
      toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p) :=
  habiroPD_polynomial U p

/-- The map to the completed PD ring, including the special quotient. -/
@[expose] def projectPD : ↥(D) →+* pdCompletion U.specialEnvelope.object :=
  (residueIso U).toRingHom.comp (Ideal.Quotient.mk _)

theorem projectPD_poly (p : P[e]) :
    projectPD U (U.toHabiroEnvelope (algebraMap _ _ p)) =
      toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p) :=
  residueIso_poly U p

theorem projectPD_surjective : Function.Surjective (projectPD U) :=
  (residueIso U).surjective.comp Ideal.Quotient.mk_surjective

theorem projectPD_parameter : projectPD U (algebraMap Habiro ↥(D) H) = 0 := by
  change residueIso U (Ideal.Quotient.mk _ _) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

/-- Polynomial values characterize a finite additive test on the completed
classical PD ring. The bound is taken on the actual Habiro coefficients. -/
theorem pd_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    (g k : pdCompletion U.specialEnvelope.object →+ M)
    (hg : StageBound U (fun z => g (projectPD U z)))
    (hk : StageBound U (fun z => k (projectPD U z)))
    (he : ∀ p : P[e], g (toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p)) =
      k (toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p)))
    (x : pdCompletion U.specialEnvelope.object) : g x = k x := by
  obtain ⟨y, rfl⟩ := projectPD_surjective U x
  refine stage_ext U (g.comp (projectPD U).toAddMonoidHom) (k.comp (projectPD U).toAddMonoidHom)
    hg hk ⟨1, ?_⟩ ⟨1, ?_⟩ ?_ y
  · intro z
    change g (projectPD U (_ ^ 1 * z)) = 0
    rw [pow_one, map_mul, projectPD_parameter, zero_mul, map_zero]
  · intro z
    change k (projectPD U (_ ^ 1 * z)) = 0
    rw [pow_one, map_mul, projectPD_parameter, zero_mul, map_zero]
  · intro p
    exact (congrArg g (projectPD_poly U p)).trans
      ((he p).trans (congrArg k (projectPD_poly U p).symm))

section

variable {B : Type} [CommRing B] [Algebra ℚ B]

/-- Paper: Complete I.3.5.5.1, p. 108. Every rational polynomial test
annihilating h and a power of the ideal of the diagonal extends uniquely
to the classical factorial completion among finite tests. -/
theorem pd_jet (r : ℕ+) (g : P[e] →+* B)
    (hr : U.a ^ (r : ℕ) ≤ RingHom.ker g) (hh : g (algebraMap S P[e] h) = 0) :
    ∃! u : pdCompletion U.specialEnvelope.object →+* B,
      StageBound U (fun z => u (projectPD U z)) ∧
      ∀ p : P[e], u (toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p)) = g p := by
  obtain ⟨v, hv, hp⟩ := rational_stage U r g hr
  have hk : J(D) ≤ RingHom.ker v := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change v (algebraMap Habiro ↥(D) H) = 0
    rw [← U.toHabiroEnvelope_algebraMap]
    exact (hp _).trans hh
  let u := (Ideal.Quotient.lift _ v (fun _ hx => RingHom.mem_ker.mp (hk hx))).comp
    (residueIso U).symm.toRingHom
  have he (z) : u (projectPD U z) = v z := by
    change Ideal.Quotient.lift _ v (fun _ hx => RingHom.mem_ker.mp (hk hx))
      ((residueIso U).symm (residueIso U (Ideal.Quotient.mk _ z))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hb : StageBound U (fun z => u (projectPD U z)) :=
    by rw [funext he]; exact hv
  have hm (p : P[e]) : u (toPDCompletion U.specialEnvelope.object (algebraMap P[e] U.C p)) =
      g p := by rw [← projectPD_poly, he, hp]
  refine ⟨u, ⟨hb, hm⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact RingHom.ext (pd_ext U w.toAddMonoidHom u.toAddMonoidHom hw hb
    (fun p => (hw' p).trans (hm p).symm))

end

section

variable {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M]

/-- The divided power rule also holds after arbitrary additive projection
to a module with rational coefficients. A multiplier allows several
divided powers in one word. -/
theorem evaluate_dpow (q : ℚ →+* B) {L : DividedPowerRing.{0}} (g : L →+ M)
    (x y : L) (hx : x ∈ L.ideal) (k : ℕ) :
    g (L.dividedPowers.dpow k x * y) = q ((k.factorial : ℚ)⁻¹) • g (x ^ k * y) := by
  have he : g (x ^ k * y) = k.factorial • g (L.dividedPowers.dpow k x * y) := by
    rw [← L.dividedPowers.factorial_mul_dpow_eq_pow hx, mul_assoc, ← nsmul_eq_mul, map_nsmul]
  have hn : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [he, ← Nat.cast_smul_eq_nsmul B, ← map_natCast q, ← mul_smul,
    ← map_mul, inv_mul_cancel₀ hn, map_one, one_smul]

/-- Paper: Complete I.3.5.5.1, p. 108. A rational jet on the first fibre
sends the kth divided power to the kth ordinary power divided by k!. -/
theorem jet_dpow (q : ℚ →+* B) (u : pdCompletion U.specialEnvelope.object →+* B)
    (x : pdCompletion U.specialEnvelope.object)
    (hx : x ∈ (pdCompletion U.specialEnvelope.object).ideal) (k : ℕ) :
    u ((pdCompletion U.specialEnvelope.object).dividedPowers.dpow k x) =
      q ((k.factorial : ℚ)⁻¹) * u x ^ k := by
  rw [← map_pow]
  have hd := evaluate_dpow q u.toAddMonoidHom x 1 hx k
  rw [mul_one, mul_one, smul_eq_mul] at hd
  exact hd

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
