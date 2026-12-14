module

public import Masullo.GeneralBases.Sec2b
public import Mathlib.RingTheory.Etale.Basic

/-! # The smooth presentation and its factorial completion (GB §3.2) -/

public section
noncomputable section
namespace Masullo

universe u
variable {A : DividedPowerRing.{u}}

/-- Paper: GB §3.2, p. 10. A smooth presentation of the fixed finite type algebra. -/
structure CrystalPresentation (S : CrisBase A) where
  P : Type u
  [ring : CommRing P]
  [algebra : Algebra A P]
  [smooth : Algebra.Smooth A P]
  π : P →ₐ[A] S.R
  surjective : Function.Surjective π

attribute [instance] CrystalPresentation.ring CrystalPresentation.algebra CrystalPresentation.smooth

namespace CrystalPresentation
variable {S : CrisBase A} (T : CrystalPresentation S)

/-- Paper: GB §3.2, p. 10. An étale polynomial chart of relative dimension `dim`. -/
structure Frame where
  dim : ℕ
  coord : Fin dim → T.P
  etale : letI := (MvPolynomial.aeval (R := A) coord).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin dim) A) T.P

/-- Paper: GB §3.2, p. 10. The compatible envelope of the kernel over the prescribed base. -/
@[expose] def envelope := compatibleEnvelope A (algebraMap A T.P) (RingHom.ker T.π.toRingHom)

/-- Paper: GB §3.2, p. 10. The factorial filtration on the original envelope. -/
@[expose] def filtration : System T.envelope.object := pdSystem T.envelope.object.dividedPowers

/-- Paper: GB §3.2, p. 10. The pd-adic completion of the compatible envelope,
formed with the factorial ideals of the original envelope. -/
def CompletedRing : Type u := T.filtration.limit

instance instCompletedRingCommRing : CommRing T.CompletedRing :=
  inferInstanceAs (CommRing T.filtration.limit)

/-- Paper: GB §3.2, p. 10. A completed scalar is a compatible family of residues. -/
def completionEquiv : T.CompletedRing ≃+* T.filtration.limit :=
  RingEquiv.refl _

/-- Paper: GB §3.2, p. 10. The map from the smooth presenting algebra to the completion. -/
def toCompletion : T.P →+* T.CompletedRing :=
  T.completionEquiv.symm.toRingHom.comp (T.filtration.of.comp T.envelope.map)

variable [Algebra.FiniteType A S.R]

/-- Paper: GB §3.2, p. 10. Index `r` denotes printed level `r+1`. -/
@[expose] def fiber (r : ℕ) : Cris S :=
  Cris.ofPresentation S T.π T.surjective
    ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, Nat.zero_lt_succ _⟩

/-- Paper: GB §3.2, p. 10. The quotient map on the presentation parameters. -/
@[expose] def parameterMap (r : ℕ) : T.P →+* (T.fiber r).B :=
  (Ideal.Quotient.mk (T.filtration.level (r+1))).comp T.envelope.map

/-- Paper: GB §3.2, p. 10. Evaluation of a completed scalar in the original quotient. -/
@[expose] def scalarProjection (r : ℕ) : T.CompletedRing →+* (T.fiber r).B :=
  ((Pi.evalRingHom _ (r+1)).comp T.filtration.limit.subtype).comp T.completionEquiv.toRingHom

/-- Paper: GB §3.2, p. 10. The projection reads the positive-level residue of a family. -/
theorem scalarProjection_apply (r : ℕ) (a : T.CompletedRing) :
    T.scalarProjection r a = (T.completionEquiv a).val (r+1) := rfl

/-- Paper: GB §3.2, p. 10. Projecting a presentation scalar gives its class in the quotient. -/
theorem scalarProjection_toCompletion (r : ℕ) (t : T.P) :
    T.scalarProjection r (T.toCompletion t) = T.parameterMap r t := by rfl

/-- Paper: GB (3.2.1), p. 10. Reduction between two consecutive positive levels. -/
@[expose] def ringStep (r : ℕ) : (T.fiber (r+1)).B →+* (T.fiber r).B :=
  T.filtration.step (r+1)

end CrystalPresentation
end Masullo
