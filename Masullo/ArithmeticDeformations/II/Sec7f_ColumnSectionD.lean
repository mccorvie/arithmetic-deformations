module

public import Masullo.ArithmeticDeformations.II.Sec7f_ColumnSplit
public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_FlatSlots
import Masullo.ArithmeticDeformations.II.Sec7f_DerivationRestriction

/-!
# One-forms along the section of the smooth column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
Differentiate the lift of the distinguished copy relative to the old
coefficients. The completed vertex comparison then gives compatibility
with the partial PD differential on the entire completed envelope.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline KaehlerDifferential PDVertical
open scoped TensorProduct

section Kaehler

variable (R : Type) {S B M : Type} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [AddCommGroup M] [Module B M] (f : S →+* B) (δ : Derivation ℤ B M)

/-- Pull back a derivation along the coefficient map, then restrict it to
the distinguished algebra. The target can be any module over `B`. -/
private def oneFormAlong : S ⊗[R] Ω[R⁄ℤ] →ₛₗ[f] M :=
  δ.liftKaehlerDifferential ∘ₛₗ Connection.mapKaehler f ∘ₛₗ mapBaseChange ℤ R S

private theorem oneFormAlong_tmul_D (s : S) (a : R) :
    oneFormAlong R f δ (s ⊗ₜ[R] D ℤ R a) = f s • δ (f (algebraMap R S a)) := by
  rw [oneFormAlong, LinearMap.comp_apply, LinearMap.comp_apply, mapBaseChange_tmul,
    map_D, map_smulₛₗ, Connection.mapKaehler_D, map_smul, Derivation.liftKaehlerDifferential_comp_D]

end Kaehler

local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : MvPolynomial (Fin d) ℤ →+* A.obj)
local notation "D₀" => DividedPowerEnvelope.object (envelope A n)
local notation "E" => DividedPowerEnvelope.object (envelope A (n+1))
local notation "V" => pdCompletion E
local notation "T" => pdCompletion (polynomialPD D₀ d)
local notation "P" => PDPoly D₀ d
local notation "ΩP" => dividedPowerDifferentials (A := D₀) (PDPoly.gamma D₀ d)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The map on one-forms induced
by the smooth section into the completed relative PD polynomial ring. -/
def toPolynomialOneForm (hπ : Function.Surjective π) :
    letI : Algebra A.obj V := (star A (n+1)).toAlgebra
    letI : Algebra P T := jointCompletionAlgebra D₀ d
    V ⊗[A.obj] Ω[A.obj⁄ℤ] →ₛₗ[(toPolynomial A n π hπ).toRingHom] T ⊗[P] ΩP :=
  letI : Algebra A.obj V := (star A (n+1)).toAlgebra
  letI : Algebra P T := jointCompletionAlgebra D₀ d
  oneFormAlong (M := T ⊗[P] ΩP) A.obj (toPolynomial A n π hπ).toRingHom
    (completedPolynomialDerivation D₀ d).toDerivation

/-- On a pure tensor, transport the coefficient and differentiate the
image of the distinguished variable. -/
theorem toPolynomialOneForm_tmul_D (hπ : Function.Surjective π) (x : V) (a : A.obj) :
    letI : Algebra A.obj V := (star A (n+1)).toAlgebra
    letI : Algebra P T := jointCompletionAlgebra D₀ d
    toPolynomialOneForm A n π hπ (x ⊗ₜ[A.obj] D ℤ A.obj a) =
      toPolynomial A n π hπ x • (show T ⊗[P] ΩP from
        completedPolynomialDerivation D₀ d (toPolynomial A n π hπ (star A (n+1) a))) := by
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  let : Algebra P T := jointCompletionAlgebra D₀ d
  exact oneFormAlong_tmul_D (M := T ⊗[P] ΩP) A.obj (toPolynomial A n π hπ).toRingHom
    (completedPolynomialDerivation D₀ d).toDerivation x a

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The image of `1 ⊗ da` is
the relative differential of the lift of `a`. -/
theorem toPolynomialOneForm_one_tmul_D (hπ : Function.Surjective π) (a : A.obj) :
    letI : Algebra A.obj V := (star A (n+1)).toAlgebra
    toPolynomialOneForm A n π hπ ((1 : V) ⊗ₜ[A.obj] D ℤ A.obj a) =
      completedPolynomialDerivation D₀ d (toPolynomial A n π hπ (star A (n+1) a)) := by
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  let : Algebra P T := jointCompletionAlgebra D₀ d
  rw [toPolynomialOneForm_tmul_D, show toPolynomial A n π hπ 1 = 1 from
    map_one (toPolynomial A n π hπ).toRingHom, one_smul]

/-- The completed relative derivative kills the image of every old coefficient. -/
theorem completedPolynomialDerivation_toPolynomial_oldSlot (hπ : Function.Surjective π)
    (x : pdCompletion D₀) :
    completedPolynomialDerivation D₀ d (toPolynomial A n π hπ (oldSlot A n x)) = 0 := by
  rw [toPolynomial_oldSlot]
  exact completedPolynomialDerivation_completedCoeff D₀ d x

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The section intertwines the
distinguished-slot derivation and the completed relative PD derivation. -/
theorem toPolynomialOneForm_slotPDDerivation (hπ : Function.Surjective π) (x : V) :
    toPolynomialOneForm A n π hπ (slotPDDerivation A (n+1) x) =
      completedPolynomialDerivation D₀ d (toPolynomial A n π hπ x) := by
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  let : Algebra P T := jointCompletionAlgebra D₀ d
  have : Module.Finite T (T ⊗[P] ΩP) :=
    Module.Finite.of_basis (completedPolynomialDifferentialBasis D₀ d)
  have : Module.Free T (T ⊗[P] ΩP) :=
    Module.Free.of_basis (completedPolynomialDifferentialBasis D₀ d)
  refine completedVertexDerivation_compare (A := A) (n := n+1) (D := polynomialPD D₀ d)
    (L := V ⊗[A.obj] Ω[A.obj⁄ℤ]) (M := T ⊗[P] ΩP) (f := toPolynomial A n π hπ)
    (toPolynomialOneForm A n π hπ) (slotPDDerivation A (n+1)) (completedPolynomialDerivation D₀ d)
    (toPolynomial_continuous A n π hπ) (slotConnection_continuous A (n+1))
    (completedPolynomialDerivation_continuous D₀ d) ?_ x
  refine Fin.lastCases ?_ ?_
  · intro a
    rw [slotPDDerivation_vertex, ite_eq_left rfl]
    exact toPolynomialOneForm_one_tmul_D A n π hπ a
  · intro i a
    have ho : oldSlot A n (toPDCompletion D₀ (vertex A i a)) =
        toPDCompletion E (vertex A i.castSucc a) := oldSlot_vertex A i a
    rw [slotPDDerivation_vertex, ite_eq_right (Fin.castSucc_ne_last i), map_zero, ← ho]
    exact (completedPolynomialDerivation_toPolynomial_oldSlot A n π hπ
      (toPDCompletion D₀ (vertex A i a))).symm

end Masullo.ADII.Affine.ClassicalCech.Column
