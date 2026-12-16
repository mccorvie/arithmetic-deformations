module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueSite
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueIntegral

/-! Complete II.3.8.4.1. The geometric input on the fixed side is
descent and higher acyclicity of the ordinary mod-p Laurent presheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

open TauCeti PrimeComparison DerivedCategory LiftConstants FixedRecovery
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "J" => testTopology p R
local notation "N" => laurentDiagram p R e ⋙ residueGroups p

/-- Recovery after reduction at a perfected simplex from the sheaf
condition and ordinary positive-degree vanishing there. -/
public theorem recovers
    (I : InjectiveResolution ((presheafToSheaf J _).obj (coefficients p R e)))
    (a : SimplexCategory) (hN : Presheaf.IsSheaf J N)
    (h : ∀ n : ℕ, 0 < n → IsZero
      ((((sheafSections J AddCommGrpCat.{u+1}).obj ((simplices he D).obj a)).rightDerived n).obj
        ⟨N, hN⟩)) :
    FixedRecovery.recovers he D I a :=
  site J I (simplices he D) a (reduce_groups p R e) hN h

/-- The mod-p Laurent presheaf need only be acyclic on the perfected
universal terms to obtain the right input of the marked presentation. -/
public theorem common (hN : Presheaf.IsSheaf J N)
    (h : ∀ (a : SimplexCategory) (n : ℕ), 0 < n → IsZero
      ((((sheafSections J AddCommGrpCat.{u+1}).obj ((simplices he D).obj a)).rightDerived n).obj
        ⟨N, hN⟩)) :
    Nonempty (CommonTarget p.val
      (Q.obj (completedFixed p (Reflection.action he D))) (ResidueFibre.fixed p R e)) :=
  of_recovery he D (fun I a ↦ recovers he D I a hN (h a))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
