module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Identity

/-! Relative de Rham cohomology in the identity case of Complete I.3.5.5.1. -/

namespace Masullo.ADII.Scholze
open CategoryTheory AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Non-vacuity witness for the hypotheses of the global
part: `Spec R` is proper over itself, and its relative de Rham cohomology is finite
projective in every degree (it is `R` in degree `0` and vanishes elsewhere). -/
public theorem relDeRhamCoh_witness (R : Type) [CommRing R] :
    IsProper (𝟙 (Spec (CommRingCat.of R))) ∧
      ∀ i : ℤ, Module.Finite R (relDeRhamCoh (𝟙 (Spec (CommRingCat.of R))) i) ∧
        Module.Projective R (relDeRhamCoh (𝟙 (Spec (CommRingCat.of R))) i) := by
  exact relDeRhamCoh_identity R (fun _ => relDeRhamMap_choice _)
    (fun f _ G => relEtaleComplex_choice f G) (fun f _ G => relEtaleSections_choice f G)

end Masullo.ADII.Scholze
