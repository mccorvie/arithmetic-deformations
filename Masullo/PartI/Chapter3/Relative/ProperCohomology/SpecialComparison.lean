module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ChainModel
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Unramified
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Poincare
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Exact

/-!
# The relative comparison on the special fibre

For ADII 9.3.1 and Complete I.3.5.5.1 the common complex can be taken to
be relative de Rham itself. First evaluate the finite-generator nerve
on the smooth diagonal, using the GB comparison at each stage. Then send
an ordered tensor of vertex values to its coefficient times the wedge
of the remaining differentials. This map is natural even for substitutions
identifying labels. Only the proof of exactness chooses polynomial lifts.
-/

public section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory RelativeNerve RelativeTotal HomologicalComplex
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)

/-- Paper: ADII 9.3.1, p. 26. The ordered form map on the normalized
relative diagonal is a quasi-isomorphism at every smooth algebra. -/
theorem normalizedForms_quasiIso (E : Sm) : QuasiIso ((normalizedForms F).app E) :=
  quasiIso_comp _ _ (hφ := inclusion_quasiIso ((diagonalModules F).obj E))
    (hφ' := (vertical F E).alternating_quasiIso (vertical_poincare F E))

/-- Paper: Complete I.3.5.5.1, pp. 107–108. The natural R-linear comparison
from the normalized special fibre to relative forms is a quasi-isomorphism. -/
theorem specialToForms_quasiIso (E : Sm) : QuasiIso ((specialToForms F).app E) :=
  (vertical F E).quasiIso (vertical_poincare F E)

/-- Paper: ADII 9.3.1, p. 26, Complete I.3.5.5.1, pp. 107–108.
The special-fibre input to `RelativeTotal.chainModel_of_comparisons`
with the relative de Rham functor as the common target. -/
theorem hfibre :
    ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
        (u : specialModules F ⋙ normalization R ⟶ W) (v : relDeRham R ⟶ W),
        ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E) :=
  ⟨relDeRham R, specialToForms F, 𝟙 _, fun E =>
    ⟨specialToForms_quasiIso F E, quasiIso_of_isIso (𝟙 _)⟩⟩

section Assembly

attribute [local instance] HasDerivedCategory.standard
local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete I.3.5.5.1, pp. 107–108. For the existing chain model
the two remaining inputs are the rational diagrams and the frame comparison. -/
theorem chainModel_of_rational_and_frame (hrat : RationalDiagrams (relativeComplex F))
    (hframe : ∀ (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj),
      L.base = F → Nonempty (DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
        DerivedCategory.Q.obj (L.relComplex.extend emb))) :
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
      ProperProjective (relativeComplex F) :=
  chainModel_of_comparisons F hrat (hfibre F) hframe

end Assembly

end Masullo.ADII.Scholze.SpecialComparison
