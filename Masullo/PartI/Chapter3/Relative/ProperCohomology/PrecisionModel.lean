module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Detection
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.ClassicalCriterion
public import Masullo.PartI.Chapter3.Relative.ProperCohomology

/-! ADII v1 Theorem 9.3.1, pp. 26–27. Complete Theorem I.3.5.5.1,
pp. 107–108, equation (I.3.5.5.2). Rational Taylor comparison on
the relative complex, reduced to the Poincaré problem at precision one.

* `finiteComparison` is natural in smooth algebras. It is surjective in
  each degree (`finite_surjective`) and injective on H⁰ (`finite_mono_zero`).
* `finite_square` gives the reduction square on all cochains.
* `first_iff_classical` identifies the remaining condition for this map
  with positive-degree primitive equations in ordinary PD envelopes.
* `rationalDiagrams_of_classical` assembles the required zigzags assuming
  these equations can be solved for every smooth algebra.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: ADII (9.3.1), p. 27. The actual diagrams with de Rham complexes as
intermediate terms. It remains to compare the special fibre by the ordered
map. No intermediate or transition data at other precisions are required. -/
theorem rationalDiagrams_of_first
    (h1 : ∀ E, QuasiIso ((finiteComparison F 1).app E)) :
    RationalDiagrams (relativeComplex F) := by
  refine ⟨relativeComplex_ratPrecMap_comparison F,
    fun m => relDeRham R ⋙ extC(g[m]), finiteComparison F, fun _ => 𝟙 _, ?_, ?_⟩
  · intro m E
    exact ⟨finite_quasi F E (h1 E) m,
      inferInstanceAs (QuasiIso (𝟙 ((extC(g[m])).obj ((relDeRham R).obj E))))⟩
  · intro m
    let b := ratPrecRed R m
    have e := ratPrecRed_comp_ratPrecMap R m
    refine ⟨transition (f[m+1]) b (f[m]) e, ?_⟩
    intro E n
    exact ⟨transition_comparison F E (f[m+1]) (rational R (m+1)) b (f[m]) (rational R m)
        (parameter_nilpotent R (m+1)) (parameter_nilpotent R m) e n,
      transition_gen E (f[m+1]) b (f[m]) e n⟩

/-- Paper: Complete I.3.5.5.1, p. 108. For the rational comparison of
the relative model it suffices to solve the primitive equations at finite
presentations of the special fibre. -/
theorem rationalDiagrams_of_stages (h : ∀ E, StagePrimitives F E) :
    RationalDiagrams (relativeComplex F) :=
  rationalDiagrams_of_first F (fun E => (first_iff_stages F E).mpr (h E))

/-- Paper: Complete I.3.5.5.1, p. 108. Only the strictly positive
degrees of the special PD primitive problem remain. -/
theorem rationalDiagrams_of_positive (h : ∀ E, PositivePrimitives F E) :
    RationalDiagrams (relativeComplex F) :=
  rationalDiagrams_of_first F (fun E => (first_iff_positive F E).mpr (h E))

/-- Paper: Complete (I.3.5.5.2), p. 108. The rational diagrams follow
from positive-degree primitive equations in ordinary factorial PD rings. -/
theorem rationalDiagrams_of_classical (h : ∀ E, ClassicalPrimitives F E) :
    RationalDiagrams (relativeComplex F) :=
  rationalDiagrams_of_first F (fun E => (first_iff_classical F E).mpr (h E))

end Masullo.ADII.Scholze.RelativeTotal.Precision
