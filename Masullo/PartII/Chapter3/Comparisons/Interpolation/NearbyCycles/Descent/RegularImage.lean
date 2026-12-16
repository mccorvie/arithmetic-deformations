module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularDerived

/-! Complete II.3.8.4.1. Bounded below representatives for the
canonical lift and its image by a right derived functor. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory LiftConstants PrimeComparison.FiniteFixed
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (s : ShortComplex C)
local notation "S" => ShortComplex.map s (CochainComplex.singleFunctor C 0)

/-- The integral source in degree zero. -/
@[expose] public def source : CochainComplex.Plus C :=
  ⟨(S).X₁, 0, inferInstanceAs (((CochainComplex.singleFunctor C 0).obj s.X₁).IsStrictlyGE 0)⟩

/-- The two-term mapping fibre, concentrated in nonnegative degrees. -/
@[expose] public def fibre : CochainComplex.Plus C := by
  have h : (CochainComplex.mappingCone (S).g).IsStrictlyGE (-1) :=
    CochainComplex.isStrictlyGE_mappingCone ((CochainComplex.singleFunctor C 0).map s.g) 0 0 (-1)
  exact ⟨CochainComplex.mappingCocone (S).g, 0,
    CochainComplex.isStrictlyGE_shift (CochainComplex.mappingCone (S).g) (-1) (-1) 0 (by lia)⟩

/-- The canonical map in the bounded below category. -/
@[expose] public def comparison : source s ⟶ fibre s :=
  ObjectProperty.homMk (into (S))

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The actual map on derived sections, using any additive section functor. -/
@[expose] public def image (G : C ⥤ D) [G.Additive] :=
  (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
    (DerivedCategory.Plus.Q.map (comparison s))

variable {s} in
/-- The right derived image of the integral map is still an equivalence
modulo each power after a single regular reduction to an exact sequence. -/
public theorem image_pow {d : ShortComplex C} {u : s ⟶ d}
    {m : ℕ} (h : ExactReduction m u) (G : C ⥤ D) [G.Additive] (r : ℕ) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction (m ^ r)).map (image s G)) :=
  right_derived _ (comparison s) G
    (quasiIso_reduction_pow _ m (quasi_of_exact_reduction h) r)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
