module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueFactor
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers

/-! Complete II.3.8.4.1. Detect a comparison with an injective complex
using an acyclic sheaf that represents the source before sheafification. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
local notation "upZ" => ComplexShape.up ℤ

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [Category* C] [Abelian C] [EnoughInjectives B]
    {N : B} {L : CochainComplex B ℤ} [L.IsStrictlyGE (-1)] [∀ n, Injective (L.X n)]

private theorem single_acyclic (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    (h : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj N))
    (f : (CochainComplex.singleFunctor B 0).obj N ⟶ L) [QuasiIso f] :
    QuasiIso ((G.mapHomologicalComplex upZ).map f) := by
  refine G.quasiIso_mapHomologicalComplex_of_rightAcyclic f ⟨0, inferInstance⟩
    ⟨-1, inferInstance⟩ (fun n ↦ ?_) (fun n ↦ G.rightAcyclic_of_injective _)
  by_cases hn : n = 0
  · subst n
    apply (rightAcyclic_iff_isZero_rightDerived G _).mpr
    intro n hn
    exact (h n hn).of_iso ((G.rightDerived n).mapIso (singleObjXSelf upZ 0 N))
  · have := (isZero_single_obj_X upZ 0 N n hn).injective
    exact G.rightAcyclic_of_injective _

variable {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {U : B ⥤ A} [U.Additive] [U.Full] [U.Faithful]
    (adj : F ⊣ U) (E : A ⥤ C) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] [PreservesFiniteLimits U]

include adj in
/-- Let F be exact sheafification, U the inclusion and E evaluation.
If the source is represented by a sheaf N before sheafification and the
comparison becomes a quasi-isomorphism after sheafification, acyclicity
of N for sections suffices to evaluate the comparison. -/
public theorem evaluate {K : CochainComplex A ℤ}
    (q : K ⟶ (U.mapHomologicalComplex upZ).obj ((CochainComplex.singleFunctor B 0).obj N))
    [QuasiIso q] (t : K ⟶ (U.mapHomologicalComplex upZ).obj L)
    [QuasiIso ((F.mapHomologicalComplex _).map t)]
    (h : ∀ n : ℕ, 0 < n → IsZero (((U ⋙ E).rightDerived n).obj N)) :
    QuasiIso ((E.mapHomologicalComplex _).map t) := by
  have : CochainComplex.IsStrictlyGE ((U.mapHomologicalComplex upZ).obj L) (-1) :=
    (isStrictlyGE_mapHomologicalComplex_obj_iff L U (-1)).mpr inferInstance
  have (n : ℤ) : Injective (((U.mapHomologicalComplex upZ).obj L).X n) :=
    adj.map_injective _ (inferInstanceAs (Injective (L.X n)))
  have := isKInjective_of_injective ((U.mapHomologicalComplex upZ).obj L) (-1)
  obtain ⟨g, ⟨hg⟩⟩ := factor t q
  obtain ⟨f, rfl⟩ := (U.mapHomologicalComplex upZ).map_surjective g
  have := (counit_iff (asIso adj.counit) f).mp ((factor_iff F hg).mp inferInstance)
  exact (factor_iff E hg).mpr (single_acyclic (U ⋙ E) h f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
