module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueAcyclic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueProjection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueUnit
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-! Complete II.3.8.4.1. Compare derived reduction with sections of an
ordinary quotient that is a sheaf and has no higher cohomology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [Category* C] [Abelian C] [EnoughInjectives B]
    {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {U : B ⥤ A} [U.Additive] [U.Full] [U.Faithful] [PreservesFiniteLimits U]
    (adj : F ⊣ U) (E : A ⥤ C) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] {M : A} {N : B} (I : InjectiveResolution (F.obj M))
    {m : ℕ} {π : M ⟶ U.obj N} {w : (m • 𝟙 M) ≫ π = 0}

private theorem bounded :
    CochainComplex.IsStrictlyGE ((modFunctor B m).obj I.cocomplex) (-1) :=
  isStrictlyGE_mappingCone (m • 𝟙 I.cochainComplex) 0 0 (-1)

private theorem injective (i : ℤ) :
    Injective (((modFunctor B m).obj I.cocomplex).X i) :=
  Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod
    (m • 𝟙 I.cochainComplex) i (i + 1) rfl).symm inferInstance

/-- Recovery for a regular scalar quotient. The target of the presentation
is already a sheaf, so an acyclicity test on it suffices for the integral
comparison after reduction. -/
public theorem compare
    (t : (single₀ A).obj M ⟶ (U.mapHomologicalComplex upN).obj I.cocomplex)
    (ht : t.f 0 = adj.unit.app M ≫ U.map (I.ι.f 0))
    (hπ : (ShortComplex.mk _ _ w).ShortExact)
    (h : ∀ n : ℕ, 0 < n → IsZero (((U ⋙ E).rightDerived n).obj N)) :
    QuasiIso ((modFunctor C m).map ((E.mapHomologicalComplex _).map t)) := by
  obtain ⟨q, hq⟩ := projection U hπ
  let i := (interchange U m).app I.cocomplex
  let f := (modFunctor A m).map t
  have hf : QuasiIso ((F.mapHomologicalComplex upZ).map f) :=
    (interchange_iff F m t).mp (mod_quasi m _ (unit_quasi adj I t ht))
  have : QuasiIso ((F.mapHomologicalComplex upZ).map (f ≫ i.hom)) := by
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  have := bounded (m := m) I
  have := injective (m := m) I
  have hy := evaluate adj E q (f ≫ i.hom) h
  rw [Functor.map_comp] at hy
  apply (interchange_iff E m t).mpr
  exact (quasiIso_iff_comp_right _ ((E.mapHomologicalComplex upZ).map i.hom)).mp hy

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
