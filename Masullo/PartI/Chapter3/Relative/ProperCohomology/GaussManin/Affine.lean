module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Boundary
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Specialization
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Complete I.3.5.5.2, p. 109. Equality on actual affine cohomology,
using the same chain comparison as the comparison of relative models. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open HomologicalComplex

section Scalars

variable {B C : Type} [CommRing B] [CommRing C] (b : B →+* C)
  {K : CochainComplex (ModuleCat.{0} B) ℕ} {L : CochainComplex (ModuleCat.{0} C) ℕ}
local notation "U" => ModuleCat.restrictScalars b

/-- Restriction-of-scalars comparison induced by the ordinary kernel
and quotient maps defining cohomology. -/
def restrictIso (L : CochainComplex (ModuleCat.{0} C) ℕ) (n : ℕ) :
    (((U).mapHomologicalComplex (.up ℕ)).obj L).homology n ≅ (U).obj (L.homology n) :=
  (((L.sc n).leftHomologyData.map (U)).homologyIso ≪≫ (U).mapIso (L.sc n).leftHomologyIso)

private theorem restrict_rep (n : ℕ)
    (z : (((U).mapHomologicalComplex (.up ℕ)).obj L).cycles n) :
    Represents L n ((((U).mapHomologicalComplex (.up ℕ)).obj L).iCycles n z)
      ((restrictIso b L n).hom ((((U).mapHomologicalComplex (.up ℕ)).obj L).homologyπ n z)) := by
  let S := L.sc n
  let H := S.leftHomologyData.map (U)
  refine ⟨H.cyclesIso.hom z, ConcreteCategory.congr_hom H.cyclesIso_hom_comp_i z, ?_⟩
  have e := ConcreteCategory.congr_hom H.homologyπ_comp_homologyIso_hom z
  exact congrArg ((U).map S.leftHomologyIso.hom) e.symm

/-- An actual map on cohomology from a cochain map linear over a scalar change. -/
def specializeH (g : K ⟶ ((U).mapHomologicalComplex (.up ℕ)).obj L) (n : ℕ) :
    K.homology n ⟶ (U).obj (L.homology n) :=
  homologyMap g n ≫ (restrictIso b L n).hom

theorem specializeH_rep (g : K ⟶ ((U).mapHomologicalComplex (.up ℕ)).obj L)
    (n : ℕ) (z : K.cycles n) :
    Represents L n (g.f n (K.iCycles n z)) (specializeH b g n (K.homologyπ n z)) := by
  have h := restrict_rep b (L := L) n (cyclesMap g n z)
  have he := ConcreteCategory.congr_hom (cyclesMap_i g n) z
  have hπ := ConcreteCategory.congr_hom (homologyπ_naturality g n) z
  change Represents L n _ ((restrictIso b L n).hom (homologyMap g n (K.homologyπ n z)))
  exact (show g.f n (K.iCycles n z) = _ from he.symm) ▸ (by
    rw [show homologyMap g n (K.homologyπ n z) = _ from hπ]
    exact h)

end Scalars

variable (E) (n : ℕ)
local notation "T" => Functor.obj (RelativeNerve.normalized F) E
local notation "DR" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
local notation "Q" => ModuleCat.restrictScalars (constAug R)

/-- Specialize via modelIso, reduceCochains and specialToForms. -/
@[expose] def toForms : (T) ⟶ ((Q).mapHomologicalComplex (.up ℕ)).obj (DR) :=
  (reduction F).app E ≫ ((Q).mapHomologicalComplex (.up ℕ)).map ((specialToForms F).app E)

/-- The specialization on the affine cohomology carrying affineConnection. -/
def toFormsH : (T).homology n ⟶ (Q).obj ((DR).homology n) :=
  specializeH (constAug R) (L := DR) (toForms F E) n

theorem lift_rep (z : (T).cycles n) :
    Represents (DR) n (project n E (lift F n E ((T).iCycles n z)))
      (toFormsH F E n ((T).homologyπ n z)) := by
  rw [project_lift]
  exact specializeH_rep (constAug R) (L := DR) (toForms F E) n z

/-- Paper: Complete Corollary I.3.5.5.2, p. 109, affine comparison.
The ordinary boundary of the specialization equals the specialization of
the actual Jackson operator on every cohomology class and in every direction. -/
theorem affine_boundary (i : Fin d) (x : (T).homology n) :
    boundary F E n i (toFormsH F E n x) =
      toFormsH F E n ((affineConnection F E n).D i x) := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((T).homologyπ n)).mp inferInstance x
  rw [affineConnection_D]
  apply boundary_eq
  refine ⟨_, lift_rep F E n z, ?_⟩
  have hz : (T).d n (n+1) ((T).iCycles n z) = 0 :=
    ConcreteCategory.congr_hom ((T).iCycles_d n (n+1)) z
  have h := lift_rep F E n (((normalizedConnection F E).cycles n).D i z)
  rw [(normalizedConnection F E).iCycles_D] at h
  rw [lift_cycle F n E _ hz, ← baseWedge_apply, component_baseWedge]
  exact h

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
