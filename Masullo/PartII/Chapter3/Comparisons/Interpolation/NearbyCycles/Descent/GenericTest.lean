module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCriterion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCycles
public import Mathlib.Algebra.Homology.SingleHomology

/-! Complete II.3.8.4.1. Reduction of the integral map to big-site
generic cochains on an individual test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry TauCeti Reflection
open PrimeComparison.EtaleCoefficients PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation "N" => ComplexShape.embeddingUpNat
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

private theorem outside (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (i : ℤ) (hi : i < 0) : IsZero ((H i).obj (Q.obj (K.extend N))) := by
  refine IsZero.of_iso ?_ ((homologyFunctorFactors _ i).app (K.extend N))
  exact (K.extend_exactAt N i (fun j ↦ by rw [ComplexShape.embeddingUpNat_f]; omega)).isZero_homology

private theorem concentrated (A : AddCommGrpCat.{u}) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((H i).obj (Q.obj (((CochainComplex.single₀ _).obj A).extend N))) := by
  by_cases h : i < 0
  · exact outside _ i h
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
  let K := (CochainComplex.single₀ _).obj A
  exact (HomologicalComplex.isZero_single_obj_homology (.up ℕ) 0 A j (by omega)).of_iso
    ((homologyFunctorFactors _ _).app (K.extend N) ≪≫
      K.extendHomologyIso N (ComplexShape.embeddingUpNat_f j))

private theorem extend_zero {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (h : QuasiIsoAt f 0) :
    IsIso ((H 0).map (Q.map (HomologicalComplex.extendMap f N))) := by
  have t : QuasiIsoAt (HomologicalComplex.extendMap f N) 0 :=
    (HomologicalComplex.quasiIsoAt_extendMap_iff f N (j := 0) (j' := 0) (by simp)).mpr h
  rw [quasiIsoAt_iff_isIso_homologyMap] at t
  exact (NatIso.isIso_map_iff (homologyFunctorFactors _ 0) _).mpr t

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {J : Ideal T} {R : CommAlgCat.{u} (T ⧸ J)} {e : T}

/-- On every perfect marked test whose punctured completion has no higher
cohomology with mod-p coefficients, the actual lift is a mod-p equivalence. -/
public theorem on_test (he : J = Ideal.span {e}) (X : (tests p R).FullSubcategory)
    (hz : let S := (Generic.perfectResidue p R).obj X
          let W := AdicCompletion (Ideal.span {(p.val : S)}) S
          let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
          ∀ i : ℤ, 0 < i → IsZero ((H i).obj (value Y p.val))) :
    QuasiIso ((PrimeComparison.FiniteFixed.reduction p.val).map
      (HomologicalComplex.extendMap ((LiftConstants.genericLift he).app X) N)) := by
  rw [← isIso_derivedReduction_map_iff]
  exact criterion _ p.val hz _ (Generic.integralIso p.val ((Generic.perfectResidue p R).obj X))
    (concentrated _) (outside _) (extend_zero _ (LiftConstants.genericLift_zero he X))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
