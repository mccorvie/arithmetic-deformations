module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Sections
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.ULift

/-! Complete II.3.8.4.1. Functorial finite coefficient comparison and its transition maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory AlgebraicGeometry CochainComplex PrimeComparison FiniteFixed EtaleCoefficients
open CategoryTheory.Category
attribute [local instance] HasDerivedCategory.standard

universe u

variable (Y : Scheme.{u}) (p : ℕ) [NeZero p] {X : CochainComplex AddCommGrpCat.{u} ℤ}
    (c : integralSections Y ⟶ FiniteFixed.lift.{u}.obj X)

/-- A comparison invertible modulo p yields an isomorphism with the scalar
cone at each precision. -/
public def scalarIso (one : IsIso ((derivedReduction p).map c)) (r : ℕ) :
    value Y (p ^ r) ≅ FiniteFixed.lift.{u}.obj (mappingCone (p ^ r • 𝟙 X)) :=
  have := isIso_derivedReduction_pow c p one r
  (integralReductionIso Y (p ^ r)).symm ≪≫ asIso ((derivedReduction (p ^ r)).map c) ≪≫
    mapReductionIso AddCommGrpCat.uliftFunctor.{u+1,u} X (p ^ r)

/-- The square for successive powers uses multiplication by p. -/
public theorem adjacent_powers (p r : ℕ) : p ^ (r + 1) * 1 = p * p ^ r := by
  rw [mul_one, pow_succ']

private theorem transition_formula (r : ℕ) :
    (derivedCoefficientMap (adjacent_powers p r)).app (integralSections Y) ≫
        (integralReductionIso Y (p ^ r)).hom =
      (integralReductionIso Y (p ^ (r+1))).hom ≫ transitionMap Y p (Nat.le_succ r) :=
  integralReductionIso_naturality Y (adjacent_powers p r) (reducePower p (Nat.le_succ r))
    (fun z => by rw [reducePower_intCast, Nat.cast_one, one_mul])

/-- The transition on sections corresponds to multiplication by p on the
source of the cone and the identity on its target. -/
public theorem scalarIso_transition (one : IsIso ((derivedReduction p).map c)) (r : ℕ) :
    transitionMap Y p (Nat.le_succ r) ≫ (scalarIso Y p c one r).hom =
      (scalarIso Y p c one (r+1)).hom ≫
        FiniteFixed.lift.{u}.map ((coefficientMap (adjacent_powers p r)).app X) := by
  have h := transition_formula Y p r
  have ht := (derivedCoefficientMap (adjacent_powers p r)).naturality c
  have hu := mapReductionIso_naturality AddCommGrpCat.uliftFunctor.{u+1,u} X (adjacent_powers p r)
  simp only [scalarIso, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [assoc, assoc, Iso.eq_inv_comp, ← assoc, ← h, assoc, Iso.hom_inv_id_assoc,
    ← assoc, ← ht, assoc]
  exact congrArg ((derivedReduction (p ^ (r+1))).map c ≫ ·) hu

end Masullo.ADIV.Interpolation.NearbyCycles
