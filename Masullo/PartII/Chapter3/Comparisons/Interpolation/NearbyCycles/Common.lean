module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tower

/-! Complete II.3.8.4.1. A common target for the integral complexes.
The two comparison maps need only be invertible after derived reduction
modulo p. This allows the comparison object to be derived p-complete. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory AlgebraicGeometry CochainComplex PrimeComparison FiniteFixed EtaleCoefficients
open CategoryTheory.Category
attribute [local instance] HasDerivedCategory.standard
universe u

/-- Two maps to the same object which become invertible modulo p. -/
structure CommonTarget (p : ℕ) (X Y : DerivedCategory AddCommGrpCat.{u}) where
  target : DerivedCategory AddCommGrpCat.{u}
  left : X ⟶ target
  right : Y ⟶ target
  left_iso : IsIso ((derivedReduction p).map left)
  right_iso : IsIso ((derivedReduction p).map right)

namespace CommonTarget
variable {p : ℕ} {A B C : DerivedCategory AddCommGrpCat.{u}}

/-- An integral arrow invertible modulo p gives a common target. -/
def ofMap (c : A ⟶ B) (h : IsIso ((derivedReduction p).map c)) : CommonTarget p A B :=
  ⟨B, c, 𝟙 B, h, by rw [CategoryTheory.Functor.map_id]; infer_instance⟩

/-- Transport along a change of the complex on the left. -/
def pre (w : CommonTarget p A B) (e : C ≅ A) : CommonTarget p C B :=
  ⟨w.target, e.hom ≫ w.left, w.right,
    by have := w.left_iso; rw [Functor.map_comp]; infer_instance, w.right_iso⟩

/-- Transport along a change of the complex on the right. -/
def post (w : CommonTarget p A B) (e : B ≅ C) : CommonTarget p A C :=
  ⟨w.target, w.left, e.inv ≫ w.right, w.left_iso,
    by have := w.right_iso; rw [Functor.map_comp]; infer_instance⟩

variable (w : CommonTarget p A B)

/-- Common-target comparison at every precision. -/
@[expose] def reduction (r : ℕ) :
    (derivedReduction (p ^ r)).obj A ≅ (derivedReduction (p ^ r)).obj B :=
  have := isIso_derivedReduction_pow w.left p w.left_iso r
  have := isIso_derivedReduction_pow w.right p w.right_iso r
  asIso ((derivedReduction _).map w.left) ≪≫ (asIso ((derivedReduction _).map w.right)).symm

/-- Both maps to the common target are natural for all scalar cone maps,
including both coefficient inclusions and projections. -/
theorem reduction_natural {s r a b : ℕ} (h : p ^ s * b = a * p ^ r) :
    (derivedCoefficientMap h).app A ≫ (w.reduction r).hom =
      (w.reduction s).hom ≫ (derivedCoefficientMap h).app B := by
  have := isIso_derivedReduction_pow w.right p w.right_iso r
  have := isIso_derivedReduction_pow w.right p w.right_iso s
  simp only [reduction, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← cancel_mono ((derivedReduction (p ^ r)).map w.right), assoc, assoc, IsIso.inv_hom_id,
    comp_id, assoc, ← (derivedCoefficientMap h).naturality w.right, assoc,
    IsIso.inv_hom_id_assoc, (derivedCoefficientMap h).naturality w.left]

end CommonTarget

variable (Y : Scheme.{u}) (p : ℕ) [NeZero p] {X : CochainComplex AddCommGrpCat.{u} ℤ}
    (w : CommonTarget p (integralSections Y) (FiniteFixed.lift.{u}.obj X))

/-- Compare the finite étale coefficients directly to the scalar cones. -/
@[expose] def commonScalarIso (r : ℕ) :
    value Y (p ^ r) ≅ FiniteFixed.lift.{u}.obj (mappingCone (p ^ r • 𝟙 X)) :=
  (integralReductionIso Y (p ^ r)).symm ≪≫ w.reduction r ≪≫
    mapReductionIso AddCommGrpCat.uliftFunctor.{u+1,u} X (p ^ r)

/-- The finite comparison commutes with every adjacent reduction. -/
theorem commonScalarIso_transition (r : ℕ) :
    transitionMap Y p (Nat.le_succ r) ≫ (commonScalarIso Y p w r).hom =
      (commonScalarIso Y p w (r+1)).hom ≫
        FiniteFixed.lift.{u}.map ((coefficientMap (adjacent_powers p r)).app X) := by
  have h : (derivedCoefficientMap (adjacent_powers p r)).app (integralSections Y) ≫
        (integralReductionIso Y (p ^ r)).hom =
      (integralReductionIso Y (p ^ (r+1))).hom ≫ transitionMap Y p (Nat.le_succ r) :=
    integralReductionIso_naturality Y (adjacent_powers p r) (reducePower p (Nat.le_succ r))
      (fun z => by rw [reducePower_intCast, Nat.cast_one, one_mul])
  have hu := mapReductionIso_naturality AddCommGrpCat.uliftFunctor.{u+1,u} X (adjacent_powers p r)
  simp only [commonScalarIso, Iso.trans_hom, Iso.symm_hom]
  rw [assoc, assoc, Iso.eq_inv_comp, ← assoc, ← h, assoc, Iso.hom_inv_id_assoc,
    ← assoc, w.reduction_natural, assoc]
  exact congrArg ((w.reduction (r+1)).hom ≫ ·) hu

end Masullo.ADIV.Interpolation.NearbyCycles
