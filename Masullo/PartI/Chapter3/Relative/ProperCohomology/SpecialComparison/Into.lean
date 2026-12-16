module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Horizontal
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Retract
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Vertical

/-! The chosen section of the smooth column intertwines continuous
PD derivations. The restriction to R is constant because all vertices
agree on the given relative scalar action. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

open AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "X(" E ")" => Functor.obj (diagonalModules F) E
local notation "DR(" E ")" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

open scoped TensorProduct
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X(E)
local notation "C" => Functor.obj (diagonalAlgebras F) E

attribute [local instance] lastAlgebra lastTower
local notation "L(" n "," q ")" => V(E,n) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)] Ω(E,q)
local notation "u₀" => exteriorPower.ιMulti (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
  0 (Fin.elim0 : Fin 0 → KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

open Affine.ClassicalCech (pdCompletion toPDCompletion pdProjection)
open Affine.ClassicalCech.PDVertical
local notation "P(" k ")" => pdCompletion D(E,k)
local notation "W(" k ")" => P(k) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]
  (KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

attribute [local instance] distinguishedAlgebra smooth_relative

open Affine.ClassicalCech (pdCompletionFunctor FactorialContinuous pdCompletionFunctor_map)
open Affine.ClassicalCech.Column
attribute [local instance] polynomialConnectionAlgebra

variable (n : ℕ)
local notation "H" => D(E,n)
local notation "omit" => Presentation.substitution (Presentation.refl (identity F E))
  (Fin.castSucc : Fin (n+1) → Fin (n+2))
local notation "inc" => pdCompletionFunctor.map omit
variable (m : ℕ)
local notation "Y" => MvPolynomial (Fin m) ℤ
local notation "Q" => DividedPowerRing.of (PDPoly H m) _ (PDPoly.Mixed.jointPowers H m)
local notation "T" => pdCompletion Q
local notation "ΩT" => (T ⊗[Y] (KaehlerDifferential ℤ Y))
local notation "coeff" => pdCompletionFunctor.map (polynomialCoeff H m)

theorem inc_old (x : P(n)) : inc x = old F E n x := by
  have he : (Fin.castSucc : Fin (n+1) → Fin (n+2)) =
      (SimplexCategory.δ (Fin.last (n+1))).toOrderHom := by
    funext i
    exact (Fin.succAbove_last_apply i).symm
  refine (RingHom.congr_fun (pdCompletionFunctor_map omit) x).trans ?_
  rw [he]
  rfl

theorem inc_vertex (i : Fin (n+1)) (x : E.obj) :
    inc (vertex F E ⦋n⦌ i x) = vertex F E ⦋n+1⦌ i.castSucc x := by
  refine (inc_old F E n _).trans ?_
  refine (vertex_simplex F (E := E) (SimplexCategory.δ (Fin.last (n+1))) i x).trans ?_
  exact congrArg (fun j => vertex F E ⦋n+1⦌ j x) (Fin.succAbove_last_apply i)

theorem inc_scalar (x : R) :
    inc (vertex F E ⦋n⦌ 0 (algebraMap R E.obj x)) =
      algebraMap E.obj P(n+1) (algebraMap R E.obj x) :=
  (inc_vertex F E n 0 _).trans ((vertex_scalar F E _ _ x).trans
    (vertex_scalar F E ⦋n+1⦌ (Fin.last _) x).symm)

theorem distinguishedD_continuous :
    ModuleContinuous H H (distinguishedD F E n) :=
  limitDerivation_continuous H (M := W(n)) (envelopeD F E n)

/-- The induced one-form map in the direction of the section. -/
theorem into_free (i : P(n+1) ⟶ T) (ci : FactorialContinuous i)
    (hi : inc ≫ i = coeff) :
    ∃ u : W(n+1) →ₛₗ[i.toRingHom] ΩT,
      ∀ x, u (distinguishedD F E (n+1) x) = freeD H m (i x) := by
  have h (x : P(n)) : freeD H m (i (inc x)) = 0 :=
    (congrArg (freeD H m) (ConcreteCategory.congr_hom hi x)).trans (freeD_coeff H m x)
  obtain ⟨u,hu⟩ := oneFormAlong (L := R) (A := E.obj) i.toRingHom (freeD H m).toDerivation
    (fun l => by rw [← inc_scalar]; exact h _)
  refine ⟨u, (identity F E).along (n := n+1) («T» := Q) (M := ΩT) (L := W(n+1))
    i u (distinguishedD F E (n+1)) (freeD H m) ci (distinguishedD_continuous F E (n+1))
      (freeD_continuous H m) ?_⟩
  intro j a
  change u (distinguishedD F E (n+1) (vertex F E ⦋n+1⦌ j a)) =
    freeD H m (i (vertex F E ⦋n+1⦌ j a))
  erw [distinguishedD_vertex F E (n+1) j a]
  cases j using Fin.lastCases with
  | last =>
    erw [ite_eq_left rfl]
    exact hu a
  | cast j =>
    erw [ite_eq_right (Fin.castSucc_ne_last j), map_zero]
    exact ((congrArg (fun z : P(n+1) => freeD H m (i z)) (inc_vertex F E n j a).symm).trans
      (h _)).symm

end Masullo.ADII.Scholze.SpecialComparison
