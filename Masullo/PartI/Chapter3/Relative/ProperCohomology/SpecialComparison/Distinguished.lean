module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Graph
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Connection
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Slots

/-! The distinguished relative PD derivation on the full completed
identity nerve. This is the coefficient construction of ADII 7.2.2
over the polynomial base, with differentials relative to R. -/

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

@[expose, instance_reducible] def distinguishedAlgebra (n : ℕ) : Algebra E.obj P(n) :=
  lastAlgebra F E n

theorem smooth_relative : Algebra.Smooth R E.obj := E.property

attribute [local instance] distinguishedAlgebra smooth_relative

private def factorD (n : ℕ) (i : Fin (n+1)) : E.obj →+ W(n) :=
  if i = Fin.last n then
    ((TensorProduct.mk E.obj P(n) (KaehlerDifferential R E.obj) 1).toAddMonoidHom.comp
      (D R E.obj).toLinearMap.toAddMonoidHom)
  else 0

private theorem exists_pd (n : ℕ) :
    letI := Module.compHom W(n) (toPDCompletion D(E,n)).toRingHom
    ∃! δ : DividedPowerDerivation ℤ D(E,n) (algebraMap ℤ D(E,n)) W(n),
      ∀ i x, δ ((identity F E).vertex i x) = factorD F E n i x := by
  let _ := Module.compHom W(n) (toPDCompletion D(E,n)).toRingHom
  apply (identity F E).vertex_derivation (factorD F E n)
  · intro i a
    by_cases hi : i = Fin.last n
    · rw [factorD, ite_eq_left hi]
      change (1 : P(n)) ⊗ₜ[E.obj] D R E.obj (algebraMap R E.obj (F.x a)) = 0
      rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
    · rw [factorD, ite_eq_right hi]
      rfl
  · intro i x y
    by_cases hi : i = Fin.last n
    · subst i
      change E.obj at x y
      rw [factorD, ite_eq_left rfl]
      change (1 : P(n)) ⊗ₜ[E.obj] D R E.obj (x * y) =
        (x : E.obj) • ((1 : P(n)) ⊗ₜ[E.obj] D R E.obj y) +
        (y : E.obj) • ((1 : P(n)) ⊗ₜ[E.obj] D R E.obj x)
      rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
    · rw [factorD, ite_eq_right hi]
      change (0 : W(n)) = (identity F E).vertex i x • (0 : W(n)) +
        (identity F E).vertex i y • (0 : W(n))
      rw [smul_zero, smul_zero, add_zero]

/-- Partial PD derivative of the uncompleted envelope. -/
def envelopeD (n : ℕ) :
    letI := Module.compHom W(n) (toPDCompletion D(E,n)).toRingHom
    DividedPowerDerivation ℤ D(E,n) (algebraMap ℤ D(E,n)) W(n) :=
  (exists_pd F E n).choose

theorem envelopeD_vertex (n : ℕ) (i : Fin (n+1)) (x : E.obj) :
    envelopeD F E n ((identity F E).vertex i x) =
      if i = Fin.last n then (1 : P(n)) ⊗ₜ[E.obj] D R E.obj x else 0 := by
  refine ((exists_pd F E n).choose_spec.1 i x).trans ?_
  rw [factorD]
  split <;> rfl

/-- Continuously extend the derivative using finite projective coefficients. -/
@[expose] def distinguishedD (n : ℕ) :
    DividedPowerDerivation ℤ P(n) (algebraMap ℤ P(n)) W(n) :=
  limitPDDerivation D(E,n) (M := W(n)) (envelopeD F E n)

theorem distinguishedD_vertex (n : ℕ) (i : Fin (n+1)) (x : E.obj) :
    distinguishedD F E n (vertex F E ⦋n⦌ i x) =
      if i = Fin.last n then (1 : P(n)) ⊗ₜ[E.obj] D R E.obj x else 0 :=
  (limitDerivation_of D(E,n) (M := W(n)) (envelopeD F E n)
    ((identity F E).vertex i x)).trans (envelopeD_vertex F E n i x)

theorem distinguishedD_last (n : ℕ) (x : E.obj) :
    distinguishedD F E n (algebraMap E.obj P(n) x) = (1 : P(n)) ⊗ₜ[E.obj] D R E.obj x :=
  (distinguishedD_vertex F E n (Fin.last n) x).trans (ite_eq_left rfl)

theorem connection_leibniz {B L T : Type} [CommRing B] [CommRing L] [Algebra B L]
    [CommRing T] [Algebra L T]
    (δ : Derivation ℤ T (T ⊗[L] KaehlerDifferential B L))
    (h : ∀ a, δ (algebraMap L T a) = (1 : T) ⊗ₜ[L] D B L a) (a : L) (x : T) :
    δ (a • x) = a • δ x + x ⊗ₜ[L] D B L a := by
  rw [Algebra.smul_def, δ.leibniz, h, IsScalarTower.algebraMap_smul T,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Connection for the action of E in the last copy. -/
@[expose] def connection (n : ℕ) : Connection R E.obj P(n) where
  toLinearMap := (distinguishedD F E n).toDerivation.toLinearMap
  leibniz := connection_leibniz (distinguishedD F E n).toDerivation (distinguishedD_last F E n)

end Masullo.ADII.Scholze.SpecialComparison
