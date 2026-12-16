module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Into

/-! The relative Poincaré lemma for the last vertex of the completed
compatible diagonal. No coordinates need to be chosen functorially. -/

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

private theorem constant_formula (x : P(n)) :
    unit F E (n+1) (old F E n x) =
      (show P(n+1) from inc x) ⊗ₜ[E.obj] exteriorPower.unitDegZero E.obj Ω[E.obj⁄R] := by
  rw [inc_old]
  exact congrArg (fun z : Ω(E,0) => old F E n x ⊗ₜ[E.obj] z)
    (congrArg (exteriorPower.ιMulti E.obj 0) (Subsingleton.elim _ _))

private theorem column_exact :
    (∀ x : L(n+1,0), (vertical F E).diff (n+1) 0 x = 0 →
      ∃ y : V(E,n), unit F E (n+1) (old F E n y) = x) ∧
    ∀ q (x : L(n+1,q+1)), (vertical F E).diff (n+1) (q+1) x = 0 →
      ∃ y, (vertical F E).diff (n+1) q y = x := by
  have : Algebra.FiniteType Z₀ (identity F E).P := finite F E
  obtain ⟨m,i,r,ci,cr,h,hi,hr⟩ := (identity F E).joint_retract n
  obtain ⟨u,hu⟩ := into_free F E n m i ci hi
  have hc (a : P(n)) : distinguishedD F E (n+1)
      (r (pdCompletionFunctor.map (polynomialCoeff H m) a)) = 0 :=
    (congrArg (distinguishedD F E (n+1))
      ((ConcreteCategory.congr_hom hr a).trans (inc_old F E n a))).trans (connection_old F E n a)
  obtain ⟨w,hw⟩ := from_free H m (N := W(n+1)) r cr (distinguishedD F E (n+1))
    (distinguishedD_continuous F E (n+1)) hc
  obtain ⟨h₀, hq⟩ := descend_free H m (connection F E (n+1))
    (distinguishedD F E (n+1)).leibniz (connection_flat F E (n+1))
    (fun x => inc x) i.toRingHom r.toRingHom (fun x => ConcreteCategory.congr_hom h x)
    (fun a => ConcreteCategory.congr_hom hi a) u w hu hw
  constructor
  · intro x hx
    rw [vertical_apply] at hx
    obtain ⟨a,ha⟩ := h₀ x hx
    exact ⟨a, (constant_formula F E n a).trans ha⟩
  · intro q x hx
    rw [vertical_apply] at hx
    obtain ⟨y,hy⟩ := hq q x hx
    exact ⟨y, (vertical_apply F E (n+1) q y).trans hy⟩

/-- Paper: Complete I.3.5.5.1, pp. 107–108. Old coefficients are precisely
the horizontal zero-forms for the last-copy differential. Every closed
positive form in that variable admits a primitive. -/
theorem vertical_poincare : (vertical F E).Poincare where
  constants k x := by
    refine ⟨(column_exact F E k).1 x, ?_⟩
    rintro ⟨y,rfl⟩
    erw [constant_formula F E k y, vertical_apply]
    have h : (slot F E (k+1)).toLinearMap (old F E k y) = 0 :=
      connection_old F E k y
    erw [inc_old, Connection.d_zero_tmul, h, map_zero]
  primitive k := (column_exact F E k).2

end Masullo.ADII.Scholze.SpecialComparison
