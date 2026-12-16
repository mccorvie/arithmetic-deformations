module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Staircase

/-! Complete I.3.5.5.1, pp. 107–108. Pass from exactness in the distinguished
variable to the relative comparison. Only the column argument is objectwise.
The actual map of complexes remains natural on all smooth algebras. -/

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

open ADIV.PrimeComparison.Poincare
namespace LastDifferential
variable {F E} (v : LastDifferential F E)

private theorem old_injective (n : ℕ) :
    Function.Injective ((unit F E (n+1)).comp (old F E n)) :=
  fun x y h => (merge_old F E n x).symm.trans
    ((congrArg (merge F E n) (show old F E n x = old F E n y from unit_injective F E (n+1) h)).trans (merge_old F E n y))

private theorem old_d (n : ℕ) (x : V(E,n)) :
    row F E (n+1) 0 (unit F E (n+1) (old F E n x)) =
      (-1 : ℤ)^(n+1) • unit F E (n+2) (old F E (n+1) (altStep F E n x)) := by
  rw [row_unit, horizontal_old, map_zsmul]

private theorem old_cycles (n : ℕ) (x : V(E,n)) (h : altStep F E n x = 0) :
    row F E n 0 (unit F E n x) = unit F E (n+1) (old F E n x) := by
  rw [row_unit, horizontal_d, h, smul_zero, zero_add]

/-- Exactness and constants in each positive column suffice, with the
signs fixed by the actual coface convention. -/
theorem alternating_quasiIso (hv : v.Poincare) :
    QuasiIso ((alternatingForms F).app E) := by
  have := v.first_isIso
  refine staircase_quasi v.column (fold F E) v.first (row F E) ?_ (row_sq F E) ?_
    (row_injective F E) ?_ (quasiIso_of_isIso v.first)
    ((alternatingForms F).app E) (unit F E)
    (fun n => (unit F E (n+1)).comp (old F E n)) old_injective ?_
    old_d old_cycles (fun n x => (v.descend_eq n x).symm)
  · intro n q x
    rw [column_d, column_d]
    exact v.comm n q x
  · intro n q x h
    have he := row_contract F E n q x
    erw [h, map_zero, eq_comm, sub_eq_zero] at he
    exact he.symm
  · intro n q x h
    rw [column_d] at h
    rw [column_d]
    exact hv.primitive n q x h
  · intro n x
    rw [column_d]
    exact hv.constants n x

theorem quasiIso (hv : v.Poincare) : QuasiIso ((specialToForms F).app E) := by
  have h : QuasiIso ((normalizedForms F).app E) :=
    quasiIso_comp _ _ (hφ := inclusion_quasiIso X(E)) (hφ' := v.alternating_quasiIso hv)
  exact quasiIso_comp _ _ (hφ := normalizedComparison_quasiIso F E) (hφ' := h)

end LastDifferential

end Masullo.ADII.Scholze.SpecialComparison
