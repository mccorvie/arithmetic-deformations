module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Slots
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Staircase

/-! Distinguished-variable columns for Complete I.3.5.5.1, pp. 107–108.
All conditions on the vertical differential are local to a single smooth
algebra. In particular no functorial choice of lifts is needed. -/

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

/-- The filtration used to specify continuity of a differential on
the tensor product with the finite projective module of forms. -/
@[expose] def columnLevel (n q k : ℕ) : Submodule R L(n,q) :=
  Submodule.span R {z | ∃ (x : V(E,n)) (w : Ω(E,q)),
    readLevel D(E,n) k x = 0 ∧ x ⊗ₜ[E.obj] w = z}

/-- Data for differentiation in the distinguished variable. The compatibility
with old coefficients specifies differentiation on all tensors where the
coefficient is independent of the last vertex. -/
structure LastDifferential where
  diff (n q : ℕ) : L(n,q) →ₗ[R] L(n,q+1)
  square (n q : ℕ) (x : L(n,q)) : diff n (q+1) (diff n q x) = 0
  comm (n q : ℕ) (x : L(n,q)) : diff (n+1) q (row F E n q x) = row F E n (q+1) (diff n q x)
  base (q : ℕ) (w : Ω(E,q)) :
    diff 0 q (start F E q w) = start F E (q+1) (deRhamDifferential (A := R) q w)
  relative (n q : ℕ) (x : V(E,n)) (w : Ω(E,q)) :
    diff (n+1) q (old F E n x ⊗ₜ[E.obj] w) =
      old F E n x ⊗ₜ[E.obj] deRhamDifferential (A := R) q w
  continuous (n q k : ℕ) : ∃ m, ∀ (x : V(E,n+1)) (w : Ω(E,q)),
    readLevel D(E,n+1) m x = 0 →
      diff (n+1) q (x ⊗ₜ[E.obj] w) ∈ columnLevel F E (n+1) (q+1) k

namespace LastDifferential
variable {F E} (v : LastDifferential F E)

/-- Cochain complex of relative forms in the last copy. -/
@[expose] def column (n : ℕ) : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of R L(n,q)) (fun q => ModuleCat.ofHom (v.diff n q))
    (fun q => ModuleCat.hom_ext (LinearMap.ext (v.square n q)))

theorem column_d (n q : ℕ) :
    (v.column n).d q (q+1) =
      ModuleCat.ofHom (X := (v.column n).X q) (Y := (v.column n).X (q+1)) (v.diff n q) :=
  CochainComplex.of_d _ (fun j => ModuleCat.ofHom (v.diff n j)) q

/-- Identification of the augmented column with the original relative complex. -/
@[expose] def first : v.column 0 ⟶ DR(E) where
  f q := ModuleCat.ofHom (start F E q).symm.toLinearMap
  comm' q k h := by
    obtain rfl : q+1 = k := h
    erw [column_d, deRhamComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change deRhamDifferential (A := R) q ((start F E q).symm x) =
      (start F E (q+1)).symm (v.diff 0 q x)
    apply (start F E (q+1)).eq_symm_apply.mpr
    rw [← v.base]
    exact congrArg (v.diff 0 q) ((start F E q).apply_symm_apply x)

theorem first_isIso : IsIso v.first := by
  have h (q : ℕ) : IsIso (v.first.f q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (start F E q).symm.bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Successively differentiate and merge the last two vertices. -/
@[expose] def descend (t n q : ℕ) (e : q+n = t) : L(n,q) →ₗ[R] Ω(E,t) :=
  staircase v.column (fold F E) v.first t n q e

theorem descend_zero (q : ℕ) (x : L(0,q)) :
    v.descend q 0 q rfl x = (start F E q).symm x := by
  unfold descend
  erw [staircase]
  rfl

theorem descend_succ (t n q : ℕ) (e : q+(n+1) = t) (x : L(n+1,q)) :
    v.descend t (n+1) q e x =
      v.descend t n (q+1) (by omega) (fold F E n (q+1) (v.diff (n+1) q x)) := by
  unfold descend
  erw [staircase, LinearMap.comp_apply, LinearMap.comp_apply, column_d]
  rfl

/-- The only exactness conditions concern primitives in the last copy
and the identification of its constants with the old coefficients. -/
structure Poincare : Prop where
  constants (n : ℕ) (x : L(n+1,0)) : v.diff (n+1) 0 x = 0 ↔
    ∃ y : V(E,n), unit F E (n+1) (old F E n y) = x
  primitive (n q : ℕ) (x : L(n+1,q+1)) : v.diff (n+1) (q+1) x = 0 →
    ∃ y, v.diff (n+1) q y = x

end LastDifferential
end Masullo.ADII.Scholze.SpecialComparison
