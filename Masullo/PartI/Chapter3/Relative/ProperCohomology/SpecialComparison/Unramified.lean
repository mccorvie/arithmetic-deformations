module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Collapse
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Surjection

/-! Degree zero for every smooth algebra, and the entire relative special
comparison for formally unramified smooth algebras. -/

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

variable (E : (smoothAlgebras R).FullSubcategory)

theorem normalizedForms_apply (n : ℕ) (x : term X(E) n) :
    ((normalizedForms F).app E).f n x = forms F E n x.val :=
  congrArg (forms F E n) (inclusion_val X(E) n x)

theorem normalizedForms_surjective (n : ℕ) :
    Function.Surjective (((normalizedForms F).app E).f n) := by
  intro y
  obtain ⟨x,hx⟩ := specialToForms_surjective F E n y
  exact ⟨((normalizedComparison F).app E).f n x, hx⟩

attribute [local instance] finite smooth

/-- The zeroth term of the completed diagonal is the original algebra. -/
theorem vertex_zero_bijective : Function.Bijective (vertex F E ⦋0⦌ 0) :=
  Presentation.collapse (n := 0) (base F E) (fun i x => by
    rw [show i = 0 from Fin.eq_zero i])

theorem forms_zero (x : E.obj) :
    exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)
      (forms F E 0 (vertex F E ⦋0⦌ 0 x)) = x := by
  have hw : word F E (n := 0) (fun _ => x) = vertex F E ⦋0⦌ 0 x := by
    rw [word, Fin.prod_univ_one]
  rw [← hw, forms_word, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-- Degree zero of the ordered comparison is an isomorphism, with
no restriction on the relative dimension. -/
theorem normalizedForms_zero : IsIso (((normalizedForms F).app E).f 0) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, normalizedForms_surjective F E 0⟩
  intro x y h
  change term X(E) 0 at x y
  have he : forms F E 0 x.val = forms F E 0 y.val :=
    (normalizedForms_apply F E 0 x).symm.trans (h.trans (normalizedForms_apply F E 0 y))
  apply Subtype.ext
  obtain ⟨u,hu⟩ := (vertex_zero_bijective F E).surjective x.val
  obtain ⟨v,hv⟩ := (vertex_zero_bijective F E).surjective y.val
  have he' := (congrArg (forms F E 0) hu).trans (he.trans (congrArg (forms F E 0) hv.symm))
  have huv := (forms_zero F E u).symm.trans ((congrArg (exteriorPower.zeroEquiv E.obj
    (KaehlerDifferential R E.obj)) he').trans (forms_zero F E v))
  exact hu.symm.trans ((congrArg (vertex F E ⦋0⦌ 0) huv).trans hv)

section

variable [Algebra.FormallyUnramified R E.obj]

private theorem unramified : Algebra.FormallyUnramified Z₀ (base F E).R := by
  let := F.x.toRingHom.toAlgebra
  let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  have : IsScalarTower A₀ R E.obj := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale A₀ R := F.etale
  exact Algebra.FormallyUnramified.comp A₀ R E.obj

theorem vertex_bijective_of_unramified (n : ℕ) :
    Function.Bijective (vertex F E ⦋n⦌ 0) := by
  have : Algebra.FormallyUnramified Z₀ (identity F E).P := unramified F E
  have : Algebra.FiniteType Z₀ (identity F E).P := finite F E
  exact Presentation.collapse (n := n) (base F E)
    (fun i x => (identity F E).vertex_eq_of_unramified i 0 x)

private theorem positive_zero (n : ℕ) (x : term X(E) (n+1)) : x = 0 := by
  obtain ⟨a,ha⟩ := (vertex_bijective_of_unramified F E (n+1)).surjective x.val
  have he := (mem_term X(E) n x.val).mp x.property 0
  have hv : vertex F E ⦋n⦌ 0 a = 0 := by
    have h := vertex_simplex F (E := E) (SimplexCategory.σ (0 : Fin (n+1))) 0 a
    exact h.symm.trans ((congrArg ((X(E)).σ 0) ha).trans he)
  have hz := (vertex_bijective_of_unramified F E n).injective (hv.trans (map_zero _).symm)
  apply Subtype.ext
  exact ha.symm.trans ((congrArg (vertex F E ⦋n+1⦌ 0) hz).trans (map_zero _))

/-- The normalized map is an isomorphism on formally unramified objects.
Every positive source degree is zero by the codegeneracy at zero. -/
theorem normalizedForms_isIso_of_unramified : IsIso ((normalizedForms F).app E) := by
  have h (n : ℕ) : IsIso (((normalizedForms F).app E).f n) := by
    cases n with
    | zero => exact normalizedForms_zero F E
    | succ n =>
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact ⟨fun x y _ => (positive_zero F E n x).trans (positive_zero F E n y).symm,
        normalizedForms_surjective F E _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: ADII 9.3.1, p. 26. The specified normalized special fibre
computes relative de Rham cohomology at every étale R-algebra. -/
theorem specialToForms_quasiIso_of_unramified : QuasiIso ((specialToForms F).app E) := by
  have := normalizedForms_isIso_of_unramified F E
  exact quasiIso_comp _ _ (hφ := normalizedComparison_quasiIso F E)
    (hφ' := quasiIso_of_isIso ((normalizedForms F).app E))

end
end Masullo.ADII.Scholze.SpecialComparison
