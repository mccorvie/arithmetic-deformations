module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Forms

/-! The positive sign of the zeroth coface gives the de Rham differential.
All remaining cofaces have zero ordered wedge. -/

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

variable {n : ℕ}

/-- A coface inserts a unit at the omitted vertex. -/
theorem word_coface (i : Fin (n+2)) (a : Fin (n+1) → E.obj) :
    ((diagonalAlgebras F).obj E).δ i (word F E a) =
      word F E (i.insertNth (1 : E.obj) a) := by
  unfold word
  change (((diagonalAlgebras F).obj E).map (SimplexCategory.δ i)).hom (∏ j, vertex F E ⦋n⦌ j (a j)) = _
  rw [map_prod, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, map_one, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.insertNth_apply_succAbove]
  exact vertex_simplex F (SimplexCategory.δ i) j (a j)

theorem word_map (f : E ⟶ E') (a : Fin (n+1) → E.obj) :
    ((diagonalAlgebras F).map f).app ⦋n⦌ (word F E a) =
      word F E' (fun i => f.hom.hom (a i)) := by
  unfold word
  change (((diagonalAlgebras F).map f).app ⦋n⦌).hom (∏ i, vertex F E ⦋n⦌ i (a i)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => vertex_map F f ⦋n⦌ j (a j)

private theorem face_level (i : Fin (n+2)) (x y : V(E,n))
    (h : readLevel D(E,n) (2^(n+1)) x = readLevel D(E,n) (2^(n+1)) y) :
    forms F E (n+1) (((diagonalAlgebras F).obj E).δ i x) =
      forms F E (n+1) (((diagonalAlgebras F).obj E).δ i y) :=
  forms_level F E (n+1) _ _
    (readLevel_map (Presentation.substitution (identity F E).refl
      (SimplexCategory.δ i).toOrderHom) h)

/-- Compute every coface on arbitrary completed divided powers. -/
theorem forms_coface (i : Fin (n+2)) (z : V(E,n)) :
    forms F E (n+1) (((diagonalAlgebras F).obj E).δ i z) =
      if i = 0 then deRhamDifferential (A := R) n (forms F E n z) else 0 := by
  let c (j : Fin (n+2)) : V(E,n) →ₗ[R] Ω(E,n+1) :=
    (forms F E (n+1)).comp (((diagonalAlgebras F).obj E).δ j).hom.toLinearMap
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl]
    have h : c 0 = (deRhamDifferential (A := R) (B := E.obj) n).comp (forms F E n) := by
      apply word_ext F E _ _ (2^(n+1))
      · exact face_level F (E := E) (n := n) 0
      · intro x y e
        exact congrArg (deRhamDifferential (A := R) n)
          (forms_level F E n x y (readLevel_mono (Nat.pow_le_pow_right (by decide)
            (Nat.le_succ n)) e))
      · intro a
        change forms F E (n+1) (((diagonalAlgebras F).obj E).δ 0 (word F E a)) =
          deRhamDifferential (A := R) n (forms F E n (word F E a))
        rw [word_coface, forms_word, forms_word, Fin.insertNth_zero', Fin.cons_zero, one_smul]
        exact (deRhamDifferential_smul_ιMulti_D (A := R) n a).symm
    exact DFunLike.congr_fun h z
  | succ i =>
    rw [ite_eq_right (Fin.succ_ne_zero _)]
    have h : c i.succ = 0 := by
      apply word_ext F E _ _ (2^(n+1))
      · exact face_level F (E := E) i.succ
      · exact fun _ _ _ => rfl
      intro a
      change forms F E (n+1) (((diagonalAlgebras F).obj E).δ i.succ (word F E a)) = 0
      rw [word_coface, forms_word]
      refine smul_eq_zero_of_right _ ?_
      apply AlternatingMap.map_coord_zero _ i
      rw [Fin.insertNth_apply_same, Derivation.map_one_eq_zero]
    exact DFunLike.congr_fun h z

/-- The ordered comparison commutes with every smooth-algebra arrow. -/
theorem forms_map (f : E ⟶ E') (n : ℕ) (z : V(E,n)) :
    forms F E' n (((diagonalAlgebras F).map f).app ⦋n⦌ z) =
      (relDeRhamMap f).f n (forms F E n z) := by
  let p : Ω(E,n) →ₗ[R] Ω(E',n) := ((relDeRhamMap f).f n).hom
  have h : (forms F E' n).comp (((diagonalAlgebras F).map f).app ⦋n⦌).hom.toLinearMap =
      p.comp (forms F E n) := by
    apply word_ext F E _ _ (2^n)
    · intro x y e
      exact forms_level F E' n _ _ (readLevel_map
        (Presentation.substitution (change F f) (id : Fin (n+1) → _)) e)
    · intro x y e
      exact congrArg p (forms_level F E n x y e)
    · intro a
      change forms F E' n (((diagonalAlgebras F).map f).app ⦋n⦌ (word F E a)) =
        (relDeRhamMap f).f n (forms F E n (word F E a))
      erw [word_map, forms_word, forms_word, relDeRhamMap_choice]
      exact ((exists_relDeRhamMap f).exists.choose_spec n (a 0) (fun i => a i.succ)).symm
  exact DFunLike.congr_fun h z

private theorem alt_apply {A : Type} [CommRing A] (X : CosimplicialObject (ModuleCat.{0} A))
    (n : ℕ) (z : X.obj ⦋n⦌) :
    ((alternatingCofaceMapComplex _).obj X).d n (n+1) z =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (X.δ i z) := by
  rw [show ((alternatingCofaceMapComplex _).obj X).d n (n+1) =
    AlternatingCofaceMapComplex.objD X n from
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n]
  change (AlternatingCofaceMapComplex.objD X n).hom z = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem differential (E : Sm) (n : ℕ) (z : V(E,n)) :
    forms F E (n+1) (((Alt).obj X(E)).d n (n+1) z) =
      ((DR(E)).d n (n+1)) (forms F E n z) := by
  refine (congrArg (forms F E (n+1)) (alt_apply X(E) n z)).trans ?_
  let v (i : Fin (n+2)) : V(E,n+1) := ((diagonalAlgebras F).obj E).δ i z
  change forms F E (n+1) (∑ i : Fin (n+2), (-1 : ℤ)^i.val • v i) = _
  have hv (i : Fin (n+2)) : forms F E (n+1) (v i) =
      if i = 0 then ((DR(E)).d n (n+1)) (forms F E n z) else 0 := by
    rw [deRhamComplex_d]
    exact forms_coface F i z
  rw [map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Fin.val_zero, pow_zero, one_zsmul, hv, ite_eq_left rfl]
  · intro i _
    rw [map_zsmul, hv, ite_eq_right (Fin.succ_ne_zero _)]
    change (-1 : ℤ)^i.succ.val • (0 : Ω(E,n+1)) = 0
    rw [smul_zero]

/-- Paper: Complete I.3.5.5.1, pp. 107–108. The chain comparison from
the alternating complex of the completed smooth diagonal. -/
@[expose] def alternatingForms : diagonalModules F ⋙ Alt ⟶ relDeRham R where
  app E :=
    { f n := ModuleCat.ofHom (forms F E n)
      comm' n m h := by
        obtain rfl : n+1 = m := h
        exact ModuleCat.hom_ext (LinearMap.ext fun z => (differential F E n z).symm) }
  naturality E E' f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun z => forms_map F f n z)

/-- The map on the actual normalized identity nerve. -/
@[expose] def normalizedForms : diagonalModules F ⋙ normalization R ⟶ relDeRham R :=
  Functor.whiskerLeft (diagonalModules F) (RelativeTotal.inclusion R) ≫ alternatingForms F

/-- Paper: ADII 9.3.1, p. 26. A strict R-linear natural cochain map
from the specified normalized special fibre to relative de Rham forms. -/
@[expose] def specialToForms : specialModules F ⋙ normalization R ⟶ relDeRham R :=
  normalizedComparison F ≫ normalizedForms F

end Masullo.ADII.Scholze.SpecialComparison
