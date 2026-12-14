module

public import Masullo.ArithmeticDeformations.II.Sec7d_CellChains
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Masullo.ArithmeticDeformations.II.Sec7d_CellAugmentation_Imports

/-!
# Augmentation of finite tensor powers of simplex chains

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
We use the usual resolution of the constant diagram on Δ. The augmentation
is natural in the target simplex. After evaluation, prepending the initial
vertex gives a homotopy in each factor. Their composition contracts the
complex, including the case of an empty family of factors.

Use `augmentation_gen` for the map on vertices and `quasiIso_augmentation`
for exactness. The coordinate homotopy is given by `signedCone_gen` and
`collapseHomotopy_hom`. The two cases of the induced chain map are
`collapse_gen_zero` and `collapse_gen_pos`.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory SimplexCategory
open scoped Simplicial

variable {I : Type} [Fintype I] {b : SimplexCategory} {n m : ℕ}
variable (R : Type) [CommRing R]

theorem dim_le_degree (x : Cells I b n) (i : I) : x.1.val i ≤ n :=
  (Finset.single_le_sum (f := x.1.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
    x.1.property

section Augmentation

variable (r : LinearOrder I)

private def augApp (I : Type) [Fintype I] (b : SimplexCategory) :
    (modules R I 0).obj b ⟶ (simplexUnit R).obj b :=
  ModuleCat.freeDesc (M := (simplexUnit R).obj b)
    (TypeCat.ofHom fun _ : Cells I b 0 ↦ (1 : R))

private theorem augApp_gen (x : Cells I b 0) : (augApp R I b).hom (gen R x) = (1 : R) := by
  unfold augApp gen
  exact ModuleCat.freeDesc_apply _ x

/-- The degree-zero augmentation is independent of the order of the factors. -/
def augmentation₀ (I : Type) [Fintype I] : modules R I 0 ⟶ simplexUnit R where
  app := augApp R I
  naturality a b g := by
    apply gen_ext R
    intro x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, map_gen, augApp_gen,
      ModuleCat.hom_comp, LinearMap.comp_apply, augApp_gen]
    rfl

@[simp] theorem augmentation₀_gen (x : Cells I b 0) :
    ((augmentation₀ R I).app b).hom (gen R x) = (1 : R) :=
  augApp_gen R x

private theorem aug_axis_gen (x : Cells I b 1) (i : I) :
    ((augmentation₀ R I).app b).hom ((axis R r i 0 b).hom (gen R x)) = 0 := by
  have hi := dim_le_degree x i
  rcases Nat.eq_zero_or_pos (x.1.val i) with h | h
  · rw [axis_gen_zero R r x i h, map_zero]
  rw [axis_gen_succ R r x i (show x.1.val i = 0 + 1 by omega), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_smul, map_add,
    augmentation₀_gen, one_smul, neg_smul, map_neg]
  erw [add_neg_cancel, smul_zero]

theorem d_augmentation₀ : (chains R r).d 1 0 ≫ augmentation₀ R I = 0 := by
  apply NatTrans.ext
  funext b
  erw [NatTrans.comp_app, Limits.zero_app, chains_d]
  apply gen_ext R
  intro x
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, differential_gen, map_sum,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ aug_axis_gen R r x i

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the natural augmentation of the unnormalized cell complex
to the constant unit diagram in homological degree zero. -/
def augmentation : chains R r ⟶ (ChainComplex.single₀ _).obj (simplexUnit R) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentation₀ R I, d_augmentation₀ R r⟩

theorem augmentation_f_zero : (augmentation R r).f 0 = augmentation₀ R I :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

@[simp] theorem augmentation_f_succ (n : ℕ) : (augmentation R r).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (simplexUnit R) (n + 1)
    (Nat.succ_ne_zero n)).eq_of_tgt _ _

/-- Every vertex tuple maps to one, including the empty tuple. -/
@[simp] theorem augmentation_gen (x : Cells I b 0) :
    (((augmentation R r).f 0).app b).hom (gen R x) = (1 : R) := by
  rw [augmentation_f_zero]
  exact augmentation₀_gen R x

end Augmentation

section Cone

open SSet.Augmented.StandardSimplex

/-- The initial vertex of a fixed target simplex. -/
@[expose] def vertex (b : SimplexCategory) : ⦋0⦌ ⟶ b := SimplexCategory.const _ _ 0

private theorem shift_face_zero (f : ⦋m⦌ ⟶ b) : δ 0 ≫ shift f = f := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  rfl

private theorem shift_face_one (f : ⦋0⦌ ⟶ b) : δ 1 ≫ shift f = vertex b := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  fin_cases i
  rfl

private theorem shift_face_succ (f : ⦋m + 1⦌ ⟶ b) (a : Fin (m + 2)) :
    δ a.succ ≫ shift f = shift (δ a ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change shiftFun f.toOrderHom (a.succ.succAbove j) =
    shiftFun (δ a ≫ f).toOrderHom j
  cases j using Fin.cases <;>
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, shiftFun_zero, shiftFun_succ]
  rfl

private theorem cone_weight [DecidableEq I] (x : Cells I b n) (i : I) :
    ∑ j, (Function.update (coord x) i ⟨x.1.val i + 1, shift (x.2 i)⟩ j).1 = n + 1 := by
  have e : (∑ j : I, if j = i then 1 else 0 : ℕ) = 1 := by
    rw [Finset.sum_ite_eq' _ i (fun _ ↦ 1), ite_eq_left (Finset.mem_univ _)]
  refine Eq.trans ?_ (congrArg₂ (· + ·) x.1.property e)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j = i
  · subst j
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
    rfl

/-- Prepend vertex zero to the simplex in coordinate `i`. -/
def cone (x : Cells I b n) (i : I) : Cells I b (n + 1) := by
  classical
  exact ofCoords (Function.update (coord x) i ⟨x.1.val i + 1, shift (x.2 i)⟩) (cone_weight x i)

theorem coord_cone_self (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    coord (cone x i) i = ⟨m + 1, shift (readAt x i h)⟩ := by
  subst m
  classical
  rw [cone, coord_ofCoords, Function.update_self]
  rfl

theorem coord_cone_ne (x : Cells I b n) {i j : I} (h : j ≠ i) :
    coord (cone x i) j = coord x j := by
  classical
  rw [cone, coord_ofCoords, Function.update_of_ne h]

theorem dim_cone_self (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    (cone x i).1.val i = m + 1 :=
  congrArg Sigma.fst (coord_cone_self x i h)

theorem dim_cone_ne (x : Cells I b n) {i j : I} (h : j ≠ i) :
    (cone x i).1.val j = x.1.val j :=
  congrArg Sigma.fst (coord_cone_ne x h)

private theorem readAt_cone_self (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    readAt (cone x i) i (dim_cone_self x i h) = shift (readAt x i h) := by
  have e := coord_cone_self x i h
  rw [coord_eq _ _ (dim_cone_self x i h)] at e
  exact eq_of_heq (Sigma.mk.inj e).2

private theorem readAt_cone_ne (x : Cells I b n) {i j : I} (hne : j ≠ i) (h : x.1.val j = m) :
    readAt (cone x i) j ((dim_cone_ne x hne).trans h) = readAt x j h := by
  have e := coord_cone_ne x hne
  rw [coord_eq _ _ ((dim_cone_ne x hne).trans h), coord_eq _ _ h] at e
  exact eq_of_heq (Sigma.mk.inj e).2

theorem face_cone_zero (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    face (cone x i) i (dim_cone_self x i h) 0 = x := by
  apply cells_ext
  intro j
  by_cases hj : j = i
  · subst j
    rw [coord_face_self, readAt_cone_self, shift_face_zero, coord_eq x i h]
  rw [coord_face_ne _ _ _ hj, coord_cone_ne x hj]

theorem face_cone_succ (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) :
    face (cone x i) i (dim_cone_self x i h) a.succ = cone (face x i h a) i := by
  apply cells_ext
  intro j
  by_cases hj : j = i
  · subst j
    rw [coord_face_self, readAt_cone_self, shift_face_succ,
      coord_cone_self _ _ (dim_face_self x i h a), readAt_face_self]
  rw [coord_face_ne _ _ _ hj, coord_cone_ne x hj, coord_cone_ne _ hj, coord_face_ne _ _ _ hj]

theorem face_cone_ne (x : Cells I b (n + 1)) {i j : I} (hne : j ≠ i)
    (h : x.1.val j = m + 1) (a : Fin (m + 2)) :
    face (cone x i) j ((dim_cone_ne x hne).trans h) a = cone (face x j h a) i := by
  apply cells_ext
  intro k
  by_cases hi : k = i
  · subst k
    rw [coord_face_ne _ _ _ hne.symm, coord_cone_self x i rfl,
      coord_cone_self _ _ (dim_face_ne x h a hne.symm), readAt_face_ne _ _ _ hne.symm rfl]
  by_cases hj : k = j
  · subst k
    rw [coord_face_self, readAt_cone_ne x hne h, coord_cone_ne _ hne, coord_face_self]
  rw [coord_face_ne _ _ _ hj, coord_cone_ne _ hi, coord_cone_ne _ hi, coord_face_ne _ _ _ hj]

/-- At a vertex, deleting the old vertex of the cone resets this coordinate. -/
@[expose] def reset (x : Cells I b n) (i : I) (h : x.1.val i = 0) : Cells I b n :=
  face (cone x i) i (dim_cone_self x i h) 1

theorem coord_reset_self (x : Cells I b n) (i : I) (h : x.1.val i = 0) :
    coord (reset x i h) i = ⟨0, vertex b⟩ := by
  rw [reset, coord_face_self, readAt_cone_self x i h, shift_face_one]

theorem coord_reset_ne (x : Cells I b n) {i j : I} (h : x.1.val i = 0) (hne : j ≠ i) :
    coord (reset x i h) j = coord x j := by
  rw [reset, coord_face_ne _ _ _ hne, coord_cone_ne x hne]

end Cone

variable (r : LinearOrder I)

section Signs

-- Deleting the newly inserted vertex recovers the old prefix degrees
-- by the face formulas, even when the original coordinate is a vertex.
private theorem prefix_cone_lt (x : Cells I b n) {i j : I} (h : r.lt i j) :
    prefixDegree r (cone x i).1.val j = prefixDegree r x.1.val j + 1 := by
  rw [prefixDegree_face_of_lt r (cone x i) (dim_cone_self x i rfl) 0 h, face_cone_zero x i rfl]

private theorem prefix_cone_not_lt (x : Cells I b n) {i j : I} (h : ¬ r.lt i j) :
    prefixDegree r (cone x i).1.val j = prefixDegree r x.1.val j := by
  have e := prefixDegree_face_of_not_lt r (cone x i) (dim_cone_self x i rfl) 0 h
  rw [face_cone_zero x i rfl] at e
  exact e.symm

private theorem prefix_cone_self (x : Cells I b n) (i : I) :
    prefixDegree r (cone x i).1.val i = prefixDegree r x.1.val i := by
  let _ := r
  exact prefix_cone_not_lt r x (lt_irrefl i)

private theorem sign_sq (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

end Signs

/-- Cone in one factor with the sign from the dimensions of all preceding factors. -/
def signedCone (i : I) (n : ℕ) (b : SimplexCategory) :
    (modules R I n).obj b ⟶ (modules R I (n + 1)).obj b :=
  ModuleCat.freeDesc (M := (modules R I (n + 1)).obj b)
    (TypeCat.ofHom fun x : Cells I b n ↦
      (-1 : R) ^ prefixDegree r x.1.val i • gen R (cone x i))

theorem signedCone_gen (x : Cells I b n) (i : I) :
    (signedCone R r i n b).hom (gen R x) =
      (-1 : R) ^ prefixDegree r x.1.val i • gen R (cone x i) := by
  unfold signedCone gen
  exact ModuleCat.freeDesc_apply _ x

section Boundary

private theorem cross_sign (x : Cells I b (n + 1)) {i j : I} (hne : j ≠ i)
    (h : x.1.val j = m + 1) (a : Fin (m + 2)) :
    prefixDegree r x.1.val i + (prefixDegree r (cone x i).1.val j + a.val) =
      prefixDegree r x.1.val j + (a.val + prefixDegree r (face x j h a).1.val i) + 1 := by
  let _ := r
  rcases lt_or_gt_of_ne hne with hji | hij
  · rw [prefix_cone_not_lt r x (not_lt_of_ge hji.le), prefixDegree_face_of_lt r x h a hji]
    omega
  · rw [prefix_cone_lt r x hij, prefixDegree_face_of_not_lt r x h a (not_lt_of_ge hij.le)]
    omega

/-- Terms from a boundary and a cone in different factors cancel. -/
theorem axis_signedCone_ne (x : Cells I b (n + 1)) {i j : I} (hne : j ≠ i) :
    (signedCone R r i n b).hom ((axis R r j n b).hom (gen R x)) +
      (axis R r j (n + 1) b).hom ((signedCone R r i (n + 1) b).hom (gen R x)) = 0 := by
  rw [signedCone_gen, map_smul]
  cases h : x.1.val j with
  | zero =>
    rw [axis_gen_zero R r x j h, axis_gen_zero R r _ j ((dim_cone_ne x hne).trans h),
      map_zero, smul_zero, zero_add]
  | succ m =>
    rw [axis_gen_succ R r x j h, axis_gen_succ R r _ j ((dim_cone_ne x hne).trans h),
      map_smul, map_sum, ← eq_neg_iff_add_eq_zero]
    simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, signedCone_gen, face_cone_ne x hne h a]
    simp only [smul_smul, ← pow_add, cross_sign r x hne h a, pow_succ, mul_neg_one,
      neg_smul, neg_neg]

private theorem cone_boundary (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    (axis R r i n b).hom ((signedCone R r i n b).hom (gen R x)) =
      ∑ a : Fin (m + 2), (-1 : R) ^ a.val •
        gen R (face (cone x i) i (dim_cone_self x i h) a) := by
  rw [signedCone_gen, map_smul, axis_gen_succ R r _ i (dim_cone_self x i h),
    prefix_cone_self, smul_smul, sign_sq, one_smul]

/-- In dimension zero the two faces are the original and the reset vertex tuples. -/
theorem axis_signedCone_zero (x : Cells I b n) (i : I) (h : x.1.val i = 0) :
    (axis R r i n b).hom ((signedCone R r i n b).hom (gen R x)) =
      gen R x - gen R (reset x i h) := by
  rw [cone_boundary R r x i h, Fin.sum_univ_two, face_cone_zero x i h]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, reset,
    sub_eq_add_neg]

private theorem cone_on_boundary (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1) :
    (signedCone R r i n b).hom ((axis R r i n b).hom (gen R x)) =
      ∑ a : Fin (m + 2), (-1 : R) ^ a.val • gen R (cone (face x i h a) i) := by
  let _ := r
  rw [axis_gen_succ R r x i h, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, signedCone_gen, prefixDegree_face_of_not_lt r x h a (lt_irrefl i),
    smul_comm ((-1 : R) ^ prefixDegree r x.1.val i),
    smul_smul ((-1 : R) ^ prefixDegree r x.1.val i), sign_sq, one_smul]

/-- In positive dimension the remaining faces cancel the cones on the boundary. -/
theorem axis_signedCone_succ (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1) :
    (signedCone R r i n b).hom ((axis R r i n b).hom (gen R x)) +
      (axis R r i (n + 1) b).hom ((signedCone R r i (n + 1) b).hom (gen R x)) =
        gen R x := by
  rw [cone_on_boundary R r x i h, cone_boundary R r x i h,
    Fin.sum_univ_succ (n := m + 2), face_cone_zero x i h]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, face_cone_succ x i h, Finset.sum_neg_distrib]
  rw [add_comm (gen R x), ← add_assoc, add_neg_cancel, zero_add]

-- The missing outgoing boundary in total degree zero is handled separately.
private theorem contraction_zero (x : Cells I b 0) (i : I) :
    ((differential R r 0).app b).hom ((signedCone R r i 0 b).hom (gen R x)) =
      gen R x - gen R (reset x i (Nat.eq_zero_of_le_zero (dim_le_degree x i))) := by
  rw [differential, ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · exact axis_signedCone_zero R r x i _
  · intro j _ hji
    rw [signedCone_gen, map_smul, axis_gen_zero R r _ j
      ((dim_cone_ne x hji).trans (Nat.eq_zero_of_le_zero (dim_le_degree x j))), smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

private theorem contraction_succ (x : Cells I b (n + 1)) (i : I) :
    (signedCone R r i n b).hom (((differential R r n).app b).hom (gen R x)) +
      ((differential R r (n + 1)).app b).hom ((signedCone R r i (n + 1) b).hom (gen R x)) =
    (signedCone R r i n b).hom ((axis R r i n b).hom (gen R x)) +
      (axis R r i (n + 1) b).hom ((signedCone R r i (n + 1) b).hom (gen R x)) := by
  rw [differential_gen, map_sum, differential, ModuleCat.hom_sum, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_single i (fun _ _ h ↦ axis_signedCone_ne R r x h)
    (fun h ↦ (h (Finset.mem_univ i)).elim)

end Boundary

/-- Evaluate the cell complex at one simplex before adjoining its initial vertex. -/
@[expose] def evaluatedChains (b : SimplexCategory) : ChainComplex (ModuleCat.{0} R) ℕ :=
  (((evaluation _ _).obj b).mapHomologicalComplex _).obj (chains R r)

theorem evaluatedChains_d (n : ℕ) (b : SimplexCategory) :
    (evaluatedChains R r b).d (n + 1) n = (differential R r n).app b := by
  change ((chains R r).d (n + 1) n).app b = _
  rw [chains_d]

section Collapse

private def coneFamily (i : I) (b : SimplexCategory) (n m : ℕ) :
    (evaluatedChains R r b).X n ⟶ (evaluatedChains R r b).X m :=
  if h : n + 1 = m then
    signedCone R r i n b ≫ eqToHom (congrArg (evaluatedChains R r b).X h)
  else 0

/-- Collapse one factor to the initial vertex. Defining this as
`id - (dH + Hd)` makes it a chain map before computing its values. -/
def collapse (i : I) (b : SimplexCategory) : evaluatedChains R r b ⟶ evaluatedChains R r b :=
  𝟙 _ - Homotopy.nullHomotopicMap (coneFamily R r i b)

/-- The signed cone homotopes the identity to the one-factor collapse. -/
def collapseHomotopy (i : I) (b : SimplexCategory) :
    Homotopy (𝟙 _) (collapse R r i b) where
  hom := coneFamily R r i b
  zero _ _ h := dite_eq_right h
  comm n := by
    rw [collapse, HomologicalComplex.sub_f_apply]
    exact (add_sub_cancel _ _).symm

theorem collapseHomotopy_hom (i : I) (n : ℕ) (b : SimplexCategory) :
    (collapseHomotopy R r i b).hom n (n + 1) = signedCone R r i n b := by
  change coneFamily R r i b n (n + 1) = _
  erw [coneFamily, dite_eq_left rfl, eqToHom_refl, Category.comp_id]

private theorem collapse_f_zero (i : I) (b : SimplexCategory) :
    (collapse R r i b).f 0 = 𝟙 ((modules R I 0).obj b) -
      signedCone R r i 0 b ≫ (differential R r 0).app b := by
  have h := (collapseHomotopy R r i b).comm 0
  rw [HomologicalComplex.id_f, Homotopy.dNext_zero_chainComplex, zero_add,
    Homotopy.prevD_chainComplex, collapseHomotopy_hom, evaluatedChains_d] at h
  exact (sub_eq_of_eq_add' h).symm

private theorem collapse_f_succ (i : I) (n : ℕ) (b : SimplexCategory) :
    (collapse R r i b).f (n + 1) = 𝟙 ((modules R I (n + 1)).obj b) -
      ((differential R r n).app b ≫ signedCone R r i n b +
        signedCone R r i (n + 1) b ≫ (differential R r (n + 1)).app b) := by
  have h := (collapseHomotopy R r i b).comm (n + 1)
  rw [HomologicalComplex.id_f, Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    collapseHomotopy_hom, collapseHomotopy_hom, evaluatedChains_d, evaluatedChains_d] at h
  exact (sub_eq_of_eq_add' h).symm

private theorem collapse_gen_succ_degree (x : Cells I b (n + 1)) (i : I) :
    ((collapse R r i b).f (n + 1)).hom (gen R x) = gen R x -
      ((signedCone R r i n b).hom ((axis R r i n b).hom (gen R x)) +
        (axis R r i (n + 1) b).hom ((signedCone R r i (n + 1) b).hom (gen R x))) := by
  erw [collapse_f_succ, ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id,
    LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, contraction_succ]
  rfl

/-- A generator with a vertex in this coordinate acquires vertex zero there. -/
theorem collapse_gen_zero (x : Cells I b n) (i : I) (h : x.1.val i = 0) :
    ((collapse R r i b).f n).hom (gen R x) = gen R (reset x i h) := by
  cases n with
  | zero =>
    erw [collapse_f_zero, ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id,
      LinearMap.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply, contraction_zero,
      sub_sub_cancel]
  | succ n =>
    erw [collapse_gen_succ_degree, axis_gen_zero R r x i h, map_zero, zero_add,
      axis_signedCone_zero R r x i h, sub_sub_cancel]

/-- A generator of positive dimension in this coordinate is killed. -/
theorem collapse_gen_pos (x : Cells I b n) (i : I) (h : 0 < x.1.val i) :
    ((collapse R r i b).f n).hom (gen R x) = 0 := by
  cases n with
  | zero => exact (Nat.not_lt_of_ge (dim_le_degree x i) h).elim
  | succ n =>
    erw [collapse_gen_succ_degree, axis_signedCone_succ R r x i (Nat.sub_add_cancel h).symm,
      sub_self]
    rfl

end Collapse

/-- The cell consisting entirely of initial vertices. For the empty family
this is the unique empty tuple. -/
@[expose] def origin (I : Type) [Fintype I] (b : SimplexCategory) : Cells I b 0 :=
  ofCoords (fun _ ↦ ⟨0, vertex b⟩) (Finset.sum_const_zero)

@[simp] theorem coord_origin (i : I) : coord (origin I b) i = ⟨0, vertex b⟩ := rfl

section FiniteContraction

-- A composite over s can only kill generators in positive total degree.
-- Every surviving generator has the initial vertex in each coordinate in s.
private theorem contract_finset (b : SimplexCategory) (s : Finset I) :
    ∃ p : evaluatedChains R r b ⟶ evaluatedChains R r b, Nonempty (Homotopy p (𝟙 _)) ∧
      ∀ (n : ℕ) (x : Cells I b n),
        (0 < n ∧ (p.f n).hom (gen R x) = 0) ∨
          ∃ y : Cells I b n, (p.f n).hom (gen R x) = gen R y ∧
            ∀ i ∈ s, coord y i = ⟨0, vertex b⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨𝟙 _, ⟨Homotopy.refl _⟩, fun n x ↦ Or.inr ⟨x, rfl, ?_⟩⟩
    exact fun _ h ↦ (Finset.notMem_empty _ h).elim
  | @insert i s hnot ih =>
    obtain ⟨p, ⟨hp⟩, h⟩ := ih
    refine ⟨p ≫ collapse R r i b,
      ⟨((collapseHomotopy R r i b).symm.compLeftId p).trans hp⟩, ?_⟩
    intro n x
    erw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rcases h n x with ⟨hn, he⟩ | ⟨y, he, hy⟩
    · exact Or.inl ⟨hn, by rw [he, map_zero]⟩
    rw [he]
    rcases Nat.eq_zero_or_pos (y.1.val i) with hi | hi
    · refine Or.inr ⟨reset y i hi, collapse_gen_zero R r y i hi, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact coord_reset_self y j hi
      have hji : j ≠ i := fun e ↦ hnot (e ▸ hj)
      exact (coord_reset_ne y hi hji).trans (hy j hj)
    · exact Or.inl ⟨hi.trans_le (dim_le_degree y i), collapse_gen_pos R r y i hi⟩

private theorem degree_eq_zero_of_coords (x : Cells I b n)
    (h : ∀ i ∈ (Finset.univ : Finset I), coord x i = ⟨0, vertex b⟩) : n = 0 := by
  refine x.1.property.symm.trans (Finset.sum_eq_zero fun i hi ↦ ?_)
  exact congrArg Sigma.fst (h i hi)

private theorem contract_all (b : SimplexCategory) :
    ∃ p : evaluatedChains R r b ⟶ evaluatedChains R r b, Nonempty (Homotopy p (𝟙 _)) ∧
      (∀ x : Cells I b 0, (p.f 0).hom (gen R x) = gen R (origin I b)) ∧
      (∀ n : ℕ, p.f (n + 1) = 0) := by
  obtain ⟨p, hp, h⟩ := contract_finset R r b Finset.univ
  refine ⟨p, hp, ?_, ?_⟩
  · intro x
    rcases h 0 x with ⟨hn, _⟩ | ⟨y, he, hy⟩
    · exact (Nat.lt_irrefl _ hn).elim
    have e : y = origin I b := cells_ext fun i ↦ hy i (Finset.mem_univ i)
    exact he.trans (congrArg (gen R) e)
  · intro n
    apply gen_ext R (n := n + 1) (b := b)
    intro x
    rcases h (n + 1) x with ⟨_, he⟩ | ⟨y, _, hy⟩
    · exact he
    · exact (Nat.succ_ne_zero n (degree_eq_zero_of_coords y hy)).elim

end FiniteContraction

section Equivalence

/-- Evaluation of the single complex of diagrams, with the same choice of zero objects. -/
@[expose] def evaluatedUnit (b : SimplexCategory) : ChainComplex (ModuleCat.{0} R) ℕ :=
  (((evaluation _ _).obj b).mapHomologicalComplex _).obj
    ((ChainComplex.single₀ _).obj (simplexUnit R))

/-- Evaluation of the augmentation at the simplex `b`. -/
@[expose] def evaluatedAugmentation (b : SimplexCategory) :
    evaluatedChains R r b ⟶ evaluatedUnit R b :=
  (((evaluation _ _).obj b).mapHomologicalComplex _).map (augmentation R r)

private theorem evaluatedUnit_isZero (n : ℕ) (b : SimplexCategory) :
    Limits.IsZero ((evaluatedUnit R b).X (n + 1)) :=
  ((evaluation _ _).obj b).map_isZero
    (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (simplexUnit R) (n + 1)
      (Nat.succ_ne_zero n))

/-- After evaluation, send one to the all-initial vertex. No naturality
of this choice in the simplex is required. -/
def pointSection (b : SimplexCategory) : evaluatedUnit R b ⟶ evaluatedChains R r b where
  f
    | 0 => ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (gen R (origin I b)))
    | _ + 1 => 0
  comm' a c hac := by
    obtain rfl : c + 1 = a := hac
    exact (evaluatedUnit_isZero R c b).eq_of_src _ _

@[simp] theorem pointSection_one (b : SimplexCategory) :
    ((pointSection R r b).f 0).hom (1 : R) = gen R (origin I b) :=
  one_smul R _

@[simp] theorem evaluatedAugmentation_gen (x : Cells I b 0) :
    ((evaluatedAugmentation R r b).f 0).hom (gen R x) = (1 : R) :=
  augmentation_gen R r x

theorem pointSection_augmentation (b : SimplexCategory) :
    pointSection R r b ≫ evaluatedAugmentation R r b = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ((evaluatedAugmentation R r b).f 0).hom (((pointSection R r b).f 0).hom (1 : R)) =
      (1 : R)
    rw [pointSection_one, evaluatedAugmentation_gen]
  | succ n => exact (evaluatedUnit_isZero R n b).eq_of_src _ _

private theorem contraction_exists (b : SimplexCategory) :
    Nonempty (Homotopy (evaluatedAugmentation R r b ≫ pointSection R r b) (𝟙 _)) := by
  obtain ⟨p, hp, h₀, hs⟩ := contract_all R r b
  have e : evaluatedAugmentation R r b ≫ pointSection R r b = p := by
    apply HomologicalComplex.Hom.ext
    funext n
    rw [HomologicalComplex.comp_f]
    cases n with
    | zero =>
      apply gen_ext R (n := 0) (b := b)
      intro x
      erw [ModuleCat.hom_comp, LinearMap.comp_apply, evaluatedAugmentation_gen,
        pointSection_one, h₀]
    | succ n =>
      rw [hs, (evaluatedUnit_isZero R n b).eq_of_src ((pointSection R r b).f (n + 1)) 0,
        Limits.comp_zero]
  rw [e]
  exact hp

/-- Composing the coordinate contractions yields a homotopy from the
projection onto the all-initial vertex to the identity. -/
def augmentationHomotopy (b : SimplexCategory) :
    Homotopy (evaluatedAugmentation R r b ≫ pointSection R r b) (𝟙 _) :=
  Classical.choice (contraction_exists R r b)

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the evaluated augmentation is a homotopy equivalence,
with the all-initial vertex as a section. -/
def augmentationHomotopyEquiv (b : SimplexCategory) :
    HomotopyEquiv (evaluatedChains R r b) (evaluatedUnit R b) where
  hom := evaluatedAugmentation R r b
  inv := pointSection R r b
  homotopyHomInvId := augmentationHomotopy R r b
  homotopyInvHomId := Homotopy.ofEq (pointSection_augmentation R r b)

@[simp] theorem augmentationHomotopyEquiv_hom (b : SimplexCategory) :
    (augmentationHomotopyEquiv R r b).hom = evaluatedAugmentation R r b := by rfl

@[simp] theorem augmentationHomotopyEquiv_inv (b : SimplexCategory) :
    (augmentationHomotopyEquiv R r b).inv = pointSection R r b := by rfl

end Equivalence

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the augmentation of every finite ordered cell complex
is a quasi-isomorphism of diagrams, detected at each simplex. -/
instance quasiIso_augmentation : QuasiIso (augmentation R r) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro b
  exact (augmentationHomotopyEquiv R r b).quasiIso_hom

end Masullo.ADII.Higher.Weighted.Cell
