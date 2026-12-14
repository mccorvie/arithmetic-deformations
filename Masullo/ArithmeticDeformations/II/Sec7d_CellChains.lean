module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
The proof invokes the usual resolution of the constant diagram on Δ.
Here we construct the complexes for its finite tensor powers on the
unnormalized model. A basis cell is a tuple of simplices, with the sum
of their dimensions fixed. In particular degenerate simplices are retained.

The order affects only the signs, so cells, individual faces and the free
modules do not take an order argument. Equalities of individual dimensions
index faces to allow ordinary `Fin (m + 2)` indices without transports.

Use `chains_d_gen` for the full formula. To reason one factor at a time,
use `chains_d_gen_eq_sum` followed by `axis_gen_zero` or `axis_gen_succ`.
For comparing cells of a given degree, `cells_ext` reduces equality to
coordinate equalities in the sigma type of individual simplices.
-/

public section
noncomputable section

namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory SimplexCategory
open scoped Simplicial

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: basis of the tensor power at `b` in total degree `n`. -/
@[expose] def Cells (I : Type) [Fintype I] (b : SimplexCategory) (n : ℕ) :=
  Σ d : {d : I → ℕ // ∑ i, d i = n}, ∀ i, ⦋d.val i⦌ ⟶ b

variable {I : Type} [Fintype I] {b c : SimplexCategory} {n m l : ℕ}

/-- The dimension and map in one factor, bundled to allow comparison across degrees. -/
@[expose] def coord (x : Cells I b n) (i : I) : Σ k : ℕ, ⦋k⦌ ⟶ b :=
  ⟨x.1.val i, x.2 i⟩

/-- Assemble a cell from a family of simplices with the prescribed total degree. -/
@[expose] def ofCoords (f : I → Σ k : ℕ, ⦋k⦌ ⟶ b) (h : ∑ i, (f i).1 = n) :
    Cells I b n :=
  ⟨⟨fun i ↦ (f i).1, h⟩, fun i ↦ (f i).2⟩

@[simp] theorem coord_ofCoords (f : I → Σ k : ℕ, ⦋k⦌ ⟶ b) (h : ∑ i, (f i).1 = n) (i : I) :
    coord (ofCoords f h) i = f i := rfl

/-- Cells agree as soon as all the individual simplices agree. -/
theorem cells_ext {x y : Cells I b n} (h : ∀ i, coord x i = coord y i) : x = y := by
  have e : coord x = coord y := funext h
  have hx : ∑ i, (coord x i).1 = n := x.1.property
  change ofCoords (coord x) hx = y
  generalize coord x = f at hx e ⊢
  subst f
  rfl

/-- The coordinate map, with source rewritten to a specified dimension. -/
@[expose] def readAt (x : Cells I b n) (i : I) (h : x.1.val i = m) : ⦋m⦌ ⟶ b := by
  subst m
  exact x.2 i

theorem coord_eq (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    coord x i = ⟨m, readAt x i h⟩ := by
  subst m
  rfl

section

private theorem sum_drop [DecidableEq I] (s : Finset I) (d e : I → ℕ) (i : I)
    (hi : d i = e i + 1) (hne : ∀ j, j ≠ i → e j = d j) :
    ∑ j ∈ s, d j = (∑ j ∈ s, e j) + if i ∈ s then 1 else 0 := by
  rw [← Finset.sum_ite_eq' s i (fun _ ↦ 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, hi]
  · rw [ite_eq_right h, add_zero, hne j h]

private theorem face_weight [DecidableEq I] (x : Cells I b (n + 1)) (i : I)
    (h : x.1.val i = m + 1) (f : ⦋m⦌ ⟶ b) :
    ∑ j, (Function.update (coord x) i ⟨m, f⟩ j).1 = n := by
  have e := sum_drop Finset.univ x.1.val
    (fun j ↦ (Function.update (coord x) i ⟨m, f⟩ j).1) i
    (by rw [Function.update_self]; exact h)
    (fun j hj ↦ by rw [Function.update_of_ne hj]; rfl)
  rw [x.1.property, ite_eq_left (Finset.mem_univ i)] at e
  exact Nat.succ.inj e.symm

end

/-- Precompose the map at `i` with the coface omitting vertex `a`.
The dimension equality excludes a face on a zero-dimensional factor. -/
def face (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) : Cells I b n := by
  classical
  exact ofCoords (Function.update (coord x) i ⟨m, δ a ≫ readAt x i h⟩)
    (face_weight x i h _)

/-- A face with its vertex indexed directly by the original dimension plus one.
For a specified successor dimension, use `face` to avoid the index cast. -/
@[expose] def faceOfPos (x : Cells I b (n + 1)) (i : I) (h : 0 < x.1.val i)
    (a : Fin (x.1.val i + 1)) : Cells I b n :=
  face x i (Nat.sub_add_cancel h).symm (Fin.cast (congrArg Nat.succ (Nat.sub_add_cancel h).symm) a)

@[simp] theorem coord_face_self (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) :
    coord (face x i h a) i = ⟨m, δ a ≫ readAt x i h⟩ := by
  classical
  rw [face, coord_ofCoords, Function.update_self]

theorem coord_face_ne (x : Cells I b (n + 1)) {i j : I} (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) (hne : j ≠ i) :
    coord (face x i h a) j = coord x j := by
  classical
  rw [face, coord_ofCoords, Function.update_of_ne hne]

@[simp] theorem dim_face_self (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) : (face x i h a).1.val i = m :=
  congrArg Sigma.fst (coord_face_self x i h a)

theorem dim_face_ne (x : Cells I b (n + 1)) {i j : I} (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) (hne : j ≠ i) :
    (face x i h a).1.val j = x.1.val j :=
  congrArg Sigma.fst (coord_face_ne x h a hne)

theorem readAt_face_self (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) :
    readAt (face x i h a) i (dim_face_self x i h a) = δ a ≫ readAt x i h := by
  have e := coord_face_self x i h a
  rw [coord_eq _ _ (dim_face_self x i h a)] at e
  exact eq_of_heq (Sigma.mk.inj e).2

theorem readAt_face_ne (x : Cells I b (n + 1)) {i j : I}
    (hi : x.1.val i = m + 1) (a : Fin (m + 2)) (hne : j ≠ i) (hj : x.1.val j = l) :
    readAt (face x i hi a) j ((dim_face_ne x hi a hne).trans hj) = readAt x j hj := by
  have e := coord_face_ne x hi a hne
  rw [coord_eq _ _ ((dim_face_ne x hi a hne).trans hj), coord_eq _ _ hj] at e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The two orders of taking faces in distinct factors give the same cell. -/
theorem face_comm (x : Cells I b (n + 2)) {i j : I} (hne : i ≠ j)
    (hi : x.1.val i = m + 1) (hj : x.1.val j = l + 1) (a : Fin (m + 2)) (t : Fin (l + 2)) :
    face (face x i hi a) j ((dim_face_ne x hi a hne.symm).trans hj) t =
      face (face x j hj t) i ((dim_face_ne x hj t hne).trans hi) a := by
  apply cells_ext
  intro k
  by_cases hki : k = i
  · subst k
    rw [coord_face_ne _ _ _ hne, coord_face_self, coord_face_self, readAt_face_ne _ _ _ hne]
  by_cases hkj : k = j
  · subst k
    rw [coord_face_self, readAt_face_ne _ _ _ hne.symm, coord_face_ne _ _ _ hne.symm, coord_face_self]
  rw [coord_face_ne _ _ _ hkj, coord_face_ne _ _ _ hki,
    coord_face_ne _ _ _ hki, coord_face_ne _ _ _ hkj]

/-- Simplicial identity for deleting two vertices of one factor. -/
theorem face_face (x : Cells I b (n + 2)) (i : I) (h : x.1.val i = m + 2)
    {a t : Fin (m + 2)} (hat : a ≤ t) :
    face (face x i h t.succ) i (dim_face_self x i h t.succ) a =
      face (face x i h a.castSucc) i (dim_face_self x i h a.castSucc) t := by
  apply cells_ext
  intro j
  by_cases hji : j = i
  · subst j
    rw [coord_face_self, coord_face_self, readAt_face_self, readAt_face_self,
      ← Category.assoc, δ_comp_δ hat, Category.assoc]
  simp only [coord_face_ne _ _ _ hji]

/-- Postcompose every simplex with the same arrow of Δ. -/
@[expose] def post (g : b ⟶ c) (x : Cells I b n) : Cells I c n :=
  ⟨x.1, fun i ↦ x.2 i ≫ g⟩

theorem coord_post (g : b ⟶ c) (x : Cells I b n) (i : I) :
    coord (post g x) i = ⟨(coord x i).1, (coord x i).2 ≫ g⟩ := rfl

theorem readAt_post (g : b ⟶ c) (x : Cells I b n) (i : I) (h : x.1.val i = m) :
    readAt (post g x) i h = readAt x i h ≫ g := by
  subst m
  rfl

theorem post_face (g : b ⟶ c) (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1)
    (a : Fin (m + 2)) :
    post g (face x i h a) = face (post g x) i h a := by
  apply cells_ext
  intro j
  by_cases hji : j = i
  · subst j
    rw [coord_post, coord_face_self, coord_face_self (post g x) i h a, readAt_post g x i h]
    simp only [Category.assoc]
  rw [coord_post, coord_face_ne _ _ _ hji, coord_face_ne (post g x) h a hji, coord_post]

/-- Total dimension of the factors strictly preceding `i` in the specified order. -/
@[expose] def prefixDegree (r : LinearOrder I) (d : I → ℕ) (i : I) : ℕ :=
  letI := r
  ∑ j with j < i, d j

theorem prefixDegree_face_of_lt (r : LinearOrder I) (x : Cells I b (n + 1)) {i j : I}
    (h : x.1.val i = m + 1) (a : Fin (m + 2)) (hij : r.lt i j) :
    prefixDegree r x.1.val j = prefixDegree r (face x i h a).1.val j + 1 := by
  let _ := r
  have e := sum_drop {k | k < j} x.1.val (face x i h a).1.val i
    (by rw [dim_face_self, h]) (fun _ hk ↦ dim_face_ne x h a hk)
  rw [ite_eq_left ((Finset.mem_filter_univ i).mpr hij)] at e
  exact e

theorem prefixDegree_face_of_not_lt (r : LinearOrder I) (x : Cells I b (n + 1)) {i j : I}
    (h : x.1.val i = m + 1) (a : Fin (m + 2)) (hij : ¬r.lt i j) :
    prefixDegree r (face x i h a).1.val j = prefixDegree r x.1.val j := by
  let _ := r
  refine Finset.sum_congr rfl fun k hk ↦ dim_face_ne x h a ?_
  rintro rfl
  exact hij (Finset.mem_filter.mp hk).2

/-- Functor of cells of fixed total degree. -/
@[expose] def cellFunctor (I : Type) [Fintype I] (n : ℕ) : SimplexCategory ⥤ Type where
  obj b := Cells I b n
  map g := TypeCat.ofHom (post g)
  map_id b := by
    apply ConcreteCategory.hom_ext
    intro x
    change post (𝟙 b) x = x
    apply cells_ext
    intro i
    rw [coord_post, Category.comp_id]
  map_comp g f := by
    apply ConcreteCategory.hom_ext
    intro x
    change post (g ≫ f) x = post f (post g x)
    apply cells_ext
    intro i
    rw [coord_post, coord_post, coord_post]
    simp only [Category.assoc]

variable (R : Type) [CommRing R]

/-- Degree `n` of the complex, free on the cells and independent of their ordering. -/
@[expose] def modules (I : Type) [Fintype I] (n : ℕ) : SimplexCategory ⥤ ModuleCat.{0} R :=
  cellFunctor I n ⋙ ModuleCat.free R

/-- The basis vector of a cell. -/
@[expose] def gen (x : Cells I b n) : (modules R I n).obj b :=
  ModuleCat.freeMk x

theorem gen_ext {M : ModuleCat.{0} R} {f g : (modules R I n).obj b ⟶ M}
    (h : ∀ x : Cells I b n, f.hom (gen R x) = g.hom (gen R x)) : f = g :=
  ModuleCat.free_hom_ext (X := Cells I b n) h

@[simp] theorem map_gen (g : b ⟶ c) (x : Cells I b n) :
    ((modules R I n).map g).hom (gen R x) = gen R (post g x) :=
  ModuleCat.free_map_apply (R := R) (TypeCat.ofHom (post g)) x

variable (r : LinearOrder I)

/-- Contribution of factor `i` to the boundary, including the Koszul sign.
A vertex in this factor contributes zero. -/
def axis (i : I) (n : ℕ) (b : SimplexCategory) :
    (modules R I (n + 1)).obj b ⟶ (modules R I n).obj b :=
  ModuleCat.freeDesc (M := (modules R I n).obj b)
    (TypeCat.ofHom fun x : Cells I b (n + 1) ↦
      if h : 0 < x.1.val i then
        (-1 : R) ^ prefixDegree r x.1.val i •
          ∑ a : Fin (x.1.val i - 1 + 2), (-1 : R) ^ a.val •
            gen R (face x i (Nat.sub_add_cancel h).symm a)
      else 0)

theorem axis_gen (x : Cells I b (n + 1)) (i : I) :
    (axis R r i n b).hom (gen R x) =
      if h : 0 < x.1.val i then
        (-1 : R) ^ prefixDegree r x.1.val i •
          ∑ a : Fin (x.1.val i - 1 + 2), (-1 : R) ^ a.val •
            gen R (face x i (Nat.sub_add_cancel h).symm a)
      else 0 := by
  unfold axis gen
  exact ModuleCat.freeDesc_apply _ x

theorem axis_gen_zero (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = 0) :
    (axis R r i n b).hom (gen R x) = 0 := by
  rw [axis_gen, dite_eq_right (by omega)]

theorem axis_gen_succ (x : Cells I b (n + 1)) (i : I) (h : x.1.val i = m + 1) :
    (axis R r i n b).hom (gen R x) =
      (-1 : R) ^ prefixDegree r x.1.val i •
        ∑ a : Fin (m + 2), (-1 : R) ^ a.val • gen R (face x i h a) := by
  have e : m = x.1.val i - 1 := by omega
  subst m
  rw [axis_gen, dite_eq_left (by omega)]

theorem axis_gen_pos (x : Cells I b (n + 1)) (i : I) (h : 0 < x.1.val i) :
    (axis R r i n b).hom (gen R x) =
      (-1 : R) ^ prefixDegree r x.1.val i •
        ∑ a : Fin (x.1.val i + 1), (-1 : R) ^ a.val • gen R (faceOfPos x i h a) := by
  rw [axis_gen, dite_eq_left h]
  congr 1
  symm
  exact Equiv.sum_comp (finCongr (congrArg Nat.succ (Nat.sub_add_cancel h).symm))
    (fun a ↦ (-1 : R) ^ a.val • gen R (face x i (Nat.sub_add_cancel h).symm a))

/-- The signed boundary in each factor is natural in the target simplex. -/
theorem axis_naturality (i : I) (n : ℕ) (g : b ⟶ c) :
    (modules R I (n + 1)).map g ≫ axis R r i n c =
      axis R r i n b ≫ (modules R I n).map g := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, map_gen]
  cases h : x.1.val i with
  | zero =>
    rw [axis_gen_zero R r (post g x) i h, axis_gen_zero R r x i h, map_zero]
  | succ m =>
    rw [axis_gen_succ R r (post g x) i h, axis_gen_succ R r x i h]
    simp only [map_smul, map_sum, map_gen, post_face]
    rfl

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: total differential on the unnormalized tensor power. -/
@[expose] def differential (n : ℕ) : modules R I (n + 1) ⟶ modules R I n where
  app b := ∑ i, axis R r i n b
  naturality := by
    intro b c g
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ axis_naturality R r i n g

theorem differential_gen (x : Cells I b (n + 1)) :
    ((differential R r n).app b).hom (gen R x) =
      ∑ i, (axis R r i n b).hom (gen R x) := by
  rw [differential, ModuleCat.hom_sum, LinearMap.sum_apply]

section

-- Partition the two deleted vertices by which one is deleted first.
private theorem sum_faces {A : Type} [AddCommGroup A]
    (f : Fin (m + 3) → Fin (m + 2) → A)
    (hf : ∀ a t : Fin (m + 2), a ≤ t → f a.castSucc t = -f t.succ a) :
    ∑ a, ∑ t, f a t = 0 := by
  let s : Finset (Fin (m + 3) × Fin (m + 2)) := {p | p.1.val ≤ p.2.val}
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_add_sum_compl s,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let forward : ∀ p ∈ s, Fin (m + 3) × Fin (m + 2) := fun p hp ↦
    (p.2.succ, p.1.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.2.isLt))
  let back : ∀ p ∈ sᶜ, Fin (m + 3) × Fin (m + 2) := fun p hp ↦
    (p.2.castSucc, p.1.pred (by
      simp only [s, Finset.mem_compl, Finset.mem_filter_univ] at hp
      intro he
      rw [he, Fin.val_zero] at hp
      exact hp (Nat.zero_le _)))
  refine Finset.sum_bij' forward back ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [s, forward, Finset.mem_compl, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castLT]
    exact Nat.not_lt_of_ge (Finset.mem_filter.mp hp).2
  · intro p hp
    simp only [s, Finset.mem_compl, Finset.mem_filter_univ] at hp
    simp only [s, back, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    simp only [forward, back, Fin.pred_succ, Fin.castSucc_castLT]
  · intro p hp
    simp only [forward, back, Fin.succ_pred, Fin.castLT_castSucc]
  · intro p hp
    exact hf (forward p hp).2 p.2 (Finset.mem_filter.mp hp).2

-- The second factor can equal the first. Its dimension must be read after
-- taking the first face, just as for its sign.
private theorem axis_twice_gen (x : Cells I b (n + 2)) (i j : I)
    (hi : x.1.val i = m + 1) (hj : ∀ a : Fin (m + 2), (face x i hi a).1.val j = l + 1) :
    (axis R r j n b).hom ((axis R r i (n + 1) b).hom (gen R x)) =
      ∑ a : Fin (m + 2), ∑ t : Fin (l + 2),
        (-1 : R) ^ (prefixDegree r x.1.val i + a.val +
          prefixDegree r (face x i hi a).1.val j + t.val) •
        gen R (face (face x i hi a) j (hj a) t) := by
  rw [axis_gen_succ R r x i hi, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, axis_gen_succ R r _ j (hj a)]
  simp only [Finset.smul_sum, smul_smul, pow_add, mul_assoc]

private theorem sign_step {M : ModuleCat.{0} R} (v : M) {u w : ℕ} (h : w = u + 1) :
    (-1 : R) ^ u • v = -((-1 : R) ^ w • v) := by
  rw [h, pow_succ, mul_neg_one, neg_smul, neg_neg]

private theorem axis_twice_zero (x : Cells I b (n + 2)) (i j : I)
    (hi : x.1.val i = m + 1) (hj : ∀ a : Fin (m + 2), (face x i hi a).1.val j = 0) :
    (axis R r j n b).hom ((axis R r i (n + 1) b).hom (gen R x)) = 0 := by
  rw [axis_gen_succ R r x i hi, map_smul, map_sum]
  suffices ∀ a : Fin (m + 2), (axis R r j n b).hom
      ((-1 : R) ^ a.val • gen R (face x i hi a)) = 0 by
    rw [Finset.sum_eq_zero (fun a _ ↦ this a), smul_zero]
  intro a
  rw [map_smul, axis_gen_zero R r _ _ (hj a), smul_zero]

end

/-- The boundary in a single factor squares to zero, also in dimensions zero and one. -/
theorem axis_sq (i : I) (n : ℕ) (b : SimplexCategory) :
    axis R r i (n + 1) b ≫ axis R r i n b = 0 := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  cases h : x.1.val i with
  | zero => rw [axis_gen_zero R r x i h, map_zero]
  | succ m =>
    cases m with
    | zero => exact axis_twice_zero R r x i i h (dim_face_self x i h)
    | succ m =>
      rw [axis_twice_gen R r x i i h (dim_face_self x i h)]
      apply sum_faces
      intro a t hat
      rw [face_face x i h hat]
      apply sign_step
      let _ := r
      simp only [prefixDegree_face_of_not_lt r x h _ (lt_irrefl i),
        Fin.val_castSucc, Fin.val_succ]
      omega

section

private theorem axis_anticomm_of_lt {i j : I} (hij : r.lt i j) (n : ℕ) (b : SimplexCategory) :
    axis R r i (n + 1) b ≫ axis R r j n b + axis R r j (n + 1) b ≫ axis R r i n b = 0 := by
  let _ := r
  have hne : i ≠ j := ne_of_lt hij
  apply gen_ext R
  intro x
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  cases hi : x.1.val i with
  | zero =>
    rw [axis_gen_zero R r x i hi, map_zero, zero_add]
    cases hj : x.1.val j with
    | zero => rw [axis_gen_zero R r x j hj, map_zero]
    | succ l =>
      exact axis_twice_zero R r x j i hj (fun t ↦ (dim_face_ne x hj t hne).trans hi)
  | succ m =>
    cases hj : x.1.val j with
    | zero =>
      rw [axis_gen_zero R r x j hj, map_zero, add_zero]
      exact axis_twice_zero R r x i j hi (fun a ↦ (dim_face_ne x hi a hne.symm).trans hj)
    | succ l =>
      rw [axis_twice_gen R r x i j hi (fun a ↦ (dim_face_ne x hi a hne.symm).trans hj),
        axis_twice_gen R r x j i hj (fun t ↦ (dim_face_ne x hj t hne).trans hi),
        ← eq_neg_iff_add_eq_zero, Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [face_comm x hne hi hj a t]
      apply sign_step
      rw [prefixDegree_face_of_not_lt r x hj t (not_lt_of_ge (le_of_lt hij)),
        prefixDegree_face_of_lt r x hi a hij]
      omega

end

/-- Taking signed boundaries in opposite orders gives opposite coefficients. -/
theorem axis_anticomm (i j : I) (n : ℕ) (b : SimplexCategory) :
    axis R r i (n + 1) b ≫ axis R r j n b + axis R r j (n + 1) b ≫ axis R r i n b = 0 := by
  let _ := r
  rcases lt_trichotomy i j with h | rfl | h
  · exact axis_anticomm_of_lt R r h n b
  · rw [axis_sq, zero_add]
  · exact (add_comm _ _).trans (axis_anticomm_of_lt R r h n b)

section

-- The swap involution pairs all off-diagonal terms. Its fixed points must
-- vanish separately since the coefficient ring may have 2-torsion.
private theorem sum_pairs {A : Type} [AddCommGroup A] (f : I → I → A)
    (diag : ∀ i, f i i = 0) (swap : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  rw [← Fintype.sum_prod_type (fun p : I × I ↦ f p.1 p.2)]
  refine Finset.sum_ninvolution Prod.swap (fun p ↦ swap _ _) ?_
    (fun _ ↦ Finset.mem_univ _) Prod.swap_swap
  rintro ⟨i, j⟩ h he
  have e : j = i := congrArg Prod.fst he
  subst j
  exact h (diag i)

end

/-- The square of the total differential vanishes over any commutative ring. -/
theorem differential_sq (n : ℕ) :
    differential R r (n + 1) ≫ differential R r n = 0 := by
  apply NatTrans.ext
  funext b
  rw [NatTrans.comp_app, Limits.zero_app]
  unfold differential
  rw [Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]
  apply sum_pairs
  · exact fun i ↦ axis_sq R r i n b
  · exact fun i j ↦ axis_anticomm R r i j n b

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the free chain complex of products of simplices. The explicit
order `r` determines the Koszul signs of the tensor differential. -/
@[expose] def chains : ChainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℕ :=
  ChainComplex.of (modules R I) (differential R r) (differential_sq R r)

theorem chains_X (n : ℕ) : (chains R r).X n = modules R I n := rfl

theorem chains_d (n : ℕ) : (chains R r).d (n + 1) n = differential R r n :=
  ChainComplex.of_d _ _ _

/-- Action of an arrow of Δ on the basis in the packaged complex. -/
theorem chains_map_gen (g : b ⟶ c) (x : Cells I b n) :
    (((chains R r).X n).map g).hom (gen R x) = gen R (post g x) :=
  map_gen R g x

/-- Split the boundary by factor before using `axis_gen_zero` or `axis_gen_succ`. -/
theorem chains_d_gen_eq_sum (x : Cells I b (n + 1)) :
    (((chains R r).d (n + 1) n).app b).hom (gen R x) =
      ∑ i, (axis R r i n b).hom (gen R x) := by
  rw [chains_d]
  exact differential_gen R r x

/-- The boundary of a cell is the Koszul-signed sum over its positive-dimensional
factors, with the alternating sum over vertex deletions in each such factor. -/
theorem chains_d_gen (x : Cells I b (n + 1)) :
    (((chains R r).d (n + 1) n).app b).hom (gen R x) =
      ∑ i : {i : I // 0 < x.1.val i}, (-1 : R) ^ prefixDegree r x.1.val i.val •
        ∑ a : Fin (x.1.val i.val + 1), (-1 : R) ^ a.val • gen R (faceOfPos x i.val i.property a) := by
  rw [chains_d_gen_eq_sum,
    ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < x.1.val i)]
  have hz : ∀ i : {i : I // ¬0 < x.1.val i}, (axis R r i.val n b).hom (gen R x) = 0 :=
    fun i ↦ axis_gen_zero R r x i.val (Nat.eq_zero_of_not_pos i.property)
  rw [Finset.sum_eq_zero (fun i _ ↦ hz i), add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ axis_gen_pos R r x i.val i.property

end Masullo.ADII.Higher.Weighted.Cell
