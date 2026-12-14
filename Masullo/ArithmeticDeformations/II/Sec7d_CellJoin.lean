module

public import Masullo.ArithmeticDeformations.II.Sec7d_CellChains
public import Masullo.ArithmeticDeformations.II.Sec7d_KoszulOrder

/-! ADII v1, Theorem 7.2.1, pp. 14–15. Decomposition of the tensor
power of simplex chains over a disjoint union of finite index sets. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory SimplexCategory
open scoped Simplicial

variable {I J : Type} [Fintype I] [Fintype J]
  {b c : SimplexCategory} {n m k l : ℕ}

/-- Concatenate two cells. The specified degree avoids casts on generators. -/
@[expose] def join (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
    Cells (I ⊕ J) b k :=
  ofCoords (Sum.elim (coord x) (coord y)) (by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) x.1.property y.1.property).trans h)

@[simp] theorem coord_join_left (h : n + m = k) (x : Cells I b n) (y : Cells J b m)
    (i : I) : coord (join h x y) (.inl i) = coord x i := rfl

@[simp] theorem coord_join_right (h : n + m = k) (x : Cells I b n) (y : Cells J b m)
    (i : J) : coord (join h x y) (.inr i) = coord y i := rfl

theorem join_dims (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
    (join h x y).1.val = Sum.elim x.1.val y.1.val := by
  funext i
  cases i <;> rfl

theorem post_join (g : b ⟶ c) (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
    post g (join h x y) = join h (post g x) (post g y) := by
  apply cells_ext
  rintro (i | j) <;> rfl

/-- The degreewise basis of the disjoint union splits uniquely over all
decompositions of the degree. -/
def joinEquiv (I J : Type) [Fintype I] [Fintype J] (b : SimplexCategory) (k : ℕ) :
    (Σ n m : ℕ, (n + m = k) ×' Cells I b n ×' Cells J b m) ≃ Cells (I ⊕ J) b k where
  toFun z := join z.2.2.1 z.2.2.2.1 z.2.2.2.2
  invFun z :=
    ⟨∑ i, z.1.val (.inl i), ∑ j, z.1.val (.inr j),
      (Fintype.sum_sum_type z.1.val).symm.trans z.1.property,
      ofCoords (coord z ∘ Sum.inl) rfl, ofCoords (coord z ∘ Sum.inr) rfl⟩
  left_inv := by
    rintro ⟨n, m, h, x, y⟩
    rcases x with ⟨⟨d, rfl⟩, f⟩
    rcases y with ⟨⟨e, rfl⟩, g⟩
    rfl
  right_inv z := by
    apply cells_ext
    rintro (i | j) <;> rfl

theorem face_join_left (h : n + 1 + m = k + 1) (x : Cells I b (n + 1)) (y : Cells J b m)
    (i : I) (hi : x.1.val i = l + 1) (a : Fin (l + 2)) :
    face (join h x y) (.inl i) hi a = join (by omega) (face x i hi a) y := by
  apply cells_ext
  rintro (j | j)
  · by_cases e : j = i
    · subst j
      erw [coord_face_self, coord_join_left, coord_face_self]
      rfl
    exact (coord_face_ne (join h x y) (i := .inl i) (j := .inl j) hi a
      (by simpa using e)).trans (coord_face_ne x hi a e).symm
  · exact coord_face_ne (join h x y) (i := .inl i) (j := .inr j) hi a (by simp)

theorem face_join_right (h : n + (m + 1) = k + 1) (x : Cells I b n) (y : Cells J b (m + 1))
    (i : J) (hi : y.1.val i = l + 1) (a : Fin (l + 2)) :
    face (join h x y) (.inr i) hi a = join (by omega) x (face y i hi a) := by
  apply cells_ext
  rintro (j | j)
  · exact coord_face_ne (join h x y) (i := .inr i) (j := .inl j) hi a (by simp)
  · by_cases e : j = i
    · subst j
      erw [coord_face_self, coord_join_right, coord_face_self]
      rfl
    exact (coord_face_ne (join h x y) (i := .inr i) (j := .inr j) hi a
      (by simpa using e)).trans (coord_face_ne y hi a e).symm

variable (r : LinearOrder I) (s : LinearOrder J)

theorem prefix_join_left (h : n + m = k) (x : Cells I b n) (y : Cells J b m) (i : I) :
    prefixDegree (sumLexOrder r s) (join h x y).1.val (.inl i) =
      prefixDegree r x.1.val i := by
  let _ := r
  let _ := s
  let _ := sumLexOrder r s
  simp [prefixDegree, Finset.sum_filter, Fintype.sum_sum_type, join_dims, sumLexOrder_lt]

theorem prefix_join_right (h : n + m = k) (x : Cells I b n) (y : Cells J b m) (j : J) :
    prefixDegree (sumLexOrder r s) (join h x y).1.val (.inr j) =
      n + prefixDegree s y.1.val j := by
  let _ := r
  let _ := s
  let _ := sumLexOrder r s
  simp [prefixDegree, Finset.sum_filter, Fintype.sum_sum_type, join_dims, sumLexOrder_lt,
    Sum.Lex.sep, x.1.property]

variable (R : Type) [CommRing R]

/-- The external product of the chains in degrees n and m, in block order. -/
def joinLinear (I J : Type) [Fintype I] [Fintype J] (b : SimplexCategory) (h : n + m = k) :
    ((modules R I n).obj b) →ₗ[R] ((modules R J m).obj b) →ₗ[R] ((modules R (I ⊕ J) k).obj b) :=
  (ModuleCat.freeDesc (M := ModuleCat.of R
      (((modules R J m).obj b) →ₗ[R] ((modules R (I ⊕ J) k).obj b)))
    (TypeCat.ofHom fun x : Cells I b n ↦
      (ModuleCat.freeDesc (M := ((modules R (I ⊕ J) k).obj b))
        (TypeCat.ofHom fun y : Cells J b m ↦ gen R (join h x y))).hom)).hom

@[simp] theorem joinLinear_gen (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
    joinLinear R I J b h (gen R x) (gen R y) = gen R (join h x y) := by
  let g := fun x : Cells I b n ↦
    (ModuleCat.freeDesc (M := (modules R (I ⊕ J) k).obj b)
      (TypeCat.ofHom fun y : Cells J b m ↦ gen R (join h x y))).hom
  have e : joinLinear R I J b h (gen R x) = g x :=
    ModuleCat.freeDesc_apply (M := ModuleCat.of R
      (((modules R J m).obj b) →ₗ[R] ((modules R (I ⊕ J) k).obj b))) (TypeCat.ofHom g) x
  rw [e]
  exact ModuleCat.freeDesc_apply (M := (modules R (I ⊕ J) k).obj b)
    (TypeCat.ofHom fun y : Cells J b m ↦ gen R (join h x y)) y

theorem joinEquiv_apply (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
    joinEquiv I J b k ⟨n, m, h, x, y⟩ = join h x y := by rfl

theorem join_ext {M : ModuleCat.{0} R} {f g : ((modules R (I ⊕ J) k).obj b) ⟶ M}
    (h : ∀ (n m : ℕ) (e : n + m = k) (x : Cells I b n) (y : Cells J b m),
      f (gen R (join e x y)) = g (gen R (join e x y))) : f = g := by
  apply gen_ext
  intro z
  obtain ⟨⟨n, m, e, x, y⟩, rfl⟩ := (joinEquiv I J b k).surjective z
  exact h n m e x y

/-- Bilinear maps from a pair of degrees agree if they agree on generators. -/
theorem bilinear_ext {M : Type} [AddCommGroup M] [Module R M]
    {f g : ((modules R I n).obj b) →ₗ[R] ((modules R J m).obj b) →ₗ[R] M}
    (h : ∀ (x : Cells I b n) (y : Cells J b m), f (gen R x) (gen R y) = g (gen R x) (gen R y)) :
    f = g := by
  have h₁ : (ModuleCat.ofHom f) = (ModuleCat.ofHom g) := by
    apply gen_ext
    intro x
    have h₂ : ModuleCat.ofHom (f (gen R x)) = ModuleCat.ofHom (g (gen R x)) :=
      gen_ext R (fun y ↦ h x y)
    exact congrArg ModuleCat.Hom.hom h₂
  exact congrArg ModuleCat.Hom.hom h₁

/-- Giving a linear map on a block sum amounts to giving bilinear maps on
all pairs of homogeneous degrees adding up to the total degree. -/
theorem existsUnique_join {M : ModuleCat.{0} R}
    (f : ∀ n m : ℕ, n + m = k → ((modules R I n).obj b) →ₗ[R] ((modules R J m).obj b) →ₗ[R] M) :
    ∃! g : ((modules R (I ⊕ J) k).obj b) ⟶ M, ∀ (n m : ℕ) (h : n + m = k)
      (x : (modules R I n).obj b) (y : (modules R J m).obj b),
      g (joinLinear R I J b h x y) = f n m h x y := by
  let ev : (Σ n m : ℕ, (n + m = k) ×' Cells I b n ×' Cells J b m) → M :=
    fun z ↦ f z.1 z.2.1 z.2.2.1 (gen R z.2.2.2.1) (gen R z.2.2.2.2)
  let g : ((modules R (I ⊕ J) k).obj b) ⟶ M :=
    ModuleCat.freeDesc (M := M) (TypeCat.ofHom (ev ∘ (joinEquiv I J b k).symm))
  have hg (n m : ℕ) (h : n + m = k) (x : Cells I b n) (y : Cells J b m) :
      g (gen R (join h x y)) = f n m h (gen R x) (gen R y) := by
    rw [← joinEquiv_apply]
    unfold g gen
    erw [ModuleCat.freeDesc_apply]
    exact congrArg ev ((joinEquiv I J b k).symm_apply_apply ⟨n, m, h, x, y⟩)
  refine ⟨g, ?_, ?_⟩
  · intro n m h x y
    have e : (joinLinear R I J b h).compr₂ g.hom = f n m h := by
      apply bilinear_ext
      intro x y
      change g (joinLinear R I J b h (gen R x) (gen R y)) = _
      rw [joinLinear_gen, hg]
    exact DFunLike.congr_fun (DFunLike.congr_fun e x) y
  · intro g' hg'
    apply join_ext
    intro n m h x y
    rw [hg, ← hg', joinLinear_gen]

theorem joinLinear_naturality (g : b ⟶ c) (h : n + m = k)
    (x : (modules R I n).obj b) (y : (modules R J m).obj b) :
    (modules R (I ⊕ J) k).map g (joinLinear R I J b h x y) =
      joinLinear R I J c h ((modules R I n).map g x) ((modules R J m).map g y) := by
  have e : (joinLinear R I J b h).compr₂ ((modules R (I ⊕ J) k).map g).hom =
      (joinLinear R I J c h).compl₁₂ ((modules R I n).map g).hom ((modules R J m).map g).hom := by
    apply bilinear_ext
    intro u v
    change ((modules R (I ⊕ J) k).map g).hom (joinLinear R I J b h (gen R u) (gen R v)) =
      joinLinear R I J c h (((modules R I n).map g).hom (gen R u))
        (((modules R J m).map g).hom (gen R v))
    rw [joinLinear_gen, map_gen, map_gen, map_gen, joinLinear_gen, post_join]
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

theorem axis_join_left (h : n + 1 + m = k + 1) (x : Cells I b (n + 1)) (y : Cells J b m)
    (i : I) :
    (axis R (sumLexOrder r s) (.inl i) k b).hom (gen R (join h x y)) =
      joinLinear R I J b (n := n) (by omega)
        ((axis R r i n b).hom (gen R x)) (gen R y) := by
  cases hi : x.1.val i with
  | zero =>
    rw [axis_gen_zero R _ _ _ hi, map_zero, LinearMap.zero_apply]
    exact axis_gen_zero R _ _ _ hi
  | succ d =>
    rw [axis_gen_succ R _ (join h x y) (.inl i) hi, axis_gen_succ R _ x i hi,
      prefix_join_left]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      joinLinear_gen, face_join_left]

theorem axis_join_right (h : n + (m + 1) = k + 1) (x : Cells I b n) (y : Cells J b (m + 1))
    (j : J) :
    (axis R (sumLexOrder r s) (.inr j) k b).hom (gen R (join h x y)) =
      (-1 : R) ^ n • joinLinear R I J b (m := m) (by omega)
        (gen R x) ((axis R s j m b).hom (gen R y)) := by
  cases hj : y.1.val j with
  | zero =>
    rw [axis_gen_zero R _ y j hj, map_zero, smul_zero]
    exact axis_gen_zero R _ _ _ hj
  | succ d =>
    rw [axis_gen_succ R _ (join h x y) (.inr j) hj, axis_gen_succ R _ y j hj,
      prefix_join_right, pow_add, mul_smul]
    simp only [map_smul, map_sum, joinLinear_gen, face_join_right]

/-- Apply the boundary in the first block only, using zero in degree zero. -/
def joinBoundaryLeft (J : Type) [Fintype J] (b : SimplexCategory) (h : n + m = k + 1) :
    (modules R I n).obj b →ₗ[R] (modules R J m).obj b →ₗ[R] (modules R (I ⊕ J) k).obj b := by
  cases n with
  | zero => exact 0
  | succ n =>
    exact (joinLinear R I J b (n := n) (m := m) (by omega)).comp
      ((differential R r n).app b).hom

/-- Apply the boundary in the second block, including the Koszul sign. -/
def joinBoundaryRight (I : Type) [Fintype I] (b : SimplexCategory) (h : n + m = k + 1) :
    (modules R I n).obj b →ₗ[R] (modules R J m).obj b →ₗ[R] (modules R (I ⊕ J) k).obj b := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact (-1 : R) ^ n • ((joinLinear R I J b (n := n) (m := m) (by omega)).flip.comp
      ((differential R s m).app b).hom).flip

theorem joinBoundaryLeft_zero (h : 0 + m = k + 1) :
    joinBoundaryLeft r R J b h = 0 := by rfl

theorem joinBoundaryLeft_succ (h : n + 1 + m = k + 1)
    (x : (modules R I (n + 1)).obj b) (y : (modules R J m).obj b) :
    joinBoundaryLeft r R J b h x y =
      joinLinear R I J b (n := n) (by omega) (((differential R r n).app b).hom x) y := by rfl

theorem joinBoundaryRight_zero (h : n + 0 = k + 1) :
    joinBoundaryRight s R I b h = 0 := by rfl

theorem joinBoundaryRight_succ (h : n + (m + 1) = k + 1)
    (x : (modules R I n).obj b) (y : (modules R J (m + 1)).obj b) :
    joinBoundaryRight s R I b h x y =
      (-1 : R) ^ n • joinLinear R I J b (m := m) (by omega) x
        (((differential R s m).app b).hom y) := by rfl

private theorem zero_dim (x : Cells I b 0) (i : I) : x.1.val i = 0 := by
  classical
  have h := x.1.property
  rw [← Finset.sum_erase_add _ x.1.val (Finset.mem_univ i)] at h
  omega

/-- In the block order, concatenation of cells satisfies the tensor
differential identity in all degrees, also for empty blocks. -/
theorem differential_join (h : n + m = k + 1)
    (x : (modules R I n).obj b) (y : (modules R J m).obj b) :
    ((differential R (sumLexOrder r s) k).app b).hom (joinLinear R I J b h x y) =
      joinBoundaryLeft r R J b h x y + joinBoundaryRight s R I b h x y := by
  have e : (joinLinear R I J b h).compr₂ ((differential R (sumLexOrder r s) k).app b).hom =
      joinBoundaryLeft r R J b h + joinBoundaryRight s R I b h := by
    apply bilinear_ext
    intro u v
    change ((differential R (sumLexOrder r s) k).app b).hom
        (joinLinear R I J b h (gen R u) (gen R v)) =
      joinBoundaryLeft r R J b h (gen R u) (gen R v) +
        joinBoundaryRight s R I b h (gen R u) (gen R v)
    rw [joinLinear_gen, differential_gen, Fintype.sum_sum_type]
    congr 1
    · cases n with
      | zero =>
        rw [joinBoundaryLeft_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun i _ ↦ axis_gen_zero R _ _ _ (zero_dim u i)
      | succ n =>
        rw [joinBoundaryLeft_succ, differential_gen, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ axis_join_left r s R h u v i
    · cases m with
      | zero =>
        rw [joinBoundaryRight_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun j _ ↦ axis_gen_zero R _ _ _ (zero_dim v j)
      | succ m =>
        rw [joinBoundaryRight_succ, differential_gen, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ axis_join_right r s R h u v j
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

end Masullo.ADII.Higher.Weighted.Cell
