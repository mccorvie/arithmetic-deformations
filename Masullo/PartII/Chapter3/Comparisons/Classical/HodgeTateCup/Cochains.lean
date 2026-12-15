module

public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Alexander–Whitney products on the alternating cochains of a cosimplicial
algebra. An explicit equality of degrees avoids transports in the algebra. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

variable {S : Type u} [CommRing S] (E : CosimplicialObject (CommAlgCat.{u} S))
    {i j n : ℕ}

local notation "T" m:arg => E.obj ⦋m⦌

/-- Take the first i edges and last j edges with common vertex i. -/
@[expose] def aw (h : i + j = n) (x : T i) (y : T j) : T n :=
  (E.map (subinterval 0 i (by omega : 0 + i ≤ n))).hom x *
  (E.map (subinterval i j h.le)).hom y

theorem aw_natural {F : CosimplicialObject (CommAlgCat.{u} S)} (α : E ⟶ F)
    (h : i + j = n) (x : T i) (y : T j) :
    (α.app ⦋n⦌).hom (aw E h x y) =
      aw F h ((α.app ⦋i⦌).hom x) ((α.app ⦋j⦌).hom y) := by
  have e {a b : SimplexCategory} (f : a ⟶ b) (v : E.obj a) :
      (α.app b).hom ((E.map f).hom v) = (F.map f).hom ((α.app a).hom v) :=
    ConcreteCategory.congr_hom (α.naturality f) v
  rw [aw, map_mul, e, e, aw]

section Faces

private theorem val_sub {a b : ℕ} (k : ℕ) (h : k + a ≤ b) (v : Fin (a+1)) :
    ((subinterval k a h).toOrderHom v).val = v.val + k := rfl

private def skipAt (k t : ℕ) := if t < k then t else t + 1

private theorem val_face {a : ℕ} (k : Fin (a+2)) (v : Fin (a+1)) :
    ((δ k).toOrderHom v).val = skipAt k.val v.val := by
  unfold skipAt
  change (k.succAbove v).val = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem block_face (a b c d : ℕ) (h : a + b ≤ c) (h' : d + (b+1) ≤ c+1)
    (k : Fin (b+2)) (l : Fin (c+2)) (he : a = d) (hl : l.val = k.val + a) :
    subinterval a b h ≫ δ l = δ k ≫ subinterval d (b+1) h' := by
  ext v : 3
  apply Fin.ext
  change Fin (b+1) at v
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_face, val_sub]
  unfold skipAt
  split_ifs <;> omega

private theorem block_shift {a b c d : ℕ} (h : a + b ≤ c) (h' : d + b ≤ c+1)
    (l : Fin (c+2)) (hl : (l.val ≤ a ∧ d = a+1) ∨ (a+b < l.val ∧ d = a)) :
    subinterval a b h ≫ δ l = subinterval d b h' := by
  ext v : 3
  apply Fin.ext
  change Fin (b+1) at v
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_face, val_sub]
  unfold skipAt
  split <;> omega

private theorem end_face {a b c d : ℕ} (h : a + (b+1) ≤ c) (h' : d + b ≤ c)
    (k : Fin (b+2)) (hk : (k.val = 0 ∧ d = a+1) ∨ (k.val = b+1 ∧ d = a)) :
    δ k ≫ subinterval a (b+1) h = subinterval d b h' := by
  ext v : 3
  apply Fin.ext
  change Fin (b+1) at v
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_face, val_sub]
  unfold skipAt
  split <;> omega

private theorem map_comp_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (z : E.obj a) :
    (E.map g).hom ((E.map f).hom z) = (E.map (f ≫ g)).hom z := by
  rw [Functor.map_comp]
  rfl

private theorem first_faces (h : i + j = n) (x : T i) (y : T j)
    (k : Fin (i+1)) (l : Fin (n+2)) (hl : l.val = k.val) :
    (E.map (δ l)).hom (aw E h x y) =
      aw E (by omega : i+1+j = n+1) ((E.map (δ k.castSucc)).hom x) y := by
  rw [aw, map_mul, aw, map_comp_apply, map_comp_apply, map_comp_apply,
    block_face 0 i n 0 _ (by omega) k.castSucc l rfl hl,
    block_shift (d := i+1) _ (by omega) l (Or.inl ⟨by omega, rfl⟩)]

private theorem last_faces (h : i + j = n) (x : T i) (y : T j)
    (k : Fin (j+1)) (l : Fin (n+2)) (hl : l.val = i+1+k.val) :
    (E.map (δ l)).hom (aw E h x y) =
      aw E (by omega : i+(j+1) = n+1) x ((E.map (δ k.succ)).hom y) := by
  rw [aw, map_mul, aw, map_comp_apply, map_comp_apply, map_comp_apply,
    block_face i j n i _ (by omega) k.succ l rfl (by rw [Fin.val_succ]; omega),
    block_shift (d := 0) _ (by omega) l (Or.inr ⟨by omega, rfl⟩)]

private theorem middle_faces (h : i + j = n) (x : T i) (y : T j) :
    aw E (by omega : i+1+j = n+1) ((E.map (δ (Fin.last (i+1)))).hom x) y =
      aw E (by omega : i+(j+1) = n+1) x ((E.map (δ 0)).hom y) := by
  rw [aw, aw, map_comp_apply, map_comp_apply,
    end_face (d := 0) _ (by omega) (Fin.last (i+1)) (Or.inr ⟨rfl,rfl⟩),
    end_face (d := i+1) _ (by omega) 0 (Or.inl ⟨rfl,rfl⟩)]

end Faces

section Sums

private theorem sum_blocks {a b c : ℕ} {M : Type u} [AddCommGroup M]
    (hc : a + b = c) (f : Fin c → M) :
    ∑ l, f l = (∑ k : Fin a, f ⟨k.val, by omega⟩) +
      ∑ k : Fin b, f ⟨a+k.val, by omega⟩ := by
  subst c
  exact Fin.sum_univ_add f

private theorem signed_cut {M : Type u} [AddCommGroup M] (h : i+j = n)
    (f : Fin (n+2) → M) (g : Fin (i+2) → M) (r : Fin (j+2) → M)
    (hf : ∀ (k : Fin (i+1)) (l : Fin (n+2)), l.val = k.val → f l = g k.castSucc)
    (hr : ∀ (k : Fin (j+1)) (l : Fin (n+2)), l.val = i+1+k.val → f l = r k.succ)
    (hm : g (Fin.last (i+1)) = r 0) :
    ∑ l, (-1 : ℤ)^l.val • f l =
      (∑ k, (-1 : ℤ)^k.val • g k) + (-1 : ℤ)^i • ∑ k, (-1 : ℤ)^k.val • r k := by
  rw [sum_blocks (by omega : i+1+(j+1) = n+2),
    Fin.sum_univ_castSucc (fun k => (-1 : ℤ)^k.val • g k),
    Fin.sum_univ_succ (fun k => (-1 : ℤ)^k.val • r k), smul_add, Finset.smul_sum]
  have e (k : Fin (j+1)) : i+1+k.val = i+k.succ.val := by rw [Fin.val_succ]; omega
  have left (k : Fin (i+1)) := hf k ⟨k.val, by omega⟩ rfl
  have right (k : Fin (j+1)) := hr k ⟨i+1+k.val, by omega⟩ rfl
  simp only [left, right]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_zsmul,
    hm, e, pow_succ, mul_neg, mul_one, neg_smul,
    pow_add, mul_smul]
  abel

end Sums

/-- The signed Leibniz identity in every pair of degrees for the actual
alternating coface differential. The two terms at the cut cancel. -/
theorem aw_leibniz (h : i+j = n) (x : T i) (y : T j) :
    diagonalDifferential E n (aw E h x y) =
      aw E (by omega : i+1+j = n+1) (diagonalDifferential E i x) y +
      (-1 : ℤ)^i • aw E (by omega : i+(j+1) = n+1) x (diagonalDifferential E j y) := by
  have hc := signed_cut h
    (fun l => (E.map (δ l)).hom (aw E h x y))
    (fun k => aw E (by omega : i+1+j = n+1) ((E.map (δ k)).hom x) y)
    (fun k => aw E (by omega : i+(j+1) = n+1) x ((E.map (δ k)).hom y))
    (first_faces E h x y) (last_faces E h x y) (middle_faces E h x y)
  rw [diagonalDifferential_apply, hc, diagonalDifferential_apply, diagonalDifferential_apply]
  simp only [aw, map_sum, map_zsmul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]

section Products

private theorem blocks {a b c d e f : ℕ} (h : a + b ≤ c) (g : d + c ≤ e)
    (l : f + b ≤ e) (he : a + d = f) :
    subinterval a b h ≫ subinterval d c g = subinterval f b l := by
  ext v : 3
  apply Fin.ext
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
  omega

theorem aw_assoc {k l m : ℕ} (hi : i+j = l) (hj : j+k = m)
    (hn : l+k = n) (x : T i) (y : T j) (z : T k) :
    aw E hn (aw E hi x y) z =
      aw E (by omega : i+m = n) x (aw E hj y z) := by
  simp only [aw, map_mul, map_comp_apply]
  rw [blocks (f := 0) _ _ (by omega) rfl,
    blocks (f := i) _ _ (by omega) (Nat.add_zero _),
    blocks (f := i) _ _ (by omega) (Nat.zero_add _),
    blocks (f := l) _ _ (by omega) (by omega), mul_assoc]

theorem aw_add_left (h : i+j = n) (x x' : T i) (y : T j) :
    aw E h (x+x') y = aw E h x y + aw E h x' y := by
  simp only [aw, map_add, add_mul]

theorem aw_add_right (h : i+j = n) (x : T i) (y y' : T j) :
    aw E h x (y+y') = aw E h x y + aw E h x y' := by
  simp only [aw, map_add, mul_add]

theorem aw_smul_left (h : i+j = n) (s : S) (x : T i) (y : T j) :
    aw E h (s • x) y = s • aw E h x y := by
  simp only [aw, map_smul, smul_mul_assoc]

theorem aw_smul_right (h : i+j = n) (s : S) (x : T i) (y : T j) :
    aw E h x (s • y) = s • aw E h x y := by
  simp only [aw, map_smul, mul_smul_comm]

/-- In bidegree (1,1) the two restrictions omit the last and first vertices. -/
theorem aw_edges (x y : T 1) :
    aw E (rfl : 1+1 = 2) x y = (E.map (δ 2)).hom x * (E.map (δ 0)).hom y := by
  have e : subinterval 0 1 (by decide : 0+1 ≤ 2) = δ 2 := by
    ext v : 3
    fin_cases v <;> rfl
  have f : subinterval 1 1 (by decide : 1+1 ≤ 2) = δ 0 := by
    ext v : 3
    fin_cases v <;> rfl
  rw [aw, e, f]

theorem differential_one (x : T 1) :
    diagonalDifferential E 1 x =
      (E.map (δ 0)).hom x - (E.map (δ 1)).hom x + (E.map (δ 2)).hom x := by
  rw [diagonalDifferential_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
    one_zsmul, neg_one_zsmul, sub_eq_add_neg]

theorem cocycle_one (x : T 1) (hx : diagonalDifferential E 1 x = 0) :
    (E.map (δ 1)).hom x = (E.map (δ 0)).hom x + (E.map (δ 2)).hom x := by
  rw [differential_one] at hx
  exact (sub_eq_zero.mp (by rw [← sub_add_eq_add_sub, hx] :
    (E.map (δ 0)).hom x + (E.map (δ 2)).hom x - (E.map (δ 1)).hom x = 0)).symm

/-- The pointwise product supplies a primitive for the signed commutator. -/
theorem aw_skew (x y : T 1) (hx : diagonalDifferential E 1 x = 0)
    (hy : diagonalDifferential E 1 y = 0) :
    aw E (rfl : 1+1 = 2) x y + aw E (rfl : 1+1 = 2) y x =
      diagonalDifferential E 1 (-(x*y)) := by
  rw [aw_edges, aw_edges, map_neg, differential_one, map_mul, map_mul, map_mul,
    cocycle_one E x hx, cocycle_one E y hy]
  ring

end Products

end Masullo.ADIV.PrimeComparison.HodgeTateCup
