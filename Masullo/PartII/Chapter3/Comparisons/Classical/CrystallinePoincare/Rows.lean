module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Koszul
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Staircase

/-! The last-vertex contraction. We sign the horizontal differential so that
the merging degeneracy itself is a contraction. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory HomologicalComplex exteriorPower
open scoped TensorProduct Classical

universe u

variable {S ι : Type u} [CommRing S] [Fintype ι]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module S (M n)]
    (f : ∀ n, Fin (n+2) → M n →ₗ[S] M (n+1))
    (r : ∀ n, M (n+1) →ₗ[S] M n)

local notation:max "J" n:arg => f n (Fin.last (n+1))

private def row (n : ℕ) : M n →ₗ[S] M (n+1) :=
  (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f n i.castSucc

private theorem row_apply (n : ℕ) (x : M n) :
    row f n x = (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f n i.castSucc x := by
  simp only [row, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem repeat_sign {V : Type u} [AddCommGroup V] (n : ℕ) (x : V) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem contract
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (n : ℕ) (x : M (n+1)) :
    r (n+1) (row f (n+1) x) = x - row f n (r n x) := by
  rw [row_apply, Fin.sum_univ_castSucc, map_zsmul, map_add, map_sum, map_zsmul,
    Fin.val_last, hr, smul_add, repeat_sign]
  simp only [map_zsmul, Fin.val_castSucc, hs]
  rw [pow_succ, mul_neg_one, neg_smul, row_apply, sub_eq_add_neg]
  exact add_comm _ _

private theorem start
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (x : M 0) : r 0 (row f 0 x) = x := by
  rw [row_apply, Fin.sum_univ_one, pow_zero, one_zsmul, Fin.val_zero, pow_zero, one_zsmul]
  exact hr 0 x

variable {K Y : CochainComplex (ModuleCat.{u} S) ℕ} (e : (n : ℕ) → K.X n ≃ₗ[S] M n)

private theorem row_diff
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (n : ℕ) (x : K.X n) :
    row f n (e n x) = (-1 : ℤ)^n • e (n+1) (K.d n (n+1) x) + J n (e n x) := by
  rw [hd, Fin.sum_univ_castSucc, smul_add, Fin.val_last, pow_succ, mul_neg_one,
    neg_smul, smul_neg, repeat_sign, neg_add_cancel_right]
  exact row_apply _ _ _

private theorem row_last
    (hj : ∀ n i x, f (n+1) (Fin.castSucc i) (f n (Fin.last (n+1)) x) =
      f (n+1) (Fin.last (n+2)) (f n i x))
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (n : ℕ) (x : K.X n) :
    row f (n+1) (J n (e n x)) = (-1 : ℤ)^(n+1) • J (n+1) (e (n+1) (K.d n (n+1) x)) := by
  simp only [row_apply, hd, map_sum, map_zsmul, hj]

private theorem row_sq
    (hj : ∀ n i x, f (n+1) (Fin.castSucc i) (f n (Fin.last (n+1)) x) =
      f (n+1) (Fin.last (n+2)) (f n i x))
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (n : ℕ) (x : M n) : row f (n+1) (row f n x) = 0 := by
  obtain ⟨x,rfl⟩ := (e n).surjective x
  have hz : K.d (n+1) (n+2) (K.d n (n+1) x) = 0 :=
    ConcreteCategory.congr_hom (K.d_comp_d _ _ _) x
  rw [row_diff f e hd, map_add, map_zsmul, row_diff f e hd, hz, map_zero, smul_zero,
    zero_add, row_last f e hj hd, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

local notation "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "u₀" => ιMulti S 0 (Fin.elim0 : Fin 0 → ι →₀ S)
variable (D : (n : ℕ) → ι → M n →ₗ[S] M n)

private theorem row_comm
    (hc : ∀ n (i : Fin (n+1)) j x, D (n+1) j (f n i.castSucc x) = f n i.castSucc (D n j x))
    (n : ℕ) (i : ι) (x : M n) :
    D (n+1) i (row f n x) = row f n (D n i x) := by
  simp only [row_apply, map_zsmul, map_sum, hc]

private theorem constants
    (hz : ∀ n x, (∀ i, D (n+1) i x = 0) ↔ ∃ y, f n (Fin.last (n+1)) y = x)
    (n : ℕ) (x : M (n+1) ⊗[S] Ω 0) :
    slotD (D (n+1)) 0 x = 0 ↔ ∃ y, J n (e n y) ⊗ₜ[S] u₀ = x := by
  let t := SlotKoszul.emptyEquiv S (M (n+1)) ι
  have tx : t x ⊗ₜ[S] u₀ = x := t.injective (SlotKoszul.empty_apply _)
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hz n (t x)).mp (SlotKoszul.closed (D (n+1)) _ (slotD_apply _)
      _ (by rw [tx, hx]))
    obtain ⟨z,rfl⟩ := (e n).surjective y
    exact ⟨z, by rw [hy, tx]⟩
  · rintro ⟨y,rfl⟩
    have hy := (hz n _).mpr ⟨e n y,rfl⟩
    simp only [slotD_apply, hy, TensorProduct.zero_tmul, Finset.sum_const_zero]

private theorem contraction
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (n q : ℕ) (x : M (n+1) ⊗[S] Ω q) :
    (r (n+1)).rTensor _ ((row f (n+1)).rTensor _ x) =
      x - (row f n).rTensor _ ((r n).rTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x w => simp only [LinearMap.rTensor_tmul, contract f r hr hs, TensorProduct.sub_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

private theorem row_mono
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (q : ℕ) : Function.Injective ((row f 0).rTensor (Ω q)) := by
  suffices Function.LeftInverse ((r 0).rTensor _) ((row f 0).rTensor (Ω q)) from this.injective
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul x w => simp only [LinearMap.rTensor_tmul, start f r hr]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem row_square
    (hj : ∀ n i x, f (n+1) (Fin.castSucc i) (f n (Fin.last (n+1)) x) =
      f (n+1) (Fin.last (n+2)) (f n i x))
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (n q : ℕ) (x : M n ⊗[S] Ω q) :
    (row f (n+1)).rTensor _ ((row f n).rTensor _ x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul x w => simp only [LinearMap.rTensor_tmul, row_sq f e hj hd, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]

/-- The last-vertex Poincaré comparison. The coface with last index
is the inclusion of vertical constants. All the others commute with
the vertical differential. -/
public theorem vertex_quasi
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (hj : ∀ n i x, f (n+1) (Fin.castSucc i) (f n (Fin.last (n+1)) x) =
      f (n+1) (Fin.last (n+2)) (f n i x))
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (c : ∀ n i j x, D n i (D n j x) = D n j (D n i x))
    (hc : ∀ n (i : Fin (n+1)) j x, D (n+1) j (f n i.castSucc x) = f n i.castSucc (D n j x))
    (hz : ∀ n x, (∀ i, D (n+1) i x = 0) ↔ ∃ y, f n (Fin.last (n+1)) y = x)
    (hm : ∀ n x, r n (J n x) = x)
    (hp : ∀ n i, ∃ I : M (n+1) →ₗ[S] M (n+1), (∀ x, D (n+1) i (I x) = x) ∧
      ∀ j, i ≠ j → ∀ x, D (n+1) j (I x) = I (D (n+1) j x))
    (a : column (D 0) (c 0) ⟶ Y) (ha : QuasiIso a) (g : K ⟶ Y)
    (hg : ∀ n x, g.f n x =
      staircase (fun k => column (D k) (c k)) (fun k q => (r k).rTensor (Ω q)) a n n 0
        (Nat.zero_add n) (e n x ⊗ₜ[S] u₀)) : QuasiIso g := by
  let C k := column (D k) (c k)
  let H (n q) := (row f n).rTensor (Ω q)
  let h (n q) := (r n).rTensor (Ω q)
  let t (n) := (TensorProduct.mk S (M n) (Ω 0)).flip (u₀)
  let i (n) := (t n).comp (e n).toLinearMap
  let j (n) := (t (n+1)).comp ((J n).comp (e n).toLinearMap)
  refine staircase_quasi C h a H ?_ (row_square f e hj hd) ?_ (row_mono f r hr)
    (fun n => column_positive _ _ (hp n)) ha g i j ?_ ?_ ?_ ?_ hg
  · intro n q x
    dsimp only [C]
    rw [column_d, column_d]
    exact slotD_map _ _ _ (row_comm f D hc n) q x
  · intro n q x hx
    have exactRow (z : M (n+1) ⊗[S] Ω q) (hz : H (n+1) q z = 0) :
        H n q (h n q z) = z := by
      have ht := contraction f r hr hs n q z
      change h (n+1) q (H (n+1) q z) = z - H n q (h n q z) at ht
      rw [hz, map_zero, eq_comm, sub_eq_zero] at ht
      exact ht.symm
    exact exactRow x hx
  · intro n
    have hj' : Function.LeftInverse (r n) (J n) := hm n
    have ht : Function.LeftInverse (SlotKoszul.emptyEquiv S (M (n+1)) ι) (t (n+1)) :=
      fun _ => SlotKoszul.empty_apply _
    exact ht.injective.comp (hj'.injective.comp (e n).injective)
  · intro n x
    dsimp only [C]
    rw [column_d]
    exact constants f e D hz n x
  · intro n x
    change (row f (n+1)).rTensor (Ω 0) (J n (e n x) ⊗ₜ[S] u₀) = _
    rw [LinearMap.rTensor_tmul, row_last f e hj hd]
    exact TensorProduct.smul_tmul' _ _ _
  · intro n x hx
    change (row f n).rTensor (Ω 0) (e n x ⊗ₜ[S] u₀) = _
    rw [LinearMap.rTensor_tmul, row_diff f e hd, hx, map_zero, smul_zero, zero_add]
    rfl

end Masullo.ADIV.PrimeComparison.Poincare
