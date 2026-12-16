module

public import Masullo.AppendixA.Relative.Construction.Cut

/-! Cancellation at the shared vertex in the Alexander–Whitney formula. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial

variable {R : Type} [CommRing R]
variable {M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (P : Masullo.ADII.Higher.Weighted.Pairing (simplexChains R) (simplexChains R) M)
variable {i j n : ℕ} {a : SimplexCategory}

private theorem split_sum {T : Type} [AddCommGroup T] (h : i+j=n)
    (x : Fin (n+2) → T) :
    ∑ k, x k =
      (∑ k : Fin (i+1), x ⟨k.val, by omega⟩) +
      ∑ k : Fin (j+1), x ⟨i+1+k.val, by omega⟩ := by
  let e : Fin (i+1+(j+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  rfl

/-- Adjacent cuts differ by two oppositely signed terms, one from
the last front face and one from the first back face. -/
theorem cancel (h : i+j=n) :
    left P (show i+1+j=n+1 by omega) (front (show i+1+j=n+1 by omega))
      (back (show i+1+j=n+1 by omega)) +
      (-1 : ℤ)^i • right P (show i+(j+1)=n+1 by omega)
        (front (show i+(j+1)=n+1 by omega)) (back (show i+(j+1)=n+1 by omega)) =
      ∑ k : Fin (n+2), (-1 : ℤ)^k.val • (M.X (-(n : ℤ))).map (δ k)
        (pair P h (front h) (back h)) := by
  rw [left_succ, right_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ
    (fun k : Fin (j+2) => (-1 : ℤ)^k.val • pair P h (front (show i+(j+1)=n+1 by omega))
      (δ k ≫ back (show i+(j+1)=n+1 by omega))), split_sum h]
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, pow_zero, one_smul,
    smul_add, Finset.smul_sum, map_pair, front_left h, back_left h, front_right h, back_right h,
    first_back h, last_front h]
  rw [pow_succ, mul_neg_one, neg_smul, add_assoc, ← add_assoc (-_)]
  rw [neg_add_cancel, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, ← pow_add, show i+(k.val+1)=i+1+k.val by omega]

theorem left_zero (h : 0+j=n+1) (f : ⦋0⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) :
    left P h f g = 0 := by
  have he := (simplexChains R).isZero_of_isStrictlyLE 0 (-((0:ℕ):ℤ)+1) (by omega)
  unfold left
  rw [he.eq_of_tgt ((simplexChains R).d _ _) 0]
  simp

theorem right_zero (h : i+0=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋0⦌ ⟶ a) :
    right P h f g = 0 := by
  have he := (simplexChains R).isZero_of_isStrictlyLE 0 (-((0:ℕ):ℤ)+1) (by omega)
  unfold right
  rw [he.eq_of_tgt ((simplexChains R).d _ _) 0]
  simp

/-- The contribution of the cut at the vertex k. -/
@[expose] def cut (n : ℕ) (k : Fin (n+1)) : (M.X (-(n : ℤ))).obj ⦋n⦌ :=
  let h : k.val + (n-k.val) = n := by omega
  pair P h (front h) (back h)

/-- Alexander–Whitney diagonal of the identity simplex, with a pairing
on the standard simplex weights allowed in the target. -/
@[expose] def diagonal (n : ℕ) : (M.X (-(n : ℤ))).obj ⦋n⦌ := ∑ k, cut P n k

private def LAt (h : i+j=n+1) : (M.X (-(n : ℤ))).obj ⦋n+1⦌ :=
  left P h (front h) (back h)

private def TAt (h : i+j=n+1) : (M.X (-(n : ℤ))).obj ⦋n+1⦌ :=
  (-1 : ℤ)^i • right P h (front h) (back h)

private theorem Leq (h : i+j=n+1) {k : ℕ} (e : j = k) :
    LAt P h = LAt P (show i+k=n+1 by omega) := by subst k; rfl

private theorem Teq (h : i+j=n+1) {k : ℕ} (e : j = k) :
    TAt P h = TAt P (show i+k=n+1 by omega) := by subst k; rfl

private def L (n : ℕ) (k : Fin (n+2)) : (M.X (-(n : ℤ))).obj ⦋n+1⦌ :=
  let h : k.val + (n+1-k.val) = n+1 := by omega
  LAt P h

private def T (n : ℕ) (k : Fin (n+2)) : (M.X (-(n : ℤ))).obj ⦋n+1⦌ :=
  let h : k.val + (n+1-k.val) = n+1 := by omega
  TAt P h

private theorem cancel_at (n : ℕ) (k : Fin (n+1)) :
    L P n k.succ + T P n k.castSucc =
      ∑ u : Fin (n+2), (-1 : ℤ)^u.val • (M.X (-(n : ℤ))).map (δ u) (cut P n k) := by
  unfold L T cut
  dsimp only [Fin.val_succ, Fin.val_castSucc]
  rw [Leq P _ (show n+1-(k.val+1)=n-k.val by omega),
    Teq P _ (show n+1-k.val=n-k.val+1 by omega)]
  exact cancel P (show k.val + (n-k.val) = n by omega)

theorem d_diagonal (n : ℕ) :
    (M.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))).app ⦋n+1⦌ (diagonal P (n+1)) =
      ∑ k : Fin (n+2), (-1 : ℤ)^k.val • (M.X (-(n : ℤ))).map (δ k) (diagonal P n) := by
  have hL : L P n 0 = 0 := left_zero P (show 0+(n+1-0) = n+1 by omega) _ _
  have hT : T P n (Fin.last (n+1)) = 0 := by
    unfold T
    dsimp only [Fin.val_last]
    rw [Teq P _ (Nat.sub_self (n+1))]
    unfold TAt
    rw [right_zero, smul_zero]
  unfold diagonal
  rw [map_sum]
  change (∑ k : Fin (n+2), (M.d _ _).app ⦋n+1⦌ (cut P (n+1) k)) = _
  have e (k : Fin (n+2)) :
      (M.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))).app ⦋n+1⦌ (cut P (n+1) k) =
        L P n k + T P n k := d_pair P (show k.val+(n+1-k.val)=n+1 by omega) _ _
  simp only [e, Finset.sum_add_distrib, map_sum, Finset.smul_sum]
  rw [Fin.sum_univ_succ (L P n), Fin.sum_univ_castSucc (T P n), hL, hT, zero_add, add_zero,
    ← Finset.sum_add_distrib]
  simp_rw [cancel_at]
  exact Finset.sum_comm

end Masullo.ADI.Scholze.Construction.AW
