module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.SimplexChains
public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightedPairing

/-! The face identities for the Alexander–Whitney diagonal. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial


variable {i j n : ℕ}

/-- The first i+1 vertices of the standard n-simplex. -/
@[expose] def front (h : i + j = n) : ⦋i⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => h⟩

/-- The last j+1 vertices of the standard n-simplex. -/
@[expose] def back (h : i + j = n) : ⦋j⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun k => ⟨i + k.val, by omega⟩, fun a b hab => by
    exact Nat.add_le_add_left hab i⟩


theorem front_left (h : i + j = n) (k : Fin (i+1)) :
    front h ≫ δ (⟨k.val, by omega⟩ : Fin (n + 2)) =
      δ k.castSucc ≫ front (show i+1+j=n+1 by omega) := by
  ext (x : Fin (i+1)) : 3
  apply Fin.ext
  change ((⟨k.val, by omega⟩ : Fin (n+2)).succAbove (⟨x.val, by omega⟩ : Fin (n+1))).val = (k.castSucc.succAbove x).val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem back_left (h : i + j = n) (k : Fin (i+1)) :
    back h ≫ δ (⟨k.val, by omega⟩ : Fin (n + 2)) =
      back (show i+1+j=n+1 by omega) := by
  ext (x : Fin (j+1)) : 3
  apply Fin.ext
  change ((⟨k.val, by omega⟩ : Fin (n+2)).succAbove (⟨i+x.val, by omega⟩ : Fin (n+1))).val = i+1+x.val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem front_right (h : i + j = n) (k : Fin (j+1)) :
    front h ≫ δ (⟨i+1+k.val, by omega⟩ : Fin (n + 2)) =
      front (show i+(j+1)=n+1 by omega) := by
  ext (x : Fin (i+1)) : 3
  apply Fin.ext
  change ((⟨i+1+k.val, by omega⟩ : Fin (n+2)).succAbove (⟨x.val, by omega⟩ : Fin (n+1))).val = x.val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  omega

theorem back_right (h : i + j = n) (k : Fin (j+1)) :
    back h ≫ δ (⟨i+1+k.val, by omega⟩ : Fin (n + 2)) =
      δ k.succ ≫ back (show i+(j+1)=n+1 by omega) := by
  ext (x : Fin (j+1)) : 3
  apply Fin.ext
  change ((⟨i+1+k.val, by omega⟩ : Fin (n+2)).succAbove (⟨i+x.val, by omega⟩ : Fin (n+1))).val = i+(k.succ.succAbove x).val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem last_front (h : i + j = n) :
    δ (Fin.last (i+1)) ≫ front (show i+1+j=n+1 by omega) =
      front (show i+(j+1)=n+1 by omega) := by
  ext (x : Fin (i+1)) : 3
  apply Fin.ext
  change ((Fin.last (i+1)).succAbove x).val = x.val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *
  omega

theorem first_back (h : i + j = n) :
    δ 0 ≫ back (show i+(j+1)=n+1 by omega) =
      back (show i+1+j=n+1 by omega) := by
  ext (x : Fin (j+1)) : 3
  apply Fin.ext
  change i+ ((0 : Fin (j+2)).succAbove x).val = i+1+x.val
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at * <;> omega

end Masullo.ADI.Scholze.Construction.AW
