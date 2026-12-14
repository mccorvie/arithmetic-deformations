module

public import Masullo.GeneralBases.Sec6_SlotModel

/-! The fundamental theorem of calculus on a line with crystal coefficients.
It suffices to check the chain identity on horizontal forms and their
differentials, by the divided-power product rule. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

variable {F : Crystal S} (M : Model F) {X Z : Cris S} {n r : ℕ}
local notation:max "V" X:arg k:arg => (F.value X ⊗[Cris.B X] Cris.forms X k)

/-- A line at precision sufficient for differentiating and integrating down
to X. The two endpoints are zero and s. -/
public structure Path (X : Cris S) (n : ℕ) where
  bound : Bound X n
  C : Line X (2*n+1+1)
  s : X.B
  mem : s ∈ X.B.ideal

namespace Path
variable (P : Path X n)

@[expose] public def ev (b : Bool) : P.C.Y ⟶ X :=
  (P.C.lift (𝟙 X) (P.bound.mono (by omega)) (if b then P.s else 0)
    (by split; exact P.mem; exact Ideal.zero_mem _)).choose

public theorem ev_incl (b : Bool) : P.C.incl ≫ P.ev b = 𝟙 X :=
  (P.C.lift (𝟙 X) (P.bound.mono (by omega)) (if b then P.s else 0)
    (by split; exact P.mem; exact Ideal.zero_mem _)).choose_spec.1.1

public theorem ev_t (b : Bool) : (P.ev b).hom P.C.t = if b then P.s else 0 :=
  (P.C.lift (𝟙 X) (P.bound.mono (by omega)) (if b then P.s else 0)
    (by split; exact P.mem; exact Ideal.zero_mem _)).choose_spec.1.2

variable (F) in
@[expose] public def H (k : ℕ) : V P.C.Y (k+1) →+ V X k :=
  (P.C.interior F P.bound P.s P.mem k).choose

private theorem H_row (j k : ℕ) (x : V X (k+1)) :
    P.H F k (M.row P.C j (k+1) x) = 0 := by
  suffices (P.H F k).comp (M.row P.C j (k+1)) = 0 from DFunLike.congr_fun this x
  apply word_ext F X (k+1)
  intro m w
  rw [AddMonoidHom.comp_apply, M.row_word]
  exact (P.C.interior F P.bound P.s P.mem k).choose_spec.1 _ w

private theorem H_vertical (j k : ℕ) (m : F.value X) (w : Fin k → X.B) :
    P.H F k (word F P.C.Y (P.C.coeffPow F j m) (Fin.cons P.C.t (P.C.incl.hom ∘ w))) =
      word F X (X.B.dividedPowers.dpow (j+1) P.s • m) w :=
  (P.C.interior F P.bound P.s P.mem k).choose_spec.2 j m w

private theorem eval_row (b : Bool) (j k : ℕ) (x : V X k) :
    M.pull (P.ev b) k (M.row P.C j k x) =
      X.B.dividedPowers.dpow j (if b then P.s else 0) • x := by
  change M.pull _ _ (P.C.Y.B.dividedPowers.dpow j P.C.t • M.pull P.C.incl k x) = _
  rw [M.pull_smul, M.pull_comp, P.ev_incl, M.pull_id]
  have he : (P.ev b).hom (P.C.Y.B.dividedPowers.dpow j P.C.t) =
      X.B.dividedPowers.dpow j (if b then P.s else 0) :=
    ((P.ev b).pd.map_dpow P.C.mem).trans (congrArg _ (P.ev_t b))
  rw [he]

private theorem fundamental (j k : ℕ) (x : V X k) :
    P.H F k (diff F P.C.Y k (M.row P.C j k x)) =
      M.pull (P.ev true) k (M.row P.C j k x) - M.pull (P.ev false) k (M.row P.C j k x) := by
  cases j with
  | zero =>
    rw [M.row_zero, ← M.pull_diff, ← M.row_zero, H_row, M.pull_comp, M.pull_comp,
      P.ev_incl, P.ev_incl, sub_self]
  | succ j =>
    rw [eval_row, eval_row, ite_eq_right (by decide : ¬false = true), ite_eq_left rfl,
      X.B.dividedPowers.dpow_eval_zero (Nat.succ_ne_zero _), zero_smul, sub_zero]
    suffices (P.H F k).comp ((diff F P.C.Y k).comp (M.row P.C (j+1) k)) =
        DistribSMul.toAddMonoidHom (V X k) (X.B.dividedPowers.dpow (j+1) P.s) from
      DFunLike.congr_fun this x
    apply word_ext F X k
    intro m w
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, M.row_diff, map_add,
      H_row, H_vertical, zero_add]
    exact (TensorProduct.smul_tmul' ..).symm

/-- The primitive of the derivative gives the difference of endpoint values. -/
public theorem zero (x : V P.C.Y 0) :
    P.H F 0 (diff F P.C.Y 0 x) =
      M.pull (P.ev true) 0 x - M.pull (P.ev false) 0 x := by
  suffices (P.H F 0).comp (diff F P.C.Y 0) = M.pull (P.ev true) 0 - M.pull (P.ev false) 0 from
    DFunLike.congr_fun this x
  apply Line.ext_zero P.C F
  intro j m w
  rw [← M.row_word]
  exact P.fundamental M _ _ _

/-- The chain homotopy identity for positive degrees. -/
public theorem succ (k : ℕ) (x : V P.C.Y (k+1)) :
    P.H F (k+1) (diff F P.C.Y (k+1) x) + diff F X k (P.H F k x) =
      M.pull (P.ev true) (k+1) x - M.pull (P.ev false) (k+1) x := by
  let L := (P.H F (k+1)).comp (diff F P.C.Y (k+1)) + (diff F X k).comp (P.H F k)
  let R := M.pull (P.ev true) (k+1) - M.pull (P.ev false) (k+1)
  have h (j : ℕ) (u : V X (k+1)) : L (M.row P.C j (k+1) u) = R (M.row P.C j (k+1) u) := by
    dsimp only [L, R, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply]
    rw [H_row, map_zero, add_zero, fundamental]
  have hd (j : ℕ) (u : V X k) :
      L (diff F P.C.Y k (M.row P.C j k u)) = R (diff F P.C.Y k (M.row P.C j k u)) := by
    dsimp only [L, R, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply]
    rw [diff_sq, map_zero, zero_add, fundamental, map_sub, M.pull_diff, M.pull_diff]
  suffices L = R from DFunLike.congr_fun this x
  apply Line.ext_succ P.C F k
  · intro j m w; rw [← M.row_word]; exact h _ _
  · intro j m w
    have e := hd (j+1) (word F X m w)
    rw [M.row_diff, map_add, map_add, h] at e
    exact add_left_cancel e

variable {P} {Q : Path Z r}

/-- The unique map of lines preserving the extra coordinate. -/
public theorem induced (P : Path X n) (Q : Path Z r) (f : X ⟶ Z) (h : r ≤ n) :
    ∃! u : P.C.Y ⟶ Q.C.Y, P.C.incl ≫ u = f ≫ Q.C.incl ∧ u.hom P.C.t = Q.C.t :=
  P.C.lift _ (Q.C.bound.mono (by omega)) _ Q.C.mem

private theorem map_row {f : X ⟶ Z} {u : P.C.Y ⟶ Q.C.Y}
    (hi : P.C.incl ≫ u = f ≫ Q.C.incl) (ht : u.hom P.C.t = Q.C.t)
    (j k : ℕ) (x : V X k) :
    M.pull u k (M.row P.C j k x) = M.row Q.C j k (M.pull f k x) := by
  change M.pull u k (P.C.Y.B.dividedPowers.dpow j P.C.t • M.pull P.C.incl k x) =
    Q.C.Y.B.dividedPowers.dpow j Q.C.t • M.pull Q.C.incl k (M.pull f k x)
  have e : u.hom (P.C.Y.B.dividedPowers.dpow j P.C.t) = Q.C.Y.B.dividedPowers.dpow j Q.C.t :=
    (u.pd.map_dpow P.C.mem).trans (congrArg _ ht)
  rw [M.pull_smul, e, M.pull_comp, M.pull_comp, hi]

/-- Integration commutes with restriction preserving the endpoint and the variable. -/
public theorem natural {f : X ⟶ Z} {u : P.C.Y ⟶ Q.C.Y}
    (hi : P.C.incl ≫ u = f ≫ Q.C.incl) (ht : u.hom P.C.t = Q.C.t)
    (hs : f.hom P.s = Q.s) (k : ℕ) (x : V P.C.Y (k+1)) :
    M.pull f k (P.H F k x) = Q.H F k (M.pull u (k+1) x) := by
  let L := (M.pull f k).comp (P.H F k)
  let R := (Q.H F k).comp (M.pull u (k+1))
  have h (j : ℕ) (a : V X (k+1)) : L (M.row P.C j (k+1) a) = R (M.row P.C j (k+1) a) := by
    dsimp only [L,R,AddMonoidHom.comp_apply]
    rw [map_row M hi ht, H_row, H_row, map_zero]
  have hd (j : ℕ) (a : V X k) :
      L (diff F P.C.Y k (M.row P.C j k a)) = R (diff F P.C.Y k (M.row P.C j k a)) := by
    dsimp only [L,R,AddMonoidHom.comp_apply]
    rw [M.pull_diff, map_row M hi ht, fundamental, fundamental, map_sub, eval_row,
      eval_row, eval_row, eval_row, M.pull_smul, M.pull_smul]
    have e (b : Bool) : f.hom (X.B.dividedPowers.dpow j (if b then P.s else 0)) =
        Z.B.dividedPowers.dpow j (if b then Q.s else 0) := by
      split
      · exact (f.pd.map_dpow P.mem).trans (congrArg _ hs)
      · exact (f.pd.map_dpow (Ideal.zero_mem _)).trans (congrArg _ f.hom.map_zero)
    rw [e,e]
  suffices L = R from DFunLike.congr_fun this x
  apply Line.ext_succ P.C F k
  · intro j m w; rw [← M.row_word]; exact h _ _
  · intro j m w
    have e := hd (j+1) (word F X m w)
    rw [M.row_diff, map_add, map_add, h] at e
    exact add_left_cancel e

end Path
end Masullo.Slot
