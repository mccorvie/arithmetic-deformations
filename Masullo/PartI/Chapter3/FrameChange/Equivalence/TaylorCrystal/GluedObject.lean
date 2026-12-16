module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartConnection
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TransportQN
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ArrowTransition

/-! Complete I.3.5.7. The transported module with its integral quasi-nilpotent connection. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

open QObj
variable {F : ZFrame d R}

namespace Glued
variable (G : ZFrame e R) (X : QObj F)

/-- The open changes chosen simultaneously in every order. -/
def change (m : ℕ) : precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M :=
  (exists_patched X (chartChoice G X)).choose m

theorem patched : Patched X (chartChoice G X) (change G X) :=
  (exists_patched X (chartChoice G X)).choose_spec

/-- The integral connection specified by these changes. -/
def conn : QConnection G X.M :=
  (patched_connection G X (change G X) (patched G X)).exists.choose

theorem operator (m : ℕ) (j : Fin e) (v : X.M) :
    precOf m ((conn G X).D j v) = openOperator G X (change G X) m j (precOf m v) :=
  (patched_connection G X (change G X) (patched G X)).exists.choose_spec m j v

theorem one (j : Fin e) (v : X.M) :
    precOf 1 ((conn G X).D j v) = ((precBaseChange F 1 X).changeFrame G).D j (precOf 1 v) := by
  have hv : change G X 1 (precOf 1 v) = precOf 1 v := (patched G X).2.1 v
  have hd : change G X 1 (precOf 1 ((conn G X).D j v)) = precOf 1 ((conn G X).D j v) :=
    (patched G X).2.1 ((conn G X).D j v)
  exact hd.symm.trans ((congrArg (change G X 1) (operator G X 1 j v)).trans
    ((openOperator_image G X (change G X) 1 j _).trans
      (congrArg (((precBaseChange F 1 X).changeFrame G).D j) hv)))

theorem quasiNilpotent : (conn G X).QuasiNilpotent :=
  quasiNilpotent_of_one X (conn G X) (one G X)

/-- The integral object over the second frame. -/
@[expose] def obj : QObj G := ⟨X.M,X.finite,X.projective,conn G X,quasiNilpotent G X⟩

theorem compatible (m : ℕ) : OpenCompatible X (obj G X) m (change G X m) :=
  fun j => (open_horizontal_iff m X (obj G X) (change G X m).toLinearMap j).mpr
    (lifted_log G X (change G X) (conn G X) (quasiNilpotent G X) (operator G X) m j)

end Glued
end Masullo.ADII.Scholze.TaylorCrystal
