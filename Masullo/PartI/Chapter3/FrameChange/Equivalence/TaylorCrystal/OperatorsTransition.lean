module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AdjacentChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AdjacentBase
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvertChange

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.IntegralOperators

/-! Complete I.3.5.7. Transport of the open operators across the precision tower. -/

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
variable {F : ZFrame d R} (G : ZFrame e R) (X : QObj F)
local notation "r(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precNext R m))
local notation "w(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precWiden R m))

theorem adjacent_operator (m : ℕ) (j : Fin e)
    (x : precTensor R (m+1) X.M) (y : precTensor R m X.M)
    (h : r(R,m,X.M) x = w(R,m,X.M) y) :
    r(R,m,X.M) (((precBaseChange F (m+1) X).changeFrame G).D j x) =
    w(R,m,X.M) (((precBaseChange F m X).changeFrame G).D j y) :=
  adjacent_change G (r(R,m,X.M)).toAddMonoidHom (w(R,m,X.M)).toAddMonoidHom
    (tensor_smul (precNext R m)) (tensor_smul (precWiden R m))
    (precBaseChange F (m+1) X) (precBaseChange F m X) (adjacent_base X m) j x y h

/-- Compatibility on the initial generators implies compatibility of
the transported operators needed for integral lifting. -/
theorem operators_transition
    (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (hb : ∀ m (v : X.M), r(R,m,X.M) (b (m+1) (precOf (m+1) v)) =
      w(R,m,X.M) (b m (precOf m v))) (j : Fin e) (v : X.M) (m : ℕ) :
    r(R,m,X.M) (openOperator G X b (m+1) j (precOf (m+1) v)) =
    w(R,m,X.M) (openOperator G X b m j (precOf m v)) := by
  refine invert_change (precNext R m) (precWiden R m) (b (m+1)) (b m) (hb m) _ _ ?_
  erw [openOperator_image,openOperator_image]
  exact adjacent_operator G X m j _ _ (hb m v)

end Masullo.ADII.Scholze.TaylorCrystal
