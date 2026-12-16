module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvertChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NaturalSpecialization

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.IntegralFunctor

/-! Complete I.3.5.7. The induced arrow satisfies the transition equation. -/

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

open CategoryTheory QObj
variable {F : ZFrame d R} {M N : QObj F}
local notation "r(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precNext R m))
local notation "w(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precWiden R m))

theorem arrow_transition (g : M ⟶ N)
    (a : ∀ m, precTensor R m M.M ≃ₗ[Bm(R,m)] precTensor R m M.M)
    (b : ∀ m, precTensor R m N.M ≃ₗ[Bm(R,m)] precTensor R m N.M)
    (ha : ∀ m (v : M.M), r(R,m,M.M) (a (m+1) (precOf (m+1) v)) =
      w(R,m,M.M) (a m (precOf m v)))
    (hb : ∀ m (v : N.M), r(R,m,N.M) (b (m+1) (precOf (m+1) v)) =
      w(R,m,N.M) (b m (precOf m v)))
    (v : M.M) (x : ∀ m, precTensor R m N.M)
    (hx : ∀ m, b m (x m) = precTensorMap m g.f (a m (precOf m v))) (m : ℕ) :
    r(R,m,N.M) (x (m+1)) = w(R,m,N.M) (x m) := by
  refine invert_change (precNext R m) (precWiden R m) (b (m+1)) (b m) (hb m) _ _ ?_
  have ht := congrArg (g.f.baseChange Bt(R,m)) (ha m v)
  exact (congrArg (r(R,m,N.M)) (hx (m+1))).trans
    ((baseChange_natural g.f (precNext R m) _).trans
      (ht.trans ((baseChange_natural g.f (precWiden R m) _).symm.trans
        (congrArg (w(R,m,N.M)) (hx m)).symm)))

end Masullo.ADII.Scholze.TaylorCrystal
