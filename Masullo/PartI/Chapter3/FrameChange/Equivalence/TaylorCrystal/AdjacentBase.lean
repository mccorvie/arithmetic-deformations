module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ClearAdjacent

/-! Complete I.3.5.7. The source Jackson operator descends to the common quotient. -/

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
variable {F : ZFrame d R} (X : QObj F)

private theorem clear_relation {T U V W : Type} [CommRing T]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module T W]
    (f : U →+ W) (g : V →+ W) (D : U →+ U) (E : V →+ V)
    {x : U} {y : V} (h : f x = g y) {n : ℕ} (hn : IsUnit (n : T))
    {v : U} {w : V} (hx : n • x = v) (hy : n • y = w)
    (he : f v = g w → f (D v) = g (E w)) :
    f (D x) = g (E y) := by
  apply hn.smul_left_cancel.mp
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul,
    ← map_nsmul,← map_nsmul,hx,hy]
  apply he
  rw [← hx,← hy,map_nsmul,map_nsmul,h]

local notation "r(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precNext R m))
local notation "w(" R "," m "," M ")" => LinearMap.rTensor M (AlgHom.toLinearMap (precWiden R m))

private theorem equal_test (m : ℕ) (v z : X.M) :
    r(R,m,X.M) (precOf (m+1) v) = w(R,m,X.M) (precOf m z) ↔ precOf m v = precOf m z := by
  rw [precOf,precOf,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_one,map_one]
  exact (X.localized_tmul_eq_iff m _ (Nat.factorial_ne_zero _) v z).trans
    (X.precOf_eq_iff m v z).symm

theorem adjacent_base (m : ℕ) (i : Fin d)
    (x : precTensor R (m+1) X.M) (y : precTensor R m X.M)
    (h : r(R,m,X.M) x = w(R,m,X.M) y) :
    r(R,m,X.M) ((precBaseChange F (m+1) X).D i x) =
    w(R,m,X.M) ((precBaseChange F m X).D i y) := by
  obtain ⟨n,hn,v,z,hx,hy⟩ := clear_two X m x y
  refine clear_relation (r(R,m,X.M)).toAddMonoidHom (w(R,m,X.M)).toAddMonoidHom
    ((precBaseChange F (m+1) X).D i) ((precBaseChange F m X).D i) h hn hx hy ?_
  intro hv
  have hz := (equal_test X m v z).mp hv
  have he := congrArg ((precBaseChange F m X).D i) hz
  rw [precBaseChange_precOf,precBaseChange_precOf] at he
  exact (congrArg (r(R,m,X.M)) (X.precBaseChange_precOf (m+1) i v)).trans
    (((equal_test X m _ _).mpr he).trans
      (congrArg (w(R,m,X.M)) (X.precBaseChange_precOf m i z)).symm)

end Masullo.ADII.Scholze.TaylorCrystal
