module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenComparison
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting

/-! Complete, proof of I.3.5.6.1, pp. 114–115.
After choosing an identification of the underlying integral modules,
the open comparison in each precision is an automorphism. We construct
the new connection when the images of generators are compatible and
admit separate integral representatives at every order. -/

noncomputable section
namespace Masullo.ADII.Scholze.QObj

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))

variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} (G : ZFrame e R) (X : QObj F)
  (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R, m)] precTensor R m X.M)

/-- Jackson operator transported to the open part of the chosen lattice. -/
public def openOperator (m : ℕ) (j : Fin e) : precTensor R m X.M →+ precTensor R m X.M :=
  (b m).symm.toLinearMap.toAddMonoidHom.comp
    ((((precBaseChange F m X).changeFrame G).D j).comp (b m).toLinearMap.toAddMonoidHom)

private theorem open_apply (m : ℕ) (j : Fin e) (x : precTensor R m X.M) :
    b m (openOperator G X b m j x) =
      ((precBaseChange F m X).changeFrame G).D j (b m x) :=
  (b m).apply_symm_apply _

/-- The transported operator agrees with the changed connection in the chosen open coordinates. -/
public theorem openOperator_image (m : ℕ) (j : Fin e) (x : precTensor R m X.M) :
    b m (openOperator G X b m j x) =
      ((precBaseChange F m X).changeFrame G).D j (b m x) :=
  open_apply G X b m j x

private theorem open_comm (m : ℕ) (i j : Fin e) (x : precTensor R m X.M) :
    openOperator G X b m i (openOperator G X b m j x) =
    openOperator G X b m j (openOperator G X b m i x) := by
  apply (b m).injective
  rw [open_apply, open_apply, open_apply, open_apply, PrecQConnection.comm]

private theorem open_leibniz (m : ℕ) (j : Fin e) (a : Bm(R, m)) (x : precTensor R m X.M) :
    openOperator G X b m j (a • x) = precJackson G m j a • x +
      precShift G m j a • openOperator G X b m j x := by
  apply (b m).injective
  rw [open_apply, map_smul (b m), map_add, map_smul (b m), map_smul (b m), open_apply, PrecQConnection.leibniz]

/-- Paper: Complete I.3.5.6.1, pp. 114–115. Compatible open images
with integral representatives at each order uniquely give commuting
integral Jackson operators on the chosen module. -/
public theorem existsUnique_connection
    (hc : ∀ (j : Fin e) (v : X.M) (m : ℕ),
      LinearMap.rTensor X.M (precNext R m).toLinearMap
        (openOperator G X b (m + 1) j (precOf (m + 1) v)) =
      (LinearMap.rTensor X.M (precWiden R m).toLinearMap
        (openOperator G X b m j (precOf m v)) : Bt(R, m) ⊗[Ah(R)] X.M))
    (hi : ∀ (j : Fin e) (v : X.M) (m : ℕ), ∃ w : X.M,
      precOf m w = openOperator G X b m j (precOf m v)) :
    ∃! D : QConnection G X.M, ∀ m j v,
      precOf m (D.D j v) = openOperator G X b m j (precOf m v) := by
  choose f hf using fun j v =>
    (X.existsUnique_precOf (fun m => openOperator G X b m j (precOf m v))
      (hc j v) (hi j v)).exists
  have hadd (j : Fin e) (v w : X.M) : f j (v + w) = f j v + f j w :=
    X.precOf_ext fun m => by rw [hf, precOf_add, precOf_add, hf, hf, map_add]
  let T (j : Fin e) : X.M →+ X.M :=
    { toFun := f j
      map_add' := hadd j
      map_zero' := add_left_cancel ((hadd j 0 0).symm.trans (by rw [zero_add, add_zero])) }
  have ht (m j v) : precOf m (T j v) = openOperator G X b m j (precOf m v) := hf j v m
  have hcomm (i j v) : T i (T j v) = T j (T i v) :=
    X.precOf_ext fun m => by rw [ht, ht, ht, ht, open_comm]
  have hleib (j) (a : Ah(R)) (v : X.M) :
      T j (a • v) = G.lift.partialOp j a • v + G.lift.shift j a • T j v :=
    X.precOf_ext fun m => by
      rw [ht, precOf_smul, open_leibniz, precJackson_precMap, precShift_precMap,
        precOf_add, precOf_smul, precOf_smul, ht]
  refine ⟨⟨T, hcomm, hleib⟩, ht, ?_⟩
  rintro ⟨U, hU, hU'⟩ hu
  have he : U = T := funext fun j => AddMonoidHom.ext fun v =>
    X.precOf_ext fun m => (hu m j v).trans (ht m j v).symm
  subst U
  rfl

/-- Once the connection is quasi-nilpotent, the comparison on generators
gives exactly the full logarithmic comparison required in the statement. -/
public theorem lifted_log (D : QConnection G X.M) (hD : D.QuasiNilpotent)
    (ht : ∀ m j v, precOf m (D.D j v) = openOperator G X b m j (precOf m v))
    (m : ℕ) (j : Fin e) (w : precTensor R m X.M) :
    let Y : QObj G := ⟨X.M, X.finite, X.projective, D, hD⟩
    b m (logOp G m j ((precBaseChange G m Y).D j) w) =
      ∑ i, precPartial G m j (precMap R m (F.lift.t i)) •
        logOp F m i ((precBaseChange F m X).D i) (b m w) := by
  intro Y
  apply (open_horizontal_iff m X Y (b m).toLinearMap j).mp _ w
  intro x
  refine Eq.trans (congrArg (b m) ?_) (open_apply G X b m j x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy]
  | tmul a v =>
    have h₁ : (precBaseChange G m Y).D j (precOf m v) =
        openOperator G X b m j (precOf m v) :=
      (Y.precBaseChange_precOf m j v).trans (ht m j v)
    have he : a ⊗ₜ[Ah(R)] v = a • precOf m v := by
      erw [precOf, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, PrecQConnection.leibniz, open_leibniz, h₁]

end Masullo.ADII.Scholze.QObj
