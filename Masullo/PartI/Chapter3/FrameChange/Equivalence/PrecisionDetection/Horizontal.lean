module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Composition

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 28, 32, and Complete I.3.5.6.1, pp. 110, 115.
An integral linear comparison between the composite and direct changes of frame
is horizontal as soon as its open restrictions are the specified comparisons. -/

public section
noncomputable section

namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))

variable {R : Type} [CommRing R] {d : ℕ}

namespace CanonicalFrameChange

open QObj

variable {d' d'' : ℕ} {F : ZFrame d R} {G : ZFrame d' R} {H : ZFrame d'' R}

section Leibniz

variable {B U V W : Type} [CommRing B] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module B U] [Module B V] [Module B W]

/-- Compare the two Leibniz rules on a scalar multiple to extract the
chain rule for the action of scalars. This works also for empty frames. -/
private theorem scalar_chain (e : U ≃ₗ[B] V) (D : U →+ U) (E : Fin d → V →+ V)
    (b : Fin d → B) (a t : B) (s : Fin d → B)
    (he : ∀ u, e (D u) = ∑ i, b i • E i (e u))
    (hD : ∀ u, D (a • u) = t • u + a • D u)
    (hE : ∀ i v, E i (a • v) = s i • v + a • E i v)
    (v : V) : t • v = ∑ i, b i • (s i • v) := by
  obtain ⟨u, rfl⟩ := e.surjective v
  have h := he (a • u)
  rw [hD, map_add, map_smul, map_smul, he, map_smul] at h
  simp only [hE, smul_add, Finset.sum_add_distrib, Finset.smul_sum] at h
  have hx : ∑ i, a • (b i • E i (e u)) = ∑ i, b i • (a • E i (e u)) :=
    Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hx] at h
  exact add_right_cancel h

private theorem chain_sum (e : V ≃ₗ[B] W) (b : Fin d' → B) (a : Fin d' → Fin d → B)
    (t : Fin d → B) (y : Fin d' → V) (z : Fin d → W)
    (he : ∀ i, e (y i) = ∑ j, a i j • z j)
    (hc : ∀ j (v : V), t j • v = ∑ i, b i • (a i j • v)) :
    e (∑ i, b i • y i) = ∑ j, t j • z j := by
  simp only [map_sum, map_smul, he, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨v, hv⟩ := e.surjective (z j)
  have h := congrArg e (hc j v)
  simp only [map_sum, map_smul, hv] at h
  exact h.symm

end Leibniz

section Logarithms

private theorem log_leibniz (X : QObj F) (m : ℕ) (i : Fin d) (a : Bm(R, m))
    (v : precTensor R m X.M) :
    logOp F m i ((precBaseChange F m X).D i) (a • v) =
      precPartial F m i a • v + a • logOp F m i ((precBaseChange F m X).D i) v := by
  obtain ⟨N, hN⟩ := logOp_connection F m (precBaseChange F m X)
  rw [← hN]
  exact N.leibniz i a v

private theorem precPartial_chain_smul (Q : CanonicalFrameChange G H) (Y : QObj G)
    (m : ℕ) (j : Fin d'') (a : Bm(R, m)) (v : precTensor R m Y.M) :
    precPartial H m j a • v =
      ∑ i, precPartial H m j (precMap R m (G.lift.t i)) • (precPartial G m i a • v) :=
  scalar_chain (Q.precIso m Y)
    (logOp H m j ((precBaseChange H m (Q.equiv.functor.obj Y)).D j))
    (fun i => logOp G m i ((precBaseChange G m Y).D i))
    (fun i => precPartial H m j (precMap R m (G.lift.t i))) a
    (precPartial H m j a) (fun i => precPartial G m i a)
    (Q.isLog.1 m Y j) (log_leibniz _ m j a) (fun i => log_leibniz _ m i a) v

end Logarithms

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. On the open rings the composite comparison
satisfies the logarithmic chain rule for the direct change of frame. -/
theorem comp_log (m : ℕ) (X : QObj F) (j : Fin d'')
    (w : precTensor R m (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    P.precIso m X (Q.precIso m (P.equiv.functor.obj X)
        (logOp H m j ((precBaseChange H m
          (Q.equiv.functor.obj (P.equiv.functor.obj X))).D j) w)) =
      ∑ i, precPartial H m j (precMap R m (F.lift.t i)) •
        logOp F m i ((precBaseChange F m X).D i)
          (P.precIso m X (Q.precIso m (P.equiv.functor.obj X) w)) := by
  rw [Q.isLog.1]
  exact chain_sum (P.precIso m X)
    (fun k => precPartial H m j (precMap R m (G.lift.t k)))
    (fun k i => precPartial G m k (precMap R m (F.lift.t i)))
    (fun i => precPartial H m j (precMap R m (F.lift.t i)))
    (fun k => logOp G m k ((precBaseChange G m (P.equiv.functor.obj X)).D k)
      (Q.precIso m (P.equiv.functor.obj X) w))
    (fun i => logOp F m i ((precBaseChange F m X).D i)
      (P.precIso m X (Q.precIso m (P.equiv.functor.obj X) w)))
    (fun k => P.isLog.1 m X k _) (fun i => precPartial_chain_smul Q _ m j _)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. An integral linear map giving the specified
comparison on open generators commutes with every Jackson operator. -/
theorem comp_horizontal (X : QObj F)
    (u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu : ∀ m v, T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    (j : Fin d'') (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    u ((Q.equiv.functor.obj (P.equiv.functor.obj X)).conn.D j v) =
      (T.equiv.functor.obj X).conn.D j (u v) := by
  refine horizontal_of_prec_log u (fun m i w => ?_) j v
  apply (T.precIso m X).injective
  rw [comp_precIso P Q T X u hu, T.isLog.1, comp_log P Q, comp_precIso P Q T X u hu]

end CanonicalFrameChange

end Masullo.ADII.Scholze
