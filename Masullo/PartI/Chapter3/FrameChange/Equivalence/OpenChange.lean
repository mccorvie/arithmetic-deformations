module

public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm
import Mathlib.RingTheory.Derivation.Lie

/-! Complete, proof of Theorem I.3.5.6.1, pp. 114–115.
Change on the open part of the arithmetic gluing diagram at every
precision. These operators exist before making any choices of integral
lattices at the remaining primes. -/

noncomputable section
namespace Masullo.ADII.Scholze

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {d e k : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (G : ZFrame e R)
  (H : ZFrame k R) (m : ℕ)

private theorem eval_direction {B : Type} [CommRing B] [alg : Algebra ℤ B] (a : Fin d → B)
    (D : Fin d → Derivation ℤ B B) (b : B) :
    (∑ i, a i • D i) b = ∑ i, a i * D i b := by
  have halg : alg = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst alg
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- The ordinary chain rule for an arbitrary derivation killing h. -/
public theorem prec_direction_chain (δ : Derivation ℤ Bm(R, m) Bm(R, m))
    (hδ : δ (precH R m) = 0) (a : Bm(R, m)) :
    δ a = ∑ i, δ (precMap R m (F.lift.t i)) * precPartial F m i a := by
  let v := fun i => δ (precMap R m (F.lift.t i))
  refine Eq.trans ?_ (eval_direction v (precPartial F m) a)
  apply DFunLike.congr_fun
  apply (exists_precDirection F m v).unique ⟨hδ, fun _ => rfl⟩
  constructor
  · rw [eval_direction]
    exact Finset.sum_eq_zero fun i _ => by rw [(precPartial_spec F m i).1, mul_zero]
  · intro j
    rw [eval_direction]
    simp only [(fun i => (precPartial_spec F m i).2 j), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem bracket {B : Type} [CommRing B] [alg : Algebra ℤ B] (D E : Derivation ℤ B B) :
    ∃ U : Derivation ℤ B B, ∀ a, U a = D (E a) - E (D a) := by
  have halg : alg = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst alg
  exact ⟨⁅D, E⁆, fun _ => rfl⟩

private theorem commuting (i j : Fin d) (a : Bm(R, m)) :
    precPartial F m i (precPartial F m j a) = precPartial F m j (precPartial F m i a) := by
  obtain ⟨D, hD⟩ := bracket (precPartial F m i) (precPartial F m j)
  have hh : D (precH R m) = 0 := by
    simp only [hD, (precPartial_spec F m i).1,
      (precPartial_spec F m j).1, map_zero, sub_self]
  apply sub_eq_zero.mp
  rw [← hD, prec_direction_chain F m D hh]
  apply Finset.sum_eq_zero
  intro k _
  rw [hD, (precPartial_spec F m j).2, (precPartial_spec F m i).2]
  simp only [apply_ite, Derivation.map_one_eq_zero, map_zero, ite_self, sub_self, zero_mul]

section
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

private def combine (a : Fin d → B) (D : Fin d → M →+ M) : M →+ M where
  toFun v := ∑ i, a i • D i v
  map_zero' := by simp only [map_zero, smul_zero, Finset.sum_const_zero]
  map_add' v w := by simp only [map_add, smul_add, Finset.sum_add_distrib]

private theorem combine_apply (a : Fin d → B) (D : Fin d → M →+ M) (v : M) :
    combine a D v = ∑ i, a i • D i v := rfl

private theorem combine_rule (a : Fin d → B) (D : Fin d → M →+ M)
    (δ : Fin d → B → B) (h : ∀ i f v, D i (f • v) = δ i f • v + f • D i v)
    (f : B) (v : M) :
    combine a D (f • v) = (∑ i, a i * δ i f) • v + f • combine a D v := by
  simp only [combine_apply, h, smul_add, Finset.sum_add_distrib, Finset.sum_smul,
    Finset.smul_sum, mul_smul, smul_comm f]

private theorem combine_comm (a b : Fin d → B) (D : Fin d → M →+ M)
    (hc : ∀ i j v, D i (D j v) = D j (D i v)) (c : Fin d → B)
    (ha : ∀ i v, combine a D (b i • v) = c i • v + b i • combine a D v)
    (hb : ∀ i v, combine b D (a i • v) = c i • v + a i • combine b D v)
    (x : M) : combine a D (combine b D x) = combine b D (combine a D x) := by
  rw [combine_apply b D x, combine_apply a D x, map_sum, map_sum]
  simp only [ha, hb, Finset.sum_add_distrib]
  congr 1
  simp only [combine_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc, smul_comm]

end

namespace PrecConnection
variable {m} {F} {M : Type} [AddCommGroup M] [Module Bm(R, m) M]

private def coeff (F : ZFrame d R) (G : ZFrame e R) (m : ℕ) (j : Fin e) (i : Fin d) :=
  precPartial G m j (precMap R m (F.lift.t i))

private theorem rule (N : PrecConnection F m M) (j : Fin e) (f : Bm(R, m)) (v : M) :
    combine (coeff F G m j) N.N (f • v) =
      precPartial G m j f • v + f • combine (coeff F G m j) N.N v := by
  rw [combine_rule _ _ (fun i => precPartial F m i) N.leibniz,
    prec_direction_chain F m _ (precPartial_spec G m j).1]
  rfl

/-- Re-express a flat connection in the new frame by the Jacobian. -/
public def changeFrame (N : PrecConnection F m M) : PrecConnection G m M where
  N j := combine (coeff F G m j) N.N
  leibniz := rule G N
  comm i j x := combine_comm _ _ _ N.comm
    (fun k => precPartial G m i (coeff F G m j k))
    (fun k v => rule G N i _ v) (fun k v => by
      rw [rule, coeff, coeff, commuting]) x

/-- The ordinary connection in the new frame, on sections. -/
public theorem changeFrame_apply (N : PrecConnection F m M) (j : Fin e) (x : M) :
    (changeFrame G N).N j x = ∑ i, precPartial G m j (precMap R m (F.lift.t i)) • N.N i x := by rfl

end PrecConnection

namespace PrecQConnection

variable {F m} {M N : Type} [AddCommGroup M] [Module Bm(R, m) M]
  [AddCommGroup N] [Module Bm(R, m) N]

/-- Logarithm in the first frame, Jacobian change of parameters, and
exponential in the second frame. -/
public def changeFrame (C : PrecQConnection F m M) : PrecQConnection G m M :=
  (expOp_qConnection G m
    (PrecConnection.changeFrame G (logOp_connection F m C).choose)).choose

/-- Paper: Complete Theorem I.3.5.6.1, p. 114. The transported Jackson
operators have precisely the prescribed finite logarithms. -/
public theorem changeFrame_log (C : PrecQConnection F m M) (j : Fin e) (x : M) :
    logOp G m j ((changeFrame G C).D j) x =
      ∑ i, precPartial G m j (precMap R m (F.lift.t i)) • logOp F m i (C.D i) x := by
  let L := (logOp_connection F m C).choose
  have h := (expOp_qConnection G m (PrecConnection.changeFrame G L)).choose_spec j
  rw [changeFrame, h, logOp_expOp, PrecConnection.changeFrame_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [show L.N i = _ from
    (logOp_connection F m C).choose_spec i]

private theorem log_ext {C D : PrecQConnection F m M}
    (he : ∀ i x, logOp F m i (C.D i) x = logOp F m i (D.D i) x) : C = D := by
  have h : C.D = D.D := funext fun i => by
    rw [← expOp_logOp F m C i, ← expOp_logOp F m D i, AddMonoidHom.ext (he i)]
  cases C
  cases D
  cases h
  rfl

/-- Identity on the whole space of Jackson connections. -/
public theorem changeFrame_self (C : PrecQConnection F m M) : changeFrame F C = C := by
  apply log_ext
  intro i x
  rw [changeFrame_log]
  simp only [(precPartial_spec F m i).2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The composite change equals the direct change, with no intermediate
choice of basis or integral model. -/
public theorem changeFrame_comp (C : PrecQConnection F m M) :
    changeFrame H (changeFrame G C) = changeFrame H C := by
  apply log_ext
  intro j x
  rw [changeFrame_log, changeFrame_log]
  simp only [changeFrame_log, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← prec_direction_chain G m _ (precPartial_spec H m j).1]

/-- Paper: Complete Theorem I.3.5.6.1, p. 114. At each localized precision
the opposite change of frame is a two-sided inverse on all modules. -/
public def frameEquiv (F : ZFrame d R) (G : ZFrame e R) (m : ℕ) (M : Type)
    [AddCommGroup M] [Module Bm(R, m) M] : PrecQConnection F m M ≃ PrecQConnection G m M where
  toFun := changeFrame G
  invFun := changeFrame F
  left_inv C := (changeFrame_comp G F C).trans (changeFrame_self C)
  right_inv C := (changeFrame_comp F G C).trans (changeFrame_self C)

private theorem horizontal (C : PrecQConnection F m M) (D : PrecQConnection F m N)
    (f : M →ₗ[Bm(R, m)] N) (hf : ∀ i x, f (C.D i x) = D.D i (f x)) (j : Fin e) :
    ∀ x, f ((changeFrame G C).D j x) = (changeFrame G D).D j (f x) := by
  apply (logOp_horizontal_iff G m _ _ f j).mpr
  intro x
  rw [changeFrame_log, changeFrame_log, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (logOp_horizontal_iff F m C D f i).mp (hf i)]

/-- The linear map on the underlying modules is horizontal in either frame
exactly when it is horizontal in the other. -/
public theorem changeFrame_horizontal_iff (C : PrecQConnection F m M)
    (D : PrecQConnection F m N) (f : M →ₗ[Bm(R, m)] N) :
    (∀ j x, f ((changeFrame G C).D j x) = (changeFrame G D).D j (f x)) ↔
      ∀ i x, f (C.D i x) = D.D i (f x) := by
  refine ⟨fun h => ?_, horizontal G C D f⟩
  have h' := horizontal F _ _ f h
  rwa [changeFrame_comp, changeFrame_comp, changeFrame_self, changeFrame_self] at h'


/-- Tensor compatibility of the open change. The tensor operator
of the transported pair agrees on the nose with transport of the tensor. -/
public theorem changeFrame_tensor (C : PrecQConnection F m M) (D : PrecQConnection F m N)
    (T : PrecQConnection F m (M ⊗[Bm(R, m)] N))
    (hT : ∀ i v w, T.D i (v ⊗ₜ w) = C.D i v ⊗ₜ w + v ⊗ₜ D.D i w +
      (precH R m * precMap R m (F.lift.t i)) • (C.D i v ⊗ₜ D.D i w))
    (j : Fin e) (v : M) (w : N) :
    (changeFrame G T).D j (v ⊗ₜ w) =
      (changeFrame G C).D j v ⊗ₜ w + v ⊗ₜ (changeFrame G D).D j w +
      (precH R m * precMap R m (G.lift.t j)) •
        ((changeFrame G C).D j v ⊗ₜ (changeFrame G D).D j w) := by
  obtain ⟨U, hU⟩ := (exists_precTensor G m (changeFrame G C) (changeFrame G D)).exists
  suffices ht : changeFrame G T = U by rw [ht, hU]
  apply log_ext
  intro k x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [logOp_tensor G m _ _ k _ (hU k), changeFrame_log, changeFrame_log, changeFrame_log]
    simp only [fun i => logOp_tensor F m C D i _ (hT i), smul_add,
      Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy]


/-- The scalar connection is carried to the scalar connection. -/
public theorem changeFrame_unit (C : PrecQConnection F m Bm(R, m))
    (D : PrecQConnection G m Bm(R, m))
    (hC : ∀ i, C.D i = precJackson F m i) (hD : ∀ j, D.D j = precJackson G m j) :
    changeFrame G C = D := by
  apply log_ext
  intro j x
  rw [changeFrame_log, hD, logOp_unit]
  simp only [hC, logOp_unit, smul_eq_mul]
  exact (prec_direction_chain F m _ (precPartial_spec G m j).1 x).symm

/-- A Jackson operator cannot vanish on a nontrivial module. -/
public theorem operator_ne_zero [Nontrivial M] (C : PrecQConnection F m M) (i : Fin d) :
    C.D i ≠ 0 := by
  intro h
  obtain ⟨L, hL⟩ := logOp_connection F m C
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hz : L.N i = 0 := by
    rw [hL, h, logOp]
    simp only [AddMonoidHom.zero_comp, smul_zero, Finset.sum_const_zero]
  have he := L.leibniz i (precMap R m (F.lift.t i)) x
  rw [hz, (precPartial_spec F m i).2, ite_eq_left rfl, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply, one_smul, smul_zero, add_zero] at he
  exact hx he.symm

private theorem map_add_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    f (x + 1) = f x + 1 := by rw [map_add, map_one]

/-- Paper: Complete Example I.3.5.7.2, p. 113. On the open part at
every precision, translation by one fixes the logarithm. This identity
does not assert that ordinary diagonal evaluation is integral at two. -/
public theorem translated_log {A : Type} [CommRing A] {X Y : ZFrame 1 A}
    (ht : Y.x (MvPolynomial.X 0) = X.x (MvPolynomial.X 0) + 1)
    (n : ℕ) {V : Type} [AddCommGroup V] [Module Bm(A, n) V] (C : PrecQConnection X n V) :
    logOp Y n 0 ((changeFrame Y C).D 0) = logOp X n 0 (C.D 0) := by
  have he : Y.lift.t 0 = X.lift.t 0 + 1 := by
    rw [EtaleFrame.t, EtaleFrame.t, ZFrame.lift_g_X, ZFrame.lift_g_X, ht,
      TensorProduct.tmul_add, Algebra.TensorProduct.one_def.symm, map_add, map_one]
  have hd := (precPartial_spec Y n 0).2 0
  rw [he, map_add_one (precMap A n),
    map_add (precPartial Y n 0) _ 1, Derivation.map_one_eq_zero, add_zero, ite_eq_left rfl] at hd
  apply AddMonoidHom.ext
  intro x
  rw [changeFrame_log, Fin.sum_univ_one, hd, one_smul]

end PrecQConnection
end Masullo.ADII.Scholze
