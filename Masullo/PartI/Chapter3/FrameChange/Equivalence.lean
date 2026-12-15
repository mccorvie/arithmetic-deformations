module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import Masullo.PartI.Chapter3.FrameChange.Equivalence_Imports
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Taylor
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Inverse
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Complete, Part I, Chapter 3.

ADII v1, §9.4, p. 28 (TeX lines 1925–2109). The symmetric monoidal category
`𝒬_x(R)` and Theorem 9.4.1 (Conjecture 7.5 with quasi-nilpotent special fibre).

The tensor product, unit, associator, unitors and symmetry of `𝒬_x(R)` are those of the
underlying `A`-modules; their coherence is inherited from `ModuleCat A` through the
faithful forgetful functor, so only the horizontality of the structure maps is a proof
obligation.

Theorem 9.4.1 is stated after the finite logarithm of Lemma 9.4.2 (`Sec9g`): a canonical
change of frame is required to be, at every finite precision `h^m` with `(m+1)!`
inverted, the change of frame of ordinary integrable connections (chain rule) on the
finite logarithms, compatibly with the change of precision `m + 1 → m` (`Sec9g2`).
Theorem 9.4.1 on the framed category `Site.Frame.Connection` of Theorem 8.3.1 is in
`Sec9i`. -/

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
local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

variable {d : ℕ} {R : Type} [CommRing R]


section Sec9hHelpersTensor

variable {F : ZFrame d R} {M N P M' N' : Type}
  [AddCommGroup M] [Module Ah(R) M] [AddCommGroup N] [Module Ah(R) N]
  [AddCommGroup P] [Module Ah(R) P] [AddCommGroup M'] [Module Ah(R) M']
  [AddCommGroup N'] [Module Ah(R) N']

/-- The tensor product of horizontal maps is horizontal. -/
private theorem sec9h_map_tensorD (CM : QConnection F M) (CN : QConnection F N)
    (CM' : QConnection F M') (CN' : QConnection F N') (f : M →ₗ[Ah(R)] M') (g : N →ₗ[Ah(R)] N')
    (i : Fin d) (hf : ∀ v, f (CM.D i v) = CM'.D i (f v)) (hg : ∀ w, g (CN.D i w) = CN'.D i (g w))
    (x : M ⊗[Ah(R)] N) :
    TensorProduct.map f g (tensorD CM CN i x) = tensorD CM' CN' i (TensorProduct.map f g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tensorD_tmul, map_add, map_add, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, tensorD_tmul, hf, hg]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The symmetry is horizontal. -/
private theorem sec9h_comm_tensorD (CM : QConnection F M) (CN : QConnection F N) (i : Fin d)
    (x : M ⊗[Ah(R)] N) :
    TensorProduct.comm Ah(R) M N (tensorD CM CN i x) =
      tensorD CN CM i (TensorProduct.comm Ah(R) M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tensorD_tmul, map_add, map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, tensorD_tmul, add_comm (w ⊗ₜ[Ah(R)] CM.D i v)]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The associator is horizontal. -/
private theorem sec9h_assoc_tensorD (CM : QConnection F M) (CN : QConnection F N)
    (CP : QConnection F P) (i : Fin d) (x : (M ⊗[Ah(R)] N) ⊗[Ah(R)] P) :
    TensorProduct.assoc Ah(R) M N P (tensorD (CM.tensor CN) CP i x) =
      tensorD CM (CN.tensor CP) i (TensorProduct.assoc Ah(R) M N P x) := by
  induction x using TensorProduct.inductionOn with
  | tmul y u =>
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      have h1 : (CM.tensor CN).D i (v ⊗ₜ[Ah(R)] w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
          (algebraMap S _ h * F.lift.t i) • (CM.D i v ⊗ₜ CN.D i w) := tensorD_tmul CM CN i v w
      have h2 : (CN.tensor CP).D i (w ⊗ₜ[Ah(R)] u) = CN.D i w ⊗ₜ u + w ⊗ₜ CP.D i u +
          (algebraMap S _ h * F.lift.t i) • (CN.D i w ⊗ₜ CP.D i u) := tensorD_tmul CN CP i w u
      rw [tensorD_tmul, TensorProduct.assoc_tmul, tensorD_tmul, h1, h2]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, TensorProduct.assoc_tmul, smul_add]
      abel
    | add y z hy hz =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hy, hz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The Jackson derivatives kill `1`. -/
private theorem sec9h_partial_one (F : ZFrame d R) (i : Fin d) : F.lift.partialOp i 1 = 0 := by
  refine F.lift.ht_regular i ?_
  beta_reduce
  rw [F.lift.partial_difference, map_one, sub_self, mul_zero]

/-- The Jackson derivatives kill the image of `S`. -/
private theorem sec9h_partial_algebraMap (F : ZFrame d R) (i : Fin d) (s : S) :
    F.lift.partialOp i (algebraMap S Ah(R) s) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one (A := Ah(R)) s, map_smul, sec9h_partial_one, smul_zero]

/-- The operators of a `q`-connection are linear over the image of `S`. -/
private theorem sec9h_D_smul (C : QConnection F M) (i : Fin d) (s : S) (v : M) :
    C.D i (algebraMap S Ah(R) s • v) = algebraMap S Ah(R) s • C.D i v := by
  rw [C.leibniz, sec9h_partial_algebraMap, zero_smul, zero_add, AlgHom.commutes]

/-- The left unitor is horizontal. -/
private theorem sec9h_lid_tensorD (C : QConnection F M) (i : Fin d) (x : Ah(R) ⊗[Ah(R)] M) :
    TensorProduct.lid Ah(R) M (tensorD (QConnection.unit F) C i x) =
      C.D i (TensorProduct.lid Ah(R) M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f v =>
    have h1 : (QConnection.unit F).D i f = F.lift.partialOp i f := rfl
    have hd := F.lift.partial_difference i f
    rw [tensorD_tmul, h1, map_add, map_add, map_smul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, C.leibniz, smul_smul, hd, sub_smul]
    abel
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The right unitor is horizontal. -/
private theorem sec9h_rid_tensorD (C : QConnection F M) (i : Fin d) (x : M ⊗[Ah(R)] Ah(R)) :
    TensorProduct.rid Ah(R) M (tensorD C (QConnection.unit F) i x) =
      C.D i (TensorProduct.rid Ah(R) M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v f =>
    have h1 : (QConnection.unit F).D i f = F.lift.partialOp i f := rfl
    have hd := F.lift.partial_difference i f
    rw [tensorD_tmul, h1, map_add, map_add, map_smul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, C.leibniz, smul_smul, hd, sub_smul]
    abel
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Sec9hHelpersTensor


section Sec9hHelpersLocal

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Two additive endomorphisms of a ring generated by the image of `p` and the inverse of an
integer agree as soon as they agree on the image of `p`. -/
private theorem sec9h_addHom_ext (p : A →+* B) (N : ℕ) (u : B) (hu : (N : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (E₁ E₂ : B →+ B)
    (hE : ∀ a, E₁ (p a) = E₂ (p a)) : E₁ = E₂ := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨a, k, rfl⟩ := hs y
  have key : ∀ (E : B →+ B) (z : B), E z = u ^ k * E ((N ^ k : ℕ) • z) := fun E z => by
    rw [map_nsmul, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, ← mul_pow, mul_comm u, hu, one_pow,
      one_mul]
  have hz : (N ^ k : ℕ) • (p a * u ^ k) = p a := by
    rw [nsmul_eq_mul, Nat.cast_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]
  rw [key E₁, key E₂, hz, hE]

/-- Transfer of a twisted Leibniz rule along `p`. -/
private theorem sec9h_leibniz_transfer (p : A →+* B) (N : ℕ) (u : B) (hu : (N : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (σ : B →+* B) (δ : B →+ B)
    (σA δA : A → A) (hσ : ∀ a, σ (p a) = p (σA a)) (hδ : ∀ a, δ (p a) = p (δA a))
    (hL : ∀ a b, δA (a * b) = δA a * b + σA a * δA b) (f g : B) :
    δ (f * g) = δ f * g + σ f * δ g := by
  have step1 : ∀ (f : B) (b : A), δ (f * p b) = δ f * p b + σ f * p (δA b) := fun f b =>
    DFunLike.congr_fun (sec9h_addHom_ext p N u hu hs
      (δ.comp (AddMonoidHom.mulRight (p b)))
      ((AddMonoidHom.mulRight (p b)).comp δ +
        (AddMonoidHom.mulRight (p (δA b))).comp σ.toAddMonoidHom)
      (fun a => by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.mulRight_apply,
          RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
        rw [← map_mul, hδ, hδ, hσ, hL, map_add, map_mul, map_mul])) f
  exact DFunLike.congr_fun (sec9h_addHom_ext p N u hu hs
      (δ.comp (AddMonoidHom.mulLeft f))
      (AddMonoidHom.mulLeft (δ f) + (AddMonoidHom.mulLeft (σ f)).comp δ)
      (fun b => by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.coe_mulLeft]
        rw [step1, hδ])) g

/-- Transfer of a commutation relation along `p`. -/
private theorem sec9h_comm_transfer (p : A →+* B) (N : ℕ) (u : B) (hu : (N : B) * u = 1)
    (hs : ∀ y : B, ∃ (a : A) (k : ℕ), y = p a * u ^ k) (E₁ E₂ : B →+ B) (EA₁ EA₂ : A → A)
    (h₁ : ∀ a, E₁ (p a) = p (EA₁ a)) (h₂ : ∀ a, E₂ (p a) = p (EA₂ a))
    (hc : ∀ a, EA₁ (EA₂ a) = EA₂ (EA₁ a)) (y : B) : E₁ (E₂ y) = E₂ (E₁ y) :=
  DFunLike.congr_fun (sec9h_addHom_ext p N u hu hs (E₁.comp E₂) (E₂.comp E₁) (fun a => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h₂, h₁, h₁, h₂, hc])) y

end Sec9hHelpersLocal

section Sec9hHelpersBase

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]

/-- The base-changed operator on simple tensors, as a biadditive map. -/
private def sec9h_bihom (σ : B →+* B) (δ : B →+ B) (D : M →+ M) : B →+ M →+ B ⊗[A] M :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun v => δ b ⊗ₜ[A] v + σ b ⊗ₜ[A] D v)
      (fun v v' => by
        simp only [map_add, TensorProduct.tmul_add]
        abel))
    (fun b b' => by
      ext v
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TensorProduct.add_tmul]
      abel)

private theorem sec9h_bihom_apply (σ : B →+* B) (δ : B →+ B) (D : M →+ M) (b : B) (v : M) :
    sec9h_bihom (A := A) σ δ D b v = δ b ⊗ₜ[A] v + σ b ⊗ₜ[A] D v := rfl

/-- Existence of the base-changed operator. -/
private theorem sec9h_exists_baseD (σ : B →+* B) (δ : B →+ B) (σA δA : A → A) (D : M →+ M)
    (hσ : ∀ a, σ (algebraMap A B a) = algebraMap A B (σA a))
    (hδ : ∀ a, δ (algebraMap A B a) = algebraMap A B (δA a))
    (hmul : ∀ f g, δ (f * g) = δ f * g + σ f * δ g)
    (hD : ∀ a v, D (a • v) = δA a • v + σA a • D v) :
    ∃ T : B ⊗[A] M →+ B ⊗[A] M, ∀ b v, T (b ⊗ₜ v) = δ b ⊗ₜ v + σ b ⊗ₜ D v := by
  refine ⟨TensorProduct.liftAddHom (sec9h_bihom σ δ D) (fun a b v => ?_), fun b v => ?_⟩
  · have e1 : δ (a • b) = a • δ b + δA a • σ b := by
      rw [Algebra.smul_def, mul_comm, hmul, hδ, Algebra.smul_def, Algebra.smul_def,
        mul_comm (δ b), mul_comm (σ b)]
    have e2 : σ (a • b) = σA a • σ b := by
      rw [Algebra.smul_def, map_mul, hσ, Algebra.smul_def]
    rw [sec9h_bihom_apply, sec9h_bihom_apply, e1, e2, hD]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    abel
  · rw [TensorProduct.liftAddHom_tmul, sec9h_bihom_apply]

/-- The twisted Leibniz rule of the base-changed operator. -/
private theorem sec9h_baseD_leibniz (σ : B →+* B) (δ : B →+ B) (D : M →+ M)
    (T : B ⊗[A] M →+ B ⊗[A] M) (hT : ∀ b v, T (b ⊗ₜ v) = δ b ⊗ₜ v + σ b ⊗ₜ D v)
    (hmul : ∀ f g, δ (f * g) = δ f * g + σ f * δ g) (f : B) (x : B ⊗[A] M) :
    T (f • x) = δ f • x + σ f • T x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.smul_tmul', hT, hT, smul_eq_mul, hmul, map_mul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, add_assoc]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
    abel

/-- Two base-changed operators commute when their ingredients do. -/
private theorem sec9h_baseD_comm (σ₁ σ₂ : B →+* B) (δ₁ δ₂ : B →+ B) (D₁ D₂ : M →+ M)
    (T₁ T₂ : B ⊗[A] M →+ B ⊗[A] M)
    (h₁ : ∀ b v, T₁ (b ⊗ₜ v) = δ₁ b ⊗ₜ v + σ₁ b ⊗ₜ D₁ v)
    (h₂ : ∀ b v, T₂ (b ⊗ₜ v) = δ₂ b ⊗ₜ v + σ₂ b ⊗ₜ D₂ v)
    (hδδ : ∀ b, δ₁ (δ₂ b) = δ₂ (δ₁ b)) (hσδ : ∀ b, σ₁ (δ₂ b) = δ₂ (σ₁ b))
    (hδσ : ∀ b, δ₁ (σ₂ b) = σ₂ (δ₁ b)) (hσσ : ∀ b, σ₁ (σ₂ b) = σ₂ (σ₁ b))
    (hD : ∀ v, D₁ (D₂ v) = D₂ (D₁ v)) (x : B ⊗[A] M) : T₁ (T₂ x) = T₂ (T₁ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [h₁, h₂, map_add, hδδ, hσδ, hδσ, hσσ, hD]
    abel
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `1 ⊗ a` is zero in `B ⊗_A A` only if `a` is zero in `B`. -/
private theorem sec9h_one_tmul_abs (a : A) (h0 : ((1 : B) ⊗ₜ[A] a : B ⊗[A] A) = 0) :
    algebraMap A B a = 0 := by
  have h1 := congrArg (TensorProduct.rid A B) h0
  rw [TensorProduct.rid_tmul, map_zero, Algebra.smul_def, mul_one] at h1
  exact h1

end Sec9hHelpersBase

section Sec9hHelpersPrec

/-- `(m+1)!` times its inverse is `1` in the precision ring. -/
private theorem sec9h_prec_hu (R : Type) [CommRing R] (m : ℕ) :
    ((((m + 1).factorial : ℕ)) : Bm(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 := by
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rwa [map_natCast] at h1

/-- Every element of the precision ring is `precMap a * N⁻ᵏ`. -/
private theorem sec9h_prec_surj (R : Type) [CommRing R] (m : ℕ) (y : Bm(R, m)) :
    ∃ (a : Ah(R)) (k : ℕ), y = precMap R m a *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k := by
  obtain ⟨n, a', ha'⟩ := IsLocalization.Away.surj ((((m + 1).factorial : ℕ)) : Am(R, m)) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine ⟨a, n, ?_⟩
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [precMap, RingHom.comp_apply, ← ha', mul_assoc, ← mul_pow, h1, one_pow, mul_one]

/-- The twisted Leibniz rule for the Jackson derivative on the precision ring. -/
private theorem sec9h_precJackson_mul (F : ZFrame d R) (m : ℕ) (i : Fin d) (f g : Bm(R, m)) :
    precJackson F m i (f * g) =
      precJackson F m i f * g + precShift F m i f * precJackson F m i g :=
  sec9h_leibniz_transfer (precMap R m) _ _ (sec9h_prec_hu R m) (sec9h_prec_surj R m)
    (precShift F m i) (precJackson F m i) (F.lift.shift i) (F.lift.partialOp i)
    (precShift_precMap F m i) (precJackson_precMap F m i) (fun a b => unit_leibniz F i a b) f g

/-- A dilation commutes with the Jackson derivative in another direction. -/
private theorem sec9h_shift_partial (F : ZFrame d R) (i j : Fin d) (hij : i ≠ j) (a : Ah(R)) :
    F.lift.shift i (F.lift.partialOp j a) = F.lift.partialOp j (F.lift.shift i a) := by
  refine F.lift.ht_regular j ?_
  beta_reduce
  have h1 := congrArg (F.lift.shift i) (F.lift.partial_difference j a)
  rw [map_mul, map_mul, AlgHom.commutes, F.lift.shift_t, ite_eq_right (Ne.symm hij), map_sub] at h1
  rw [h1, F.lift.partial_difference, F.lift.shift_commute i j a]

/-- The base change of a `q`-connection to the precision ring. -/
private theorem sec9h_prec_exists (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M]
    [Module Ah(R) M] (C : QConnection F M) :
    ∃ T : Fin d → (Bm(R, m) ⊗[Ah(R)] M →+ Bm(R, m) ⊗[Ah(R)] M),
      (∀ i b v, T i (b ⊗ₜ[Ah(R)] v) =
        precJackson F m i b ⊗ₜ[Ah(R)] v + precShift F m i b ⊗ₜ[Ah(R)] C.D i v) ∧
      (∀ i j x, T i (T j x) = T j (T i x)) ∧
      ∀ i (f : Bm(R, m)) x, T i (f • x) = precJackson F m i f • x + precShift F m i f • T i x := by
  have hex : ∀ i, ∃ T : Bm(R, m) ⊗[Ah(R)] M →+ Bm(R, m) ⊗[Ah(R)] M, ∀ b v,
      T (b ⊗ₜ[Ah(R)] v) =
        precJackson F m i b ⊗ₜ[Ah(R)] v + precShift F m i b ⊗ₜ[Ah(R)] C.D i v := fun i =>
    sec9h_exists_baseD (precShift F m i) (precJackson F m i) (F.lift.shift i)
      (F.lift.partialOp i) (C.D i) (precShift_precMap F m i) (precJackson_precMap F m i)
      (sec9h_precJackson_mul F m i) (C.leibniz i)
  choose T hT using hex
  refine ⟨T, hT, fun i j x => ?_, fun i f x =>
    sec9h_baseD_leibniz _ _ _ (T i) (hT i) (sec9h_precJackson_mul F m i) f x⟩
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have hSJ : ∀ (k l : Fin d), k ≠ l → ∀ y : Bm(R, m),
        precShift F m k (precJackson F m l y) = precJackson F m l (precShift F m k y) :=
      fun k l hkl y => sec9h_comm_transfer (precMap R m) _ _ (sec9h_prec_hu R m)
        (sec9h_prec_surj R m) (precShift F m k).toAddMonoidHom (precJackson F m l)
        (F.lift.shift k) (F.lift.partialOp l) (precShift_precMap F m k)
        (precJackson_precMap F m l) (sec9h_shift_partial F k l hkl) y
    exact sec9h_baseD_comm _ _ _ _ _ _ (T i) (T j) (hT i) (hT j)
      (fun y => sec9h_comm_transfer (precMap R m) _ _ (sec9h_prec_hu R m)
        (sec9h_prec_surj R m) (precJackson F m i) (precJackson F m j)
        (F.lift.partialOp i) (F.lift.partialOp j) (precJackson_precMap F m i)
        (precJackson_precMap F m j) (fun a => F.lift.partial_commute i j a) y)
      (hSJ i j hij) (fun y => (hSJ j i (Ne.symm hij) y).symm)
      (fun y => sec9h_comm_transfer (precMap R m) _ _ (sec9h_prec_hu R m)
        (sec9h_prec_surj R m) (precShift F m i).toAddMonoidHom (precShift F m j).toAddMonoidHom
        (F.lift.shift i) (F.lift.shift j) (precShift_precMap F m i)
        (precShift_precMap F m j) (fun a => F.lift.shift_commute i j a) y)
      (C.comm i j) x

end Sec9hHelpersPrec


section Sec9hHelpersAug

/-- The polynomial augmentation `S ⊗ R → R`, `q ↦ 1`. -/
private def sec9h_augPoly (R : Type) [CommRing R] : S ⊗[ℤ] R →+* R :=
  (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ => Commute.all _ _)).toRingHom

private theorem sec9h_augPoly_h (R : Type) [CommRing R] :
    sec9h_augPoly R (algebraMap S (S ⊗[ℤ] R) h) = 0 := by
  simp only [sec9h_augPoly, h, Algebra.TensorProduct.algebraMap_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
    Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one,
    sub_self]

private theorem sec9h_augPoly_tmul (R : Type) [CommRing R] (r : R) :
    sec9h_augPoly R ((1 : S) ⊗ₜ[ℤ] r) = r := by
  simp only [sec9h_augPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.coe_id, id_eq]

/-- The augmentation `hat(S ⊗ R) → R`: reduction modulo `h`, then `q ↦ 1`. -/
private def sec9h_aug (R : Type) [CommRing R] : Ah(R) →+* R :=
  (Ideal.Quotient.lift _ (sec9h_augPoly R) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, sec9h_augPoly_h, mul_zero])).comp (AdicCompletion.evalOneₐ _).toRingHom

private theorem sec9h_aug_of (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    sec9h_aug R (algebraMap (S ⊗[ℤ] R) Ah(R) a) = sec9h_augPoly R a :=
  rfl

private theorem sec9h_aug_h (R : Type) [CommRing R] :
    sec9h_aug R (algebraMap S Ah(R) h) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R), sec9h_aug_of, sec9h_augPoly_h]

/-- The augmentation sends the lifted coordinates to the coordinates. -/
private theorem sec9h_aug_t (F : ZFrame d R) (i : Fin d) :
    sec9h_aug R (F.lift.t i) = F.x (MvPolynomial.X i) := by
  change sec9h_aug _ (algebraMap _ _ (F.lift.g (MvPolynomial.X i))) = _
  rw [ZFrame.lift_g_X, sec9h_aug_of, sec9h_augPoly_tmul]

/-- An étale frame of a nonzero ring does not kill nonzero polynomials (flatness). -/
private theorem sec9h_frame_ne_zero [Nontrivial R] (F : ZFrame d R)
    (c : MvPolynomial (Fin d) ℤ) (hc : c ≠ 0) : F.x c ≠ 0 := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  have hr : IsRegular c := IsRegular.of_ne_zero hc
  have hmul := Module.Flat.isSMulRegular_of_isRegular (M := R) hr
  intro h0
  have h1 : c • (1 : R) = c • (0 : R) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact h0
  exact one_ne_zero (hmul h1)

/-- `h` is a nonzerodivisor of the completed lift. -/
private theorem sec9h_h_regular (F : ZFrame d R) (i : Fin d) (y : Ah(R))
    (hy : algebraMap S Ah(R) h * y = 0) : y = 0 := by
  refine F.lift.ht_regular i ?_
  beta_reduce
  rw [mul_zero, mul_right_comm, hy, zero_mul]

/-- Powers of `h` are nonzerodivisors of the completed lift. -/
private theorem sec9h_hpow_regular (F : ZFrame d R) (i : Fin d) (m : ℕ) (y : Ah(R))
    (hy : algebraMap S Ah(R) h ^ m * y = 0) : y = 0 := by
  induction m with
  | zero => rwa [pow_zero, one_mul] at hy
  | succ m ih =>
    refine ih (sec9h_h_regular F i _ ?_)
    rw [← mul_assoc, ← pow_succ']
    exact hy

/-- The Jackson derivative of its own coordinate is one. -/
private theorem sec9h_partial_t (F : ZFrame d R) (i : Fin d) :
    F.lift.partialOp i (F.lift.t i) = 1 := by
  have h1 := F.lift.partial_difference i (F.lift.t i)
  rw [F.lift.shift_t, ite_eq_left rfl] at h1
  have hh : algebraMap S Ah(R) h = algebraMap S Ah(R) Polynomial.X - 1 :=
    (congrArg (algebraMap S Ah(R)) (rfl : (h : S) = Polynomial.X - 1)).trans
      ((map_sub (algebraMap S Ah(R)) Polynomial.X 1).trans
        (congrArg (fun z => algebraMap S Ah(R) Polynomial.X - z)
          (map_one (algebraMap S Ah(R)))))
  refine F.lift.ht_regular i ?_
  beta_reduce
  rw [h1, mul_one, hh, sub_mul, one_mul]

/-- Below the precision, `h^m a` is nonzero in the precision ring when `a` reduces to the
image of a nonzero polynomial in the coordinates. -/
private theorem sec9h_precMap_ne_zero [Nontrivial R] (F : ZFrame d R) (i : Fin d) (n m : ℕ)
    (hmn : m < n) (a : Ah(R)) (c : MvPolynomial (Fin d) ℤ) (hc : c ≠ 0)
    (hac : sec9h_aug R a = F.x c) : precMap R n (algebraMap S Ah(R) h ^ m * a) ≠ 0 := by
  intro h0
  rw [precMap, RingHom.comp_apply, IsLocalization.map_eq_zero_iff
    (Submonoid.powers ((((n + 1).factorial : ℕ)) : Am(R, n)))] at h0
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h0
  have hk' : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ n)
      ((((n + 1).factorial : ℕ) : Ah(R)) ^ k * (algebraMap S Ah(R) h ^ m * a)) = 0 := by
    rw [map_mul, map_pow, map_natCast]
    exact hk
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hk'
  obtain ⟨y, hy⟩ := hk'
  obtain ⟨e, rfl⟩ : ∃ e, n = m + (e + 1) := ⟨n - m - 1, by omega⟩
  have h2 : (((m + (e + 1) + 1).factorial : ℕ) : Ah(R)) ^ k * a -
      y * algebraMap S Ah(R) h ^ (e + 1) = 0 := by
    refine sec9h_hpow_regular F i m _ ?_
    linear_combination (-1 : Ah(R)) * hy
  have h3 := congrArg (sec9h_aug R) (sub_eq_zero.mp h2)
  rw [map_mul, map_pow, map_natCast, hac, map_mul, map_pow, sec9h_aug_h,
    zero_pow (Nat.succ_ne_zero e), mul_zero] at h3
  refine sec9h_frame_ne_zero F ((((m + (e + 1) + 1).factorial : ℕ) : MvPolynomial (Fin d) ℤ) ^ k * c)
    (mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hc) ?_
  rw [map_mul, map_pow, map_natCast]
  exact h3

/-- `1 ⊗ a` is zero in `B_m ⊗_A A` only if `a` is zero in `B_m`. -/
private theorem sec9h_one_tmul_eq_zero (m : ℕ) (a : Ah(R))
    (h0 : ((1 : Bm(R, m)) ⊗ₜ[Ah(R)] a : Bm(R, m) ⊗[Ah(R)] Ah(R)) = 0) : precMap R m a = 0 :=
  sec9h_one_tmul_abs a h0

/-- `1 ⊗ 1` is nonzero in `B_n ⊗_A A` at positive precision. -/
private theorem sec9h_one_tmul_one_ne_zero [Nontrivial R] (F : ZFrame d R) (i : Fin d) (n : ℕ)
    (hn : 0 < n) : ((1 : Bm(R, n)) ⊗ₜ[Ah(R)] (1 : Ah(R)) : Bm(R, n) ⊗[Ah(R)] Ah(R)) ≠ 0 := by
  intro h0
  have h1 := sec9h_precMap_ne_zero F i n 0 hn 1 1 one_ne_zero (by rw [map_one, map_one])
  rw [pow_zero, mul_one] at h1
  exact h1 (sec9h_one_tmul_eq_zero n 1 h0)

/-- `1 ⊗ h x` is nonzero in `B_n ⊗_A A` at precision at least `2`. -/
private theorem sec9h_one_tmul_ht_ne_zero [Nontrivial R] (F : ZFrame d R) (i : Fin d) (n : ℕ)
    (hn : 1 < n) : ((1 : Bm(R, n)) ⊗ₜ[Ah(R)] (algebraMap S Ah(R) h * F.lift.t i) :
      Bm(R, n) ⊗[Ah(R)] Ah(R)) ≠ 0 := by
  intro h0
  have h1 := sec9h_precMap_ne_zero F i n 1 hn (F.lift.t i) (MvPolynomial.X i)
    (MvPolynomial.X_ne_zero i) (sec9h_aug_t F i)
  rw [pow_one] at h1
  exact h1 (sec9h_one_tmul_eq_zero n _ h0)

/-- The dilation of the unit object moves the coordinate. -/
private theorem sec9h_dilation_t [Nontrivial R] (F : ZFrame d R) (i : Fin d) :
    (QConnection.unit F).dilation i (F.lift.t i) ≠ F.lift.t i := by
  intro h0
  have h1 : (QConnection.unit F).dilation i (F.lift.t i) = F.lift.t i +
      (algebraMap S Ah(R) h * F.lift.t i) * F.lift.partialOp i (F.lift.t i) := rfl
  rw [h1, sec9h_partial_t, mul_one] at h0
  have h2 : algebraMap S Ah(R) h * F.lift.t i = 0 := by linear_combination h0
  have h3 : (1 : Ah(R)) = 0 := by
    refine F.lift.ht_regular i ?_
    beta_reduce
    rw [mul_one, mul_zero, h2]
  have h4 := congrArg (sec9h_aug R) h3
  rw [map_one, map_zero] at h4
  exact one_ne_zero h4

/-- The tensor operator of the unit object is nonzero on `x ⊗ x`. -/
private theorem sec9h_tensorD_tt [Nontrivial R] (F : ZFrame d R) (i : Fin d) :
    tensorD (QConnection.unit F) (QConnection.unit F) i (F.lift.t i ⊗ₜ[Ah(R)] F.lift.t i) ≠ 0 := by
  intro h0
  have hD : (QConnection.unit F).D i (F.lift.t i) = 1 := sec9h_partial_t F i
  have h1 := congrArg (TensorProduct.lid Ah(R) Ah(R)) h0
  rw [tensorD_tmul, hD, map_add, map_add, map_smul, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_zero] at h1
  simp only [smul_eq_mul, one_mul, mul_one] at h1
  have h2 := congrArg (sec9h_aug R) h1
  rw [map_add, map_add, map_mul, sec9h_aug_h, zero_mul, add_zero, sec9h_aug_t, map_zero,
    ← map_add] at h2
  refine sec9h_frame_ne_zero F (MvPolynomial.X i + MvPolynomial.X i) (fun h3 => ?_) h2
  have h4 := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h3
  simp only [map_add, MvPolynomial.eval_X, map_zero] at h4
  omega

/-- The Jackson derivative of the precision ring kills `1`. -/
private theorem sec9h_precJackson_one (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precJackson F m i 1 = 0 := by
  rw [← map_one (precMap R m), precJackson_precMap, sec9h_partial_one, map_zero]

end Sec9hHelpersAug

/-! ### Structure maps of `𝒬_x(R)` -/

namespace QObj

variable {F : ZFrame d R}

/-- Paper: ADII §9.4, p. 28. Morphisms of `𝒬_x(R)` are determined by their underlying
`A`-linear maps. -/
@[ext] theorem hom_ext {X Y : QObj F} {u w : X ⟶ Y} (huw : u.f = w.f) : u = w :=
  Hom.ext huw

/-- Paper: ADII §9.4, p. 28. A horizontal `A`-linear isomorphism is an isomorphism in
`𝒬_x(R)`; horizontality of the inverse is automatic. -/
@[expose] def isoMk {X Y : QObj F} (e : X.M ≃ₗ[Ah(R)] Y.M)
    (he : ∀ i v, e (X.conn.D i v) = Y.conn.D i (e v)) : X ≅ Y where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, fun i v => e.injective (by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, he])⟩
  hom_inv_id := Hom.ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := Hom.ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- Paper: Complete Theorem I.3.5.6.1 and proof of Lemma I.3.4.1.1, pp. 91, 110. The tensor product of two
horizontal maps is horizontal for the tensor `q`-connections. -/
theorem tensorHom_horizontal {X₁ Y₁ X₂ Y₂ : QObj F} (u : X₁ ⟶ Y₁) (w : X₂ ⟶ Y₂) (i : Fin d)
    (x : (X₁.tensor X₂).M) :
    TensorProduct.map u.f w.f ((X₁.tensor X₂).conn.D i x) =
      (Y₁.tensor Y₂).conn.D i (TensorProduct.map u.f w.f x) :=
  sec9h_map_tensorD X₁.conn X₂.conn Y₁.conn Y₂.conn u.f w.f i (u.horizontal i) (w.horizontal i) x

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The tensor product of morphisms of `𝒬_x(R)`. -/
@[expose] def tensorHom {X₁ Y₁ X₂ Y₂ : QObj F} (u : X₁ ⟶ Y₁) (w : X₂ ⟶ Y₂) :
    X₁.tensor X₂ ⟶ Y₁.tensor Y₂ :=
  ⟨TensorProduct.map u.f w.f, tensorHom_horizontal u w⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The associativity isomorphism of `A`-modules is
horizontal for the tensor `q`-connections. -/
theorem assoc_horizontal (X Y Z : QObj F) (i : Fin d) (x : ((X.tensor Y).tensor Z).M) :
    TensorProduct.assoc Ah(R) X.M Y.M Z.M (((X.tensor Y).tensor Z).conn.D i x) =
      (X.tensor (Y.tensor Z)).conn.D i (TensorProduct.assoc Ah(R) X.M Y.M Z.M x) :=
  sec9h_assoc_tensorD X.conn Y.conn Z.conn i x

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The left unit isomorphism `A ⊗ M ≅ M` is horizontal. -/
theorem lid_horizontal (X : QObj F) (i : Fin d) (x : ((unit F).tensor X).M) :
    TensorProduct.lid Ah(R) X.M (((unit F).tensor X).conn.D i x) =
      X.conn.D i (TensorProduct.lid Ah(R) X.M x) :=
  sec9h_lid_tensorD X.conn i x

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The right unit isomorphism `M ⊗ A ≅ M` is horizontal. -/
theorem rid_horizontal (X : QObj F) (i : Fin d) (x : (X.tensor (unit F)).M) :
    TensorProduct.rid Ah(R) X.M ((X.tensor (unit F)).conn.D i x) =
      X.conn.D i (TensorProduct.rid Ah(R) X.M x) :=
  sec9h_rid_tensorD X.conn i x

/-- Paper: Complete Theorem I.3.5.6.1 and proof of Lemma I.3.4.1.1, pp. 91, 110. The symmetry `M ⊗ N ≅ N ⊗ M`
is horizontal, the tensor formula being symmetric in the two factors. -/
theorem comm_horizontal (X Y : QObj F) (i : Fin d) (x : (X.tensor Y).M) :
    TensorProduct.comm Ah(R) X.M Y.M ((X.tensor Y).conn.D i x) =
      (Y.tensor X).conn.D i (TensorProduct.comm Ah(R) X.M Y.M x) :=
  sec9h_comm_tensorD X.conn Y.conn i x

instance instMonoidalCategoryStructQObjSec9h : MonoidalCategoryStruct (QObj F) where
  tensorObj := tensor
  whiskerLeft X _ _ u := tensorHom (𝟙 X) u
  whiskerRight u Y := tensorHom u (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit F
  associator X Y Z := isoMk (TensorProduct.assoc Ah(R) X.M Y.M Z.M) (assoc_horizontal X Y Z)
  leftUnitor X := isoMk (TensorProduct.lid Ah(R) X.M) (lid_horizontal X)
  rightUnitor X := isoMk (TensorProduct.rid Ah(R) X.M) (rid_horizontal X)

/-- Paper: ADII §9.4, p. 28. The forgetful functor `𝒬_x(R) → Mod_A`. -/
@[expose] def forget (F : ZFrame d R) : QObj F ⥤ ModuleCat.{0} Ah(R) where
  obj X := X.M
  map u := ModuleCat.ofHom u.f

instance instFaithfulForgetQObjSec9h : (forget F).Faithful where
  map_injective huw := Hom.ext (congrArg ModuleCat.Hom.hom huw)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The forgetful functor preserves the monoidal data on
the nose. -/
@[expose] def inducingData (F : ZFrame d R) : Monoidal.InducingFunctorData (forget F) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ {_ _} _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance instMonoidalCategoryQObjSec9h : MonoidalCategory (QObj F) :=
  Monoidal.induced (forget F) (inducingData F)

instance instMonoidalForgetQObjSec9h : (forget F).Monoidal :=
  Monoidal.fromInducedMonoidal (forget F) (inducingData F)

instance instBraidedCategoryQObjSec9h : BraidedCategory (QObj F) :=
  BraidedCategory.ofFaithful (forget F)
    (fun X Y => isoMk (TensorProduct.comm Ah(R) X.M Y.M) (comm_horizontal X Y))
    (fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => by rfl))

instance instBraidedForgetQObjSec9h : (forget F).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => by rfl)

instance instSymmetricCategoryQObjSec9h : SymmetricCategory (QObj F) :=
  SymmetricCategory.ofFaithful (forget F)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Characterizing lemma: the underlying module of a tensor
product in `𝒬_x(R)` is the tensor product over `A`. -/
theorem tensorObj_M (X Y : QObj F) : (X ⊗ Y).M = ModuleCat.of Ah(R) (X.M ⊗[Ah(R)] Y.M) := rfl

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Characterizing lemma: the underlying map of the
symmetry is the flip of tensor factors. -/
theorem braiding_hom_f (X Y : QObj F) (v : X.M) (w : Y.M) :
    (β_ X Y).hom.f (v ⊗ₜ w) = w ⊗ₜ v := rfl

/-! ### Scaling by `S = ℤ[q]` -/

/-- Paper: ADII §9.4, p. 28. Scaling a horizontal map by an element of `S = ℤ[q]` keeps it
horizontal: the operators `Dᵢ` are `Ŝ`-linear by the twisted Leibniz rule. -/
theorem smul_horizontal {X Y : QObj F} (s : S) (u : X ⟶ Y) (i : Fin d) (v : X.M) :
    (algebraMap S Ah(R) s • u.f) (X.conn.D i v) =
      Y.conn.D i ((algebraMap S Ah(R) s • u.f) v) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, u.horizontal, sec9h_D_smul]

/-- Paper: ADII §9.4, p. 28. The `S`-multiple of a morphism of `𝒬_x(R)`. -/
@[expose] def smulHom {X Y : QObj F} (s : S) (u : X ⟶ Y) : X ⟶ Y :=
  ⟨algebraMap S Ah(R) s • u.f, smul_horizontal s u⟩

/-! ### Base change to finite precision -/

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. The base change `B_m ⊗_A M` of an
`A`-module to the precision ring `B_m = A_m[1/(m+1)!]`, as a `B_m`-module. -/
@[expose] def precTensor (R : Type) [CommRing R] (m : ℕ) (M : ModuleCat.{0} Ah(R)) :
    ModuleCat.{0} Bm(R, m) :=
  ModuleCat.of Bm(R, m) (Bm(R, m) ⊗[Ah(R)] M)

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. The canonical map `v ↦ 1 ⊗ v` into the
base change. -/
@[expose] def precOf (m : ℕ) {M : ModuleCat.{0} Ah(R)} (v : M) : precTensor R m M :=
  ((1 : Bm(R, m)) ⊗ₜ[Ah(R)] v : Bm(R, m) ⊗[Ah(R)] M)

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. The base change `B_m ⊗_A u` of an
`A`-linear map. -/
@[expose] def precTensorMap (m : ℕ) {M N : ModuleCat.{0} Ah(R)} (u : M →ₗ[Ah(R)] N) :
    precTensor R m M →ₗ[Bm(R, m)] precTensor R m N :=
  LinearMap.baseChange Bm(R, m) u

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. Characterizing lemma: base change of a
map on `1 ⊗ v`. -/
theorem precTensorMap_precOf (m : ℕ) {M N : ModuleCat.{0} Ah(R)} (u : M →ₗ[Ah(R)] N) (v : M) :
    precTensorMap m u (precOf m v) = precOf m (u v) :=
  LinearMap.baseChange_tmul _ _ _

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. The `q`-connection of an object of
`𝒬_x(R)` induces a unique `q`-connection on its base change `B_m ⊗_A M` to the precision
ring, with `Dᵢ(b ⊗ v) = ∂_{q,i}(b) ⊗ v + γᵢ(b) ⊗ Dᵢ(v)` (balanced by the twisted Leibniz
rule). -/
theorem exists_precBaseChange (F : ZFrame d R) (m : ℕ) (X : QObj F) :
    ∃! C : PrecQConnection F m (precTensor R m X.M), ∀ i (b : Bm(R, m)) (v : X.M),
      C.D i (b ⊗ₜ[Ah(R)] v) = precJackson F m i b ⊗ₜ[Ah(R)] v +
        precShift F m i b ⊗ₜ[Ah(R)] X.conn.D i v := by
  obtain ⟨T, hT, hcomm, hleib⟩ := sec9h_prec_exists F m X.conn
  refine ⟨⟨T, hcomm, hleib⟩, hT, ?_⟩
  rintro ⟨D', c', l'⟩ hD'
  have hDT : D' = T := funext fun i => AddMonoidHom.ext fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul b v => exact (hD' i b v).trans (hT i b v).symm
    | add x y hx hy =>
      exact ((D' i).map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans ((T i).map_add x y).symm)
  subst hDT
  rfl

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. The `q`-connection on `B_m ⊗_A M`. -/
def precBaseChange (F : ZFrame d R) (m : ℕ) (X : QObj F) :
    PrecQConnection F m (precTensor R m X.M) :=
  (exists_precBaseChange F m X).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. Characterizing lemma of
`precBaseChange`. -/
theorem precBaseChange_tmul (F : ZFrame d R) (m : ℕ) (X : QObj F) (i : Fin d)
    (b : Bm(R, m)) (v : X.M) :
    (precBaseChange F m X).D i (b ⊗ₜ[Ah(R)] v) =
      precJackson F m i b ⊗ₜ[Ah(R)] v + precShift F m i b ⊗ₜ[Ah(R)] X.conn.D i v :=
  (exists_precBaseChange F m X).exists.choose_spec i b v

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. Non-vacuity witness: for the
polynomial frame of `ℤ[x]` at precision `h²`, the base change of the unit object is
nonzero and `1 ⊗ 1` is not zero in it. -/
theorem precTensor_witness :
    Nontrivial (precTensor (MvPolynomial (Fin 1) ℤ) 2 (unit (ZFrame.polynomial 1)).M) ∧
      precOf (M := (unit (ZFrame.polynomial 1)).M) 2 (1 : Ah(MvPolynomial (Fin 1) ℤ)) ≠ 0 := by
  have hne := sec9h_one_tmul_one_ne_zero (ZFrame.polynomial 1) 0 2 (by omega)
  exact ⟨⟨⟨_, _, hne⟩⟩, hne⟩

end QObj

/-! ### Theorem 9.4.1 -/

/-- Paper: Complete Theorem I.3.5.6.1 with Lemma I.3.4.1.1, pp. 91, 110. A functor `Φ : 𝒬_x(R) → 𝒬_y(R)` with
identifications `fiberIso` of underlying modules is, at every precision `h^m` with
`(m+1)!` inverted, the change of frame of the finite logarithms, via the
`B_m`-linear isomorphisms `precIso` of base changes:
1. `∇^y_j = ∑ᵢ (∂^y_j xᵢ) ∇^x_i` exactly (chain rule), where `∇ = logOp D` is the finite
   logarithm (9.4.2) of the base-changed `q`-connection and `∂^y_j` is the ordinary
   partial derivative of the frame `y` (`precPartial`);
2. `precIso` is natural in the object;
3. `precIso` reduces to `fiberIso` modulo `h`;
4. `precIso` is compatible with the change of precision `m + 1 → m`: after extending
   scalars along `precNext : B_{m+1} → A_m[1/(m+2)!]` and `precWiden : B_m → A_m[1/(m+2)!]`
   (`Sec9g2`; there is no map `B_{m+1} → B_m`), `precIso (m+1)` and `precIso m` agree on
   `1 ⊗ v`, hence everywhere by linearity. -/
@[expose] def IsLogFrameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R)
    (Φ : QObj F ⥤ QObj F') (fiberIso : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M)
    (precIso : ∀ (m : ℕ) (X : QObj F),
      QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M) : Prop :=
  (∀ (m : ℕ) (X : QObj F) (j : Fin d') (w : QObj.precTensor R m (Φ.obj X).M),
    precIso m X (logOp F' m j ((QObj.precBaseChange F' m (Φ.obj X)).D j) w) =
      ∑ i : Fin d, precPartial F' m j (precMap R m (F.lift.t i)) •
        logOp F m i ((QObj.precBaseChange F m X).D i) (precIso m X w)) ∧
  (∀ (m : ℕ) {X Y : QObj F} (u : X ⟶ Y) (w : QObj.precTensor R m (Φ.obj X).M),
    precIso m Y (QObj.precTensorMap m (Φ.map u).f w) =
      QObj.precTensorMap m u.f (precIso m X w)) ∧
  (∀ (m : ℕ) (X : QObj F) (v : (Φ.obj X).M),
    precIso m X (QObj.precOf m v) - QObj.precOf m (fiberIso X v) ∈
      Ideal.span {precH R m} • (⊤ : Submodule Bm(R, m) (QObj.precTensor R m X.M))) ∧
  ∀ (m : ℕ) (X : QObj F) (v : (Φ.obj X).M),
    LinearMap.rTensor X.M (precNext R m).toLinearMap
        (precIso (m + 1) X (QObj.precOf (m + 1) v) : Bm(R, m + 1) ⊗[Ah(R)] X.M) =
      (LinearMap.rTensor X.M (precWiden R m).toLinearMap
        (precIso m X (QObj.precOf m v) : Bm(R, m) ⊗[Ah(R)] X.M) : Bt(R, m) ⊗[Ah(R)] X.M)

section
variable {d' : ℕ} {F : ZFrame d R} {G : ZFrame d' R}
  (Φ : QObj F ⥤ QObj G) [Φ.Braided] (m : ℕ)
  (e : ∀ X : QObj F,
    QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, and proof (I.3.5.7.7), `fig:s2-patch`, pp. 31–32. The
finite-precision identifications `e` of a braided functor `Φ : 𝒬_x(R) → 𝒬_y(R)` are
compatible with its unit map `ε : 𝟙 → Φ 𝟙`: `e` sends `1 ⊗ ε(1)` to `1 ⊗ 1`. -/
@[expose] def PrecUnit : Prop :=
  e (QObj.unit F) (QObj.precOf (M := (Φ.obj (QObj.unit F)).M) m
    ((Functor.LaxMonoidal.ε Φ).f (1 : Ah(R)))) =
  QObj.precOf (M := (QObj.unit F).M) m (1 : Ah(R))

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, and proof (I.3.5.7.7), `fig:s2-patch`, pp. 31–32. The
finite-precision identifications `e` of a braided functor `Φ` are compatible with its
tensor maps `μ : Φ X ⊗ Φ Y → Φ (X ⊗ Y)`: on pure tensors `v ⊗ w`, `e_{X ⊗ Y}` of
`1 ⊗ μ(v ⊗ w)` is the tensor product of `e_X (1 ⊗ v)` and `e_Y (1 ⊗ w)` under
`B_m ⊗_A (X ⊗_A Y) ≅ (B_m ⊗_A X) ⊗_{B_m} (B_m ⊗_A Y)`. Pure tensors suffice by
linearity. -/
@[expose] def PrecTensor : Prop :=
  ∀ (X Y : QObj F) (v : (Φ.obj X).M) (w : (Φ.obj Y).M),
    e (X ⊗ Y) (QObj.precOf (M := (Φ.obj (X ⊗ Y)).M) m
      ((Functor.LaxMonoidal.μ Φ X Y).f (v ⊗ₜ[Ah(R)] w))) =
    (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).symm
      (e X (QObj.precOf m v) ⊗ₜ[Bm(R, m)] e Y (QObj.precOf m w))
end

section Mixed
open TauCeti
variable {d' : ℕ}

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, with (I.3.5.7.5)–(I.3.5.7.7), `fig:s2-coc`, `fig:s2-patch`,
pp. 30–32. The completed (mixed) transport of a functor `Φ : 𝒬_x(R) → 𝒬_y(R)` with
finite-precision identifications `P`: for every prime `p` there are integral
comparisons `e_{T,a,b} : b^* Φ(X) ≅ a^* X` on every complete `q`-PD test `T`
(`PDTest`) for every pair of endpoint evaluations `(a, b)` (`Endpoints`), natural in
`X`, such that
* `e` realizes both dilations: replacing `b` by `b ∘ γʸⱼ` corresponds to the dilation
  `γⱼ` of `Φ X`, and replacing `a` by `a ∘ γˣᵢ` to the dilation `γᵢ` of `X`;
* `e` is natural for changes of test: along a δ-map `f : T → U` carrying `J_T` into
  `J_U`, `e_{U, f∘a, f∘b}` is the base change of `e_{T,a,b}`;
* at every positive precision `m` the bounded diagonal evaluation of `e` is `P m`: there
  are a test `T` with endpoints `(a, b)` and maps `g : T → C`, `k : B_m → C` into
  `C = (A_m)^∧_p [1/p]`, all inducing the canonical map `R⟦h⟧ → C`, with the image of
  `g` of bounded `p`-denominator, under which `e_{T,a,b}` and `P m` agree on generators.
This is the same-crystal comparison on the completed factors used in the proof. -/
@[expose] def MixedTransport (F : ZFrame d R) (G : ZFrame d' R) (Φ : QObj F ⥤ QObj G)
    (P : ∀ (m : ℕ) (X : QObj F),
      QObj.precTensor R m (Φ.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M) : Prop :=
  let η := fun {C : Type} [CommRing C] (a : Ah(R) →+* C) (M : ModuleCat.{0} Ah(R)) =>
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app M
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ e : ∀ (T : PDTest p) (a b : Ah(R) →+* T.B) (_ : Endpoints T F G a b),
        Φ ⋙ QObj.forget G ⋙ ModuleCat.extendScalars b ≅
          QObj.forget F ⋙ ModuleCat.extendScalars a,
    (∀ (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F G a b) (X : QObj F),
      (∀ j (c' : Endpoints T F G a (b.comp (G.lift.shift j).toRingHom)) (v : (Φ.obj X).M),
        ((e T a _ c').hom.app X) (η (b.comp (G.lift.shift j).toRingHom) (Φ.obj X).M v) =
          ((e T a b c).hom.app X) (η b (Φ.obj X).M ((Φ.obj X).conn.dilation j v))) ∧
      (∀ i (c' : Endpoints T F G (a.comp (F.lift.shift i).toRingHom) b) (v : X.M),
        ((e T _ b c').inv.app X) (η (a.comp (F.lift.shift i).toRingHom) X.M v) =
          ((e T a b c).inv.app X) (η a X.M (X.conn.dilation i v))) ∧
      ∀ (U : PDTest p) (f : T.B →+* U.B), DeltaRing.IsDeltaMap p f → T.J ≤ U.J.comap f →
        ∀ c' : Endpoints U F G (f.comp a) (f.comp b),
        ∃ w : (ModuleCat.extendScalars a).obj X.M ⟶
            (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars (f.comp a)).obj X.M),
          (∀ v, w (η a X.M v) = η (f.comp a) X.M v) ∧
          ∀ v, w (((e T a b c).hom.app X) (η b (Φ.obj X).M v)) =
            ((e U _ _ c').hom.app X) (η (f.comp b) (Φ.obj X).M v)) ∧
    ∀ m : ℕ, 0 < m →
      let L := AdicCompletion (Ideal.span {(p : Am(R, m))}) Am(R, m)
      let C := Localization.Away (p : L)
      let ι := algebraMap L C
      let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
      ∃ (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F G a b)
        (g : T.B →+* C) (k : Bm(R, m) →+* C),
        g.comp a = r ∧ g.comp b = r ∧ k.comp (precMap R m) = r ∧
        (∃ N : ℕ, ∀ z, ∃ y, (p : C)^N * g z = ι y) ∧
        ∀ X : QObj F,
          let M := (ModuleCat.extendScalars r).obj X.M
          ∃ (w : (ModuleCat.extendScalars a).obj X.M ⟶ (ModuleCat.restrictScalars g).obj M)
            (u : QObj.precTensor R m X.M ⟶ (ModuleCat.restrictScalars k).obj M),
            (∀ v, w (η a X.M v) = η r X.M v) ∧
            (∀ v, u (QObj.precOf m v) = η r X.M v) ∧
            ∀ v, w (((e T a b c).hom.app X) (η b (Φ.obj X).M v)) =
              u (P m X (QObj.precOf m v))

end Mixed

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A canonical symmetric monoidal change of frame
`𝒬_x(R) ≃ 𝒬_y(R)`:
* `equiv` is an equivalence of categories and `braided` makes its functor braided
  monoidal (hence symmetric monoidal, both sides being symmetric);
* it is `S`-linear on morphisms (`sLinear`);
* on special fibres it is the identity of the ordinary flat connection: an `A`-linear
  isomorphism `fiberIso` to the original module, natural modulo `h`, under which modulo
  `h`, `D^y_j = ∑ᵢ ∂_{q,j}^y(xᵢ) D^x_i` (chain rule; `∂_{q,j}^y(xᵢ)` reduces to
  `∂xᵢ/∂y_j`);
* at every finite precision it is the change of frame of the finite logarithms of
  Lemma 9.4.2 (`IsLogFrameChange`), compatibly with the unit and tensor maps of the
  braided functor (`PrecUnit`, `PrecTensor`);
* it is the same-crystal transport on the completed factors (`MixedTransport`): the
  integral comparisons on complete `q`-PD tests realize both dilations, are natural in
  the test, and have bounded diagonal evaluation `precIso`. -/
structure CanonicalFrameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) where
  /-- The equivalence `𝒬_x(R) ≃ 𝒬_y(R)`. -/
  equiv : QObj F ≌ QObj F'
  /-- Its functor is braided monoidal. -/
  braided : equiv.functor.Braided
  /-- Its functor is `S`-linear on morphisms. -/
  sLinear : ∀ {X Y : QObj F} (s : S) (u : X ⟶ Y),
    equiv.functor.map (QObj.smulHom s u) = QObj.smulHom s (equiv.functor.map u)
  /-- The identification of underlying modules. -/
  fiberIso : ∀ X : QObj F, (equiv.functor.obj X).M ≃ₗ[Ah(R)] X.M
  /-- The chain rule modulo `h`. -/
  chainRule : ∀ (X : QObj F) (j : Fin d') (v : (equiv.functor.obj X).M),
    fiberIso X ((equiv.functor.obj X).conn.D j v) -
        ∑ i : Fin d, F'.lift.partialOp j (F.lift.t i) • X.conn.D i (fiberIso X v) ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)
  /-- `fiberIso` is natural modulo `h`. -/
  fiberIso_natural : ∀ {X Y : QObj F} (u : X ⟶ Y) (v : (equiv.functor.obj X).M),
    fiberIso Y ((equiv.functor.map u).f v) - u.f (fiberIso X v) ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) Y.M)
  /-- The identifications at precision `h^m` with `(m+1)!` inverted. -/
  precIso : ∀ (m : ℕ) (X : QObj F),
    QObj.precTensor R m (equiv.functor.obj X).M ≃ₗ[Bm(R, m)] QObj.precTensor R m X.M
  /-- At finite precision the change of frame is that of the finite logarithms. -/
  isLog : IsLogFrameChange F F' equiv.functor fiberIso precIso
  /-- At every finite precision `precIso` is compatible with the unit and tensor maps
  of the braided functor (used on the open part and the overlap, (9.5.2)). -/
  prec_monoidal : letI := braided
    ∀ m, PrecUnit equiv.functor m (precIso m) ∧ PrecTensor equiv.functor m (precIso m)
  /-- The completed comparison on `q`-PD tests (integral, including at `2`) has bounded
  diagonal evaluation `precIso` ((9.5.1)–(9.5.2)). -/
  mixed : MixedTransport F F' equiv.functor precIso

section Sec9hMixed

open TauCeti

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private def sec9h_eta (a : A →+* B) (M : ModuleCat.{0} A) :=
  (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app M

/-- Extend a semilinear map on generators. -/
private def sec9h_extend {a : A →+* B} {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    (u : M ⟶ (ModuleCat.restrictScalars a).obj N) : (ModuleCat.extendScalars a).obj M ⟶ N :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).homEquiv M N).symm u

private theorem sec9h_extend_eta {a : A →+* B} {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    (u : M ⟶ (ModuleCat.restrictScalars a).obj N) (v : M) :
    sec9h_extend u (sec9h_eta a M v) = u v := by
  exact congrArg (fun f : M ⟶ (ModuleCat.restrictScalars a).obj N => f v)
    (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).homEquiv M N).apply_symm_apply u)

private def sec9h_push (a : A →+* B) (g : B →+* C) (M : ModuleCat.{0} A) :
    (ModuleCat.extendScalars a).obj M ⟶
      (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars (g.comp a)).obj M) :=
  sec9h_extend (a := a)
    (N := (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars (g.comp a)).obj M))
    (sec9h_eta (g.comp a) M)

private theorem sec9h_push_eta (a : A →+* B) (g : B →+* C) (M : ModuleCat.{0} A) (v : M) :
    sec9h_push a g M (sec9h_eta a M v) = sec9h_eta (g.comp a) M v :=
  sec9h_extend_eta (a := a)
    (N := (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars (g.comp a)).obj M))
    (sec9h_eta (g.comp a) M) v

private theorem sec9h_exists_push (a : A →+* B) (g : B →+* C) (r : A →+* C)
    (hr : g.comp a = r) (M : ModuleCat.{0} A) :
    ∃ w : (ModuleCat.extendScalars a).obj M ⟶
        (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars r).obj M),
      ∀ v, w (sec9h_eta a M v) = sec9h_eta r M v := by
  subst r
  exact ⟨sec9h_push a g M, sec9h_push_eta a g M⟩

private theorem sec9h_lift_eta [Algebra A B] (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    (l : M ⟶ (ModuleCat.restrictScalars (algebraMap A B)).obj N) :
    ∃ u : ModuleCat.of B (B ⊗[A] M) ⟶ N, ∀ v : M, u ((1 : B) ⊗ₜ[A] v) = l v := by
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : M →ₗ[A] N := l.hom
  exact ⟨ModuleCat.ofHom (f.liftBaseChange B), fun v => f.liftBaseChange_one_tmul B v⟩

private theorem sec9h_algebra_push [Algebra A B] (k : B →+* C) (r : A →+* C)
    (hr : k.comp (algebraMap A B) = r) (M : ModuleCat.{0} A) :
    ∃ u : ModuleCat.of B (B ⊗[A] M) ⟶
        (ModuleCat.restrictScalars k).obj ((ModuleCat.extendScalars r).obj M),
      ∀ v : M, u ((1 : B) ⊗ₜ[A] v) = sec9h_eta r M v := by
  subst r
  exact sec9h_lift_eta (B := B) M
    ((ModuleCat.restrictScalars k).obj ((ModuleCat.extendScalars (k.comp (algebraMap A B))).obj M))
    (sec9h_eta (k.comp (algebraMap A B)) M)

private theorem sec9h_prec_push (m : ℕ) (k : Bm(R, m) →+* C) (r : Ah(R) →+* C)
    (hr : k.comp (precMap R m) = r) (M : ModuleCat.{0} Ah(R)) :
    ∃ u : QObj.precTensor R m M ⟶
        (ModuleCat.restrictScalars k).obj ((ModuleCat.extendScalars r).obj M),
      ∀ v, u (QObj.precOf m v) = sec9h_eta r M v :=
  sec9h_algebra_push k r (by
    rw [IsScalarTower.algebraMap_eq Ah(R) Am(R, m) Bm(R, m)]
    exact hr) M

variable {p : ℕ} [Fact p.Prime] {F : ZFrame d R}

private theorem sec9h_swap {T : PDTest p} {a b : Ah(R) →+* T.B} (c : Endpoints T F F a b) :
    Endpoints T F F b a :=
  ⟨c.second, c.first, fun r => by rw [← neg_sub]; exact neg_mem (c.agree r), c.y, c.x⟩

private def sec9h_gen (a : A →+* B) (M : ModuleCat.{0} A) (v : M) :
    (ModuleCat.extendScalars a).obj M := sec9h_eta a M v

private theorem sec9h_ext {a : A →+* B} {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    {u v : (ModuleCat.extendScalars a).obj M ⟶ N}
    (h : ∀ m : M, u (sec9h_gen a M m) = v (sec9h_gen a M m)) : u = v :=
  ModuleCat.ExtendScalars.hom_ext h

/-- Integral coefficients for the Taylor sum, normalized on the diagonal and
functorial in the test. The linear extension must invert on reversing the pair
and intertwine a dilation in its second endpoint. -/
private structure Sec9hTaylor (F : ZFrame d R) (p : ℕ) [Fact p.Prime] where
  Γ : ∀ (T : PDTest p) (a b : Ah(R) →+* T.B) (_ : Endpoints T F F a b), (Fin d → ℕ) → T.B
  diag : ∀ (T : PDTest p) a (c : Endpoints T F F a a) ν, Γ T a a c ν = if ν = 0 then 1 else 0
  change : ∀ (T : PDTest p) a b (c : Endpoints T F F a b) (U : PDTest p) (f : T.B →+* U.B),
    DeltaRing.IsDeltaMap p f → T.J ≤ U.J.comap f →
      ∀ (c' : Endpoints U F F (f.comp a) (f.comp b)) ν, f (Γ T a b c ν) = Γ U _ _ c' ν
  τ : ∀ (T : PDTest p) (a b : Ah(R) →+* T.B) (_ : Endpoints T F F a b) (X : QObj F),
    (ModuleCat.extendScalars b).obj X.M ⟶ (ModuleCat.extendScalars a).obj X.M
  eval : ∀ (T : PDTest p) a b (c : Endpoints T F F a b) (X : QObj F) (v : X.M),
    τ T a b c X (sec9h_gen b X.M v) = testTaylorSum X T a c.first (Γ T a b c) v
  inverse : ∀ (T : PDTest p) a b (c : Endpoints T F F a b) (X : QObj F) (v : X.M),
    τ T b a (sec9h_swap c) X (τ T a b c X (sec9h_gen b X.M v)) = sec9h_gen b X.M v
  dilation : ∀ (T : PDTest p) a b (c : Endpoints T F F a b) (X : QObj F) i
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (v : X.M),
    τ T a _ c' X (sec9h_gen (b.comp (F.lift.shift i).toRingHom) X.M v) =
      τ T a b c X (sec9h_gen b X.M (X.conn.dilation i v))

private theorem sec9h_taylor_natural (t : Sec9hTaylor F p) (T : PDTest p) (a b : Ah(R) →+* T.B)
    (c : Endpoints T F F a b) {X Y : QObj F} (u : X ⟶ Y) (v : X.M) :
    (ModuleCat.extendScalars a).map (ModuleCat.ofHom u.f) (t.τ T a b c X (sec9h_gen b X.M v)) =
      t.τ T a b c Y (sec9h_gen b Y.M (u.f v)) := by
  rw [t.eval, t.eval]
  exact testTaylorSum_natural u c.first _ v

private def sec9h_taylor_iso (t : Sec9hTaylor F p) (T : PDTest p) (a b : Ah(R) →+* T.B)
    (c : Endpoints T F F a b) :
    QObj.forget F ⋙ ModuleCat.extendScalars b ≅ QObj.forget F ⋙ ModuleCat.extendScalars a :=
  NatIso.ofComponents (fun X =>
    { hom := t.τ T a b c X
      inv := t.τ T b a (sec9h_swap c) X
      hom_inv_id := sec9h_ext (a := b) (M := X.M) (t.inverse T a b c X)
      inv_hom_id := sec9h_ext (a := a) (M := X.M) (t.inverse T b a (sec9h_swap c) X) })
    (fun {X _} u => sec9h_ext (a := b) (M := X.M) (fun v => (sec9h_taylor_natural t T a b c u v).symm))

/-- A normalized integral coaction yields all the mixed data for the identity.
At coincident endpoints no rational denominator is needed. -/
private theorem sec9h_mixed_of_taylor (F : ZFrame d R)
    (t : ∀ (p : ℕ) [Fact p.Prime], Sec9hTaylor F p) :
    MixedTransport F F (𝟭 _) (fun _ _ => LinearEquiv.refl _ _) := by
  intro p hp
  refine ⟨sec9h_taylor_iso (t p), ?_, ?_⟩
  · intro T a b c X
    refine ⟨(t p).dilation T a b c X, ?_, ?_⟩
    · intro i c' v
      exact (t p).dilation T b a (sec9h_swap c) X i (sec9h_swap c') v
    · intro U f hf hJ c'
      refine ⟨sec9h_push a f X.M, sec9h_push_eta a f X.M, fun v => ?_⟩
      change sec9h_push a f X.M ((t p).τ T a b c X (sec9h_gen b X.M v)) =
        (t p).τ U _ _ c' X (sec9h_gen (f.comp b) X.M v)
      rw [(t p).eval, (t p).eval]
      exact testTaylorSum_map (𝟙 X) c.first f c'.first ((t p).change T a b c U f hf hJ c')
        (sec9h_push a f X.M) (sec9h_push_eta a f X.M) v
  · intro m _ L C ι r
    obtain ⟨T, a, c, g, k, hg, hk, hi⟩ := exists_self_diagonal_test F p m
    refine ⟨T, a, a, c, g, k, hg, hg, hk, ⟨0, fun z => ?_⟩, ?_⟩
    · rw [pow_zero, one_mul]
      exact hi z
    · intro X M
      obtain ⟨w, hw⟩ := sec9h_exists_push a g r hg X.M
      obtain ⟨u, hu⟩ := sec9h_prec_push m k r hk X.M
      refine ⟨w, u, hw, hu, fun v => ?_⟩
      have hd := ((t p).eval T a a c X v).trans
        (testTaylorSum_diagonal X c.first ((t p).diag T a c) v)
      exact (congrArg w hd).trans ((hw v).trans (hu v).symm)

end Sec9hMixed

section Sec9hDilation

variable {A B : Type} [CommRing A] [CommRing B]

private theorem sec9h_gen_smul (a : A →+* B) (M : ModuleCat.{0} A) (x : A) (v : M) :
    sec9h_gen a M (x • v) = a x • sec9h_gen a M v :=
  (sec9h_eta a M).hom.map_smul x v

/-- Extend a semilinear equivalence over its graph. Surjectivity of the
scalar shift gives semilinearity of the inverse with the endpoints reversed. -/
private theorem sec9h_graph_component (a : A →+* B) (s : A →+* A) (hs : Function.Surjective s)
    (M : ModuleCat.{0} A) (G : M →+ M) (hG : Function.Bijective G)
    (hl : ∀ r v, G (r • v) = s r • G v) :
    ∃ e : (ModuleCat.extendScalars (a.comp s)).obj M ≅ (ModuleCat.extendScalars a).obj M,
      ∀ v : M, e.hom (sec9h_gen (a.comp s) M v) = sec9h_gen a M (G v) := by
  let b := a.comp s
  let H := AddEquiv.ofBijective G hG
  let t : M ⟶ (ModuleCat.restrictScalars b).obj ((ModuleCat.extendScalars a).obj M) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars b).obj ((ModuleCat.extendScalars a).obj M))
      { ((sec9h_eta a M).hom.toAddMonoidHom.comp G) with
        map_smul' := fun r v => by
          change sec9h_gen a M (G (r • v)) = b r • sec9h_gen a M (G v)
          rw [hl, sec9h_gen_smul]
          rfl }
  let u : M ⟶ (ModuleCat.restrictScalars a).obj ((ModuleCat.extendScalars b).obj M) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars a).obj ((ModuleCat.extendScalars b).obj M))
      { ((sec9h_eta b M).hom.toAddMonoidHom.comp H.symm.toAddMonoidHom) with
        map_smul' := fun r v => by
          obtain ⟨x, rfl⟩ := hs r
          have hx : H.symm (s x • v) = x • H.symm v := by
            apply H.injective
            rw [H.apply_symm_apply, show H (x • H.symm v) = s x • H (H.symm v) from hl _ _,
              H.apply_symm_apply]
          change sec9h_gen b M (H.symm (s x • v)) = a (s x) • sec9h_gen b M (H.symm v)
          rw [hx, sec9h_gen_smul]
          rfl }
  have ht (v : M) : sec9h_extend t (sec9h_gen b M v) = sec9h_gen a M (H v) :=
    sec9h_extend_eta t v
  have hu (v : M) : sec9h_extend u (sec9h_gen a M v) = sec9h_gen b M (H.symm v) :=
    sec9h_extend_eta u v
  refine ⟨⟨sec9h_extend t, sec9h_extend u, sec9h_ext ?_, sec9h_ext ?_⟩, ht⟩
  · intro v
    change sec9h_extend u (sec9h_extend t (sec9h_gen b M v)) = sec9h_gen b M v
    rw [ht, hu, H.symm_apply_apply]
  · intro v
    change sec9h_extend t (sec9h_extend u (sec9h_gen a M v)) = sec9h_gen a M v
    rw [hu, ht, H.apply_symm_apply]

private theorem sec9h_shift_surj (F : ZFrame d R) (i : Fin d) :
    Function.Surjective (F.lift.shift i).toRingHom := by
  intro y
  obtain ⟨x, hx⟩ := ((QConnection.unit F).dilation_bijective i).surjective y
  refine ⟨x, ?_⟩
  change x + algebraMap S Ah(R) h * F.lift.t i * F.lift.partialOp i x = y at hx
  rw [F.lift.partial_difference, add_sub_cancel] at hx
  exact hx

/-- On a single dilation graph the comparison is already determined, without
constructing the Taylor coefficients for arbitrary pairs. -/
private theorem sec9h_graph_iso (F : ZFrame d R) (a : Ah(R) →+* B) (i : Fin d) :
    let b := a.comp (F.lift.shift i).toRingHom
    ∃ e : QObj.forget F ⋙ ModuleCat.extendScalars b ≅ QObj.forget F ⋙ ModuleCat.extendScalars a,
      ∀ (X : QObj F) (v : X.M), e.hom.app X (sec9h_gen b X.M v) =
        sec9h_gen a X.M (X.conn.dilation i v) := by
  intro b
  let hgraph := fun (X : QObj F) =>
    have : Module.Finite Ah(R) X.M := X.finite
    sec9h_graph_component a _ (sec9h_shift_surj F i) X.M (X.conn.dilation i)
      (X.conn.dilation_bijective i) (X.conn.dilation_smul i)
  choose e he using hgraph
  refine ⟨NatIso.ofComponents e ?_, he⟩
  intro X Y u
  refine sec9h_ext (a := b) (M := X.M) fun v => ?_
  have hd : u.f (X.conn.dilation i v) = Y.conn.dilation i (u.f v) := by
    let c := algebraMap S Ah(R) h * F.lift.t i
    change u.f (v + c • X.conn.D i v) = u.f v + c • Y.conn.D i (u.f v)
    rw [map_add, map_smul, u.horizontal]
  exact (he Y (u.f v)).trans ((congrArg (sec9h_gen a Y.M) hd.symm).trans
    (congrArg ((ModuleCat.extendScalars a).map (ModuleCat.ofHom u.f)) (he X v).symm))

/-- Applying a coordinate shift preserves the endpoint conditions. -/
private theorem sec9h_shift_endpoint {p : ℕ} [Fact p.Prime] {T : PDTest p}
    {F : ZFrame d R} {a b : Ah(R) →+* T.B} (c : Endpoints T F F a b) (i : Fin d) :
    Endpoints T F F a (b.comp (F.lift.shift i).toRingHom) := by
  refine ⟨c.first, ?_, ?_, c.x, ?_⟩
  · exact (congrArg b ((F.lift.shift i).commutes _)).trans c.second
  · intro r
    have hb : b (algebraMap S Ah(R) h) ∈ T.J := by
      change b (algebraMap S Ah(R) (Polynomial.X - 1)) ∈ T.J
      rw [map_sub, map_one, map_sub, map_one, c.second]
      exact T.base
    have hd : b (F.lift.shift i r) - b r ∈ T.J := by
      rw [← map_sub, ← F.lift.partial_difference, map_mul, map_mul]
      exact T.J.mul_mem_right _ (T.J.mul_mem_right _ hb)
    change a r - b (F.lift.shift i r) ∈ T.J
    rw [← sub_sub_sub_cancel_right (a r) (b (F.lift.shift i r)) (b r)]
    exact T.J.sub_mem (c.agree r) hd
  · intro j
    change TauCeti.DeltaRing.delta p (b (F.lift.shift i (F.lift.t j))) = 0
    rw [F.lift.shift_t]
    split
    · rw [map_mul, c.second, TauCeti.DeltaRing.delta_mul, c.y, T.toric]
      simp only [mul_zero, add_zero]
    · exact c.y j

end Sec9hDilation

section Sec9hIdentity

/-- In one frame the Jackson matrix of coordinate derivatives is the identity. -/
private theorem sec9h_jackson_delta (F : ZFrame d R) (i j : Fin d) :
    F.lift.partialOp j (F.lift.t i) = if i = j then 1 else 0 := by
  split
  · subst i
    exact sec9h_partial_t F j
  · rename_i hne
    apply F.lift.ht_regular j
    beta_reduce
    rw [F.lift.partial_difference, F.lift.shift_t, ite_eq_right hne, sub_self, mul_zero]

private theorem sec9h_self_chainRule (F : ZFrame d R) (X : QObj F) (j : Fin d) (v : X.M) :
    X.conn.D j v - ∑ i : Fin d, F.lift.partialOp j (F.lift.t i) • X.conn.D i v ∈
      (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M) := by
  simp only [sec9h_jackson_delta, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self, Submodule.zero_mem]

private theorem sec9h_self_monoidal (F : ZFrame d R) (m : ℕ) :
    PrecUnit (𝟭 (QObj F)) m (fun _ => LinearEquiv.refl _ _) ∧
      PrecTensor (𝟭 (QObj F)) m (fun _ => LinearEquiv.refl _ _) := by
  refine ⟨rfl, ?_⟩
  intro X Y v w
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).eq_symm_apply.mpr
    rfl

/-- The logarithmic chain rule uses only the coordinate values of the ordinary
partials. The transition maps both send the coefficient of a generator to one. -/
private theorem sec9h_self_log (F : ZFrame d R)
    (hδ : ∀ (m : ℕ) (j i : Fin d),
      precPartial F m j (precMap R m (F.lift.t i)) = if i = j then 1 else 0) :
    IsLogFrameChange F F (𝟭 _) (fun _ => LinearEquiv.refl _ _)
      (fun _ _ => LinearEquiv.refl _ _) := by
  refine ⟨?_, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro m X j w
    simp only [hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · intro m X v
    simp only [LinearEquiv.refl_apply, sub_self, Submodule.zero_mem]
  · intro m X v
    exact (congrArg (fun b : Bt(R, m) => b ⊗ₜ[Ah(R)] v) ((map_one (precNext R m)).trans
      (map_one (precWiden R m)).symm))

private theorem sec9h_self_of_mixed (F : ZFrame d R)
    (hδ : ∀ (m : ℕ) (j i : Fin d),
      precPartial F m j (precMap R m (F.lift.t i)) = if i = j then 1 else 0)
    (hmix : MixedTransport F F (𝟭 _) (fun _ _ => LinearEquiv.refl _ _)) :
    Nonempty (CanonicalFrameChange F F) := by
  exact ⟨{
    equiv := CategoryTheory.Equivalence.refl
    braided := inferInstanceAs (𝟭 (QObj F)).Braided
    sLinear := fun _ _ => rfl
    fiberIso := fun _ => LinearEquiv.refl _ _
    chainRule := sec9h_self_chainRule F
    fiberIso_natural := fun _ _ => by
      simp only [CategoryTheory.Equivalence.refl_functor, Functor.id_map, LinearEquiv.refl_apply,
        sub_self, Submodule.zero_mem]
    precIso := fun _ _ => LinearEquiv.refl _ _
    isLog := sec9h_self_log F hδ
    prec_monoidal := sec9h_self_monoidal F
    mixed := hmix }⟩

end Sec9hIdentity

section Sec9hZero

/-- With no coordinates, formal étaleness forces every comparison to be diagonal. -/
private def sec9h_taylor_zero (F : ZFrame 0 R) (p : ℕ) [Fact p.Prime] : Sec9hTaylor F p where
  τ T a b c X := eqToHom (congrArg (fun r => (ModuleCat.extendScalars r).obj X.M)
    (c.eq_of_coordinates (fun i => Fin.elim0 i)).symm)
  Γ _ _ _ _ ν := if ν = 0 then 1 else 0
  diag _ _ _ _ := rfl
  change _ _ _ _ _ f _ _ _ ν := by
    split
    · exact map_one f
    · exact map_zero f
  inverse T a b c X v := by
    obtain rfl := c.eq_of_coordinates (fun i => Fin.elim0 i)
    rfl
  eval T a b c X v := by
    obtain rfl := c.eq_of_coordinates (fun i => Fin.elim0 i)
    exact (testTaylorSum_diagonal X c.first (Γ := fun ν => if ν = 0 then 1 else 0)
      (fun _ => rfl) v).symm
  dilation _ _ _ _ _ i := Fin.elim0 i

private theorem sec9h_mixed_zero (F : ZFrame 0 R) :
    MixedTransport F F (𝟭 _) (fun _ _ => LinearEquiv.refl _ _) :=
  sec9h_mixed_of_taylor F (sec9h_taylor_zero F)

private theorem sec9h_self_zero (F : ZFrame 0 R) : Nonempty (CanonicalFrameChange F F) :=
  sec9h_self_of_mixed F (fun _ j => Fin.elim0 j) (sec9h_mixed_zero F)

end Sec9hZero

private def sec9h_taylor (F : ZFrame d R) (p : ℕ) [Fact p.Prime] : Sec9hTaylor F p where
  Γ := pdTaylorCoeff
  diag := pdTaylorCoeff_diag
  change T a b c U f hf _ c' := pdTaylorCoeff_change T a b c U f hf c'
  τ := pdTaylorTransport
  eval _ _ _ c := pdTaylorTransport_eval c
  inverse _ _ _ c := pdTaylorTransport_inverse c (sec9h_swap c)
  dilation _ _ _ c := pdTaylorTransport_dilation c

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Non-vacuity witness for `CanonicalFrameChange`: the
identity of `𝒬_x(R)` is a canonical change from `x` to itself, since
`∂_{q,j}(xᵢ) = δᵢⱼ` and `∂ⱼ(xᵢ) = δᵢⱼ`. -/
theorem nonempty_canonicalFrameChange_self (F : ZFrame d R) :
    Nonempty (CanonicalFrameChange F F) := by
  exact sec9h_self_of_mixed F (fun m j => (precPartial_spec F m j).2)
    (sec9h_mixed_of_taylor F (sec9h_taylor F))

/-- Paper: ADII Theorem 9.4.1 (Conjecture 7.5 with quasi-nilpotent special fibre), p. 28.
For two étale frames `x, y` of `R` there is a canonical symmetric monoidal equivalence
`𝒬_x(R) ≃ 𝒬_y(R)`. The construction is integral, including at the prime 2.
Forward proof: `Masullo.ArithmeticDeformations.II.Sec9` (§9.5). -/
theorem exists_frameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) :
    Nonempty (CanonicalFrameChange F F') := by
  sorry

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. For three frames the canonical equivalences have natural
composition isomorphisms `c : Φ_{yz} ∘ Φ_{xy} ≅ Φ_{xz}` satisfying the associativity
condition for four frames. The isomorphisms `c` are monoidal, reduce to the composite
identification of special fibres modulo `h`, and at every finite precision intertwine
the composite of the logarithmic identifications `precIso`.
Forward proof: `Masullo.ArithmeticDeformations.II.Sec9` (§9.5, the triple-envelope
cocycle (9.5.1)). -/
theorem exists_frameChange_cocycle (R : Type) [CommRing R] :
    ∃ (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
      (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor),
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        letI := (Φ F₁ F₂).braided
        letI := (Φ F₂ F₃).braided
        letI := (Φ F₁ F₃).braided
        NatTrans.IsMonoidal (c F₁ F₂ F₃).hom) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
          (X : QObj F₁) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).fiberIso X (((c F₁ F₂ F₃).hom.app X).f v) -
            (Φ F₁ F₂).fiberIso X ((Φ F₂ F₃).fiberIso ((Φ F₁ F₂).equiv.functor.obj X) v) ∈
          (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) (m : ℕ)
          (X : QObj F₁)
          (w : QObj.precTensor R m
            ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).precIso m X (QObj.precTensorMap m ((c F₁ F₂ F₃).hom.app X).f w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) w)) ∧
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : QObj F₁),
        ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
            (Φ F₁ F₄).equiv.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
              (Φ F₁ F₄).equiv.functor.obj X) := by
  sorry

section Sec9hTranslation

open TauCeti in
/-- At 2, a single map cannot be a toric endpoint for both the polynomial
frame and the translation unless it kills the coordinate. -/
private theorem sec9h_translated_diagonal_two {T : PDTest 2}
    {G : ZFrame 1 (MvPolynomial (Fin 1) ℤ)}
    (hG : G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1)
    {a : Ah(MvPolynomial (Fin 1) ℤ) →+* T.B}
    (c : Endpoints T (ZFrame.polynomial 1) G a a) :
    a ((ZFrame.polynomial 1).lift.t 0) = 0 := by
  let x := a ((ZFrame.polynomial 1).lift.t 0)
  have hx : DeltaRing.delta 2 x = 0 := c.x 0
  have hy : DeltaRing.delta 2 (x + 1) = 0 := by
    have ht : G.lift.t 0 = (ZFrame.polynomial 1).lift.t 0 + 1 := by
      rw [EtaleFrame.t, EtaleFrame.t, ZFrame.lift_g_X, ZFrame.lift_g_X, hG,
        TensorProduct.tmul_add, Algebra.TensorProduct.one_def.symm, map_add, map_one]
      rfl
    have he : a (G.lift.t 0) = x + 1 :=
      (congrArg a ht).trans ((map_add a _ 1).trans (congrArg (x + ·) (map_one a)))
    rw [← he]
    exact c.y 0
  have hφ := map_add (DeltaRing.frobenius 2 T.B) x 1
  simp only [map_one, DeltaRing.frobenius_apply, hx, hy, mul_zero, add_zero, add_sq,
    one_pow, mul_one] at hφ
  apply T.preg.left
  beta_reduce
  rw [mul_zero]
  change ((2 : ℕ) : T.B) * x = 0
  rw [Nat.cast_ofNat]
  exact add_left_cancel ((add_right_cancel hφ).trans (add_zero _).symm)

/-- The two opposite translations give inverse changes of polynomial coordinate. -/
private theorem sec9h_translated_frame :
    ∃ G : ZFrame 1 (MvPolynomial (Fin 1) ℤ),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + 1
  let g : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - 1
  have hgf : g.comp f = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one,
      sub_add_cancel, AlgHom.id_apply]
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one,
      add_sub_cancel_right, AlgHom.id_apply]
  have hf : Function.Bijective f := Function.bijective_iff_has_inverse.mpr
    ⟨g, AlgHom.congr_fun hgf, AlgHom.congr_fun hfg⟩
  exact ⟨⟨f, RingHom.Etale.of_bijective hf⟩, MvPolynomial.aeval_X _ _⟩

/-- The Leibniz rule on the coordinate detects a zero module if a direction vanishes. -/
private theorem sec9h_D_ne_zero {F : ZFrame d R} (X : QObj F) [Nontrivial X.M]
    (i : Fin d) : X.conn.D i ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : X.M)
  have hD := X.conn.leibniz i (F.lift.t i) v
  rw [h0, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, sec9h_partial_t, one_smul,
    smul_zero, add_zero] at hD
  exact hv hD.symm

/-- All the nonvanishing assertions on the line follow from the underlying
module and precision identifications, independently of the change chosen. -/
private theorem sec9h_line_nonvanishing
    {G : ZFrame 1 (MvPolynomial (Fin 1) ℤ)}
    (Φ : CanonicalFrameChange (ZFrame.polynomial 1) G) :
    let U := QObj.unit (ZFrame.polynomial 1)
    Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2
        (1 : Ah(MvPolynomial (Fin 1) ℤ))) ≠ 0 := by
  intro U
  have : Nontrivial U.M := qObj_witness.1
  have ht := (Φ.fiberIso U).symm.injective.nontrivial
  exact ⟨ht, sec9h_D_ne_zero _ 0, (map_ne_zero_iff _ (Φ.precIso 2 U).symm.injective).mpr
    QObj.precTensor_witness.2⟩

/-- For the explicit translation it remains to construct the equivalence on all
objects. Its behavior on the unit and at precision two requires no further choices. -/
private theorem sec9h_line_of_translation
    (hΦ : Nonempty (CanonicalFrameChange (ZFrame.polynomial 1) sec9h_translated_frame.choose)) :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := QObj.unit F
    ∃ (G : ZFrame 1 R) (Φ : CanonicalFrameChange F G),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (letI := Φ.braided
       PrecUnit Φ.equiv.functor 2 (Φ.precIso 2) ∧
       PrecTensor Φ.equiv.functor 2 (Φ.precIso 2)) ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2 (1 : Ah(R))) ≠ 0 := by
  obtain ⟨Φ⟩ := hΦ
  obtain ⟨ht, hD, hne⟩ := sec9h_line_nonvanishing Φ
  exact ⟨_, Φ, sec9h_translated_frame.choose_spec, ht, hD, Φ.prec_monoidal 2, hne⟩

end Sec9hTranslation

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, with Example 9.5.1, p. 30. Joint witness on the
polynomial line `R = ℤ[x]` for a change to the translated frame `y = x + 1`: there is a
canonical change of frame `Φ` such that `Φ` of the unit is nontrivial with nonzero
operator `D₀`, `precIso 2` is compatible with the unit and tensor maps of the braided
functor, and `precIso 2` inverts `1 ⊗ 1` to a nonzero element. -/
theorem frameChange_line_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := QObj.unit F
    ∃ (G : ZFrame 1 R) (Φ : CanonicalFrameChange F G),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      Nontrivial (Φ.equiv.functor.obj U).M ∧
      (Φ.equiv.functor.obj U).conn.D 0 ≠ 0 ∧
      (letI := Φ.braided
       PrecUnit Φ.equiv.functor 2 (Φ.precIso 2) ∧
       PrecTensor Φ.equiv.functor 2 (Φ.precIso 2)) ∧
      (Φ.precIso 2 U).symm (QObj.precOf (M := U.M) 2 (1 : Ah(R))) ≠ 0 := by sorry

/-- Paper: ADII §9.4 and Lemma 9.4.2, p. 28. Joint witness for the operations of `𝒬_x(R)`
on a one-variable frame over a nontrivial `R`: on the unit object, the dilation moves
the coordinate `x` (`γx = qx`); the tensor operator is nonzero on `x ⊗ x`; the tensor of
identities is the identity on `x ⊗ x`; `h · id` is nonzero on `1 ⊗ x` at precision `h²`;
and the base-changed connection is nonzero on `1 ⊗ x` (`∂_q x = 1`). -/
theorem tensor_line_witness {R : Type} [CommRing R] [Nontrivial R] (F : ZFrame 1 R) :
    let X := QObj.unit F
    let x : X.M := F.lift.t 0
    let t : (X.tensor X).M := x ⊗ₜ[Ah(R)] x
    X.conn.dilation 0 x ≠ x ∧
      (X.tensor X).conn.D 0 t ≠ 0 ∧
      (QObj.tensorHom (𝟙 X) (𝟙 X)).f t = t ∧
      QObj.precTensorMap 2 (QObj.smulHom h (𝟙 X)).f (QObj.precOf 2 x) ≠ 0 ∧
      (QObj.precBaseChange F 2 X).D 0 (QObj.precOf 2 x) ≠ 0 := by
  intro X x t
  refine ⟨sec9h_dilation_t F 0, sec9h_tensorD_tt F 0, rfl, fun h0 => ?_, fun h0 => ?_⟩
  · rw [QObj.precTensorMap_precOf] at h0
    exact sec9h_one_tmul_ht_ne_zero F 0 2 (by omega) h0
  · have h1 := QObj.precBaseChange_tmul F 2 X 0 1 x
    have hD : X.conn.D 0 x = (1 : Ah(R)) := sec9h_partial_t F 0
    rw [sec9h_precJackson_one, TensorProduct.zero_tmul, zero_add, map_one, hD] at h1
    exact sec9h_one_tmul_one_ne_zero F 0 2 (by omega) (h1.symm.trans h0)

end Masullo.ADII.Scholze
