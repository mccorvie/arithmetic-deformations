module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 28, 31–32, and Complete I.3.5.6.1, pp. 110, 114–115.
Detection on the open rings of the arithmetic gluing squares. At each order the
denominator may be any positive integer, including the enlarged factorial used
in the transition between two consecutive orders. -/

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

section Scalars

private theorem hpow_mem_iff (a : Ah(R)) (m : ℕ) :
    a ∈ (hIdeal(Ah(R))) ^ m ↔ ∀ i, i < m → PowerSeries.coeff i (constLiftEquiv R a) = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_dvd_iff (constLiftEquiv R),
    map_pow, (constLiftEquiv_spec R).1, PowerSeries.X_pow_dvd_iff]

private theorem hpow_cancel_nat (F : ZFrame d R) {n : ℕ} (hn : n ≠ 0)
    (m : ℕ) (a : Ah(R)) (ha : (n : Ah(R)) * a ∈ (hIdeal(Ah(R))) ^ m) :
    a ∈ (hIdeal(Ah(R))) ^ m := by
  have := zframe_smooth F
  have : HasUniqueDiv R := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  rw [hpow_mem_iff] at ha ⊢
  intro i hi
  apply (nsmul_eq_zero_iff_right hn).mp
  specialize ha i hi
  rwa [map_mul, map_natCast, PowerSeries.coeff_natCast_mul, ← nsmul_eq_mul] at ha

private theorem localized_mk_eq_zero (F : ZFrame d R) (m n : ℕ) (hn : n ≠ 0) (a : Ah(R)) :
    algebraMap Am(R, m) (Localization.Away (n : Am(R, m))) (Ideal.Quotient.mk _ a) = 0 ↔
      a ∈ (hIdeal(Ah(R))) ^ m := by
  constructor
  · intro ha
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (n : Am(R, m)))] at ha
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := ha
    apply hpow_cancel_nat F (pow_ne_zero k hn)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, Nat.cast_pow]
    exact hk
  · intro ha
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Inverting the factorial at order `m` does not
enlarge the kernel of reduction modulo `h^m`. -/
theorem precMap_eq_zero_iff (F : ZFrame d R) (m : ℕ) (a : Ah(R)) :
    precMap R m a = 0 ↔ a ∈ (hIdeal(Ah(R))) ^ m :=
  localized_mk_eq_zero F m _ (Nat.factorial_ne_zero _) a

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The localized precision rings jointly
detect elements of the completed constant lift. -/
theorem precMap_ext (F : ZFrame d R) {a b : Ah(R)}
    (hab : ∀ m, precMap R m a = precMap R m b) : a = b := by
  apply sub_eq_zero.mp
  apply (constLiftEquiv R).injective
  rw [map_zero]
  apply PowerSeries.ext
  intro i
  rw [map_zero]
  exact (hpow_mem_iff _ (i + 1)).mp ((precMap_eq_zero_iff F _ _).mp
    (by rw [RingHom.map_sub, hab, sub_self])) i (Nat.lt_succ_self i)

end Scalars

section Projective

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

private theorem scalar_of_tmul_eq (l : M →ₗ[A] A) {v w : M}
    (hvw : (1 : B) ⊗ₜ[A] v = (1 : B) ⊗ₜ[A] w) :
    algebraMap A B (l v) = algebraMap A B (l w) := by
  have e := congrArg ((TensorProduct.rid A B).toLinearMap ∘ₗ l.lTensor B) hvw
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, Algebra.smul_def, mul_one] using e

private theorem tmul_eq_iff_of_ker [Module.Finite A M] [Module.Projective A M]
    (t : A) (hk : ∀ a, algebraMap A B a = 0 ↔ t ∣ a) (v w : M) :
    (1 : B) ⊗ₜ[A] v = (1 : B) ⊗ₜ[A] w ↔ v - w ∈ Ideal.span {t} • (⊤ : Submodule A M) := by
  rw [Submodule.ideal_span_singleton_smul]
  constructor
  · intro hvw
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
    have hd (i : Fin n) : t ∣ g (v - w) i := by
      apply (hk _).mp
      rw [map_sub, Pi.sub_apply, map_sub, sub_eq_zero]
      exact scalar_of_tmul_eq ((LinearMap.proj i) ∘ₗ g) hvw
    choose y hy using hd
    have he : g (v - w) = t • y := funext hy
    refine ⟨f y, Submodule.mem_top, ?_⟩
    change t • f y = v - w
    rw [← map_smul, ← he, ← LinearMap.comp_apply, hfg, LinearMap.id_apply]
  · rintro ⟨y, -, hy⟩
    have ht := (hk t).mpr dvd_rfl
    change t • y = v - w at hy
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub, ← hy,
      ← TensorProduct.smul_tmul, Algebra.smul_def, ht, zero_mul, TensorProduct.zero_tmul]

end Projective

namespace QObj

variable {F : ZFrame d R}

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. For either denominator in a transition,
agreement of integral vectors after base change is exactly agreement modulo `h^m`. -/
theorem localized_tmul_eq_iff (X : QObj F) (m n : ℕ) (hn : n ≠ 0) (v w : X.M) :
    (1 : Localization.Away (n : Am(R, m))) ⊗ₜ[Ah(R)] v = 1 ⊗ₜ[Ah(R)] w ↔
      v - w ∈ (hIdeal(Ah(R))) ^ m • (⊤ : Submodule Ah(R) X.M) := by
  have := X.finite
  have := X.projective
  rw [Ideal.span_singleton_pow]
  apply tmul_eq_iff_of_ker
  intro a
  have e := localized_mk_eq_zero F m n hn a
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at e
  exact e

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Equality at the localized precision `m`
detects congruence modulo `h^m` on the integral projective module. -/
theorem precOf_eq_iff (X : QObj F) (m : ℕ) (v w : X.M) :
    precOf m v = precOf m w ↔
      v - w ∈ (hIdeal(Ah(R))) ^ m • (⊤ : Submodule Ah(R) X.M) :=
  X.localized_tmul_eq_iff m _ (Nat.factorial_ne_zero _) v w

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The maps to the localized precision modules
are jointly injective on the underlying module of each object of `𝒬`. -/
theorem precOf_ext (X : QObj F) {v w : X.M}
    (hvw : ∀ m, precOf m v = precOf m w) : v = w := by
  obtain ⟨g, hg⟩ := X.projective.out
  apply hg.injective
  apply Finsupp.ext
  intro i
  exact precMap_ext F fun m =>
    scalar_of_tmul_eq (B := Bm(R, m)) ((Finsupp.lapply i) ∘ₗ g) (hvw m)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A tensor is detected by its images in the
tensor products of the two localized factors over every `B_m`. -/
theorem precTensor_ext (X Y : QObj F) {v w : X.M ⊗[Ah(R)] Y.M}
    (hvw : ∀ m,
      TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M
          (precOf (M := (X ⊗ Y).M) m v) =
        TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M
          (precOf (M := (X ⊗ Y).M) m w)) : v = w :=
  (X ⊗ Y).precOf_ext fun m =>
    (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).injective (hvw m)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Localized base change detects linear maps
into the underlying module of a framed object, with arbitrary source. -/
theorem precTensorMap_ext (Y : QObj F) {M : ModuleCat.{0} Ah(R)} {u v : M →ₗ[Ah(R)] Y.M}
    (huv : ∀ m, precTensorMap m u = precTensorMap m v) : u = v := by
  refine LinearMap.ext fun x => Y.precOf_ext fun m => ?_
  rw [← precTensorMap_precOf, ← precTensorMap_precOf, huv]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Joint faithfulness on horizontal maps. -/
theorem hom_ext_of_prec {X Y : QObj F} {u v : X ⟶ Y}
    (huv : ∀ m, precTensorMap m u.f = precTensorMap m v.f) : u = v :=
  hom_ext (Y.precTensorMap_ext huv)

section BaseChange

variable {M : ModuleCat.{0} Ah(R)}

/-- Addition on integral generators of the precision module. -/
theorem precOf_add (m : ℕ) (v w : M) :
    precOf m (v + w) = precOf m v + precOf m w :=
  TensorProduct.tmul_add _ _ _

/-- Scalar multiplication on integral generators of the precision module. -/
theorem precOf_smul (m : ℕ) (a : Ah(R)) (v : M) :
    precOf m (a • v) = precMap R m a • precOf m v := by
  change (1 : Bm(R, m)) ⊗ₜ[Ah(R)] (a • v) =
    algebraMap Ah(R) Bm(R, m) a • ((1 : Bm(R, m)) ⊗ₜ[Ah(R)] v)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul]

/-- Two linear maps out of the precision module agree if they agree on integral
generators. -/
theorem precTensor_linear_ext {m : ℕ} {P : Type} [AddCommGroup P] [Module Bm(R, m) P]
    {f g : precTensor R m M →ₗ[Bm(R, m)] P}
    (he : ∀ v : M, f (precOf m v) = g (precOf m v)) : f = g := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact (map_smul f b (precOf m v)).trans
      ((congrArg (b • ·) (he v)).trans (map_smul g b (precOf m v)).symm)
  | add x y hx hy =>
    exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. On a generator, precision base change commutes
with the Jackson operator. -/
theorem precBaseChange_precOf (X : QObj F) (m : ℕ) (i : Fin d) (v : X.M) :
    (precBaseChange F m X).D i (precOf m v) = precOf m (X.conn.D i v) := by
  have hL := unit_leibniz F i 1 1
  simp only [smul_eq_mul, mul_one, map_one, one_mul] at hL
  have h0 : F.lift.partialOp i 1 = 0 :=
    add_left_cancel (a := F.lift.partialOp i 1) (by rw [add_zero]; exact hL.symm)
  have h1 : precJackson F m i 1 = 0 := by
    rw [← map_one (precMap R m), precJackson_precMap, h0, map_zero]
  rw [precOf, precBaseChange_tmul, h1, map_one, TensorProduct.zero_tmul, zero_add]
  rfl

/-- Paper: Complete Lemma I.3.4.1.1 and Theorem I.3.5.6.1, pp. 91, 110. Horizontality for
all the finite logarithms implies integral horizontality. -/
theorem horizontal_of_prec_log {X Y : QObj F} (u : X.M →ₗ[Ah(R)] Y.M)
    (hu : ∀ (m : ℕ) (i : Fin d) (w : precTensor R m X.M),
      precTensorMap m u (logOp F m i ((precBaseChange F m X).D i) w) =
        logOp F m i ((precBaseChange F m Y).D i) (precTensorMap m u w))
    (i : Fin d) (v : X.M) : u (X.conn.D i v) = Y.conn.D i (u v) := by
  refine Y.precOf_ext fun m => ?_
  have e := (logOp_horizontal_iff F m (precBaseChange F m X) (precBaseChange F m Y)
    (precTensorMap m u) i).mpr (hu m i) (precOf m v)
  rwa [precBaseChange_precOf, precTensorMap_precOf, precTensorMap_precOf,
    precBaseChange_precOf] at e

end BaseChange

end QObj

end Masullo.ADII.Scholze
