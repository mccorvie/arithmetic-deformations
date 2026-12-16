module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.DividedPowers
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Smooth.Flat

/-! Complete I.3.5.5.1, pp. 107–108. Strengthen the independent displacement
construction of Masullo.ADIV.PrimeComparison.crystallineJets (in
Sec5b_CrystallineForms_Jets) by retaining the augmentation and proving a
nilpotence bound. This extra information allows passage to the factorial
completion. The wedge and displacement calculations below adapt the private
proofs in that file. -/

public section
noncomputable section

namespace Masullo.ADII.Scholze.SpecialComparison.Jets

open TrivSqZeroExt TauCeti
open scoped TensorProduct

universe u

section Wedge

variable {L M T : Type u} [CommRing L] [AddCommGroup M] [Module L M]
    [AddCommGroup T] [Module L T] {n : ℕ}

private def prepend (l : T →ₗ[L] ⋀[L]^n M) :
    T ⊗[L] M →ₗ[L] ⋀[L]^(n+1) M :=
  TensorProduct.lift (LinearMap.mk₂ L (fun t m =>
    ⟨ExteriorAlgebra.ι L m * (l t : ExteriorAlgebra L M), by
      have h : ExteriorAlgebra.ι L m ∈ ⋀[L]^1 M := by
        simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι L) m
      rw [add_comm]
      exact SetLike.mul_mem_graded h (l t).property⟩)
    (fun a b m => Subtype.ext (by simp only [map_add, Submodule.coe_add, mul_add]))
    (fun r t m => Subtype.ext (by simp only [map_smul, Submodule.coe_smul_of_tower,
      mul_smul_comm]))
    (fun t a b => Subtype.ext (by simp only [map_add, Submodule.coe_add, add_mul]))
    (fun r t m => Subtype.ext (by simp only [map_smul, Submodule.coe_smul_of_tower,
      smul_mul_assoc])))

private theorem prepend_apply (l : T →ₗ[L] ⋀[L]^n M) (t : T)
    (w : Fin (n+1) → M) (h : l t = exteriorPower.ιMulti L n (fun i => w i.succ)) :
    prepend l (t ⊗ₜ[L] w 0) = exteriorPower.ιMulti L (n+1) w := by
  apply Subtype.ext
  change ExteriorAlgebra.ι L (w 0) * (l t : ExteriorAlgebra L M) = _
  rw [h, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply]
  rfl

end Wedge

section Extension

variable {S L T : Type u} [CommRing S] [CommRing L] [CommRing T]
    [Algebra S L] [Algebra L T] [Algebra S T] [IsScalarTower S L T]

local notation "Ω" => KaehlerDifferential S L
local notation "M" => T ⊗[L] Ω
local notation "J" => TrivSqZeroExt T M
local notation "D" => KaehlerDifferential.D S L

private instance tensorCentral : IsCentralScalar T M := by
  constructor
  intro r z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | tmul t m =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact congrArg (fun a => a ⊗ₜ[L] m) (mul_comm t r)

private def displaced : L →ₐ[S] J where
  toFun x := ⟨algebraMap L T x, 1 ⊗ₜ[L] D x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change (1 : T) ⊗ₜ[L] D 0 = 0
    rw [map_zero, TensorProduct.tmul_zero])
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change (1 : T) ⊗ₜ[L] D 1 = 0
    rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero])
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (by
    change (1 : T) ⊗ₜ[L] D (x+y) = (1 : T) ⊗ₜ[L] D x + (1 : T) ⊗ₜ[L] D y
    rw [map_add, TensorProduct.tmul_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change (1 : T) ⊗ₜ[L] D (x*y) =
      algebraMap L T x • ((1 : T) ⊗ₜ[L] D y) + MulOpposite.op (algebraMap L T y) • ((1 : T) ⊗ₜ[L] D x)
    rw [op_smul_eq_smul, Derivation.leibniz, TensorProduct.tmul_add, algebraMap_smul, algebraMap_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul])
  commutes' x := TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply S L T x).symm (by
    change (1 : T) ⊗ₜ[L] D (algebraMap S L x) = 0
    rw [Derivation.map_algebraMap, TensorProduct.tmul_zero])

private theorem displaced_mem {z : J} (hz : z.fst ∈ factorialDvdPowIdeal T) :
    z ∈ factorialDvdPowIdeal J := by
  rw [← inl_fst_add_inr_snd_eq z]
  refine Ideal.add_mem _ ((factorialDvdPowIdeal_le_comap (inlHom T M)) hz) ?_
  rw [mem_factorialDvdPowIdeal]
  rintro (_ | _ | n)
  · rw [Nat.factorial_zero, Nat.cast_one]
    exact one_dvd _
  · rw [Nat.factorial_one, Nat.cast_one]
    exact one_dvd _
  · rw [pow_add _ n 2, sq, inr_mul_inr, mul_zero]
    exact dvd_zero _

private theorem displaced_regular [Algebra.Smooth S L]
    (h : ∀ k : ℕ, IsSMulRegular T (k.factorial : T)) (k : ℕ) :
    IsSMulRegular J (k.factorial : J) := by
  have : Module.Flat L Ω := Module.Flat.of_projective
  have ht : IsSMulRegular T (k.factorial : L) := by
    rw [← isSMulRegular_algebraMap_iff T, map_natCast]
    exact h k
  have hm : IsSMulRegular M (k.factorial : L) := ht.rTensor Ω
  rw [← map_natCast (algebraMap L J), isSMulRegular_algebraMap_iff]
  exact fun _ _ e => TrivSqZeroExt.ext (ht (congrArg fst e)) (hm (congrArg snd e))

private theorem displaced_prod {n : ℕ} (v : Fin n → L →ₐ[S] T)
    (l : T →ₗ[L] ⋀[L]^n Ω)
    (hl : ∀ y : Fin n → L, l (∏ i, v i (y i)) = exteriorPower.ιMulti L n (fun i => D (y i)))
    (y : Fin (n+1) → L) :
    let w : Fin (n+1) → L →ₐ[S] J := Fin.cons displaced
      (fun i => (inlAlgHom S T M).comp (v i))
    prepend l (snd (∏ i, w i (y i))) =
      exteriorPower.ιMulti L (n+1) (fun i => D (y i)) := by
  intro w
  let t := ∏ i, v i (y i.succ)
  have h : ∏ i : Fin n, w i.succ (y i.succ) = inl t := by
    change _ = (inlHom T M) (∏ i, v i (y i.succ))
    rw [map_prod]
    rfl
  rw [Fin.prod_univ_succ, h, mul_comm, inl_mul_eq_smul, snd_smul]
  change prepend l (t • ((1 : T) ⊗ₜ[L] D (y 0))) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact prepend_apply l t (fun i => D (y i)) (hl _)

private theorem nilpotent_step {n : ℕ} (p : T →+* L) (hp : RingHom.ker p ^ (2^n) = ⊥) :
    RingHom.ker (p.comp (fstHom T T M).toRingHom) ^ (2^(n+1)) = ⊥ := by
  let f := (fstHom T T M).toRingHom
  have h : RingHom.ker (p.comp f) ^ (2^n) ≤ RingHom.ker f := by
    rw [← RingHom.comap_ker]
    refine (Ideal.le_comap_pow f _).trans ?_
    rw [hp]
    exact le_rfl
  rw [pow_succ, pow_mul, sq]
  refine bot_unique ((Ideal.mul_mono h h).trans ?_)
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hx' : x.fst = 0 := RingHom.mem_ker.mp hx
  have hy' : y.fst = 0 := RingHom.mem_ker.mp hy
  rw [Ideal.mem_bot, ← inl_fst_add_inr_snd_eq x, ← inl_fst_add_inr_snd_eq y,
    hx', hy', inl_zero, zero_add, zero_add, inr_mul_inr]

/-- For each positive vertex choose its own first-order displacement from
vertex zero. All vertices coincide modulo the factorial divisibility ideal.
The target has regular factorials, and the projection to the ordered wedge
reads the product of the independent first-order parts. -/
theorem augmented (S L : Type u) [CommRing S] [CommRing L] [Algebra S L]
    [Algebra.Smooth S L] (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S)) (n : ℕ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra L T) (_ : Algebra S T)
      (_ : IsScalarTower S L T)
      (p : T →+* L) (v : Fin n → L →ₐ[S] T) (l : T →ₗ[L] ⋀[L]^n (KaehlerDifferential S L)),
      RingHom.ker p ^ (2^n) = ⊥ ∧ (∀ x, p (algebraMap L T x) = x) ∧
      (∀ i x, p (v i x) = x) ∧
      (∀ k : ℕ, IsSMulRegular T (k.factorial : T)) ∧
      (∀ i z, v i z - algebraMap L T z ∈ factorialDvdPowIdeal T) ∧
      ∀ y : Fin n → L, l (∏ i, v i (y i)) =
        exteriorPower.ιMulti L n (fun i => KaehlerDifferential.D S L (y i)) := by
  induction n with
  | zero =>
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id _, Fin.elim0,
      (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm.toLinearMap,
      by rw [pow_zero, pow_one]; exact bot_unique fun _ h => h, fun _ => rfl, fun i => Fin.elim0 i,
      fun k => ?_, fun i => Fin.elim0 i, fun y => ?_⟩
    · rw [← map_natCast (algebraMap S L), isSMulRegular_algebraMap_iff]
      exact Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr k))
    · apply (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm_apply_eq.mpr
      rw [exteriorPower.zeroEquiv_ιMulti, Fin.prod_univ_zero]
  | succ n ih =>
    obtain ⟨T, _, _, _, _, p, v, l, hp, hp₀, hpv, ht, hv, hl⟩ := ih
    let U := T ⊗[L] KaehlerDifferential S L
    refine ⟨TrivSqZeroExt T U, inferInstance, inferInstance, inferInstance, inferInstance,
      p.comp (fstHom T T U).toRingHom,
      Fin.cons displaced (fun i => (inlAlgHom S T U).comp (v i)),
      (prepend l).comp ((sndHom T U).restrictScalars L),
      nilpotent_step p hp, hp₀, ?_, displaced_regular ht, ?_, displaced_prod v l hl⟩
    · intro i z
      cases i using Fin.cases with
      | zero => exact hp₀ z
      | succ j => exact hpv j z
    intro i z
    apply displaced_mem
    cases i using Fin.cases with
    | zero =>
      change algebraMap L T z - algebraMap L T z ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    | succ j => exact hv j z

end Extension

end Masullo.ADII.Scholze.SpecialComparison.Jets
