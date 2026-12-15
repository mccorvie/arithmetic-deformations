module

public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Smooth.Basic
import StacksFrontier.RingTheory.Smooth.Lifting

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, p. 31. Detecting functions in the image of
relative Frobenius by square-zero tests. Adjoining roots of all functions
lets us use smooth lifting without choosing local étale coordinates. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateZero

open MvPolynomial TrivSqZeroExt

universe u

section Scaling

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "q" => Ideal.Quotient.mk (rootIdeal p y)
local notation "j" => inlHom U U
local notation "c" => algebraMap Z U

/-- Dual-number scaling at one coordinate acts on each basis vector by
its exponent in that coordinate. -/
theorem root_scaling (hz : (p : Z) = 0) (i : W) :
    ∃ f : U →+* DualNumber U,
      (∀ z, f (c z) = j (c z)) ∧ (∀ x, (f x).fst = x) ∧
      ∀ s, (f (rootBasis p y s)).snd = (s i).val • rootBasis p y s := by
  classical
  let t : TrivSqZeroExt U U := ⟨1, 1⟩
  have ht (n : ℕ) : (t ^ n).fst = 1 ∧ (t ^ n).snd = (n : U) := by
    rw [fst_pow, snd_pow, show t.fst = 1 from rfl, show t.snd = 1 from rfl, one_pow,
      one_pow, one_smul, nsmul_eq_mul, mul_one]
    exact ⟨rfl, rfl⟩
  have ht' : t ^ p = 1 := TrivSqZeroExt.ext (ht p).1
    ((ht p).2.trans ((map_natCast (c) p).symm.trans ((congrArg (c) hz).trans (map_zero _))))
  let z : W → DualNumber U := fun k => if k = i then t else 1
  let b := eval₂Hom ((j).comp (c)) (fun k => j (q (X k)) * z k)
  have hb : rootIdeal p y ≤ RingHom.ker b := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hk : z k ^ p = 1 := by unfold z; split <;> simp only [ht', one_pow]
    apply RingHom.mem_ker.mpr
    dsimp only [b]
    rw [map_sub, map_pow, eval₂Hom_X', mul_pow, hk, mul_one,
      ← map_pow, ← map_pow, rootBasis_mk_X_pow, eval₂Hom_C, RingHom.comp_apply, sub_self]
  let f := Ideal.Quotient.lift (rootIdeal p y) b (fun _ hx => hb hx)
  have fx (k : W) : f (q (X k)) = j (q (X k)) * z k := eval₂Hom_X' _ _ _
  have fc (a : Z) : f (c a) = j (c a) := eval₂Hom_C _ _ a
  refine ⟨f, fc, ?_, ?_⟩
  · have e : ((fstHom U U U).toRingHom.comp f).comp (q) = q := by
      apply MvPolynomial.ringHom_ext
      · intro a
        exact (congrArg TrivSqZeroExt.fst (fc a)).trans rfl
      · intro k
        change (f (q (X k))).fst = _
        rw [fx, fst_mul, inlHom_apply, fst_inl]
        unfold z
        split <;> exact mul_one _
    rintro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun e a
  · intro s
    have e : ∏ k ∈ s.support, z k ^ (s k).val = t ^ (s i).val := by
      rw [Finset.prod_eq_single i, show z i = t from ite_eq_left rfl]
      · exact fun k _ hk => by rw [show z k = 1 from ite_eq_right hk, one_pow]
      · intro hi
        rw [Finsupp.notMem_support_iff.mp hi, ZMod.val_zero, pow_zero]
    have he : f (rootBasis p y s) = j (rootBasis p y s) * t ^ (s i).val := by
      rw [rootBasis_apply_prod, Finsupp.prod, map_prod, map_prod]
      simp only [map_pow, fx, mul_pow, Finset.prod_mul_distrib, e]
    rw [he, DualNumber.snd_mul, inlHom_apply, fst_inl, snd_inl, zero_mul, add_zero, (ht _).2,
      mul_comm, nsmul_eq_mul]

/-- The only elements fixed by all the infinitesimal scalings are scalars. -/
theorem root_constants (hz : (p : Z) = 0) (x : U)
    (h : ∀ f : U →+* DualNumber U, (∀ z, f (c z) = j (c z)) →
      (∀ a, (f a).fst = a) → f x = j x) : x ∈ Set.range (c) := by
  classical
  let b := rootBasis p y
  refine ⟨b.repr x 0, b.ext_elem fun s => ?_⟩
  rw [rootBasis_repr_algebraMap]
  by_cases hs : s = 0
  · rw [hs, Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hs]
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h'
    exact hs (Finsupp.ext h')
  obtain ⟨f, fc, hf, hv⟩ := root_scaling p y hz i
  change ∀ k, (f (b k)).snd = (k i).val • b k at hv
  have he (v : U) : b.repr (f v).snd s = (s i).val • b.repr v s := by
    obtain ⟨w, rfl⟩ := b.repr.symm.surjective v
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, snd_add, Finsupp.add_apply, smul_add, hv, hw]
    | single k a =>
      rw [Module.Basis.repr_symm_single]
      rw [Algebra.smul_def, map_mul, fc, DualNumber.snd_mul, inlHom_apply, fst_inl, snd_inl,
        zero_mul, add_zero, hv, ← Algebra.smul_def, ← Algebra.smul_def, smul_comm a, map_nsmul,
        map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply]
      by_cases hk : s = k
      · rw [hk]
      · rw [Finsupp.single_eq_of_ne hk, smul_zero, smul_zero, smul_zero]
  have ha := he x
  rw [h f fc hf, inlHom_apply, snd_inl, map_zero, Finsupp.zero_apply, nsmul_eq_mul] at ha
  have hl : p.Coprime (s i).val := hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hi)) (ZMod.val_lt _))
  have hc : IsCoprime (p : Z) ((s i).val : Z) := by
    simpa only [Int.cast_natCast, eq_intCast] using hl.isCoprime.map (Int.castRingHom Z)
  rw [hz] at hc
  exact (isCoprime_zero_left.mp hc).mul_left_cancel ((mul_zero _).trans ha)

end Scaling

section Smooth

variable {k R Z T : Type u} [CommRing k] [CommRing R] [CommRing Z] [CommRing T]
  [Algebra k R] [Algebra.Smooth k R] (p : ℕ) [hp : Fact p.Prime]
  (b : k →+* Z) (y : R →+* Z) (r : R →+* T) (e : Z →+* T)

local notation "U" => MvPolynomial R Z ⧸ rootIdeal p y
local notation "q" => Ideal.Quotient.mk (rootIdeal p y)
local notation "c" => algebraMap Z U

/-- A simultaneous lift of the tautological point and its Frobenius.
The two conditions are imposed modulo the intersection of their kernels. -/
theorem smooth_roots (hz : (p : Z) = 0)
    (hy : ∀ a, y (algebraMap k R a) = b a ^ p)
    (he : ∀ a, e (b a) = r (algebraMap k R a)) (hr : ∀ a, e (y a) = r a ^ p) :
    ∃ (u : U →+* T) (l : R →+* U),
      (∀ a, u (c a) = e a) ∧ (∀ x, u (l x) = r x) ∧
      (∀ x, l x ^ p = c (y x)) ∧ ∀ a, l (algebraMap k R a) = c (b a) := by
  let x := fun a : R => q (X a)
  have hx (a : R) : x a ^ p = c (y a) := (map_pow (q) _ _).symm.trans (rootBasis_mk_X_pow p y a)
  let g := eval₂Hom e r
  have hg : rootIdeal p y ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply RingHom.mem_ker.mpr
    dsimp only [g]
    rw [map_sub, map_pow, eval₂Hom_X', eval₂Hom_C, hr, sub_self]
  let u := Ideal.Quotient.lift _ g (fun _ ha => hg ha)
  have ux (a : R) : u (x a) = r a := eval₂Hom_X' _ _ _
  have uc (a : Z) : u (c a) = e a := eval₂Hom_C _ _ _
  have hu : (p : U) = 0 := (map_natCast (c) p).symm.trans ((congrArg (c) hz).trans (map_zero _))
  let F : U →+* U :=
    { toFun := fun a => a ^ p
      map_zero' := zero_pow hp.out.ne_zero
      map_one' := one_pow _
      map_add' := fun a a' => by
        obtain ⟨v, hv⟩ := exists_add_pow_prime_eq hp.out a a'
        rw [hv, hu, zero_mul, zero_mul, zero_mul, add_zero]
      map_mul' := fun _ _ => mul_pow .. }
  let I := RingHom.ker F ⊓ RingHom.ker u
  have eq (v w : U) : Ideal.Quotient.mk I v = Ideal.Quotient.mk I w ↔
      v ^ p = w ^ p ∧ u v = u w := by
    rw [Ideal.Quotient.eq, Submodule.mem_inf, RingHom.mem_ker, RingHom.mem_ker,
      map_sub, map_sub, sub_eq_zero, sub_eq_zero]
    rfl
  let := ((c).comp b).toAlgebra
  let f : R →ₐ[k] U ⧸ I :=
    { toFun := fun a => Ideal.Quotient.mk I (x a)
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk I), eq, hx, ux, map_zero, map_zero, map_zero,
          map_zero, zero_pow hp.out.ne_zero]
        exact ⟨rfl, rfl⟩
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk I), eq, hx, ux, map_one, map_one, map_one,
          map_one, one_pow]
        exact ⟨rfl, rfl⟩
      map_add' := fun a d => by
        rw [← map_add, eq, ux, map_add u, ux, ux, map_add r, hx, map_add y, map_add]
        exact ⟨((map_add F _ _).trans (congrArg₂ (· + ·) (hx a) (hx d))).symm, rfl⟩
      map_mul' := fun a d => by
        rw [← map_mul, eq, ux, map_mul u, ux, ux, map_mul r, hx, map_mul y, map_mul,
          mul_pow, hx, hx]
        exact ⟨rfl, rfl⟩
      commutes' := fun a => (eq _ (c (b a))).mpr
        ⟨by rw [hx, hy, map_pow], by rw [ux, uc, he]⟩ }
  have hI : Ideal.IsLocallyNilpotent I := fun a ha => ⟨p, RingHom.mem_ker.mp ha.1⟩
  obtain ⟨l, hl⟩ := main_theorem07K4 k R U I hI f
  have hl' (a : R) := (eq (l a) (x a)).mp (DFunLike.congr_fun hl a)
  exact ⟨u, l.toRingHom, uc, fun a => (hl' a).2.trans (ux a),
    fun a => (hl' a).1.trans (hx a), l.commutes⟩

/-- Degree-zero relative Cartier calculation. Here r is reduction modulo p,
and Z is generated by the base and the twisted copy of R. -/
theorem frobenius_image (hz : (p : Z) = 0)
    (hs : Function.Surjective r) (hrp : RingHom.ker r = Ideal.span {(p : R)})
    (hy : ∀ a, y (algebraMap k R a) = b a ^ p)
    (he : ∀ a, e (b a) = r (algebraMap k R a)) (hr : ∀ a, e (y a) = r a ^ p)
    (hext : ∀ {M : Type u} [CommRing M] (f g : Z →+* M),
      (∀ a, f (b a) = g (b a)) → (∀ a, f (y a) = g (y a)) → f = g) :
    Function.Injective e ∧ ∀ a : R,
      (∀ {M : Type u} [CommRing M] (L : Ideal M), L ^ 2 = 0 → (p : M) = 0 →
        ∀ f g : R →+* M, (∀ x, f (algebraMap k R x) = g (algebraMap k R x)) →
          (∀ x, f x - g x ∈ L) → f a = g a) → r a ∈ Set.range e := by
  obtain ⟨u, l, uc, ul, lp, lc⟩ := smooth_roots p b y r e hz hy he hr
  have hu : (p : U) = 0 := (map_natCast (c) p).symm.trans ((congrArg (c) hz).trans (map_zero _))
  have hk : RingHom.ker r ≤ RingHom.ker l := by
    rw [hrp, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hu]
  have hi : Function.Injective e := by
    let t := RingHom.liftOfSurjective r hs ⟨l, hk⟩
    have ht (x : R) : t (r x) = l x := RingHom.liftOfSurjective_comp_apply r hs ⟨l, hk⟩ _
    have hv : t.comp e = c := hext _ _
      (fun a => by rw [RingHom.comp_apply, he, ht, lc])
      (fun a => by rw [RingHom.comp_apply, hr, map_pow, ht, lp])
    exact fun a d h => algebraMap_rootIdeal_injective p y
      (by rw [← hv, RingHom.comp_apply, RingHom.comp_apply, h])
  refine ⟨hi, fun a ha => ?_⟩
  suffices l a ∈ Set.range (c) by
    obtain ⟨z, hz'⟩ := this
    exact ⟨z, (uc z).symm.trans ((congrArg u hz').trans (ul a))⟩
  apply root_constants p y hz
  intro f fc hf
  let L := RingHom.ker (fstHom U U U).toRingHom
  have hL : L ^ 2 = 0 := by
    rw [sq, Ideal.zero_eq_bot, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    apply Ideal.mem_bot.mpr
    apply TrivSqZeroExt.ext
    · rw [fst_mul, hx, zero_mul, fst_zero]
    · rw [DualNumber.snd_mul, hx, hy, zero_mul, mul_zero, add_zero, snd_zero]
  refine ha L hL ((map_natCast (inlHom U U) p).symm.trans
    ((congrArg (inlHom U U) hu).trans (map_zero _))) (f.comp l) ((inlHom U U).comp l)
    (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, lc, fc]) ?_
  intro x
  change (f (l x) - inl (l x) : TrivSqZeroExt U U).fst = 0
  rw [fst_sub, hf, fst_inl, sub_self]

end Smooth

end Masullo.ADIV.PrimeComparison.HodgeTateZero
