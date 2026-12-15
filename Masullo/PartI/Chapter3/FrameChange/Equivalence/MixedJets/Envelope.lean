module

public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Algebra.Operations
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.DividedPowers

/-!
# Evaluation on the completed ordinary envelope

ADII v1, Lemma 9.5.1, pp. 29–30, and Complete, Lemma I.3.5.7.1, pp. 112–113.
For a complete Noetherian lattice `L` we work in an actual subalgebra of `L[1/p]`.
We allow a nilpotent ideal of order `s+1` for the ordinary jet directions.
The span used below allows total factorials in place of products of factorials.
The binomial coefficient absorbs the difference when multiplying two generators.
-/

noncomputable section

namespace Masullo.ADII.Scholze.MixedJets

open Crystalline TauCeti
open scoped Pointwise
local notation "pI(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "padic(" p "," R ")" => AdicCompletion (pI(p, R)) R

section Lattice

variable {L C : Type*} [CommRing L] [CommRing C] [Algebra L C]

private def weight (p i j : ℕ) : ℕ := p ^ i * (i + j).factorial

private theorem weight_mul (p i j k l : ℕ) :
    weight p i j * weight p k l ∣ weight p (i + k) (j + l) := by
  unfold weight
  rw [mul_mul_mul_comm, pow_add, add_add_add_comm i k j l]
  exact mul_dvd_mul_left _ (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private def fractions (p : ℕ) (H : L) (J : Ideal L) (C : Type*) [CommRing C] [Algebra L C] :
    Set C :=
  {x | ∃ (i j : ℕ) (a : L), a ∈ J ^ j ∧ (weight p i j : C) * x = algebraMap L C (H ^ i * a)}

private theorem fractions_mul (p : ℕ) (H : L) (J : Ideal L) :
    fractions p H J C * fractions p H J C ⊆ fractions p H J C := by
  rintro _ ⟨x, ⟨i, j, a, ha, hx⟩, y, ⟨k, l, b, hb, hy⟩, rfl⟩
  obtain ⟨d, hd⟩ := weight_mul p i j k l
  refine ⟨i + k, j + l, (a * b) * d, ?_, ?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ha hb)
  rw [hd, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_mul_mul_comm _ _ x y, hx, hy,
    ← map_mul, mul_mul_mul_comm (H ^ i) a, ← pow_add, ← map_natCast (algebraMap L C) d,
    ← map_mul, mul_assoc]

private def lattice (p : ℕ) (H : L) (J : Ideal L) (C : Type*) [CommRing C] [Algebra L C] :
    Subalgebra L C := by
  let S := fractions p H J C
  refine (Submodule.span L S).toSubalgebra ?_ ?_
  · exact Submodule.subset_span ⟨0, 0, 1, by simp, by simp [weight]⟩
  intro x y hx hy
  have hxy := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  exact Submodule.span_mono (fractions_mul p H J) hxy

private theorem factorial_dvd (L : Type*) [CommRing L] (p : ℕ) [IsAdicComplete (pI(p, L)) L]
    (n : ℕ) : (n.factorial : L) ∣ (p : L) ^ n :=
  mem_factorialDvdPowIdeal.mp (natCast_mem_factorialDvdPowIdeal
    (IsAdicComplete.le_jacobson (pI(p, L)) (Ideal.mem_span_singleton_self _))) n

/-- All factorials are units after inverting the parameter of completion. -/
public theorem factorial_unit (L : Type*) [CommRing L] [Algebra L C]
    {p : ℕ} [IsAdicComplete (pI(p, L)) L] (hp : IsUnit (p : C)) (n : ℕ) :
    IsUnit (n.factorial : C) := by
  have h := map_dvd (algebraMap L C) (factorial_dvd L p n)
  rw [map_pow, map_natCast, map_natCast] at h
  exact isUnit_of_dvd_unit h (hp.pow n)

variable {p m s : ℕ} [IsAdicComplete (pI(p, L)) L]

private theorem fraction_bound (hp : IsUnit (p : C)) {H : L} (hm : H ^ m = 0)
    {J : Ideal L} (hs : J ^ (s + 1) = ⊥) {x : C} (hx : x ∈ fractions p H J C) :
    ∃ y, (weight p (m - 1) s : C) * x = algebraMap L C y := by
  obtain ⟨i, j, a, ha, he⟩ := hx
  by_cases h : i < m ∧ j ≤ s
  · have hd : weight p i j ∣ weight p (m - 1) s :=
      mul_dvd_mul (pow_dvd_pow _ (by omega)) (Nat.factorial_dvd_factorial (by omega))
    obtain ⟨d, hd⟩ := hd
    refine ⟨H ^ i * a * d, ?_⟩
    rw [hd, Nat.cast_mul, mul_right_comm, he, ← map_natCast (algebraMap L C) d, ← map_mul]
  have hz : H ^ i * a = 0 := by
    by_cases hi : m ≤ i
    · rw [pow_eq_zero_of_le hi hm, zero_mul]
    have hj : J ^ j ≤ ⊥ := (Ideal.pow_le_pow_right (by omega : s + 1 ≤ j)).trans hs.le
    rw [Ideal.mem_bot.mp (hj ha), mul_zero]
  have hu : IsUnit (weight p i j : C) := by
    rw [weight, Nat.cast_mul, Nat.cast_pow]
    exact (hp.pow i).mul (factorial_unit L hp _)
  rw [hz, map_zero] at he
  exact ⟨0, by rw [hu.mul_right_eq_zero.mp he, mul_zero, map_zero]⟩

private theorem lattice_bound (hp : IsUnit (p : C)) {H : L} (hm : H ^ m = 0)
    {J : Ideal L} (hs : J ^ (s + 1) = ⊥) (x : lattice p H J C) :
    ∃ y, (weight p (m - 1) s : C) * (x : C) = algebraMap L C y := by
  have hx : (x : C) ∈ Submodule.span L (fractions p H J C) := x.property
  generalize (x : C) = z at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact fraction_bound hp hm hs hx
  | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [mul_add, ha, hb, map_add]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by rw [Algebra.smul_def, mul_left_comm, ha, map_mul]⟩

/-- The common denominator embeds the lattice into the image of the coefficient
ring. This also works if some coefficients vanish in the localization. -/
private theorem complete_of_bound [IsNoetherianRing L] (K : Subalgebra L C) (d : ℕ)
    (hd : IsUnit (d : C)) (hb : ∀ x : K, ∃ y, (d : C) * (x : C) = algebraMap L C y) :
    IsAdicComplete (pI(p, K)) K := by
  let f := Algebra.linearMap L C
  let g := (d : L) • K.val.toLinearMap
  have hg (x : K) : g x = (d : C) * (x : C) := by
    rw [LinearMap.smul_apply, Algebra.smul_def, map_natCast]
    rfl
  have hin (x : K) : g x ∈ LinearMap.range f := by
    obtain ⟨y, hy⟩ := hb x
    exact ⟨y, hy.symm.trans (hg x).symm⟩
  have hf : Module.Finite L (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hfin : Module.Finite L K := by
    apply Module.Finite.of_injective (g.codRestrict _ hin)
    intro x y hxy
    have he : g x = g y := congrArg Subtype.val hxy
    rw [hg, hg] at he
    exact Subtype.ext (hd.mul_left_cancel he)
  have h : IsAdicComplete ((pI(p, L)).map (algebraMap L K)) K :=
    (IsAdicComplete.map_algebraMap_iff (pI(p, L)) K).mpr
    (IsAdicComplete.of_finite (pI(p, L)) K)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem lattice_complete [IsNoetherianRing L] (hp : IsUnit (p : C))
    {H : L} (hm : H ^ m = 0) {J : Ideal L} (hs : J ^ (s + 1) = ⊥) :
    IsAdicComplete (pI(p, lattice p H J C)) (lattice p H J C) := by
  apply complete_of_bound _ (weight p (m - 1) s) _ (lattice_bound hp hm hs)
  rw [weight, Nat.cast_mul, Nat.cast_pow]
  exact (hp.pow _).mul (factorial_unit L hp _)

private theorem regular_factorial (hp : IsUnit (p : C)) (K : Subalgebra L C) (n : ℕ) :
    IsSMulRegular K (n.factorial : K) := by
  intro x y he
  apply (show Function.Injective K.val from Subtype.val_injective)
  apply (factorial_unit L hp n).mul_left_cancel
  simpa only [smul_eq_mul, map_mul, map_natCast] using congrArg K.val he

private theorem ideal_mem (hp : IsUnit (p : C)) (H : L) (J : Ideal L) {x : L} (hx : x ∈ J) :
    algebraMap L (lattice p H J C) x ∈ factorialDvdPowIdeal (lattice p H J C) := by
  let K := lattice p H J C
  apply mem_factorialDvdPowIdeal.mpr
  intro n
  obtain ⟨z, hz⟩ : (n.factorial : C) ∣ algebraMap L C x ^ n := (factorial_unit L hp n).dvd
  have hzK : z ∈ K := by
    apply Submodule.subset_span (s := fractions p H J C)
    refine ⟨0, n, x ^ n, Ideal.pow_mem_pow hx n, ?_⟩
    simpa only [weight, pow_zero, one_mul, zero_add, map_pow] using hz.symm
  refine ⟨⟨z, hzK⟩, ?_⟩
  apply (show Function.Injective K.val from Subtype.val_injective)
  rw [map_mul, map_natCast, map_pow, K.val.commutes]
  exact hz

private theorem parameter_mem (hp : IsUnit (p : C)) (H : L) (J : Ideal L) :
    ∃ t : lattice p H J C, (p : lattice p H J C) * t = algebraMap L _ H ∧
      t ∈ factorialDvdPowIdeal (lattice p H J C) := by
  let K := lattice p H J C
  obtain ⟨z, hz⟩ : (p : C) ∣ algebraMap L C H := hp.dvd
  have hzK : z ∈ K := by
    apply Submodule.subset_span (s := fractions p H J C)
    refine ⟨1, 0, 1, by simp, ?_⟩
    simpa only [weight, pow_one, add_zero, Nat.factorial_one, mul_one] using hz.symm
  let t : K := ⟨z, hzK⟩
  refine ⟨t, ?_, mem_factorialDvdPowIdeal.mpr fun n => ?_⟩
  · apply (show Function.Injective K.val from Subtype.val_injective)
    rw [map_mul, map_natCast, K.val.commutes]
    exact hz.symm
  obtain ⟨y, hy⟩ : (n.factorial : C) ∣ z ^ n := (factorial_unit L hp n).dvd
  have hyK : y ∈ K := by
    apply Submodule.subset_span (s := fractions p H J C)
    refine ⟨n, 0, 1, by simp, ?_⟩
    rw [weight, add_zero, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← hy,
      ← mul_pow, ← hz, mul_one, map_pow]
  refine ⟨⟨y, hyK⟩, ?_⟩
  apply (show Function.Injective K.val from Subtype.val_injective)
  rw [map_mul, map_natCast, map_pow]
  exact hy

end Lattice

section Completion

/-- A principal p-adic completion is complete for its own ideal generated by p. -/
public theorem padic_complete (p : ℕ) (A : Type) [CommRing A] :
    IsAdicComplete (pI(p, padic(p, A))) (padic(p, A)) := by
  have hc : IsAdicComplete ((pI(p, A)).map (algebraMap A (padic(p, A)))) (padic(p, A)) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hc

variable {L C B : Type*} [CommRing L] [CommRing C] [CommRing B] [Algebra L C]
  {p m s : ℕ}

/-- The printed factorial denominator yields a power of `p` in any complete
lattice, since `n!` divides `p^n` there. -/
public theorem power_bound [IsAdicComplete (pI(p, L)) L]
    {x : C} (hb : ∃ y, (p : C) ^ (m - 1) * ((m - 1 + s).factorial : C) * x =
      algebraMap L C y) :
    ∃ y, (p : C) ^ (m - 1 + (m - 1 + s)) * x = algebraMap L C y := by
  obtain ⟨y, hy⟩ := hb
  obtain ⟨a, ha⟩ := factorial_dvd L p (m - 1 + s)
  have he := congrArg (algebraMap L C) ha
  rw [map_pow, map_natCast, map_mul, map_natCast] at he
  refine ⟨y * a, ?_⟩
  rw [pow_add, he, ← mul_assoc, mul_right_comm, hy, map_mul]

/-- Continuity for the lattice topology, in the form of an explicit modulus.
An error divisible by `p^(n+N)` evaluates into `p^n L`. -/
public theorem continuous_of_bound (g : B →+* C) {N : ℕ}
    (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (n : ℕ) (z : B) (hz : (p : B) ^ (n + N) ∣ z) :
    ∃ y, g z = algebraMap L C ((p : L) ^ n * y) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨y, hy⟩ := hb a
  exact ⟨y, by rw [map_mul, map_pow, map_natCast, pow_add, mul_assoc, hy, map_mul,
    map_pow, map_natCast]⟩

private theorem separated [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L] {x : C}
    (hx : ∀ n : ℕ, ∃ y, x = algebraMap L C ((p : L) ^ n * y)) : x = 0 := by
  let f := Algebra.linearMap L C
  let M := LinearMap.range f
  have hf : Module.Finite L M :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have : IsAdicComplete (pI(p, L)) M := IsAdicComplete.of_finite _ _
  obtain ⟨a, ha⟩ := hx 0
  let z : M := ⟨x, ⟨_, ha.symm⟩⟩
  suffices z = 0 from congrArg M.subtype this
  apply IsHausdorff.haus' (I := pI(p, L))
  intro n
  obtain ⟨y, hy⟩ := hx n
  have he : z = (p : L) ^ n • f.rangeRestrict y := by
    apply Subtype.ext
    exact hy.trans (map_smul f ((p : L) ^ n) y)
  rw [he]
  exact SModEq.zero.mpr (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) Submodule.mem_top)

/-- Density for maps to the rational lattice. The two bounds may differ. -/
public theorem completion_ext [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]
    {g k : padic(p, B) →+* C}
    (hg : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (hk : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * k z = algebraMap L C y)
    (he : g.comp (algebraMap B _) = k.comp (algebraMap B _)) : g = k := by
  obtain ⟨M, hg⟩ := hg
  obtain ⟨N, hk⟩ := hk
  apply RingHom.ext
  intro z
  apply sub_eq_zero.mp
  apply separated (L := L) (p := p)
  intro n
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : B)) (n + M + N) z
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ha
  obtain ⟨y, hy⟩ := continuous_of_bound g hg n _ ((pow_dvd_pow _ (by omega : n + M ≤ _)).trans ha)
  obtain ⟨x, hx⟩ := continuous_of_bound k hk n _ ((pow_dvd_pow _ (by omega : n + N ≤ _)).trans ha)
  refine ⟨y - x, ?_⟩
  rw [mul_sub, map_sub, ← hy, ← hx, map_sub, map_sub,
    show g (algebraMap B _ a) = k (algebraMap B _ a) from RingHom.congr_fun he a,
    sub_sub_sub_cancel_right]

/-- An explicit modulus for the mixed topology. Once the image of v is
nilpotent of order m, the h-direction costs at most m additional powers. -/
public theorem continuous_mixed_of_bound (g : B →+* C) {v : B} (hv : g v ^ m = 0)
    {N : ℕ} (hb : ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (n : ℕ) (z : B) (hz : z ∈ (Ideal.span {(p : B), v}) ^ (n + N + m)) :
    ∃ y, g z = algebraMap L C ((p : L) ^ n * y) := by
  rw [Ideal.span_insert] at hz
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hz)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb'
  obtain ⟨c, rfl⟩ := hb'
  rw [map_add, map_mul, map_pow, hv, zero_mul, add_zero]
  exact continuous_of_bound g hb n a ha

/-- Density for bounded maps out of a mixed completion at nilpotent precision. -/
public theorem mixed_completion_ext [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]
    (v : B) (g k : AdicCompletion (Ideal.span {(p : B), v}) B →+* C)
    (hg : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (hk : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * k z = algebraMap L C y)
    (hv : g (algebraMap B _ v) ^ m = 0)
    (he : g.comp (algebraMap B _) = k.comp (algebraMap B _)) : g = k := by
  obtain ⟨M, hg⟩ := hg
  obtain ⟨N, hk⟩ := hk
  have hf : (Ideal.span {(p : B), v}).FG := by
    rw [Ideal.span_insert]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hv' : k (algebraMap B _ v) ^ m = 0 := by
    rw [← show g (algebraMap B _ v) = k (algebraMap B _ v) from RingHom.congr_fun he v, hv]
  apply RingHom.ext
  intro z
  apply sub_eq_zero.mp
  apply separated (L := L) (p := p)
  intro n
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hf (n + M + N + m) z
  rw [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] at ha
  obtain ⟨y, hy⟩ := continuous_mixed_of_bound g hv hg n _
    (Ideal.pow_le_pow_right (by omega : n + M + m ≤ n + M + N + m) ha)
  obtain ⟨x, hx⟩ := continuous_mixed_of_bound k hv' hk n _
    (Ideal.pow_le_pow_right (by omega : n + N + m ≤ n + M + N + m) ha)
  refine ⟨y - x, ?_⟩
  rw [mul_sub, map_sub, ← hy, ← hx, map_sub, map_sub,
    show g (algebraMap B _ a) = k (algebraMap B _ a) from RingHom.congr_fun he a,
    sub_sub_sub_cancel_right]

end Completion

section Envelope

variable {A : DividedPowerRing.{0}} {R P L C : Type} [CommRing R] [CommRing P]
  [CommRing L] [CommRing C] {f : A →+* R} {I : Ideal R}
  {p m s : ℕ}

/-- Lift at the algebraic level using the largest divided power ideal and
then pass to the completion in the target lattice. -/
private theorem lift_to_complete {hf : A.ideal.map f ≤ I} (D : DividedPowerEnvelope A f I hf)
    (p : ℕ) [IsAdicComplete (pI(p, L)) L] (hreg : ∀ n : ℕ, IsSMulRegular L (n.factorial : L))
    (b : R →+* L) (hb : I.map b ≤ factorialDvdPowIdeal L) :
    let B := padic(p, D.object)
    ∃ g : B →+* L, g.comp ((algebraMap D.object B).comp D.algebraMap.toRingHom) = b := by
  intro B
  let E := DividedPowerRing.of L _ (dividedPowersFactorialDvdPowIdeal hreg)
  let a := DividedPowers.DPMorphism.mk'
    (DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal A.dividedPowers hreg (b.comp f))
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hf) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (D.homEquiv E a).symm t
  have he : q.val.toRingHom.comp D.algebraMap.toRingHom = b := by
    have h := congrArg Subtype.val ((D.homEquiv E a).apply_symm_apply t)
    rw [D.homEquiv_apply] at h
    exact congrArg IdealPair.Hom.toRingHom h
  have hc : (pI(p, D.object)).map q.val.toRingHom ≤ pI(p, L) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨AdicCompletion.liftOfComplete q.val.toRingHom hc, RingHom.ext fun x => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, AdicCompletion.liftOfComplete_algebraMap]
  exact RingHom.congr_fun he x

/-- Paper: ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
Evaluate the p-completed ordinary PD envelope of `(t,I)` over `P[t]` at `t = H/p`.
Here `H` is the image of the original parameter and the target's ordinary
diagonal ideal dies in degree `s+1`. The denominator is uniform on the completion.
The base may be any compatible PD base, including the zero PD ideal. -/
public theorem exists_rescaled_eval [Algebra L C] [IsNoetherianRing L]
    [IsAdicComplete (pI(p, L)) L] (hp : IsUnit (p : C))
    (I : Ideal P) {f : A →+* Polynomial P}
    {hf : A.ideal.map f ≤ Ideal.span {Polynomial.X} ⊔ I.map Polynomial.C}
    (D : DividedPowerEnvelope A f _ hf) (a : P →+* L)
    {H : L} (hm : H ^ m = 0) (hs : (I.map a) ^ (s + 1) = ⊥) :
    let B := padic(p, D.object)
    let i := (algebraMap D.object B).comp D.algebraMap.toRingHom
    ∃ g : B →+* C, (g.comp i).comp Polynomial.C = (algebraMap L C).comp a ∧
      (p : C) * g (i Polynomial.X) = algebraMap L C H ∧
      ∀ z, ∃ y, (p : C) ^ (m - 1) * ((m - 1 + s).factorial : C) * g z = algebraMap L C y := by
  intro B i
  let J := I.map a
  let K := lattice p H J C
  have : IsAdicComplete (pI(p, K)) K := lattice_complete hp hm hs
  obtain ⟨t, ht, htp⟩ := parameter_mem hp H J
  let b := Polynomial.eval₂RingHom ((algebraMap L K).comp a) t
  have hb : b.comp Polynomial.C = (algebraMap L K).comp a :=
    Polynomial.eval₂RingHom_comp_C _ _
  have hX : b Polynomial.X = t := Polynomial.eval₂_X _ _
  have hPD : (Ideal.span {Polynomial.X} ⊔ I.map Polynomial.C).map b ≤
      factorialDvdPowIdeal K := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hX, Ideal.map_map, hb,
      sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨htp, Ideal.map_le_iff_le_comap.mpr fun x hx => ?_⟩
    exact ideal_mem hp H J (Ideal.mem_map_of_mem a hx)
  obtain ⟨e, he⟩ := lift_to_complete D p (regular_factorial hp K) b hPD
  refine ⟨K.val.toRingHom.comp e, RingHom.ext fun x => ?_, ?_, fun z => ?_⟩
  · have hx : e (i (Polynomial.C x)) = algebraMap L K (a x) :=
      (RingHom.congr_fun he _).trans (RingHom.congr_fun hb x)
    exact (congrArg K.val hx).trans (K.val.commutes _)
  · have hx : e (i Polynomial.X) = t := (RingHom.congr_fun he _).trans hX
    change (p : C) * K.val (e (i Polynomial.X)) = _
    rw [hx, ← map_natCast K.val, ← map_mul, ht, K.val.commutes]
  · have hz := lattice_bound hp hm hs (e z)
    rw [weight, Nat.cast_mul, Nat.cast_pow] at hz
    exact hz

/-- Paper: ADII Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, p. 113.
On the unscaled envelope the augmentation killing the diagonal ideal
extends integrally, even when the target has torsion. -/
public theorem exists_unscaled_eval {hf : A.ideal.map f ≤ I}
    (D : DividedPowerEnvelope A f I hf)
    (p : ℕ) [IsAdicComplete (pI(p, L)) L] (a : R →+* L) (ha : I ≤ RingHom.ker a) :
    let B := padic(p, D.object)
    let i := algebraMap D.object B
    ∃ g : B →+* L, (g.comp i).comp D.algebraMap.toRingHom = a ∧
      D.object.ideal ≤ RingHom.ker (g.comp i) := by
  intro B i
  obtain ⟨_, π, hπ, _, _, hker, _⟩ := dividedPowerEnvelope_factorization A f I hf D
  let l := Ideal.Quotient.lift I a ha
  let b := l.comp π
  have hb : (pI(p, D.object)).map b ≤ pI(p, L) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let g := AdicCompletion.liftOfComplete b hb
  have hg : g.comp i = b := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap b hb)
  refine ⟨g, ?_, ?_⟩
  · rw [hg, RingHom.comp_assoc, hπ]
    exact RingHom.ext fun x => Ideal.Quotient.lift_mk I a ha
  · rw [hg, ← hker]
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp hx)).trans (map_zero l))

private theorem envelope_ext {hf : A.ideal.map f ≤ I} {T : Type} [CommRing T]
    (D : DividedPowerEnvelope A f I hf) (hr : ∀ n : ℕ, IsSMulRegular T (n.factorial : T))
    {u v : D.object →+* T} (he : u.comp D.algebraMap.toRingHom = v.comp D.algebraMap.toRingHom) :
    u = v := by
  let E := DividedPowerRing.of T _ (dividedPowersFactorialDvdPowIdeal hr)
  let q (w : D.object →+* T) := DividedPowers.DPMorphism.mk'
    (DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal D.object.dividedPowers hr w)
  refine congrArg DividedPowers.DPMorphism.toRingHom (envelopeHom_ext D E (q u) (q v) ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext x
  exact (congrArg u (RingHom.congr_fun D.algebraMap_comp x).symm).trans
    ((RingHom.congr_fun he (f x)).trans (congrArg v (RingHom.congr_fun D.algebraMap_comp x)))

/-- A bounded evaluation of the completed ordinary envelope is determined by
its ambient substitution. Factorial regularity after inverting `p` determines
the algebraic PD images, then density determines the extended map. -/
public theorem eval_ext {hf : A.ideal.map f ≤ I} [Algebra L C] [IsNoetherianRing L]
    [IsAdicComplete (pI(p, L)) L] (hp : IsUnit (p : C))
    (D : DividedPowerEnvelope A f I hf) {g k : padic(p, D.object) →+* C}
    (hg : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * g z = algebraMap L C y)
    (hk : ∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * k z = algebraMap L C y)
    (he : (g.comp (algebraMap D.object _)).comp D.algebraMap.toRingHom =
      (k.comp (algebraMap D.object _)).comp D.algebraMap.toRingHom) : g = k :=
  completion_ext hg hk (envelope_ext D (fun n =>
    (factorial_unit L hp n).isRegular.isSMulRegular) he)

end Envelope

end Masullo.ADII.Scholze.MixedJets
