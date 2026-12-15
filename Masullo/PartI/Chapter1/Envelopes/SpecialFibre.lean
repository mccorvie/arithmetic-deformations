module

public import Masullo.PartI.Chapter1.Envelopes.TensorEnvelope
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
import Masullo.PartI.Chapter1.Envelopes.SpecialFibre_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §§2.1.3–2.1.4 and the example at T = −1. -/

public section
noncomputable section
namespace Masullo.ADII

open TauCeti CategoryTheory.Limits
open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

section
variable {A A' : Type*} [CommRing A] [CommRing A']

private theorem level_le_ker {t : A} {n : ℕ} {f : A →+* A'} (hf : f t ^ n = 0) :
    level t n ≤ RingHom.ker f := by
  rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
  exact hf

private def truncEnd (t : A) (n : ℕ) (φ : A →+* A) (hφ : t ∣ φ t) :
    (A ⧸ level t n) →+* (A ⧸ level t n) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (level t n)).comp φ) (level_le_ker (by
    obtain ⟨b, hb⟩ := hφ
    simp only [RingHom.comp_apply, hb, map_mul, mul_pow]
    have hz : Ideal.Quotient.mk (level t n) t ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, level, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    rw [hz, zero_mul]))

private theorem truncEnd_comp (t : A) (n : ℕ) (φ : A →+* A) (hφ : t ∣ φ t) :
    (truncEnd t n φ hφ).comp (Ideal.Quotient.mk (level t n)) =
      (Ideal.Quotient.mk (level t n)).comp φ := rfl

private theorem atPrimeMap_comp (p : Nat.Primes) (f : A →+* A') :
    (atPrimeMap p f).comp (algebraMap A _) = (algebraMap A' _).comp f :=
  IsLocalization.map_comp _

private theorem atPrimeMap_natCast_isUnit (p l : Nat.Primes) (hne : l ≠ p) :
    IsUnit (l.val : Localization (primeDenoms p A)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hdiv : ¬ p.val ∣ l.val :=
    fun h => hne (Subtype.ext ((l.property.dvd_iff_eq p.property.ne_one).mp h))
  have hm : (l.val : A) ∈ primeDenoms p A := by
    refine ⟨(l.val : ℤ), ?_, Int.cast_natCast _⟩
    change ((l.val : ℤ) : ZMod p.val) ≠ 0
    intro hz
    apply hdiv
    exact (ZMod.natCast_eq_zero_iff l.val p.val).mp (by simpa only [Int.cast_natCast] using hz)
  simpa only [map_natCast] using
    IsLocalization.map_units (Localization (primeDenoms p A)) ⟨_, hm⟩

private theorem isUnit_qInt (f : S →+* A) (l n : ℕ) (hh : f h ^ n = 0)
    (hl : IsUnit (l : A)) : IsUnit (f (qInt l)) := by
  let q := f Polynomial.X
  have hq : (q - 1) ^ n = 0 := by simpa only [h, map_sub, map_one] using hh
  have hd : q - 1 ∣ f (qInt l) - l := by
    simp only [qInt_eq_sum, map_sum, map_pow]
    change q - 1 ∣ (∑ i ∈ Finset.range l, q ^ i) - l
    have hd₁ : q - 1 ∣ ∑ i ∈ Finset.range l, (q ^ i - 1) :=
      Finset.dvd_sum fun i _ => by
        simpa only [one_pow] using sub_dvd_pow_sub_pow q 1 i
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hd₁
  obtain ⟨b, hb⟩ := hd
  have hn : IsNilpotent (f (qInt l) - l) := ⟨n, by rw [hb, mul_pow, hq, zero_mul]⟩
  simpa only [add_sub_cancel] using hn.isUnit_add_left_of_commute hl (Commute.all _ _)

end

section
variable {A : Type*} [CommRing A]
local instance instPrimeFactSec2c (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

private theorem factor_lift (U : Setup P R) (l : Nat.Primes)
    (φ : A →+* A) (hl : IsUnit (l.val : A)) (f : P →+* A)
    (hf : letI := U.toAmbient.deltaRing l
      f.comp (DeltaRing.frobenius l.val P) = φ.comp f)
    (he : IsUnit (f (algebraMap S P (qInt l.val)))) :
    ∃! g : U.E l →+* A, g.comp (algebraMap P (U.E l)) = f ∧
      g.comp (DeltaRing.frobenius l.val (U.E l)) = φ.comp g := by
  let := U.toAmbient.deltaRing l
  let : Algebra P A := f.toAlgebra
  have hφ : DeltaRing.IsFrobeniusLift l.val φ := ⟨fun _ => hl.dvd⟩
  let := DeltaRing.ofFrobeniusLift hl.isRegular φ hφ
  have hφ' : DeltaRing.frobenius l.val A = φ := DeltaRing.frobenius_ofFrobeniusLift ..
  have hf' : DeltaRing.IsDeltaMap l.val (algebraMap P A) :=
    (DeltaRing.isDeltaMap_iff_comp_frobenius hl.isRegular f).mpr (by rw [hφ']; exact hf)
  let e := he.unit
  have hes : (e : A) = f (algebraMap S P (qInt l.val)) := he.unit_spec
  let xs : U.indices → A := fun s => (↑e⁻¹ : A) * f (U.lambda.adams l.val (U.x s))
  have hxs (s : U.indices) : f (algebraMap S P (qInt l.val)) * xs s =
      f (U.lambda.adams l.val (U.x s)) := by
    dsimp only [xs]
    rw [← hes, Units.mul_inv_cancel_left]
  obtain ⟨g, hg, unique⟩ := U.existsUnique_deltaLift l A hf' xs hxs
  refine ⟨g.toRingHom, ⟨g.comp_algebraMap, hg.1.comp_frobenius.trans ?_⟩, ?_⟩
  · rw [hφ']
  · rintro k ⟨hk, hkφ⟩
    let k' : U.E l →ₐ[P] A := { k with commutes' := RingHom.congr_fun hk }
    have hkgen (s : U.indices) : k' (U.generator l s) = xs s := by
      apply he.isRegular.left
      change f (algebraMap S P (qInt l.val)) * k (U.generator l s) =
        f (algebraMap S P (qInt l.val)) * xs s
      rw [hxs]
      calc
        _ = k (algebraMap P (U.E l) (algebraMap S P (qInt l.val)) * U.generator l s) := by
          rw [map_mul]
          exact congrArg (· * k (U.generator l s)) (RingHom.congr_fun hk _).symm
        _ = _ := by
          rw [U.mul_generator]
          exact RingHom.congr_fun hk _
    exact congrArg AlgHom.toRingHom (unique k'
      ⟨(DeltaRing.isDeltaMap_iff_comp_frobenius hl.isRegular k).mpr
        (by rw [hφ']; exact hkφ), hkgen⟩)

private theorem frobenius_h_dvd (U : Setup P R) (l : Nat.Primes) :
    let := U.toAmbient.deltaRing l
    algebraMap S P h ∣ DeltaRing.frobenius l.val P (algebraMap S P h) := by
  let := U.toAmbient.deltaRing l
  have he : algebraMap S P h = algebraMap S P Polynomial.X - 1 := by
    rw [h, map_sub, map_one]
  dsimp only
  rw [he, map_sub, map_one, U.toAmbient.frobenius_deltaRing, U.adams_q _ l.property.ne_zero]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (algebraMap S P Polynomial.X) 1 l.val

private def primeTruncCoe (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ) :
    T →+* Localization (primeDenoms p (trunc T n)) :=
  (algebraMap (trunc T n) _).comp (reduction T n)

private theorem primeTrunc_ext (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ)
    {g k : Localization (primeDenoms p (trunc T n)) →+* A}
    (e : g.comp (primeTruncCoe p T n) = k.comp (primeTruncCoe p T n)) : g = k := by
  apply IsLocalization.ringHom_ext (primeDenoms p (trunc T n))
  ext x
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level
    (algebraMap P T (algebraMap S P h)) n)) x
  exact RingHom.congr_fun e b

private theorem primeTrunc_pow (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ) :
    primeTruncCoe p T n (algebraMap P T (algebraMap S P h)) ^ n = 0 := by
  have hz : reduction T n (algebraMap P T (algebraMap S P h) ^ n) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [← map_pow, primeTruncCoe, RingHom.comp_apply, hz, map_zero]

private def primeTruncEnd (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ)
    (φ : T →+* T) (hφ : algebraMap P T (algebraMap S P h) ∣
      φ (algebraMap P T (algebraMap S P h))) :
    Localization (primeDenoms p (trunc T n)) →+* Localization (primeDenoms p (trunc T n)) :=
  atPrimeMap p (truncEnd _ n φ hφ)

private theorem primeTruncEnd_comp (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ)
    (φ : T →+* T) (hφ : algebraMap P T (algebraMap S P h) ∣
      φ (algebraMap P T (algebraMap S P h))) :
    (primeTruncEnd p T n φ hφ).comp (primeTruncCoe p T n) =
      (primeTruncCoe p T n).comp φ := by
  let F : trunc T n →+* trunc T n := truncEnd _ n φ hφ
  have hf : F.comp (reduction T n) = (reduction T n).comp φ := truncEnd_comp _ _ _ _
  change (atPrimeMap p F).comp (primeTruncCoe p T n) = _
  rw [primeTruncCoe, ← RingHom.comp_assoc, atPrimeMap_comp, RingHom.comp_assoc, hf,
    RingHom.comp_assoc]

private theorem primeTrunc_map_comp (p : Nat.Primes) {T T' : CommAlgCat.{u} P}
    (g : T →ₐ[P] T') (n : ℕ) :
    (atPrimeMap p (truncMap g n).toRingHom).comp (primeTruncCoe p T n) =
      (primeTruncCoe p T' n).comp g.toRingHom := by
  rw [primeTruncCoe, primeTruncCoe, ← RingHom.comp_assoc, atPrimeMap_comp, RingHom.comp_assoc]
  rfl

private theorem primeTrunc_factor (p : Nat.Primes) (T : CommAlgCat.{u} P) (n : ℕ)
    (g : T →+* A) (hg : g (algebraMap P T (algebraMap S P h)) ^ n = 0)
    (hu : ∀ z : ℤ, ((z : ZMod p.val) ≠ 0) → IsUnit (z : A)) :
    ∃ k : Localization (primeDenoms p (trunc T n)) →+* A, k.comp (primeTruncCoe p T n) = g := by
  let f : trunc T n →+* A := Ideal.Quotient.lift _ g (level_le_ker hg)
  have hf (y : primeDenoms p (trunc T n)) : IsUnit (f y) := by
    obtain ⟨z, hz, hz'⟩ := y.property
    have hy : (y : trunc T n) = (z : trunc T n) := hz'.symm
    rw [hy, map_intCast]
    exact hu z hz
  refine ⟨IsLocalization.lift hf, RingHom.ext fun b => ?_⟩
  exact IsLocalization.lift_eq hf (reduction _ _ b)

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. After localization at p, a different prime
contributes no new elements at any positive precision. -/
theorem other_prime_trunc (U : Setup P R) (p l : Nat.Primes) (hne : l ≠ p) (a : ℕ) :
    Function.Bijective (atPrimeMap p
      (truncMap (T := CommAlgCat.of P P) (T' := CommAlgCat.of P (U.E l))
        (Algebra.ofId _ _) (a+1)).toRingHom) := by
  let := U.toAmbient.deltaRing l
  let P' := CommAlgCat.of P P
  let E' := CommAlgCat.of P (U.E l)
  let n := a + 1
  let f := primeTruncCoe p P' n
  let j := primeTruncCoe p E' n
  let c : P' →ₐ[P] E' := Algebra.ofId _ _
  let i := atPrimeMap p (truncMap c n).toRingHom
  have hi : i.comp f = j.comp c.toRingHom := primeTrunc_map_comp p c n
  let F := DeltaRing.frobenius l.val P
  let G := DeltaRing.frobenius l.val (U.E l)
  have hc : c.toRingHom.comp F = G.comp c.toRingHom :=
    (U.coeff_isDeltaMap l).comp_frobenius
  have hd : algebraMap P E' (algebraMap S P h) ∣ G (algebraMap P E' (algebraMap S P h)) := by
    change c (algebraMap S P h) ∣ G (c (algebraMap S P h))
    rw [← show c (F (algebraMap S P h)) = G (c (algebraMap S P h)) from
      RingHom.congr_fun hc _]
    exact map_dvd c (frobenius_h_dvd U l)
  let φ := primeTruncEnd p P' n F (frobenius_h_dvd U l)
  let ψ := primeTruncEnd p E' n G hd
  have hφ : φ.comp f = f.comp F := primeTruncEnd_comp ..
  have hψ : ψ.comp j = j.comp G := primeTruncEnd_comp ..
  obtain ⟨g, ⟨hg, hgφ⟩, _⟩ := factor_lift U l φ (atPrimeMap_natCast_isUnit p l hne) f hφ.symm
    (isUnit_qInt (f.comp (algebraMap S P)) l.val n (primeTrunc_pow p P' n)
      (atPrimeMap_natCast_isUnit p l hne))
  have hgh : g (algebraMap P E' (algebraMap S P h)) ^ n = 0 := by
    change g (algebraMap P (U.E l) (algebraMap S P h)) ^ n = 0
    exact (congrArg (· ^ n) (RingHom.congr_fun hg (algebraMap S P h))).trans
      (primeTrunc_pow p P' n)
  obtain ⟨k, hk⟩ := primeTrunc_factor p E' n g hgh (fun z hz => by
    have hm : (z : trunc P' n) ∈ primeDenoms p (trunc P' n) := ⟨z, hz, rfl⟩
    simpa only [map_intCast] using IsLocalization.map_units (Localization (primeDenoms p (trunc P' n))) ⟨_, hm⟩)
  have hg' : g.comp c.toRingHom = f := hg
  have hki : k.comp i = RingHom.id _ := by
    apply primeTrunc_ext p P' n
    rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hk, hg', RingHom.id_comp]
  have hj : (j.comp c.toRingHom).comp F = ψ.comp (j.comp c.toRingHom) := by
    calc
      _ = j.comp (G.comp c.toRingHom) := by rw [RingHom.comp_assoc, hc]
      _ = _ := by rw [← RingHom.comp_assoc, ← hψ, RingHom.comp_assoc]
  have hiφ : i.comp φ = ψ.comp i := by
    apply primeTrunc_ext p P' n
    change (i.comp φ).comp f = (ψ.comp i).comp f
    calc
      _ = i.comp (φ.comp f) := rfl
      _ = (i.comp f).comp F := by rw [hφ]; rfl
      _ = ψ.comp (i.comp f) := by rw [hi, hj]
      _ = _ := rfl
  obtain ⟨m, _, huniq⟩ := factor_lift U l ψ (atPrimeMap_natCast_isUnit p l hne)
    (j.comp c.toRingHom)
    hj
    (by rw [← hi]; exact (isUnit_qInt (f.comp (algebraMap S P)) l.val n
      (primeTrunc_pow p P' n) (atPrimeMap_natCast_isUnit p l hne)).map i)
  have hij : i.comp g = j := (huniq _ ⟨
    by rw [RingHom.comp_assoc, hg, hi],
    by rw [RingHom.comp_assoc, hgφ, ← RingHom.comp_assoc, hiφ, RingHom.comp_assoc]⟩).trans
    (huniq _ ⟨rfl, hψ.symm⟩).symm
  have hik : i.comp k = RingHom.id _ := by
    apply primeTrunc_ext p E' n
    rw [RingHom.comp_assoc, hk, hij, RingHom.id_comp]
  have hleft : Function.LeftInverse k i := RingHom.congr_fun hki
  have hright : Function.RightInverse k i := RingHom.congr_fun hik
  exact ⟨hleft.injective, hright.surjective⟩

end

section

variable {A A' : Type*} [CommRing A] [CommRing A']

private theorem eq_zero_of_atPrime {x : A}
    (hx : ∀ p : Nat.Primes, algebraMap A (Localization (primeDenoms p A)) x = 0) : x = 0 := by
  let I : Ideal ℤ := (LinearMap.toSpanSingleton ℤ A x).ker
  let z := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {z} = I := Ideal.span_singleton_generator I
  have hmem (m : ℤ) : m ∈ I ↔ (m : A) * x = 0 := by
    rw [← zsmul_eq_mul]
    exact LinearMap.mem_ker
  by_contra hn
  have hz : z.natAbs ≠ 1 := by
    intro h
    have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I)
      (Int.isUnit_iff_natAbs_eq.mpr h)
    have h1 : (1 : ℤ) ∈ I := by rw [ht]; exact Submodule.mem_top
    exact hn (by simpa only [Int.cast_one, one_mul] using (hmem 1).mp h1)
  obtain ⟨n, hprime, hnz⟩ := Nat.exists_prime_and_dvd hz
  let p : Nat.Primes := ⟨n, hprime⟩
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (primeDenoms p A) _ x).mp (hx p)
  obtain ⟨a, ha, ha'⟩ := m.property
  have ha₀ : (a : ZMod n) ≠ 0 := ha
  have hcast : (a : A) = (m : A) := ha'
  have hka : a ∈ I := (hmem a).mpr (by rw [hcast]; exact hm)
  have hdiv : z ∣ a := Ideal.mem_span_singleton.mp (hI.symm ▸ hka)
  exact ha₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd a n).mpr
    ((Int.natCast_dvd.mpr hnz).trans hdiv))

private theorem int_cast_regular_of_local_injections [Algebra ℚ A']
    (h : ∀ p : Nat.Primes, ∃ f : Localization (primeDenoms p A) →+* A', Function.Injective f)
    (z : ℤ) (hz : z ≠ 0) : IsRegular (z : A) := by
  have hu : IsUnit (z : A') := by
    simpa only [map_intCast] using
      (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hz) : IsUnit (z : ℚ)).map (algebraMap ℚ A')
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  change (z : A) * x = (z : A) * y at hxy
  apply sub_eq_zero.mp
  have hzero : (z : A) * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
  apply eq_zero_of_atPrime
  intro p
  obtain ⟨f, hf⟩ := h p
  let j := f.comp (algebraMap A (Localization (primeDenoms p A)))
  have he : (z : A') * j (x - y) = 0 := by
    simpa only [map_mul, map_intCast, map_zero] using congrArg j hzero
  exact hf (by
    change j (x - y) = f 0
    rw [map_zero]
    exact (IsUnit.mul_right_eq_zero hu).mp he)

end

section

variable {A : Type*} [CommRing A]

private theorem completion_principal_ker (t : A) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (Ideal.span {t}) n).toRingHom =
      level (algebraMap A (AdicCompletion (Ideal.span {t}) A) t) n := by
  let I := Ideal.span {t}
  have he : I ^ n • (⊤ : Ideal A) = I ^ n := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hker := AdicCompletion.pow_smul_top_eq_ker_eval (M := A) (n := n)
    (Submodule.fg_span_singleton t)
  rw [Ideal.smul_top_eq_map] at hker
  have hm : (I ^ n).map (algebraMap A (AdicCompletion I A)) =
      level (algebraMap A (AdicCompletion I A) t) n := by
    rw [Ideal.map_pow, level, show I = Ideal.span {t} from rfl, Ideal.map_span, Set.image_singleton]
  rw [← hm]
  ext z
  have hk : z ∈ (AdicCompletion.eval I A n).ker ↔
      z ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) :=
    Iff.of_eq (congrArg (fun N : Submodule A (AdicCompletion I A) => z ∈ N) hker.symm)
  refine Iff.trans ?_ hk
  rw [RingHom.mem_ker, LinearMap.mem_ker]
  change AdicCompletion.evalₐ I n z = 0 ↔ _
  rw [← AdicCompletion.factor_eval_eq_evalₐ I z he.le]
  exact map_eq_zero_iff (Ideal.quotientEquivAlgOfEq A he) (Ideal.quotientEquivAlgOfEq A he).injective

private theorem completion_trunc_bijective (T : CommAlgCat.{u} P) (n : ℕ) :
    Function.Bijective (truncMap (toCompletion T) n) := by
  let t := algebraMap P T (algebraMap S P h)
  let I := Ideal.span {t}
  let ev := AdicCompletion.evalₐ I n
  have he : RingHom.ker ev.toRingHom =
      level (algebraMap P (AdicCompletion I T) (algebraMap S P h)) n := by
    rw [IsScalarTower.algebraMap_apply P T (AdicCompletion I T)]
    exact completion_principal_ker t n
  let e := (Ideal.quotEquivOfEq he.symm).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ I n))
  have heq (x : trunc T n) : e (truncMap (toCompletion T) n x) = x := by
    obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I ^ n)) x
    change e (Ideal.Quotient.mk _ (AdicCompletion.of I T b)) = Ideal.Quotient.mk _ b
    exact AdicCompletion.evalₐ_of I n b
  exact ⟨Function.LeftInverse.injective heq, fun y =>
    ⟨e y, e.injective (heq (e y))⟩⟩

end

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Completion induces an isomorphism at each
positive precision, in particular B/hB → D/hD. -/
theorem completion_trunc (U : Setup P R) (a : ℕ) :
    Function.Bijective (truncMap (toCompletion U.B) (a+1)) :=
  completion_trunc_bijective U.B (a+1)

section
variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra ℚ A] [Algebra ℚ A']

private theorem rational_unit (p : Nat.Primes) (z : ℤ) (hz : (z : ZMod p.val) ≠ 0) :
    IsUnit (z : A) := by
  have hz' : z ≠ 0 := fun h => hz (by rw [h, Int.cast_zero])
  simpa only [map_intCast] using
    (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hz') : IsUnit (z : ℚ)).map (algebraMap ℚ A)

private theorem rational_factor_lift {T T' : CommAlgCat.{u} P} (c : T →ₐ[P] T') (p : Nat.Primes)
    (n : ℕ) (hbij : Function.Bijective (atPrimeMap p (truncMap c n).toRingHom))
    (a : T →+* A) (b : T' →+* A') (j : A →+* A') (hcomm : j.comp a = b.comp c.toRingHom)
    (ha : a (algebraMap P T (algebraMap S P h)) ^ n = 0)
    (hb : b (algebraMap P T' (algebraMap S P h)) ^ n = 0) :
    ∃ g : T' →+* A, g.comp c.toRingHom = a ∧ j.comp g = b := by
  let e := RingEquiv.ofBijective _ hbij
  obtain ⟨a', ha'⟩ := primeTrunc_factor p T n a ha (rational_unit p)
  obtain ⟨b', hb'⟩ := primeTrunc_factor p T' n b hb (rational_unit p)
  have he : e.toRingHom.comp (primeTruncCoe p T n) =
      (primeTruncCoe p T' n).comp c.toRingHom := primeTrunc_map_comp p c n
  have hba : b'.comp e.toRingHom = j.comp a' := by
    apply primeTrunc_ext p T n
    rw [RingHom.comp_assoc, he, ← RingHom.comp_assoc, hb', RingHom.comp_assoc, ha', hcomm]
  refine ⟨(a'.comp e.symm.toRingHom).comp (primeTruncCoe p T' n), ?_, ?_⟩
  · ext x
    change a' (e.symm (primeTruncCoe p T' n (c x))) = a x
    have hx : e (primeTruncCoe p T n x) = primeTruncCoe p T' n (c x) :=
      RingHom.congr_fun he x
    rw [← hx, e.symm_apply_apply]
    exact RingHom.congr_fun ha' x
  · ext y
    change j (a' (e.symm (primeTruncCoe p T' n y))) = b y
    have hba' (w : Localization (primeDenoms p (trunc T n))) : b' (e w) = j (a' w) :=
      RingHom.congr_fun hba w
    rw [← hba', e.apply_symm_apply]
    exact RingHom.congr_fun hb' y

end

section
open CategoryTheory

private theorem assemble_factor_maps (U : Setup P R) {A A' : Type u}
    [CommRing A] [CommRing A'] (a : P →+* A) (b : U.B →+* A') (J : A →+* A')
    (hc : J.comp a = b.comp (algebraMap P U.B))
    (hg : ∀ l : Nat.Primes, ∃ g : U.E l →+* A,
      g.comp (algebraMap P (U.E l)) = a ∧
      J.comp g = b.comp (Sigma.ι (fun l => CommAlgCat.of P (U.E l)) l).hom.toRingHom) :
    let := a.toAlgebra
    ∃ H : U.B →ₐ[P] A, J.comp H.toRingHom = b := by
  let family := fun l : Nat.Primes => CommAlgCat.of P (U.E l)
  let ι (l : Nat.Primes) : U.E l →ₐ[P] U.B := (Sigma.ι family l).hom
  choose g hg using hg
  let : Algebra P A := a.toAlgebra
  let f (l : Nat.Primes) : family l ⟶ CommAlgCat.of P A :=
    CommAlgCat.ofHom { g l with commutes' := RingHom.congr_fun (hg l).1 }
  let H : U.B →ₐ[P] A := (Sigma.desc f).hom
  have hH (l : Nat.Primes) : H.comp (ι l) = (f l).hom :=
    congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc f l)
  have hJH : J.comp H.toRingHom = b := by
    let : Algebra P A' := (b.comp (algebraMap P U.B)).toAlgebra
    let jh : U.B ⟶ CommAlgCat.of P A' :=
      CommAlgCat.ofHom { J.comp H.toRingHom with
        commutes' := fun x => by
          change J (H (algebraMap P U.B x)) = b (algebraMap P U.B x)
          rw [AlgHom.commutes]
          exact RingHom.congr_fun hc x }
    let bh : U.B ⟶ CommAlgCat.of P A' :=
      CommAlgCat.ofHom { b with commutes' := fun _ => rfl }
    have he : jh = bh := by
      apply Sigma.hom_ext
      intro l
      apply CommAlgCat.hom_ext
      exact AlgHom.ext fun x => by
        change J (H (ι l x)) = b (ι l x)
        rw [← AlgHom.comp_apply, hH]
        exact RingHom.congr_fun (hg l).2 x
    exact congrArg (fun m => m.hom.toRingHom) he
  exact ⟨H, hJH⟩

private theorem rational_trunc_B (U : Setup P R) (n : ℕ) (hn : 0 < n) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := U.B)
      (Algebra.ofId _ _) n).toRingHom) := by
  classical
  let T := CommAlgCat.of P P
  let A := ℚ ⊗[ℤ] trunc T n
  let A' := ℚ ⊗[ℤ] trunc U.B n
  let c : T →ₐ[P] U.B := Algebra.ofId _ _
  let J : A →ₐ[ℚ] A' := rationalMap (truncMap c n).toRingHom
  let i : trunc T n →+* A := Algebra.TensorProduct.includeRight.toRingHom
  let i' : trunc U.B n →+* A' := Algebra.TensorProduct.includeRight.toRingHom
  let a : P →+* A := i.comp (reduction T n)
  let b : U.B →+* A' := i'.comp (reduction U.B n)
  have hc : J.toRingHom.comp a = b.comp c.toRingHom := by
    ext x
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  have ha : a (algebraMap S P h) ^ n = 0 := by
    rw [← map_pow]
    have he : reduction T n (algebraMap S P h ^ n) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [level, Ideal.span_singleton_pow, Algebra.algebraMap_self_apply]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.comp_apply, he, map_zero]
  have hb : b (algebraMap P U.B (algebraMap S P h)) ^ n = 0 := by
    have hcb : J (a (algebraMap S P h)) = b (algebraMap P U.B (algebraMap S P h)) :=
      RingHom.congr_fun hc _
    rw [← hcb, ← map_pow J, ha, map_zero]
  let family := fun l : Nat.Primes => CommAlgCat.of P (U.E l)
  let ι (l : Nat.Primes) : U.E l →ₐ[P] U.B := (Sigma.ι family l).hom
  have hg (l : Nat.Primes) : ∃ g : U.E l →+* A,
      g.comp (algebraMap P (U.E l)) = a ∧ J.toRingHom.comp g = b.comp (ι l).toRingHom := by
    let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
    let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
    have h₂₃ : p₂ ≠ p₃ := fun h => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val h)
    let p := if l = p₂ then p₃ else p₂
    have hne : l ≠ p := by
      dsimp only [p]
      split_ifs with he
      · exact he.trans_ne h₂₃
      · exact he
    let k : T →ₐ[P] family l := Algebra.ofId _ _
    have hbij : Function.Bijective (atPrimeMap p (truncMap k n).toRingHom) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact other_prime_trunc U p l hne m
    have hι : (ι l).toRingHom.comp k.toRingHom = c.toRingHom :=
      RingHom.ext (AlgHom.commutes (ι l))
    exact rational_factor_lift k p n hbij a (b.comp (ι l).toRingHom) J.toRingHom
      (by calc
        _ = b.comp c.toRingHom := hc
        _ = b.comp ((ι l).toRingHom.comp k.toRingHom) := congrArg b.comp hι.symm
        _ = _ := rfl) ha
      (by
        change b (ι l (algebraMap P (U.E l) (algebraMap S P h))) ^ n = 0
        rw [AlgHom.commutes]
        exact hb)
  let : Algebra P A := a.toAlgebra
  obtain ⟨H, hJH⟩ := assemble_factor_maps U a b J.toRingHom hc hg
  have hHz : H (algebraMap P U.B (algebraMap S P h)) ^ n = 0 := by
    rw [AlgHom.commutes]
    exact ha
  let H₀ : trunc U.B n →+* A := Ideal.Quotient.lift _ H.toRingHom (level_le_ker hHz)
  let Hℚ : A' →ₐ[ℚ] A := Algebra.TensorProduct.lift (Algebra.ofId ℚ A) H₀.toIntAlgHom
    (fun _ _ => Commute.all _ _)
  have hHℚ (x : trunc U.B n) : Hℚ (i' x) = H₀ x := by
    change Hℚ (1 ⊗ₜ[ℤ] x) = H₀ x
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hleft : Hℚ.comp J = AlgHom.id ℚ A := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun x => (Hℚ.comp J).commutes x
    · ext x
      obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level (algebraMap P T (algebraMap S P h)) n)) x
      change Hℚ (i' (reduction U.B n (c y))) = i (reduction T n y)
      rw [hHℚ]
      exact AlgHom.commutes H y
  have hright : J.comp Hℚ = AlgHom.id ℚ A' := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun x => (J.comp Hℚ).commutes x
    · ext x
      obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level (algebraMap P U.B (algebraMap S P h)) n)) x
      change J (Hℚ (i' (reduction U.B n y))) = i' (reduction U.B n y)
      rw [hHℚ]
      exact RingHom.congr_fun hJH y
  exact ⟨(show Function.LeftInverse Hℚ J from AlgHom.congr_fun hleft).injective,
    (show Function.RightInverse Hℚ J from AlgHom.congr_fun hright).surjective⟩

end

open PrimePowerPresentation

section
open DeltaRing

section
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

private theorem delta_mul_frobenius (x y : A) :
    delta p (x * y) = x ^ p * delta p y + delta p x * frobenius p A y := by
  rw [delta_mul, frobenius_apply]
  ring

private theorem delta_pow_of_division {x b v : A}
    (hf : frobenius p A x = p * b) (hx : x ^ p = p * v) (hd : delta p x = b - v) (n : ℕ) :
    delta p (x ^ (n+1)) = (p : A) ^ n * (b ^ (n+1) - v ^ (n+1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n+1), delta_mul_frobenius, ih, ← pow_mul, Nat.mul_comm (n+1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ (p : A) n, pow_succ b (n+1), pow_succ v (n+1)]
    ring

private theorem frobenius_next_division {x b : A} (hx : frobenius p A x = p * b) :
    let v := b - delta p x
    x ^ p = p * v ∧ frobenius p A v = p * ((p : A) ^ (p - 2) * b ^ p) := by
  let v := b - delta p x
  have hv : x ^ p = (p : A) * v := by
    rw [frobenius_apply] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := delta_pow_of_division hx hv (show delta p x = b - v by dsimp [v]; ring) (p-1)
  rw [hp1, hv, delta_mul_frobenius, delta_natCast_self, frobenius_apply] at hd
  change frobenius p A v = _
  rw [frobenius_apply]
  have he : (p : A) ^ p = (p : A) ^ (p-1) * p := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : (p : A) ^ (p-1) = p * (p : A) ^ (p-2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

-- Track both v and the integral element representing φ(v)/p. The recursion never
-- divides in the quotient, so it applies before p-regularity has been established.
private def divisions (x b : A) : ℕ → A × A
  | 0 => (x, b)
  | n+1 => let t := divisions x b n
           (t.2 - delta p t.1, (p : A) ^ (p-2) * t.2 ^ p)

private theorem divisions_spec (x b : A) (h : frobenius p A x = p * b) (n : ℕ) :
    frobenius p A (divisions (p := p) x b n).1 = p * (divisions (p := p) x b n).2 ∧
    (divisions (p := p) x b n).1 ^ p = p * (divisions (p := p) x b (n+1)).1 := by
  have hf : ∀ j, frobenius p A (divisions (p := p) x b j).1 = p * (divisions (p := p) x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (frobenius_next_division ih).2
  exact ⟨hf n, (frobenius_next_division (hf n)).1⟩

end

section
local instance towerPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem factor_h_delta_stable (U : Setup P R) (p : Nat.Primes) :
    let E := CommAlgCat.of P (U.E p)
    ∀ y ∈ level (algebraMap P E (algebraMap S P h)) 1,
      delta p.val y ∈ level (algebraMap P E (algebraMap S P h)) 1 := by
  let := U.toAmbient.deltaRing p
  let t := algebraMap S P h
  let c := algebraMap P (U.E p)
  change ∀ y ∈ level (c t) 1, delta p.val y ∈ level (c t) 1
  rw [level, pow_one, forall_delta_mem_span_iff]
  rintro y ⟨⟩
  rw [← (U.coeff_isDeltaMap p).map_delta]
  exact Ideal.mem_span_singleton.mpr (map_dvd c (Ideal.mem_span_singleton.mp (special_h_delta_mem U p)))

private theorem divided_generators (U : Setup P R) (p : Nat.Primes) :
    let E := CommAlgCat.of P (U.E p)
    let T := trunc E 1
    let P₀ := trunc (CommAlgCat.of P P) 1
    let c : P₀ →ₐ[P] T := truncMap (T := CommAlgCat.of P P) (T' := E) (Algebra.ofId _ _) 1
    ∃ w : U.indices → ℕ → T,
      (∀ s, c (algebraMap P P₀ (U.x s)) ^ p.val = p.val * w s 0) ∧
      (∀ s n, w s n ^ p.val = p.val * w s (n+1)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom c.toRingHom (fun k : U.indices × ℕ => w k.1 k.2)) := by
  let := U.toAmbient.deltaRing p
  let E := CommAlgCat.of P (U.E p)
  let T := trunc E 1
  let P₀ := trunc (CommAlgCat.of P P) 1
  let c : P₀ →ₐ[P] T := truncMap (T := CommAlgCat.of P P) (T' := E) (Algebra.ofId _ _) 1
  let r := reduction E 1
  let t := algebraMap S P h
  let i := algebraMap P (U.E p)
  let a := r.comp i
  let : DeltaRing p.val T := quotient (level (i t) 1) (factor_h_delta_stable U p)
  have hr : IsDeltaMap p.val r := isDeltaMap_quotient_mk (factor_h_delta_stable U p)
  have ha : IsDeltaMap p.val a := hr.comp (U.coeff_isDeltaMap p)
  let b (s : U.indices) := r (U.generator p s)
  let x (s : U.indices) := a (U.x s)
  have hbase (s) : frobenius p.val T (x s) = (p.val : T) * b s := by
    have hq : (a.comp (algebraMap S P)) h = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [level, pow_one]
      exact Ideal.mem_span_singleton_self _
    have hq' : a (algebraMap S P (qInt p.val)) = (p.val : T) := qInt_special _ hq _
    calc
      _ = a (frobenius p.val P (U.x s)) := (RingHom.congr_fun ha.comp_frobenius _).symm
      _ = a (U.lambda.adams p.val (U.x s)) := congrArg a (U.toAmbient.frobenius_deltaRing p _)
      _ = _ := by
        change r (i _) = _
        rw [← U.mul_generator, map_mul, ← hq']
        rfl
  let w (s : U.indices) (n : ℕ) := (divisions (p := p.val) (x s) (b s) (n+1)).1
  let G := MvPolynomial.eval₂Hom c.toRingHom (fun k : U.indices × ℕ => w k.1 k.2)
  refine ⟨w, fun s => (divisions_spec (x s) (b s) (hbase s) 0).2,
    fun s n => (divisions_spec (x s) (b s) (hbase s) (n+1)).2, ?_⟩
  have hw (s n) : w s n ∈ G.range :=
    ⟨MvPolynomial.X (s, n), MvPolynomial.eval₂Hom_X' ..⟩
  have hc (z : P) : a z ∈ G.range :=
    ⟨MvPolynomial.C (algebraMap P P₀ z), MvPolynomial.eval₂Hom_C ..⟩
  have hb (s) : b s ∈ G.range := by
    have he : b s = w s 0 + a (delta p.val (U.x s)) := by
      change b s = b s - delta p.val (a (U.x s)) + a (delta p.val (U.x s))
      rw [ha.map_delta, sub_add_cancel]
    rw [he]
    exact G.range.add_mem (hw s 0) (hc _)
  have hβ (s : U.indices) (n : ℕ) : (divisions (p := p.val) (x s) (b s) n).2 ∈ G.range := by
    induction n with
    | zero => exact hb s
    | succ n ih =>
      exact G.range.mul_mem (G.range.pow_mem (natCast_mem G.range _) _) (G.range.pow_mem ih _)
  have hδ (z : T) (hz : z ∈ G.range) : delta p.val z ∈ G.range := by
    obtain ⟨v, rfl⟩ := hz
    induction v using MvPolynomial.induction_on with
    | C z =>
      obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level
        (algebraMap P (CommAlgCat.of P P) t) 1)) z
      change delta p.val (G (MvPolynomial.C (algebraMap P P₀ y))) ∈ G.range
      rw [show G (MvPolynomial.C (algebraMap P P₀ y)) = a y from MvPolynomial.eval₂Hom_C .., ← ha.map_delta]
      exact hc _
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, delta_add]
      exact G.range.add_mem (G.range.add_mem h₁ h₂) ⟨_, map_addCorrection G v₁ v₂⟩
    | mul_X v k ih =>
      obtain ⟨s,n⟩ := k
      have hdx : delta p.val (w s n) ∈ G.range := by
        have hw' : w s (n+1) = (divisions (p := p.val) (x s) (b s) (n+1)).2 -
            delta p.val (w s n) := rfl
        rw [show delta p.val (w s n) = (divisions (p := p.val) (x s) (b s) (n+1)).2 -
            w s (n+1) by rw [hw']; abel]
        exact G.range.sub_mem (hβ s (n+1)) (hw s (n+1))
      rw [map_mul, show G (MvPolynomial.X (s, n)) = w s n from MvPolynomial.eval₂Hom_X' ..,
        delta_mul]
      exact G.range.add_mem (G.range.add_mem (G.range.mul_mem (G.range.pow_mem ⟨_, rfl⟩ _) hdx)
        (G.range.mul_mem (G.range.pow_mem (hw s n) _) ih))
        (G.range.mul_mem (G.range.mul_mem (natCast_mem G.range _) ih) hdx)
  intro z
  obtain ⟨e, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level (i t) 1)) z
  obtain ⟨v, rfl⟩ := (Ideal.Quotient.mk_surjective (I := U.deltaRelations p)) e
  let j := r.comp (Ideal.Quotient.mk (U.deltaRelations p))
  change j v ∈ G.range
  induction v using MvPolynomial.induction_on with
  | C v => exact hc v
  | add v w hv hw => rw [map_add]; exact G.range.add_mem hv hw
  | mul_X v k hv =>
    rw [map_mul]
    apply G.range.mul_mem hv
    obtain ⟨s,n⟩ := k
    induction n with
    | zero => exact hb s
    | succ n ih =>
      let := U.freeDelta p
      let mk : MvPolynomial (U.indices × ℕ) P →+* U.E p := Ideal.Quotient.mk (U.deltaRelations p)
      have hmk : IsDeltaMap p.val mk :=
        isDeltaMap_mk_deltaStabilization _
      have hj := hr.comp hmk
      change (r.comp mk) (MvPolynomial.X (s,n+1)) ∈ G.range
      rw [← U.freeDelta_X p s n, hj.map_delta]
      exact hδ _ ih

end
end

section

/-- A presentation of the special fibre by the recursive divided powers. The map to
rational fractions is injective because p cancels in every finite set of relations. -/
private theorem special_division_presentation (U : Setup P R) (p : Nat.Primes) :
    let E := CommAlgCat.of P (U.E p)
    let T := trunc E 1
    let P₀ := trunc (CommAlgCat.of P P) 1
    let x := fun s => algebraMap P P₀ (U.x s)
    let I := divisionIdeal p.val x
    ∃ (k : T →+* ℚ ⊗[ℤ] P₀) (e : (MvPolynomial (U.indices × ℕ) P₀ ⧸ I) ≃+* T),
      Function.Injective k ∧ k.comp (algebraMap P T) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) ∧
      ∀ a : P₀, e (Ideal.Quotient.mk I (MvPolynomial.C a)) =
        (truncMap (T := CommAlgCat.of P P) (T' := E) (Algebra.ofId _ _) 1) a := by
  let E := CommAlgCat.of P (U.E p)
  let T := trunc E 1
  let P₀ := trunc (CommAlgCat.of P P) 1
  let x := fun s => algebraMap P P₀ (U.x s)
  let c : P₀ →ₐ[P] T := truncMap (T := CommAlgCat.of P P) (T' := E) (Algebra.ofId _ _) 1
  let t : T →ₐ[P] trunc U.B 1 := truncMap (T := E) (T' := U.B)
    (Sigma.ι (fun l => CommAlgCat.of P (U.E l)) p).hom 1
  let f := (truncMap (T := CommAlgCat.of P P) (T' := U.B) (Algebra.ofId _ _) 1).toRingHom
  let J := AlgEquiv.ofBijective (rationalMap f) (rational_trunc_B U 1 Nat.one_pos)
  let incl : P₀ →+* ℚ ⊗[ℤ] P₀ := Algebra.TensorProduct.includeRight.toRingHom
  let k := J.symm.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight.toRingHom.comp t.toRingHom)
  have hk : k.comp c.toRingHom = incl := by
    ext a
    obtain ⟨z,rfl⟩ := (Ideal.Quotient.mk_surjective (I := level
      (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1)) a
    apply J.injective
    change J (J.symm (1 ⊗ₜ[ℤ] t (c (algebraMap P P₀ z)))) = J (1 ⊗ₜ[ℤ] algebraMap P P₀ z)
    rw [J.apply_symm_apply, c.commutes, t.commutes]
    symm
    change rationalMap f (1 ⊗ₜ[ℤ] algebraMap P P₀ z) = _
    rw [rationalMap, Algebra.TensorProduct.map_tmul]
    rfl
  have : Module.Flat ℤ P₀ := special_coefficient_flat U
  have hi : Function.Injective incl :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hr : IsRegular (p.val : P₀) := by
    apply isLeftRegular_iff_isRegular.mp
    have h := Module.Flat.isSMulRegular_of_isRegular (M := P₀)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using h
  obtain ⟨w,h₀,hw,hsurj⟩ := divided_generators U p
  obtain ⟨e,hinj,he⟩ := division_quotient_embedding p.val x c.toRingHom w h₀ hw hsurj k
    (hk ▸ hi) (cancel_divisionIdeal U.lower p.val p.property.pos hr x (U.koszul_mod_h_prime p))
  refine ⟨k,e,hinj, RingHom.ext (fun z => RingHom.congr_fun hk (algebraMap P P₀ z)), ?_⟩
  exact fun a => (he (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C ..)

end

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. Rational fractions embed the localized p-factor
modulo h into the rationalization of P₀, extending the prescribed coefficient map. -/
theorem one_prime_injective (U : Setup P R) (p : Nat.Primes) :
    let T := trunc (CommAlgCat.of P (U.E p)) 1
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ f : Localization (primeDenoms p T) →+* ℚ ⊗[ℤ] P₀,
      Function.Injective f ∧
      (f.comp (algebraMap T _)).comp (algebraMap P T) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) := by
  let T := trunc (CommAlgCat.of P (U.E p)) 1
  obtain ⟨k,_,hk,hc,_⟩ := special_division_presentation U p
  have hu (s : primeDenoms p T) : IsUnit (k s) := by
    obtain ⟨z,hz,hz'⟩ := s.property
    have hs : (z : T) = s.val := hz'
    rw [← hs, map_intCast]
    exact rational_unit p z hz
  let f : Localization (primeDenoms p T) →+* _ := IsLocalization.lift hu
  have hf : f.comp (algebraMap T _) = k := IsLocalization.lift_comp hu
  refine ⟨f, (IsLocalization.injective_iff_map_algebraMap_eq (primeDenoms p T) f).mpr ?_,
    by rw [hf]; exact hc⟩
  intro x y
  exact ⟨congrArg f, fun hxy => congrArg _ (hk (by simpa only [← hf, RingHom.comp_apply] using hxy))⟩

section

open PrimePowerPresentation PrimePowerEnvelope DividedPowers Crystalline

private theorem unitCancel_range {A L : Type*} [CommRing A] [CommRing L]
    (f : A →+* L) (a : A) (ha : IsUnit a) (y : L) (hy : f a * y ∈ f.range) :
    y ∈ f.range := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨b,hb⟩ := hy
  refine ⟨(↑u⁻¹ : A) * b, ?_⟩
  rw [map_mul, hb, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- Map the recursive division generators to the iterated divided powers in C.
Prime-to-p coefficients recover the other divided powers, and clearing a power
of p detects injectivity in the common rational algebra. -/
private theorem special_pd_comparison (U : Setup P R) (p : Nat.Primes) :
    let T := trunc (CommAlgCat.of P (U.E p)) 1
    let C := U.toPresentation.C
    ∃ g : T →+* C, g.comp (algebraMap P T) = algebraMap P C ∧
      Function.Injective (atPrimeMap p g) ∧ Function.Surjective (atPrimeMap p g) := by
  classical
  let A := trunc (CommAlgCat.of P P) 1
  let T := trunc (CommAlgCat.of P (U.E p)) 1
  let D := U.toPresentation.specialEnvelope
  let C := U.toPresentation.C
  let δ := D.object.dividedPowers
  let x := fun s => algebraMap P A (U.x s)
  let c : A →+* C := D.algebraMap.toRingHom
  let I := divisionIdeal p.val x
  let V := MvPolynomial (U.indices × ℕ) A ⧸ I
  let v (s : U.indices) := pdTower δ p.val (c (x s))
  have hx (s : U.indices) : c (x s) ∈ D.object.ideal := by
    apply D.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    apply Ideal.mem_map_of_mem
    change U.x s ∈ RingHom.ker U.ε.toRingHom
    rw [← U.generates]
    exact Ideal.subset_span ⟨s,rfl⟩
  let G := MvPolynomial.eval₂Hom c (fun j : U.indices × ℕ => v j.1 (j.2+1))
  have hI : I ≤ RingHom.ker G := by
    apply Ideal.span_le.mpr
    rintro _ (⟨s,rfl⟩ | ⟨⟨s,n⟩,rfl⟩)
    · change G (MvPolynomial.C (x s) ^ p.val - (p.val : MvPolynomial _ A) * MvPolynomial.X (s,0)) = 0
      rw [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero]
      rw [show G (MvPolynomial.C (x s)) = c (x s) from MvPolynomial.eval₂Hom_C ..,
        show G (MvPolynomial.X (s,0)) = v s 1 from MvPolynomial.eval₂Hom_X' ..]
      exact pdTower_pow δ p.property.pos (hx s) 0
    · change G (MvPolynomial.X (s,n) ^ p.val - (p.val : MvPolynomial _ A) * MvPolynomial.X (s,n+1)) = 0
      rw [map_sub, map_mul, map_pow, map_natCast, sub_eq_zero]
      rw [show G (MvPolynomial.X (s,n)) = v s (n+1) from MvPolynomial.eval₂Hom_X' ..,
        show G (MvPolynomial.X (s,n+1)) = v s (n+1+1) from MvPolynomial.eval₂Hom_X' ..]
      exact pdTower_pow δ p.property.pos (hx s) (n+1)
  obtain ⟨k,e,hk,hkc,he⟩ := special_division_presentation U p
  let g₀ : V →+* C := Ideal.Quotient.lift I G hI
  let g : T →+* C := g₀.comp e.symm.toRingHom
  have hg (a : A) : g (e (Ideal.Quotient.mk I (MvPolynomial.C a))) = c a := by
    change g₀ (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact MvPolynomial.eval₂Hom_C ..
  have hgP : g.comp (algebraMap P T) = algebraMap P C := by
    ext a
    exact ((congrArg g ((he (algebraMap P A a)).trans (AlgHom.commutes _ a))).symm).trans (hg _)
  let f := atPrimeMap p g
  let iT := algebraMap T (Localization (primeDenoms p T))
  let iC := algebraMap C (Localization (primeDenoms p C))
  have hf (z : T) : f (iT z) = iC (g z) := RingHom.congr_fun (atPrimeMap_comp p g) z
  have hunit (z : ℤ) (hz : (z : ZMod p.val) ≠ 0) : IsUnit (z : Localization (primeDenoms p T)) := by
    have hs : (z : T) ∈ primeDenoms p T := ⟨z,hz,rfl⟩
    simpa only [map_intCast] using IsLocalization.map_units (Localization (primeDenoms p T)) ⟨_,hs⟩
  have hsurj : Function.Surjective f := by
    let : Fact p.val.Prime := ⟨p.property⟩
    have hcancel (m : ℕ) (hm : ¬ p.val ∣ m) (y : Localization (primeDenoms p C))
        (hy : (m : Localization (primeDenoms p C))*y ∈ f.range) : y ∈ f.range := by
      have hh : ((m : ℤ) : ZMod p.val) ≠ 0 := by
        rw [Int.cast_natCast]
        exact fun hz => hm ((ZMod.natCast_eq_zero_iff m p.val).mp hz)
      exact unitCancel_range f (m : Localization (primeDenoms p T))
        (by simpa only [Int.cast_natCast] using hunit m hh) y (by simpa only [map_natCast] using hy)
    have hcoeff (a : A) : iC (c a) ∈ f.range :=
      ⟨iT (e (Ideal.Quotient.mk I (MvPolynomial.C a))), (hf _).trans (congrArg iC (hg a))⟩
    have ht (s : U.indices) (n : ℕ) : iC (v s n) ∈ f.range := by
      cases n with
      | zero => exact hcoeff _
      | succ n =>
        refine ⟨iT (e (Ideal.Quotient.mk I (MvPolynomial.X (s,n)))), (hf _).trans (congrArg iC ?_)⟩
        change g₀ (e.symm (e _)) = _
        rw [e.symm_apply_apply]
        exact MvPolynomial.eval₂Hom_X' ..
    have hgen : U.toPresentation.J.map (algebraMap P A) = Ideal.span (Set.range x) := by
      rw [show U.toPresentation.J = Ideal.span (Set.range U.x) from U.generates.symm,
        Ideal.map_span, ← Set.range_comp]
      rfl
    have hall := envelope_generated (botDPRing A) D x (hgen.trans (bot_sup_eq _).symm) (f.range.comap iC) hcoeff (fun s n =>
      dpow_mem_of_tower δ p iC f.range hcancel (hx s) (ht s) n 0)
    intro y
    obtain ⟨⟨a,d⟩,hd⟩ := IsLocalization.surj (primeDenoms p C) y
    obtain ⟨z,hz,hz'⟩ := d.property
    have hden : (z : C) = d.val := hz'
    apply unitCancel_range f (z : Localization (primeDenoms p T)) (hunit z hz) y
    rw [map_intCast, mul_comm, ← map_intCast iC, hden]
    exact hd ▸ hall a
  have hinj : Function.Injective g := by
    obtain ⟨r,hr⟩ := envelope_rational_map D
    let rC : C →+* ℚ ⊗[ℤ] A := r
    have hcomp : rC.comp g = k := by
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      obtain ⟨m,a,ha⟩ := clear_division_denominators p.val x z
      have eqc : rC (g (e (Ideal.Quotient.mk I (MvPolynomial.C a)))) =
          k (e (Ideal.Quotient.mk I (MvPolynomial.C a))) := by
        rw [hg]
        obtain ⟨b,rfl⟩ := (Ideal.Quotient.mk_surjective (I := level
          (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1)) a
        change r (c (algebraMap P A b)) = k (e (Ideal.Quotient.mk I (MvPolynomial.C (algebraMap P A b))))
        rw [he, AlgHom.commutes]
        exact (RingHom.congr_fun hr _).trans (RingHom.congr_fun hkc b).symm
      rw [← ha] at eqc
      simp only [map_mul, map_pow, map_natCast] at eqc
      have hunitQ : IsUnit (p.val : ℚ ⊗[ℤ] A) := by
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
          (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℚ) ≠ 0)).map (algebraMap ℚ _)
      exact (hunitQ.pow m).mul_left_cancel eqc
    intro a b h
    apply hk
    rw [← hcomp]
    exact congrArg rC h
  refine ⟨g,hgP,?_,hsurj⟩
  apply (IsLocalization.injective_iff_map_algebraMap_eq (primeDenoms p T) f).mpr
  intro a b
  refine ⟨congrArg f, fun hab => ?_⟩
  rw [hf,hf] at hab
  obtain ⟨d,hd⟩ := (IsLocalization.eq_iff_exists (primeDenoms p C) _).mp hab
  obtain ⟨z,hz,hz'⟩ := d.property
  have hden : (z : C) = d.val := hz'
  apply (IsLocalization.eq_iff_exists (primeDenoms p T) _).mpr
  refine ⟨⟨(z : T),z,hz,rfl⟩, hinj ?_⟩
  simpa only [map_mul,map_intCast,hden] using hd

end

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. At p the special fibre of the p-factor identifies
with the ordinary PD envelope localized at p, over the localized coefficients. -/
theorem one_prime_fiber (U : Setup P R) (p : Nat.Primes) :
    let T := trunc (CommAlgCat.of P (U.E p)) 1
    let C := U.toPresentation.C
    ∃ e : Localization (primeDenoms p T) ≃+* Localization (primeDenoms p C),
      e.toRingHom.comp (atPrimeMap p (algebraMap P T)) = atPrimeMap p (algebraMap P C) := by
  obtain ⟨g,hg,hinj,hsurj⟩ := special_pd_comparison U p
  refine ⟨RingEquiv.ofBijective (atPrimeMap p g) ⟨hinj,hsurj⟩, ?_⟩
  apply IsLocalization.ringHom_ext (primeDenoms p P)
  change ((atPrimeMap p g).comp (atPrimeMap p (algebraMap P _))).comp _ = _
  rw [RingHom.comp_assoc, atPrimeMap_comp, ← RingHom.comp_assoc, atPrimeMap_comp,
    RingHom.comp_assoc, hg, atPrimeMap_comp]

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The ordinary special fibre embeds in
P₀ ⊗ ℚ by the rational fraction map extending the coefficients of P₀. -/
theorem integral_fiber_embedding (U : Setup P R) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ f : U.toPresentation.C →+* ℚ ⊗[ℤ] P₀, Function.Injective f ∧
      f.comp (algebraMap P U.toPresentation.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let T := fun p => trunc (CommAlgCat.of P (U.E p)) 1
  let C := U.toPresentation.C
  let a : P →+* ℚ ⊗[ℤ] P₀ :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀)
  have hp (p : Nat.Primes) : ∃ f : Localization (primeDenoms p C) →+* ℚ ⊗[ℤ] P₀,
      Function.Injective f ∧ f.comp ((algebraMap C _).comp (algebraMap P C)) = a := by
    obtain ⟨e, he⟩ := one_prime_fiber U p
    obtain ⟨f, hf, ha⟩ := one_prime_injective U p
    let j := (algebraMap C (Localization (primeDenoms p C))).comp (algebraMap P C)
    let k := (algebraMap (T p) (Localization (primeDenoms p (T p)))).comp (algebraMap P (T p))
    have hk : e.toRingHom.comp k = j := by
      rw [show k = (atPrimeMap p (algebraMap P (T p))).comp (algebraMap P _) from
        (atPrimeMap_comp p (algebraMap P (T p))).symm]
      calc
        _ = (e.toRingHom.comp (atPrimeMap p (algebraMap P (T p)))).comp (algebraMap P _) := rfl
        _ = j := by rw [he, atPrimeMap_comp]
    refine ⟨f.comp e.symm.toRingHom, hf.comp e.symm.injective, RingHom.ext fun x => ?_⟩
    change f (e.symm (j x)) = a x
    have he' : e (k x) = j x := RingHom.congr_fun hk x
    rw [← he', e.symm_apply_apply]
    exact RingHom.congr_fun ha x
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨f, hf, ha⟩ := hp p
  have hl : Function.Injective (algebraMap C (Localization (primeDenoms p C))) := by
    apply IsLocalization.injectiveₛ (M := primeDenoms p C)
    rintro _ ⟨z, hz, rfl⟩
    have hn : z ≠ 0 := fun h => hz (by
      change (z : ZMod p.val) = 0
      rw [h, Int.cast_zero])
    exact int_cast_regular_of_local_injections (fun l => (hp l).imp fun _ h => h.1) z hn
  change ∃ g : C →+* ℚ ⊗[ℤ] P₀, Function.Injective g ∧ g.comp (algebraMap P C) = a
  exact ⟨f.comp (algebraMap C _), hf.comp hl, ha⟩

section

open CategoryTheory

/-- After reduction at a positive precision and localization at p, the inclusion
of the p-factor into the coproduct is invertible. -/
private theorem factor_to_coproduct_bijective (U : Setup P R) (p : Nat.Primes) (m : ℕ) :
    let family := fun l : Nat.Primes => CommAlgCat.of P (U.E l)
    Function.Bijective (atPrimeMap p (truncMap (Sigma.ι family p).hom (m + 1)).toRingHom) := by
  classical
  let n := m + 1
  let family := fun l : Nat.Primes => CommAlgCat.of P (U.E l)
  let ι (l : Nat.Primes) : family l →ₐ[P] U.B := (Sigma.ι family l).hom
  let T := CommAlgCat.of P P
  let c (l : Nat.Primes) : T →ₐ[P] family l := Algebra.ofId _ _
  let L (A : CommAlgCat.{u} P) := Localization (primeDenoms p (trunc A n))
  let j (A : CommAlgCat.{u} P) := primeTruncCoe p A n
  let i (l : Nat.Primes) := atPrimeMap p (truncMap (ι l) n).toRingHom
  let k (l : Nat.Primes) := atPrimeMap p (truncMap (c l) n).toRingHom
  have hi (l) : (i l).comp (j (family l)) = (j U.B).comp (ι l).toRingHom :=
    primeTrunc_map_comp p (ι l) n
  have hk (l) : (k l).comp (j T) = (j (family l)).comp (c l).toRingHom :=
    primeTrunc_map_comp p (c l) n
  have hik (l) : (i p).comp (k p) = (i l).comp (k l) := by
    apply primeTrunc_ext p T n
    have hr (t) : ((i t).comp (k t)).comp (j T) =
        (j U.B).comp (algebraMap P U.B) := by
      rw [RingHom.comp_assoc, hk, ← RingHom.comp_assoc, hi]
      exact RingHom.ext fun x => congrArg (j U.B) ((ι t).commutes x)
    exact (hr p).trans (hr l).symm
  let a := (j (family p)).comp (c p).toRingHom
  let : Algebra P (L (family p)) := a.toAlgebra
  have hg (l : Nat.Primes) : ∃ g : family l →ₐ[P] L (family p),
      (i p).comp g.toRingHom = (j U.B).comp (ι l).toRingHom ∧
      (l = p → HEq g.toRingHom (j (family p))) := by
    by_cases he : l = p
    · subst l
      exact ⟨{ j (family p) with commutes' := fun _ => rfl }, hi p, fun _ => HEq.rfl⟩
    let e := RingEquiv.ofBijective (k l) (other_prime_trunc U p l he m)
    let g := ((k p).comp e.symm.toRingHom).comp (j (family l))
    have hgcoeff : g.comp (c l).toRingHom = a := by
      ext x
      change k p (e.symm (j (family l) (c l x))) = a x
      have hxl : e (j T x) = j (family l) (c l x) := RingHom.congr_fun (hk l) x
      rw [← hxl, e.symm_apply_apply]
      exact RingHom.congr_fun (hk p) x
    refine ⟨{ g with commutes' := RingHom.congr_fun hgcoeff }, ?_, fun h => (he h).elim⟩
    ext x
    change i p (k p (e.symm (j (family l) x))) = j U.B (ι l x)
    have hh (z) : i p (k p z) = i l (e z) := RingHom.congr_fun (hik l) z
    rw [hh, e.apply_symm_apply]
    exact RingHom.congr_fun (hi l) x
  choose g hg using hg
  let f (l : Nat.Primes) : family l ⟶ CommAlgCat.of P (L (family p)) := CommAlgCat.ofHom (g l)
  let H : U.B →ₐ[P] L (family p) := (Sigma.desc f).hom
  have hH (l) : H.comp (ι l) = g l := congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc f l)
  have hHz : H (algebraMap P U.B (algebraMap S P h)) ^ n = 0 := by
    rw [AlgHom.commutes]
    exact primeTrunc_pow p (family p) n
  obtain ⟨K, hK⟩ := primeTrunc_factor p U.B n H.toRingHom hHz (fun z hz => by
    have hm : (z : trunc (family p) n) ∈ primeDenoms p (trunc (family p) n) := ⟨z, hz, rfl⟩
    simpa only [map_intCast] using IsLocalization.map_units (L (family p)) ⟨_, hm⟩)
  have hleft : K.comp (i p) = RingHom.id _ := by
    apply primeTrunc_ext p (family p) n
    change (K.comp (i p)).comp (j (family p)) = _
    rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hK, RingHom.id_comp]
    exact (congrArg AlgHom.toRingHom (hH p)).trans (eq_of_heq ((hg p).2 rfl))
  have hc : (i p).comp a = (j U.B).comp (algebraMap P U.B) := by
    ext x
    exact (RingHom.congr_fun (hi p) (c p x)).trans (congrArg (j U.B) ((ι p).commutes x))
  let : Algebra P (L U.B) := ((j U.B).comp (algebraMap P U.B)).toAlgebra
  let G : U.B ⟶ CommAlgCat.of P (L U.B) :=
    CommAlgCat.ofHom (({ i p with commutes' := RingHom.congr_fun hc } :
      L (family p) →ₐ[P] L U.B).comp H)
  let J : U.B ⟶ CommAlgCat.of P (L U.B) :=
    CommAlgCat.ofHom { j U.B with commutes' := fun _ => rfl }
  have hG : G = J := by
    apply Sigma.hom_ext
    intro l
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    change i p (H (ι l x)) = j U.B (ι l x)
    rw [← AlgHom.comp_apply, hH]
    exact RingHom.congr_fun (hg l).1 x
  have hright : (i p).comp K = RingHom.id _ := by
    apply primeTrunc_ext p U.B n
    rw [RingHom.comp_assoc, hK, RingHom.id_comp]
    exact congrArg (fun m => m.hom.toRingHom) hG
  exact ⟨(show Function.LeftInverse K (i p) from RingHom.congr_fun hleft).injective,
    (show Function.RightInverse K (i p) from RingHom.congr_fun hright).surjective⟩

end

section

variable {A C Q : Type*} [CommRing A] [CommRing C] [CommRing Q]

/-- Denominators which work at every rational prime generate the unit ideal in ℤ. -/
private theorem mem_range_of_prime_multiples (f : C →+* Q) (x : Q)
    (hx : ∀ p : Nat.Primes, ∃ z : ℤ, (z : ZMod p.val) ≠ 0 ∧ (z : Q) * x ∈ f.range) :
    x ∈ f.range := by
  let I : Ideal ℤ := f.range.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ Q x)
  have hm (z : ℤ) : z ∈ I ↔ (z : Q) * x ∈ f.range := by
    change z • x ∈ f.range ↔ _
    rw [zsmul_eq_mul]
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span {d} = I := Ideal.span_singleton_generator I
  have hu : d.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨z, hz, hzx⟩ := hx ⟨p, hp⟩
    have hdz : d ∣ z := Ideal.mem_span_singleton.mp (hd.symm ▸ (hm z).mpr hzx)
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr ((Int.natCast_dvd.mpr hpd).trans hdz))
  have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I)
    (Int.isUnit_iff_natAbs_eq.mpr hu)
  have h1 : (1 : ℤ) ∈ I := ht ▸ Submodule.mem_top
  simpa only [Int.cast_one, one_mul] using (hm 1).mp h1

private theorem range_le_of_prime_fractions (a : A →+* Q) (c : C →+* Q)
    (h : ∀ p : Nat.Primes, ∃ g : Localization (primeDenoms p C) →+* Q,
      g.comp (algebraMap C _) = c ∧ a.range ≤ g.range) : a.range ≤ c.range := by
  rintro x ⟨b, rfl⟩
  apply mem_range_of_prime_multiples
  intro p
  obtain ⟨g, hg, hle⟩ := h p
  obtain ⟨y, hy⟩ := hle (show a b ∈ a.range from ⟨b, rfl⟩)
  obtain ⟨⟨v, d⟩, hd⟩ := IsLocalization.surj (primeDenoms p C) y
  obtain ⟨z, hz, hz'⟩ := d.property
  have he : (z : C) = d.val := hz'
  refine ⟨z, hz, v, ?_⟩
  calc
    c v = g (algebraMap C _ v) := (RingHom.congr_fun hg v).symm
    _ = g (y * algebraMap C _ d.val) := congrArg g hd.symm
    _ = _ := by rw [map_mul, ← he, map_intCast, map_intCast, hy, mul_comm]

/-- Identify two integral subrings by their common rational fractions at each prime. -/
private theorem equiv_of_prime_fractions (a : A →+* Q) (c : C →+* Q) (hc : Function.Injective c)
    (h : ∀ p : Nat.Primes, ∃ (e : Localization (primeDenoms p A) ≃+* Localization (primeDenoms p C))
      (g : Localization (primeDenoms p C) →+* Q), g.comp (algebraMap C _) = c ∧
      (g.comp e.toRingHom).comp (algebraMap A _) = a) :
    ∃ e : A ≃+* C, c.comp e.toRingHom = a := by
  have ha : Function.Injective a := by
    apply (injective_iff_map_eq_zero a).mpr
    intro x hx
    apply eq_zero_of_atPrime
    intro p
    obtain ⟨e, g, hg, he⟩ := h p
    have hi : Function.Injective g := (IsLocalization.injective_iff_map_algebraMap_eq
      (primeDenoms p C) g).mpr fun x y => ⟨congrArg g, fun hxy => congrArg _ (hc (by
        simpa only [← hg, RingHom.comp_apply] using hxy))⟩
    apply (hi.comp e.injective)
    exact (RingHom.congr_fun he x).trans (hx.trans (map_zero (g.comp e.toRingHom)).symm)
  have hac : a.range ≤ c.range := by
    apply range_le_of_prime_fractions
    intro p
    obtain ⟨e, g, hg, he⟩ := h p
    exact ⟨g, hg, fun _ ⟨x, hx⟩ => ⟨_, (RingHom.congr_fun he x).trans hx⟩⟩
  have hca : c.range ≤ a.range := by
    apply range_le_of_prime_fractions
    intro p
    obtain ⟨e, g, hg, he⟩ := h p
    refine ⟨g.comp e.toRingHom, he, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨e.symm (algebraMap C _ x), ?_⟩
    change g (e (e.symm _)) = c x
    rw [e.apply_symm_apply]
    exact RingHom.congr_fun hg x
  let a' := a.codRestrict c.range fun x => hac ⟨x, rfl⟩
  let ea := RingEquiv.ofBijective a' ⟨fun x y hxy => ha (congrArg Subtype.val hxy),
    fun x => by
      obtain ⟨b, hb⟩ := hca x.property
      exact ⟨b, Subtype.ext hb⟩⟩
  let ec := RingEquiv.ofBijective c.rangeRestrict
    ⟨fun x y hxy => hc (congrArg Subtype.val hxy), c.rangeRestrict_surjective⟩
  refine ⟨ea.trans ec.symm, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (ec.apply_symm_apply (ea x))

end

section

variable {A B Q : Type*} [CommRing A] [CommRing B] [CommRing Q] [Algebra ℚ Q]

/-- Ring homomorphisms to a rational algebra are determined on the coefficients
when the rationalized coefficient map is surjective. -/
private theorem eq_of_rationalMap_surjective (f : A →+* B)
    (hf : Function.Surjective (rationalMap f)) (g k : B →+* Q)
    (he : g.comp f = k.comp f) : g = k := by
  let lift (a : B →+* Q) : ℚ ⊗[ℤ] B →ₐ[ℚ] Q :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ Q) a.toIntAlgHom (fun _ _ => Commute.all _ _)
  have hl (a : B →+* Q) (b : B) : lift a (1 ⊗ₜ[ℤ] b) = a b := by
    dsimp only [lift]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hcomp : (lift g).comp (rationalMap f) = (lift k).comp (rationalMap f) := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun x => (((lift g).comp (rationalMap f)).commutes x).trans
        (((lift k).comp (rationalMap f)).commutes x).symm
    · refine AlgHom.ext fun x => ?_
      change lift g (rationalMap f (1 ⊗ₜ[ℤ] x)) = lift k (rationalMap f (1 ⊗ₜ[ℤ] x))
      rw [rationalMap, Algebra.TensorProduct.map_tmul]
      exact (hl g (f x)).trans ((RingHom.congr_fun he x).trans (hl k (f x)).symm)
  ext b
  obtain ⟨v, hv⟩ := hf (1 ⊗ₜ[ℤ] b)
  rw [← hl g b, ← hl k b, ← hv]
  exact AlgHom.congr_fun hcomp v

end

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. B/hB identifies with the ordinary PD envelope
over P. Rational triangular elimination determines the identification on all generators. -/
theorem integral_fiber (U : Setup P R) : Nonempty (trunc U.B 1 ≃ₐ[P] U.toPresentation.C) := by
  let T := CommAlgCat.of P P
  let P₀ := trunc T 1
  let B₀ := trunc U.B 1
  let C := U.toPresentation.C
  let Q := ℚ ⊗[ℤ] P₀
  let f := (truncMap (T := T) (T' := U.B) (Algebra.ofId _ _) 1).toRingHom
  have hf : Function.Bijective (rationalMap f) := rational_trunc_B U 1 Nat.one_pos
  let J := AlgEquiv.ofBijective (rationalMap f) hf
  let a : B₀ →+* Q := J.symm.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let base : P →+* Q := Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀)
  have ha : a.comp (algebraMap P B₀) = base := by
    ext x
    apply J.injective
    exact J.apply_symm_apply _
  obtain ⟨c, hc, hcbase⟩ := integral_fiber_embedding U
  have hloc (p : Nat.Primes) : ∃ (e : Localization (primeDenoms p B₀) ≃+* Localization (primeDenoms p C))
      (g : Localization (primeDenoms p C) →+* Q), g.comp (algebraMap C _) = c ∧
      (g.comp e.toRingHom).comp (algebraMap B₀ _) = a := by
    let family := fun l : Nat.Primes => CommAlgCat.of P (U.E l)
    let Tp := trunc (family p) 1
    let inc : family p →ₐ[P] U.B := (Sigma.ι family p).hom
    let t : Tp →ₐ[P] B₀ := truncMap (T := family p) (T' := U.B) inc 1
    let i : Localization (primeDenoms p Tp) ≃+* Localization (primeDenoms p B₀) :=
      RingEquiv.ofBijective (atPrimeMap p t.toRingHom) (factor_to_coproduct_bijective U p 0)
    obtain ⟨ep, hep⟩ := one_prime_fiber U p
    let e := i.symm.trans ep
    have hu (d : primeDenoms p C) : IsUnit (c d) := by
      obtain ⟨z, hz, hz'⟩ := d.property
      have hd : (z : C) = d.val := hz'
      rw [← hd, map_intCast]
      exact rational_unit p z hz
    let g : Localization (primeDenoms p C) →+* Q := IsLocalization.lift hu
    have hg : g.comp (algebraMap C _) = c := IsLocalization.lift_comp hu
    refine ⟨e, g, hg, eq_of_rationalMap_surjective f hf.surjective _ a ?_⟩
    ext x
    obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level (algebraMap P T (algebraMap S P h)) 1)) x
    let v := algebraMap Tp (Localization (primeDenoms p Tp)) (algebraMap P Tp b)
    have hiv : i v = algebraMap B₀ _ (algebraMap P B₀ b) :=
      (RingHom.congr_fun (atPrimeMap_comp p t.toRingHom) _).trans (congrArg (algebraMap B₀ (Localization (primeDenoms p B₀))) (t.commutes b))
    have hep' : ep v = algebraMap C _ (algebraMap P C b) := by
      let w := algebraMap P (Localization (primeDenoms p P)) b
      have hv : atPrimeMap p (algebraMap P Tp) w = v :=
        RingHom.congr_fun (atPrimeMap_comp p (algebraMap P Tp)) b
      exact (congrArg ep hv.symm).trans ((RingHom.congr_fun hep w).trans
        (RingHom.congr_fun (atPrimeMap_comp p (algebraMap P C)) b))
    change g (ep (i.symm (algebraMap B₀ _ (algebraMap P B₀ b)))) = a (algebraMap P B₀ b)
    rw [← hiv, i.symm_apply_apply, hep']
    exact (RingHom.congr_fun hg _).trans ((RingHom.congr_fun hcbase b).trans (RingHom.congr_fun ha b).symm)
  obtain ⟨e, he⟩ := equiv_of_prime_fractions a c hc hloc
  exact ⟨AlgEquiv.ofCommutes e (fun x => hc ((RingHom.congr_fun he _).trans
    ((RingHom.congr_fun ha x).trans (RingHom.congr_fun hcbase x).symm)))⟩

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The coefficient map from P to D induces an
isomorphism after reduction modulo a positive power of h and tensoring with ℚ. -/
theorem rational_trunc (U : Setup P R) (a : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := U.D)
      (Algebra.ofId _ _) (a+1)).toRingHom) := by
  let T := CommAlgCat.of P P
  let n := a + 1
  let f : T →ₐ[P] U.B := Algebra.ofId _ _
  let g : U.B →ₐ[P] U.D := toCompletion U.B
  have hcomp : truncMap (T := T) (T' := U.D) (Algebra.ofId _ _) n =
      (truncMap g n).comp (truncMap f n) := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level (algebraMap P T (algebraMap S P h)) n)) x
    rfl
  let e := AlgEquiv.ofBijective (truncMap g n) (completion_trunc U a)
  let eℚ := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) (e.restrictScalars ℤ)
  rw [hcomp]
  have hr : rationalMap ((truncMap g n).comp (truncMap f n)).toRingHom =
      eℚ.toAlgHom.comp (rationalMap (truncMap f n).toRingHom) := by
    let g₀ := (truncMap g n).toRingHom.toIntAlgHom
    let f₀ := (truncMap f n).toRingHom.toIntAlgHom
    have hh := Algebra.TensorProduct.map_id_comp («S» := ℚ) (A := ℚ) g₀ f₀
    exact hh
  rw [hr, AlgHom.coe_comp]
  exact eℚ.bijective.comp (rational_trunc_B U n (Nat.succ_pos a))

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Multiplication by h is injective before completion. -/
theorem h_regular_B (U : Setup P R) :
    Function.Injective (algebraMap P U.B (algebraMap S P h) * ·) := by
  obtain ⟨H, hinj⟩ := exists_joint_presentation_map U
  intro a b hab
  apply hinj
  apply joint_presentation_h_regular U
  apply_fun H at hab
  rw [map_mul, map_mul, AlgHom.commutes] at hab
  exact hab

section

variable {A : Type*} [CommRing A]

private theorem completion_principal_regular (t : A) (ht : Function.Injective (t * ·)) :
    Function.Injective (algebraMap A (AdicCompletion (Ideal.span {t}) A) t * ·) := by
  let I := Ideal.span {t}
  apply (injective_iff_map_eq_zero (LinearMap.lsmul A (AdicCompletion I A) t)).mpr
  intro z hz
  apply AdicCompletion.ext
  intro n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val (n + 1))
  have hz' := congrArg (AdicCompletion.eval I A (n + 1)) hz
  change AdicCompletion.eval I A (n + 1) (t • z) =
    AdicCompletion.eval I A (n + 1) 0 at hz'
  rw [map_smul, map_zero] at hz'
  change t • z.val (n + 1) = 0 at hz'
  rw [← hb] at hz'
  change Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) (t * b) = 0 at hz'
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_succ'] at hz'
  obtain ⟨a, ha⟩ := hz'
  have hb' : Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) b = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact ⟨a, ht (ha.trans (mul_assoc t (t ^ n) a))⟩
  rw [← AdicCompletion.transitionMap_comp_eval_apply I A (Nat.le_succ n) z, ← hb,
    AdicCompletion.transitionMap_ideal_mk, hb']
  rfl

end

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Multiplication by h is injective after completion. -/
theorem h_regular_D (U : Setup P R) :
    Function.Injective (algebraMap P U.D (algebraMap S P h) * ·) := by
  let t := algebraMap P U.B (algebraMap S P h)
  let I := Ideal.span {t}
  change Function.Injective (algebraMap P (AdicCompletion I U.B) (algebraMap S P h) * ·)
  rw [IsScalarTower.algebraMap_apply P U.B (AdicCompletion I U.B)]
  exact completion_principal_regular t (h_regular_B U)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The reduction D → C goes through D/hD
and the inverse of the finite-precision completion isomorphism. -/
def Setup.rho (U : Setup P R) : U.D →+* U.toPresentation.C :=
  let completionEquiv := AlgEquiv.ofBijective _ (completion_trunc U 0)
  let fiberEquiv := Classical.choice (integral_fiber U)
  (completionEquiv.symm.trans fiberEquiv).toRingHom.comp (reduction U.D 1)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The prescribed augmentation D → R₀ is the
composite of reduction and the augmentation of the ordinary PD envelope. -/
@[expose] def Setup.augmentation (U : Setup P R) : U.D →+* R ⧸ level (algebraMap S R h) 1 :=
  U.toPresentation.specialAug.comp U.rho

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The projection ρ is induced by the
special-fibre isomorphism of D. -/
theorem Setup.rho_factors (U : Setup P R) :
    ∃ e : trunc U.D 1 ≃ₐ[P] U.toPresentation.C, U.rho = e.toRingHom.comp (reduction U.D 1) :=
  ⟨(AlgEquiv.ofBijective _ (completion_trunc U 0)).symm.trans (Classical.choice (integral_fiber U)), rfl⟩

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Factorization of the prescribed augmentation. -/
theorem Setup.augmentation_eq (U : Setup P R) :
    U.augmentation = U.toPresentation.specialAug.comp U.rho := rfl

/-- Paper: Complete Example I.1.2.4.2, p. 34. In the toric presentation with equation T+1,
the element contributed by the 2-factor satisfies (2+h)u = T²+1. -/
theorem minus_relation (U : Setup (Polynomial S) S) (s : U.indices)
    (hx : U.x s = Polynomial.X + 1) (ht : U.lambda.adams 2 Polynomial.X = Polynomial.X ^ 2) :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let inc := algebraMap (Polynomial S) (U.E p)
    (2 + inc (Polynomial.C h)) * U.generator p s = inc (Polynomial.X ^ 2 + 1) := by
  have he : qInt 2 = 2 + h := by
    rw [qInt_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, h]
    ring
  have hφ : U.lambda.adams 2 (U.x s) = Polynomial.X ^ 2 + 1 := by
    rw [hx, map_add, ht, U.special.adams_apply_one (by decide)]
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have rel := U.mul_generator p s
  change algebraMap (Polynomial S) (U.E p) (Polynomial.C (qInt 2)) * U.generator p s =
    algebraMap (Polynomial S) (U.E p) (U.lambda.adams 2 (U.x s)) at rel
  simpa only [he, map_add, map_ofNat, hφ] using rel

private theorem series_obstruction {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (hn : ¬IsUnit (2 : K)) :
    ¬ ∃ u : PowerSeries K, (2 + PowerSeries.X) * u = 2 := by
  rintro ⟨u, hu⟩
  have h0 := congrArg PowerSeries.constantCoeff hu
  simp only [map_mul, map_add, map_ofNat, PowerSeries.constantCoeff_X, add_zero] at h0
  have hc : PowerSeries.constantCoeff u = 1 := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (h0.trans (mul_one _).symm)
  have h1 := congrArg (PowerSeries.coeff 1) hu
  rw [add_mul, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul] at h1
  have h2 : PowerSeries.coeff 1 (2 : PowerSeries K) = 0 := PowerSeries.coeff_succ_C (a := (2 : K))
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hc, h2] at h1
  apply hn
  exact IsUnit.of_mul_eq_one (-PowerSeries.coeff 1 u) (by linear_combination -h1)

/-- Paper: Complete Example I.1.2.4.2, p. 34. Sending T to −1 would require an integral
power series satisfying (2+h)u = 2. Its first two coefficients are incompatible. -/
theorem minus_no_integral_series : ¬ ∃ u : PowerSeries ℤ, (2 + PowerSeries.X) * u = 2 :=
  series_obstruction (by decide)

/-- Paper: Complete Example I.1.2.4.2, p. 34. The same obstruction holds over the 2-adic integers. -/
theorem minus_no_padic_series : ¬ ∃ u : PowerSeries ℤ_[2], (2 + PowerSeries.X) * u = 2 := by
  apply series_obstruction
  apply PadicInt.not_isUnit_iff.mpr
  rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
  norm_num

/-- Paper: Complete Example I.1.2.4.2, p. 34. No completed augmentation sends h to the
power series parameter and T to −1, over ℤ or over the 2-adic integers. -/
theorem minus_no_lift (U : Setup (Polynomial S) S) (s : U.indices)
    (hx : U.x s = Polynomial.X + 1) (ht : U.lambda.adams 2 Polynomial.X = Polynomial.X ^ 2)
    (K : Type*) [CommRing K] [IsDomain K] [CharZero K] (hn : ¬ IsUnit (2 : K)) :
    ¬ ∃ f : U.D →+* PowerSeries K,
      f (algebraMap (Polynomial S) U.D (Polynomial.C h)) = PowerSeries.X ∧
      f (algebraMap (Polynomial S) U.D Polynomial.X) = -1 := by
  rintro ⟨f, fh, ft⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have eqn := congrArg (fun z => f (U.factorToD p z)) (minus_relation U s hx ht)
  apply series_obstruction hn
  refine ⟨f (U.factorToD p (U.generator p s)), ?_⟩
  change f (U.factorToD p ((2 + algebraMap (Polynomial S) (U.E p) (Polynomial.C h)) *
    U.generator p s)) = f (U.factorToD p (algebraMap (Polynomial S) (U.E p) (Polynomial.X ^ 2 + 1))) at eqn
  rw [map_mul, map_add, map_ofNat, AlgHom.commutes, AlgHom.commutes] at eqn
  simpa only [map_mul, map_add, map_ofNat, map_pow, map_one, fh, ft,
    neg_one_sq, one_add_one_eq_two] using eqn

/-- Paper: Complete Example I.1.2.4.2, p. 34. At h=0 the actual augmentation sends the
class of the named 2-factor generator to one. -/
theorem minus_special_value (U : Setup (Polynomial S) S) (s : U.indices)
    (hx : U.x s = Polynomial.X + 1) (ht : U.lambda.adams 2 Polynomial.X = Polynomial.X ^ 2)
    (hε : U.ε Polynomial.X = -1) :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    U.augmentation (U.factorToD p (U.generator p s)) = 1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let A := S ⧸ level (algebraMap S S h) 1
  have hcoeff (x : Polynomial S) :
      U.augmentation (algebraMap (Polynomial S) U.D x) = Ideal.Quotient.mk _ (U.ε x) := by
    obtain ⟨e, he⟩ := U.rho_factors
    have hr : reduction U.D 1 (algebraMap (Polynomial S) U.D x) =
        algebraMap (Polynomial S) (trunc U.D 1) x := rfl
    rw [U.augmentation_eq, RingHom.comp_apply, he, RingHom.comp_apply, hr,
      show e.toRingHom (algebraMap (Polynomial S) (trunc U.D 1) x) =
        algebraMap (Polynomial S) U.toPresentation.C x from e.commutes x]
    exact RingHom.congr_fun U.toPresentation.specialAug_spec.1 x
  have hzero : Ideal.Quotient.mk (level (algebraMap S S h) 1) h = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one, Algebra.algebraMap_self_apply]
    exact Ideal.mem_span_singleton_self _
  have htwo : Function.Injective ((2 : A) * ·) := by
    have heq : level (algebraMap S S h) 1 =
        Ideal.span {Polynomial.C (↑(1 : ℤˣ) : ℤ) * Polynomial.X - Polynomial.C (1 : ℤ)} := by
      rw [level, pow_one, Algebra.algebraMap_self_apply, h, Units.val_one, map_one, one_mul]
    let e : A ≃+* ℤ := (Ideal.quotEquivOfEq heq).trans
      (quotientUnitLinearEquiv (1 : ℤˣ) 1).toRingEquiv
    intro x y hxy
    apply e.injective
    have hz := congrArg e hxy
    simp only [map_mul, map_ofNat] at hz
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hz
  have hr := congrArg (U.augmentation.comp (U.factorToD p).toRingHom) (minus_relation U s hx ht)
  change U.augmentation (U.factorToD p ((2 + algebraMap (Polynomial S) (U.E p) (Polynomial.C h)) *
    U.generator p s)) = U.augmentation (U.factorToD p
      (algebraMap (Polynomial S) (U.E p) (Polynomial.X ^ 2 + 1))) at hr
  apply htwo
  simpa only [map_mul, map_add, map_ofNat, AlgHom.commutes, hcoeff,
    show U.ε (Polynomial.C h) = h from U.ε.commutes h, hzero, add_zero,
    map_pow, map_one, map_neg, hε, neg_one_sq, one_add_one_eq_two, mul_one] using hr

end Masullo.ADII
