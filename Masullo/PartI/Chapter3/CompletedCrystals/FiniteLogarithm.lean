module

public import Masullo.PartI.Chapter3.CompletedCrystals.QConnections
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm_Imports
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.Connection
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.Inverse
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.PrecPartial
import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.QN
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! Complete, Part I, Chapter 3.

ADII v1, §9.4, pp. 28–29 (TeX lines 1963–2109). The finite logarithm (Lemma 9.4.2)
at precision `h^m` with `(m+1)!` inverted, and the operator part of Lemma 9.4.3
(Taylor coefficients at a prime).

The precision ring is `B_m = A_m[1/(m+1)!]` with `A_m = A/h^m = R[h]/h^m`. On it,
`γᵢ`, `∂_{q,i}` and the ordinary partial derivative `∂ᵢ` are characterized by their
values (`exists_precShift`, `exists_precJackson`, `exists_precPartial`).

The crystal-theoretic content of Lemma 9.4.3 (finite projective `q`-crystals on the
`p`-complete `q`-crystalline site of `R_p` and their evaluation in a second frame) has
no Lean model; see `.agent/REPORT.md`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### The finite precision ring -/

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The canonical map `A → A_m[1/(m+1)!]`. -/
@[expose] def precMap (R : Type) [CommRing R] (m : ℕ) : Ah(R) →+* Bm(R, m) :=
  (algebraMap Am(R, m) Bm(R, m)).comp (Ideal.Quotient.mk _)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The class of `h` in the precision ring. -/
@[expose] def precH (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) :=
  precMap R m (algebraMap S Ah(R) h)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The rational number `1/k`, for `k ∣ (m+1)!`, in the
precision ring: `((m+1)!/k) · (m+1)!⁻¹`. -/
@[expose] def precInv (R : Type) [CommRing R] (m k : ℕ) : Bm(R, m) :=
  ((((m + 1).factorial / k : ℕ)) : Bm(R, m)) *
    IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m))

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. For `0 < k` dividing `(m+1)!`, `precInv m k` is the
inverse of `k`. -/
theorem precInv_mul (R : Type) [CommRing R] (m k : ℕ) (_ : 0 < k) (_ : k ∣ (m + 1).factorial) :
    (k : Bm(R, m)) * precInv R m k = 1 := by
  rename_i hk hdvd
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [map_natCast] at h1
  rw [precInv, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact h1

section Sec9gHelpersA

/-- `h^m = 0` in the precision ring. -/
private theorem sec9g_precH_pow (R : Type) [CommRing R] (m : ℕ) : precH R m ^ m = 0 := by
  rw [precH, ← map_pow, precMap, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m),
    map_zero]

/-- `1/1 = 1` in the precision ring. -/
private theorem sec9g_precInv_one (R : Type) [CommRing R] (m : ℕ) : precInv R m 1 = 1 := by
  have h1 := precInv_mul R m 1 Nat.one_pos (one_dvd _)
  rwa [Nat.cast_one, one_mul] at h1

end Sec9gHelpersA

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The truncated series `λ/h`, where
`λ = log(1+h) = ∑_{k ≥ 1} (-1)^{k-1} h^k / k`; the terms of degree `≥ m` vanish. -/
@[expose] def lamDivH (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) :=
  ∑ k ∈ Finset.range m, (-1 : Bm(R, m)) ^ k * precH R m ^ k * precInv R m (k + 1)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. `λ = log(1+h)` at precision `h^m`. -/
@[expose] def lam (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) := precH R m * lamDivH R m

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. `λ/h = 1 - h/2 + ⋯` is a unit, so `h/λ` makes sense. -/
theorem isUnit_lamDivH (R : Type) [CommRing R] (m : ℕ) : IsUnit (lamDivH R m) := by
  have hnil : precH R m ∈ nilradical Bm(R, m) := mem_nilradical.mpr ⟨m, sec9g_precH_pow R m⟩
  cases m with
  | zero =>
    have h0 : (0 : Bm(R, 0)) = 1 := (sec9g_precH_pow R 0).symm.trans (pow_zero _)
    haveI := subsingleton_of_zero_eq_one h0
    exact isUnit_of_subsingleton _
  | succ n =>
    rw [lamDivH, Finset.sum_range_succ', pow_zero, pow_zero, one_mul, one_mul, zero_add,
      sec9g_precInv_one]
    refine IsNilpotent.isUnit_add_one (mem_nilradical.mp ?_)
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [pow_succ (precH R (n + 1)) k, mul_comm (precH R (n + 1) ^ k), mul_comm ((-1) ^ (k + 1)),
      mul_assoc, mul_assoc]
    exact Ideal.mul_mem_right _ _ hnil

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. `h/λ`, the inverse of the unit `λ/h`. -/
@[expose] def hDivLam (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) := Ring.inverse (lamDivH R m)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The dilation `γᵢ` induces a ring endomorphism of the
precision ring, uniquely, since it fixes `h` and the integers. -/
theorem exists_precShift (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    ∃! σ : Bm(R, m) →+* Bm(R, m), ∀ a : Ah(R), σ (precMap R m a) = precMap R m (F.lift.shift i a) := by
  have hle : (hIdeal(Ah(R))) ^ m ≤ ((hIdeal(Ah(R))) ^ m).comap (F.lift.shift i).toRingHom := by
    refine le_trans (Ideal.pow_right_mono ?_ m) (Ideal.le_comap_pow _ m)
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have hc : (F.lift.shift i).toRingHom (algebraMap S Ah(R) h) = algebraMap S Ah(R) h :=
      (F.lift.shift i).commutes h
    rw [hc]
    exact Ideal.mem_span_singleton_self _
  have hunit : IsUnit (((algebraMap Am(R, m) Bm(R, m)).comp
      (Ideal.quotientMap _ (F.lift.shift i).toRingHom hle))
        ((((m + 1).factorial : ℕ)) : Am(R, m))) := by
    rw [map_natCast, ← map_natCast (algebraMap Am(R, m) Bm(R, m))]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨IsLocalization.Away.lift ((((m + 1).factorial : ℕ)) : Am(R, m)) hunit, ?_, ?_⟩
  · intro a
    rw [precMap, RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      Ideal.quotientMap_mk, RingHom.comp_apply]
    rfl
  · intro σ hσ
    refine IsLocalization.ringHom_ext
      (Submonoid.powers ((((m + 1).factorial : ℕ)) : Am(R, m))) ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    have h1 := hσ a
    simp only [precMap, RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, h1, IsLocalization.Away.lift_eq, Ideal.quotientMap_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The dilation `γᵢ` at precision `h^m`. -/
def precShift (F : ZFrame d R) (m : ℕ) (i : Fin d) : Bm(R, m) →+* Bm(R, m) :=
  (exists_precShift F m i).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Characterizing lemma of `precShift`. -/
theorem precShift_precMap (F : ZFrame d R) (m : ℕ) (i : Fin d) (a : Ah(R)) :
    precShift F m i (precMap R m a) = precMap R m (F.lift.shift i a) :=
  (exists_precShift F m i).exists.choose_spec a

section Sec9gHelpersB

/-- Every element of the precision ring is `precMap a * N⁻ᵏ`. -/
private theorem sec9g_surj (R : Type) [CommRing R] (m : ℕ) (y : Bm(R, m)) :
    ∃ (a : Ah(R)) (k : ℕ), y = precMap R m a *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k := by
  obtain ⟨n, a', ha'⟩ := IsLocalization.Away.surj ((((m + 1).factorial : ℕ)) : Am(R, m)) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine ⟨a, n, ?_⟩
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [precMap, RingHom.comp_apply, ← ha', mul_assoc, ← mul_pow, h1, one_pow, mul_one]


/-- An additive map killing `h^m A` descends to `A/h^m`. -/
private theorem sec9g_pieceA (R : Type) [CommRing R] (m : ℕ) (g : Ah(R) →+ Bm(R, m))
    (hg : ∀ a ∈ (hIdeal(Ah(R))) ^ m, g a = 0) :
    ∃ gbar : Am(R, m) →+ Bm(R, m), ∀ a : Ah(R), gbar (Ideal.Quotient.mk _ a) = g a :=
  ⟨QuotientAddGroup.lift ((hIdeal(Ah(R))) ^ m).toAddSubgroup g (fun a ha => hg a ha), fun a => rfl⟩

/-- An additive map out of a ring extends to its localization away from an integer. -/
private theorem sec9g_abstract_lift {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (N : ℕ)
    [IsLocalization.Away (N : A) B] (u : B) (h1 : (N : B) * u = 1) (g : A →+ B) :
    ∃ D : B →+ B, ∀ (a : A) (k : ℕ), D (algebraMap A B a * u ^ k) = g a * u ^ k := by
  have h2 : ∀ (k : ℕ) (y : B), ((N : ℤ) ^ k) • y = (N : B) ^ k * y := fun k y => by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
  have h2' : ∀ (k : ℕ) (y : A), ((N : ℤ) ^ k) • y = (N : A) ^ k * y := fun k y => by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
  have h4 : ∀ (k : ℕ) (y : B), u ^ k * ((N : B) ^ k * y) = y :=
    fun k y => by rw [← mul_assoc, ← mul_pow, mul_comm u, h1, one_pow, one_mul]
  have hloc : IsLocalizedModule (Submonoid.powers (N : ℤ))
      (algebraMap A B).toAddMonoidHom.toIntLinearMap := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [Module.End.isUnit_iff]
      refine ⟨fun y y' hy => ?_, fun y => ⟨u ^ k * y, ?_⟩⟩
      · have hy' : ((N : ℤ) ^ k) • y = ((N : ℤ) ^ k) • y' := hy
        rw [h2, h2] at hy'
        rw [← h4 k y, hy', h4]
      · show ((N : ℤ) ^ k) • (u ^ k * y) = y
        rw [h2, mul_left_comm, h4]
    · intro y
      obtain ⟨n, a', ha'⟩ := IsLocalization.Away.surj (N : A) y
      rw [map_natCast] at ha'
      refine ⟨(a', ⟨_, n, rfl⟩), ?_⟩
      show ((N : ℤ) ^ n) • y = algebraMap A B a'
      rw [h2, mul_comm, ha']
    · intro x₁ x₂ hx
      obtain ⟨⟨_, j, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists
        (Submonoid.powers (N : A)) B).mp hx
      refine ⟨⟨_, j, rfl⟩, ?_⟩
      show ((N : ℤ) ^ j) • x₁ = ((N : ℤ) ^ j) • x₂
      rw [h2', h2']
      exact hc
  obtain ⟨D, hD⟩ : ∃ D : B →ₗ[ℤ] B, ∀ a : A, D (algebraMap A B a) = g a :=
    ⟨IsLocalizedModule.lift (Submonoid.powers (N : ℤ))
      (algebraMap A B).toAddMonoidHom.toIntLinearMap g.toIntLinearMap
      (IsLocalizedModule.map_units (algebraMap A B).toAddMonoidHom.toIntLinearMap),
      fun a => IsLocalizedModule.lift_apply
        (Submonoid.powers (N : ℤ)) (algebraMap A B).toAddMonoidHom.toIntLinearMap
        g.toIntLinearMap
        (IsLocalizedModule.map_units (algebraMap A B).toAddMonoidHom.toIntLinearMap) a⟩
  refine ⟨D.toAddMonoidHom, fun a k => ?_⟩
  have h3 := D.map_smul ((N : ℤ) ^ k) (algebraMap A B a * u ^ k)
  rw [h2, h2, mul_left_comm, ← mul_pow, h1, one_pow, mul_one, hD] at h3
  rw [LinearMap.toAddMonoidHom_coe, h3, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]

/-- An additive map out of `A` killing `h^m A` whose target is the precision ring
extends along `precMap`, compatibly with division by `(m+1)!`. -/
private theorem sec9g_exists_lift (R : Type) [CommRing R] (m : ℕ) (g : Ah(R) →+ Bm(R, m))
    (hg : ∀ a ∈ (hIdeal(Ah(R))) ^ m, g a = 0) :
    ∃ D : Bm(R, m) →+ Bm(R, m), ∀ (a : Ah(R)) (k : ℕ),
      D (precMap R m a * IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k) =
        g a * IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k := by
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [map_natCast] at h1
  obtain ⟨gbar, hgbar⟩ := sec9g_pieceA R m g hg
  obtain ⟨D, hD⟩ := sec9g_abstract_lift (A := Am(R, m)) (B := Bm(R, m)) (m + 1).factorial _ h1 gbar
  refine ⟨D, fun a k => ?_⟩
  rw [← hgbar a, ← hD]
  rfl

end Sec9gHelpersB

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The Jackson derivative `∂_{q,i}` induces a unique
additive operator on the precision ring which is linear over `ℤ[1/(m+1)!]`. -/
theorem exists_precJackson (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    ∃! D : Bm(R, m) →+ Bm(R, m), ∀ (a : Ah(R)) (k : ℕ),
      D (precMap R m a * IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k) =
        precMap R m (F.lift.partialOp i a) *
          IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k := by
  have hker : ∀ a ∈ (hIdeal(Ah(R))) ^ m,
      ((precMap R m).toAddMonoidHom.comp (F.lift.partialOp i).toAddMonoidHom) a = 0 := by
    intro a ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    have hb : b * algebraMap S Ah(R) h ^ m = (h ^ m) • b := by
      rw [Algebra.smul_def, map_pow, mul_comm]
    have hc : precMap R m (F.lift.partialOp i ((h ^ m) • b)) = 0 := by
      rw [map_smul, Algebra.smul_def, map_mul, map_pow, map_pow,
        show precMap R m (algebraMap S Ah(R) h) = precH R m from rfl, sec9g_precH_pow, zero_mul]
    rw [hb]
    exact hc
  obtain ⟨D, hD⟩ := sec9g_exists_lift R m _ hker
  refine ⟨D, fun a k => hD a k, fun D' hD' => ?_⟩
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨a, k, rfl⟩ := sec9g_surj R m y
  rw [hD']
  exact (hD a k).symm

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The Jackson derivative `∂_{q,i}` at precision `h^m`. -/
def precJackson (F : ZFrame d R) (m : ℕ) (i : Fin d) : Bm(R, m) →+ Bm(R, m) :=
  (exists_precJackson F m i).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Characterizing lemma of `precJackson`. -/
theorem precJackson_precMap (F : ZFrame d R) (m : ℕ) (i : Fin d) (a : Ah(R)) :
    precJackson F m i (precMap R m a) = precMap R m (F.lift.partialOp i a) := by
  have h1 := (exists_precJackson F m i).exists.choose_spec a 0
  rwa [pow_zero, mul_one, mul_one] at h1

section Sec9gPrecPartial

open TrivSqZeroExt

variable {A B : Type} [CommRing A] [CommRing B]

/-- A map to the dual numbers on the base of an étale chart has a unique lift
over a prescribed map on the chart. -/
private theorem sec9g_dual_lift {P : Type} [CommRing P] (g : P →+* A) (hg : g.Etale)
    (p : A →+* B) (b : P →+* TrivSqZeroExt B B) (hb : ∀ x, (b x).fst = p (g x)) :
    ∃! u : A →+* TrivSqZeroExt B B, (∀ a, (u a).fst = p a) ∧ u.comp g = b := by
  let : Algebra P A := g.toAlgebra
  have : Algebra.Etale P A := hg
  let : Algebra P B := (p.comp g).toAlgebra
  let : Algebra P (TrivSqZeroExt B B) := b.toAlgebra
  let π : TrivSqZeroExt B B →ₐ[P] B :=
    { (fstHom B B B).toRingHom with commutes' := hb }
  let f : A →ₐ[P] B := { p with commutes' := fun _ => rfl }
  have hs : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2, kerIdeal_sq B B⟩
  let u := Algebra.FormallySmooth.liftOfSurjective f π hs hn
  have hu := Algebra.FormallySmooth.liftOfSurjective_apply f π hs hn
  refine ⟨u.toRingHom, ⟨hu, RingHom.ext u.commutes⟩, fun v hv => ?_⟩
  let v' : A →ₐ[P] TrivSqZeroExt B B := { v with commutes' := RingHom.congr_fun hv.2 }
  have e : v' = u := Algebra.FormallyUnramified.ext' π.toRingHom hn v' u
    (fun a => (hv.1 a).trans (hu a).symm)
  exact congrArg AlgHom.toRingHom e

/-- Specifying the tangent components on the coordinates and killing `h = q - 1`
specifies the entire map into the dual numbers. -/
private theorem sec9g_chart_tangent [Algebra S A] (g : MvPolynomial (Fin d) S →ₐ[S] A)
    (hg : g.toRingHom.Etale) (p : A →+* B) (v : Fin d → B) :
    ∃! u : A →+* TrivSqZeroExt B B, (∀ a, (u a).fst = p a) ∧
      (u (algebraMap S A h)).snd = 0 ∧ ∀ j, (u (g (MvPolynomial.X j))).snd = v j := by
  let c := (inlHom B B).comp (p.comp (algebraMap S A))
  let b := MvPolynomial.eval₂Hom c (fun j => (p (g (MvPolynomial.X j)), v j))
  have hC (s) : b (MvPolynomial.C s) = c s := MvPolynomial.eval₂Hom_C _ _ _
  have hX (j) : b (MvPolynomial.X j) = (p (g (MvPolynomial.X j)), v j) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hb : (fstHom B B B).toRingHom.comp b = p.comp g.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun j => ?_)
    · rw [RingHom.comp_apply, hC]
      change p (algebraMap S A s) = p (g (algebraMap S _ s))
      rw [g.commutes]
    · rw [RingHom.comp_apply, hX]
      rfl
  obtain ⟨u, ⟨hu, hub⟩, uniq⟩ := sec9g_dual_lift g.toRingHom hg p b (RingHom.congr_fun hb)
  have he (x) : u (g x) = b x := RingHom.congr_fun hub x
  refine ⟨u, ⟨hu, ?_, fun j => ?_⟩, fun w hw => uniq w ⟨hw.1, ?_⟩⟩
  · rw [← g.commutes h, MvPolynomial.algebraMap_eq, he, hC]
    rfl
  · rw [he, hX]
    rfl
  · have ec : w.comp (algebraMap S A) = c := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
      have eh : (w.comp (algebraMap S A)) h = c h := TrivSqZeroExt.ext (hw.1 _) hw.2.1
      rw [h, map_sub, map_one, map_sub, map_one] at eh
      exact sub_left_inj.mp eh
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun j => ?_)
    · rw [hC, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, g.commutes]
      exact RingHom.congr_fun ec s
    · rw [hX]
      exact TrivSqZeroExt.ext (hw.1 _) (hw.2.2 j)

/-- Modulo a power of the defining principal ideal every completed element
has a representative in the original ring. -/
private theorem sec9g_dense [Algebra S A] (m : ℕ) (y : hat(A)) :
    ∃ x : A, Ideal.Quotient.mk ((hIdeal(hat(A))) ^ m) (algebraMap A hat(A) x) =
      Ideal.Quotient.mk _ y := by
  let I : Ideal A := hIdeal(A)
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A m y)
  have e : (hIdeal(hat(A))) ^ m = (I ^ m).map (algebraMap A hat(A)) := by
    rw [Ideal.map_pow, show I = hIdeal(A) from rfl, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply S A hat(A)]
  refine ⟨x, Ideal.Quotient.eq.mpr ?_⟩
  rw [e, ← Submodule.restrictScalars_mem A ((I ^ m).map _) _, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
    LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact (AdicCompletion.eval_of I A m x).trans hx

/-- The universal property of the original chart with `h^m` killed and
`(m+1)!` inverted is unchanged by completing before taking the quotient. -/
private theorem sec9g_prec_universal (R : Type) [CommRing R] (m : ℕ) (T : Type) [CommRing T]
    (u : S ⊗[ℤ] R →+* T) (hu : u (algebraMap S (S ⊗[ℤ] R) h) ^ m = 0)
    (hn : IsUnit ((m + 1).factorial : T)) :
    ∃! e : Bm(R, m) →+* T, ∀ a, e (precMap R m (algebraMap (S ⊗[ℤ] R) Ah(R) a)) = u a := by
  let C := S ⊗[ℤ] R
  let I : Ideal C := hIdeal(C)
  have hk : ∀ a ∈ I ^ m, u a = 0 := by
    intro a ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow, hu, mul_zero]
  let f := (Ideal.Quotient.lift (I ^ m) u hk).comp (AdicCompletion.evalₐ I m).toRingHom
  have hf (a : C) : f (algebraMap C Ah(R) a) = u a := by
    change Ideal.Quotient.lift (I ^ m) u hk (AdicCompletion.evalₐ I m (AdicCompletion.of I C a)) = _
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk]
  have hf' : ∀ y ∈ (hIdeal(Ah(R))) ^ m, f y = 0 := by
    intro y hy
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [map_mul, map_pow, IsScalarTower.algebraMap_apply S C Ah(R) h, hf, hu, mul_zero]
  let g : Am(R, m) →+* T := Ideal.Quotient.lift _ f hf'
  have hunit : IsUnit (g ((m + 1).factorial : Am(R, m))) := by rwa [map_natCast]
  let e : Bm(R, m) →+* T := IsLocalization.Away.lift _ hunit
  have he (a : C) : e (precMap R m (algebraMap C Ah(R) a)) = u a :=
    (IsLocalization.Away.lift_eq _ hunit _).trans (hf a)
  refine ⟨e, he, fun e' he' => ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers ((m + 1).factorial : Am(R, m)))
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun y => ?_)
  obtain ⟨x, hx⟩ := sec9g_dense (A := C) m y
  simp only [RingHom.comp_apply]
  rw [← hx]
  exact (he' x).trans (he x).symm

/-- The graph of a derivation is a section of the first projection. -/
private def sec9g_graph [Algebra ℤ B] (D : Derivation ℤ B B) : B →+* TrivSqZeroExt B B where
  toFun x := (x, D x)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero D)
  map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change D (x * y) = x • D y + MulOpposite.op y • D x
    rw [op_smul_eq_smul, D.leibniz]

/-- Extend the tangent map by the universal property of the precision ring,
then take its second component. This argument includes the zero ring. -/
private theorem sec9g_tangent_derivation [Algebra ℤ B] [Algebra S A]
    (g : MvPolynomial (Fin d) S →ₐ[S] A)
    (hg : g.toRingHom.Etale) (p : A →+* B) (m : ℕ)
    (hp : p (algebraMap S A h) ^ m = 0) (hn : IsUnit ((m + 1).factorial : B))
    (lift : ∀ (T : Type) [CommRing T] (u : A →+* T), u (algebraMap S A h) ^ m = 0 →
      IsUnit ((m + 1).factorial : T) → ∃! e : B →+* T, ∀ a, e (p a) = u a)
    (v : Fin d → B) :
    ∃! D : Derivation ℤ B B, D (p (algebraMap S A h)) = 0 ∧
      ∀ j, D (p (g (MvPolynomial.X j))) = v j := by
  obtain ⟨u, ⟨hu, uh, ux⟩, uniq⟩ := sec9g_chart_tangent g hg p v
  have hpow : u (algebraMap S A h) ^ m = 0 := by
    have e : u (algebraMap S A h) = inlHom B B (p (algebraMap S A h)) :=
      TrivSqZeroExt.ext (hu _) uh
    rw [e, ← map_pow, hp, map_zero]
  obtain ⟨s, hs, su⟩ := lift _ u hpow (by
    rw [isUnit_iff_isUnit_fst, fst_natCast]
    exact hn)
  have hfst : (fstHom B B B).toRingHom.comp s = RingHom.id B :=
    (lift B p hp hn).unique (fun a => by rw [RingHom.comp_apply, hs]; exact hu a)
      (fun _ => rfl)
  have hsec (x) : (s x).fst = x := RingHom.congr_fun hfst x
  let D : Derivation ℤ B B :=
    { toFun := fun x => (s x).snd
      map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add s x y)
      map_smul' := fun z x => by
        rw [Algebra.smul_def z x, eq_intCast, ← zsmul_eq_mul, map_zsmul]
        rfl
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one s)
      leibniz' := fun x y => by
        change (s (x * y)).snd = x • (s y).snd + y • (s x).snd
        rw [map_mul, snd_mul, op_smul_eq_smul, hsec, hsec] }
  have hsnd (a) : D (p a) = (u a).snd := congrArg TrivSqZeroExt.snd (hs a)
  refine ⟨D, ⟨(hsnd _).trans uh, fun j => (hsnd _).trans (ux j)⟩, ?_⟩
  intro E hE
  have e : (sec9g_graph E).comp p = u := uniq _ ⟨fun _ => rfl, hE⟩
  have es : sec9g_graph E = s := su _ (RingHom.congr_fun e)
  exact Derivation.ext fun x => congrArg TrivSqZeroExt.snd (RingHom.congr_fun es x)

/-- The ordinary partials and their scalar multiples are determined by their
values on the parameters. -/
private theorem sec9g_prec_direction (F : ZFrame d R) (m : ℕ) (v : Fin d → Bm(R, m)) :
    ∃! δ : Derivation ℤ Bm(R, m) Bm(R, m), δ (precH R m) = 0 ∧
      ∀ j, δ (precMap R m (F.lift.t j)) = v j := by
  let C := S ⊗[ℤ] R
  let p := (precMap R m).comp (algebraMap C Ah(R))
  have eh : precH R m = p (algebraMap S C h) := by
    rw [precH, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply S C Ah(R)]
  have hn : IsUnit ((m + 1).factorial : Bm(R, m)) := by
    rw [← map_natCast (algebraMap Am(R, m) Bm(R, m))]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [eh]
  exact sec9g_tangent_derivation F.lift.g F.lift.etale p m (eh ▸ sec9g_precH_pow R m)
    hn (sec9g_prec_universal R m) v

end Sec9gPrecPartial

/-- The values of an ordinary derivation killing h can be prescribed
freely on an étale frame, including the empty frame. -/
theorem exists_precDirection (F : ZFrame d R) (m : ℕ) (v : Fin d → Bm(R, m)) :
    ∃! δ : Derivation ℤ Bm(R, m) Bm(R, m), δ (precH R m) = 0 ∧
      ∀ j, δ (precMap R m (F.lift.t j)) = v j :=
  sec9g_prec_direction F m v

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The ordinary partial derivative `∂ᵢ` in the frame:
the unique derivation of the precision ring killing `h` with `∂ᵢ xⱼ = δᵢⱼ`. -/
theorem exists_precPartial (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    ∃! δ : Derivation ℤ Bm(R, m) Bm(R, m), δ (precH R m) = 0 ∧
      ∀ j, δ (precMap R m (F.lift.t j)) = if j = i then 1 else 0 := by
  exact sec9g_prec_direction F m (fun j => if j = i then 1 else 0)

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The ordinary partial derivative `∂ᵢ` at precision `h^m`. -/
def precPartial (F : ZFrame d R) (m : ℕ) (i : Fin d) : Derivation ℤ Bm(R, m) Bm(R, m) :=
  (exists_precPartial F m i).exists.choose

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Characterizing lemma of `precPartial`. -/
theorem precPartial_spec (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precPartial F m i (precH R m) = 0 ∧
      ∀ j, precPartial F m i (precMap R m (F.lift.t j)) = if j = i then 1 else 0 :=
  (exists_precPartial F m i).exists.choose_spec

/-! ### Connections at finite precision -/

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. A `q`-connection over the precision ring: commuting
additive operators with `Dᵢ(fv) = ∂_{q,i}(f)v + γᵢ(f)Dᵢ(v)`. -/
structure PrecQConnection (F : ZFrame d R) (m : ℕ) (M : Type) [AddCommGroup M] [Module Bm(R, m) M] where
  /-- The operators `Dᵢ`. -/
  D : Fin d → M →+ M
  /-- The operators commute. -/
  comm : ∀ i j (v : M), D i (D j v) = D j (D i v)
  /-- The twisted Leibniz rule. -/
  leibniz : ∀ i (f : Bm(R, m)) (v : M), D i (f • v) = precJackson F m i f • v + precShift F m i f • D i v

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. An ordinary integrable connection over the precision
ring in the frame: commuting additive operators with `∇ᵢ(fv) = ∂ᵢ(f)v + f∇ᵢ(v)`. -/
structure PrecConnection (F : ZFrame d R) (m : ℕ) (M : Type) [AddCommGroup M] [Module Bm(R, m) M] where
  /-- The operators `∇ᵢ`. -/
  N : Fin d → M →+ M
  /-- The operators commute. -/
  comm : ∀ i j (v : M), N i (N j v) = N j (N i v)
  /-- The ordinary Leibniz rule. -/
  leibniz : ∀ i (f : Bm(R, m)) (v : M), N i (f • v) = precPartial F m i f • v + f • N i v

section Operators

variable {M : Type} [AddCommGroup M]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The iterates `T^j` of an additive operator. -/
@[expose] def iterHom (T : M →+ M) : ℕ → (M →+ M)
  | 0 => AddMonoidHom.id M
  | j + 1 => T.comp (iterHom T j)

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.3), p. 91. The finite logarithm
`∇ᵢ = (h/λ) ∑_{j=1}^{m} (-1)^{j-1} h^{j-1}/j · Dᵢ(xᵢDᵢ)^{j-1}`
(indexed here by `j - 1 ∈ [0, m)`). -/
@[expose] def logOp (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d) (D : M →+ M) : M →+ M :=
  hDivLam R m • ∑ j ∈ Finset.range m,
    ((-1 : Bm(R, m)) ^ j * precH R m ^ j * precInv R m (j + 1)) •
      D.comp (iterHom ((DistribSMul.toAddMonoidHom M (precMap R m (F.lift.t i))).comp D) j)

/-- Paper: Complete Lemma I.3.4.1.1, (I.3.4.1.4), p. 91. The finite exponential
`Dᵢ = (λ/h) ∑_{j=1}^{m} λ^{j-1}/j! · ∇ᵢ(xᵢ∇ᵢ)^{j-1}`
(indexed here by `j - 1 ∈ [0, m)`). -/
@[expose] def expOp (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d) (N : M →+ M) : M →+ M :=
  lamDivH R m • ∑ j ∈ Finset.range m,
    (lam R m ^ j * precInv R m (j + 1).factorial) •
      N.comp (iterHom ((DistribSMul.toAddMonoidHom M (precMap R m (F.lift.t i))).comp N) j)

end Operators

section Sec9gHelpersC

/-- The defining property of `precJackson`, with denominators. -/
private theorem sec9g_precJackson_spec (F : ZFrame d R) (m : ℕ) (i : Fin d) (a : Ah(R)) (k : ℕ) :
    precJackson F m i (precMap R m a *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k) =
        precMap R m (F.lift.partialOp i a) *
          IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k :=
  (exists_precJackson F m i).exists.choose_spec a k

/-- The dilation fixes `1/(m+1)!`. -/
private theorem sec9g_precShift_inv (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precShift F m i (IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m))) =
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) := by
  have h1 : algebraMap Am(R, m) Bm(R, m) ((((m + 1).factorial : ℕ)) : Am(R, m)) *
      IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [map_natCast] at h1
  have h2 := congrArg (precShift F m i) h1
  rw [map_mul, map_natCast, map_one] at h2
  generalize precShift F m i (IsLocalization.Away.invSelf
    ((((m + 1).factorial : ℕ)) : Am(R, m))) = w at h2 ⊢
  generalize (IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) : Bm(R, m)) = u
    at h1 ⊢
  calc w = (((m + 1).factorial : ℕ) : Bm(R, m)) * u * w := by rw [h1, one_mul]
    _ = u * ((((m + 1).factorial : ℕ) : Bm(R, m)) * w) := by
      rw [mul_comm (((m + 1).factorial : ℕ) : Bm(R, m)) u, mul_assoc]
    _ = u := by rw [h2, mul_one]

/-- The twisted Leibniz rule for the Jackson derivative on the precision ring. -/
private theorem sec9g_precJackson_mul (F : ZFrame d R) (m : ℕ) (i : Fin d) (f g : Bm(R, m)) :
    precJackson F m i (f * g) =
      precJackson F m i f * g + precShift F m i f * precJackson F m i g := by
  obtain ⟨a, k, rfl⟩ := sec9g_surj R m f
  obtain ⟨b, l, rfl⟩ := sec9g_surj R m g
  have hL : F.lift.partialOp i (a * b) =
      F.lift.partialOp i a * b + F.lift.shift i a * F.lift.partialOp i b := unit_leibniz F i a b
  have e1 : precMap R m a * IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ k *
      (precMap R m b * IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ l) =
      precMap R m (a * b) *
        IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m)) ^ (k + l) := by
    rw [map_mul, pow_add, mul_mul_mul_comm]
  rw [e1, sec9g_precJackson_spec, sec9g_precJackson_spec, sec9g_precJackson_spec, hL,
    RingHom.map_mul (precShift F m i), RingHom.map_pow (precShift F m i), sec9g_precShift_inv,
    precShift_precMap, RingHom.map_add (precMap R m), RingHom.map_mul (precMap R m),
    RingHom.map_mul (precMap R m), pow_add]
  ring

/-- The unit `q`-connection on the precision ring. -/
private theorem sec9g_unitQ (F : ZFrame d R) (m : ℕ) :
    ∃ C : PrecQConnection F m Bm(R, m), ∀ i, C.D i = precJackson F m i :=
  ⟨{ D := precJackson F m
     comm := fun i j v => by
       obtain ⟨a, k, rfl⟩ := sec9g_surj R m v
       have hc : F.lift.partialOp i (F.lift.partialOp j a) =
         F.lift.partialOp j (F.lift.partialOp i a) := F.lift.partial_commute i j a
       rw [sec9g_precJackson_spec, sec9g_precJackson_spec, sec9g_precJackson_spec,
         sec9g_precJackson_spec, hc]
     leibniz := fun i f v => sec9g_precJackson_mul F m i f v }, fun i => rfl⟩

/-- The Jackson derivative kills `1`. -/
private theorem sec9g_precJackson_one (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precJackson F m i 1 = 0 := by
  have hL := unit_leibniz F i 1 1
  simp only [smul_eq_mul, mul_one, map_one, one_mul] at hL
  have h0 : F.lift.partialOp i 1 = 0 :=
    add_left_cancel (a := F.lift.partialOp i 1) (by rw [add_zero]; exact hL.symm)
  rw [← map_one (precMap R m), precJackson_precMap, h0, map_zero]

end Sec9gHelpersC

section Sec9gHelpersD

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

private theorem sec9g_iter_comm {m : ℕ} [Module Bm(R, m) M] [Module Bm(R, m) N]
    (f : M →ₗ[Bm(R, m)] N) (T : M →+ M) (T' : N →+ N) (hT : ∀ v, f (T v) = T' (f v)) (j : ℕ)
    (v : M) : f (iterHom T j v) = iterHom T' j (f v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : iterHom T (j + 1) v = T (iterHom T j v) := rfl
    have e' : iterHom T' (j + 1) (f v) = T' (iterHom T' j (f v)) := rfl
    rw [e, e', hT, ih]

private theorem sec9g_logOp_comm (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] [Module Bm(R, m) N]
    (f : M →ₗ[Bm(R, m)] N) (i : Fin d) (D : M →+ M) (D' : N →+ N)
    (hD : ∀ v, f (D v) = D' (f v)) (v : M) :
    f (logOp F m i D v) = logOp F m i D' (f v) := by
  have hT : ∀ v, f (((DistribSMul.toAddMonoidHom M (precMap R m (F.lift.t i))).comp D) v) =
      ((DistribSMul.toAddMonoidHom N (precMap R m (F.lift.t i))).comp D') (f v) := fun v => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      DistribSMul.toAddMonoidHom_apply, map_smul, hD]
  simp only [logOp, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply, map_smul, map_sum, hD, sec9g_iter_comm f _ _ hT]

private theorem sec9g_expOp_comm (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] [Module Bm(R, m) N]
    (f : M →ₗ[Bm(R, m)] N) (i : Fin d) (D : M →+ M) (D' : N →+ N)
    (hD : ∀ v, f (D v) = D' (f v)) (v : M) :
    f (expOp F m i D v) = expOp F m i D' (f v) := by
  have hT : ∀ v, f (((DistribSMul.toAddMonoidHom M (precMap R m (F.lift.t i))).comp D) v) =
      ((DistribSMul.toAddMonoidHom N (precMap R m (F.lift.t i))).comp D') (f v) := fun v => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      DistribSMul.toAddMonoidHom_apply, map_smul, hD]
  simp only [expOp, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply, map_smul, map_sum, hD, sec9g_iter_comm f _ _ hT]

end Sec9gHelpersD

/-! ### Lemma 9.4.2 -/

section Sec9gShiftLog

/-- The logarithm on an element scaled by `1 + t`, where `t` is fixed by the shift. -/
private theorem sec9g_log_eigen {B : Type} [CommRing B] (σ : B →+* B) (m : ℕ)
    (inv : ℕ → B) (t x : B) (ht : σ t = t) (hx : σ x - x = t * x) :
    ∑ j ∈ Finset.range m, (-1 : B) ^ j * inv (j + 1) * (fun y => σ y - y)^[j + 1] x =
      t * (∑ j ∈ Finset.range m, (-1 : B) ^ j * t ^ j * inv (j + 1)) * x := by
  have hiter (k : ℕ) : (fun y => σ y - y)^[k] x = t ^ k * x := by
    induction k with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, ht, ← mul_sub, hx,
        pow_succ, mul_assoc]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hiter, pow_succ]
  ac_rfl

/-- The congruence of the dilation to the identity survives the localization. -/
private theorem sec9g_precShift_dvd (F : ZFrame d R) (m : ℕ) (i : Fin d) (x : Bm(R, m)) :
    precH R m ∣ precShift F m i x - x := by
  obtain ⟨a, k, rfl⟩ := sec9g_surj R m x
  rw [map_mul, map_pow, sec9g_precShift_inv, precShift_precMap, ← sub_mul,
    ← (precMap R m).map_sub, ← F.lift.partial_difference, map_mul, map_mul, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

end Sec9gShiftLog

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. On functions `log γᵢ = λ xᵢ ∂ᵢ`:
`∑_{j=1}^{m} (-1)^{j-1}(γᵢ - 1)^j / j = λ xᵢ ∂ᵢ` on the precision ring. -/
theorem precShift_log (F : ZFrame d R) (m : ℕ) (i : Fin d) (f : Bm(R, m)) :
    ∑ j ∈ Finset.range m, (-1 : Bm(R, m)) ^ j * precInv R m (j + 1) *
        (fun g : Bm(R, m) => precShift F m i g - g)^[j + 1] f =
      lam R m * precMap R m (F.lift.t i) * precPartial F m i f := by
  have ht : precShift F m i (precH R m) = precH R m := by
    rw [precH, precShift_precMap, AlgHom.commutes]
  obtain ⟨D, hD⟩ := exists_finiteLog_derivation (precShift F m i) m (precInv R m)
    (precInv_mul R m) (precH R m) ht (sec9g_precShift_dvd F m i) (sec9g_precH_pow R m)
  have hfix (x : Bm(R, m)) (hx : precShift F m i x = x) : D x = 0 := by
    rw [hD, sec9g_log_eigen _ _ _ 0 x (map_zero _) (by rw [hx, sub_self, zero_mul]),
      zero_mul, zero_mul]
  let c := lam R m * precMap R m (F.lift.t i)
  have he : D = c • precPartial F m i := by
    refine (sec9g_prec_direction F m (fun j => c * (if j = i then 1 else 0))).unique
      ⟨hfix _ ht, fun j => ?_⟩ ⟨?_, fun j => ?_⟩
    · by_cases hj : j = i
      · subst j
        have hx : precShift F m i (precMap R m (F.lift.t i)) - precMap R m (F.lift.t i) =
            precH R m * precMap R m (F.lift.t i) := by
          let a := (precMap R m).comp (algebraMap S Ah(R))
          have hq : precH R m = a Polynomial.X - 1 :=
            (a.map_sub Polynomial.X 1).trans (by rw [a.map_one])
          rw [precShift_precMap, F.lift.shift_t, ite_eq_left rfl, map_mul, hq,
            sub_mul, one_mul]
          rfl
        rw [hD, sec9g_log_eigen _ _ _ _ _ ht hx, ite_eq_left rfl, mul_one]
        rfl
      · rw [ite_eq_right hj, mul_zero]
        exact hfix _ (by rw [precShift_precMap, F.lift.shift_t, ite_eq_right hj])
    · rw [smul_apply, (precPartial_spec F m i).1, smul_zero]
    · rw [smul_apply, (precPartial_spec F m i).2, smul_eq_mul]
  rw [← hD, he, smul_apply, smul_eq_mul]

section Sec9gConnectionSeries

variable {M : Type} [AddCommGroup M]

private theorem sec9g_iter_eq (T : M →+ M) (j : ℕ) (v : M) :
    iterHom T j v = (⇑T)^[j] v := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterHom, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']

private theorem sec9g_log_apply (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D : M →+ M) (v : M) :
    logOp F m i D v = hDivLam R m • ∑ k ∈ Finset.range m,
      ((-1 : Bm(R, m)) ^ k * precH R m ^ k * precInv R m (k + 1)) •
        D ((fun y => precMap R m (F.lift.t i) • D y)^[k] v) := by
  simp only [logOp, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply, sec9g_iter_eq]
  rfl

private theorem sec9g_exp_apply (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D : M →+ M) (v : M) :
    expOp F m i D v = lamDivH R m • ∑ k ∈ Finset.range m,
      ((precH R m * lamDivH R m) ^ k * precInv R m (k + 1).factorial) •
        D ((fun y => precMap R m (F.lift.t i) • D y)^[k] v) := by
  simp only [expOp, lam, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply, sec9g_iter_eq]
  rfl

private theorem sec9g_exp_log (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D : M →+ M) (hD : ∀ v, D (precH R m • v) = precH R m • D v) :
    expOp F m i (logOp F m i D) = D :=
  (divided_log_exp_inverse m (precInv R m) (precInv_mul R m) (precH R m)
    (precMap R m (F.lift.t i)) (lamDivH R m) (hDivLam R m) (sec9g_precH_pow R m)
    rfl (Ring.mul_inverse_cancel _ (isUnit_lamDivH R m)) (logOp F m i) (expOp F m i)
    (sec9g_log_apply F m i) (sec9g_exp_apply F m i) D hD).1

/-- The scalars commuting with an additive operator form a subring. -/
private def sec9g_scalars (B : Type) [CommRing B] [Module B M] (T : M →+ M) : Subring B where
  carrier := {a | ∀ v, T (a • v) = a • T v}
  zero_mem' v := by rw [zero_smul, map_zero, zero_smul]
  one_mem' v := by rw [one_smul, one_smul]
  add_mem' {a b} ha hb v := by rw [add_smul, map_add, ha, hb, add_smul]
  neg_mem' {a} ha v := by rw [neg_smul, map_neg, ha, neg_smul]
  mul_mem' {a b} ha hb v := by rw [mul_smul, ha, hb, mul_smul]

private theorem sec9g_scalar_inv {B : Type} [CommRing B] [Module B M] (T : M →+ M)
    {a b : B} (ha : a ∈ sec9g_scalars B T) (hab : a * b = 1) : b ∈ sec9g_scalars B T := by
  intro v
  have e (w : M) : T (a • w) = a • T w := ha w
  calc
    T (b • v) = b • (a • T (b • v)) := by rw [← mul_smul, mul_comm b, hab, one_smul]
    _ = b • T v := by rw [← e, ← mul_smul, hab, one_smul]

private theorem sec9g_scalar_coeffs (R : Type) [CommRing R] (m : ℕ) [Module Bm(R, m) M]
    (T : M →+ M) (ht : ∀ v, T (precH R m • v) = precH R m • T v) :
    let K := sec9g_scalars Bm(R, m) T
    lamDivH R m ∈ K ∧ hDivLam R m ∈ K ∧
      (∀ k ∈ Finset.range m, (-1 : Bm(R, m)) ^ k * precH R m ^ k * precInv R m (k + 1) ∈ K) ∧
      (∀ k ∈ Finset.range m,
        (precH R m * lamDivH R m) ^ k * precInv R m (k + 1).factorial ∈ K) := by
  let K := sec9g_scalars Bm(R, m) T
  have hinv (n : ℕ) (hn : 0 < n) (hd : n ∣ (m + 1).factorial) : precInv R m n ∈ K :=
    sec9g_scalar_inv T (natCast_mem K n) (precInv_mul R m n hn hd)
  have hl (k : ℕ) (hk : k ∈ Finset.range m) :
      (-1 : Bm(R, m)) ^ k * precH R m ^ k * precInv R m (k + 1) ∈ K :=
    K.mul_mem (K.mul_mem (K.pow_mem (K.neg_mem K.one_mem) _) (K.pow_mem ht _))
      (hinv _ (Nat.succ_pos _) (Nat.dvd_factorial (Nat.succ_pos _)
        (Nat.succ_le_succ (Finset.mem_range.mp hk).le)))
  have hr : lamDivH R m ∈ K := K.sum_mem hl
  refine ⟨hr, sec9g_scalar_inv T hr (Ring.mul_inverse_cancel _ (isUnit_lamDivH R m)), hl,
    fun k hk => K.mul_mem (K.pow_mem (K.mul_mem ht hr) _) ?_⟩
  exact hinv _ (Nat.factorial_pos _) (Nat.factorial_dvd_factorial
    (Nat.succ_le_succ (Finset.mem_range.mp hk).le))

private theorem sec9g_series_comm {B : Type} [CommRing B] [Module B M]
    (D T : M →+ M) (x b : B) (m : ℕ) (c : ℕ → B)
    (hx : ∀ v, T (x • v) = x • T v) (hD : ∀ v, T (D v) = D (T v))
    (hb : b ∈ sec9g_scalars B T) (hc : ∀ k ∈ Finset.range m, c k ∈ sec9g_scalars B T)
    (v : M) :
    T (b • ∑ k ∈ Finset.range m, c k • D ((fun y => x • D y)^[k] v)) =
      b • ∑ k ∈ Finset.range m, c k • D ((fun y => x • D y)^[k] (T v)) := by
  have e : Function.Commute T (fun y => x • D y) := fun y => by rw [hx, hD]
  have eb (w : M) : T (b • w) = b • T w := hb w
  rw [eb, map_sum]
  refine congrArg (b • ·) (Finset.sum_congr rfl fun k hk => ?_)
  have ec (w : M) : T (c k • w) = c k • T w := hc k hk w
  rw [ec, hD, e.iterate_right k v]

private theorem sec9g_log_commutes (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D T : M →+ M) (ht : ∀ v, T (precH R m • v) = precH R m • T v)
    (hx : ∀ v, T (precMap R m (F.lift.t i) • v) = precMap R m (F.lift.t i) • T v)
    (hD : ∀ v, T (D v) = D (T v)) (v : M) :
    T (logOp F m i D v) = logOp F m i D (T v) := by
  obtain ⟨_, hb, hc, _⟩ := sec9g_scalar_coeffs R m T ht
  rw [sec9g_log_apply, sec9g_log_apply]
  exact sec9g_series_comm D T _ _ m _ hx hD hb hc v

private theorem sec9g_exp_commutes (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D T : M →+ M) (ht : ∀ v, T (precH R m • v) = precH R m • T v)
    (hx : ∀ v, T (precMap R m (F.lift.t i) • v) = precMap R m (F.lift.t i) • T v)
    (hD : ∀ v, T (D v) = D (T v)) (v : M) :
    T (expOp F m i D v) = expOp F m i D (T v) := by
  obtain ⟨hb, _, _, hc⟩ := sec9g_scalar_coeffs R m T ht
  rw [sec9g_exp_apply, sec9g_exp_apply]
  exact sec9g_series_comm D T _ _ m _ hx hD hb hc v

/-- Distinct directions commute after a substitution, provided each new
operator commutes with every map commuting with the old one, its coordinate
and the parameter. -/
private theorem sec9g_direction_comm {B : Type} [CommRing B] [Module B M] (t : B)
    (x : Fin d → B) (D L : Fin d → M →+ M)
    (ht : ∀ i v, D i (t • v) = t • D i v)
    (hx : ∀ i j, j ≠ i → ∀ v, D i (x j • v) = x j • D i v)
    (hd : ∀ i j v, D i (D j v) = D j (D i v))
    (hL : ∀ i (T : M →+ M), (∀ v, T (t • v) = t • T v) →
      (∀ v, T (x i • v) = x i • T v) → (∀ v, T (D i v) = D i (T v)) →
      ∀ v, T (L i v) = L i (T v)) (i j : Fin d) (v : M) :
    L i (L j v) = L j (L i v) := by
  by_cases e : i = j
  · rw [e]
  have hs (a : B) (ha : ∀ w, D i (a • w) = a • D i w) (w : M) :
      L i (a • w) = a • L i w :=
    (hL i (DistribSMul.toAddMonoidHom M a) (smul_comm a t) (smul_comm a (x i))
      (fun y => (ha y).symm) w).symm
  exact hL j (L i) (hs t (ht i)) (hs (x j) (hx i j (Ne.symm e)))
    (fun w => (hL i (D j) (ht j) (hx j i e) (hd j i) w).symm) v

end Sec9gConnectionSeries

section Sec9gLeibniz

variable {M : Type} [AddCommGroup M]

/-- The difference identity descends to the localization with the Jackson
quotient already taken on the completed chart. -/
private theorem sec9g_shift_add (F : ZFrame d R) (m : ℕ) (i : Fin d) (f : Bm(R, m)) :
    precShift F m i f = f + (precH R m * precMap R m (F.lift.t i)) * precJackson F m i f := by
  obtain ⟨a, k, rfl⟩ := sec9g_surj R m f
  rw [map_mul, map_pow, sec9g_precShift_inv, precShift_precMap, sec9g_precJackson_spec,
    precH, ← mul_assoc, ← map_mul, ← map_mul, F.lift.partial_difference,
    (precMap R m).map_sub, sub_mul]
  exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm

/-- The frame values are computed before reduction, where the defining
Jackson quotient is unique. -/
private theorem sec9g_jackson_frame (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precJackson F m i (precH R m) = 0 ∧
      ∀ j, precJackson F m i (precMap R m (F.lift.t j)) = if j = i then 1 else 0 := by
  constructor
  · have e : F.lift.partialOp i (algebraMap S Ah(R) h) = 0 := by
      refine F.lift.ht_regular i ?_
      beta_reduce
      rw [F.lift.partial_difference, AlgHom.commutes, sub_self, mul_zero]
    rw [precH, precJackson_precMap, e, map_zero]
  intro j
  have e : F.lift.partialOp i (F.lift.t j) = if j = i then 1 else 0 := by
    refine F.lift.ht_regular i ?_
    beta_reduce
    rw [F.lift.partial_difference, F.lift.shift_t]
    by_cases hj : j = i
    · subst j
      have hh : algebraMap S Ah(R) h = algebraMap S Ah(R) Polynomial.X - 1 :=
        ((algebraMap S Ah(R)).map_sub Polynomial.X 1).trans (by rw [map_one])
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, hh, sub_mul, one_mul]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_self, mul_zero]
  rw [precJackson_precMap, e, apply_ite (precMap R m), map_one, map_zero]

private theorem sec9g_q_h (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M]
    (C : PrecQConnection F m M) (i : Fin d) (v : M) :
    C.D i (precH R m • v) = precH R m • C.D i v := by
  rw [C.leibniz, sec9g_shift_add, (sec9g_jackson_frame F m i).1, mul_zero, add_zero,
    zero_smul, zero_add]

private theorem sec9g_q_other (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M]
    (C : PrecQConnection F m M) (i j : Fin d) (hne : j ≠ i) (v : M) :
    C.D i (precMap R m (F.lift.t j) • v) = precMap R m (F.lift.t j) • C.D i v := by
  rw [C.leibniz, sec9g_shift_add, (sec9g_jackson_frame F m i).2, ite_eq_right hne, mul_zero,
    add_zero, zero_smul, zero_add]

private theorem sec9g_log_h (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D : M →+ M) (hD : ∀ v, D (precH R m • v) = precH R m • D v) (v : M) :
    logOp F m i D (precH R m • v) = precH R m • logOp F m i D v :=
  (sec9g_log_commutes F m i D (DistribSMul.toAddMonoidHom M (precH R m))
    (smul_comm _ _) (smul_comm _ _) (fun w => (hD w).symm) v).symm

/-- Specialize the bilinear identity to the action of the precision ring. -/
private theorem sec9g_exp_rule (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (δ : Bm(R, m) →+ Bm(R, m)) (T : M →+ M)
    (ht : ∀ v, T (precH R m • v) = precH R m • T v)
    (he : expOp F m i δ = precJackson F m i) :
    (∀ f v, expOp F m i T (f • v) =
      precJackson F m i f • v + precShift F m i f • expOp F m i T v) ↔
    (∀ f : Bm(R, m), ∀ v, T (f • v) = δ f • v + f • T v) := by
  have hi (n : ℕ) (hn : n ≤ m + 1) :
      (n.factorial : Bm(R, m)) * precInv R m n.factorial = 1 :=
    precInv_mul _ _ _ (Nat.factorial_pos _) (Nat.factorial_dvd_factorial hn)
  have e := divided_exp_leibniz_iff m (precInv R m) hi (precH R m) (lamDivH R m)
    (precMap R m (F.lift.t i)) (sec9g_precH_pow R m) (isUnit_lamDivH R m)
    (LinearMap.lsmul Bm(R, m) M) δ (expOp F m i δ) T (expOp F m i T) T (expOp F m i T)
    ht (sec9g_exp_apply F m i δ) (sec9g_exp_apply F m i T) (sec9g_exp_apply F m i T)
  simp only [LinearMap.lsmul_apply, he] at e
  simp only [sec9g_shift_add, add_smul, mul_smul, ← add_assoc]
  simpa only [mul_smul] using e

private theorem sec9g_recover_jackson (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    expOp F m i (logOp F m i (precJackson F m i)) = precJackson F m i := by
  obtain ⟨C, hc⟩ := sec9g_unitQ F m
  rw [← hc]
  exact sec9g_exp_log F m i (C.D i) (sec9g_q_h F m C i)

/-- Apply the reverse implication for the exponential before identifying the
scalar logarithm with the frame derivative. -/
private theorem sec9g_log_rule (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M]
    (C : PrecQConnection F m M) (i : Fin d) (f : Bm(R, m)) (v : M) :
    logOp F m i (C.D i) (f • v) =
      logOp F m i (precJackson F m i) f • v + f • logOp F m i (C.D i) v := by
  have ht := sec9g_q_h F m C i
  refine (sec9g_exp_rule F m i _ (logOp F m i (C.D i)) (sec9g_log_h F m i _ ht)
    (sec9g_recover_jackson F m i)).mp ?_ f v
  rw [sec9g_exp_log F m i _ ht]
  exact C.leibniz i

private theorem sec9g_log_zero (F : ZFrame d R) (m : ℕ) (i : Fin d)
    (f : Bm(R, m)) (hf : precJackson F m i f = 0) :
    logOp F m i (precJackson F m i) f = 0 := by
  have e (k : ℕ) :
      precJackson F m i ((fun y => precMap R m (F.lift.t i) • precJackson F m i y)^[k] f) = 0 := by
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply', ih, smul_zero, map_zero]
  rw [sec9g_log_apply]
  simp only [e, smul_zero, Finset.sum_const_zero]

private theorem sec9g_log_coordinate (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    logOp F m i (precJackson F m i) (precMap R m (F.lift.t i)) = 1 := by
  have hj : precJackson F m i (precMap R m (F.lift.t i)) = 1 :=
    ((sec9g_jackson_frame F m i).2 i).trans (ite_eq_left rfl)
  have e (k : ℕ) : (fun y => precMap R m (F.lift.t i) • precJackson F m i y)^[k]
      (precMap R m (F.lift.t i)) = precMap R m (F.lift.t i) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hj, smul_eq_mul, mul_one]
  rw [sec9g_log_apply]
  simp only [e, hj]
  simp only [smul_eq_mul, mul_one]
  rw [mul_comm]
  exact Ring.mul_inverse_cancel _ (isUnit_lamDivH R m)

private theorem sec9g_to_derivation {B : Type} [CommRing B] [alg : Algebra ℤ B]
    (L : B →+ B) (hL : ∀ f g : B, L (f • g) = L f • g + f • L g) :
    ∃ δ : Derivation ℤ B B, ∀ f, δ f = L f := by
  have halg : alg = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst alg
  refine ⟨Derivation.mk' L.toIntLinearMap (fun f g => ?_), fun _ => rfl⟩
  refine (hL f g).trans ?_
  simp only [smul_eq_mul, mul_comm (L f) g, add_comm]
  rfl

/-- On the unit the logarithm is a derivation by the same product rule. Its
values on the frame determine it uniquely on the precision ring. -/
private theorem sec9g_log_scalar (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    logOp F m i (precJackson F m i) = (precPartial F m i).toLinearMap.toAddMonoidHom := by
  obtain ⟨C, hc⟩ := sec9g_unitQ F m
  have hL := sec9g_log_rule F m C i
  rw [hc] at hL
  obtain ⟨δ, hδ⟩ := sec9g_to_derivation (logOp F m i (precJackson F m i)) hL
  have e : δ = precPartial F m i := by
    refine (exists_precPartial F m i).unique ⟨?_, fun j => ?_⟩ (precPartial_spec F m i)
    · exact (hδ _).trans (sec9g_log_zero F m i _ (sec9g_jackson_frame F m i).1)
    rw [hδ]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact sec9g_log_coordinate F m i
    · rw [ite_eq_right hj]
      exact sec9g_log_zero F m i _ (((sec9g_jackson_frame F m i).2 j).trans (ite_eq_right hj))
  exact AddMonoidHom.ext fun f => (hδ f).symm.trans (DFunLike.congr_fun e f)

end Sec9gLeibniz

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The finite logarithm of a `q`-connection is an ordinary
integrable connection. -/
theorem logOp_connection (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (C : PrecQConnection F m M) :
    ∃ N : PrecConnection F m M, ∀ i, N.N i = logOp F m i (C.D i) := by
  refine ⟨⟨fun i => logOp F m i (C.D i), ?_, ?_⟩, fun i => rfl⟩
  · exact sec9g_direction_comm (precH R m) (fun i => precMap R m (F.lift.t i))
      C.D (fun i => logOp F m i (C.D i)) (sec9g_q_h F m C) (sec9g_q_other F m C)
      C.comm (fun i => sec9g_log_commutes F m i (C.D i))
  · intro i f v
    have e := sec9g_log_rule F m C i f v
    rw [sec9g_log_scalar] at e
    exact e

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The finite exponential of an ordinary integrable
connection is a `q`-connection. -/
theorem expOp_qConnection (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (N : PrecConnection F m M) :
    ∃ C : PrecQConnection F m M, ∀ i, C.D i = expOp F m i (N.N i) := by
  have ht (i : Fin d) (v : M) : N.N i (precH R m • v) = precH R m • N.N i v := by
    rw [N.leibniz, (precPartial_spec F m i).1, zero_smul, zero_add]
  refine ⟨⟨fun i => expOp F m i (N.N i), ?_, ?_⟩, fun i => rfl⟩
  · refine sec9g_direction_comm (precH R m) (fun i => precMap R m (F.lift.t i))
      N.N (fun i => expOp F m i (N.N i)) ht ?_ N.comm
      (fun i => sec9g_exp_commutes F m i (N.N i))
    intro i j hne v
    rw [N.leibniz, (precPartial_spec F m i).2, ite_eq_right hne, zero_smul, zero_add]
  · intro i
    have e := sec9g_recover_jackson F m i
    rw [sec9g_log_scalar] at e
    exact (sec9g_exp_rule F m i _ (N.N i) (ht i) e).mpr (N.leibniz i)

section Sec9gInverse

variable {M : Type} [AddCommGroup M]

private theorem sec9g_iterHom_apply {B : Type} [CommRing B] [Module B M] (x : B)
    (D : M →+ M) (j : ℕ) (v : M) :
    iterHom ((DistribSMul.toAddMonoidHom M x).comp D) j v = (fun y => x • D y)^[j] v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterHom, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']
    rfl

private theorem sec9g_inverse (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d)
    (D : M →+ M) (hD : ∀ v, D (precH R m • v) = precH R m • D v) :
    expOp F m i (logOp F m i D) = D ∧ logOp F m i (expOp F m i D) = D := by
  refine divided_log_exp_inverse m (precInv R m) (precInv_mul R m) (precH R m)
    (precMap R m (F.lift.t i)) (lamDivH R m) (hDivLam R m) (sec9g_precH_pow R m)
    rfl (Ring.mul_inverse_cancel _ (isUnit_lamDivH R m)) (logOp F m i) (expOp F m i) ?_ ?_ D hD
  · intro A v
    simp only [logOp, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.comp_apply, sec9g_iterHom_apply]
  · intro A v
    simp only [expOp, lam, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.comp_apply, sec9g_iterHom_apply]

private theorem sec9g_precJackson_h (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precJackson F m i (precH R m) = 0 := by
  have e : F.lift.partialOp i (algebraMap S Ah(R) h) =
      algebraMap S Ah(R) h * F.lift.partialOp i 1 := by
    simpa only [Algebra.smul_def, mul_one] using (F.lift.partialOp i).map_smul h 1
  rw [precH, precJackson_precMap, e, map_mul, ← precJackson_precMap, map_one,
    sec9g_precJackson_one, mul_zero]

end Sec9gInverse

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Exponential after logarithm recovers the `q`-connection. -/
theorem expOp_logOp (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (C : PrecQConnection F m M) (i : Fin d) :
    expOp F m i (logOp F m i (C.D i)) = C.D i := by
  refine (sec9g_inverse F m i (C.D i) ?_).1
  intro v
  rw [C.leibniz, sec9g_precJackson_h, zero_smul, zero_add, precH, precShift_precMap,
    AlgHom.commutes]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Logarithm after exponential recovers the connection. -/
theorem logOp_expOp (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (N : PrecConnection F m M) (i : Fin d) :
    logOp F m i (expOp F m i (N.N i)) = N.N i := by
  refine (sec9g_inverse F m i (N.N i) ?_).2
  intro v
  rw [N.leibniz, (precPartial_spec F m i).1, zero_smul, zero_add]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. On the unit object the logarithm of the Jackson
derivative is the ordinary partial derivative. -/
theorem logOp_unit (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    logOp F m i (precJackson F m i) = (precPartial F m i).toLinearMap.toAddMonoidHom := by
  obtain ⟨C, hC⟩ := sec9g_unitQ F m
  obtain ⟨N, hN⟩ := logOp_connection F m C
  have h1 : ∀ j, precJackson F m i (iterHom ((DistribSMul.toAddMonoidHom Bm(R, m)
      (precMap R m (F.lift.t i))).comp (precJackson F m i)) j 1) = 0 := by
    intro j
    induction j with
    | zero => exact sec9g_precJackson_one F m i
    | succ j ih =>
      have e : iterHom ((DistribSMul.toAddMonoidHom Bm(R, m)
          (precMap R m (F.lift.t i))).comp (precJackson F m i)) (j + 1) 1 =
        (DistribSMul.toAddMonoidHom Bm(R, m) (precMap R m (F.lift.t i)))
          (precJackson F m i (iterHom ((DistribSMul.toAddMonoidHom Bm(R, m)
            (precMap R m (F.lift.t i))).comp (precJackson F m i)) j 1)) := rfl
      rw [e, ih, map_zero, map_zero]
  have h0 : logOp F m i (precJackson F m i) 1 = 0 := by
    simp only [logOp, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.comp_apply, h1, smul_zero, Finset.sum_const_zero]
  refine AddMonoidHom.ext fun f => ?_
  have h2 := N.leibniz i f 1
  rw [hN, hC, h0] at h2
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h2
  exact h2

/-- Paper: Complete Lemma I.3.4.1.1, p. 91 ("It preserves horizontal maps"). A `B_m`-linear map
between modules with `q`-connections is horizontal for `Dᵢ` if and only if it is
horizontal for the finite logarithms `∇ᵢ`; with `expOp_logOp` and `logOp_expOp` this makes
the passage an equivalence of categories. -/
theorem logOp_horizontal_iff (F : ZFrame d R) (m : ℕ) {M N : Type} [AddCommGroup M]
    [Module Bm(R, m) M] [AddCommGroup N] [Module Bm(R, m) N] (CM : PrecQConnection F m M)
    (CN : PrecQConnection F m N) (f : M →ₗ[Bm(R, m)] N) (i : Fin d) :
    (∀ v, f (CM.D i v) = CN.D i (f v)) ↔
      ∀ v, f (logOp F m i (CM.D i) v) = logOp F m i (CN.D i) (f v) := by
  refine ⟨fun hD v => sec9g_logOp_comm F m f i _ _ hD v, fun hL v => ?_⟩
  have h1 := sec9g_expOp_comm F m f i _ _ hL v
  rwa [expOp_logOp, expOp_logOp] at h1

section Sec9gLogTensor

variable {B M N : Type} [CommRing B] [AddCommGroup M] [AddCommGroup N]

private theorem sec9g_tmul_ext [Module B M] [Module B N]
    {T U : M ⊗[B] N →+ M ⊗[B] N}
    (he : ∀ v w, T (v ⊗ₜ w) = U (v ⊗ₜ w)) : T = U := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul v w => exact he v w
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The ordinary tensor rule is balanced because either placement of a scalar
contributes the same derivative of that scalar. -/
private theorem sec9g_tensor_lift [Module B M] [Module B N]
    (δ : B → B) (D : M →+ M) (E : N →+ N)
    (hD : ∀ a v, D (a • v) = δ a • v + a • D v)
    (hE : ∀ a w, E (a • w) = δ a • w + a • E w) :
    ∃ T : M ⊗[B] N →+ M ⊗[B] N, ∀ v w, T (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w := by
  let f : M →+ N →+ M ⊗[B] N :=
    AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => D v ⊗ₜ[B] w + v ⊗ₜ[B] E w)
      (fun w w' => by
        simp only [map_add, TensorProduct.tmul_add]
        exact add_add_add_comm ..)) (fun v v' => by
          refine AddMonoidHom.ext fun w => ?_
          simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add,
            TensorProduct.add_tmul]
          exact add_add_add_comm ..)
  refine ⟨TensorProduct.liftAddHom f ?_, fun v w => rfl⟩
  intro a v w
  simp only [f, AddMonoidHom.mk'_apply, hD, hE, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [add_assoc, add_left_comm]

/-- The ordinary tensor operators commute by commutation on each factor. -/
private theorem sec9g_tensor_connection (F : ZFrame d R) (m : ℕ)
    [Module Bm(R, m) M] [Module Bm(R, m) N]
    (P : PrecConnection F m M) (Q : PrecConnection F m N) :
    ∃ L : PrecConnection F m (M ⊗[Bm(R, m)] N), ∀ i v w,
      L.N i (v ⊗ₜ w) = P.N i v ⊗ₜ w + v ⊗ₜ Q.N i w := by
  choose T hT using fun i => sec9g_tensor_lift (precPartial F m i) (P.N i) (Q.N i)
    (P.leibniz i) (Q.leibniz i)
  refine ⟨⟨T, ?_, ?_⟩, hT⟩
  · intro i j z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [hT, map_add, P.comm i j, Q.comm i j]
      exact add_add_add_comm ..
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · intro i a z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      rw [TensorProduct.smul_tmul', hT, P.leibniz, TensorProduct.add_tmul, hT,
        smul_add, add_assoc]
      rfl
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
      exact add_add_add_comm ..

/-- Apply the divided exponential to the universal bilinear pairing. Its cross
term gives exactly the mixed term in Complete (I.3.4.1.5). -/
private theorem sec9g_exp_tensor (F : ZFrame d R) (m : ℕ)
    [Module Bm(R, m) M] [Module Bm(R, m) N] (i : Fin d)
    (D : M →+ M) (E : N →+ N) (L : PrecConnection F m (M ⊗[Bm(R, m)] N))
    (hL : ∀ v w, L.N i (v ⊗ₜ w) = D v ⊗ₜ w + v ⊗ₜ E w) :
    ∀ v w, expOp F m i (L.N i) (v ⊗ₜ w) =
      expOp F m i D v ⊗ₜ w + v ⊗ₜ expOp F m i E w +
        (precH R m * precMap R m (F.lift.t i)) • (expOp F m i D v ⊗ₜ expOp F m i E w) := by
  have hi (n : ℕ) (hn : n ≤ m + 1) :
      (n.factorial : Bm(R, m)) * precInv R m n.factorial = 1 :=
    precInv_mul _ _ _ (Nat.factorial_pos _) (Nat.factorial_dvd_factorial hn)
  have ht (z) : L.N i (precH R m • z) = precH R m • L.N i z := by
    rw [L.leibniz, (precPartial_spec F m i).1, zero_smul, zero_add]
  exact (divided_exp_leibniz_iff m (precInv R m) hi (precH R m) (lamDivH R m)
    (precMap R m (F.lift.t i)) (sec9g_precH_pow R m) (isUnit_lamDivH R m)
    (TensorProduct.mk Bm(R, m) M N) D (expOp F m i D) E (expOp F m i E)
    (L.N i) (expOp F m i (L.N i)) ht (sec9g_exp_apply F m i D) (sec9g_exp_apply F m i E)
    (sec9g_exp_apply F m i (L.N i))).mpr hL

/-- Exponentiate the ordinary tensor connection of the two logarithms.
The two inverse identities give both tensor rules for the resulting operator. -/
private theorem sec9g_tensor_pair (F : ZFrame d R) (m : ℕ)
    [Module Bm(R, m) M] [Module Bm(R, m) N]
    (CM : PrecQConnection F m M) (CN : PrecQConnection F m N) :
    ∃ C : PrecQConnection F m (M ⊗[Bm(R, m)] N),
      (∀ i v w, C.D i (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
        (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w)) ∧
      ∀ i v w, logOp F m i (C.D i) (v ⊗ₜ w) =
        logOp F m i (CM.D i) v ⊗ₜ w + v ⊗ₜ logOp F m i (CN.D i) w := by
  obtain ⟨P, hP⟩ := logOp_connection F m CM
  obtain ⟨Q, hQ⟩ := logOp_connection F m CN
  obtain ⟨L, hL⟩ := sec9g_tensor_connection F m P Q
  obtain ⟨C, hC⟩ := expOp_qConnection F m L
  refine ⟨C, ?_, ?_⟩
  · intro i
    have e := sec9g_exp_tensor F m i (P.N i) (Q.N i) L (hL i)
    rw [hP, hQ, expOp_logOp, expOp_logOp, ← hC] at e
    exact e
  · intro i v w
    rw [hC, logOp_expOp, hL, hP, hQ]

end Sec9gLogTensor

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor product of `q`-connections at
finite precision: the formula `Dᵢ(v ⊗ w) = Dᵢv ⊗ w + v ⊗ Dᵢw + h xᵢ Dᵢv ⊗ Dᵢw` is
balanced by the twisted Leibniz rule and defines a unique `q`-connection on `M ⊗ N`. -/
theorem exists_precTensor (F : ZFrame d R) (m : ℕ) {M N : Type} [AddCommGroup M]
    [Module Bm(R, m) M] [AddCommGroup N] [Module Bm(R, m) N] (CM : PrecQConnection F m M)
    (CN : PrecQConnection F m N) :
    ∃! C : PrecQConnection F m (M ⊗[Bm(R, m)] N), ∀ i (v : M) (w : N),
      C.D i (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
        (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w) := by
  obtain ⟨C, hC, _⟩ := sec9g_tensor_pair F m CM CN
  refine ⟨C, hC, fun U hU => ?_⟩
  have e : U.D = C.D := funext fun i => sec9g_tmul_ext fun v w =>
    (hU i v w).trans (hC i v w).symm
  cases C
  cases U
  cases e
  rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Monoidality: if `T` is the tensor `q`-operator on
`M ⊗ N` (`exists_precTensor`), `Dᵢ(v ⊗ w) = Dᵢv ⊗ w + v ⊗ Dᵢw + h xᵢ Dᵢv ⊗ Dᵢw`, its logarithm is the ordinary
tensor connection of the two logarithms. -/
theorem logOp_tensor (F : ZFrame d R) (m : ℕ) {M N : Type} [AddCommGroup M] [Module Bm(R, m) M]
    [AddCommGroup N] [Module Bm(R, m) N] (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (i : Fin d) (T : M ⊗[Bm(R, m)] N →+ M ⊗[Bm(R, m)] N)
    (_ : ∀ v w, T (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
      (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w)) (v : M) (w : N) :
    logOp F m i T (v ⊗ₜ w) = logOp F m i (CM.D i) v ⊗ₜ w + v ⊗ₜ logOp F m i (CN.D i) w := by
  rename_i hT
  obtain ⟨C, hC, hL⟩ := sec9g_tensor_pair F m CM CN
  have e : T = C.D i := sec9g_tmul_ext fun a b => (hT a b).trans (hC i a b).symm
  rw [e, hL]

section Sec9gUnitWitness

open TrivSqZeroExt

/-- Flatness over the polynomial chart ensures that no power of the
denominator at precision two vanishes. -/
private theorem sec9g_away_nontrivial [Nontrivial R] (F : ZFrame d R) :
    Nontrivial (Localization.Away ((Nat.factorial 3 : ℕ) : R)) := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  apply (IsLocalization.toLocalizationMap (Submonoid.powers ((Nat.factorial 3 : ℕ) : R))
    (Localization.Away ((Nat.factorial 3 : ℕ) : R))).nontrivial
  rintro ⟨k, hk⟩
  have hr : IsRegular (((Nat.factorial 3 : ℕ) : MvPolynomial (Fin d) ℤ) ^ k) :=
    IsRegular.of_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  apply (one_ne_zero : (1 : R) ≠ 0)
  refine Module.Flat.isSMulRegular_of_isRegular (M := R) hr ?_
  beta_reduce
  rw [Algebra.smul_def, mul_one, smul_zero, map_pow, map_natCast]
  exact hk

/-- Evaluate at `q = 1 + ε` in the dual numbers over a nonzero ring in which
`3!` is invertible. This detects the class of `h` modulo `h²`. -/
private theorem sec9g_precH_two_ne [Nontrivial R] (F : ZFrame d R) : precH R 2 ≠ 0 := by
  let L := Localization.Away ((Nat.factorial 3 : ℕ) : R)
  have : Nontrivial L := sec9g_away_nontrivial F
  let ε : TrivSqZeroExt L L := inr (1 : L)
  let u : S ⊗[ℤ] R →+* TrivSqZeroExt L L :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (ε + 1))
      ((inlHom L L).comp (algebraMap R L)).toIntAlgHom (fun _ _ => Commute.all _ _)).toRingHom
  have hu : u (algebraMap S (S ⊗[ℤ] R) h) = ε := by
    simp only [u, h, Algebra.TensorProduct.algebraMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, Algebra.algebraMap_self,
      RingHom.id_apply, map_one, mul_one, map_sub, Polynomial.aeval_X, add_sub_cancel_right]
  have hn : IsUnit ((Nat.factorial 3 : ℕ) : TrivSqZeroExt L L) := by
    rw [isUnit_iff_isUnit_fst, fst_natCast, ← map_natCast (algebraMap R L)]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨e, he, _⟩ := sec9g_prec_universal R 2 _ u
    (by rw [hu, pow_two]; exact inr_mul_inr L 1 1) hn
  intro h0
  have eq := he (algebraMap S (S ⊗[ℤ] R) h)
  rw [← IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R), ← precH, h0, map_zero, hu] at eq
  exact one_ne_zero (congrArg TrivSqZeroExt.snd eq.symm : (1 : L) = 0)

/-- On a square the two product rules differ by `h x`. Its ordinary derivative
is `h`, so detecting the difference does not require cancelling `x`. -/
private theorem sec9g_square_ne [Nontrivial R] (F : ZFrame d R) (i : Fin d)
    (x : Bm(R, 2)) (hx : precJackson F 2 i x = 1) (hy : precPartial F 2 i x = 1)
    (ht : x = precMap R 2 (F.lift.t i)) :
    precJackson F 2 i (x ^ 2) ≠ precPartial F 2 i (x ^ 2) := by
  intro e
  rw [pow_two x, sec9g_precJackson_mul, sec9g_shift_add, ← ht, hx, Derivation.leibniz, hy] at e
  simp only [smul_eq_mul, mul_one, one_mul, add_right_inj, add_eq_left] at e
  have h0 := congrArg (precPartial F 2 i) e
  rw [Derivation.leibniz, hy, (precPartial_spec F 2 i).1, smul_eq_mul, mul_one,
    smul_zero, add_zero, map_zero] at h0
  exact sec9g_precH_two_ne F h0

end Sec9gUnitWitness

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Non-vacuity witness: the precision ring carries the
unit `q`-connection `Dᵢ = ∂_{q,i}` and the unit connection `∇ᵢ = ∂ᵢ`, and for the
polynomial frame of `ℤ[x]` at precision `h²` the ring is nonzero and `∂_q x = 1`. -/
theorem precQConnection_witness (F : ZFrame d R) (m : ℕ) :
    Nonempty (PrecQConnection F m Bm(R, m)) ∧ Nonempty (PrecConnection F m Bm(R, m)) ∧
      Nontrivial Bm(MvPolynomial (Fin 1) ℤ, 2) ∧
      precJackson (ZFrame.polynomial 1) 2 0 (precMap _ 2 ((ZFrame.polynomial 1).lift.t 0)) = 1 := by
  obtain ⟨C, _⟩ := sec9g_unitQ F m
  obtain ⟨N, _⟩ := logOp_connection F m C
  refine ⟨⟨C⟩, ⟨N⟩, nontrivial_of_ne _ _ (sec9g_precH_two_ne (ZFrame.polynomial 1)), ?_⟩
  rw [(sec9g_jackson_frame (ZFrame.polynomial 1) 2 0).2, ite_eq_left rfl]

/-- Paper: Complete Lemma I.3.4.1.1, p. 91 (`eq:s2-log`, `eq:s2-exp`). Joint witness for the pair of
unit operators on the line at precision `h²`: the unit `q`-connection `D₀ = ∂_q` and the
unit connection `∇₀ = ∂` are exchanged by the finite logarithm and exponential, both send
`x` to `1`, and they differ on `x²` (`(2+h)x` versus `2x`). -/
theorem prec_operator_witness [Nontrivial R] (F : ZFrame 1 R) :
    let x := precMap R 2 (F.lift.t 0)
    ∃ (C : PrecQConnection F 2 Bm(R, 2)) (N : PrecConnection F 2 Bm(R, 2)),
      C.D 0 = precJackson F 2 0 ∧ N.N 0 = (precPartial F 2 0).toLinearMap.toAddMonoidHom ∧
      N.N 0 = logOp F 2 0 (C.D 0) ∧ C.D 0 = expOp F 2 0 (N.N 0) ∧
      C.D 0 x = 1 ∧ N.N 0 x = 1 ∧ C.D 0 (x^2) ≠ N.N 0 (x^2) := by
  intro x
  obtain ⟨C, hC⟩ := sec9g_unitQ F 2
  obtain ⟨N, hN⟩ := logOp_connection F 2 C
  have hδ : N.N 0 = (precPartial F 2 0).toLinearMap.toAddMonoidHom := by
    rw [hN, hC, logOp_unit]
  have hx : precJackson F 2 0 x = 1 := ((sec9g_jackson_frame F 2 0).2 0).trans (ite_eq_left rfl)
  have hy : precPartial F 2 0 x = 1 := ((precPartial_spec F 2 0).2 0).trans (ite_eq_left rfl)
  refine ⟨C, N, hC 0, hδ, hN 0, ?_, ?_, ?_, ?_⟩
  · rw [hN, expOp_logOp]
  · rw [hC, hx]
  · rw [hδ]
    exact hy
  · rw [hC, hδ]
    exact sec9g_square_ne F 0 x hx hy rfl

/-! ### Lemma 9.4.3: the operator estimates at a prime -/

section Sec9gPrime

open TrivSqZeroExt

/-- A derivation into a ring killed by `h` is determined by its values on
the base and coordinates. First use formal étaleness on the chart, then
represent each completed element modulo `h` by an element of the chart. -/
private theorem sec9g_tangent_zero {A B : Type} [CommRing A] [CommRing B] [Algebra S A]
    (F : EtaleFrame d A) (ρ : hat(A) →+* B) (hρ : ρ (algebraMap S hat(A) h) = 0)
    (E : hat(A) →+ B) (h1 : E 1 = 0)
    (hm : ∀ a b, E (a * b) = ρ a * E b + ρ b * E a)
    (hh : E (algebraMap S hat(A) h) = 0) (ht : ∀ j, E (F.t j) = 0) (f : hat(A)) :
    E f = 0 := by
  let u : hat(A) →+* TrivSqZeroExt B B :=
    { toFun := fun x => (ρ x, E x)
      map_zero' := TrivSqZeroExt.ext (map_zero ρ) (map_zero E)
      map_one' := TrivSqZeroExt.ext (map_one ρ) h1
      map_add' := fun x y => TrivSqZeroExt.ext (map_add ρ x y) (map_add E x y)
      map_mul' := fun x y => by
        refine TrivSqZeroExt.ext (map_mul ρ x y) ?_
        change E (x * y) = ρ x • E y + MulOpposite.op (ρ y) • E x
        rw [op_smul_eq_smul, smul_eq_mul, smul_eq_mul, hm] }
  let ι := algebraMap A hat(A)
  have he : u.comp ι = (inlHom B B).comp (ρ.comp ι) := by
    apply (sec9g_chart_tangent F.g F.etale (ρ.comp ι) (fun _ => 0)).unique
    · refine ⟨fun _ => rfl, ?_, ht⟩
      change E (algebraMap A hat(A) (algebraMap S A h)) = 0
      rwa [← IsScalarTower.algebraMap_apply S A hat(A)]
    · exact ⟨fun _ => rfl, rfl, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := sec9g_dense (A := A) 1 f
  have h0 : E (ι x) = 0 := congrArg TrivSqZeroExt.snd (RingHom.congr_fun he x)
  rw [pow_one] at hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)
  have hxy := congrArg E hy
  rw [map_sub, hm, hρ, hh, zero_mul, mul_zero, add_zero] at hxy
  exact (sub_eq_zero.mp hxy).symm.trans h0

private theorem sec9g_partial_base (F : ZFrame d R) (i : Fin d) (s : S) :
    F.lift.partialOp i (algebraMap S Ah(R) s) = 0 := by
  apply F.lift.ht_regular i
  beta_reduce
  rw [F.lift.partial_difference, AlgHom.commutes, sub_self, mul_zero]

private theorem sec9g_D_base (F : ZFrame d R) {M : Type} [AddCommGroup M] [Module Ah(R) M]
    (C : QConnection F M) (i : Fin d) (s : S) (v : M) :
    C.D i (algebraMap S Ah(R) s • v) = algebraMap S Ah(R) s • C.D i v := by
  rw [C.leibniz, sec9g_partial_base, zero_smul, zero_add, AlgHom.commutes]

private theorem sec9g_prime_rule (F : ZFrame d R) {M : Type} [AddCommGroup M] [Module Ah(R) M]
    (C : QConnection F M) (p : ℕ) (hp : p.Prime) (i : Fin d) (f : Ah(R)) (v : M) :
    (⇑(C.D i))^[p] (f • v) -
      ((⇑(F.lift.partialOp i))^[p] f • v + f • (⇑(C.D i))^[p] v) ∈
      Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} • (⊤ : Submodule Ah(R) M) := by
  refine QN.prime_leibniz p hp _ _ _ (sec9g_D_base F C i h) (fun a x => ?_) f v
  refine ⟨(F.lift.t i * F.lift.partialOp i a) • C.D i x, ?_⟩
  have hs := sub_eq_iff_eq_add'.mp (F.lift.partial_difference i a).symm
  rw [C.leibniz, hs, add_smul, mul_assoc, ← mul_smul, add_assoc]

/-- In the scalar case the iterate is a derivation into the special
fibre. Its values on the coordinates vanish since `p ≥ 2`. -/
private theorem sec9g_partial_prime (F : ZFrame d R) (p : ℕ) (hp : p.Prime) (i : Fin d)
    (f : Ah(R)) : (⇑(F.lift.partialOp i))^[p] f ∈
      Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} := by
  let J := Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}
  let ρ := Ideal.Quotient.mk J
  let δ := F.lift.partialOp i
  let E : Ah(R) →+ Ah(R) ⧸ J := AddMonoidHom.mk' (fun a => ρ ((⇑δ)^[p] a))
    (fun a b => by rw [iterate_map_add, map_add])
  have h1 : δ 1 = 0 := by simpa only [map_one] using sec9g_partial_base F i 1
  have hz (a : Ah(R)) (ha : δ (δ a) = 0) : E a = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hp.two_le
    change ρ ((⇑δ)^[p] a) = 0
    rw [hn, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
      ha, iterate_map_zero, map_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp (sec9g_tangent_zero F.lift ρ
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    E (hz 1 (by rw [h1, map_zero])) ?_ ?_ ?_ f)
  · intro a b
    have hm := sec9g_prime_rule F (QConnection.unit F) p hp i a b
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hm
    have he : ρ ((⇑δ)^[p] (a * b)) = ρ ((⇑δ)^[p] a * b + a * (⇑δ)^[p] b) :=
      Ideal.Quotient.eq.mpr hm
    rw [map_add, map_mul, map_mul, add_comm, mul_comm _ (ρ b)] at he
    exact he
  · apply hz
    rw [show δ (algebraMap S Ah(R) h) = 0 from sec9g_partial_base F i h, map_zero]
  · intro j
    apply hz
    have ht : δ (F.lift.t j) = if j = i then 1 else 0 := by
      apply F.lift.ht_regular i
      beta_reduce
      rw [show δ = F.lift.partialOp i from rfl, F.lift.partial_difference, F.lift.shift_t]
      split
      · subst j
        have hh : algebraMap S Ah(R) h = algebraMap S Ah(R) Polynomial.X - 1 :=
          ((algebraMap S Ah(R)).map_sub Polynomial.X 1).trans (by rw [map_one])
        rw [hh, sub_mul, one_mul, mul_one]
      · rw [sub_self, mul_zero]
    rw [ht, apply_ite δ, h1, map_zero, ite_self]

end Sec9gPrime

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. Modulo `𝔟 = (p, h)` the operator `D̄ᵢ^p` is
`R/p`-linear: its scalar derivation is `∂ᵢ^p`, a derivation in characteristic `p`
vanishing on the polynomial variables and hence on their étale algebra. -/
theorem frobenius_linear (F : ZFrame d R) {M : Type} [AddCommGroup M] [Module Ah(R) M]
    (C : QConnection F M) (p : ℕ) (_ : p.Prime) (i : Fin d) (f : Ah(R)) (v : M) :
    (⇑(C.D i))^[p] (f • v) - f • (⇑(C.D i))^[p] v ∈
      (Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}) • (⊤ : Submodule Ah(R) M) := by
  rename_i hp
  have h1 := sec9g_prime_rule F C p hp i f v
  have h2 := Submodule.add_mem _ h1
    (Submodule.smul_mem_smul (sec9g_partial_prime F p hp i f) (Submodule.mem_top (x := v)))
  rwa [add_comm ((⇑(F.lift.partialOp i))^[p] f • v), ← sub_sub, sub_add_cancel] at h2

section Sec9gUniform

private def sec9g_linear (F : ZFrame d R) (X : QObj F) (i : Fin d) :
    letI : Module S X.M := Module.compHom X.M (algebraMap S Ah(R))
    X.M →ₗ[S] X.M :=
  let _ : Module S X.M := Module.compHom X.M (algebraMap S Ah(R))
  { X.conn.D i with map_smul' := sec9g_D_base F X.conn i }

private theorem sec9g_map_pair (p : ℕ) :
    (Ideal.span {(p : S), h}).map (algebraMap S Ah(R)) =
      Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast]

end Sec9gUniform

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. Condition (I.3.4.1.2) on a finite generating set
gives an exponent `eᵢ`, divisible by `p`, with `Dᵢ^{eᵢ} M ⊆ 𝔟 M`; since the generators
of `𝔟` are scalars for `Dᵢ`, `Dᵢ^{a eᵢ} M ⊆ 𝔟^a M` for all `a`. -/
theorem qn_exponent (F : ZFrame d R) (X : QObj F) (p : ℕ) (_ : p.Prime) (i : Fin d) :
    ∃ e : ℕ, 0 < e ∧ p ∣ e ∧ ∀ (a : ℕ) (v : X.M), (⇑(X.conn.D i))^[a * e] v ∈
      (Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}) ^ a • (⊤ : Submodule Ah(R) X.M) := by
  rename_i hp
  let : Module S X.M := Module.compHom X.M (algebraMap S Ah(R))
  have : IsScalarTower S Ah(R) X.M := IsScalarTower.of_compHom S Ah(R) X.M
  refine QN.uniform_bound _ _ (sec9g_map_pair p) (sec9g_linear F X i) X.finite p hp.pos
    (frobenius_linear F X.conn p hp i) (fun v => ?_)
  obtain ⟨K, hK⟩ := X.qn v i p hp.one_le
  refine ⟨K, fun k hk => Submodule.smul_mono_left ?_ (hK k hk)⟩
  rw [Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)))) le_rfl

/-- Paper: Complete Lemma I.3.5.6.2, p. 110 (`lem:s2-local-qn`). The exponent estimate on the
completed module: viewing `Dᵢ` as an `S`-linear endomorphism of `X.M` (its Leibniz rule
makes it linear over `ℤ⟦h⟧`), there is `eᵢ > 0` divisible by `p` such that the induced
operator on the `(p, h)`-adic completion satisfies `Dᵢ^{a eᵢ} ⊆ (p, h)^a` for all `a`.
The paper applies the bound to every section of `M_p` over `R_p⟦h⟧`, which need not lie
in `X.M` (for `R = ℤ[x]`, `p = 2`, the completed unit has the section `1/3`); the
extension from `qn_exponent` is by `S`-linearity. -/
theorem qn_exponent_complete (F : ZFrame d R) (X : QObj F)
    (p : ℕ) (_ : p.Prime) (i : Fin d) :
    let I : Ideal S := Ideal.span {(p : S), h}
    letI : Module S X.M := Module.compHom X.M (algebraMap S Ah(R))
    ∃ D : X.M →ₗ[S] X.M, (∀ v, D v = X.conn.D i v) ∧
      ∃ e : ℕ, 0 < e ∧ p ∣ e ∧
        ∀ (a : ℕ) (v : AdicCompletion I X.M),
          (⇑(AdicCompletion.map I D))^[a * e] v ∈
            I ^ a • (⊤ : Submodule S (AdicCompletion I X.M)) := by
  rename_i hp
  intro I
  let : Module S X.M := Module.compHom X.M (algebraMap S Ah(R))
  have : IsScalarTower S Ah(R) X.M := IsScalarTower.of_compHom S Ah(R) X.M
  obtain ⟨e, he, hd, hb⟩ := qn_exponent F X p hp i
  refine ⟨sec9g_linear F X i, fun _ => rfl, e, he, hd, fun a => ?_⟩
  exact QN.completion_bound I I.fg_of_isNoetherianRing _ (sec9g_map_pair p)
    (sec9g_linear F X i) a (a * e) (hb a)

section Sec9gHelpersE

/-- `[p]_q ≡ p` modulo `h`. -/
private theorem sec9g_qInt_eq (p : ℕ) : ∃ c : S, qInt p = (p : S) + h * c := by
  have hd : (Polynomial.X - Polynomial.C (1 : ℤ)) ∣ qInt p - (p : S) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, qInt_eq_sum]
    simp
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, sub_eq_iff_eq_add'.mp ?_⟩
  rw [hc, h, map_one]

/-- `[p]_q ≡ h^{p-1}` modulo `p`. -/
private theorem sec9g_h_pow_eq (p : ℕ) (hp : p.Prime) :
    ∃ c : S, h ^ (p - 1) = qInt p + (p : S) * c := by
  have : Fact p.Prime := ⟨hp⟩
  have key : Polynomial.map (Int.castRingHom (ZMod p)) (h ^ (p - 1) - qInt p) = 0 := by
    have hX : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
      have h1 := Polynomial.X_sub_C_ne_zero (1 : ZMod p)
      rwa [map_one] at h1
    apply mul_left_cancel₀ hX
    rw [mul_zero, Polynomial.map_sub, Polynomial.map_pow, qInt_eq_sum, Polynomial.map_sum]
    simp only [h, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow]
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp.one_le,
      mul_comm (Polynomial.X - 1 : Polynomial (ZMod p)), geom_sum_mul, sub_pow_char, one_pow,
      sub_self]
  have hdvd : Polynomial.C (p : ℤ) ∣ h ^ (p - 1) - qInt p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    have h1 : (Polynomial.map (Int.castRingHom (ZMod p)) (h ^ (p - 1) - qInt p)).coeff n = 0 := by
      rw [key]; simp
    rw [Polynomial.coeff_map, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, sub_eq_iff_eq_add'.mp ?_⟩
  rw [hc, map_natCast]

/-- If `x ∈ J` and `yⁿ ∈ J` then `(x, y)ⁿ ⊆ J`. -/
private theorem sec9g_pair_pow_le {A : Type*} [CommRing A] (J : Ideal A) (x y : A) (n : ℕ)
    (hx : x ∈ J) (hy : y ^ n ∈ J) : Ideal.span {x, y} ^ n ≤ J := by
  have h1 : (Ideal.span {x, y} ^ n).map (Ideal.Quotient.mk J) = ⊥ := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_pair, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      Ideal.span_insert_zero, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_bot.mpr (by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  have h2 := (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk J)).mp h1
  rwa [Ideal.mk_ker] at h2

end Sec9gHelpersE

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. The ideals `(p, [p]_q)` and `(p, h)` of `A`
define the same topology: `[p]_q ≡ h^{p-1}` modulo `p`. -/
theorem qInt_topology (p : ℕ) (_ : p.Prime) :
    Ideal.span {(p : Ah(R)), algebraMap S Ah(R) (qInt p)} ≤ Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ∧
      Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h} ^ (p - 1) ≤
        Ideal.span {(p : Ah(R)), algebraMap S Ah(R) (qInt p)} := by
  rename_i hp
  constructor
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain ⟨c, hc⟩ := sec9g_qInt_eq p
      rw [SetLike.mem_coe, hc, RingHom.map_add, RingHom.map_mul, map_natCast]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · obtain ⟨c, hc⟩ := sec9g_h_pow_eq p hp
    have hpJ : (p : Ah(R)) ∈ Ideal.span {(p : Ah(R)), algebraMap S Ah(R) (qInt p)} :=
      Ideal.subset_span (Set.mem_insert _ _)
    refine sec9g_pair_pow_le _ _ _ (p - 1) hpJ ?_
    rw [← RingHom.map_pow, hc, RingHom.map_add, RingHom.map_mul, map_natCast]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      (Ideal.mul_mem_right _ _ hpJ)

-- TODO(later): Lemma 9.4.3 (p. 29) itself: the finite projective `q`-crystal on the
-- `p`-complete `q`-crystalline site of `R_p` over `(ℤ_p⟦h⟧, (h))` attached to an object
-- of `𝒬_x(R)` (via the Taylor coaction `v ↦ ∑ D^ν(v) ⊗ Γ_ν` and Chatzistamatiou's
-- Theorem 1.3.3 / Propositions 1.3.4, 2.1.4), and finiteness / quasi-nilpotence of its
-- evaluation in a second frame. Needs the `q`-crystalline site and double `q`-PD
-- envelopes.

end Masullo.ADII.Scholze
