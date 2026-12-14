module

public import Masullo.ArithmeticDeformations.II.Sec9f
import Masullo.ArithmeticDeformations.II.Sec9g_Imports

/-! ADII v1, §9.4, pp. 28–29 (TeX lines 1963–2109). The finite logarithm (Lemma 9.4.2)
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

/-- Paper: Lemma 9.4.2, p. 28. The canonical map `A → A_m[1/(m+1)!]`. -/
@[expose] def precMap (R : Type) [CommRing R] (m : ℕ) : Ah(R) →+* Bm(R, m) :=
  (algebraMap Am(R, m) Bm(R, m)).comp (Ideal.Quotient.mk _)

/-- Paper: Lemma 9.4.2, p. 28. The class of `h` in the precision ring. -/
@[expose] def precH (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) :=
  precMap R m (algebraMap S Ah(R) h)

/-- Paper: Lemma 9.4.2, p. 28. The rational number `1/k`, for `k ∣ (m+1)!`, in the
precision ring: `((m+1)!/k) · (m+1)!⁻¹`. -/
@[expose] def precInv (R : Type) [CommRing R] (m k : ℕ) : Bm(R, m) :=
  ((((m + 1).factorial / k : ℕ)) : Bm(R, m)) *
    IsLocalization.Away.invSelf ((((m + 1).factorial : ℕ)) : Am(R, m))

/-- Paper: Lemma 9.4.2, p. 28. For `0 < k` dividing `(m+1)!`, `precInv m k` is the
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

/-- Paper: Lemma 9.4.2, p. 28. The truncated series `λ/h`, where
`λ = log(1+h) = ∑_{k ≥ 1} (-1)^{k-1} h^k / k`; the terms of degree `≥ m` vanish. -/
@[expose] def lamDivH (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) :=
  ∑ k ∈ Finset.range m, (-1 : Bm(R, m)) ^ k * precH R m ^ k * precInv R m (k + 1)

/-- Paper: Lemma 9.4.2, p. 28. `λ = log(1+h)` at precision `h^m`. -/
@[expose] def lam (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) := precH R m * lamDivH R m

/-- Paper: Lemma 9.4.2, p. 28. `λ/h = 1 - h/2 + ⋯` is a unit, so `h/λ` makes sense. -/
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

/-- Paper: Lemma 9.4.2, p. 28. `h/λ`, the inverse of the unit `λ/h`. -/
@[expose] def hDivLam (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) := Ring.inverse (lamDivH R m)

/-- Paper: Lemma 9.4.2, p. 28. The dilation `γᵢ` induces a ring endomorphism of the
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

/-- Paper: Lemma 9.4.2, p. 28. The dilation `γᵢ` at precision `h^m`. -/
def precShift (F : ZFrame d R) (m : ℕ) (i : Fin d) : Bm(R, m) →+* Bm(R, m) :=
  (exists_precShift F m i).exists.choose

/-- Paper: Lemma 9.4.2, p. 28. Characterizing lemma of `precShift`. -/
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

/-- Paper: Lemma 9.4.2, p. 28. The Jackson derivative `∂_{q,i}` induces a unique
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

/-- Paper: Lemma 9.4.2, p. 28. The Jackson derivative `∂_{q,i}` at precision `h^m`. -/
def precJackson (F : ZFrame d R) (m : ℕ) (i : Fin d) : Bm(R, m) →+ Bm(R, m) :=
  (exists_precJackson F m i).exists.choose

/-- Paper: Lemma 9.4.2, p. 28. Characterizing lemma of `precJackson`. -/
theorem precJackson_precMap (F : ZFrame d R) (m : ℕ) (i : Fin d) (a : Ah(R)) :
    precJackson F m i (precMap R m a) = precMap R m (F.lift.partialOp i a) := by
  have h1 := (exists_precJackson F m i).exists.choose_spec a 0
  rwa [pow_zero, mul_one, mul_one] at h1

/-- Paper: Lemma 9.4.2, p. 28. The ordinary partial derivative `∂ᵢ` in the frame:
the unique derivation of the precision ring killing `h` with `∂ᵢ xⱼ = δᵢⱼ`. -/
theorem exists_precPartial (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    ∃! δ : Derivation ℤ Bm(R, m) Bm(R, m), δ (precH R m) = 0 ∧
      ∀ j, δ (precMap R m (F.lift.t j)) = if j = i then 1 else 0 := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. The ordinary partial derivative `∂ᵢ` at precision `h^m`. -/
def precPartial (F : ZFrame d R) (m : ℕ) (i : Fin d) : Derivation ℤ Bm(R, m) Bm(R, m) :=
  (exists_precPartial F m i).exists.choose

/-- Paper: Lemma 9.4.2, p. 28. Characterizing lemma of `precPartial`. -/
theorem precPartial_spec (F : ZFrame d R) (m : ℕ) (i : Fin d) :
    precPartial F m i (precH R m) = 0 ∧
      ∀ j, precPartial F m i (precMap R m (F.lift.t j)) = if j = i then 1 else 0 :=
  (exists_precPartial F m i).exists.choose_spec

/-! ### Connections at finite precision -/

/-- Paper: Lemma 9.4.2, p. 28. A `q`-connection over the precision ring: commuting
additive operators with `Dᵢ(fv) = ∂_{q,i}(f)v + γᵢ(f)Dᵢ(v)`. -/
structure PrecQConnection (F : ZFrame d R) (m : ℕ) (M : Type) [AddCommGroup M] [Module Bm(R, m) M] where
  /-- The operators `Dᵢ`. -/
  D : Fin d → M →+ M
  /-- The operators commute. -/
  comm : ∀ i j (v : M), D i (D j v) = D j (D i v)
  /-- The twisted Leibniz rule. -/
  leibniz : ∀ i (f : Bm(R, m)) (v : M), D i (f • v) = precJackson F m i f • v + precShift F m i f • D i v

/-- Paper: Lemma 9.4.2, p. 28. An ordinary integrable connection over the precision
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

/-- Paper: Lemma 9.4.2, p. 28. The iterates `T^j` of an additive operator. -/
@[expose] def iterHom (T : M →+ M) : ℕ → (M →+ M)
  | 0 => AddMonoidHom.id M
  | j + 1 => T.comp (iterHom T j)

/-- Paper: Lemma 9.4.2, (9.4.2), p. 28. The finite logarithm
`∇ᵢ = (h/λ) ∑_{j=1}^{m} (-1)^{j-1} h^{j-1}/j · Dᵢ(xᵢDᵢ)^{j-1}`
(indexed here by `j - 1 ∈ [0, m)`). -/
@[expose] def logOp (F : ZFrame d R) (m : ℕ) [Module Bm(R, m) M] (i : Fin d) (D : M →+ M) : M →+ M :=
  hDivLam R m • ∑ j ∈ Finset.range m,
    ((-1 : Bm(R, m)) ^ j * precH R m ^ j * precInv R m (j + 1)) •
      D.comp (iterHom ((DistribSMul.toAddMonoidHom M (precMap R m (F.lift.t i))).comp D) j)

/-- Paper: Lemma 9.4.2, (9.4.3), p. 28. The finite exponential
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

/-- Paper: proof of Lemma 9.4.2, p. 28. On functions `log γᵢ = λ xᵢ ∂ᵢ`:
`∑_{j=1}^{m} (-1)^{j-1}(γᵢ - 1)^j / j = λ xᵢ ∂ᵢ` on the precision ring. -/
theorem precShift_log (F : ZFrame d R) (m : ℕ) (i : Fin d) (f : Bm(R, m)) :
    ∑ j ∈ Finset.range m, (-1 : Bm(R, m)) ^ j * precInv R m (j + 1) *
        (fun g : Bm(R, m) => precShift F m i g - g)^[j + 1] f =
      lam R m * precMap R m (F.lift.t i) * precPartial F m i f := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. The finite logarithm of a `q`-connection is an ordinary
integrable connection. -/
theorem logOp_connection (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (C : PrecQConnection F m M) :
    ∃ N : PrecConnection F m M, ∀ i, N.N i = logOp F m i (C.D i) := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. The finite exponential of an ordinary integrable
connection is a `q`-connection. -/
theorem expOp_qConnection (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (N : PrecConnection F m M) :
    ∃ C : PrecQConnection F m M, ∀ i, C.D i = expOp F m i (N.N i) := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. Exponential after logarithm recovers the `q`-connection. -/
theorem expOp_logOp (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (C : PrecQConnection F m M) (i : Fin d) :
    expOp F m i (logOp F m i (C.D i)) = C.D i := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. Logarithm after exponential recovers the connection. -/
theorem logOp_expOp (F : ZFrame d R) (m : ℕ) {M : Type} [AddCommGroup M] [Module Bm(R, m) M]
    (N : PrecConnection F m M) (i : Fin d) :
    logOp F m i (expOp F m i (N.N i)) = N.N i := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. On the unit object the logarithm of the Jackson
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

/-- Paper: Lemma 9.4.2, p. 28 ("It preserves horizontal maps"). A `B_m`-linear map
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

/-- Paper: proof of Lemma 9.4.2, p. 28. The tensor product of `q`-connections at
finite precision: the formula `Dᵢ(v ⊗ w) = Dᵢv ⊗ w + v ⊗ Dᵢw + h xᵢ Dᵢv ⊗ Dᵢw` is
balanced by the twisted Leibniz rule and defines a unique `q`-connection on `M ⊗ N`. -/
theorem exists_precTensor (F : ZFrame d R) (m : ℕ) {M N : Type} [AddCommGroup M]
    [Module Bm(R, m) M] [AddCommGroup N] [Module Bm(R, m) N] (CM : PrecQConnection F m M)
    (CN : PrecQConnection F m N) :
    ∃! C : PrecQConnection F m (M ⊗[Bm(R, m)] N), ∀ i (v : M) (w : N),
      C.D i (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
        (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w) := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. Monoidality: if `T` is the tensor `q`-operator on
`M ⊗ N` (`exists_precTensor`), `Dᵢ(v ⊗ w) = Dᵢv ⊗ w + v ⊗ Dᵢw + h xᵢ Dᵢv ⊗ Dᵢw`, its logarithm is the ordinary
tensor connection of the two logarithms. -/
theorem logOp_tensor (F : ZFrame d R) (m : ℕ) {M N : Type} [AddCommGroup M] [Module Bm(R, m) M]
    [AddCommGroup N] [Module Bm(R, m) N] (CM : PrecQConnection F m M) (CN : PrecQConnection F m N)
    (i : Fin d) (T : M ⊗[Bm(R, m)] N →+ M ⊗[Bm(R, m)] N)
    (_ : ∀ v w, T (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
      (precH R m * precMap R m (F.lift.t i)) • (CM.D i v ⊗ₜ CN.D i w)) (v : M) (w : N) :
    logOp F m i T (v ⊗ₜ w) = logOp F m i (CM.D i) v ⊗ₜ w + v ⊗ₜ logOp F m i (CN.D i) w := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28. Non-vacuity witness: the precision ring carries the
unit `q`-connection `Dᵢ = ∂_{q,i}` and the unit connection `∇ᵢ = ∂ᵢ`, and for the
polynomial frame of `ℤ[x]` at precision `h²` the ring is nonzero and `∂_q x = 1`. -/
theorem precQConnection_witness (F : ZFrame d R) (m : ℕ) :
    Nonempty (PrecQConnection F m Bm(R, m)) ∧ Nonempty (PrecConnection F m Bm(R, m)) ∧
      Nontrivial Bm(MvPolynomial (Fin 1) ℤ, 2) ∧
      precJackson (ZFrame.polynomial 1) 2 0 (precMap _ 2 ((ZFrame.polynomial 1).lift.t 0)) = 1 := by
  sorry

/-- Paper: Lemma 9.4.2, p. 28 (`eq:s2-log`, `eq:s2-exp`). Joint witness for the pair of
unit operators on the line at precision `h²`: the unit `q`-connection `D₀ = ∂_q` and the
unit connection `∇₀ = ∂` are exchanged by the finite logarithm and exponential, both send
`x` to `1`, and they differ on `x²` (`(2+h)x` versus `2x`). -/
theorem prec_operator_witness [Nontrivial R] (F : ZFrame 1 R) :
    let x := precMap R 2 (F.lift.t 0)
    ∃ (C : PrecQConnection F 2 Bm(R, 2)) (N : PrecConnection F 2 Bm(R, 2)),
      C.D 0 = precJackson F 2 0 ∧ N.N 0 = (precPartial F 2 0).toLinearMap.toAddMonoidHom ∧
      N.N 0 = logOp F 2 0 (C.D 0) ∧ C.D 0 = expOp F 2 0 (N.N 0) ∧
      C.D 0 x = 1 ∧ N.N 0 x = 1 ∧ C.D 0 (x^2) ≠ N.N 0 (x^2) := by sorry

/-! ### Lemma 9.4.3: the operator estimates at a prime -/

/-- Paper: proof of Lemma 9.4.3, p. 29. Modulo `𝔟 = (p, h)` the operator `D̄ᵢ^p` is
`R/p`-linear: its scalar derivation is `∂ᵢ^p`, a derivation in characteristic `p`
vanishing on the polynomial variables and hence on their étale algebra. -/
theorem frobenius_linear (F : ZFrame d R) {M : Type} [AddCommGroup M] [Module Ah(R) M]
    (C : QConnection F M) (p : ℕ) (_ : p.Prime) (i : Fin d) (f : Ah(R)) (v : M) :
    (⇑(C.D i))^[p] (f • v) - f • (⇑(C.D i))^[p] v ∈
      (Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}) • (⊤ : Submodule Ah(R) M) := by
  sorry

/-- Paper: proof of Lemma 9.4.3, p. 29. Condition (9.4.1) on a finite generating set
gives an exponent `eᵢ`, divisible by `p`, with `Dᵢ^{eᵢ} M ⊆ 𝔟 M`; since the generators
of `𝔟` are scalars for `Dᵢ`, `Dᵢ^{a eᵢ} M ⊆ 𝔟^a M` for all `a`. -/
theorem qn_exponent (F : ZFrame d R) (X : QObj F) (p : ℕ) (_ : p.Prime) (i : Fin d) :
    ∃ e : ℕ, 0 < e ∧ p ∣ e ∧ ∀ (a : ℕ) (v : X.M), (⇑(X.conn.D i))^[a * e] v ∈
      (Ideal.span {(p : Ah(R)), algebraMap S Ah(R) h}) ^ a • (⊤ : Submodule Ah(R) X.M) := by
  sorry

/-- Paper: Lemma 9.4.3, p. 29 (`lem:s2-local-qn`). The exponent estimate on the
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
            I ^ a • (⊤ : Submodule S (AdicCompletion I X.M)) := by sorry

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

/-- Paper: proof of Lemma 9.4.3, p. 29. The ideals `(p, [p]_q)` and `(p, h)` of `A`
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
