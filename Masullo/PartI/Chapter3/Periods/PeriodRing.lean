module

public import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Valued.NormedValued
import Masullo.PartI.Chapter3.Periods.PeriodRing_Imports
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Perfection

/-! Complete, Part I, Chapter 3.

ADII v1, §9.2, p. 24. The period ring of Theorem 9.2.1 (Conjecture 4.3):
`A_inf = W(𝒪^♭)`, the compatible system `ε`, `μ = [ε] - 1`, `ξ = μ/φ⁻¹(μ)`, the
coefficient map `Ŝ → A_inf`, `q ↦ [ε]`, and the coefficient-change identities used in
the proof. The headline equivalence `K(A) ⊗̂ A_inf ≃ AΩ_{A_𝒪}` is not stated here:
it needs the Bhatt–Morrow–Scholze complex `AΩ`, which has no Lean model yet
(see `.agent/REPORT.md`). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open scoped NormedField Valued
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The valuation ring `𝒪 = {x : ‖x‖ ≤ 1}` of a
nonarchimedean normed field, for the valuation induced by the norm. Fixing this
valuation here avoids a second `Valued` structure on fields such as `ℂ_p`. -/
@[expose] def valuationRing (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] : Subring C :=
  𝒪[C]

local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (tilt(p, C))
local notation "φinf(" p "," C ")" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)

section S9cHelpers

/-- In a commutative ring, modulo an ideal containing the prime `p`, the `p`-th power of
a finite sum is the sum of the `p`-th powers. -/
private theorem s9c_sum_pow_sub_mem {R ι : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (J : Ideal R) (hp : (p : R) ∈ J) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact J.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (f a) (∑ i ∈ s, f i)
    rw [hr]
    have h1 : (p : R) * f a * (∑ i ∈ s, f i) * r ∈ J :=
      J.mul_mem_right _ (J.mul_mem_right _ (J.mul_mem_right _ hp))
    have h2 := J.add_mem ih h1
    convert h2 using 1
    ring

/-- If `x ∈ J` and `y ^ n ∈ J` then `(x, y) ^ n ≤ J`. -/
private theorem s9c_span_pair_pow_le {R : Type*} [CommRing R] (J : Ideal R) (x y : R) (n : ℕ)
    (hx : x ∈ J) (hy : y ^ n ∈ J) : Ideal.span {x, y} ^ n ≤ J := by
  rw [← Ideal.mk_ker (I := J), ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, Ideal.map_span,
    Set.image_pair, (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 hx, Ideal.span_insert_zero,
    Ideal.span_singleton_pow, ← map_pow, (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 hy,
    Ideal.span_singleton_eq_bot]

/-- Membership in the valuation ring is `‖x‖ ≤ 1`. -/
private theorem s9c_mem_valuationRing_iff (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] (x : C) : x ∈ valuationRing C ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]

/-- The tilt `𝒪^♭` of the valuation ring of a nonarchimedean field is a domain. -/
private theorem s9c_isDomain_tilt : IsDomain (tilt(p, C)) := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  exact PreTilt.isDomain C _ _ hv p

/-- `φ⁻¹[x] = [x^{1/p}]`. -/
private theorem s9c_frobSymm_teich (x : tilt(p, C)) :
    (φinf(p, C)).symm (WittVector.teichmuller p x) =
      WittVector.teichmuller p ((frobeniusEquiv tilt(p, C) p).symm x) := by
  rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
    WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
  simp

/-- `(φ⁻¹[ε])^p = [ε]`. -/
private theorem s9c_frobSymm_teich_pow (x : tilt(p, C)) :
    (φinf(p, C)).symm (WittVector.teichmuller p x) ^ p = WittVector.teichmuller p x := by
  rw [s9c_frobSymm_teich, ← map_pow, frobeniusEquiv_symm_pow_p]

end S9cHelpers

section S9cCompletion

variable {A B : Type*} [CommRing A] [CommRing B]

/-- In a complete ring, summing each tail gives a solution of the recurrence
`b n - t * b (n + 1) = a n`. -/
private theorem s9c_tails (t : A) [IsAdicComplete (Ideal.span {t}) A] (a : ℕ → A) :
    ∃ b : ℕ → A, ∀ n, b n - t * b (n + 1) = a n := by
  choose b hb using fun n : ℕ => IsAdicComplete.exists_smodEq_sum_range
    (Ideal.mem_span_singleton_self t) (fun i => a (n + i))
  refine ⟨b, fun n => sub_eq_iff_eq_add'.mpr ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {t})).mpr
  intro m
  have h := (hb n (m + 1)).mono
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ m)))
  rw [Finset.sum_range_succ'] at h
  refine h.symm.trans ?_
  simpa only [smul_eq_mul, Finset.mul_sum, pow_succ', mul_assoc, pow_zero, one_mul,
    Nat.add_zero, Nat.add_right_comm n 1, Nat.add_assoc] using
    ((hb (n + 1) m).smul t).add (SModEq.refl (a n))

/-- Lift the recurrence through a principal quotient by complete Nakayama on the
module of sequences. This uses `s`-adic completeness of `A` and `π t`-adic completeness of `B`. -/
private theorem s9c_lift_tails (s t : A) [IsAdicComplete (Ideal.span {s}) A]
    (π : A →+* B) (hsurj : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {s})
    [IsAdicComplete (Ideal.span {π t}) B] (a : ℕ → A) :
    ∃ b : ℕ → A, ∀ n, b n - t * b (n + 1) = a n := by
  have : IsAdicComplete (Ideal.span {s}) (ℕ → A) := by
    rw [← IsAdicComplete.map_algebraMap_iff («S» := ℕ → A), Ideal.map_span, Set.image_singleton]
    exact IsAdicComplete.pi_span_singleton (A := fun _ : ℕ => A) (fun _ => s)
  let D : (ℕ → A) →ₗ[A] (ℕ → A) :=
    LinearMap.id - t • LinearMap.pi (fun n => LinearMap.proj (n + 1))
  suffices h : Function.Surjective D by
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, congrFun hb⟩
  apply surjective_of_mkQ_comp_surjective (I := Ideal.span {s})
  intro y
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨v, hv⟩ := s9c_tails (π t) (π ∘ u)
  choose b hb using fun n => hsurj (v n)
  refine ⟨b, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [← pow_one (Ideal.span {s}), TauCeti.mem_span_singleton_pow_smul_top_iff, pow_one]
  intro n
  rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  change π (b n - t * b (n + 1) - u n) = 0
  rw [map_sub, map_sub, map_mul, hb, hb, hv, Function.comp_apply, sub_self]

/-- For a Cauchy sequence `f`, write each difference as `t^n * a n`. Solving the
recurrence for `a` makes `f n + t^n * b n` constant, giving the desired limit. -/
private theorem s9c_precomplete (t : A)
    (ht : ∀ a : ℕ → A, ∃ b : ℕ → A, ∀ n, b n - t * b (n + 1) = a n) :
    IsPrecomplete (Ideal.span {t}) A := by
  refine ⟨fun f hf => ?_⟩
  choose a ha using fun n =>
    (TauCeti.sModEq_span_singleton_pow_iff t _ _ n).mp (hf (Nat.le_succ n)).symm
  obtain ⟨b, hb⟩ := ht a
  have he (n : ℕ) : f n + t ^ n * b n = f 0 + b 0 := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      rw [← ih, pow_succ, mul_assoc, sub_eq_iff_eq_add.mp (ha n), ← hb, mul_sub]
      abel
  refine ⟨f 0 + b 0, fun n => ?_⟩
  rw [← he n, TauCeti.sModEq_span_singleton_pow_iff, sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- If `t` reduces to a nonzero element of a separated domain modulo `s`, an element
divisible by all powers of `t` can be divided by `s` without losing that property. -/
private theorem s9c_separated [IsDomain A] [IsDomain B] (s t : A) (hs : s ≠ 0)
    [IsHausdorff (Ideal.span {s}) A] (π : A →+* B) (hker : RingHom.ker π = Ideal.span {s})
    (ht : π t ≠ 0) [IsHausdorff (Ideal.span {π t}) B] : IsHausdorff (Ideal.span {t}) A := by
  have key (x : A) (hx : ∀ n : ℕ, t ^ n ∣ x) : ∃ y, x = s * y ∧ ∀ n : ℕ, t ^ n ∣ y := by
    have hsx : s ∣ x := by
      rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
      exact IsHausdorff.eq_zero_of_forall_pow_dvd (π t) fun n => by
        rw [← map_pow]
        exact map_dvd π (hx n)
    obtain ⟨y, rfl⟩ := hsx
    refine ⟨y, rfl, fun n => ?_⟩
    obtain ⟨z, hz⟩ := hx n
    have hsz : s ∣ z := by
      rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
      have h0 : π (s * y) = 0 := by
        rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      rw [hz, map_mul, map_pow] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ht)
    obtain ⟨w, rfl⟩ := hsz
    exact ⟨w, mul_left_cancel₀ hs (hz.trans (mul_left_comm _ _ _))⟩
  refine ⟨fun x hx => IsHausdorff.eq_zero_of_forall_pow_dvd s fun n => ?_⟩
  simp only [TauCeti.sModEq_span_singleton_pow_iff, sub_zero] at hx
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨y, rfl, hy⟩ := key x hx
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y hy)

/-- Extend polynomial evaluation across the `(q - 1)`-adic completion. -/
private theorem s9c_extend (u : A) [IsAdicComplete (Ideal.span {u - 1}) A] :
    ∃! f : Sh →+* A, f (algebraMap S Sh Polynomial.X) = u ∧
      ∀ n : ℕ, Ideal.map f (Ideal.span {algebraMap S Sh h} ^ n) ≤ Ideal.span {u - 1} ^ n := by
  let e := (Polynomial.aeval u : S →ₐ[ℤ] A).toRingHom
  have eX : e Polynomial.X = u := Polynomial.aeval_X _
  have he : (Ideal.span {h}).map e ≤ Ideal.span {u - 1} := by
    rw [Ideal.map_span, Set.image_singleton, h, map_sub, map_one, eX]
  let f := AdicCompletion.liftOfComplete e he
  have hf (a : S) : f (algebraMap S Sh a) = e a :=
    AdicCompletion.liftOfComplete_algebraMap e he a
  refine ⟨f, ⟨(hf _).trans eX, fun n => ?_⟩, fun g hg => ?_⟩
  · rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, hf, h, map_sub, eX, map_one]
  · apply AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton h) e he
    · rw [Ideal.map_span, Set.image_singleton, ← Ideal.map_le_iff_le_comap]
      have h1 := hg.2 1
      rw [pow_one, pow_one] at h1
      exact h1
    · exact Polynomial.ringHom_ext' (Subsingleton.elim _ _) (hg.1.trans eX.symm)

end S9cCompletion

section S9cKernel

/-- If `f(s)` is regular, generation of `ker f` can be checked modulo `s` by
complete Nakayama. To divide the error by `s` inside the kernel, cancel `f(s)`. -/
private theorem s9c_ker_of_dvd_mod {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [IsDomain D] (s : A) [IsAdicComplete (Ideal.span {s}) A] (π : A →+* B)
    (hsurj : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {s})
    (f : A →+* D) (hs : f s ≠ 0) (c : A) (hc : f c = 0)
    (hdvd : ∀ x, f x = 0 → π c ∣ π x) : RingHom.ker f = Ideal.span {c} := by
  let K := RingHom.ker f
  let L := LinearMap.toSpanSingleton A K ⟨c, RingHom.mem_ker.mpr hc⟩
  suffices h : Function.Surjective L by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr hc))
    obtain ⟨a, ha⟩ := h ⟨x, hx⟩
    exact Ideal.mem_span_singleton'.mpr ⟨a, congrArg Subtype.val ha⟩
  apply surjective_of_mkQ_comp_surjective (I := Ideal.span {s})
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  have hx := RingHom.mem_ker.mp x.property
  obtain ⟨b, hb⟩ := hdvd x hx
  obtain ⟨a, rfl⟩ := hsurj b
  have herr : s ∣ a * c - x.val := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, map_mul,
      hb, mul_comm, sub_self]
  obtain ⟨z, hz⟩ := herr
  have hzK : z ∈ K := by
    have h := congrArg f hz
    rw [map_sub, map_mul, hc, hx, mul_zero, sub_zero, map_mul] at h
    exact RingHom.mem_ker.mpr ((mul_eq_zero.mp h.symm).resolve_left hs)
  refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨⟨z, hzK⟩, Submodule.mem_top, Subtype.ext hz.symm⟩

/-- For a nonzero sharp in an integrally closed domain, divisibility of sharps
lifts to the tilt. Divide their compatible roots and reduce the quotients modulo `p`. -/
private theorem s9c_tilt_dvd {O : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
    {x y : PreTilt O p} (hx : x.untilt ≠ 0) (h : x.untilt ∣ y.untilt) : x ∣ y := by
  let r (z : PreTilt O p) (n : ℕ) :=
    PreTilt.untilt ((frobeniusEquiv (PreTilt O p) p).symm^[n] z)
  have hpow (z : PreTilt O p) (n : ℕ) : r z n ^ p ^ n = z.untilt :=
    PreTilt.untilt_iterate_frobeniusEquiv_symm_pow z n
  have hstep (z : PreTilt O p) (n : ℕ) : r z (n + 1) ^ p = r z n := by
    dsimp only [r]
    rw [Function.iterate_succ_apply', ← map_pow, frobeniusEquiv_symm_pow_p]
  have hd (n : ℕ) : r x n ∣ r y n := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero),
      hpow, hpow]
    exact h
  choose q hq using hd
  have hq' (n : ℕ) : q (n + 1) ^ p = q n := by
    have hn : r x n ≠ 0 := by
      intro h0
      apply hx
      rw [← hpow x n, h0, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
    apply mul_left_cancel₀ hn
    rw [← hq, ← hstep x n, ← mul_pow, ← hq, hstep]
  let w : PreTilt O p := (⟨fun n => Ideal.Quotient.mk _ (q n), fun n => by
    rw [← map_pow, hq']⟩ : Perfection (ModP O p) p)
  have red (z : PreTilt O p) (n : ℕ) :
      Ideal.Quotient.mk (Ideal.span {(p : O)}) (r z n) = PreTilt.coeff n z := by
    dsimp only [r]
    rw [PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]
  refine ⟨w, PreTilt.ext fun n => ?_⟩
  rw [map_mul, ← red y, ← red x, hq, map_mul]
  rfl

/-- After reduction to `𝒪/p` and one Frobenius, a Witt vector in the kernel
whose image is `p` has zeroth coordinate with sharp dividing `p`. Indeed, writing
`c = [c₀] + p y`, the next Witt coordinate gives `θ(y)^(p²) = 1` modulo `p`. -/
private theorem s9c_sharp_dvd_p {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (c : WittVector p (PreTilt O p)) (hc : WittVector.fontaineTheta O p c = 0)
    (hp : WittVector.map ((frobenius (ModP O p) p).comp (PreTilt.coeff 0)) c = p) :
    (c.coeff 0).untilt ∣ (p : O) := by
  let F := (frobenius (ModP O p) p).comp (PreTilt.coeff (O := O) (p := p) 0)
  have h0 : F (c.coeff 0) = 0 := by
    rw [RingHom.comp_apply, ← WittVector.mk_fontaineTheta, hc, map_zero, map_zero]
  have hd : (p : WittVector p (PreTilt O p)) ∣ c - WittVector.teichmuller p (c.coeff 0) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨y, hy⟩ := hd
  rw [mul_comm] at hy
  have hF : WittVector.map F y * (p : WittVector p (ModP O p)) = p := by
    have h := congrArg (WittVector.map F) hy
    rw [map_sub, WittVector.map_teichmuller, h0, WittVector.teichmuller_zero, sub_zero,
      map_mul, map_natCast] at h
    exact h.symm.trans hp
  have hu : IsUnit (WittVector.fontaineTheta O p y) := by
    have hpow := congrArg (fun w : WittVector p (ModP O p) => w.coeff 1) hF
    rw [WittVector.mul_charP_coeff_succ, WittVector.coeff_p_one, WittVector.map_coeff,
      RingHom.comp_apply, frobenius_def, ← WittVector.mk_fontaineTheta, ← pow_mul] at hpow
    exact (isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson
      (Ideal.span {(p : O)}))).map_nonunit _
      (IsUnit.of_pow_eq_one hpow (mul_ne_zero (Fact.out : p.Prime).ne_zero
        (Fact.out : p.Prime).ne_zero))
  have hθ := congrArg (WittVector.fontaineTheta O p) hy
  rw [map_sub, hc, WittVector.fontaineTheta_teichmuller, zero_sub, map_mul, map_natCast] at hθ
  rw [← neg_dvd, hθ]
  simpa only [one_mul] using mul_dvd_mul (hu.dvd (a := (1 : O))) (dvd_refl (p : O))

end S9cKernel

section PeriodRing

/- The standing data of Theorem 9.2.1: a complete algebraically closed extension
`C` of `ℚ_p` with valuation ring `𝒪 = valuationRing C`. The two instance hypotheses
on `𝒪` (p is not a unit, and `𝒪` is p-adically complete) are consequences of these
and are required by Mathlib's tilt, sharp map and Fontaine map. -/
variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. `ε ∈ 𝒪^♭` is a compatible family
`(1, ζ_p, ζ_{p²}, …)` of p-power roots of unity with `ζ_p` primitive: the sharp of
`ε` is `1` and the sharp of `ε^{1/p}` is not. The n-th entry is the sharp of
`ε^{1/pⁿ}`, so compatibility is automatic, and `ζ_p ≠ 1` with `ζ_p^p = 1` makes each
entry primitive of exact order `pⁿ`. -/
@[expose] def IsRootSystem (ε : tilt(p, C)) : Prop :=
  PreTilt.untilt ε = 1 ∧ PreTilt.untilt ((frobeniusEquiv tilt(p, C) p).symm ε) ≠ 1

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. `μ = [ε] - 1` in `A_inf`. -/
@[expose] def mu (ε : tilt(p, C)) : Ainf(p, C) :=
  WittVector.teichmuller p ε - 1

section S9cMu

/-- `φ⁻¹(μ) = φ⁻¹[ε] - 1`. -/
private theorem s9c_frobSymm_mu (ε : tilt(p, C)) :
    (φinf(p, C)).symm (mu p C ε) = (φinf(p, C)).symm (WittVector.teichmuller p ε) - 1 := by
  rw [mu, map_sub, map_one]

/-- The geometric sum `Σ_{i<p} (φ⁻¹[ε])^i` satisfies the defining identity of `ξ`. -/
private theorem s9c_geom_mul (ε : tilt(p, C)) :
    (∑ i ∈ Finset.range p, (φinf(p, C)).symm (WittVector.teichmuller p ε) ^ i) *
      (φinf(p, C)).symm (mu p C ε) = mu p C ε := by
  rw [s9c_frobSymm_mu, geom_sum_mul, s9c_frobSymm_teich_pow, mu]

/-- `φ⁻¹(μ) ≠ 0` for a root system `ε`. -/
private theorem s9c_frobSymm_mu_ne_zero (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    (φinf(p, C)).symm (mu p C ε) ≠ 0 := by
  intro h0
  rw [s9c_frobSymm_mu, s9c_frobSymm_teich, sub_eq_zero] at h0
  have h1 := congrArg (fun w : Ainf(p, C) => w.coeff 0) h0
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h1
  exact hε.2 (by rw [h1, map_one])

end S9cMu

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. `φ⁻¹(μ)` divides `μ` in `A_inf`, with a unique
quotient since `A_inf` is a domain and `φ⁻¹(μ) ≠ 0`. -/
theorem exists_xi (ε : tilt(p, C)) (_ : IsRootSystem p C ε) :
    ∃! ξ : Ainf(p, C), ξ * (φinf(p, C)).symm (mu p C ε) = mu p C ε := by
  rename_i hε
  have := s9c_isDomain_tilt p C
  refine ⟨∑ i ∈ Finset.range p, (φinf(p, C)).symm (WittVector.teichmuller p ε) ^ i,
    s9c_geom_mul p C ε, fun y hy => ?_⟩
  exact mul_right_cancel₀ (s9c_frobSymm_mu_ne_zero p C ε hε) (hy.trans (s9c_geom_mul p C ε).symm)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. `ξ = μ/φ⁻¹(μ)`. -/
def xi (ε : tilt(p, C)) (hε : IsRootSystem p C ε) : Ainf(p, C) :=
  (exists_xi p C ε hε).exists.choose

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The defining identity `ξ φ⁻¹(μ) = μ`. -/
theorem xi_spec (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    xi p C ε hε * (φinf(p, C)).symm (mu p C ε) = mu p C ε :=
  (exists_xi p C ε hε).exists.choose_spec

section S9cXi

/-- `ξ` is the geometric sum `Σ_{i<p} (φ⁻¹[ε])^i`. -/
private theorem s9c_xi_eq (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    xi p C ε hε =
      ∑ i ∈ Finset.range p, (φinf(p, C)).symm (WittVector.teichmuller p ε) ^ i :=
  (exists_xi p C ε hε).unique (xi_spec p C ε hε) (s9c_geom_mul p C ε)

end S9cXi

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The coefficient map `q ↦ [ε]` from Ŝ to `A_inf`.
It sends `h = q - 1` to `μ`; it exists because `A_inf` is μ-adically complete, and it
is unique among maps carrying `hⁿŜ` into `μⁿA_inf`. -/
theorem exists_periodBase (ε : tilt(p, C)) (_ : IsRootSystem p C ε) :
    ∃! f : Sh →+* Ainf(p, C), f (algebraMap S Sh Polynomial.X) = WittVector.teichmuller p ε ∧
      ∀ n : ℕ, Ideal.map f (Ideal.span {algebraMap S Sh h} ^ n) ≤ Ideal.span {mu p C ε} ^ n := by
  rename_i hε
  have := s9c_isDomain_tilt p C
  have hc : WittVector.constantCoeff (mu p C ε) = ε - 1 := by
    rw [mu, map_sub, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have hn : WittVector.constantCoeff (mu p C ε) ≠ 0 := by
    rw [hc, sub_ne_zero]
    intro h1
    exact hε.2 (by rw [h1, map_one, map_one])
  have : IsAdicComplete (Ideal.span {WittVector.constantCoeff (mu p C ε)}) (tilt(p, C)) := by
    rw [hc]
    apply PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1)
    rw [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      PreTilt.mk_untilt_eq_coeff_zero, map_sub, map_one, ← PreTilt.mk_untilt_eq_coeff_zero,
      hε.1, map_one, sub_self]
  have hcomp : IsAdicComplete (Ideal.span {mu p C ε}) (Ainf(p, C)) :=
    { toIsHausdorff := s9c_separated _ _ (WittVector.p_ne_zero p _) WittVector.constantCoeff
        WittVector.ker_constantCoeff hn
      toIsPrecomplete := s9c_precomplete _ (s9c_lift_tails (p : Ainf(p, C)) _
        WittVector.constantCoeff (WittVector.constantCoeff_surjective p)
        WittVector.ker_constantCoeff) }
  exact @s9c_extend _ _ (WittVector.teichmuller p ε) hcomp

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The coefficient map `Ŝ → A_inf`, `q ↦ [ε]`. -/
def periodBase (ε : tilt(p, C)) (hε : IsRootSystem p C ε) : Sh →+* Ainf(p, C) :=
  (exists_periodBase p C ε hε).exists.choose

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The coefficient map sends `q` to `[ε]` and is
continuous for the h-adic and μ-adic topologies. -/
theorem periodBase_spec (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    periodBase p C ε hε (algebraMap S Sh Polynomial.X) = WittVector.teichmuller p ε ∧
      ∀ n : ℕ, Ideal.map (periodBase p C ε hε) (Ideal.span {algebraMap S Sh h} ^ n) ≤
        Ideal.span {mu p C ε} ^ n :=
  (exists_periodBase p C ε hε).exists.choose_spec

/-- Paper: Complete proof of Theorem I.3.5.3.1, p. 102. Under `q ↦ [ε]` the q-integer `[p]_q`
becomes `φ(ξ)`, so the extra fraction contributed by `ξ` is `φ(ξ)/[p]_{[ε]} = 1`. -/
theorem periodBase_qInt (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    periodBase p C ε hε (algebraMap S Sh (qInt p)) = φinf(p, C) (xi p C ε hε) := by
  rw [s9c_xi_eq, qInt_eq_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, (periodBase_spec p C ε hε).1, RingEquiv.apply_symm_apply]

section S9cTheta

/-- Frobenius is surjective on `𝒪/p` (`C` is algebraically closed), so Fontaine's map
`θ` is surjective. First half of `fontaineTheta_ker`. -/
private theorem s9c_surjective_fontaineTheta :
    Function.Surjective (WittVector.fontaineTheta (valuationRing C) p) := by
  refine surjective_fontaineTheta (fun y => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) (Fact.out : p.Prime).pos
  have hr1 : ‖r‖ ≤ 1 := by
    have h1 : ‖r‖ ^ p ≤ 1 := by
      rw [← norm_pow, hr]
      exact (s9c_mem_valuationRing_iff C _).1 x.2
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 h1
  refine ⟨Ideal.Quotient.mk _ ⟨r, (s9c_mem_valuationRing_iff C _).2 hr1⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  exact congrArg _ (Subtype.ext hr)

/-- `θ(ξ) = 0`, i.e. `(ξ) ≤ ker θ`: `θ(ξ) = Σ_{i<p} ζ_p^i` with `ζ_p^p = 1`, `ζ_p ≠ 1`. -/
private theorem s9c_fontaineTheta_xi (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    WittVector.fontaineTheta (valuationRing C) p (xi p C ε hε) = 0 := by
  have h1 : WittVector.fontaineTheta (valuationRing C) p (xi p C ε hε) =
      ∑ i ∈ Finset.range p, PreTilt.untilt ((frobeniusEquiv tilt(p, C) p).symm ε) ^ i := by
    rw [s9c_xi_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, s9c_frobSymm_teich, WittVector.fontaineTheta_teichmuller]
  have h2 : PreTilt.untilt ((frobeniusEquiv tilt(p, C) p).symm ε) ^ p = 1 := by
    rw [← map_pow, frobeniusEquiv_symm_pow_p, hε.1]
  have h3 := geom_sum_mul (PreTilt.untilt ((frobeniusEquiv tilt(p, C) p).symm ε)) p
  rw [h2, sub_self] at h3
  rw [h1]
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hε.2)

/-- Reduction of tilt coordinates followed by Frobenius sends each summand of
`ξ` to `1`. Thus the image of `ξ` in `W(𝒪/p)` is `p`. -/
private theorem s9c_xi_reduction (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    WittVector.map ((frobenius (ModP (valuationRing C) p) p).comp (PreTilt.coeff 0))
      (xi p C ε hε) = p := by
  have hroot : frobenius (ModP (valuationRing C) p) p
      (PreTilt.coeff 0 ((frobeniusEquiv tilt(p, C) p).symm ε)) = 1 := by
    rw [frobenius_def, ← map_pow, frobeniusEquiv_symm_pow_p,
      ← PreTilt.mk_untilt_eq_coeff_zero, hε.1, map_one]
  rw [s9c_xi_eq, map_sum, s9c_frobSymm_teich]
  simp only [map_pow, WittVector.map_teichmuller, RingHom.comp_apply, hroot, map_one,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

end S9cTheta

/-- Paper: Complete proof of Theorem I.3.5.3.1, p. 102. The quotient base: Fontaine's map
`θ : A_inf → 𝒪` is surjective with kernel `(ξ)`, so `A_inf/ξ = 𝒪`. -/
theorem fontaineTheta_ker (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    Function.Surjective (WittVector.fontaineTheta (valuationRing C) p) ∧
      RingHom.ker (WittVector.fontaineTheta (valuationRing C) p) = Ideal.span {xi p C ε hε} := by
  refine ⟨s9c_surjective_fontaineTheta p C, ?_⟩
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have hp : (p : valuationRing C) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc := s9c_fontaineTheta_xi p C ε hε
  have hd := s9c_sharp_dvd_p _ hc (s9c_xi_reduction p C ε hε)
  have : IsIntegrallyClosed (valuationRing C) := inferInstanceAs (IsIntegrallyClosed (𝒪[C]))
  refine s9c_ker_of_dvd_mod (p : Ainf(p, C)) WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p) WittVector.ker_constantCoeff _ (by
      rw [map_natCast]; exact hp) _ hc fun x hx => ?_
  refine s9c_tilt_dvd (ne_zero_of_dvd_ne_zero hp hd) (hd.trans ?_)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    PreTilt.mk_untilt_eq_coeff_zero, WittVector.constantCoeff_apply,
    ← WittVector.mk_fontaineTheta, hx, map_zero]

/-- Paper: Complete proof of Theorem I.3.5.3.1, p. 102. The `(p,μ)`- and `(p,ξ)`-adic topologies
agree: `μ ∈ (ξ)`, and `ξ^p ≡ μ^{p-1}` modulo `p`, so `(p,ξ)^p ⊆ (p,μ)`. -/
theorem topologies_agree (ε : tilt(p, C)) (hε : IsRootSystem p C ε) :
    Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} ≤
        Ideal.span {((p : ℕ) : Ainf(p, C)), xi p C ε hε} ∧
      Ideal.span {((p : ℕ) : Ainf(p, C)), xi p C ε hε} ^ p ≤
        Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    rw [SetLike.mem_coe, ← xi_spec p C ε hε]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · have hp : ((p : ℕ) : Ainf(p, C)) ∈ Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hμ : mu p C ε ∈ Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    refine s9c_span_pair_pow_le _ _ _ p hp ?_
    rw [s9c_xi_eq]
    have h1 := s9c_sum_pow_sub_mem p _ hp (Finset.range p)
      (fun i => (φinf(p, C)).symm (WittVector.teichmuller p ε) ^ i)
    have h2 : ∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i ∈
        Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} := by
      have h3 : (∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i) -
          ∑ i ∈ Finset.range p, (1 : Ainf(p, C)) ∈
            Ideal.span {((p : ℕ) : Ainf(p, C)), mu p C ε} := by
        rw [← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun i _ => ?_
        have h4 : mu p C ε ∣ WittVector.teichmuller p ε ^ i - 1 := by
          simpa only [mu, one_pow] using sub_dvd_pow_sub_pow (WittVector.teichmuller p ε) 1 i
        exact Ideal.mem_of_dvd _ h4 hμ
      have h5 : ∑ i ∈ Finset.range p, (1 : Ainf(p, C)) = ((p : ℕ) : Ainf(p, C)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h5] at h3
      exact (Submodule.sub_mem_iff_left _ hp).1 h3
    have h6 : ∑ i ∈ Finset.range p,
        ((φinf(p, C)).symm (WittVector.teichmuller p ε) ^ i) ^ p =
          ∑ i ∈ Finset.range p, WittVector.teichmuller p ε ^ i :=
      Finset.sum_congr rfl fun i _ => by
        rw [← pow_mul, mul_comm, pow_mul, s9c_frobSymm_teich_pow]
    rw [h6] at h1
    exact (Submodule.sub_mem_iff_left _ h2).1 h1

end PeriodRing

-- TODO(later): Theorem 9.2.1 itself, the functorial equivalence
-- `K(A) ⊗̂^L_{Ŝ, q ↦ [ε]} A_inf ≃ AΩ_{A_𝒪}` with `A_𝒪 = (A ⊗ 𝒪)^∧_p` and completion
-- for `(p, ξ)`. It needs a model of the Bhatt–Morrow–Scholze complex `AΩ` (and of
-- q-de Rham cohomology over `A_inf`), which Mathlib, Stacks and TauCeti lack.

section S9cWitness

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]

/-- Congruence modulo `πⁿ` in the valuation ring is a norm bound. -/
private theorem s9c_smodEq_iff (π : valuationRing C) (hπ : (π : C) ≠ 0) (n : ℕ)
    (x y : valuationRing C) :
    x ≡ y [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule (valuationRing C) (valuationRing C))] ↔
      ‖(x : C) - y‖ ≤ ‖(π : C)‖ ^ n := by
  have hpos : 0 < ‖(π : C)‖ := norm_pos_iff.2 hπ
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    have h1 := congrArg (fun t : valuationRing C => ‖(t : C)‖) ha
    simp only [Subring.coe_mul, Subring.coe_pow, AddSubgroupClass.coe_sub, norm_mul, norm_pow] at h1
    rw [← h1]
    exact mul_le_of_le_one_left (pow_nonneg hpos.le n) ((s9c_mem_valuationRing_iff C _).1 a.2)
  · intro h
    refine ⟨⟨((x : C) - y) / (π : C) ^ n, (s9c_mem_valuationRing_iff C _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, norm_pow]
      exact div_le_one_of_le₀ h (pow_nonneg hpos.le n)
    · simp only [Subring.coe_mul, Subring.coe_pow, AddSubgroupClass.coe_sub]
      exact div_mul_cancel₀ _ (pow_ne_zero n hπ)

/-- The valuation ring of a complete nonarchimedean field is `π`-adically complete for
any `π` with `0 < ‖π‖ < 1`. -/
private theorem s9c_isAdicComplete [CompleteSpace C] (π : valuationRing C) (hπ0 : (π : C) ≠ 0)
    (hπ1 : ‖(π : C)‖ < 1) : IsAdicComplete (Ideal.span {π}) (valuationRing C) := by
  have hpos : 0 < ‖(π : C)‖ := norm_pos_iff.2 hπ0
  have hlim : Filter.Tendsto (fun n : ℕ => ‖(π : C)‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hπ1
  have hH : IsHausdorff (Ideal.span {π}) (valuationRing C) := by
    refine ⟨fun x hx => ?_⟩
    have h : ∀ n : ℕ, ‖(x : C)‖ ≤ ‖(π : C)‖ ^ n := fun n => by
      have h1 := (s9c_smodEq_iff C π hπ0 n x 0).1 (hx n)
      simpa only [Subring.coe_zero, sub_zero] using h1
    have h0 : ‖(x : C)‖ ≤ 0 := ge_of_tendsto' hlim h
    exact Subtype.ext (norm_le_zero_iff.1 h0)
  have hP : IsPrecomplete (Ideal.span {π}) (valuationRing C) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n, m ≤ n → ‖(f m : C) - f n‖ ≤ ‖(π : C)‖ ^ m := fun m n hmn =>
      (s9c_smodEq_iff C π hπ0 m (f m) (f n)).1 (hf hmn)
    have hc : CauchySeq (fun n => (f n : C)) :=
      cauchySeq_of_le_geometric ‖(π : C)‖ 1 hπ1 (fun n => by
        rw [dist_eq_norm, one_mul]
        exact hf' n (n + 1) (Nat.le_succ n))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : C) - L‖ ≤ ‖(π : C)‖ ^ n := fun n => by
      have ht : Filter.Tendsto (fun m => ‖(f n : C) - f m‖) Filter.atTop
          (nhds ‖(f n : C) - L‖) := (tendsto_const_nhds.sub hL).norm
      exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun m hm => hf' n m hm⟩)
    have hLmem : L ∈ valuationRing C := by
      rw [s9c_mem_valuationRing_iff]
      have h1 : L = (f 0 : C) + (L - (f 0 : C)) := by ring
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((s9c_mem_valuationRing_iff C _).1 (f 0).2) ?_)
      rw [norm_sub_rev]
      simpa only [pow_zero] using hLn 0
    exact ⟨⟨L, hLmem⟩, fun n => (s9c_smodEq_iff C π hπ0 n (f n) ⟨L, hLmem⟩).2 (hLn n)⟩
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] C]

/-- `‖p‖ = p⁻¹` in a normed `ℚ_p`-algebra. -/
private theorem s9c_norm_p : ‖((p : ℕ) : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p]

private theorem s9c_norm_p_lt_one : ‖((p : ℕ) : C)‖ < 1 := by
  rw [s9c_norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem s9c_p_ne_zero : ((p : ℕ) : C) ≠ 0 := by
  rw [← norm_pos_iff, s9c_norm_p]
  exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

/-- `p` is not a unit of the valuation ring. -/
private theorem s9c_not_isUnit_p : ¬IsUnit ((p : ℕ) : valuationRing C) := by
  rintro ⟨u, hu⟩
  have h0 : ((p : ℕ) : valuationRing C) * (↑u⁻¹ : valuationRing C) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h1 := congrArg (fun t : valuationRing C => ‖(t : C)‖) h0
  simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_one, norm_mul, norm_one] at h1
  have h2 := (s9c_mem_valuationRing_iff C _).1 (↑u⁻¹ : valuationRing C).2
  have h3 := s9c_norm_p_lt_one C p
  have h4 := norm_nonneg ((p : ℕ) : C)
  nlinarith [norm_nonneg ((↑u⁻¹ : valuationRing C) : C)]

/-- A compatible system of `p`-power roots of unity in the valuation ring of an
algebraically closed normed `ℚ_p`-algebra, with nontrivial first entry. -/
private theorem s9c_exists_roots [IsAlgClosed C] :
    ∃ z : ℕ → valuationRing C, z 0 = 1 ∧ z 1 ≠ 1 ∧ ∀ n, z (n + 1) ^ p = z n := by
  have hp : p.Prime := Fact.out
  have : NeZero ((p : ℕ) : C) := ⟨s9c_p_ne_zero C p⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C p
  let w : ℕ → C := fun n => Nat.rec (motive := fun _ => C) 1
    (fun k x => if k = 0 then ζ else (IsAlgClosed.exists_pow_nat_eq x hp.pos).choose) n
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = ζ := ite_eq_left rfl
  have hw : ∀ n, w (n + 1) ^ p = w n := by
    intro n
    cases n with
    | zero => rw [zero_add, hw1, hw0, hζ.pow_eq_one]
    | succ k =>
      have h1 : w (k + 1 + 1) = (IsAlgClosed.exists_pow_nat_eq (w (k + 1)) hp.pos).choose :=
        ite_eq_right (Nat.succ_ne_zero k)
      rw [h1]
      exact (IsAlgClosed.exists_pow_nat_eq (w (k + 1)) hp.pos).choose_spec
  have hnorm : ∀ n, ‖w n‖ = 1 := by
    intro n
    induction n with
    | zero => rw [hw0, norm_one]
    | succ k ih =>
      have h1 : ‖w (k + 1)‖ ^ p = 1 := by rw [← norm_pow, hw, ih]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 h1
  refine ⟨fun n => ⟨w n, (s9c_mem_valuationRing_iff C _).2 (hnorm n).le⟩, Subtype.ext hw0, ?_,
    fun n => Subtype.ext ?_⟩
  · intro h
    have h1 : w 1 = 1 := congrArg Subtype.val h
    exact hζ.ne_one hp.one_lt (hw1 ▸ h1)
  · simp only [Subring.coe_pow]
    exact hw n

variable [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]

/-- A `p`-power compatible sequence in `𝒪` defines an element of the tilt whose sharp is the
`0`-th entry, and whose `p`-th root has sharp the `1`-st entry. -/
private theorem s9c_exists_tilt (z : ℕ → valuationRing C) (hz : ∀ n, z (n + 1) ^ p = z n) :
    ∃ ε : tilt(p, C), PreTilt.untilt ε = z 0 ∧
      PreTilt.untilt ((frobeniusEquiv tilt(p, C) p).symm ε) = z 1 := by
  have hpow : ∀ k n, z (n + k) ^ p ^ k = z n := by
    intro k
    induction k with
    | zero => intro n; rw [pow_zero, pow_one, add_zero]
    | succ k ih => intro n; rw [pow_succ', pow_mul, ← add_assoc, hz, ih]
  let ε : tilt(p, C) := (⟨fun n => Ideal.Quotient.mk _ (z n), fun n => by
    rw [← map_pow, hz]⟩ : Perfection (ModP (valuationRing C) p) p)
  refine ⟨ε, Perfection.teichmuller_spec fun n => ⟨z n, rfl, ?_⟩,
    Perfection.teichmuller_spec fun n => ⟨z (n + 1), ?_, ?_⟩⟩
  · have h := hpow n 0
    rw [zero_add] at h
    rw [h]
    exact SModEq.rfl
  · exact (PreTilt.coeff_frobeniusEquiv_symm n ε).symm
  · have h := hpow n 1
    rw [add_comm] at h
    rw [h]
    exact SModEq.rfl

end S9cWitness

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Joint non-vacuity witness for the standing data:
`ℂ_p` satisfies every hypothesis of the period-ring section, it carries a compatible
system of p-power roots of unity, and the resulting `μ` and `ξ` are nonzero. -/
theorem periodRing_witness (p : ℕ) [Fact p.Prime] :
    ∃ (_ : Fact ¬IsUnit ((p : ℕ) : valuationRing ℂ_[p]))
      (_ : IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing ℂ_[p])}) (valuationRing ℂ_[p]))
      (ε : tilt(p, ℂ_[p])) (hε : IsRootSystem p ℂ_[p] ε),
      mu p ℂ_[p] ε ≠ 0 ∧ xi p ℂ_[p] ε hε ≠ 0 := by
  have hF : Fact ¬IsUnit ((p : ℕ) : valuationRing ℂ_[p]) := ⟨s9c_not_isUnit_p ℂ_[p] p⟩
  have hp0 : (((p : ℕ) : valuationRing ℂ_[p]) : ℂ_[p]) ≠ 0 := by
    rw [Subring.coe_natCast]
    exact s9c_p_ne_zero ℂ_[p] p
  have hp1 : ‖(((p : ℕ) : valuationRing ℂ_[p]) : ℂ_[p])‖ < 1 := by
    rw [Subring.coe_natCast]
    exact s9c_norm_p_lt_one ℂ_[p] p
  have hA : IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing ℂ_[p])})
      (valuationRing ℂ_[p]) := s9c_isAdicComplete ℂ_[p] _ hp0 hp1
  obtain ⟨z, hz0, hz1, hz⟩ := s9c_exists_roots ℂ_[p] p
  obtain ⟨ε, h0, h1⟩ := s9c_exists_tilt ℂ_[p] p z hz
  have hε : IsRootSystem p ℂ_[p] ε := ⟨by rw [h0, hz0], by rw [h1]; exact hz1⟩
  have hμ : mu p ℂ_[p] ε ≠ 0 := fun h =>
    s9c_frobSymm_mu_ne_zero p ℂ_[p] ε hε (by rw [h, map_zero])
  refine ⟨hF, hA, ε, hε, hμ, fun h => hμ ?_⟩
  rw [← xi_spec p ℂ_[p] ε hε, h, zero_mul]

end Masullo.ADII.Scholze
