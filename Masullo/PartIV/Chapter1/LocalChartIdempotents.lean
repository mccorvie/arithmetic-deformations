module

public import Masullo.PartIV.Chapter1.LocalChartAlgebra
import Masullo.PartIV.Chapter1.LocalChartIdempotents_Imports

/-! Complete IV.1.4 (2026-12-13), finite projective coordinates and sheet idempotents (p. 387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace LocalChart

section Coordinates

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]

/-- Paper: Complete IV.1.4.2.2, p. 387. Finite projective coordinates on E,
including the splitting of the associated direct summand. -/
structure Frame (A E : Type u) [CommRing A] [CommRing E] [Algebra A E] where
  n : ℕ
  vec : Fin n → E
  coord : Fin n → E →ₗ[A] A
  reconstruct : ∀ x, ∑ i, coord i x • vec i = x

/-- Paper: Complete IV.1.4.2.2, p. 387. Finite étale algebras have such coordinates. -/
theorem frame_nonempty (A E : Type u) [CommRing A] [CommRing E] [Algebra A E]
    [Module.Finite A E] [Algebra.Etale A E] : Nonempty (Frame A E) := by
  let : Module.FinitePresentation A E :=
    Module.FinitePresentation.of_finite_of_finitePresentation A E
  let : Module.Projective A E := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A E
  let basis := Pi.basisFun A (Fin n)
  refine ⟨⟨n, fun i ↦ f (basis i), fun i ↦ (LinearMap.proj i).comp g, ?_⟩⟩
  intro x
  have hreconstruct := congrArg f (basis.sum_repr (g x))
  simpa only [basis, LinearMap.comp_apply, LinearMap.proj_apply, Pi.basisFun_repr,
    map_sum, map_smul, show f (g x) = x from
      DFunLike.congr_fun hfg x] using hreconstruct

/-- Paper: Complete IV.1.4.2.2, p. 387. Projective trace of multiplication by
x. Taking the trace on a free summand avoids assuming a global basis of E. -/
@[expose] def Frame.trace (P : Frame A E) (x : E) : A :=
  ∑ i, P.coord i (x * P.vec i)

section TracePairing

private def contract (ℓ : E →ₗ[A] A) : E ⊗[A] E →ₗ[A] E :=
  (TensorProduct.rid A E).toLinearMap.comp (TensorProduct.map LinearMap.id ℓ)

private theorem contract_tmul (ℓ : E →ₗ[A] A) (a b : E) :
    contract ℓ (a ⊗ₜ[A] b) = ℓ b • a := by
  simp only [contract, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]

private theorem contract_mul_left (ℓ : E →ₗ[A] A) (x : E) (t : E ⊗[A] E) :
    contract ℓ ((x ⊗ₜ[A] (1 : E)) * t) = x * contract ℓ t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_tmul, contract_tmul, mul_smul_comm]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]

private theorem sum_coord_contract (P : Frame A E) (ℓ : E →ₗ[A] A) (x : E)
    (t : E ⊗[A] E) :
    ∑ i, P.coord i (contract ℓ (((1 : E) ⊗ₜ[A] (x * P.vec i)) * t)) =
      ℓ (x * Algebra.TensorProduct.lmul' A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_tmul, map_smul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    conv_lhs =>
      enter [2, i]
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
    rw [← map_sum]
    congr 1
    conv_lhs =>
      enter [2, i]
      rw [← smul_mul_assoc, ← mul_smul_comm _ x]
    rw [← Finset.sum_mul, ← Finset.mul_sum, P.reconstruct, mul_assoc]
  | add a b ha hb =>
    simp only [mul_add, map_add, Finset.sum_add_distrib, ha, hb]

private def traceFunctional (P : Frame A E) (x : E) : E →ₗ[A] A :=
  ∑ i, (P.coord i).comp (LinearMap.mulLeft A (x * P.vec i))

private theorem traceFunctional_apply (P : Frame A E) (x y : E) :
    traceFunctional P x y = P.trace (x * y) := by
  simp only [traceFunctional, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Frame.trace, mul_right_comm x]

private theorem contract_traceFunctional (P : Frame A E) (x : E) (t : E ⊗[A] E) :
    contract (traceFunctional P x) t =
      ∑ i, contract (P.coord i) (((1 : E) ⊗ₜ[A] (x * P.vec i)) * t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_tmul, traceFunctional,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_smul]
  | add a b ha hb => simp only [mul_add, map_add, Finset.sum_add_distrib, ha, hb]

private theorem sum_contract_left (P : Frame A E) (x : E) (t : E ⊗[A] E) :
    ∑ i, contract (P.coord i) (((x * P.vec i) ⊗ₜ[A] (1 : E)) * t) =
      x * Algebra.TensorProduct.lmul' A t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    conv_lhs =>
      enter [2, i]
      rw [← smul_mul_assoc, ← mul_smul_comm _ x]
    rw [← Finset.sum_mul, ← Finset.mul_sum, P.reconstruct, mul_assoc, mul_comm b a]
  | add a b ha hb => simp only [mul_add, map_add, Finset.sum_add_distrib, ha, hb]

/-- Paper: Complete IV.1.4.2.2, p. 387. Perfection of the trace pairing gives
a fixed multiplier b for each functional, in particular for each coordinate. -/
theorem Frame.trace_perfect [Module.Finite A E] [Algebra.Etale A E] (P : Frame A E)
    (ℓ : E →ₗ[A] A) : ∃! b : E, ∀ x : E, ℓ x = P.trace (b * x) := by
  let d := Algebra.FormallyUnramified.elem A E
  have hdiagonal (x : E) : ((1 : E) ⊗ₜ[A] x) * d = (x ⊗ₜ[A] (1 : E)) * d :=
    Algebra.FormallyUnramified.one_tmul_mul_elem x
  have hmul : Algebra.TensorProduct.lmul' A d = 1 :=
    Algebra.FormallyUnramified.lmul_elem (R := A) (S := E)
  refine ⟨contract ℓ d, fun x ↦ ?_, fun b hb ↦ ?_⟩
  · calc
      ℓ x = ∑ i, P.coord i ((x * P.vec i) * contract ℓ d) := by
        simpa only [hdiagonal, contract_mul_left, hmul, mul_one] using
          (sum_coord_contract P ℓ x d).symm
      _ = P.trace (contract ℓ d * x) :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (P.coord i) (by ac_rfl)
  · have hℓ : ℓ = traceFunctional P b := LinearMap.ext fun x ↦
      (hb x).trans (traceFunctional_apply P b x).symm
    rw [hℓ, contract_traceFunctional]
    simp_rw [hdiagonal]
    rw [sum_contract_left, hmul, mul_one]

end TracePairing

/-- Paper: Complete IV.1.4.2.2, p. 387. The same finite projective trace
after restriction, computed with the base changes of the chosen coordinates. -/
@[expose] def Frame.traceOver (P : Frame A E) (R : Type u) [CommRing R] [Algebra A R]
    (x : R ⊗[A] E) : R :=
  ∑ i, Algebra.TensorProduct.rid A R R
    ((P.coord i).baseChange R (x * (1 ⊗ₜ[A] P.vec i)))

section ScalarExtension

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

private def coordOver (ℓ : E →ₗ[A] A) : R ⊗[A] E →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid A R R).toLinearMap.comp (ℓ.baseChange R)

private theorem coordOver_eq (ℓ : E →ₗ[A] A) (x : R ⊗[A] E) :
    coordOver ℓ x = Algebra.TensorProduct.rid A R R (ℓ.baseChange R x) := rfl

private theorem coordOver_tmul (ℓ : E →ₗ[A] A) (r : R) (x : E) :
    coordOver ℓ (r ⊗ₜ[A] x) = r * algebraMap A R (ℓ x) := by
  rw [coordOver_eq, LinearMap.baseChange_tmul, Algebra.TensorProduct.rid_tmul,
    Algebra.smul_def, mul_comm]

private theorem coordOver_map (ℓ : E →ₗ[A] A) (f : R →ₐ[A] S) (x : R ⊗[A] E) :
    coordOver ℓ (Algebra.TensorProduct.map f (AlgHom.id A E) x) = f (coordOver ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coordOver_tmul, coordOver_tmul,
      map_mul, f.commutes]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

private theorem reconstruct_over (P : Frame A E) (x : R ⊗[A] E) :
    ∑ i, coordOver (P.coord i) x • ((1 : R) ⊗ₜ[A] P.vec i) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [coordOver_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      mul_comm r, ← Algebra.smul_def]
    simp_rw [TensorProduct.smul_tmul (R := A) (R' := A)]
    rw [← TensorProduct.tmul_sum, P.reconstruct]
  | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]

private theorem traceOver_tmul (P : Frame A E) (r : R) (x : E) :
    P.traceOver R (r ⊗ₜ[A] x) = r * algebraMap A R (P.trace x) := by
  simp only [Frame.traceOver, Frame.trace, ← coordOver_eq,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, coordOver_tmul, map_sum, Finset.mul_sum]

private theorem coordOver_eq_traceOver (P : Frame A E) (i : Fin P.n) (b : E)
    (h : ∀ y, P.coord i y = P.trace (b * y)) (x : R ⊗[A] E) :
    coordOver (P.coord i) x = P.traceOver R (((1 : R) ⊗ₜ[A] b) * x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, traceOver_tmul, coordOver_tmul, h]
  | add a b ha hb =>
    simp only [map_add, mul_add] at ha hb ⊢
    rw [ha, hb]
    simp only [Frame.traceOver, ← coordOver_eq, add_mul, map_add, Finset.sum_add_distrib]

private theorem traceOver_map (P : Frame A E) (f : R →ₐ[A] S) (x : R ⊗[A] E) :
    P.traceOver S (Algebra.TensorProduct.map f (AlgHom.id A E) x) = f (P.traceOver R x) := by
  simp only [Frame.traceOver, ← coordOver_eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← coordOver_map (P.coord i) f, map_mul (Algebra.TensorProduct.map f (AlgHom.id A E)),
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

private theorem traceOver_eq_trace [Module.Finite A E] [Module.Free R (R ⊗[A] E)] (P : Frame A E)
    (x : R ⊗[A] E) : P.traceOver R x = Algebra.trace R (R ⊗[A] E) x := by
  let M := R ⊗[A] E
  let f := (Algebra.lmul R M x : M →ₗ[R] M)
  have hf : f = ∑ i, ((coordOver (P.coord i)).comp f).smulRight ((1 : R) ⊗ₜ[A] P.vec i) := by
    apply LinearMap.ext
    intro z
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply] using
      (reconstruct_over P (f z)).symm
  rw [Algebra.trace_apply]
  change _ = LinearMap.trace R M f
  rw [hf, map_sum]
  simp only [LinearMap.trace_smulRight, LinearMap.comp_apply, Frame.traceOver, coordOver_eq]
  rfl

private theorem traceOver_integral [Module.Finite A E] [IsDomain R]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation R Γ) (P : Frame A E)
    (x : R ⊗[A] E) (hx : IsIntegral w.integer x) : IsIntegral w.integer (P.traceOver R x) := by
  let K := FractionRing R
  let g := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R K) (AlgHom.id A E)
  let gR : R ⊗[A] E →ₐ[R] K ⊗[A] E :=
    { toRingHom := g.toRingHom
      commutes' r := by
        change g (algebraMap R (R ⊗[A] E) r) = algebraMap R (K ⊗[A] E) r
        simp only [g, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          IsScalarTower.algebraMap_apply R K (K ⊗[A] E)]
        rfl }
  have hx' : IsIntegral w.integer (g x) := hx.map (gR.restrictScalars w.integer)
  have h : IsIntegral w.integer (Algebra.trace K (K ⊗[A] E) (g x)) :=
    Algebra.isIntegral_trace_lmul hx'
  rw [← traceOver_eq_trace P, traceOver_map] at h
  exact (isIntegral_algebraMap_iff (B := K)).mp h

private theorem traceOver_smul (P : Frame A E) (r : R) (x : R ⊗[A] E) :
    P.traceOver R (r • x) = r * P.traceOver R x := by
  simp only [Frame.traceOver, ← coordOver_eq, smul_mul_assoc, map_smul, smul_eq_mul,
    Finset.mul_sum]

end ScalarExtension

/-- Paper: Complete IV.1.4.2.2, p. 387. A rank-one sheet is an idempotent e
such that the structure map identifies the base ring with eE, carrying 1 to e. -/
@[expose] def IsSheet (A : Type u) [CommRing A] {E : Type u} [CommRing E] [Algebra A E]
    (e : E) : Prop :=
  IsIdempotentElem e ∧ ∀ x : E, ∃! a : A, a • e = x * e

section SheetTrace

variable {R : Type u} [CommRing R] [Algebra A R]

private theorem traceOver_sheet_mul (P : Frame A E) {e : R ⊗[A] E} (he : IsSheet R e)
    (y : R ⊗[A] E) : P.traceOver R (y * e) • e = y * e := by
  calc
    P.traceOver R (y * e) • e =
        ∑ i, coordOver (P.coord i) ((y * e) * (1 ⊗ₜ[A] P.vec i)) • e := by
      simp only [Frame.traceOver, coordOver_eq, Finset.sum_smul]
    _ = ∑ i, coordOver (P.coord i) (y * e) • ((1 ⊗ₜ[A] P.vec i) * e) := by
      apply Finset.sum_congr rfl
      intro i _
      let z : R ⊗[A] E := 1 ⊗ₜ[A] P.vec i
      obtain ⟨a, ha, _⟩ := he.2 z
      have hmul : (y * e) * z = a • (y * e) := calc
        (y * e) * z = y * (z * e) := by ac_rfl
        _ = a • (y * e) := by rw [← ha, mul_smul_comm]
      change coordOver (P.coord i) ((y * e) * z) • e =
        coordOver (P.coord i) (y * e) • (z * e)
      rw [hmul, ← ha, map_smul, smul_eq_mul, smul_smul, mul_comm a]
    _ = y * e := by
      simp only [← smul_mul_assoc, ← Finset.sum_mul, reconstruct_over P, mul_assoc, he.1.eq]

end SheetTrace

end Coordinates

namespace Exhaustion

variable {H : Type u} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}
variable {N : ℕ} (X : Exhaustion D N)

/-- Algebra structure from the actual restriction to the m-th closed annulus. -/
instance instAlgebraMixedExhaustion (m : {M : ℕ // N < M}) :
    Algebra X.integral.test.carrier (X.mixed m).test.carrier :=
  (X.res m).toRingHom.toAlgebra

/-- The restriction square of the three annuli commutes. -/
theorem transition_res (m k : {M : ℕ // N < M}) (h : m ≤ k) (x : X.integral.test.carrier) :
    (X.transition m k h).toRingHom ((X.res k).toRingHom x) = (X.res m).toRingHom x := by
  apply (X.mixed m).unique
  exact (X.transition_coeff m k h _).trans
    ((X.res_coeff k x).trans (X.res_coeff m x).symm)

/-- Restriction over the integral chart. -/
@[expose] def transitionAlg (m k : {M : ℕ // N < M}) (h : m ≤ k) :
    (X.mixed k).test.carrier →ₐ[X.integral.test.carrier] (X.mixed m).test.carrier :=
  { (X.transition m k h).toRingHom with commutes' := X.transition_res m k h }

theorem transitionAlg_apply (m k : {M : ℕ // N < M}) (h : m ≤ k) (x : (X.mixed k).test.carrier) :
    X.transitionAlg m k h x = (X.transition m k h).toRingHom x := rfl

variable {E : Type u} [CommRing E] [Algebra X.integral.test.carrier E]

/-- Paper: Complete IV.1.4.2.2, p. 387. An idempotent initially given on
the mixed locus, with restriction compatibility in the finite algebra itself. -/
structure MixedIdempotent (E : Type u) [CommRing E] [Algebra X.integral.test.carrier E] where
  val : ∀ m, (X.mixed m).test.carrier ⊗[X.integral.test.carrier] E
  idem : ∀ m, IsIdempotentElem (val m)
  compatible : ∀ m k h, Algebra.TensorProduct.map (X.transitionAlg m k h)
    (AlgHom.id X.integral.test.carrier E) (val k) = val m

section GaussEstimate

private theorem rat_rpow_between {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hxy : x < y) :
    ∃ c : ℚ, x < p ^ (c : ℝ) ∧ p ^ (c : ℝ) < y := by
  have hp' := zero_lt_one.trans hp
  have hy := hx.trans hxy
  have hlog := Real.log_pos hp
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right (Real.log_lt_log hx hxy) hlog)
  exact ⟨c, (Real.lt_rpow_iff_log_lt hx hp').mpr ((div_lt_iff₀ hlog).mp hc),
    (Real.rpow_lt_iff_lt_log hp' hy).mpr ((lt_div_iff₀ hlog).mp hc')⟩

private theorem weight_le_of_val_le (D : CoeffField v) {r : ℚ} (hr : 0 ≤ r)
    (i : exponents v.p) {a b : D.L} (ha : a ≠ 0) (hab : Valued.v a ≤ Valued.v b) :
    weight D r i b ≤ weight D r i a := by
  have hb : b ≠ 0 := fun h ↦ (Valued.v.ne_zero_iff.mpr ha)
    (nonpos_iff_eq_zero.mp (hab.trans_eq (h.symm ▸ Valued.v.map_zero)))
  have hl := (WithZero.log_le_log (Valued.v.ne_zero_iff.mpr ha)
    (Valued.v.ne_zero_iff.mpr hb)).mpr hab
  have hle : ((WithZero.log (Valued.v a) : ℤ) : ℚ) ≤
      ((WithZero.log (Valued.v b) : ℤ) : ℚ) := by exact_mod_cast hl
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity : 0 ≤ (D.e : ℚ))) hr) _

private theorem gauss_add_le {B : Band} (C : LaurentChart D B) {r : ℚ} (hr : 0 ≤ r)
    (n : MulRingNorm C.test.carrier)
    (hn : ∀ z (c : ℚ), n z ≤ (v.p : ℝ) ^ (c : ℝ) ↔ BoundedAt D r c (C.coeff z))
    (a b : C.test.carrier) : n (a + b) ≤ max (n a) (n b) := by
  by_contra! h
  have hmax : 0 < max (n a) (n b) := by
    by_contra! hz
    have ha : a = 0 := (map_eq_zero_iff_eq_zero n).mp
      (le_antisymm ((le_max_left _ _).trans hz) (apply_nonneg n a))
    have hb : b = 0 := (map_eq_zero_iff_eq_zero n).mp
      (le_antisymm ((le_max_right _ _).trans hz) (apply_nonneg n b))
    simp only [ha, hb, add_zero, map_zero, max_self, lt_self_iff_false] at h
  obtain ⟨c, hc, hc'⟩ := rat_rpow_between (Nat.one_lt_cast.mpr v.prime.one_lt) hmax h
  have ha := (hn a c).mp ((le_max_left _ _).trans hc.le)
  have hb := (hn b c).mp ((le_max_right _ _).trans hc.le)
  refine (not_le_of_gt hc') ((hn (a + b) c).mpr fun i hi ↦ ?_)
  have hv := Valued.v.map_add (C.coeff a i) (C.coeff b i)
  rw [← Pi.add_apply, ← map_add C.coeff] at hv
  rcases le_total (Valued.v (C.coeff a i)) (Valued.v (C.coeff b i)) with hle | hle
  · rw [max_eq_right hle] at hv
    have hb' : C.coeff b i ≠ 0 := by
      intro e
      rw [e, map_zero] at hv
      exact Valued.v.ne_zero_iff.mpr hi (nonpos_iff_eq_zero.mp hv)
    exact (hb i hb').trans (weight_le_of_val_le D hr i hi hv)
  · rw [max_eq_left hle] at hv
    have ha' : C.coeff a i ≠ 0 := by
      intro e
      rw [e, map_zero] at hv
      exact Valued.v.ne_zero_iff.mpr hi (nonpos_iff_eq_zero.mp hv)
    exact (ha i ha').trans (weight_le_of_val_le D hr i hi hv)

private def gaussValuation {B : Band} (C : LaurentChart D B) {r : ℚ} (hr : 0 ≤ r)
    (n : MulRingNorm C.test.carrier)
    (hn : ∀ z (c : ℚ), n z ≤ (v.p : ℝ) ^ (c : ℝ) ↔ BoundedAt D r c (C.coeff z)) :
    Valuation C.test.carrier NNReal where
  toFun z := ⟨n z, apply_nonneg n z⟩
  map_zero' := Subtype.ext (map_zero n)
  map_one' := Subtype.ext (map_one n)
  map_mul' a b := Subtype.ext (map_mul n a b)
  map_add_le_max' a b := gauss_add_le C hr n hn a b

private theorem bound_restriction (m : {M : ℕ // N < M}) (z : X.integral.test.carrier) (c : ℚ)
    (h : BoundedAt D N c (X.integral.coeff z)) :
    BoundedAt D m.val c ((X.mixed m).coeff ((X.res m).toRingHom z)) := by
  rw [X.res_coeff]
  intro i hi
  have ho := (integral_iff D _ hi).mp ((X.integral.expands z).1 i)
  have hle : (N : ℚ) ≤ m.val := by exact_mod_cast m.property.le
  exact (h i hi).trans (add_le_add_right (mul_le_mul_of_nonneg_right hle ho) _)

private theorem exists_monomial (k : ℕ) :
    ∃ s : X.integral.test.carrier, ∀ i,
      X.integral.coeff s i = if i = k • rootIndex v.p 0 then 1 else 0 := by
  classical
  let a : exponents v.p → D.L := fun i ↦ if i = k • rootIndex v.p 0 then 1 else 0
  obtain ⟨s, hs⟩ := (X.integral.range a).mpr <| show Expands D a (.integral N X.hN) from
    ⟨fun i ↦ by dsimp only [a]; split_ifs <;> simp only [map_one, le_refl, map_zero, zero_le],
      fun c ↦ (Set.finite_singleton _).subset fun i hi ↦ by
        by_contra h
        exact hi.1 (ite_eq_right h)⟩
  exact ⟨s, congrFun hs⟩

private theorem gauss_monomial {B : Band} (C : LaurentChart D B) {r : ℚ}
    (n : MulRingNorm C.test.carrier)
    (hn : ∀ z (c : ℚ), n z ≤ (v.p : ℝ) ^ (c : ℝ) ↔ BoundedAt D r c (C.coeff z))
    (k : ℕ) (s : C.test.carrier)
    (hs : ∀ i, C.coeff s i = if i = k • rootIndex v.p 0 then 1 else 0) :
    n s = ((v.p : ℝ) ^ k)⁻¹ := by
  classical
  let j : exponents v.p := k • rootIndex v.p 0
  have hj : weight D r j 1 = k := by
    simp only [weight, ord, map_one, WithZero.log_one, Int.cast_zero, neg_zero, zero_div,
      mul_zero, add_zero, j, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex, pow_zero,
      inv_one, mul_one]
  have h (c : ℚ) : n s ≤ (v.p : ℝ) ^ (c : ℝ) ↔ -(k : ℚ) ≤ c := by
    rw [hn]
    constructor
    · intro hv
      have hsj : C.coeff s j = 1 := by rw [hs, ite_eq_left rfl]
      have he := hv j (hsj.symm ▸ one_ne_zero)
      rw [hsj, hj] at he
      exact neg_le.mp he
    · intro hc i hi
      have hij : i = j := by
        by_contra hne
        exact hi ((hs i).trans (ite_eq_right hne))
      subst i
      rw [hs, ite_eq_left rfl, hj]
      exact neg_le.mpr hc
  have hp : 1 < (v.p : ℝ) := Nat.one_lt_cast.mpr v.prime.one_lt
  have he : (v.p : ℝ) ^ ((-(k : ℚ) : ℚ) : ℝ) = ((v.p : ℝ) ^ k)⁻¹ := by
    rw [Rat.cast_neg, Rat.cast_natCast, Real.rpow_neg (zero_lt_one.trans hp).le, Real.rpow_natCast]
  rw [← he]
  refine le_antisymm ((h _).mpr le_rfl) (le_of_not_gt fun hlt ↦ ?_)
  have hpos : 0 < n s := by
    apply (apply_nonneg n s).lt_of_ne'
    intro heq
    have hz := (map_eq_zero_iff_eq_zero n).mp heq
    have hsj := hs j
    rw [hz, map_zero, Pi.zero_apply, ite_eq_left rfl] at hsj
    exact zero_ne_one hsj
  obtain ⟨c, hc, hc'⟩ := rat_rpow_between hp hpos hlt
  have hle : -(k : ℚ) ≤ c := (h c).mp hc.le
  have hlt' := (Real.rpow_lt_rpow_left_iff hp).mp hc'
  exact (not_lt_of_ge hle) (by exact_mod_cast hlt')

private theorem scaleRoots_bound {A : Type*} [CommRing A] (n : MulRingNorm A)
    (q : Polynomial A) (hq : q.Monic) (s : A) (B : ℝ) (hB : 1 ≤ B)
    (hs : n s = B⁻¹) (hcoeff : ∀ i, n (q.coeff i) ≤ B) :
    ∀ i, n ((q.scaleRoots s).coeff i) ≤ 1 := by
  intro i
  rcases lt_trichotomy i q.natDegree with hi | hi | hi
  · rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, hs]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hi)
    rw [hd, pow_succ', ← mul_assoc]
    have hBpos := zero_lt_one.trans_le hB
    have hInv := inv_nonneg.mpr hBpos.le
    calc
      n (q.coeff i) * B⁻¹ * (B⁻¹ ^ d) ≤ B * B⁻¹ * (B⁻¹ ^ d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff i) hInv)
          (pow_nonneg hInv _)
      _ ≤ 1 := by
        rw [mul_inv_cancel₀ hBpos.ne', one_mul]
        exact pow_le_one₀ hInv (inv_le_one_of_one_le₀ hB)
  · rw [hi, Polynomial.coeff_scaleRoots_natDegree, hq, map_one]
  · rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul,
      map_zero]
    exact zero_le_one

private theorem isIntegral_of_gauss_polynomial {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (w : Valuation R NNReal) (q : Polynomial R) (hq : q.Monic)
    (hcoeff : ∀ i, w (q.coeff i) ≤ 1) (x : S) (hx : Polynomial.aeval x q = 0) :
    IsIntegral w.integer x := by
  have hmem : q ∈ Polynomial.lifts (algebraMap w.integer R) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun i ↦ ⟨⟨q.coeff i, hcoeff i⟩, rfl⟩
  obtain ⟨q', hq', _, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem hq
  refine ⟨q', hmonic, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap R, hq']
  exact hx

/-- A single monomial makes a monic equation for the scaled element bounded at the integral
endpoint. Integrality of Laurent coefficients then preserves the bound on restriction. -/
private theorem exists_scaled_monic [Module.Finite X.integral.test.carrier E] (b : E) :
    ∃ (k : ℕ) (s : X.integral.test.carrier) (q : Polynomial X.integral.test.carrier),
      (∀ i, X.integral.coeff s i = if i = k • rootIndex v.p 0 then 1 else 0) ∧
      q.Monic ∧ Polynomial.aeval (s • b) q = 0 ∧
      ∀ i, BoundedAt D N 0 (X.integral.coeff (q.coeff i)) := by
  classical
  let A := X.integral.test.carrier
  obtain ⟨q, hq, hqb⟩ := IsIntegral.of_finite (R := A) b
  obtain ⟨n, _, hn⟩ := X.integral.gauss N rfl
  have hp : 1 < (v.p : ℝ) := Nat.one_lt_cast.mpr v.prime.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ q.support, n (q.coeff i)) hp
  have hcoeff i : n (q.coeff i) ≤ (v.p : ℝ) ^ k := by
    by_cases hi : i ∈ q.support
    · exact (Finset.single_le_sum (f := fun j ↦ n (q.coeff j))
        (fun j _ ↦ apply_nonneg n _) hi).trans hk.le
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
      positivity
  obtain ⟨s, hs⟩ := exists_monomial X k
  let q' := q.scaleRoots s
  have hq' : q'.Monic := (Polynomial.monic_scaleRoots_iff s).mpr hq
  have hq'b : Polynomial.aeval (s • b) q' = 0 := by
    simpa only [Algebra.smul_def] using Polynomial.scaleRoots_aeval_eq_zero (r := s) hqb
  refine ⟨k, s, q', hs, hq', hq'b, fun i ↦ (hn _ 0).mp ?_⟩
  simpa only [Rat.cast_zero, Real.rpow_zero] using
    scaleRoots_bound n q hq s ((v.p : ℝ) ^ k) (one_le_pow₀ hp.le)
      (gauss_monomial X.integral n hn k s hs) hcoeff i

end GaussEstimate

/-- Paper: Complete IV.1.4.2.2, p. 387. For fixed b there is a single Gauss
bound for Tr(be), uniform in the upper endpoint and in the idempotent.
The values of b are bounded using its monic characteristic polynomial. -/
theorem trace_bound [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E] (P : Frame X.integral.test.carrier E) (b : E) :
    ∃ c : ℚ, ∀ m (e : (X.mixed m).test.carrier ⊗[X.integral.test.carrier] E),
      IsIdempotentElem e →
      BoundedAt D m.val c ((X.mixed m).coeff
        (P.traceOver (X.mixed m).test.carrier ((1 ⊗ₜ[X.integral.test.carrier] b) * e))) := by
  classical
  let A := X.integral.test.carrier
  obtain ⟨k, s, q', hs, hq', hq'b, hq'bound⟩ := exists_scaled_monic X b
  refine ⟨k, fun m e he ↦ ?_⟩
  let R := (X.mixed m).test.carrier
  let : IsDomain R := (X.mixed m).domain
  obtain ⟨n', _, hn'⟩ := (X.mixed m).gauss m.val (Or.inr rfl)
  let w := gaussValuation (X.mixed m) (show (0 : ℚ) ≤ m.val by positivity) n' hn'
  let ι : E →ₐ[A] R ⊗[A] E := Algebra.TensorProduct.includeRight
  have hq'over i : w ((q'.map (algebraMap A R)).coeff i) ≤ 1 := by
    rw [Polynomial.coeff_map, show algebraMap A R = (X.res m).toRingHom from rfl]
    change n' ((X.res m).toRingHom (q'.coeff i)) ≤ 1
    simpa only [Rat.cast_zero, Real.rpow_zero] using
      (hn' _ 0).mpr (bound_restriction X m _ 0 (hq'bound i))
  have hqb'over : Polynomial.aeval (ι (s • b)) (q'.map (algebraMap A R)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap R, Polynomial.aeval_algHom_apply, hq'b, map_zero]
  have hbInt := isIntegral_of_gauss_polynomial w _ (hq'.map _) hq'over _ hqb'over
  have heInt : IsIntegral w.integer e := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; norm_num), ?_⟩
    rw [← Polynomial.aeval_def]
    simp only [map_sub, pow_two, map_mul, Polynomial.aeval_X, he.eq, sub_self]
  have htrace := traceOver_integral w P _ (hbInt.mul heInt)
  have hnorm := ((Valuation.integer.integers w).isIntegral_iff_v_le_one).mp htrace
  have hsmul : ι (s • b) * e = (algebraMap A R s) • (ι b * e) := by
    change ((1 : R) ⊗ₜ[A] (s • b)) * e = (algebraMap A R s) • (((1 : R) ⊗ₜ[A] b) * e)
    rw [TensorProduct.tmul_smul (R' := A), ← smul_mul_assoc, TensorProduct.smul_tmul']
    rfl
  have hsNorm : n' (algebraMap A R s) = ((v.p : ℝ) ^ k)⁻¹ := by
    apply gauss_monomial (X.mixed m) n' hn' k
    intro i
    rw [show algebraMap A R s = (X.res m).toRingHom s from rfl, X.res_coeff, hs]
  have hle : n' (P.traceOver R (ι b * e)) ≤ (v.p : ℝ) ^ k := by
    change n' (P.traceOver R (ι (s • b) * e)) ≤ 1 at hnorm
    rw [hsmul, traceOver_smul, map_mul, hsNorm, ← div_eq_inv_mul] at hnorm
    have hp : 0 < (v.p : ℝ) := Nat.cast_pos.mpr v.prime.pos
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hp k)).mp hnorm
  exact (hn' _ k).mp (by
    simpa only [Rat.cast_natCast, Real.rpow_natCast, ι, Algebra.TensorProduct.includeRight_apply]
      using hle)

/-- Paper: Complete IV.1.4.2.2, p. 387. The coordinates of a compatible
idempotent have compatible extensions to U_N. -/
theorem coordinate_extension [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E] (P : Frame X.integral.test.carrier E) (e : X.MixedIdempotent E)
    (i : Fin P.n) :
    ∃! x, ∀ m, (X.res m).toRingHom x =
      Algebra.TensorProduct.rid X.integral.test.carrier (X.mixed m).test.carrier
        (X.mixed m).test.carrier ((P.coord i).baseChange (X.mixed m).test.carrier (e.val m)) := by
  obtain ⟨b, hb, _⟩ := P.trace_perfect (P.coord i)
  let f (m : {M : ℕ // N < M}) := coordOver (P.coord i) (e.val m)
  have hf : X.Compatible f := by
    intro m k h
    calc
      (X.transition m k h).toRingHom (f k) = X.transitionAlg m k h (f k) :=
        (X.transitionAlg_apply m k h (f k)).symm
      _ = coordOver (P.coord i)
          (Algebra.TensorProduct.map (X.transitionAlg m k h) (AlgHom.id _ E) (e.val k)) :=
        (coordOver_map (P.coord i) (X.transitionAlg m k h) (e.val k)).symm
      _ = f m := congrArg (coordOver (P.coord i)) (e.compatible m k h)
  obtain ⟨c, hc⟩ := X.trace_bound P b
  have hbound (m : {M : ℕ // N < M}) : BoundedAt D m.val c ((X.mixed m).coeff (f m)) := by
    dsimp only [f]
    rw [coordOver_eq_traceOver P i b hb]
    exact hc m _ (e.idem m)
  simpa only [f, coordOver_eq] using X.extend_bounded f hf c hbound

/-- Paper: Complete IV.1.4.2.2, p. 387. Restriction on the finite projective
algebra is injective, so identities can be checked on a closed band. -/
theorem finite_restriction_injective (E : Type u) [CommRing E] [Algebra X.integral.test.carrier E]
    [Module.Finite X.integral.test.carrier E] [Algebra.Etale X.integral.test.carrier E]
    (m : {M : ℕ // N < M}) :
    Function.Injective (fun x : E ↦ (1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] x) := by
  exact Algebra.TensorProduct.includeRight_injective (B := E) (X.res_injective m)

/-- Paper: Complete IV.1.4.2.2, p. 387. Unique extension of the idempotent
in the original finite étale algebra, with all its prescribed restrictions. -/
theorem extend_idempotent [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E] (e : X.MixedIdempotent E) :
    ∃! x : E, IsIdempotentElem x ∧
      ∀ m, (1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] x = e.val m := by
  obtain ⟨P⟩ := frame_nonempty X.integral.test.carrier E
  choose a ha using fun i ↦ (X.coordinate_extension P e i).exists
  let z := ∑ i, a i • P.vec i
  let ι (m : {M : ℕ // N < M}) :
      E →ₐ[X.integral.test.carrier] (X.mixed m).test.carrier ⊗[X.integral.test.carrier] E :=
    Algebra.TensorProduct.includeRight
  have hres (m : {M : ℕ // N < M}) : ι m z = e.val m := by
    change ι m (∑ i, a i • P.vec i) = e.val m
    rw [map_sum, ← reconstruct_over P (e.val m)]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← IsScalarTower.algebraMap_smul (A := (X.mixed m).test.carrier)]
    change (X.res m).toRingHom (a i) • ι m (P.vec i) =
      coordOver (P.coord i) (e.val m) • ι m (P.vec i)
    rw [ha i m, coordOver_eq]
  let m : {M : ℕ // N < M} := ⟨N + 1, Nat.lt_succ_self N⟩
  refine ⟨z, ⟨?_, hres⟩, fun x hx ↦ X.finite_restriction_injective E m
    ((hx.2 m).trans (hres m).symm)⟩
  apply X.finite_restriction_injective E m
  change ι m (z * z) = ι m z
  rw [map_mul, hres, (e.idem m).eq]

/-- Paper: Complete IV.1.4.2.2, p. 387. The summand remains of rank one by
connectedness of the integral chart. -/
theorem sheet_persists [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E] (x : E) (hx : IsIdempotentElem x) (m : {M : ℕ // N < M})
    (h : IsSheet (X.mixed m).test.carrier
      ((1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] x)) :
    IsSheet X.integral.test.carrier x := by
  let A := X.integral.test.carrier
  let R := (X.mixed m).test.carrier
  let ι : E →ₐ[A] R ⊗[A] E := Algebra.TensorProduct.includeRight
  obtain ⟨P⟩ := frame_nonempty A E
  refine ⟨hx, fun y ↦ ?_⟩
  have hmul : P.trace (y * x) • x = y * x := by
    apply X.finite_restriction_injective E m
    change ι (P.trace (y * x) • x) = ι (y * x)
    have h' := traceOver_sheet_mul P (show IsSheet R (ι x) from h) (ι y)
    rw [← map_mul] at h'
    have ht : P.traceOver R (ι (y * x)) = algebraMap A R (P.trace (y * x)) := by
      simpa only [ι, Algebra.TensorProduct.includeRight_apply, one_mul] using
        traceOver_tmul P (1 : R) (y * x)
    rw [ht, IsScalarTower.algebraMap_smul] at h'
    exact (map_smul ι _ _).trans h'
  refine ⟨P.trace (y * x), hmul, fun a ha ↦ X.res_injective m ?_⟩
  have hmap (c : A) (hc : c • x = y * x) :
      (X.res m).toRingHom c • ι x = ι y * ι x := by
    change (algebraMap A R c) • ι x = ι y * ι x
    rw [IsScalarTower.algebraMap_smul, ← map_smul, ← map_mul, hc]
  exact (h.2 (ι y)).unique (hmap a ha) (hmap _ hmul)

/-- Paper: Complete IV.1.4.2.2, p. 387. Reduction modulo the uniformizer
upstairs in the finite algebra. This uses π' even when π has higher order. -/
@[expose] def reductionIdeal (E : Type u) [CommRing E] [Algebra X.integral.test.carrier E] :
    Ideal E :=
  Ideal.span {algebraMap X.integral.test.carrier E X.integral.uniformizer}

section Uniformizer

private theorem uniformizer_mul_ne_one (a : X.integral.test.carrier) :
    X.integral.uniformizer * a ≠ 1 := by
  classical
  intro h
  let A := X.integral
  have hf := A.convolution A.uniformizer a 0
  have hs := hasSum_single (f := fun j ↦ A.coeff A.uniformizer j * A.coeff a (0 - j))
    (0 : exponents v.p) fun j hj ↦ by
      have hne : j.val ≠ 0 := fun h ↦ hj (Subtype.ext h)
      rw [A.uniformizer_coeff, ite_eq_right hne, zero_mul]
  have he := hs.unique hf
  dsimp only [A] at he
  simp only [h, X.integral.one, X.integral.uniformizer_coeff, ZeroMemClass.coe_zero,
    sub_zero, ite_true] at he
  have hv : Valued.v D.uniformizer * Valued.v (A.coeff a 0) = 1 := by
    rw [← Valued.v.map_mul, he, map_one]
  have hvπ : Valued.v D.uniformizer < 1 := by
    rw [D.normalized, WithZero.exp_lt_one_iff]
    decide
  exact (mul_lt_one_of_lt_of_le hvπ ((A.expands a).1 0)).ne hv

end Uniformizer

/-- Paper: Complete IV.1.4.2.2, p. 387. Two disjoint sheets remain distinct
on the special fibre of the extended annulus. -/
theorem distinct_reductions [Module.Finite X.integral.test.carrier E]
    [Algebra.Etale X.integral.test.carrier E] {x y : E} (hx : IsSheet X.integral.test.carrier x)
    (hy : IsSheet X.integral.test.carrier y) (hxy : x * y = 0) :
    Ideal.Quotient.mk (X.reductionIdeal E) x ≠ Ideal.Quotient.mk (X.reductionIdeal E) y := by
  let f := Ideal.Quotient.mk (X.reductionIdeal E)
  intro h
  have hzero : f x = 0 := by
    calc
      f x = f (y * y) := h.trans (congrArg f hy.1.eq.symm)
      _ = f y * f y := map_mul f _ _
      _ = f x * f y := congrArg (· * f y) h.symm
      _ = 0 := by rw [← map_mul, hxy, map_zero]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  obtain ⟨a, ha, _⟩ := hx.2 z
  have hscalar : (X.integral.uniformizer * a) • x = (1 : E) * x := by
    rw [mul_smul, ha, one_mul]
    calc
      X.integral.uniformizer • (z * x) =
          (z * algebraMap X.integral.test.carrier E X.integral.uniformizer) * x := by
        rw [Algebra.smul_def, ← mul_assoc, mul_comm _ z]
      _ = x := by rw [hz, hx.1.eq]
  exact uniformizer_mul_ne_one X a ((hx.2 1).unique hscalar (by rw [one_smul, one_mul]))

section ProductWitness

private theorem sheet_of_algEquiv {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S ≃ₐ[R] T) {e : S} (h : IsSheet R (f e)) : IsSheet R e := by
  refine ⟨f.injective (by rw [map_mul, h.1.eq]), fun x ↦ ?_⟩
  obtain ⟨a, ha, hu⟩ := h.2 (f x)
  exact ⟨a, f.injective (by simpa only [map_smul, map_mul] using ha), fun b hb ↦
    hu b (by simpa only [map_smul, map_mul] using congrArg f hb)⟩

private theorem sheet_prod_left (A : Type u) [CommRing A] : IsSheet A ((1, 0) : A × A) := by
  refine ⟨?_, fun x ↦ ⟨x.1, ?_, fun a ha ↦ ?_⟩⟩
  · show ((1, 0) : A × A) * (1, 0) = (1, 0)
    rw [Prod.mk_mul_mk, mul_one, mul_zero]
  · simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mul_def]
  · simpa only [Prod.fst_mul, Prod.smul_mk, smul_eq_mul, mul_one] using congrArg Prod.fst ha

end ProductWitness

/-- A two-sheeted split algebra simultaneously exercises the trace, extension,
rank and distinct-reduction conditions, with a nontrivial idempotent. -/
theorem idempotent_witness :
    let A := X.integral.test.carrier
    let E := A × A
    Module.Finite A E ∧ Algebra.Etale A E ∧
    ∃ (P : Frame A E) (e : X.MixedIdempotent E) (x y : E),
      P.trace x = 1 ∧ IsSheet A x ∧ IsSheet A y ∧ x * y = 0 ∧ x + y = 1 ∧
      (∀ m, (1 : (X.mixed m).test.carrier) ⊗ₜ[A] x = e.val m ∧
        IsSheet (X.mixed m).test.carrier (e.val m)) ∧
      Ideal.Quotient.mk (X.reductionIdeal E) x ≠ Ideal.Quotient.mk (X.reductionIdeal E) y := by
  classical
  dsimp only
  let A := X.integral.test.carrier
  let E := A × A
  let f : (Fin 2 → A) ≃ₐ[A] E :=
    { toEquiv := finTwoArrowEquiv A
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let : Algebra.Etale A E := Algebra.Etale.of_equiv f
  let x : E := (1, 0)
  let y : E := (0, 1)
  have hx : IsSheet A x := sheet_prod_left A
  let swap : E ≃ₐ[A] E :=
    { toRingEquiv := RingEquiv.prodComm
      map_smul' := fun _ _ ↦ rfl }
  have hy : IsSheet A y := sheet_of_algEquiv swap (sheet_prod_left A)
  let P : Frame A E :=
    { n := 2
      vec := fun i ↦ if i = 0 then x else y
      coord := fun i ↦ if i = 0 then LinearMap.fst A A A else LinearMap.snd A A A
      reconstruct := fun z ↦ by
        rcases z with ⟨a, b⟩
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h10,
          ite_eq_right h10, LinearMap.fst_apply, LinearMap.snd_apply]
        change (a * 1 + b * 0, a * 0 + b * 1) = (a, b)
        simp only [mul_one, mul_zero, add_zero, zero_add] }
  let e : X.MixedIdempotent E :=
    { val := fun _ ↦ (1 : _) ⊗ₜ[A] x
      idem := fun _ ↦ hx.1.map (Algebra.TensorProduct.includeRight (R := A))
      compatible := fun m k h ↦ by
        let g := X.transitionAlg m k h
        exact (Algebra.TensorProduct.map_tmul g (AlgHom.id A E) 1 x).trans
          (congrArg (fun r ↦ r ⊗ₜ[A] x) (map_one g)) }
  have hxy : x * y = 0 := by
    change ((1 : A) * 0, (0 : A) * 1) = (0, 0)
    simp only [mul_zero, zero_mul]
  refine ⟨inferInstance, inferInstance, P, e, x, y, ?_, hx, hy, hxy, ?_, ?_,
    X.distinct_reductions hx hy hxy⟩
  · simp [Frame.trace, P, Fin.sum_univ_two, x, y, Prod.mul_def]
  · simp [x, y, Prod.add_def, Prod.one_eq_mk]
  · intro m
    refine ⟨rfl, ?_⟩
    let R := (X.mixed m).test.carrier
    let rid := Algebra.TensorProduct.rid A R R
    let split : R ⊗[A] E ≃ₐ[R] R × R :=
      (Algebra.TensorProduct.prodRight A R R A A).trans (AlgEquiv.prodCongr rid rid)
    have hsplit : split (e.val m) = ((1, 0) : R × R) := by
      change (rid ((1 : R) ⊗ₜ[A] (1 : A)), rid ((1 : R) ⊗ₜ[A] (0 : A))) = (1, 0)
      simp only [rid, Algebra.TensorProduct.rid_tmul, one_smul, zero_smul]
    exact sheet_of_algEquiv split (hsplit.symm ▸ sheet_prod_left R)

end Exhaustion

end LocalChart

end Masullo.PartIV.Chapter1
