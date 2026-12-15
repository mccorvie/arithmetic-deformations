module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Masullo.PartII.Chapter3.Completed.ChartSubstitutions_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §3.1. Substitutions of charts, positions and precisions. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

namespace DiagonalChart

/-- Paper: ADIV Definition 3.1.3, p. 15. In the ring direction a refinement restricts the open
and retains the restrictions of all earlier generators. -/
structure Refines (C D : DiagonalChart f) : Prop where
  subset : D.U ≤ C.U
  members : ∀ v ∈ C.V, (X.presheaf.map (homOfLE subset).op) v ∈ D.V

/-- Paper: ADIV Definition 3.1.3, p. 15. A refinement is precisely an open inclusion
whose restriction map carries the source generators into the new generating set. -/
theorem refines_iff (C D : DiagonalChart f) :
    C.Refines D ↔ ∃ h : D.U ≤ C.U, ∀ v ∈ C.V,
      (X.presheaf.map (homOfLE h).op) v ∈ D.V :=
  ⟨fun ⟨h, hm⟩ => ⟨h, hm⟩, fun ⟨h, hm⟩ => ⟨h, hm⟩⟩

/-- Paper: ADIV Definition 3.1.3, p. 15. Every chart refines itself. -/
theorem refines_refl (C : DiagonalChart f) : C.Refines C where
  subset := le_rfl
  members v hv := by
    have hid : (homOfLE (le_rfl : C.U ≤ C.U)).op = 𝟙 (Opposite.op C.U) := rfl
    rw [hid, X.presheaf.map_id]
    exact hv

/-- Paper: ADIV Definition 3.1.3, p. 15. Refinements compose by restricting sections twice. -/
theorem Refines.trans {C D E : DiagonalChart f} (g : C.Refines D) (h : D.Refines E) :
    C.Refines E where
  subset := h.subset.trans g.subset
  members v hv := by
    have hcomp : (homOfLE (h.subset.trans g.subset)).op =
        (homOfLE g.subset).op ≫ (homOfLE h.subset).op := rfl
    rw [hcomp, X.presheaf.map_comp]
    exact h.members _ (g.members _ hv)

instance instChartPreorderSec3b : Preorder (DiagonalChart f) where
  le := Refines
  le_refl := refines_refl
  le_trans := fun _ _ _ => Refines.trans

variable {C D : DiagonalChart f} {a b : SimplexCategory}

/-- Paper: ADIV Definition 3.1.3, p. 15. Substitution on polynomial rings for a chart
refinement and an arbitrary order-preserving map of finite nonempty ordinals. -/
@[expose] def substitution (g : C.Refines D) (θ : a ⟶ b) :
    MvPolynomial (Fin (a.len+1) × C.V) A →ₐ[A] MvPolynomial (Fin (b.len+1) × D.V) A :=
  MvPolynomial.rename fun i =>
    (θ.toOrderHom i.1, ⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val, g.members _ i.2.property⟩)

variable (N : Normalization G)

section

private theorem openScalars_comp_res (g : C.Refines D) :
    (X.presheaf.map (homOfLE g.subset).op).hom.comp (openScalars f C.U) = openScalars f D.U := by
  ext x
  dsimp only [openScalars, RingHom.comp_apply]
  change ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE g.subset).op) x = _
  rw [← X.presheaf.map_comp]
  rfl

private theorem evaluation_comp_substitution (g : C.Refines D) (θ : a ⟶ b) :
    (D.evaluation b.len).comp (substitution g θ).toRingHom =
      (X.presheaf.map (homOfLE g.subset).op).hom.comp (C.evaluation a.len) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substitution, MvPolynomial.rename_C, evaluation, MvPolynomial.eval₂Hom_C]
    exact (DFunLike.congr_fun (openScalars_comp_res g) (Ideal.Quotient.mk G.I x)).symm
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substitution, MvPolynomial.rename_X, evaluation, MvPolynomial.eval₂Hom_X']

private theorem kernel_le_comap_substitution (g : C.Refines D) (θ : a ⟶ b) :
    C.kernel a.len ≤ (D.kernel b.len).comap (substitution g θ).toRingHom := by
  intro x hx
  rw [Ideal.mem_comap, kernel, RingHom.mem_ker]
  have h := DFunLike.congr_fun (evaluation_comp_substitution g θ) x
  simp only [RingHom.comp_apply] at h
  rw [h, RingHom.mem_ker.mp hx, map_zero]

private theorem adams_algebraMap_poly {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (n : ℕ) (x : A) :
    L.lambda.adams n (algebraMap A P x) = algebraMap A P (G.lambda.adams n x) := by
  simp only [TauCeti.PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
  rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, L.map_lambda]

private theorem substitution_comm_adams (g : C.Refines D) (θ : a ⟶ b) {n : ℕ} (hn : n ≠ 0) :
    (substitution g θ).toRingHom.comp ((C.polynomialLambda a.len N).special.adamsRingHom hn) =
      ((D.polynomialLambda b.len N).special.adamsRingHom hn).comp (substitution g θ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
    change substitution g θ ((C.polynomialLambda a.len N).lambda.adams n (algebraMap A _ x)) =
      (D.polynomialLambda b.len N).lambda.adams n (substitution g θ (algebraMap A _ x))
    rw [adams_algebraMap_poly, AlgHom.commutes, AlgHom.commutes, adams_algebraMap_poly]
  · intro i
    let n' : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
    have hC := (C.lambda_exists a.len N).exists.choose_spec n' i
    have hD := (D.lambda_exists b.len N).exists.choose_spec n'
      (θ.toOrderHom i.1, ⟨(X.presheaf.map (homOfLE g.subset).op) i.2.val, g.members _ i.2.property⟩)
    change substitution g θ ((C.polynomialLambda a.len N).lambda.adams n'.val (MvPolynomial.X i)) =
      (D.polynomialLambda b.len N).lambda.adams n'.val (substitution g θ (MvPolynomial.X i))
    rw [polynomialLambda, polynomialLambda, hC, map_pow, substitution, MvPolynomial.rename_X, hD]

private theorem algHom_preserves_primeDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) (p : Nat.Primes) :
    N.primeDenoms P₁ p ≤ (N.primeDenoms P₂ p).comap φ.toRingHom := by
  rw [Normalization.primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₂ p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    exact (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
      (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem algHom_preserves_allDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) :
    N.allDenoms P₁ ≤ (N.allDenoms P₂).comap φ.toRingHom := by
  rintro _ ⟨d, hd, rfl⟩
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change φ (algebraMap A P₁ d) ∈ N.allDenoms P₂
  rw [AlgHom.commutes]
  exact ⟨d, hd, rfl⟩

private theorem prime_local_cast_isUnit_local {P : Type u} [CommRing P] [Algebra A P]
    (p : Nat.Primes) : IsUnit (p.val : Localization (N.primeDenoms P p)) := by
  rw [← map_natCast (algebraMap P (Localization (N.primeDenoms P p)))]
  exact IsLocalization.map_units (M := N.primeDenoms P p) _
    ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p) (Submonoid.mem_powers _)⟩

private theorem fraction_mul_denom_local {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (p : Nat.Primes) (x : P) :
    N.fraction L p x * algebraMap P _ (algebraMap A P (N.d p)) =
      algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val x) := by
  rw [Normalization.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

private theorem int_cast_regular (N : Normalization G) (m : ℤ) (hm : m ≠ 0) :
    IsLeftRegular (m : A) := by
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hdetect (x : A) (hx : (m : A) * x = 0) : x ∈ G.I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hzm : m • Ideal.Quotient.mk G.I x = 0 := by
      rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk G.I) m, ← map_mul, hx, map_zero]
    have hnm : m.natAbs • Ideal.Quotient.mk G.I x = 0 := by
      rcases Int.natAbs_eq m with hpos | hneg
      · rwa [hpos, natCast_zsmul] at hzm
      · rw [hneg, neg_zsmul, neg_eq_zero, natCast_zsmul] at hzm
        exact hzm
    exact (nsmul_eq_zero_iff_right (Int.natAbs_ne_zero.mpr hm)).mp hnm
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx => ?_
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact Ideal.mem_bot.mp (hI ▸ hdetect x hx)
  apply N.complete.toIsHausdorff.haus x
  have hs (n : ℕ) : x ∈ G.I ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
      rcases ih with ⟨y, rfl⟩
      have hy : (m : A) * y = 0 := by
        apply (hh.pow n).mul_left_eq_zero_iff.mp
        rwa [← mul_assoc, mul_comm (h ^ n), mul_assoc]
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hI ▸ hdetect y hy)
      exact ⟨z, by rw [pow_succ, mul_assoc]⟩
  intro n
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hs n

private theorem denoms_regular : ∀ d ∈ N.denoms, IsLeftRegular d := by
  have hle : N.denoms ≤ nonZeroDivisors A := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rw [Submonoid.map_le_iff_le_comap]
      intro m hm
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_left]
      exact isLeftRegular_iff_right_eq_zero_of_mul.mp
        (int_cast_regular N m (mem_nonZeroDivisors_iff_ne_zero.mp hm))
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_left]
      exact isLeftRegular_iff_right_eq_zero_of_mul.mp (N.denom_regular p j)
  intro d hd
  exact isLeftRegular_iff_right_eq_zero_of_mul.mpr (mem_nonZeroDivisors_iff_left.mp (hle hd))

private theorem isLeftRegular_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {r : R} (hr : IsLeftRegular r) : IsLeftRegular (algebraMap R S r) := by
  have hreg : IsSMulRegular R r := hr
  exact IsSMulRegular.of_flat (S := S) hreg

private theorem isLeftRegular_poly_C {σ : Type*} {r : A} (hr : IsLeftRegular r) :
    IsLeftRegular (MvPolynomial.C r : MvPolynomial σ A) := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun p hp => ?_
  ext m
  have h := congrArg (fun q : MvPolynomial σ A => q.coeff m) hp
  rw [MvPolynomial.coeff_C_mul] at h
  exact (isLeftRegular_iff_right_eq_zero_of_mul.mp hr) (p.coeff m)
    (h.trans (show (0 : MvPolynomial σ A).coeff m = 0 from Finsupp.zero_apply))

private theorem adicEnvelope_hom_ext {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (K : Ideal P)
    (hP_reg : ∀ h : A, IsLeftRegular h → IsLeftRegular (algebraMap A P h))
    {R : Type*} [CommRing R]
    (τ₁ τ₂ : AdicCompletion (N.fractionIdeal L K) (N.fractions L K) →+* R)
    (hpoly : τ₁.comp (algebraMap P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))) =
      τ₂.comp (algebraMap P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))))
    (hdenoms : ∀ d ∈ N.denoms, IsLeftRegular
      (τ₁ (algebraMap P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K)) (algebraMap A P d))))
    (hI : ∀ h : A, G.I = Ideal.span {h} → IsLeftRegular h →
      ∀ r₁ r₂ : R, (∀ n : ℕ, ∃ y : R, r₁ - r₂ =
        τ₁ (algebraMap P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))
          (algebraMap A P h)) ^ n * y) → r₁ = r₂) :
    τ₁ = τ₂ := by
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  have hA : ∀ x : A, τ₁ (algebraMap P (AdicCompletion J F) (algebraMap A P x)) =
      τ₂ (algebraMap P (AdicCompletion J F) (algebraMap A P x)) :=
    fun x => DFunLike.congr_fun hpoly (algebraMap A P x)
  have hF : ∀ z : F, τ₁ (AdicCompletion.of J F z) = τ₂ (AdicCompletion.of J F z) := by
    intro z
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective (N.allDenoms P) z.val
    obtain ⟨d, hd, hds⟩ := s.property
    have hmul_loc : algebraMap P (Localization (N.allDenoms P)) s.val * z.val =
        algebraMap P (Localization (N.allDenoms P)) p := by
      rw [← hs]
      exact IsLocalization.mk'_spec' (Localization (N.allDenoms P)) p s
    have hmul_F : algebraMap P F (algebraMap A P d) * z = algebraMap P F p := by
      apply Subtype.ext
      change algebraMap P (Localization (N.allDenoms P)) (algebraMap A P d) * z.val =
        algebraMap P (Localization (N.allDenoms P)) p
      rwa [show algebraMap A P d = s.val from hds]
    have hmul_E : algebraMap P (AdicCompletion J F) (algebraMap A P d) * AdicCompletion.of J F z =
        algebraMap P (AdicCompletion J F) p := by
      change algebraMap F (AdicCompletion J F) (algebraMap P F (algebraMap A P d)) *
          algebraMap F (AdicCompletion J F) z =
        algebraMap F (AdicCompletion J F) (algebraMap P F p)
      rw [← map_mul, hmul_F]
    apply (hdenoms d hd)
    dsimp only
    calc
      τ₁ (algebraMap P (AdicCompletion J F) (algebraMap A P d)) * τ₁ (AdicCompletion.of J F z)
          = τ₁ (algebraMap P (AdicCompletion J F) (algebraMap A P d) * AdicCompletion.of J F z) :=
            (map_mul _ _ _).symm
      _ = τ₁ (algebraMap P (AdicCompletion J F) p) := congrArg τ₁ hmul_E
      _ = τ₂ (algebraMap P (AdicCompletion J F) p) := DFunLike.congr_fun hpoly p
      _ = τ₂ (algebraMap P (AdicCompletion J F) (algebraMap A P d) * AdicCompletion.of J F z) :=
            congrArg τ₂ hmul_E.symm
      _ = τ₂ (algebraMap P (AdicCompletion J F) (algebraMap A P d)) * τ₂ (AdicCompletion.of J F z) :=
            map_mul _ _ _
      _ = τ₁ (algebraMap P (AdicCompletion J F) (algebraMap A P d)) * τ₂ (AdicCompletion.of J F z) := by
            rw [hA d]
  ext x
  rcases N.principal with hbot | ⟨h, hh, hI_eq⟩
  · have hJ : J = ⊥ := by
      simp only [J, Normalization.fractionIdeal, hbot, Ideal.map_bot]
    induction x using AdicCompletion.induction_on with
    | _ s =>
      have heq : AdicCompletion.mk J F s = AdicCompletion.of J F (s.val 1) := by
        apply AdicCompletion.ext_evalₐ
        intro n
        cases n with
        | zero =>
          rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_of, Ideal.Quotient.eq,
            pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top
        | succ k =>
          rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_of]
          have h1 := Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk J (Nat.succ_pos k) s)
          have hJ1 : J ^ 1 = ⊥ := by rw [pow_one, hJ]
          rw [hJ1, Ideal.mem_bot, sub_eq_zero] at h1
          rw [h1]
      rw [heq]
      exact hF (s.val 1)
  · let hF_el : F := algebraMap P F (algebraMap A P h)
    have hJ : J = Ideal.span {hF_el} := by
      simp only [J, Normalization.fractionIdeal, hI_eq, Ideal.map_span, Set.image_singleton, hF_el]
      rfl
    have hJpow (m : ℕ) : J ^ m = Ideal.span {hF_el ^ m} := by
      rw [hJ, Ideal.span_singleton_pow]
    have hhF : IsLeftRegular hF_el := by
      have hhP : IsLeftRegular (algebraMap A P h) := hP_reg h hh
      have hhLoc : IsLeftRegular (algebraMap P (Localization (N.allDenoms P)) (algebraMap A P h)) :=
        IsSMulRegular.of_isLocalization (S := Localization (N.allDenoms P)) (N.allDenoms P) hhP
      refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun z hz => Subtype.ext ?_
      apply (isLeftRegular_iff_right_eq_zero_of_mul.mp hhLoc)
      have hval := congrArg Subtype.val hz
      simpa only [hF_el, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] using hval
    apply hI h hI_eq hh (τ₁ x) (τ₂ x)
    intro n
    induction x using AdicCompletion.induction_on with
    | _ s =>
      have hdiv (k : ℕ) : ∃ q : F, s.val (k + n) - s.val n = hF_el ^ n * q := by
        have hmk := Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk J (Nat.le_add_left n k) s)
        rw [hJpow n, Ideal.mem_span_singleton] at hmk
        exact hmk
      choose q hq using hdiv
      have hqc : ∀ {k l : ℕ}, k ≤ l → q k ≡ q l [SMOD (J ^ k • ⊤ : Submodule F F)] := by
        intro k l hkl
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hJpow k, Ideal.mem_span_singleton]
        have hmk := Ideal.Quotient.eq.mp
          (AdicCompletion.Ideal.mk_eq_mk J (Nat.add_le_add_right hkl n) s)
        rw [hJpow (k + n), Ideal.mem_span_singleton] at hmk
        obtain ⟨r, hr⟩ := hmk
        have hmul : hF_el ^ n * (q l - q k) = hF_el ^ n * (hF_el ^ k * r) := by
          calc
            hF_el ^ n * (q l - q k) = (hF_el ^ n * q l) - (hF_el ^ n * q k) := mul_sub _ _ _
            _ = (s.val (l + n) - s.val n) - (s.val (k + n) - s.val n) := by rw [← hq l, ← hq k]
            _ = s.val (l + n) - s.val (k + n) := sub_sub_sub_cancel_right _ _ _
            _ = hF_el ^ (k + n) * r := hr
            _ = hF_el ^ n * (hF_el ^ k * r) := by rw [pow_add, mul_comm (hF_el ^ k), mul_assoc]
        have hqlk : q l - q k = hF_el ^ k * r := (hhF.pow n) hmul
        exact ⟨-r, by rw [mul_neg, ← hqlk, neg_sub]⟩
      let b : AdicCompletion J F := AdicCompletion.mk J F ⟨q, hqc⟩
      have hdecomp : AdicCompletion.mk J F s =
          AdicCompletion.of J F (s.val n) +
            algebraMap P (AdicCompletion J F) (algebraMap A P h) ^ n * b := by
        apply AdicCompletion.ext_evalₐ
        intro m
        have halg : algebraMap P (AdicCompletion J F) (algebraMap A P h) =
            AdicCompletion.of J F hF_el := rfl
        have hb : AdicCompletion.evalₐ J m b = Ideal.Quotient.mk (J ^ m) (q m) :=
          AdicCompletion.evalₐ_mk J m ⟨q, hqc⟩
        rw [map_add, map_mul, map_pow, halg, AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_of,
          AdicCompletion.evalₐ_of, hb, ← map_pow, ← map_mul, ← map_add]
        have hsum : s.val n + hF_el ^ n * q m = s.val (m + n) := by
          rw [← hq m, add_sub_cancel]
        rw [hsum]
        exact (AdicCompletion.Ideal.mk_eq_mk J (Nat.le_add_right m n) s).symm
      refine ⟨τ₁ b - τ₂ b, ?_⟩
      rw [hdecomp, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hF (s.val n), hA h,
        add_sub_add_left_eq_sub, mul_sub]

private theorem envelope_hom_ext {R : Type*} [CommRing R]
    (C : DiagonalChart f) (a : ℕ)
    (τ₁ τ₂ : C.envelope a N →+* R)
    (hpoly : τ₁.comp (C.polynomialMap a N) = τ₂.comp (C.polynomialMap a N))
    (hdenoms : ∀ d ∈ N.denoms, IsLeftRegular (τ₁ (algebraMap A (C.envelope a N) d)))
    (hI : ∀ h : A, G.I = Ideal.span {h} → IsLeftRegular h →
      ∀ r₁ r₂ : R, (∀ n : ℕ, ∃ y : R, r₁ - r₂ = τ₁ (algebraMap A (C.envelope a N) h) ^ n * y) →
        r₁ = r₂) :
    τ₁ = τ₂ :=
  adicEnvelope_hom_ext N (C.polynomialLambda a N) (C.kernel a)
    (fun _ hh => isLeftRegular_poly_C hh) τ₁ τ₂ hpoly hdenoms hI

private theorem adicEnvelope_hausdorff_span {P : Type u} [CommRing P] [Algebra A P]
    (L : LambdaAlgebra G P) (K : Ideal P)
    (h : A) (hI_eq : G.I = Ideal.span {h})
    (r₁ r₂ : AdicCompletion (N.fractionIdeal L K) (N.fractions L K))
    (hdiv : ∀ n : ℕ, ∃ y : AdicCompletion (N.fractionIdeal L K) (N.fractions L K),
      r₁ - r₂ = algebraMap P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))
        (algebraMap A P h) ^ n * y) :
    r₁ = r₂ := by
  let F := N.fractions L K
  let J := N.fractionIdeal L K
  apply AdicCompletion.ext_evalₐ (I := J)
  intro n
  obtain ⟨y, hy⟩ := hdiv n
  have hzero : AdicCompletion.evalₐ J n (r₁ - r₂) = 0 := by
    rw [hy, map_mul, map_pow]
    have hmem : algebraMap P F (algebraMap A P h) ∈ J := by
      simp only [J, Normalization.fractionIdeal, hI_eq, Ideal.map_span, Set.image_singleton]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hpow : AdicCompletion.evalₐ J n (AdicCompletion.of J F (algebraMap P F (algebraMap A P h))) ^ n = 0 := by
      rw [AdicCompletion.evalₐ_of, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hmem n
    change (AdicCompletion.evalₐ J n (AdicCompletion.of J F (algebraMap P F (algebraMap A P h)))) ^ n *
      AdicCompletion.evalₐ J n y = 0
    rw [hpow, zero_mul]
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private theorem substitution_map_primeFractions (g : C.Refines D) (θ : a ⟶ b) (p : Nat.Primes) :
    ∀ z ∈ N.primeFractions (C.polynomialLambda a.len N) (C.kernel a.len) p,
      IsLocalization.map (Localization (N.primeDenoms _ p)) (substitution g θ).toRingHom
        (algHom_preserves_primeDenoms N (substitution g θ) p) z ∈
        N.primeFractions (D.polynomialLambda b.len N) (D.kernel b.len) p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set P₁ := MvPolynomial (Fin (a.len + 1) × {v // v ∈ C.V}) A
  set P₂ := MvPolynomial (Fin (b.len + 1) × {v // v ∈ D.V}) A
  set L₁ := C.polynomialLambda a.len N
  set L₂ := D.polynomialLambda b.len N
  set σ := substitution g θ
  set hpres := algHom_preserves_primeDenoms N σ p
  set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
    IsLocalization.map _ σ.toRingHom hpres
  have hcoeff₁ (x : P₁) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₁ p)) _ _
          (N.localizedDelta L₁ p) (algebraMap P₁ _ x) =
        algebraMap P₁ _ (L₁.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₁ p).exists.choose_spec x).symm
  have hcoeff₂ (x : P₂) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₂ p)) _ _
          (N.localizedDelta L₂ p) (algebraMap P₂ _ x) =
        algebraMap P₂ _ (L₂.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₂ p).exists.choose_spec x).symm
  have hdelta : ∀ z, σp ((N.localizedDelta L₁ p).delta z) =
      (N.localizedDelta L₂ p).delta (σp z) := by
    let _ := N.localizedDelta L₁ p
    let _ := N.localizedDelta L₂ p
    have hf := (TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
      (prime_local_cast_isUnit_local (P := P₂) N p).isRegular σp).mpr (by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply]
        rw [hcoeff₁ x, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres, hcoeff₂]
        have had := DFunLike.congr_fun (substitution_comm_adams N g θ p.property.ne_zero) x
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
        exact congrArg (algebraMap P₂ _) had)
    exact hf.map_delta
  have hfrac (x : P₁) : σp (N.fraction L₁ p x) = N.fraction L₂ p (σ x) := by
    have hu : IsUnit (algebraMap P₂ (Localization (N.primeDenoms P₂ p)) (algebraMap A P₂ (N.d p))) :=
      IsLocalization.map_units (M := N.primeDenoms P₂ p) _
        ⟨_, (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
          (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    apply hu.isRegular.right
    dsimp only
    have h1 := congrArg σp (fraction_mul_denom_local N L₁ p x)
    rw [map_mul, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres] at h1
    have had := DFunLike.congr_fun (substitution_comm_adams N g θ p.property.ne_zero) x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h1
    rw [h1, had, fraction_mul_denom_local N L₂ p (σ x)]
  have hle_adjoin : Algebra.adjoin P₂ (σp '' (N.primeFractions L₁ (C.kernel a.len) p : Set _)) ≤
      N.primeFractions L₂ (D.kernel b.len) p := by
    rw [Normalization.primeFractions]
    refine le_sInf ?_
    rintro T ⟨hTfrac, hTdelta⟩
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    let B : Subalgebra P₁ (Localization (N.primeDenoms P₁ p)) :=
      { (T.toSubring.comap σp) with
        algebraMap_mem' := fun x => by
          change σp (algebraMap P₁ _ x) ∈ T
          rw [IsLocalization.map_eq hpres]
          exact T.algebraMap_mem _ }
    have hB : N.primeFractions L₁ (C.kernel a.len) p ≤ B := by
      rw [Normalization.primeFractions]
      refine sInf_le ⟨?_, ?_⟩
      · intro x hx
        change σp (N.fraction L₁ p x) ∈ T
        rw [hfrac x]
        exact hTfrac (σ x) (kernel_le_comap_substitution g θ hx)
      · intro y hy
        change σp ((N.localizedDelta L₁ p).delta y) ∈ T
        rw [hdelta y]
        exact hTdelta (σp y) hy
    exact hB hz
  intro z hz
  exact hle_adjoin (Algebra.subset_adjoin ⟨z, hz, rfl⟩)

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Substitution induces the map on actual fraction
algebras and their I-adic completions, determined there by the polynomial map. -/
theorem envelopeMap_exists [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    ∃! k : C.envelope a.len N →ₐ[A] D.envelope b.len N,
      k.toRingHom.comp (C.polynomialMap a.len N) =
        (D.polynomialMap b.len N).comp (substitution g θ).toRingHom := by
  set P₁ := MvPolynomial (Fin (a.len + 1) × {v // v ∈ C.V}) A
  set P₂ := MvPolynomial (Fin (b.len + 1) × {v // v ∈ D.V}) A
  set L₁ := C.polynomialLambda a.len N
  set L₂ := D.polynomialLambda b.len N
  set K₁ := C.kernel a.len
  set K₂ := D.kernel b.len
  set F₁ := N.fractions L₁ K₁
  set F₂ := N.fractions L₂ K₂
  set J₁ := N.fractionIdeal L₁ K₁
  set J₂ := N.fractionIdeal L₂ K₂
  set σ := substitution g θ
  set hall := algHom_preserves_allDenoms N σ
  set σall : Localization (N.allDenoms P₁) →+* Localization (N.allDenoms P₂) :=
    IsLocalization.map _ σ.toRingHom hall
  have hmemF : ∀ z ∈ F₁, σall z ∈ F₂ := by
    let B : Subalgebra P₁ (Localization (N.allDenoms P₁)) :=
      { (F₂.toSubring.comap σall) with
        algebraMap_mem' := fun x => by
          change σall (algebraMap P₁ _ x) ∈ F₂
          rw [IsLocalization.map_eq hall]
          exact F₂.algebraMap_mem _ }
    have hle : F₁ ≤ B := by
      rw [show F₁ = Algebra.adjoin P₁ _ from rfl]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, ⟨p, rfl⟩, z, hz, rfl⟩
      change σall (N.includeLocalization p z) ∈ F₂
      set hpres := algHom_preserves_primeDenoms N σ p
      set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
        IsLocalization.map _ σ.toRingHom hpres
      have hcomm : σall.comp (N.includeLocalization (P := P₁) p) =
          (N.includeLocalization (P := P₂) p).comp σp := by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, Normalization.includeLocalization]
        rw [IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq hall,
          IsLocalization.map_eq hpres, IsLocalization.map_eq (N.primeDenoms_le p)]
        rfl
      rw [show σall (N.includeLocalization p z) = N.includeLocalization p (σp z) from
        DFunLike.congr_fun hcomm z]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
        ⟨p, σp z, substitution_map_primeFractions N g θ p z hz, rfl⟩)
    exact fun z hz => hle hz
  let σF : F₁ →+* F₂ :=
    { toFun := fun z => ⟨σall z.val, hmemF z.val z.property⟩
      map_one' := Subtype.ext (map_one σall)
      map_mul' := fun x y => Subtype.ext (map_mul σall x.val y.val)
      map_zero' := Subtype.ext (map_zero σall)
      map_add' := fun x y => Subtype.ext (map_add σall x.val y.val) }
  have hσF_poly : σF.comp (algebraMap P₁ F₁) = (algebraMap P₂ F₂).comp σ.toRingHom := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact IsLocalization.map_eq hall x
  have hJ_map : J₁.map σF ≤ J₂ := by
    simp only [J₁, J₂, Normalization.fractionIdeal, Ideal.map_map]
    have hcomp : σF.comp ((algebraMap P₁ F₁).comp (algebraMap A P₁)) =
        (algebraMap P₂ F₂).comp (algebraMap A P₂) := by
      rw [← RingHom.comp_assoc, hσF_poly, RingHom.comp_assoc]
      congr 1
      exact RingHom.ext fun x => σ.commutes x
    rw [hcomp]
  have hJ_pow (n : ℕ) : J₁ ^ n ≤ (J₂ ^ n).comap σF := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJ_map n
  let kAdic : AdicCompletion J₁ F₁ →+* AdicCompletion J₂ F₂ :=
    AdicCompletion.liftRingHom J₂
      (fun n => (Ideal.quotientMap (J₂ ^ n) σF (hJ_pow n)).comp (AdicCompletion.evalₐ J₁ n).toRingHom)
      (fun {m n} hle => by
        refine RingHom.ext fun x => ?_
        induction x using AdicCompletion.induction_on with
        | _ s =>
          have hn : AdicCompletion.evalₐ J₁ n (AdicCompletion.mk J₁ F₁ s) =
              Ideal.Quotient.mk (J₁ ^ n) (s.val n) := AdicCompletion.evalₐ_mk J₁ n s
          have hm : AdicCompletion.evalₐ J₁ m (AdicCompletion.mk J₁ F₁ s) =
              Ideal.Quotient.mk (J₁ ^ m) (s.val m) := AdicCompletion.evalₐ_mk J₁ m s
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            Ideal.Quotient.factorPow]
          rw [hn, hm, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]
          have hmk := AdicCompletion.Ideal.mk_eq_mk J₁ hle s
          have hmap := congrArg (Ideal.quotientMap (J₂ ^ m) σF (hJ_pow m)) hmk
          simpa only [Ideal.quotientMap_mk] using hmap)
  have hk_poly : kAdic.comp (algebraMap P₁ (AdicCompletion J₁ F₁)) =
      (algebraMap P₂ (AdicCompletion J₂ F₂)).comp σ.toRingHom := by
    refine RingHom.ext fun x => AdicCompletion.ext_evalₐ (I := J₂) fun n => ?_
    change AdicCompletion.evalₐ J₂ n (kAdic (AdicCompletion.of J₁ F₁ (algebraMap P₁ F₁ x))) =
      AdicCompletion.evalₐ J₂ n (AdicCompletion.of J₂ F₂ (algebraMap P₂ F₂ (σ x)))
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have h1 : AdicCompletion.evalₐ J₁ n (AdicCompletion.of J₁ F₁ (algebraMap P₁ F₁ x)) =
        Ideal.Quotient.mk (J₁ ^ n) (algebraMap P₁ F₁ x) := AdicCompletion.evalₐ_of J₁ n _
    have h2 : AdicCompletion.evalₐ J₂ n (AdicCompletion.of J₂ F₂ (algebraMap P₂ F₂ (σ x))) =
        Ideal.Quotient.mk (J₂ ^ n) (algebraMap P₂ F₂ (σ x)) := AdicCompletion.evalₐ_of J₂ n _
    rw [h1, h2, Ideal.quotientMap_mk]
    exact congrArg (Ideal.Quotient.mk (J₂ ^ n)) (DFunLike.congr_fun hσF_poly x)
  let k : C.envelope a.len N →ₐ[A] D.envelope b.len N :=
    { kAdic with
      commutes' := fun x => by
        change kAdic (algebraMap P₁ (AdicCompletion J₁ F₁) (algebraMap A P₁ x)) =
          algebraMap P₂ (AdicCompletion J₂ F₂) (algebraMap A P₂ x)
        rw [show kAdic (algebraMap P₁ (AdicCompletion J₁ F₁) (algebraMap A P₁ x)) =
            algebraMap P₂ (AdicCompletion J₂ F₂) (σ (algebraMap A P₁ x)) from
          DFunLike.congr_fun hk_poly (algebraMap A P₁ x), σ.commutes x] }
  refine ⟨k, hk_poly, fun k' hk' => ?_⟩
  have : Module.Flat A (D.envelope b.len N) := D.envelope_flat b.len N
  apply AlgHom.toRingHom_injective
  apply envelope_hom_ext N C a.len k'.toRingHom k.toRingHom (hk'.trans hk_poly.symm)
  · intro d hd
    have hcomm : k'.toRingHom (algebraMap A (C.envelope a.len N) d) =
        algebraMap A (D.envelope b.len N) d := k'.commutes d
    rw [hcomm]
    exact isLeftRegular_of_flat (denoms_regular N d hd)
  · intro h hI_eq _ r₁ r₂ hdiv
    apply adicEnvelope_hausdorff_span N L₂ K₂ h hI_eq r₁ r₂
    intro n
    obtain ⟨y, hy⟩ := hdiv n
    refine ⟨y, ?_⟩
    have hcomm : k'.toRingHom (algebraMap A (C.envelope a.len N) h) =
        algebraMap A (D.envelope b.len N) h := k'.commutes h
    rwa [hcomm] at hy

/-- Paper: ADIV Definition 3.1.3, p. 15. The map on Adams envelopes in the ring direction. -/
@[expose] def envelopeMap [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :=
  (envelopeMap_exists N g θ).exists.choose

section

open scoped TensorProduct

private theorem envelopeMap_comp_polynomialMap [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    (envelopeMap N g θ).toRingHom.comp (C.polynomialMap a.len N) =
      (D.polynomialMap b.len N).comp (substitution g θ).toRingHom :=
  (envelopeMap_exists N g θ).exists.choose_spec

private theorem denom_residue_local (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  rw [Normalization.denom]
  induction j with
  | zero => exact N.residue p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmem : (G.phi p)^[k] (N.d p) - (p.val : A) ∈ G.I :=
      Ideal.Quotient.eq.mp (ih.trans (map_natCast (Ideal.Quotient.mk G.I) p.val).symm)
    have hphi := Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) hmem
    rw [Ideal.mem_comap] at hphi
    change G.phi p ((G.phi p)^[k] (N.d p) - (p.val : A)) ∈ G.I at hphi
    rw [map_sub, map_natCast] at hphi
    exact (Ideal.Quotient.eq.mpr hphi).trans (map_natCast (Ideal.Quotient.mk G.I) p.val)

private theorem mem_kernel_of_mem_I (D : DiagonalChart f) (b : ℕ) {x : A} (hx : x ∈ G.I) :
    algebraMap A (MvPolynomial (Fin (b + 1) × {v // v ∈ D.V}) A) x ∈ D.kernel b := by
  rw [kernel, RingHom.mem_ker, evaluation, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private theorem polynomialJet_denoms_isUnit (D : DiagonalChart f) (b : ℕ) (r : ℕ+) :
    ∀ d ∈ N.denoms, IsUnit (D.polynomialJet b r (algebraMap A _ d)) := by
  let P := MvPolynomial (Fin (b + 1) × {v // v ∈ D.V}) A
  let jet := ℚ ⊗[ℤ] (P ⧸ D.kernel b ^ r.val)
  let φ : A →+* jet := (D.polynomialJet b r).comp (algebraMap A P)
  have hle : N.denoms ≤ (IsUnit.submonoid jet).comap φ := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rw [Submonoid.map_le_iff_le_comap]
      intro m hm
      rw [Submonoid.mem_comap, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      change IsUnit (φ (m : A))
      rw [map_intCast]
      have hq : IsUnit (m : ℚ) :=
        isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm))
      simpa only [map_intCast] using
        hq.map (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] jet).toRingHom
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      rw [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      have hdiff : N.denom p j - (p.val : A) ∈ G.I :=
        Ideal.Quotient.eq.mp ((denom_residue_local N p j).trans
          (map_natCast (Ideal.Quotient.mk G.I) p.val).symm)
      have hker : algebraMap A P (N.denom p j - (p.val : A)) ∈ D.kernel b :=
        mem_kernel_of_mem_I D b hdiff
      have hnil : IsNilpotent (φ (N.denom p j - (p.val : A))) := by
        refine ⟨r.val, ?_⟩
        dsimp only [φ, RingHom.comp_apply, polynomialJet]
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hker r.val),
          map_zero]
      have hu : IsUnit (φ (p.val : A)) := by
        rw [map_natCast]
        have hq : IsUnit (p.val : ℚ) :=
          isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
        simpa only [map_natCast] using
          hq.map (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] jet).toRingHom
      have hadd : φ (N.denom p j) = φ (N.denom p j - (p.val : A)) + φ (p.val : A) := by
        rw [← map_add, sub_add_cancel]
      rw [hadd]
      exact hnil.isUnit_add_right_of_commute hu (Commute.all _ _)
  intro d hd
  exact hle hd

end

/-- Paper: ADIV Definition 3.1.3, p. 15. Substitutions descend as both precisions decrease. -/
theorem precision_map [Smooth f] (g : C.Refines D) (θ : a ⟶ b) {m r m' r' : ℕ+}
    (hm : m' ≤ m) (hr : r' ≤ r) :
    C.precisionIdeal a.len N m r ≤ (D.precisionIdeal b.len N m' r').comap
      (envelopeMap N g θ).toRingHom := by
  let k := envelopeMap N g θ
  have hle_prec : D.precisionIdeal b.len N m r ≤ D.precisionIdeal b.len N m' r' :=
    D.precisionIdeal_le b.len N hm hr
  refine le_trans ?_ (Ideal.comap_mono hle_prec)
  rw [← Ideal.map_le_iff_le_comap, precisionIdeal, Ideal.map_sup, precisionIdeal]
  refine sup_le ?_ ?_
  · rw [Ideal.map_map]
    have hcomp : k.toRingHom.comp (algebraMap A (C.envelope a.len N)) =
        algebraMap A (D.envelope b.len N) := RingHom.ext fun x => k.commutes x
    rw [hcomp]
    exact le_sup_left
  · refine le_trans ?_ le_sup_right
    rw [weightedIdeal, weightedIdeal, Ideal.map_mul, Ideal.map_map]
    have hcomp : k.toRingHom.comp (algebraMap A (C.envelope a.len N)) =
        algebraMap A (D.envelope b.len N) := RingHom.ext fun x => k.commutes x
    rw [hcomp]
    refine Ideal.mul_mono le_rfl ?_
    rw [Ideal.map_le_iff_le_comap]
    let σ := substitution g θ
    have hKpow : C.kernel a.len ^ r.val ≤ (D.kernel b.len ^ r.val).comap σ.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (kernel_le_comap_substitution g θ))
        r.val
    let σq := Ideal.quotientMap (D.kernel b.len ^ r.val) σ.toRingHom hKpow
    let σjet := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) σq.toIntAlgHom).toRingHom
    have hσjet : σjet.comp (C.polynomialJet a.len r) = (D.polynomialJet b.len r).comp σ.toRingHom := by
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, polynomialJet, σjet, σq, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, RingHom.toIntAlgHom_coe,
        Ideal.quotientMap_mk]
    let τ₁ := (D.rationalJet b.len N r).comp k.toRingHom
    let τ₂ := σjet.comp (C.rationalJet a.len N r)
    have hτ_eq : τ₁ = τ₂ := by
      apply envelope_hom_ext N C a.len τ₁ τ₂
      · calc
          τ₁.comp (C.polynomialMap a.len N)
              = (D.rationalJet b.len N r).comp (k.toRingHom.comp (C.polynomialMap a.len N)) :=
                RingHom.comp_assoc _ _ _
          _ = (D.rationalJet b.len N r).comp ((D.polynomialMap b.len N).comp σ.toRingHom) := by
                rw [envelopeMap_comp_polynomialMap]
          _ = ((D.rationalJet b.len N r).comp (D.polynomialMap b.len N)).comp σ.toRingHom :=
                (RingHom.comp_assoc _ _ _).symm
          _ = (D.polynomialJet b.len r).comp σ.toRingHom := by
                rw [rationalJet, (D.jet_exists b.len N r).exists.choose_spec]
          _ = σjet.comp (C.polynomialJet a.len r) := hσjet.symm
          _ = σjet.comp ((C.rationalJet a.len N r).comp (C.polynomialMap a.len N)) := by
                rw [rationalJet, (C.jet_exists a.len N r).exists.choose_spec]
          _ = τ₂.comp (C.polynomialMap a.len N) := (RingHom.comp_assoc _ _ _).symm
      · intro d hd
        have hval : τ₁ (algebraMap A (C.envelope a.len N) d) =
            D.polynomialJet b.len r (algebraMap A _ d) := by
          dsimp only [τ₁, RingHom.comp_apply]
          rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, k.commutes d]
          exact DFunLike.congr_fun (D.jet_exists b.len N r).exists.choose_spec (algebraMap A _ d)
        rw [hval]
        exact (polynomialJet_denoms_isUnit N D b.len r d hd).isRegular.left
      · intro h hI_eq _ r₁ r₂ hdiv
        obtain ⟨y, hy⟩ := hdiv r.val
        have hval : τ₁ (algebraMap A (C.envelope a.len N) h) =
            D.polynomialJet b.len r (algebraMap A _ h) := by
          dsimp only [τ₁, RingHom.comp_apply]
          rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, k.commutes h]
          exact DFunLike.congr_fun (D.jet_exists b.len N r).exists.choose_spec (algebraMap A _ h)
        have hhK : algebraMap A (MvPolynomial (Fin (b.len + 1) × {v // v ∈ D.V}) A) h ∈
            D.kernel b.len :=
          mem_kernel_of_mem_I D b.len (hI_eq ▸ Ideal.subset_span (Set.mem_singleton h))
        have hzero : τ₁ (algebraMap A (C.envelope a.len N) h) ^ r.val = 0 := by
          rw [hval, polynomialJet, RingHom.comp_apply, ← map_pow, ← map_pow,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hhK r.val), map_zero]
        rw [hzero, zero_mul] at hy
        exact sub_eq_zero.mp hy
    intro x hx
    rw [Ideal.mem_comap, orderIdeal, RingHom.mem_ker]
    have h1 : D.rationalJet b.len N r (k.toRingHom x) = σjet (C.rationalJet a.len N r x) :=
      DFunLike.congr_fun hτ_eq x
    rw [h1, RingHom.mem_ker.mp hx, map_zero]

/-- Paper: ADIV Definition 3.1.3, p. 15. Ring map of the specified finite coefficient algebras. -/
@[expose] def coefficientMap [Smooth f] (g : C.Refines D) (θ : a ⟶ b) {m r m' r' : ℕ+}
    (hm : m' ≤ m) (hr : r' ≤ r) :
    C.coefficient a.len N m r →+* D.coefficient b.len N m' r' :=
  Ideal.quotientMap _ (envelopeMap N g θ).toRingHom (precision_map N g θ hm hr)

/-- Paper: ADIV Definition 3.1.3, p. 15. At factorial completion use the same substitution
at each positive diagonal precision. -/
@[expose] def completedMap [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    C.completedEnvelope a.len N →+* D.completedEnvelope b.len N :=
  (C.precisionSystem a.len N).map (D.precisionSystem b.len N) (envelopeMap N g θ).toRingHom
    id monotone_id (fun _ => precision_map N g θ le_rfl le_rfl)

/-- Paper: ADIV Definition 3.1.3, p. 15. The map on completed envelopes preserves base scalars. -/
theorem completedMap_commutes [Smooth f] (g : C.Refines D) (θ : a ⟶ b) (x : A) :
    completedMap N g θ (algebraMap A _ x) = algebraMap A _ x := by
  apply Subtype.ext
  funext n
  show Ideal.quotientMap (D.precisionIdeal b.len N n.succPNat n.succPNat)
      (envelopeMap N g θ).toRingHom (precision_map N g θ le_rfl le_rfl)
      (Ideal.Quotient.mk (C.precisionIdeal a.len N n.succPNat n.succPNat)
        (algebraMap A (C.envelope a.len N) x)) =
    Ideal.Quotient.mk (D.precisionIdeal b.len N n.succPNat n.succPNat)
      (algebraMap A (D.envelope b.len N) x)
  rw [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) ((envelopeMap N g θ).commutes x)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Each chart substitution and cosimplicial operator
acts on the completed coefficient algebra over A. -/
@[expose] def completedAlgMap [Smooth f] (g : C.Refines D) (θ : a ⟶ b) :
    C.completedEnvelope a.len N →ₐ[A] D.completedEnvelope b.len N :=
  { completedMap N g θ with commutes' := completedMap_commutes N g θ }

section

private theorem openScalars_flat [Smooth f] (C : DiagonalChart f) :
    (openScalars f C.U).Flat := by
  have he : C.U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have heq : openScalars f C.U =
      (f.appLE ⊤ C.U he).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom := rfl
  rw [heq]
  have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom := by
    let e := Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))
    refine ⟨Function.LeftInverse.injective (g := e.hom.hom) fun x => ?_,
      Function.RightInverse.surjective (g := e.hom.hom) fun y => ?_⟩
    · exact ConcreteCategory.congr_hom e.inv_hom_id x
    · exact ConcreteCategory.congr_hom e.hom_inv_id y
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective hbij)
    (f.smooth_appLE (isAffineOpen_top (Spec (CommRingCat.of (A ⧸ G.I)))) C.affine he).flat

private theorem denoms_residue_regular :
    ∀ d ∈ N.denoms, IsLeftRegular (Ideal.Quotient.mk G.I d) := by
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hle : N.denoms ≤ (nonZeroDivisors (A ⧸ G.I)).comap (Ideal.Quotient.mk G.I) := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rw [Submonoid.map_le_iff_le_comap]
      intro m hm
      have hm0 : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm
      rw [Submonoid.mem_comap, Submonoid.mem_comap, mem_nonZeroDivisors_iff_left]
      intro x hx
      have hzm : m • x = 0 := by
        rw [zsmul_eq_mul]
        have hx' : Ideal.Quotient.mk G.I (m : A) * x = 0 := hx
        simpa only [map_intCast] using hx'
      have hnm : m.natAbs • x = 0 := by
        rcases Int.natAbs_eq m with hpos | hneg
        · rwa [hpos, natCast_zsmul] at hzm
        · rw [hneg, neg_zsmul, neg_eq_zero, natCast_zsmul] at hzm
          exact hzm
      exact (nsmul_eq_zero_iff_right (Int.natAbs_ne_zero.mpr hm0)).mp hnm
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      rw [SetLike.mem_coe, Submonoid.mem_comap, mem_nonZeroDivisors_iff_left]
      intro x hx
      have hnp : p.val • x = 0 := by
        rw [nsmul_eq_mul, ← denom_residue_local N p j]
        exact hx
      exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp hnp
  intro d hd
  exact isLeftRegular_iff_right_eq_zero_of_mul.mpr (mem_nonZeroDivisors_iff_left.mp (hle hd))

private theorem pdEnvelope_exists {A₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {f₀ : A₀ →+* B} {L : Ideal B} {hL : A₀.ideal.map f₀ ≤ L}
    (E : DividedPowerEnvelope A₀ f₀ L hL) (C₀ : DividedPowerRing.{u}) (b : B →+* C₀)
    (hb : L.map b ≤ C₀.ideal)
    (ha : A₀.dividedPowers.IsDPMorphism C₀.dividedPowers (b.comp f₀)) :
    ∃ g : E.object →+* C₀, g.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism C₀.dividedPowers g := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f₀ hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv C₀ a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv C₀ a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem evaluation_surjective (C : DiagonalChart f) (a : ℕ) :
    Function.Surjective (C.evaluation a) := by
  intro y
  obtain ⟨p₀, hp₀⟩ := C.generates y
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I) Ideal.Quotient.mk_surjective p₀
  refine ⟨MvPolynomial.rename (fun v : C.V => ((0 : Fin (a + 1)), v)) p, ?_⟩
  rw [← hp₀, ← hp]
  have hcomp : (C.evaluation a).comp
      (MvPolynomial.rename (fun v : C.V => ((0 : Fin (a + 1)), v))).toRingHom =
      (MvPolynomial.eval₂Hom (openScalars f C.U) Subtype.val).comp
        (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, evaluation, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, evaluation, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
  exact DFunLike.congr_fun hcomp p

end

/-- Paper: ADIV Definition 3.1.3, p. 15. The closed immersion of the residual affine open
comes from the unique finite-level augmentation extending the chart evaluation. -/
theorem augmentation_exists [Smooth f] (C : DiagonalChart f) (a : ℕ) (m r : ℕ+) :
    ∃! ε : C.coefficient a N m r →+* Γ(X, C.U), Function.Surjective ε ∧
      (ε.comp (Ideal.Quotient.mk (C.precisionIdeal a N m r))).comp (C.polynomialMap a N) =
        C.evaluation a := by
  let ι := Fin (a + 1) × {v // v ∈ C.V}
  let Q := C.pdEnvelope a
  let b₀ : MvPolynomial ι (A ⧸ G.I) →+* Γ(X, C.U) :=
    MvPolynomial.eval₂Hom (openScalars f C.U) (fun i => i.2.val)
  let T := botDPRing Γ(X, C.U)
  have hb₀ : (RingHom.ker b₀).map b₀ ≤ T.ideal :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_bot.mpr (RingHom.mem_ker.mp hx)
  have ha₀ : (botDPRing (A ⧸ G.I)).dividedPowers.IsDPMorphism T.dividedPowers
      (b₀.comp (MvPolynomial.C (σ := ι))) := by
    refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · intro _ h; exact h.elim
    · intro _ _ h; exact h.elim
  obtain ⟨πD, hπD_alg, hπD_dp⟩ := pdEnvelope_exists Q T b₀ hb₀ ha₀
  have hπD_ideal : ∀ y ∈ Q.object.ideal, πD y = 0 := fun y hy =>
    Ideal.mem_bot.mp (hπD_dp.ideal_comp (Ideal.mem_map_of_mem πD hy))
  let εE : C.envelope a N →+* Γ(X, C.U) := πD.comp (C.reduction a N)
  have hεE_poly : εE.comp (C.polynomialMap a N) = C.evaluation a := by
    have hred : (C.reduction a N).comp (C.polynomialMap a N) =
        Q.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) :=
      (C.reduction_exists a N).exists.choose_spec
    refine RingHom.ext fun p => ?_
    have h1 : εE (C.polynomialMap a N p) =
        b₀ (MvPolynomial.map (Ideal.Quotient.mk G.I) p) := by
      change πD ((C.reduction a N) (C.polynomialMap a N p)) = _
      rw [show (C.reduction a N) (C.polynomialMap a N p) =
          Q.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) p) from
        DFunLike.congr_fun hred p]
      exact DFunLike.congr_fun hπD_alg (MvPolynomial.map (Ideal.Quotient.mk G.I) p)
    have h2 : b₀.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) = C.evaluation a := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, b₀, evaluation, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      · intro i
        simp only [RingHom.comp_apply, b₀, evaluation, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
    exact h1.trans (DFunLike.congr_fun h2 p)
  have hker : C.precisionIdeal a N m r ≤ RingHom.ker εE := by
    rw [precisionIdeal]
    refine sup_le ?_ ?_
    · obtain ⟨e, he⟩ := C.discrete_fibre a N
      have hIm : (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤
          G.I.map (algebraMap A (C.envelope a N)) :=
        Ideal.map_mono (Ideal.pow_le_self m.ne_zero)
      intro x hx
      rw [RingHom.mem_ker]
      have hred0 : C.reduction a N x = 0 := by
        rw [← DFunLike.congr_fun he x, RingHom.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hIm hx), map_zero]
      change πD (C.reduction a N x) = 0
      rw [hred0, map_zero]
    · intro x hx
      rw [RingHom.mem_ker]
      have hup := C.reduction_upper a N r (Ideal.mem_map_of_mem (C.reduction a N) hx)
      obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hup
      have hyI : y ∈ Q.object.ideal := by
        have hle := Q.object.dividedPowers.pdFiltration_antitone r.pos
        rw [DividedPowers.pdFiltration_one] at hle
        exact hle hy
      change πD (C.reduction a N x) = 0
      rw [← hyx, smul_eq_mul]
      exact hπD_ideal _ (Q.object.ideal.mul_mem_left _ hyI)
  let ε : C.coefficient a N m r →+* Γ(X, C.U) :=
    Ideal.Quotient.lift (C.precisionIdeal a N m r) εE (fun x hx => RingHom.mem_ker.mp (hker hx))
  have hε_comp : ε.comp (Ideal.Quotient.mk (C.precisionIdeal a N m r)) = εE :=
    Ideal.Quotient.lift_comp_mk _ _ _
  have hε_poly : (ε.comp (Ideal.Quotient.mk (C.precisionIdeal a N m r))).comp
      (C.polynomialMap a N) = C.evaluation a := by
    rw [hε_comp, hεE_poly]
  have hε_surj : Function.Surjective ε := by
    intro y
    obtain ⟨p, hp⟩ := evaluation_surjective C a y
    refine ⟨Ideal.Quotient.mk (C.precisionIdeal a N m r) (C.polynomialMap a N p), ?_⟩
    have h1 := DFunLike.congr_fun hε_poly p
    exact h1.trans hp
  refine ⟨ε, ⟨hε_surj, hε_poly⟩, fun ε' hε' => ?_⟩
  apply Ideal.Quotient.ringHom_ext
  let τ₁ := ε'.comp (Ideal.Quotient.mk (C.precisionIdeal a N m r))
  let τ₂ := ε.comp (Ideal.Quotient.mk (C.precisionIdeal a N m r))
  have hτ_poly : τ₁.comp (C.polynomialMap a N) = τ₂.comp (C.polynomialMap a N) :=
    hε'.2.trans hε_poly.symm
  let _ : Algebra (A ⧸ G.I) Γ(X, C.U) := (openScalars f C.U).toAlgebra
  have : Module.Flat (A ⧸ G.I) Γ(X, C.U) := openScalars_flat C
  apply envelope_hom_ext N C a τ₁ τ₂ hτ_poly
  · intro d hd
    have hval : τ₁ (algebraMap A (C.envelope a N) d) =
        openScalars f C.U (Ideal.Quotient.mk G.I d) := by
      have h1 : τ₁ (C.polynomialMap a N (algebraMap A (MvPolynomial ι A) d)) =
          C.evaluation a (algebraMap A (MvPolynomial ι A) d) :=
        DFunLike.congr_fun hε'.2 (algebraMap A (MvPolynomial ι A) d)
      change τ₁ (C.polynomialMap a N (algebraMap A (MvPolynomial ι A) d)) = _
      rw [h1, evaluation, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rw [hval]
    exact isLeftRegular_of_flat (S := Γ(X, C.U)) (denoms_residue_regular N d hd)
  · intro h hI_eq _ r₁ r₂ hdiv
    obtain ⟨y, hy⟩ := hdiv 1
    have hval : τ₁ (algebraMap A (C.envelope a N) h) = 0 := by
      have h1 : τ₁ (C.polynomialMap a N (algebraMap A (MvPolynomial ι A) h)) =
          C.evaluation a (algebraMap A (MvPolynomial ι A) h) :=
        DFunLike.congr_fun hε'.2 (algebraMap A (MvPolynomial ι A) h)
      have hmem : h ∈ G.I := hI_eq ▸ Ideal.subset_span (Set.mem_singleton h)
      change τ₁ (C.polynomialMap a N (algebraMap A (MvPolynomial ι A) h)) = 0
      rw [h1, evaluation, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [hval, pow_one, zero_mul] at hy
    exact sub_eq_zero.mp hy

/-- Paper: ADIV Definition 3.1.3, p. 15. The kernel of the finite-level augmentation is
the defining ideal of the marked closed subscheme of the chart. -/
@[expose] def augmentation [Smooth f] (C : DiagonalChart f) (a : ℕ) (m r : ℕ+) :
    C.coefficient a N m r →+* Γ(X, C.U) := (augmentation_exists N C a m r).exists.choose

end DiagonalChart

/-- Paper: ADIV Definition 3.1.3, p. 15. Indices in the direction of ring maps, with both
precisions ordered downwards and the simplicial index in the cosimplicial direction. -/
@[expose] def PrecisionIndex (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :=
  (DiagonalChart f × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ

instance instPrecisionCategorySec3b : Category (PrecisionIndex f) :=
  inferInstanceAs (Category ((DiagonalChart f × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ))

namespace PrecisionIndex
variable (N : Normalization G)

/-- Paper: ADIV Definition 3.1.3, p. 15. The affine scheme furnishing the Zariski chart. -/
@[expose] def scheme (i : PrecisionIndex f) : Scheme.{u} :=
  Spec (CommRingCat.of (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2))

/-- Paper: ADIV Definition 3.1.3, p. 15. Contravariant scheme map between finite thickenings. -/
@[expose] def schemeMap [Smooth f] {i j : PrecisionIndex f} (g : i ⟶ j) :
    j.scheme N ⟶ i.scheme N :=
  Spec.map (CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom g.1.1) g.1.2
    (leOfHom g.2).1 (leOfHom g.2).2))

section

private theorem substitution_id (C : DiagonalChart f) (a : SimplexCategory)
    (h : C.Refines C) :
    DiagonalChart.substitution h (𝟙 a) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [DiagonalChart.substitution, MvPolynomial.rename_X, AlgHom.coe_id, id_eq]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  have hid : (homOfLE h.subset).op = 𝟙 (Opposite.op C.U) := rfl
  rw [hid, X.presheaf.map_id]
  rfl

private theorem substitution_comp {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g : C.Refines D) (h : D.Refines E) (gh : C.Refines E)
    (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.substitution gh (θ₁ ≫ θ₂) =
      (DiagonalChart.substitution h θ₂).comp (DiagonalChart.substitution g θ₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [DiagonalChart.substitution, AlgHom.comp_apply, MvPolynomial.rename_X]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  have hcomp : (homOfLE gh.subset).op = (homOfLE g.subset).op ≫ (homOfLE h.subset).op := rfl
  rw [hcomp, X.presheaf.map_comp]
  rfl

private theorem envelopeMap_id [Smooth f] (C : DiagonalChart f) (a : SimplexCategory)
    (h : C.Refines C) :
    DiagonalChart.envelopeMap N h (𝟙 a) = AlgHom.id A _ := by
  refine (DiagonalChart.envelopeMap_exists N h (𝟙 a)).unique
    (DiagonalChart.envelopeMap_exists N h (𝟙 a)).exists.choose_spec ?_
  rw [substitution_id C a h]
  rfl

private theorem envelopeMap_comp [Smooth f] {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g : C.Refines D) (h : D.Refines E) (gh : C.Refines E)
    (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.envelopeMap N gh (θ₁ ≫ θ₂) =
      (DiagonalChart.envelopeMap N h θ₂).comp (DiagonalChart.envelopeMap N g θ₁) := by
  refine (DiagonalChart.envelopeMap_exists N gh (θ₁ ≫ θ₂)).unique
    (DiagonalChart.envelopeMap_exists N gh (θ₁ ≫ θ₂)).exists.choose_spec ?_
  rw [substitution_comp g h gh θ₁ θ₂]
  have hg := DiagonalChart.envelopeMap_comp_polynomialMap N g θ₁
  have hh := DiagonalChart.envelopeMap_comp_polynomialMap N h θ₂
  change ((DiagonalChart.envelopeMap N h θ₂).toRingHom.comp
      (DiagonalChart.envelopeMap N g θ₁).toRingHom).comp (C.polynomialMap a.len N) =
    (E.polynomialMap c.len N).comp
      ((DiagonalChart.substitution h θ₂).toRingHom.comp
        (DiagonalChart.substitution g θ₁).toRingHom)
  rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hh, RingHom.comp_assoc]

private theorem coefficientMap_id [Smooth f] (C : DiagonalChart f) (a : SimplexCategory)
    (m r : ℕ+) (h : C.Refines C) :
    DiagonalChart.coefficientMap N h (𝟙 a) (le_refl m) (le_refl r) = RingHom.id _ := by
  refine RingHom.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := C.precisionIdeal a.len N m r) q
  change Ideal.quotientMap (C.precisionIdeal a.len N m r)
      (DiagonalChart.envelopeMap N h (𝟙 a)).toRingHom _ (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk _ x
  rw [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (envelopeMap_id N C a h) x)

private theorem coefficientMap_comp [Smooth f] {C D E : DiagonalChart f} {a b c : SimplexCategory}
    {m₁ r₁ m₂ r₂ m₃ r₃ : ℕ+}
    (g : C.Refines D) (h : D.Refines E) (gh : C.Refines E)
    (θ₁ : a ⟶ b) (θ₂ : b ⟶ c)
    (hm₁ : m₂ ≤ m₁) (hr₁ : r₂ ≤ r₁) (hm₂ : m₃ ≤ m₂) (hr₂ : r₃ ≤ r₂) :
    DiagonalChart.coefficientMap N gh (θ₁ ≫ θ₂) (hm₂.trans hm₁) (hr₂.trans hr₁) =
      (DiagonalChart.coefficientMap N h θ₂ hm₂ hr₂).comp
        (DiagonalChart.coefficientMap N g θ₁ hm₁ hr₁) := by
  refine RingHom.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := C.precisionIdeal a.len N m₁ r₁) q
  change Ideal.quotientMap (E.precisionIdeal c.len N m₃ r₃)
      (DiagonalChart.envelopeMap N gh (θ₁ ≫ θ₂)).toRingHom
      (DiagonalChart.precision_map N gh (θ₁ ≫ θ₂) (hm₂.trans hm₁) (hr₂.trans hr₁))
      (Ideal.Quotient.mk (C.precisionIdeal a.len N m₁ r₁) x) =
    Ideal.quotientMap (E.precisionIdeal c.len N m₃ r₃)
      (DiagonalChart.envelopeMap N h θ₂).toRingHom
      (DiagonalChart.precision_map N h θ₂ hm₂ hr₂)
      (Ideal.quotientMap (D.precisionIdeal b.len N m₂ r₂)
        (DiagonalChart.envelopeMap N g θ₁).toRingHom
        (DiagonalChart.precision_map N g θ₁ hm₁ hr₁)
        (Ideal.Quotient.mk (C.precisionIdeal a.len N m₁ r₁) x))
  rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (DFunLike.congr_fun (envelopeMap_comp N g h gh θ₁ θ₂) x)

end

theorem schemeMap_id [Smooth f] (i : PrecisionIndex f) : schemeMap N (𝟙 i) = 𝟙 _ := by
  have hcoeff : CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom (𝟙 i.1.1)) (𝟙 i.1.2)
      (leOfHom (𝟙 i.2)).1 (leOfHom (𝟙 i.2)).2) = 𝟙 _ :=
    CommRingCat.hom_ext (coefficientMap_id N i.1.1 i.1.2 i.2.1 i.2.2 (leOfHom (𝟙 i.1.1)))
  exact (congrArg Spec.map hcoeff).trans (Spec.map_id _)

theorem schemeMap_comp [Smooth f] {i j k : PrecisionIndex f} (g : i ⟶ j) (h : j ⟶ k) :
    schemeMap N (g ≫ h) = schemeMap N h ≫ schemeMap N g := by
  have hcoeff : CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom (g ≫ h).1.1)
      (g ≫ h).1.2 (leOfHom (g ≫ h).2).1 (leOfHom (g ≫ h).2).2) =
      CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom g.1.1) g.1.2
        (leOfHom g.2).1 (leOfHom g.2).2) ≫
      CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom h.1.1) h.1.2
        (leOfHom h.2).1 (leOfHom h.2).2) :=
    CommRingCat.hom_ext (coefficientMap_comp N (leOfHom g.1.1) (leOfHom h.1.1)
      (leOfHom (g ≫ h).1.1) g.1.2 h.1.2 (leOfHom g.2).1 (leOfHom g.2).2
      (leOfHom h.2).1 (leOfHom h.2).2)
  exact (congrArg Spec.map hcoeff).trans (Spec.map_comp _ _)

end PrecisionIndex
end Masullo.ADIV
