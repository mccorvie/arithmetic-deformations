module

public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates
import Masullo.PartI.Chapter3.QDeRham.TranslationExamples_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §6. The affine comparisons (Sec6a–Sec6d), the translation
example, and comparison of smooth lifts with fixed étale coordinates. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))

section

private def specialBaseEquiv : (S ⧸ Ideal.span {h}) ≃+* ℤ :=
  (Ideal.quotEquivOfEq (show Ideal.span {h} = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} by
    rw [h, Polynomial.C_1])).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv

private def specialPolynomialEquiv (n : ℕ) : red(P[n]) ≃+* MvPolynomial (Fin n) ℤ :=
  (Ideal.quotEquivOfEq (show hIdeal(P[n]) = (Ideal.span {h}).map (algebraMap S P[n]) by
    rw [Ideal.map_span, Set.image_singleton])).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor P[n] (Ideal.span {h})).toRingEquiv.trans
      ((MvPolynomial.algebraTensorAlgEquiv S (S ⧸ Ideal.span {h})).toRingEquiv.trans
        (MvPolynomial.mapEquiv (Fin n) specialBaseEquiv)))

private theorem specialPolynomialEquiv_X (n : ℕ) (i : Fin n) :
    specialPolynomialEquiv n (Ideal.Quotient.mk _ (MvPolynomial.X i)) = MvPolynomial.X i := by
  simp only [specialPolynomialEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X,
    MvPolynomial.mapEquiv_apply]

private theorem etale_partial_coord {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (F : EtaleFrame d R) (i : Fin d) : F.partialOp i (F.t i) = 1 := by
  apply F.ht_regular i
  change algebraMap S _ h * F.t i * F.partialOp i (F.t i) = algebraMap S _ h * F.t i * 1
  have hh : algebraMap S (hat(R)) h = algebraMap S (hat(R)) Polynomial.X - 1 := by
    exact (map_sub (algebraMap S (hat(R))) Polynomial.X 1).trans (by rw [map_one])
  rw [F.partial_difference, F.shift_t, ite_eq_left rfl, hh, sub_mul, one_mul, mul_one]

private theorem etale_shift_coord_ne {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (F : EtaleFrame d R) (i : Fin d) (ht : F.t i ≠ 0) : F.shift i (F.t i) ≠ F.t i := by
  intro hs
  have he := F.partial_difference i (F.t i)
  rw [hs, sub_self, etale_partial_coord] at he
  have h₁ := F.ht_regular i (he.trans (mul_zero _).symm)
  exact ht (by rw [← mul_one (F.t i), h₁, mul_zero])

end

namespace Translation

local notation "t" => (MvPolynomial.X 0 : P[1])
local notation "X" => (MvPolynomial.X 0 : P[2])
local notation "Y" => (MvPolynomial.X 1 : P[2])

/-- Paper: Complete Example I.3.2.3.2, p. 87. The toric plane presents the line by X↦t,
Y↦t+1. The frame given by t is the identity chart. -/
theorem exists_frame : ∃ F : FramedPresentation 1 1 P[1],
    F.g = AlgHom.id S _ ∧ F.presentation.ε X = t ∧ F.presentation.ε Y = t+1 := by
  let ε : P[2] →ₐ[S] P[1] := MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then t else t+1)
  have hX : ε X = t := by
    simp only [ε, MvPolynomial.aeval_X, ite_true]
  have hY : ε Y = t+1 := by
    simp only [ε, MvPolynomial.aeval_X, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  let s : P[1] →ₐ[S] P[2] := MvPolynomial.aeval (fun _ => X)
  have hs : ε.comp s = AlgHom.id S P[1] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show s (MvPolynomial.X i) = X from MvPolynomial.aeval_X _ _, hX]
    exact congrArg (MvPolynomial.X (R := S)) (Subsingleton.elim 0 i)
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval inferInstance ε
    (fun r => ⟨s r, DFunLike.congr_fun hs r⟩)
  have he : (AlgHom.id S P[1]).toRingHom.Etale :=
    RingHom.Etale.containsIdentities _
  refine ⟨⟨⟨AlgHom.id S P[1], he⟩, U, ?_⟩, rfl, ?_, ?_⟩
  · intro i
    rw [hU, Subsingleton.elim i 0]
    exact hX
  · exact (DFunLike.congr_fun hU X).trans hX
  · exact (DFunLike.congr_fun hU Y).trans hY

/-- Paper: Complete Example I.3.2.3.2, p. 87. The common plane presentation with the X-coordinate frame. -/
@[expose] def frame := exists_frame.choose

local notation "p₂" => Subtype.mk 2 Nat.prime_two

/-- Paper: Complete Example I.3.2.3.2, p. 87. The difference equation generates the kernel. -/
theorem graph_kernel : frame.presentation.J = Ideal.span {Y-X-1} := by
  have hx : frame.presentation.ε X = t := exists_frame.choose_spec.2.1
  have hy : frame.presentation.ε Y = t + 1 := exists_frame.choose_spec.2.2
  let I : Ideal P[2] := Ideal.span {Y-X-1}
  let π := Ideal.Quotient.mkₐ S I
  let ins : P[1] →ₐ[S] P[2] ⧸ I := MvPolynomial.aeval (fun _ : Fin 1 => π X)
  have hyπ : π Y = π X + 1 := by
    have h : π (Y-X-1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_sub, map_one, sub_eq_zero] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hcomp : ins.comp frame.presentation.ε = π := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ins (frame.presentation.ε X) = π X
      rw [hx, MvPolynomial.aeval_X]
    · change ins (frame.presentation.ε Y) = π Y
      rw [hy, map_add, MvPolynomial.aeval_X, map_one, hyπ]
  apply le_antisymm
  · intro p hp
    have hε : frame.presentation.ε p = 0 := RingHom.mem_ker.mp hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((AlgHom.congr_fun hcomp p).symm.trans (by rw [AlgHom.comp_apply, hε, map_zero]))
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    apply RingHom.mem_ker.mpr
    change frame.presentation.ε (Y-X-1) = 0
    rw [map_sub, map_sub, map_one, hx, hy]
    ring

/-- Paper: Complete Example I.3.2.3.2, p. 87. The prime-two fraction uses the actual graph equation. -/
theorem graph_mem : Y-X-1 ∈ frame.presentation.J := by
  rw [graph_kernel]
  exact Ideal.mem_span_singleton_self _

/-- Paper: Complete Example I.3.2.3.2, p. 87. The element u in the h-completed tensor product
is the image of the zeroth fractional generator in the single-prime factor at two. -/
@[expose] def fractionD :=
  let V := frame.presentation
  let generator := V.toAmbient.fractionGenerator V.J p₂ (Y - X - 1) graph_mem 0
  toCompletion (V.toAmbient.Bf V.J) (V.toAmbient.includeFraction V.J p₂ generator)

local notation "Dord" => OrderRing.localD frame.presentation.toPresentation
  (Exists.intro 2 (Nonempty.intro AlgEquiv.refl))

/-- Paper: Complete Example I.3.2.3.2, p. 87. The same fractional generator in the completed coefficient algebra. -/
@[expose] def u : frame.presentation.coeff := (Dord).HSystem.of fractionD

local notation "V" => frame.presentation
local notation "B" => Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation V))
  (Presentation.J (ToricPresentation.toPresentation V))
local notation "D" => completed B

section

private theorem qInt_two : qInt 2 = 1 + Polynomial.X := by
  rw [qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, pow_one]

private theorem fractionD_equation :
    algebraMap P[2] D (MvPolynomial.C (qInt 2)) * fractionD =
      algebraMap P[2] D (Y^2-X^2-1) := by
  let L := (V).toAmbient
  let x : P[2] := Y-X-1
  let f := (toCompletion (L.Bf (V).J)).comp (L.includeFraction (V).J p₂)
  let a := L.fractionGenerator (V).J p₂ x graph_mem 0
  let e : L.denoms p₂ := ⟨algebraMap S P[2] (qInt 2), by
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p₂)
    exact Submonoid.subset_closure ⟨0, rfl⟩⟩
  have hfrac : algebraMap P[2] (L.Ef (V).J p₂) (MvPolynomial.C (qInt 2)) * a =
      algebraMap P[2] (L.Ef (V).J p₂) (L.lambda.adams 2 x) := by
    apply Subtype.ext
    exact (congrArg (algebraMap P[2] (Localization (L.denoms p₂)) e.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams 2 x) e)).trans
        (IsLocalization.mk'_spec' _ _ e)
  have had : L.lambda.adams 2 x = Y^2-X^2-1 := by
    change L.lambda.adams 2 (Y-X-1) = _
    rw [map_sub, map_sub, (V).toric p₂ 1, (V).toric p₂ 0,
      L.special.adams_apply_one (by decide)]
  have he := congrArg f hfrac
  rw [map_mul, f.commutes, f.commutes, had] at he
  exact he

end

/-- Paper: Complete Example I.3.2.3.2, p. 87. The fraction satisfies the integral equation (1+q)u=Y²−X²−1. -/
theorem fraction_equation : algebraMap S frame.presentation.coeff (1 + Polynomial.X) * u =
    frame.presentation.polynomial (Y^2-X^2-1) := by
  have he := congrArg (Dord).HSystem.of fractionD_equation
  rw [map_mul, qInt_two] at he
  exact he

section

attribute [local instance] jacksonBase

private theorem completion_two_add_regular {M : Type*} [CommRing M] (a : M)
    (ha : Function.Injective (a * ·))
    (h₂ : Function.Injective ((2 : M ⧸ Ideal.span {a}) * ·)) :
    Function.Injective ((2 + algebraMap M (AdicCompletion (Ideal.span {a}) M) a) * ·) := by
  let I : Ideal M := Ideal.span {a}
  have cancel : ∀ n (x : M), (2+a) * x ∈ I ^ n → x ∈ I ^ n := by
    intro n
    induction n with
    | zero => intro x _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top (R := M) (x := x)
    | succ n ih =>
      intro x hx
      have hm : (2+a) * x ∈ I := by
        have hm := Ideal.pow_le_pow_right (Nat.le_add_left 1 n) hx
        rwa [pow_one] at hm
      have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      have hqa : Ideal.Quotient.mk I a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
      rw [map_mul, map_add, map_ofNat, hqa, add_zero] at hzero
      have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (h₂ (hzero.trans (mul_zero _).symm))
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hxI
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
        (by simpa only [I, Ideal.span_singleton_pow] using hx :
          (2+a) * (a*y) ∈ Ideal.span {a ^ (n+1)})
      have hy : (2+a)*y = a^n*z := ha (show a * ((2+a)*y) = a * (a^n*z) by
        rw [← mul_assoc a, mul_comm a (2+a), mul_assoc, hz, pow_succ', mul_assoc])
      change a*y ∈ (Ideal.span {a}) ^ (n+1)
      rw [Ideal.span_singleton_pow]
      have hyI : (2+a)*y ∈ I ^ n := by
        change (2+a)*y ∈ (Ideal.span {a}) ^ n
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨z, hy⟩
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
        (by simpa only [I, Ideal.span_singleton_pow] using ih y hyI : y ∈ Ideal.span {a^n})
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [hw, pow_succ', mul_assoc]⟩
  suffices hz : ∀ x : AdicCompletion I M, (2 + algebraMap M _ a) * x = 0 → x = 0 by
    intro x y hxy
    change (2 + algebraMap M (AdicCompletion I M) a) * x =
      (2 + algebraMap M (AdicCompletion I M) a) * y at hxy
    exact sub_eq_zero.mp (hz (x-y) (by rw [mul_sub, hxy, sub_self]))
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have he := congrArg (AdicCompletion.evalₐ I n) hx
  rw [map_mul, map_add, map_ofNat, AlgHom.commutes, ← hy, map_zero] at he
  have he' : Ideal.Quotient.mk (I^n) ((2+a)*y) = 0 := by
    rw [map_mul, map_add, map_ofNat]
    exact he
  rw [← hy, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (cancel n y (Ideal.Quotient.eq_zero_iff_mem.mp he'))

private theorem fraction_denominator_regular :
    Function.Injective (algebraMap P[2] D (MvPolynomial.C (qInt 2)) * ·) := by
  let poly : ∃ n, Nonempty (P[n] ≃ₐ[S] P[2]) := ⟨2, ⟨AlgEquiv.refl⟩⟩
  let a := parameter B
  have h₁ := local_h_regular_B (V).toPresentation poly
  obtain ⟨E⟩ := local_integral_fiber (V).toPresentation poly
  obtain ⟨f, hf, _⟩ := local_integral_fiber_embedding (V).toPresentation poly
  let g := f.comp E.toRingHom
  have hg : Function.Injective g := hf.comp E.injective
  have h₂ : Function.Injective ((2 : B ⧸ Ideal.span {a}) * ·) := by
    intro x y hxy
    let e := Ideal.quotEquivOfEq (pow_one (Ideal.span {a} : Ideal B)).symm
    apply e.injective
    apply hg
    have he := congrArg (g.comp e.toRingHom) hxy
    change (g.comp e.toRingHom) (2*x) = (g.comp e.toRingHom) (2*y) at he
    have hu := (show IsUnit (2 : ℚ) by norm_num).map
      (algebraMap ℚ (ℚ ⊗[ℤ] trunc (CommAlgCat.of P[2] P[2]) 1))
    rw [map_ofNat] at hu
    apply hu.mul_left_cancel
    rw [map_mul, map_mul, map_ofNat] at he
    exact he
  have hq : qInt 2 = 2+h := by rw [qInt_two, h]; ring
  rw [hq, map_add, map_add, map_ofNat, map_ofNat]
  exact completion_two_add_regular a h₁ h₂

private theorem fraction_partial_of (i : Fin 2) (b : P[2])
    (hb : jacksonPolynomial i (Y^2-X^2-1) = MvPolynomial.C (qInt 2) * b) :
    (V).partialOp i u = (V).polynomial b := by
  let poly : ∃ n, Nonempty (P[n] ≃ₐ[S] P[2]) := ⟨2, ⟨AlgEquiv.refl⟩⟩
  let c := CompletionPair.localPolynomial (V).toPresentation poly
  let inc := algebraMap P[2] D
  let d := c.jacksonD (V).toric i
  have hs : d (inc (MvPolynomial.C (qInt 2)) * fractionD) =
      inc (MvPolynomial.C (qInt 2)) * d fractionD := by
    have he := map_smul d (qInt 2) fractionD
    rw [Algebra.smul_def, Algebra.smul_def] at he
    have hc : algebraMap S D (qInt 2) = inc (MvPolynomial.C (qInt 2)) := by
      rw [← MvPolynomial.algebraMap_eq]
      rfl
    rw [hc] at he
    exact he
  have hD : d fractionD = inc b := by
    apply fraction_denominator_regular
    calc
      _ = d (inc (MvPolynomial.C (qInt 2)) * fractionD) := hs.symm
      _ = d (inc (Y^2-X^2-1)) := congrArg d fractionD_equation
      _ = _ := by rw [c.jacksonD_coeff (V).toric, hb, map_mul]
  exact (c.jacksonCcD_of (V).toric i fractionD).trans (congrArg (Dord).HSystem.of hD)

private theorem jackson_X_other (i j : Fin 2) (hij : j ≠ i) :
    jacksonPolynomial i (MvPolynomial.X j) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hmul := mul_ne_zero
    (fun hz => hh ((MvPolynomial.C_injective _ _) (hz.trans (map_zero _).symm)))
    (MvPolynomial.X_ne_zero i)
  apply mul_left_cancel₀ hmul
  rw [jacksonPolynomial_difference, mul_zero, jacksonShift, MvPolynomial.aeval_X, ite_eq_right_of_eq_false _ _ (eq_false hij), sub_self]

end

/-- Paper: Complete Example I.3.2.3.2, p. 87. The X-coefficient of du is −X. -/
theorem partial_X : frame.presentation.partialOp 0 u = -frame.presentation.polynomial X := by
  rw [← map_neg]
  apply fraction_partial_of
  have hy := jackson_X_other 0 1 (by decide)
  rw [map_sub, map_sub, pow_two Y, jacksonPolynomial_mul, hy, zero_mul, mul_zero,
    add_zero, jacksonPolynomial_X_pow, show jacksonPolynomial (0 : Fin 2) (1 : P[2]) = 0 by
      have hd := jacksonPolynomial_X_pow (0 : Fin 2) 0
      simpa only [pow_zero, Nat.zero_sub, mul_one, qInt_eq_sum, Finset.range_zero,
        Finset.sum_empty, map_zero] using hd]
  ring

/-- Paper: Complete Example I.3.2.3.2, p. 87. The Y-coefficient of du is Y. -/
theorem partial_Y : frame.presentation.partialOp 1 u = frame.presentation.polynomial Y := by
  apply fraction_partial_of
  have hx := jackson_X_other 1 0 (by decide)
  have h₁ : jacksonPolynomial (1 : Fin 2) (1 : P[2]) = 0 := by
    simpa only [pow_zero, Nat.zero_sub, mul_one, qInt_eq_sum, Finset.range_zero,
      Finset.sum_empty, map_zero] using jacksonPolynomial_X_pow (1 : Fin 2) 0
  rw [map_sub, map_sub, pow_two X, jacksonPolynomial_mul, hx, zero_mul, mul_zero,
    add_zero, sub_zero, h₁, sub_zero, jacksonPolynomial_X_pow, pow_one]

local notation "poly₂" => (Exists.intro 2 (Nonempty.intro (AlgEquiv.refl : P[2] ≃ₐ[S] P[2])) :
  ∃ n, Nonempty (P[n] ≃ₐ[S] P[2]))

section

private theorem framed_section_coord (F : FramedPresentation 1 1 P[1]) :
    F.sectionQ (F.t 0) = F.presentation.polynomial X := by
  have h₁ : F.sectionMap (F.g t) = algebraMap P[2] _ X :=
    F.exists_section.exists.choose_spec.1 (0 : Fin 1)
  have h₂ : F.sectionQ (F.t 0) = F.fromAdic (F.sectionMap (F.g t)) :=
    F.exists_sectionQ.exists.choose_spec (F.g t)
  rw [h₂, h₁]
  exact F.exists_fromAdic.exists.choose_spec.1 X

private theorem rename_map_ext {U W : ToricPresentation 2 P[1]}
    {f g : PresentationMap U.toAmbient U.J W.toAmbient W.J}
    (he : f.toRingHom = g.toRingHom) : f = g := by
  have hp : f.toPreLambdaHom = g.toPreLambdaHom :=
    TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
  cases f
  cases g
  cases hp
  rfl

private theorem coeff_map_leftInverse {U W : ToricPresentation 2 P[1]}
    (f : PresentationMap U.toAmbient U.J W.toAmbient W.J)
    (g : PresentationMap W.toAmbient W.J U.toAmbient U.J)
    (he : g.comp f = PresentationMap.id U.toAmbient U.J) :
    Function.LeftInverse (W.localCompletedMap U.toPresentation poly₂ poly₂ g)
      (U.localCompletedMap W.toPresentation poly₂ poly₂ f) := by
  have hD : g.completedMap.comp f.completedMap = RingHom.id _ := by
    rw [← completedMap_comp, he, completedMap_id]
  intro z
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val n)
  let DU := OrderRing.localD U.toPresentation poly₂
  let DW := OrderRing.localD W.toPresentation poly₂
  change Ideal.quotientMap (DU.H n) g.completedMap _
    (Ideal.quotientMap (DW.H n) f.completedMap _ (z.val n)) = z.val n
  rw [← ha]
  change Ideal.Quotient.mk (DU.H n) (g.completedMap (f.completedMap a)) = Ideal.Quotient.mk (DU.H n) a
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hD a)

private theorem coeff_map_polynomial {U W : ToricPresentation 2 P[1]}
    (f : PresentationMap U.toAmbient U.J W.toAmbient W.J) (b : P[2]) :
    U.localCompletedMap W.toPresentation poly₂ poly₂ f (U.polynomial b) =
      W.polynomial (f.toRingHom b) := by
  let F := U.toAmbient.Bf U.J
  let G := W.toAmbient.Bf W.J
  let p := (p₂ : Nat.Primes)
  have hf : (algebraMap P[2] (completed F)) b =
      toCompletion F (U.toAmbient.includeFraction U.J p (algebraMap P[2] _ b)) :=
    ((toCompletion F).comp (U.toAmbient.includeFraction U.J p)).commutes b |>.symm
  have hg : (⟨f.localized p (algebraMap P[2] (U.toAmbient.Ef U.J p) b), f.maps_fraction p _⟩ :
      W.toAmbient.Ef W.J p) = algebraMap P[2] _ (f.toRingHom b) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := W.toAmbient.denoms p) (f.maps_denoms p) b
  have hD : f.completedMap (algebraMap P[2] (completed F) b) =
      algebraMap P[2] (completed G) (f.toRingHom b) := by
    rw [hf]
    refine (f.completedMap_apply p (algebraMap P[2] (U.toAmbient.Ef U.J p) b)).trans ?_
    have hm := ((toCompletion G).comp (W.toAmbient.includeFraction W.J p)).commutes (f.toRingHom b)
    exact (congrArg (fun z => toCompletion G (W.toAmbient.includeFraction W.J p z)) hg).trans hm
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ f.completedMap _ (Ideal.Quotient.mk _ (algebraMap P[2] (completed F) b)) =
    Ideal.Quotient.mk _ (algebraMap P[2] (completed G) (f.toRingHom b))
  change Ideal.Quotient.mk _ (f.completedMap (algebraMap P[2] (completed F) b)) = _
  exact congrArg (Ideal.Quotient.mk _) hD

private def reverseWedge {b : ℕ} (I : Fin b ↪o Fin 2) : Fin b ↪o Fin 2 where
  toFun i := (I i.rev).rev
  inj' := fun _ _ h => Fin.rev_injective (I.injective (Fin.rev_injective h))
  map_rel_iff' := by
    intro i j
    change (I i.rev).rev ≤ (I j.rev).rev ↔ i ≤ j
    rw [Fin.rev_le_rev, I.le_iff_le, Fin.rev_le_rev]

private theorem reverseWedge_involutive (b : ℕ) : Function.Involutive (@reverseWedge b) := by
  intro I
  apply RelEmbedding.ext
  intro i
  change (I (i.rev.rev)).rev.rev = I i
  simp only [Fin.rev_rev]

private def swapWedgeLinear {M N : Type} [CommRing M] [Algebra S M] [CommRing N] [Algebra S N]
    (e : M ≃ₐ[S] N) (b : ℕ) : ((Fin b ↪o Fin 2) → M) ≃ₗ[S] ((Fin b ↪o Fin 2) → N) where
  toFun x I := (if b = 2 then -1 else (1 : ℤ)) • e (x (reverseWedge I))
  invFun x I := (if b = 2 then -1 else (1 : ℤ)) • e.symm (x (reverseWedge I))
  left_inv x := by
    funext I
    simp only [map_zsmul, smul_smul, e.symm_apply_apply, reverseWedge_involutive b I]
    by_cases hb : b = 2 <;> simp only [hb, ite_true, ite_false, neg_mul_neg, one_mul, one_smul]
  right_inv x := by
    funext I
    simp only [map_zsmul, smul_smul, e.apply_symm_apply, reverseWedge_involutive b I]
    by_cases hb : b = 2 <;> simp only [hb, ite_true, ite_false, neg_mul_neg, one_mul, one_smul]
  map_add' x y := by
    funext I
    exact (congrArg (_ • ·) (map_add e (x (reverseWedge I)) (y (reverseWedge I)))).trans
      (smul_add _ _ _)
  map_smul' c x := by
    funext I
    change (if b = 2 then -1 else (1 : ℤ)) • e (c • x (reverseWedge I)) =
      c • ((if b = 2 then -1 else (1 : ℤ)) • e (x (reverseWedge I)))
    rw [map_smul, smul_comm]

private theorem reverseWedge_omit {b : ℕ} (I : Fin (b+1) ↪o Fin 2) (i : Fin (b+1)) :
    i.rev.succAboveOrderEmb.trans (reverseWedge I) =
      reverseWedge (i.succAboveOrderEmb.trans I) := by
  apply RelEmbedding.ext
  intro j
  change (I ((i.rev.succAbove j).rev)).rev = (I (i.succAbove j.rev)).rev
  rw [Fin.rev_succAbove, Fin.rev_rev]

private theorem swapWedgeLinear_apply {M N : Type} [CommRing M] [Algebra S M] [CommRing N] [Algebra S N]
    (e : M ≃ₐ[S] N) (b : ℕ) (x : (Fin b ↪o Fin 2) → M) (I : Fin b ↪o Fin 2) :
    swapWedgeLinear e b x I = (if b = 2 then -1 else (1 : ℤ)) • e (x (reverseWedge I)) := rfl

private theorem jackson_diff_coeff {M : Type} [AddCommGroup M] [Module S M]
    (deriv : Fin 2 → M →ₗ[S] M) (b : ℕ) (x : (Fin b ↪o Fin 2) → M) (I : Fin (b+1) ↪o Fin 2) :
    jacksonDifferential deriv b x I =
      ∑ j : Fin (b+1), (-1 : ℤ)^j.val • deriv (I j) (x (j.succAboveOrderEmb.trans I)) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem swapWedge_comm {M N : Type} [CommRing M] [Algebra S M] [CommRing N] [Algebra S N]
    (e : M ≃ₐ[S] N) (derivM : Fin 2 → M →ₗ[S] M) (derivN : Fin 2 → N →ₗ[S] N)
    (he : ∀ i x, derivN i (e x) = e (derivM i.rev x))
    (b : ℕ) (x : (Fin b ↪o Fin 2) → M) :
    jacksonDifferential derivN b (swapWedgeLinear e b x) =
      swapWedgeLinear e (b+1) (jacksonDifferential derivM b x) := by
  funext I
  rcases b with _ | _ | b
  · simp only [jackson_diff_coeff, swapWedgeLinear_apply, show (0 : ℕ) ≠ 2 by decide,
      show (0+1 : ℕ) ≠ 2 by decide, ite_false, one_smul]
    change (∑ j : Fin 1, (-1 : ℤ)^j.val • (derivN (I j)) (e (x (reverseWedge (j.succAboveOrderEmb.trans I))))) =
      e (∑ j : Fin 1, (-1 : ℤ)^j.val •
        derivM ((reverseWedge I) j) (x (j.succAboveOrderEmb.trans (reverseWedge I))))
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, one_smul, he]
    have h₀ : (0 : Fin 1).rev = 0 := rfl
    rw [← reverseWedge_omit, h₀]
    rfl
  · simp only [jackson_diff_coeff, swapWedgeLinear_apply, show (0+1 : ℕ) ≠ 2 by decide,
      show (0+1+1 : ℕ) = 2 from rfl, ite_true, ite_false, one_smul]
    change (∑ j : Fin 2, (-1 : ℤ)^j.val • (derivN (I j)) (e (x (reverseWedge (j.succAboveOrderEmb.trans I))))) =
      (-1 : ℤ) • e (∑ j : Fin 2, (-1 : ℤ)^j.val •
        derivM ((reverseWedge I) j) (x (j.succAboveOrderEmb.trans (reverseWedge I))))
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      he, ← reverseWedge_omit, map_add, neg_one_zsmul, neg_add]
    have h₀ : (0 : Fin 2).rev = 1 := rfl
    have h₁ : (1 : Fin 2).rev = 0 := rfl
    rw [h₀, h₁]
    simp only [map_neg, neg_neg]
    change _ = _ + _
    exact add_comm _ _
  · have hc := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at hc
    omega

private theorem swap_jackson_complex {M N : Type} [CommRing M] [Algebra S M] [CommRing N] [Algebra S N]
    (e : M ≃ₐ[S] N) (derivM : Fin 2 → M →ₗ[S] M) (derivN : Fin 2 → N →ₗ[S] N)
    (cD : ∀ i j, Function.Commute (derivM i) (derivM j)) (cE : ∀ i j, Function.Commute (derivN i) (derivN j))
    (he : ∀ i x, derivN i (e x) = e (derivM i.rev x)) :
    ∃ f : jacksonComplex derivM cD ≅ jacksonComplex derivN cE, ∀ b x I,
      f.hom.f b x I = (if b = 2 then -1 else (1 : ℤ)) • e (x (reverseWedge I)) := by
  let f (b : ℕ) : (jacksonComplex derivM cD).X b ≅ (jacksonComplex derivN cE).X b :=
    (swapWedgeLinear e b).toModuleIso
  have hf (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j) :
      (f i).hom ≫ (jacksonComplex derivN cE).d i j = (jacksonComplex derivM cD).d i j ≫ (f j).hom := by
    have hj : j = i + 1 := hij.symm
    subst j
    rw [show (jacksonComplex derivM cD).d i (i+1) = ModuleCat.ofHom (jacksonDifferential derivM i) from
        CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin 2) → M))
          (fun b => ModuleCat.ofHom (jacksonDifferential derivM b)) i,
      show (jacksonComplex derivN cE).d i (i+1) = ModuleCat.ofHom (jacksonDifferential derivN i) from
        CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin 2) → N))
          (fun b => ModuleCat.ofHom (jacksonDifferential derivN b)) i]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => swapWedge_comm e derivM derivN he i x)
  exact ⟨HomologicalComplex.Hom.isoOfComponents f hf, fun _ _ _ => rfl⟩

private theorem toric_swap_equiv {U W : ToricPresentation 2 P[1]}
    (huw : ∀ i : Fin 2, U.ε (MvPolynomial.X i.rev) = W.ε (MvPolynomial.X i)) :
    ∃ e : W.coeff ≃ₐ[S] U.coeff,
      (∀ i : Fin 2, e (W.polynomial (MvPolynomial.X i)) = U.polynomial (MvPolynomial.X i.rev)) ∧
      ∀ i x, U.partialOp i (e x) = e (W.partialOp i.rev x) := by
  have hwu (i : Fin 2) : W.ε (MvPolynomial.X i.rev) = U.ε (MvPolynomial.X i) := by
    rw [← huw, Fin.rev_rev]
  obtain ⟨f, hf⟩ := ToricPresentation.exists_rename (U := W) U Fin.rev huw
  obtain ⟨g, hg⟩ := ToricPresentation.exists_rename (U := U) W Fin.rev hwu
  let ρ := MvPolynomial.rename (R := S) (@Fin.rev 2)
  have hρ : ρ.comp ρ = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.rename_X, Fin.rev_rev, AlgHom.id_apply]
  have hcomp {U W : ToricPresentation 2 P[1]}
      (f : PresentationMap U.toAmbient U.J W.toAmbient W.J)
      (g : PresentationMap W.toAmbient W.J U.toAmbient U.J)
      (hf : f.toRingHom = ρ.toRingHom) (hg : g.toRingHom = ρ.toRingHom) :
      g.comp f = PresentationMap.id U.toAmbient U.J := by
    apply rename_map_ext
    apply RingHom.ext
    intro x
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x =
      (TauCeti.PreLambdaHom.id U.lambda).toRingHom x
    have hfx : f.toPreLambdaHom x = ρ x := RingHom.congr_fun hf x
    have hgx (y : P[2]) : g.toPreLambdaHom y = ρ y := RingHom.congr_fun hg y
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply,
      TauCeti.PreLambdaHom.coe_id, id_eq, hfx, hgx]
    exact AlgHom.congr_fun hρ x
  let F : W.coeff →ₐ[S] U.coeff :=
    { W.localCompletedMap U.toPresentation poly₂ poly₂ f with
      commutes' := ToricPresentation.completedMap_over U f }
  let e := AlgEquiv.ofBijective F
    ⟨(coeff_map_leftInverse f g (hcomp f g hf hg)).injective,
     (coeff_map_leftInverse g f (hcomp g f hg hf)).surjective⟩
  have hX (i : Fin 2) : f.toRingHom (MvPolynomial.X i) = MvPolynomial.X i.rev := by
    rw [hf]
    exact MvPolynomial.rename_X _ _
  refine ⟨e, fun i => (coeff_map_polynomial f _).trans (congrArg U.polynomial (hX i)), fun i x => ?_⟩
  have hn (l : Fin 2) (hl : l ≠ i.rev) : i ∉ (f.toRingHom (MvPolynomial.X l)).vars := by
    rw [hX, MvPolynomial.vars_X, Finset.mem_singleton]
    exact fun he => hl (Fin.rev_injective (he.symm.trans (Fin.rev_rev i).symm))
  exact Presentation.jacksonCcD_natural W.toric U.toric f i.rev i
    ((hX i.rev).trans (congrArg MvPolynomial.X (Fin.rev_rev i))) hn x

end

section

private theorem line_translation_etale
    (τ : P[1] →ₐ[S] P[1]) (hτ : τ t = t+1) : τ.toRingHom.Etale := by
  let τ' : P[1] →ₐ[S] P[1] := MvPolynomial.aeval (fun _ => t-1)
  have hτ' : τ' t = t-1 := MvPolynomial.aeval_X _ _
  have hinv : Function.LeftInverse τ' τ := by
    have hc : τ'.comp τ = AlgHom.id S _ := by
      apply MvPolynomial.algHom_ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [AlgHom.comp_apply, hτ, map_add, hτ', map_one, sub_add_cancel, AlgHom.id_apply]
    exact AlgHom.congr_fun hc
  have hsurj : Function.RightInverse τ' τ := by
    have hc : τ.comp τ' = AlgHom.id S _ := by
      apply MvPolynomial.algHom_ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [AlgHom.comp_apply, hτ', map_sub, hτ, map_one, add_sub_cancel_right, AlgHom.id_apply]
    exact AlgHom.congr_fun hc
  exact RingHom.Etale.of_bijective ⟨hinv.injective, hsurj.surjective⟩

private theorem reverseWedge_line {b : ℕ} (I : Fin b ↪o Fin 1) :
    reverseWedge (I.trans ((1 : Fin 2).rev.succAboveOrderEmb)) =
      I.trans (Fin.castLEOrderEmb (Nat.le_add_right 1 1)) := by
  apply RelEmbedding.ext
  intro i
  have hi : I i = 0 := Subsingleton.elim _ _
  have hi' : I i.rev = 0 := Subsingleton.elim _ _
  change (((1 : Fin 2).rev).succAbove (I i.rev)).rev = Fin.castLE (Nat.le_add_right 1 1) (I i)
  rw [hi, hi']
  rfl

private theorem reverseWedge_aux {b : ℕ} (J : Fin b ↪o Fin 2) (i : Fin b) (hi : J i ≠ 1) :
    ∃ k, 1 ≤ ((reverseWedge J) k).val := by
  have hi₀ : J i = 0 := Fin.ext (by
    have hn : (J i).val ≠ 1 := fun h => hi (Fin.ext h)
    omega)
  refine ⟨i.rev, ?_⟩
  change 1 ≤ ((J (i.rev.rev)).rev).val
  rw [Fin.rev_rev, hi₀]
  decide

private theorem comparison_Y :
    ∃ F : EtaleFrame 1 P[1], F.g t = t+1 ∧
      ∃ s : hat(P[1]) →ₐ[S] frame.presentation.coeff, s (F.t 0) = frame.presentation.polynomial Y ∧
        ∃ f : F.L ⟶ frame.presentation.K, QuasiIso f ∧ ∀ b (x : F.L.X b),
          (∀ I : Fin b ↪o Fin 1, f.f b x (I.trans ((1 : Fin 2).rev.succAboveOrderEmb)) = s (x I)) ∧
          ∀ J : Fin b ↪o Fin 2, (∃ i, J i ≠ 1) → f.f b x J = 0 := by
  let τ : P[1] →ₐ[S] P[1] := MvPolynomial.aeval (fun _ => t+1)
  have hτ : τ t = t+1 := MvPolynomial.aeval_X _ _
  let U := frame.presentation
  let ρ := MvPolynomial.rename (R := S) (@Fin.rev 2)
  let W : ToricPresentation 2 P[1] :=
    { U with
      ε := U.ε.comp ρ
      onto := U.onto.comp (MvPolynomial.renameEquiv S Fin.revPerm).surjective }
  have hε (i : Fin 2) : W.ε (MvPolynomial.X i) = U.ε (MvPolynomial.X i.rev) := by
    change U.ε (ρ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
  let F : FramedPresentation 1 1 P[1] :=
    ⟨⟨τ, line_translation_etale τ hτ⟩, W, fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hε 0).trans (exists_frame.choose_spec.2.2.trans hτ.symm)⟩
  obtain ⟨e, he, hd⟩ := toric_swap_equiv (U := U) (W := W) fun i => (hε i).symm
  let c := CompletionPair.localPolynomial W.toPresentation poly₂
  let c' := CompletionPair.localPolynomial U.toPresentation poly₂
  obtain ⟨f, hf⟩ := swap_jackson_complex e W.partialOp U.partialOp
    (c.jacksonCcD_commute W.toric) (c'.jacksonCcD_commute U.toric) hd
  let iso : W.K ≅ U.K := f
  have hcoh : QuasiIso F.comparison := F.quasiIso_comparison
  let s := e.toAlgHom.comp F.sectionQ
  refine ⟨F.toEtaleFrame, ?_, s, ?_, F.comparison ≫ iso.hom, inferInstance, fun b x => ⟨?_, ?_⟩⟩
  · exact hτ
  · exact (congrArg e (framed_section_coord F)).trans (he 0)
  · intro I
    have hb : b ≤ 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
    change f.hom.f b (F.comparison.f b x) (I.trans ((1 : Fin 2).rev.succAboveOrderEmb)) = _
    refine (hf b (F.comparison.f b x) _).trans ?_
    simp only [show b ≠ 2 by omega, ite_false, one_smul, reverseWedge_line I]
    exact congrArg e (F.comparison_coord b x I)
  · rintro J ⟨i, hi⟩
    have haux := reverseWedge_aux J i hi
    change f.hom.f b (F.comparison.f b x) J = _
    refine (hf b (F.comparison.f b x) J).trans ?_
    exact (congrArg (fun a : W.coeff => (if b = 2 then -1 else (1 : ℤ)) • e a)
      (F.comparison_aux b x _ haux)).trans ((congrArg (_ • ·) (map_zero e)).trans (smul_zero _))

end

/-- Paper: Complete Example I.3.2.3.2, p. 87. Both coordinate complexes have quasi-isomorphisms
into the very same plane complex. Each comparison uses its own lift on functions,
and sends its exterior symbol to the corresponding plane coordinate symbol. -/
theorem both_comparisons (j : Fin 2) :
    ∃ F : EtaleFrame 1 P[1], F.g t = (if j = 0 then t else t+1) ∧
      ∃ s : hat(P[1]) →ₐ[S] frame.presentation.coeff, s (F.t 0) = frame.presentation.polynomial (MvPolynomial.X j) ∧
        ∃ f : F.L ⟶ frame.presentation.K, QuasiIso f ∧ ∀ b (x : F.L.X b),
          (∀ I : Fin b ↪o Fin 1, f.f b x (I.trans (Fin.succAboveOrderEmb j.rev)) = s (x I)) ∧
          ∀ J : Fin b ↪o Fin 2, (∃ i, J i ≠ j) → f.f b x J = 0 := by
  have h0 : ((0 : Fin 2).rev).succAboveOrderEmb = Fin.castLEOrderEmb (Nat.le_add_right 1 1) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  by_cases hj : j = 0
  · subst j
    have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
    refine ⟨frame.toEtaleFrame, by rw [hg, AlgHom.id_apply, ite_eq_left rfl], frame.sectionQ,
      framed_section_coord frame, frame.comparison, frame.quasiIso_comparison, fun b x => ⟨?_, ?_⟩⟩
    · intro I
      rw [h0]
      exact frame.comparison_coord b x I
    · rintro J ⟨i, hi⟩
      apply frame.comparison_aux
      exact ⟨i, Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))⟩
  have hj₁ : j = 1 := by
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    exact Fin.ext (by omega)
  subst j
  simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using comparison_Y

section

/-- The specialization at q = 3 survives the second h-adic quotient modulo four. -/
private theorem line_mod_four (a : ZMod 4) :
    ∃ f : hat(P[1]) →+* ZMod 4,
      f (algebraMap S _ (2+h)) = 0 ∧ f (algebraMap P[1] _ t) = a := by
  let v := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) (3 : ZMod 4)
  let f : P[1] →+* ZMod 4 := MvPolynomial.eval₂Hom v (fun _ => a)
  let I : Ideal P[1] := hIdeal(P[1])
  have hh : v h = 2 := by
    rw [h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    decide
  have hI : I ^ 2 ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    rw [map_pow, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, hh]
    decide
  let g := Ideal.Quotient.lift (I^2) f (fun _ hx => RingHom.mem_ker.mp (hI hx))
  refine ⟨g.comp (AdicCompletion.evalₐ I 2).toRingHom, ?_, ?_⟩
  · change g (AdicCompletion.evalₐ I 2 (algebraMap S (hat(P[1])) (2+h))) = 0
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, map_add, map_ofNat, hh]
    decide
  · change g (AdicCompletion.evalₐ I 2 (algebraMap P[1] _ t)) = a
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of,
      Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

end

/-- Paper: Complete Example I.3.2.3.2, p. 87. Evaluation along the graph has no integral
extension to the completed plane. Such an extension would send (2+h)u to 2t. -/
theorem no_graph_retraction :
    ¬ ∃ f : frame.presentation.coeff →ₐ[S] hat(P[1]), ∀ p : P[2],
      f (frame.presentation.polynomial p) = algebraMap P[1] _ (frame.presentation.ε p) := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg, ht⟩ := line_mod_four 1
  have hq : 1 + Polynomial.X = (2+h : S) := by rw [h]; ring
  have eqn : g (f (algebraMap S _ (1+Polynomial.X) * u)) =
      g (f (frame.presentation.polynomial (Y^2-X^2-1))) :=
    congrArg (fun z => g (f z)) fraction_equation
  rw [map_mul f, f.commutes, hq, map_mul g, hg, zero_mul, hf] at eqn
  have hx : frame.presentation.ε X = t := exists_frame.choose_spec.2.1
  have hy : frame.presentation.ε Y = t + 1 := exists_frame.choose_spec.2.2
  simp only [map_sub, map_pow, map_one, hx, hy, map_add, ht] at eqn
  exact (by decide : ¬ (0 : ZMod 4) = (1+1)^2 - 1^2 - 1) eqn

/-- Paper: Complete Example I.3.2.3.2, p. 87. Reduction and the classical augmentation
evaluate the fraction at the graph to the special-fibre coordinate. -/
theorem special_graph_value : frame.presentation.specialAug ((Dord).rho fractionD) =
    Ideal.Quotient.mk _ t := by
  let U := frame.presentation.toPresentation
  let poly : ∃ n, Nonempty (P[n] ≃ₐ[S] P[2]) := ⟨2, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨e, he⟩ := U.localRho_factors poly
  let f := U.specialAug.comp (U.localRho poly)
  have hcoeff (p : P[2]) : f (algebraMap P[2] D p) = Ideal.Quotient.mk _ (U.ε p) := by
    change U.specialAug (U.localRho poly (algebraMap P[2] D p)) = _
    rw [he, RingHom.comp_apply]
    change U.specialAug (e (reduction D 1 (algebraMap P[2] D p))) = _
    have ha : e (reduction D 1 (algebraMap P[2] D p)) = algebraMap P[2] U.C p := e.commutes p
    rw [ha]
    exact RingHom.congr_fun U.specialAug_spec.1 p
  have hh : Ideal.Quotient.mk (level (algebraMap S P[1] h) 1) (algebraMap S P[1] h) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one]
    exact Ideal.mem_span_singleton_self _
  have hq : qInt 2 = (2+h : S) := by rw [qInt_two, h]; ring
  have htwo : f (algebraMap P[2] D (MvPolynomial.C (qInt 2))) = 2 := by
    rw [hcoeff, ← MvPolynomial.algebraMap_eq, U.ε.commutes, hq,
      map_add, map_add, map_ofNat, map_ofNat, hh, add_zero]
  have hx : U.ε X = t := exists_frame.choose_spec.2.1
  have hy : U.ε Y = t + 1 := exists_frame.choose_spec.2.2
  have heq := congrArg f fractionD_equation
  rw [map_mul, htwo, hcoeff] at heq
  simp only [map_sub, map_pow, map_one, hx, hy, map_add] at heq
  let I := level (algebraMap S P[1] h) 1
  have heq' : 2 * f fractionD = 2 * Ideal.Quotient.mk I t := heq.trans (by ring)
  let g := (Ideal.quotEquivOfEq (show I = hIdeal(P[1]) from pow_one _)).trans
    (specialPolynomialEquiv 1)
  change f fractionD = Ideal.Quotient.mk I t
  apply g.injective
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin 1) ℤ) ≠ 0 by
    exact OfNat.ofNat_ne_zero 2)
  simpa only [map_mul, map_ofNat] using congrArg g heq'

section

private theorem line_d (z : hat(P[1])) :
    frame.L.d 0 1 (fun _ => z) = fun _ => frame.partialOp 0 z := by
  have hd : frame.L.d 0 1 = ModuleCat.ofHom (jacksonDifferential frame.partialOp 0) :=
    CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin 1) → hat(P[1])))
      (fun b => ModuleCat.ofHom (jacksonDifferential frame.partialOp b)) 0
  funext I
  rw [hd]
  have hI : I 0 = 0 := Subsingleton.elim _ _
  change jacksonDifferential frame.partialOp 0 (fun _ => z) I = _
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  change (∑ j : Fin 1, (-1 : ℤ)^j.val • frame.partialOp (I j) z) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hI]

end

section

local notation "R₀" => red(P[1])
local notation "I₀" => hIdeal(P[1])
local notation "C₀" => Presentation.C (ToricPresentation.toPresentation V)
private def planePD : System C₀ := pdSystem (V).specialEnvelope.object.dividedPowers

private def classicalAug : C₀ →+* R₀ :=
  (Ideal.quotEquivOfEq (pow_one I₀)).toRingHom.comp (V).specialAug

private theorem classicalAug_coeff (p : P[2]) :
    classicalAug (algebraMap P[2] C₀ p) = Ideal.Quotient.mk I₀ ((V).ε p) := by
  have he := RingHom.congr_fun (V).specialAug_spec.1 p
  change (V).specialAug (algebraMap P[2] C₀ p) = Ideal.Quotient.mk _ ((V).ε p) at he
  exact (congrArg (Ideal.quotEquivOfEq (pow_one I₀)) he).trans (Ideal.quotEquivOfEq_mk _ _)

open scoped Pointwise in
private theorem classicalAug_kills : planePD.level 1 ≤ RingHom.ker classicalAug := by
  intro x hx
  have hm : x ∈ (V).specialEnvelope.object.ideal := by
    change x ∈ ((1 : ℕ).factorial : (V).specialEnvelope.object) •
      (V).specialEnvelope.object.dividedPowers.pdFiltration 1 at hx
    rwa [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hx
  exact RingHom.mem_ker.mpr (by
    change (Ideal.quotEquivOfEq (pow_one I₀)) ((V).specialAug x) = 0
    exact (congrArg (Ideal.quotEquivOfEq (pow_one I₀))
      (RingHom.mem_ker.mp ((V).specialAug_spec.2 hm))).trans (map_zero _))

private def classicalAugQuot : (C₀ ⧸ planePD.level 1) →+* R₀ :=
  Ideal.Quotient.lift _ classicalAug (fun _ hx => RingHom.mem_ker.mp (classicalAug_kills hx))

private def graphAug : (V).coeff →+* R₀ :=
  let ord := (Dord)
  let e := ord.specialFiberEquiv
  let proj : planePD.limit →+* C₀ ⧸ planePD.level 1 :=
    (Pi.evalRingHom (fun n => C₀ ⧸ planePD.level n) 1).comp planePD.limit.subtype
  let I : Ideal (V).coeff := Ideal.span {parameter ord.HLimit}
  classicalAugQuot.comp (proj.comp (e.toRingHom.comp (Ideal.Quotient.mk I)))

private theorem graph_rho_coeff (p : P[2]) :
    (Dord).rho (algebraMap P[2] D p) = algebraMap P[2] C₀ p := by
  obtain ⟨e, he⟩ := (V).toPresentation.localRho_factors poly₂
  change (V).toPresentation.localRho poly₂ (algebraMap P[2] D p) = _
  rw [he, RingHom.comp_apply]
  exact e.commutes p

private theorem graphAug_of (x : D) :
    graphAug ((Dord).HSystem.of x) = classicalAug ((Dord).rho x) := by
  have he := (Dord).exists_specialFiberEquiv.choose_spec ((Dord).HSystem.of x) 1 x rfl
  rw [graphAug]
  change classicalAugQuot (((Dord).specialFiberEquiv (Ideal.Quotient.mk _
    ((Dord).HSystem.of x))).val 1) = _
  exact congrArg classicalAugQuot he

private theorem graphAug_polynomial (p : P[2]) :
    graphAug ((V).polynomial p) = Ideal.Quotient.mk I₀ ((V).ε p) :=
  (graphAug_of _).trans (((congrArg classicalAug (graph_rho_coeff p))).trans (classicalAug_coeff p))

private def lineDeriv : Derivation ℤ R₀ R₀ := (frame.reduced_partial 0).choose

private theorem lineDeriv_coord : lineDeriv (Ideal.Quotient.mk I₀ t) = 1 := by
  have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
  have ht : frame.t 0 = algebraMap P[1] (hat(P[1])) t := by rw [EtaleFrame.t, hg, AlgHom.id_apply]
  have he := (frame.reduced_partial 0).choose_spec.2 (0 : Fin 1)
  change lineDeriv (AdicCompletion.evalOneₐ I₀ (frame.t 0)) = _
    at he
  rw [ht, ite_eq_left rfl] at he
  exact he

private theorem graph_pderiv_polynomial {M : Type} [CommRing M] (g : P[2] →+* M)
    (δ : Derivation ℤ M M) (hC : ∀ s, δ (g (MvPolynomial.C s)) = 0)
    (hX : ∀ i : Fin 2, δ (g (MvPolynomial.X i)) = 1) (p : P[2]) :
    δ (g p) = g (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [hC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, add_zero, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_add_add_comm]
  | mul_X p i hp =>
    have hd : MvPolynomial.pderiv 0 (MvPolynomial.X i : P[2]) +
        MvPolynomial.pderiv 1 (MvPolynomial.X i : P[2]) = 1 := by
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, rfl⟩
      · subst i
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        change MvPolynomial.pderiv 0 Y + MvPolynomial.pderiv 1 Y = 1
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    rw [map_mul, Derivation.leibniz, hX, hp, smul_eq_mul, smul_eq_mul]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    rw [show MvPolynomial.pderiv 0 p * MvPolynomial.X i +
          p * MvPolynomial.pderiv 0 (MvPolynomial.X i) +
        (MvPolynomial.pderiv 1 p * MvPolynomial.X i + p * MvPolynomial.pderiv 1 (MvPolynomial.X i)) =
        p * (MvPolynomial.pderiv 0 (MvPolynomial.X i) + MvPolynomial.pderiv 1 (MvPolynomial.X i)) +
        MvPolynomial.X i * (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p) by ring]
    simp only [hd, mul_one, map_add, map_mul]

private theorem graphAug_pderiv (p : P[2]) :
    lineDeriv (classicalAug (algebraMap P[2] C₀ p)) =
      classicalAug (algebraMap P[2] C₀ (MvPolynomial.pderiv 0 p + MvPolynomial.pderiv 1 p)) := by
  let g := classicalAug.comp (algebraMap P[2] C₀)
  have hx : g X = Ideal.Quotient.mk I₀ t :=
    (classicalAug_coeff X).trans (congrArg (Ideal.Quotient.mk I₀) exists_frame.choose_spec.2.1)
  have hy : g Y = Ideal.Quotient.mk I₀ t + 1 := by
    rw [show g Y = Ideal.Quotient.mk I₀ ((V).ε Y) from classicalAug_coeff Y,
      show (V).ε Y = t+1 from exists_frame.choose_spec.2.2, map_add, map_one]
  have hX (i : Fin 2) : lineDeriv (g (MvPolynomial.X i)) = 1 := by
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, rfl⟩
    · rw [hi, hx, lineDeriv_coord]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change lineDeriv (g Y) = 1
      rw [hy, map_add, lineDeriv_coord, lineDeriv.map_one_eq_zero, add_zero]
  have hC : g.comp MvPolynomial.C = (Int.castRingHom R₀).comp (Polynomial.evalRingHom 1) := by
    apply Polynomial.ringHom_ext
    · intro z
      change (g.comp MvPolynomial.C) (z : S) = ((Int.castRingHom R₀).comp (Polynomial.evalRingHom 1)) (z : S)
      rw [map_intCast, map_intCast]
    · have hq : Polynomial.evalRingHom (1 : ℤ) Polynomial.X = 1 := Polynomial.eval_X
      simp only [RingHom.comp_apply, hq, map_one]
      have hh : g (MvPolynomial.C h) = 0 := by
        rw [show g (MvPolynomial.C h) = Ideal.Quotient.mk I₀ ((V).ε (MvPolynomial.C h)) from
          classicalAug_coeff _, MvPolynomial.algHom_C]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have he := (map_sub (g.comp MvPolynomial.C) Polynomial.X 1)
      change g (MvPolynomial.C h) = g (MvPolynomial.C Polynomial.X) - (g.comp MvPolynomial.C) 1 at he
      rw [map_one, hh] at he
      exact sub_eq_zero.mp he.symm
  exact graph_pderiv_polynomial g lineDeriv (fun s =>
    (congrArg lineDeriv (RingHom.congr_fun hC s)).trans (lineDeriv.map_intCast _)) hX p

private theorem classical_polynomial_multiple (a : C₀) :
    ∃ (z : ℤ), z ≠ 0 ∧ ∃ p : P[2], z • a = algebraMap P[2] C₀ p := by
  obtain ⟨e, he, hcoef⟩ := local_integral_fiber_embedding (V).toPresentation poly₂
  let P₀ := trunc (CommAlgCat.of P[2] P[2]) 1
  let Q := ℚ ⊗[ℤ] P₀
  let : Algebra P₀ Q := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid P₀ (Submonoid.pos ℤ)
  have : IsLocalization M Q := IsLocalization.tensorRight ℚ (Submonoid.pos ℤ)
  obtain ⟨⟨b, m⟩, hm⟩ := IsLocalization.surj M (e a)
  obtain ⟨z, hz, hz'⟩ := m.property
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨z, ne_of_gt hz, p, he ?_⟩
  have hp := RingHom.congr_fun hcoef p
  change e (algebraMap P[2] C₀ p) = Algebra.TensorProduct.includeRight (algebraMap P[2] P₀ p) at hp
  rw [map_zsmul, hp, zsmul_eq_mul, mul_comm]
  let inc : P₀ →ₐ[ℤ] Q := Algebra.TensorProduct.includeRight
  have hzmap : inc m.val = (z : Q) :=
    (congrArg inc (show (z : P₀) = m.val from hz').symm).trans (map_intCast inc z)
  have hm' : e a * inc m.val = inc (algebraMap P[2] P₀ p) := hm
  rw [hzmap] at hm'
  exact hm'

private theorem graph_deriv_sum (a : C₀) :
    let c := CompletionPair.localPolynomial (V).toPresentation poly₂
    let δ₀ := (c.jackson_specialFiber (V).toric 0).choose
    let δ₁ := (c.jackson_specialFiber (V).toric 1).choose
    lineDeriv (classicalAug a) = classicalAug (δ₀ a) + classicalAug (δ₁ a) := by
  intro c δ₀ δ₁
  obtain ⟨z, hz, p, hp⟩ := classical_polynomial_multiple a
  have h₀ : δ₀ (algebraMap P[2] C₀ p) =
      algebraMap P[2] C₀ (MvPolynomial.pderiv 0 p) :=
    (c.jackson_specialFiber (V).toric 0).choose_spec.2.1 p
  have h₁ : δ₁ (algebraMap P[2] C₀ p) =
      algebraMap P[2] C₀ (MvPolynomial.pderiv 1 p) :=
    (c.jackson_specialFiber (V).toric 1).choose_spec.2.1 p
  have h : z • lineDeriv (classicalAug a) = z • (classicalAug (δ₀ a) + classicalAug (δ₁ a)) := by
    calc
      _ = lineDeriv (classicalAug (z • a)) := by rw [map_zsmul, map_zsmul]
      _ = classicalAug (δ₀ (z • a)) + classicalAug (δ₁ (z • a)) := by
        rw [hp, h₀, h₁, graphAug_pderiv, map_add, map_add]
      _ = _ := by simp only [map_zsmul, smul_add]
  apply (specialPolynomialEquiv 1).injective
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hz : (z : MvPolynomial (Fin 1) ℤ) ≠ 0)
  simpa only [zsmul_eq_mul, map_mul, map_intCast] using congrArg (specialPolynomialEquiv 1) h

private theorem graphAug_partial (x : (V).coeff) :
    lineDeriv (graphAug x) = graphAug ((V).partialOp 0 x) + graphAug ((V).partialOp 1 x) := by
  let c := CompletionPair.localPolynomial (V).toPresentation poly₂
  let e := (Dord).specialFiberEquiv
  let r := fun z : (V).coeff => e (Ideal.Quotient.mk _ z)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((r x).val 2)
  have ha' : (r x).val 1 = Ideal.Quotient.mk (planePD.level 1) a := by
    have he := planePD.compat (r x) (Nat.le_succ 1)
    exact ((congrArg (Ideal.Quotient.factor (planePD.anti (Nat.le_succ 1))) ha).trans he).symm
  have he₀ := c.jackson_completedFiber (V).toric 0 x 1 a ha.symm
  have he₁ := c.jackson_completedFiber (V).toric 1 x 1 a ha.symm
  have h (z : (V).coeff) (b : C₀) (hb : (r z).val 1 = Ideal.Quotient.mk (planePD.level 1) b) :
      graphAug z = classicalAug b := by
    rw [graphAug]
    change classicalAugQuot ((r z).val 1) = _
    rw [hb]
    rfl
  exact (congrArg lineDeriv (h x a ha')).trans ((graph_deriv_sum a).trans
    (congrArg₂ (· + ·) (h _ _ he₀).symm (h _ _ he₁).symm))

end

section

local notation "R₀" => red(P[1])
local notation "I₀" => hIdeal(P[1])
local notation "q₀" => Polynomial.evalRingHom (1 : ℤ)
local notation "red₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q₀) (ComplexShape.up ℕ)

private theorem line_base_eval (s : S) : algebraMap S R₀ s = (q₀ s : R₀) := by
  have hh : (algebraMap S R₀) h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hx : (algebraMap S R₀) h = algebraMap S R₀ Polynomial.X - 1 :=
    (map_sub (algebraMap S R₀) Polynomial.X 1).trans (by rw [map_one])
  have he : algebraMap S R₀ = (Int.castRingHom R₀).comp q₀ := by
    apply Polynomial.ringHom_ext
    · intro z
      change (algebraMap S R₀) (z : S) = ((Int.castRingHom R₀).comp q₀) (z : S)
      rw [map_intCast, map_intCast]
    · have hq : q₀ Polynomial.X = 1 := Polynomial.eval_X
      rw [RingHom.comp_apply, hq, map_one]
      exact sub_eq_zero.mp (hx.symm.trans hh)
  exact RingHom.congr_fun he s

private theorem graphAug_base (s : S) : graphAug (algebraMap S (V).coeff s) = (q₀ s : R₀) :=
  (graphAug_polynomial (MvPolynomial.C s)).trans
    ((congrArg (Ideal.Quotient.mk I₀) (MvPolynomial.algHom_C (V).ε s)).trans (line_base_eval s))

private theorem evalLine_sub {x y : hat(P[1])}
    (hxy : AdicCompletion.evalOneₐ I₀ x = AdicCompletion.evalOneₐ I₀ y) :
    ∃ w : hat(P[1]), x - y = (algebraMap S (hat(P[1])) h) * w := by
  let e := AdicCompletion.evalOneₐ I₀
  have he : x-y ∈ RingHom.ker e.toRingHom := RingHom.mem_ker.mpr (by
    change e (x-y) = 0
    rw [map_sub, hxy, sub_self])
  rw [AdicCompletion.ker_evalOneₐ_eq_map I₀ (Submodule.fg_span_singleton _), Ideal.map_span,
    Set.image_singleton] at he
  exact Ideal.mem_span_singleton.mp he

private def lineLift : R₀ →+* hat(P[1]) :=
  (algebraMap P[1] _).comp
    ((MvPolynomial.map (algebraMap ℤ S)).comp (specialPolynomialEquiv 1).toRingHom)

private theorem lineLift_eval (x : R₀) : AdicCompletion.evalOneₐ I₀ (lineLift x) = x := by
  let E := specialPolynomialEquiv 1
  let f := (E.toRingHom.comp (Ideal.Quotient.mk I₀)).comp (MvPolynomial.map (algebraMap ℤ S))
  have hf : f.toIntAlgHom = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (Ideal.Quotient.mk I₀ (MvPolynomial.map (algebraMap ℤ S) (MvPolynomial.X i))) = _
    rw [MvPolynomial.map_X]
    exact specialPolynomialEquiv_X 1 i
  apply E.injective
  have h := AlgHom.congr_fun hf (E x)
  change E (Ideal.Quotient.mk I₀ (MvPolynomial.map (algebraMap ℤ S) (E x))) = E x at h
  exact h

private theorem graphAug_section (x : hat(P[1])) :
    graphAug (frame.sectionQ x) = AdicCompletion.evalOneₐ I₀ x := by
  let ev := (AdicCompletion.evalOneₐ I₀).restrictScalars S
  let g : hat(P[1]) →ₐ[S] R₀ :=
    { graphAug.comp frame.sectionQ.toRingHom with
      commutes' := fun s => (congrArg graphAug (frame.sectionQ.commutes s)).trans
        ((graphAug_base s).trans (line_base_eval s).symm) }
  let inP := IsScalarTower.toAlgHom S P[1] (hat(P[1]))
  have hp : g.comp inP = ev.comp inP := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
    have ht : frame.t 0 = inP t := by rw [EtaleFrame.t, hg, AlgHom.id_apply]; rfl
    change graphAug (frame.sectionQ (inP t)) = Ideal.Quotient.mk I₀ t
    rw [← ht, framed_section_coord, graphAug_polynomial]
    exact congrArg (Ideal.Quotient.mk I₀) exists_frame.choose_spec.2.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ev x)
  have hh : AdicCompletion.evalOneₐ I₀ x = AdicCompletion.evalOneₐ I₀ (inP b) := hb.symm
  obtain ⟨w, hw⟩ := evalLine_sub hh
  have he : g (x-inP b) = 0 := by
    rw [hw, map_mul, g.commutes]
    have hzero : (algebraMap S R₀) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hzero, zero_mul]
  have he' : g x = g (inP b) := by rwa [map_sub, sub_eq_zero] at he
  exact he'.trans ((AlgHom.congr_fun hp b).trans hh.symm)

private theorem reduced_line_congr (b : ℕ) (x y : frame.L.X b)
    (hxy : ∀ I : Fin b ↪o Fin 1, AdicCompletion.evalOneₐ I₀ (x I) = AdicCompletion.evalOneₐ I₀ (y I)) :
    letI := (q₀).toAlgebra
    ((1 : ℤ) ⊗ₜ[S] x : ((red₀).obj frame.L).X b) = (1 : ℤ) ⊗ₜ[S] y := by
  let := (q₀).toAlgebra
  choose w hw using fun I => evalLine_sub (hxy I)
  have hs : x - y = h • (w : frame.L.X b) := by
    funext I
    exact (hw I).trans (Algebra.smul_def h (w I)).symm
  apply sub_eq_zero.mp
  change (1 : ℤ) ⊗ₜ[S] x - (1 : ℤ) ⊗ₜ[S] y = 0
  rw [← TensorProduct.tmul_sub, hs]
  have hq : q₀ h = 0 := by
    rw [h, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self]
  have hh : h • (1 : ℤ) = 0 :=
    (Algebra.smul_def h (1 : ℤ)).trans (by change q₀ h * 1 = 0; rw [hq, zero_mul])
  have he := TensorProduct.tmul_smul (R := S) (R' := S) h (1 : ℤ) (w : frame.L.X b)
  exact he.trans ((congrArg (fun z : ℤ => z ⊗ₜ[S] (w : frame.L.X b)) hh).trans (TensorProduct.zero_tmul _ _))

end

section

local notation "R₀" => red(P[1])
local notation "I₀" => hIdeal(P[1])
local notation "q₀" => Polynomial.evalRingHom (1 : ℤ)
local notation "red₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q₀) (ComplexShape.up ℕ)
local notation "embX" => Fin.castLEOrderEmb (Nat.le_add_right 1 1)
local notation "embY" => Fin.succAboveOrderEmb (0 : Fin 2)

private def graphLift (b : ℕ) (x : (V).K.X b) : frame.L.X b :=
  fun I => lineLift (graphAug (x (I.trans embX)) +
    if b = 1 then graphAug (x (I.trans embY)) else 0)

private theorem graphAug_smul (s : S) (z : (V).coeff) :
    graphAug (s • z) = (q₀ s) • graphAug z := by
  rw [Algebra.smul_def, map_mul, graphAug_base, zsmul_eq_mul]

private theorem conditional_graph_add {M N P : Type} [CommRing M] [CommRing N] [CommRing P]
    (f : M →+* N) (g : N →+* P) (a b a' b' : M) (aux : Prop) [Decidable aux] :
    g (f (a+b) + (if aux then f (a'+b') else 0)) =
      g (f a + (if aux then f a' else 0)) + g (f b + (if aux then f b' else 0)) := by
  by_cases haux : aux
  · simp only [haux, ite_true, map_add, add_add_add_comm]
  · simp only [haux, ite_false, add_zero, map_add]

private theorem conditional_graph_smul {M N P : Type}
    [CommRing M] [CommRing N] [CommRing P] [Algebra S M]
    (f : M →+* N) (g : N →+* P) (s : S) (c : ℤ) (hf : ∀ z, f (s • z) = c • f z)
    (a b : M) (aux : Prop) [Decidable aux] :
    g (f (s • a) + (if aux then f (s • b) else 0)) =
      c • g (f a + (if aux then f b else 0)) := by
  by_cases haux : aux <;> simp only [haux, ite_true, ite_false, add_zero, hf, ← smul_add, map_zsmul]

private def graphPre (b : ℕ) : (V).K.X b →ₛₗ[q₀] ((red₀).obj frame.L).X b :=
  letI := (q₀).toAlgebra
  letI : Algebra S (V).coeff := (V).coeff.algebra
  let f : (V).K.X b →ₛₗ[q₀] (ℤ ⊗[S] frame.L.X b) :=
    { toFun := fun x => (1 : ℤ) ⊗ₜ[S] graphLift b x
      map_add' := by
        intro x y
        have hl : graphLift b (x+y) = graphLift b x + graphLift b y := by
          funext I
          change lineLift (graphAug (x (I.trans embX) + y (I.trans embX)) +
            if b = 1 then graphAug (x (I.trans embY) + y (I.trans embY)) else 0) =
            graphLift b x I + graphLift b y I
          exact conditional_graph_add graphAug lineLift _ _ _ _ (b = 1)
        rw [hl, TensorProduct.tmul_add]
      map_smul' := by
        intro s x
        have hl : graphLift b (s • x) = (q₀ s) • graphLift b x := by
          funext I
          change lineLift (graphAug ((s • x) (I.trans embX)) +
            if b = 1 then graphAug ((s • x) (I.trans embY)) else 0) =
            (q₀ s) • lineLift (graphAug (x (I.trans embX)) +
            if b = 1 then graphAug (x (I.trans embY)) else 0)
          exact conditional_graph_smul (M := (V).coeff) graphAug lineLift s (q₀ s)
            (graphAug_smul s) (x (I.trans embX)) (x (I.trans embY)) (b = 1)
        rw [hl, TensorProduct.tmul_smul] }
  f

private def graphComp (b : ℕ) : ((red₀).obj (V).K).X b ⟶ ((red₀).obj frame.L).X b :=
  ((ModuleCat.extendRestrictScalarsAdj q₀).homEquiv _ _).symm
    (ModuleCat.semilinearMapAddEquiv q₀ _ _ (graphPre b))

private theorem graphComp_tmul (b : ℕ) (x : (V).K.X b) :
    letI := (q₀).toAlgebra
    graphComp b ((1 : ℤ) ⊗ₜ[S] x) = (1 : ℤ) ⊗ₜ[S] graphLift b x := by
  let := (q₀).toAlgebra
  rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change ((ModuleCat.extendRestrictScalarsAdj q₀).homEquiv _ _)
    (((ModuleCat.extendRestrictScalarsAdj q₀).homEquiv _ _).symm _) x = _
  rw [Equiv.apply_symm_apply, ModuleCat.semilinearMapAddEquiv]
  change graphPre b x = (1 : ℤ) ⊗ₜ[S] graphLift b x
  rw [graphPre]
  rfl

private theorem plane_d_zero (x : (V).K.X 0) (J : Fin 1 ↪o Fin 2) (I : Fin 0 ↪o Fin 2) :
    (V).K.d 0 1 x J = (V).partialOp (J 0) (x I) := by
  have hd : (V).K.d 0 1 = ModuleCat.ofHom (jacksonDifferential (V).partialOp 0) :=
    CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin 2) → (V).coeff))
      (fun b => ModuleCat.ofHom (jacksonDifferential (V).partialOp b)) 0
  have hI : (0 : Fin 1).succAboveOrderEmb.trans J = I :=
    RelEmbedding.ext fun i => Fin.elim0 i
  rw [hd]
  change jacksonDifferential (V).partialOp 0 x J = _
  refine (jackson_diff_coeff (V).partialOp 0 x J).trans ?_
  change (∑ j : Fin 1, (-1 : ℤ)^j.val • (V).partialOp (J j) (x (j.succAboveOrderEmb.trans J))) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hI]

private theorem graphComp_comm_eval (b : ℕ) (x : (V).K.X b) (I : Fin (b+1) ↪o Fin 1) :
    AdicCompletion.evalOneₐ I₀ (frame.L.d b (b+1) (graphLift b x) I) =
      AdicCompletion.evalOneₐ I₀ (graphLift (b+1) ((V).K.d b (b+1) x) I) := by
  have hcard : b+1 ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
  have hb : b = 0 := by omega
  subst b
  let J : Fin 0 ↪o Fin 2 := Fin.castLEOrderEmb (Nat.zero_le 2)
  have hx : graphLift 0 x = fun _ => lineLift (graphAug (x J)) := by
    funext K
    have hK : K.trans embX = J := RelEmbedding.ext fun i => Fin.elim0 i
    change lineLift (graphAug (x (K.trans embX)) + (if 0 = 1 then _ else 0)) = _
    simp only [hK, Nat.zero_ne_one, ite_false, add_zero]
  have hi : I 0 = 0 := Subsingleton.elim _ _
  have hiX : (I.trans embX) 0 = 0 := congrArg (Fin.castLE (Nat.le_add_right 1 1)) hi
  have hiY : (I.trans embY) 0 = 1 := congrArg (0 : Fin 2).succAbove hi
  rw [hx, line_d]
  calc
    _ = lineDeriv (graphAug (x J)) :=
      (((frame.reduced_partial 0).choose_spec.1 _).symm.trans (congrArg lineDeriv (lineLift_eval _)))
    _ = _ := by
      change _ = AdicCompletion.evalOneₐ I₀ (lineLift
        (graphAug ((V).K.d 0 1 x (I.trans embX)) +
          (if 0+1 = 1 then graphAug ((V).K.d 0 1 x (I.trans embY)) else 0)))
      rw [lineLift_eval, ite_eq_left rfl, plane_d_zero x (I.trans embX) J,
        plane_d_zero x (I.trans embY) J, hiX, hiY]
      exact graphAug_partial _

private theorem graphComp_split_eval (b : ℕ) (x : frame.L.X b) (I : Fin b ↪o Fin 1) :
    AdicCompletion.evalOneₐ I₀ (graphLift b (frame.comparison.f b x) I) =
      AdicCompletion.evalOneₐ I₀ (x I) := by
  change AdicCompletion.evalOneₐ I₀ (lineLift
    (graphAug (frame.comparison.f b x (I.trans embX)) +
      (if b = 1 then graphAug (frame.comparison.f b x (I.trans embY)) else 0))) = _
  rw [lineLift_eval, frame.comparison_coord, graphAug_section]
  by_cases hb : b = 1
  · subst b
    have haux : ∃ j, 1 ≤ ((I.trans embY) j).val := by
      refine ⟨0, ?_⟩
      have hi : I 0 = 0 := Subsingleton.elim _ _
      rw [RelEmbedding.trans_apply, hi]
      decide
    rw [ite_eq_left rfl, frame.comparison_aux _ _ _ haux]
    exact (congrArg ((AdicCompletion.evalOneₐ I₀ (x I)) + ·) (map_zero graphAug)).trans (add_zero _)
  · rw [ite_eq_right hb, add_zero]

/-- Paper: Complete Example I.3.2.3.2, p. 87. On the special fibre the cochain retraction
of the X-frame comparison sends the reduced fraction u to the reduced coordinate t. -/
theorem special_retraction :
    let q := Polynomial.evalRingHom (1 : ℤ)
    let red := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)
    let src : frame.L.X 0 := fun _ => frame.t 0
    let tgt : frame.presentation.K.X 0 := fun _ => u
    letI := q.toAlgebra
    ∃ p : red.obj frame.presentation.K ⟶ red.obj frame.L,
      red.map frame.comparison ≫ p = 𝟙 _ ∧ p.f 0 ((1 : ℤ) ⊗ₜ[S] tgt) = (1 : ℤ) ⊗ₜ[S] src := by
  intro q red src tgt
  let := q.toAlgebra
  let p : red.obj (V).K ⟶ red.obj frame.L :=
    { f := graphComp
      comm' := by
        intro i j hij
        have hj : j = i+1 := hij.symm
        subst j
        apply ModuleCat.ExtendScalars.hom_ext
        intro x
        change (ModuleCat.extendScalars q).map (frame.L.d i (i+1)) (graphComp i ((1 : ℤ) ⊗ₜ[S] x)) =
          graphComp (i+1) ((ModuleCat.extendScalars q).map ((V).K.d i (i+1)) ((1 : ℤ) ⊗ₜ[S] x))
        have hleft := (congrArg ((ModuleCat.extendScalars q).map (frame.L.d i (i+1)))
          (graphComp_tmul i x)).trans (ModuleCat.ExtendScalars.map_tmul q (frame.L.d i (i+1)) 1 _)
        have hright := (congrArg (graphComp (i+1))
          (ModuleCat.ExtendScalars.map_tmul q ((V).K.d i (i+1)) 1 x)).trans (graphComp_tmul (i+1) _)
        exact hleft.trans ((reduced_line_congr (i+1) _ _ (graphComp_comm_eval i x)).trans hright.symm) }
  refine ⟨p, ?_, ?_⟩
  · apply HomologicalComplex.hom_ext
    intro b
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change graphComp b ((ModuleCat.extendScalars q).map (frame.comparison.f b) ((1 : ℤ) ⊗ₜ[S] x)) =
      (1 : ℤ) ⊗ₜ[S] x
    have ht := congrArg (graphComp b) (ModuleCat.ExtendScalars.map_tmul q (frame.comparison.f b) 1 x)
    exact ht.trans ((graphComp_tmul b _).trans (reduced_line_congr b _ _ (graphComp_split_eval b x)))
  · change graphComp 0 ((1 : ℤ) ⊗ₜ[S] tgt) = (1 : ℤ) ⊗ₜ[S] src
    rw [graphComp_tmul]
    apply reduced_line_congr 0
    intro I
    have hu : graphAug u = Ideal.Quotient.mk I₀ t :=
      (graphAug_of fractionD).trans ((congrArg (Ideal.quotEquivOfEq (pow_one I₀)) special_graph_value).trans
        (Ideal.quotEquivOfEq_mk _ _))
    have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
    have ht : frame.t 0 = algebraMap P[1] (hat(P[1])) t := by rw [EtaleFrame.t, hg, AlgHom.id_apply]
    change AdicCompletion.evalOneₐ I₀ (lineLift (graphAug u + if 0 = 1 then graphAug u else 0)) =
      AdicCompletion.evalOneₐ I₀ (frame.t 0)
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), add_zero, lineLift_eval, hu, ht]
    exact (AdicCompletion.evalOneₐ_of I₀ t).symm

end

section

private theorem graph_polynomial_X_ne : (V).polynomial X ≠ 0 := by
  intro hz
  have hx : (V).ε X = t := exists_frame.choose_spec.2.1
  have he := (congrArg graphAug hz).trans (map_zero graphAug)
  have ht : Ideal.Quotient.mk (hIdeal(P[1])) t = 0 :=
    ((graphAug_polynomial X).trans (congrArg (Ideal.Quotient.mk (hIdeal(P[1]))) hx)).symm.trans he
  exact MvPolynomial.X_ne_zero (0 : Fin 1) ((specialPolynomialEquiv_X 1 0).symm.trans
    ((congrArg (specialPolynomialEquiv 1) ht).trans (map_zero (specialPolynomialEquiv 1))))

end

/-- Paper: Complete Example I.3.2.3.2, p. 87. In this joint witness for Proposition 6.2.1,
the section sends t to a nonzero X with derivative one and auxiliary derivative
zero. The comparison itself induces an isomorphism on all cohomology modules. -/
theorem frame_witness :
    let x := frame.sectionQ (frame.t 0)
    x = frame.presentation.polynomial X ∧ x ≠ 0 ∧ frame.fromAdic (frame.sectionMap t) = x ∧
      frame.shift 0 (frame.t 0) ≠ frame.t 0 ∧ frame.partialOp 0 (frame.t 0) = 1 ∧
      frame.presentation.partialOp 0 x = 1 ∧ frame.presentation.partialOp 1 x = 0 ∧ QuasiIso frame.comparison := by
  have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
  have ht : frame.t 0 = algebraMap P[1] _ t := by rw [EtaleFrame.t, hg, AlgHom.id_apply]
  have hcomp : frame.sectionQ (frame.t 0) = frame.fromAdic (frame.sectionMap t) := by
    rw [ht]
    exact frame.exists_sectionQ.exists.choose_spec t
  have hx := framed_section_coord frame
  have hp := etale_partial_coord frame.toEtaleFrame 0
  have ht₀ : frame.t 0 ≠ 0 := by
    obtain ⟨e, _, he⟩ := line_mod_four 1
    rw [ht]
    intro hz
    exact (by decide : (1 : ZMod 4) ≠ 0) (he.symm.trans ((congrArg e hz).trans (map_zero e)))
  refine ⟨hx, hx.symm ▸ graph_polynomial_X_ne, hcomp.symm,
    etale_shift_coord_ne frame.toEtaleFrame 0 ht₀, hp, ?_, ?_, frame.quasiIso_comparison⟩
  · have h := frame.partial_sectionQ (0 : Fin 1) (frame.t 0)
    rw [hp, map_one] at h
    exact h
  · exact frame.aux_partial_sectionQ (0 : Fin 1) (frame.t 0)

end Translation

namespace EtaleFrame

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : EtaleFrame d R)
local notation "A" => (S ⊗[ℤ] (red(R)))

section

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem etale_tensor_left {K L : Type} [CommRing K] [CommRing L]
    (g : K →ₐ[ℤ] L) (hg : g.toRingHom.Etale) :
    (Algebra.TensorProduct.lTensor («S» := S) S g).toRingHom.Etale := by
  let : Algebra K L := g.toRingHom.toAlgebra
  let : IsScalarTower ℤ K L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let B := S ⊗[ℤ] K
  let e := Algebra.IsPushout.cancelBaseChangeAlg ℤ S K B L
  have hf : (algebraMap B (B ⊗[K] L)).Etale :=
    RingHom.Etale.isStableUnderBaseChange.tensorProduct B hg
  have he : e.toRingEquiv.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hcomp : e.toRingEquiv.toRingHom.comp (algebraMap B (B ⊗[K] L)) =
      (Algebra.TensorProduct.lTensor («S» := S) S g).toRingHom := by
    have hh := Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor ℤ K L S
    apply RingHom.ext
    intro x
    apply e.symm.injective
    change e.symm (e (algebraMap B (B ⊗[K] L) x)) =
      e.symm ((Algebra.TensorProduct.lTensor («S» := S) S g) x)
    rw [e.symm_apply_apply]
    exact (AlgHom.congr_fun hh x).symm
  rw [← hcomp]
  exact RingHom.Etale.stableUnderComposition _ _ hf he

private theorem frame_special_etale :
    ∃ g : red(P[d]) →+* red(R), g.Etale ∧
      ∀ p : P[d], g (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (F.g p) := by
  let : Algebra P[d] R := F.g.toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := F.etale
  let I : Ideal P[d] := hIdeal(P[d])
  have hm : I.map (algebraMap P[d] R) = hIdeal(R) := by
    change (hIdeal(P[d])).map F.g.toRingHom = _
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : R => Ideal.span {x}) (F.g.commutes h)
  let e := Ideal.quotEquivOfEq hm
  let J := I.map (algebraMap P[d] R)
  have hs : Algebra.Etale (P[d] ⧸ I) (R ⧸ J) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).symm
  let a := algebraMap (P[d] ⧸ I) (R ⧸ J)
  have ha : a.Etale := RingHom.etale_algebraMap.mpr hs
  have he : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  refine ⟨e.toRingHom.comp a, RingHom.Etale.stableUnderComposition _ _ ha he, fun p => ?_⟩
  change e (Ideal.Quotient.mk J (F.g p)) = _
  rw [Ideal.quotEquivOfEq_mk]

end

/-- Paper: Complete Remark I.3.2.3.3, p. 87. The constant lift S⊗ℤR₀ is étale in the
parameters induced by the given special-fibre coordinates. -/
theorem exists_constantFrame : ∃! E : EtaleFrame d A, ∀ i : Fin d,
    E.g (MvPolynomial.X i) = 1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (hIdeal(R)) (F.g (MvPolynomial.X i))) := by
  obtain ⟨g, hg, hg'⟩ := frame_special_etale F
  let K := red(P[d])
  let e : P[d] ≃ₐ[S] S ⊗[ℤ] K :=
    (MvPolynomial.algebraTensorAlgEquiv ℤ S).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
        (specialPolynomialEquiv d).symm.toIntAlgEquiv)
  let f : P[d] →ₐ[S] A := (Algebra.TensorProduct.lTensor S g.toIntAlgHom).comp e.toAlgHom
  have hf : f.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) (etale_tensor_left g.toIntAlgHom hg)
  have hcoord (i : Fin d) :
      f (MvPolynomial.X i) = 1 ⊗ₜ[ℤ] Ideal.Quotient.mk _ (F.g (MvPolynomial.X i)) := by
    have hi : (specialPolynomialEquiv d).symm (MvPolynomial.X i) =
        Ideal.Quotient.mk (hIdeal(P[d])) (MvPolynomial.X i) :=
      (specialPolynomialEquiv d).symm_apply_eq.mpr (specialPolynomialEquiv_X d i).symm
    change (Algebra.TensorProduct.lTensor S g.toIntAlgHom) (e (MvPolynomial.X i)) = _
    simp only [e, AlgEquiv.trans_apply, MvPolynomial.algebraTensorAlgEquiv_symm_X,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change (1 : S) ⊗ₜ[ℤ] g ((specialPolynomialEquiv d).symm (MvPolynomial.X i)) = _
    rw [hi, hg']
  refine ⟨⟨f, hf⟩, hcoord, fun E hE => ?_⟩
  have he : E.g = f := MvPolynomial.algHom_ext fun i => (hE i).trans (hcoord i).symm
  cases E with
  | mk f' hf' =>
    change f' = f at he
    subst f'
    rfl

/-- Paper: Complete Remark I.3.2.3.3, p. 87. The frame on the constant lift in the fixed parameters. -/
def constantFrame : EtaleFrame d A := F.exists_constantFrame.exists.choose

/-- Paper: Complete Remark I.3.2.3.3, p. 87. The constant frame uses the images of the reduced parameters. -/
theorem constantFrame_coord (i : Fin d) :
    F.constantFrame.g (MvPolynomial.X i) =
      1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (hIdeal(R)) (F.g (MvPolynomial.X i))) :=
  F.exists_constantFrame.exists.choose_spec i

section

private def specialConstantEquiv (B : Type) [CommRing B] : red(S ⊗[ℤ] B) ≃+* B :=
  let Q := S ⧸ Ideal.span {h}
  let T := S ⊗[ℤ] B
  (Ideal.quotEquivOfEq (show hIdeal(T) = (Ideal.span {h}).map (algebraMap S T) by
    rw [Ideal.map_span, Set.image_singleton])).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor T (Ideal.span {h})).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange ℤ S Q Q B).toRingEquiv.trans
        ((Algebra.TensorProduct.congr specialBaseEquiv.toIntAlgEquiv
          (AlgEquiv.refl : B ≃ₐ[ℤ] B)).toRingEquiv.trans
          (Algebra.TensorProduct.lid ℤ B).toRingEquiv)))

private theorem specialConstantEquiv_mk {B : Type} [CommRing B] (b : B) :
    specialConstantEquiv B (Ideal.Quotient.mk _ (1 ⊗ₜ[ℤ] b)) = b := by
  simp only [specialConstantEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.lid_tmul]
  rfl

private theorem factor_ker_nilpotent {B : Type} [CommRing B] (I : Ideal B) {n : ℕ} (hn : n ≠ 0) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := I) hn))) := by
  have hker : RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := I) hn)) =
      I.map (Ideal.Quotient.mk (I^n)) := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_quotient_iff_mem (Ideal.pow_le_self hn)]
  refine ⟨n, ?_⟩
  rw [hker, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]

private theorem etale_quotient_hom {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra S K] [Algebra S B] [Algebra S C] [Algebra K B] [Algebra K C]
    [IsScalarTower S K B] [IsScalarTower S K C] [Algebra.FormallyEtale K B]
    {n : ℕ} (hn : n ≠ 0) :
    let I : Ideal B := hIdeal(B)
    let J : Ideal C := hIdeal(C)
    ∀ g : (B ⧸ I) →ₐ[K] (C ⧸ J), ∃! f : (B ⧸ I ^ n) →ₐ[K] (C ⧸ J ^ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)).comp f =
        g.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)) := by
  intro I J g
  let qB := Ideal.Quotient.mkₐ K (I^n)
  let q₀ := Ideal.Quotient.mkₐ K I
  let π := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := J) hn)
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective (Ideal.pow_le_self hn)
  have hnπ : IsNilpotent (RingHom.ker π.toRingHom) := factor_ker_nilpotent J hn
  let G := g.comp q₀
  let l := Algebra.FormallySmooth.liftOfSurjective G π hπ hnπ
  have hgen : l ((algebraMap S B h)^n) = 0 := by
    have hl : l (algebraMap S B h) = Ideal.Quotient.mk (J^n) (algebraMap S C h) := by
      rw [IsScalarTower.algebraMap_apply S K B, l.commutes]
      exact congrArg (Ideal.Quotient.mk (J^n)) (IsScalarTower.algebraMap_apply S K C h).symm
    rw [map_pow, hl, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  let f := Ideal.Quotient.liftₐ (I^n) l (fun b hb => by
    rcases Ideal.mem_span_singleton.mp
        (show b ∈ Ideal.span {(algebraMap S B h)^n} by
          simpa only [I, Ideal.span_singleton_pow] using hb) with ⟨c, rfl⟩
    rw [map_mul, hgen, zero_mul])
  refine ⟨f, ?_, fun f' hf' => ?_⟩
  · apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Algebra.FormallySmooth.liftOfSurjective_apply G π hπ hnπ b
  · have he : f'.comp qB = l := by
      apply Algebra.FormallyUnramified.lift_unique' π hnπ
      have hcomp : π.comp l = G := Algebra.FormallySmooth.comp_liftOfSurjective G π hπ hnπ
      rw [hcomp, ← AlgHom.comp_assoc, hf']
      rfl
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AlgHom.congr_fun he b

private theorem etale_quotient_iso {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra S K] [Algebra S B] [Algebra S C] [Algebra K B] [Algebra K C]
    [IsScalarTower S K B] [IsScalarTower S K C]
    [Algebra.FormallyEtale K B] [Algebra.FormallyEtale K C] {n : ℕ} (hn : n ≠ 0)
    (e : red(B) ≃ₐ[K] red(C)) :
    ∃ φ : (B ⧸ hIdeal(B)^n) ≃ₐ[K] (C ⧸ hIdeal(C)^n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)).comp φ.toAlgHom =
        e.toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)) := by
  let rB := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(B)) hn)
  let rC := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(C)) hn)
  obtain ⟨f, hf, _⟩ := etale_quotient_hom hn e.toAlgHom
  obtain ⟨g, hg, _⟩ := etale_quotient_hom hn e.symm.toAlgHom
  have hleft : g.comp f = AlgHom.id K _ := by
    obtain ⟨_, _, hu⟩ := etale_quotient_hom (B := B) (C := B) hn (AlgHom.id K _)
    refine (hu _ ?_).trans (hu _ (by rfl)).symm
    change rB.comp (g.comp f) = _
    apply AlgHom.ext
    intro x
    exact (AlgHom.congr_fun hg (f x)).trans
      ((congrArg e.symm (AlgHom.congr_fun hf x)).trans (e.symm_apply_apply _))
  have hright : f.comp g = AlgHom.id K _ := by
    obtain ⟨_, _, hu⟩ := etale_quotient_hom (B := C) (C := C) hn (AlgHom.id K _)
    refine (hu _ ?_).trans (hu _ (by rfl)).symm
    change rC.comp (f.comp g) = _
    apply AlgHom.ext
    intro x
    exact (AlgHom.congr_fun hf (g x)).trans
      ((congrArg e (AlgHom.congr_fun hg x)).trans (e.apply_symm_apply _))
  exact ⟨AlgEquiv.ofAlgHom f g hright hleft, hf⟩

private theorem special_quotient_q {B : Type} [CommRing B] [Algebra S B] :
    algebraMap S (red(B)) Polynomial.X = 1 := by
  have hh : algebraMap S (red(B)) h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : algebraMap S (red(B)) h = algebraMap S (red(B)) Polynomial.X - 1 :=
    (map_sub (algebraMap S _) Polynomial.X 1).trans (by rw [map_one])
  exact sub_eq_zero.mp (he.symm.trans hh)

private theorem special_constant_over_frame [Algebra P[d] R] [Algebra P[d] A]
    [IsScalarTower S P[d] R] [IsScalarTower S P[d] A]
    (hR : algebraMap P[d] R = F.g.toRingHom)
    (hA : algebraMap P[d] A = F.constantFrame.g.toRingHom) :
    ∃ e : red(R) ≃ₐ[P[d]] red(A),
      ∀ x : red(R), e x = Ideal.Quotient.mk _ (1 ⊗ₜ[ℤ] x) := by
  let f : red(R) →+* red(A) :=
    (Ideal.Quotient.mk _).comp Algebra.TensorProduct.includeRight.toRingHom
  have hf : f = (specialConstantEquiv (red(R))).symm.toRingHom := by
    apply RingHom.ext
    intro x
    apply (specialConstantEquiv (red(R))).injective
    exact (specialConstantEquiv_mk x).trans ((specialConstantEquiv (red(R))).apply_symm_apply x).symm
  have hs : f.comp (algebraMap S (red(R))) = algebraMap S (red(A)) := by
    apply Polynomial.ringHom_ext
    · intro z
      change (f.comp (algebraMap S (red(R)))) (z : S) = algebraMap S (red(A)) (z : S)
      rw [map_intCast, map_intCast]
    · rw [RingHom.comp_apply, special_quotient_q, map_one, special_quotient_q]
  let fS : red(R) →ₐ[S] red(A) := { f with commutes' := RingHom.congr_fun hs }
  have hcomp : fS.comp (IsScalarTower.toAlgHom S P[d] (red(R))) =
      IsScalarTower.toAlgHom S P[d] (red(A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (Ideal.Quotient.mk _ (algebraMap P[d] R (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (algebraMap P[d] A (MvPolynomial.X i))
    rw [hR, hA]
    exact (F.constantFrame_coord i).symm ▸ rfl
  let fP : red(R) →ₐ[P[d]] red(A) := { f with commutes' := AlgHom.congr_fun hcomp }
  refine ⟨AlgEquiv.ofBijective fP ?_, fun _ => rfl⟩
  change Function.Bijective f
  rw [hf]
  exact (specialConstantEquiv (red(R))).symm.bijective

end

/-- Paper: Complete Remark I.3.2.3.3, p. 87. In every hᵃ-quotient there is a unique isomorphism
over the coordinate algebra lifting the identity on R₀. The representative condition
expresses reduction to the common special fibre and also allows a=0. -/
theorem lift_iso_mod (a : ℕ) :
    let qR := Ideal.Quotient.mk (hIdeal(R) ^ a)
    let qA := Ideal.Quotient.mk (hIdeal(A) ^ a)
    ∃! φ : (R ⧸ (hIdeal(R) ^ a)) ≃ₐ[S] (A ⧸ (hIdeal(A) ^ a)),
      (∀ i : Fin d, φ (qR (F.g (MvPolynomial.X i))) = qA (F.constantFrame.g (MvPolynomial.X i))) ∧
      ∀ r : R, ∃ z : A, qA z = φ (qR r) ∧
        z - 1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (hIdeal(R)) r) ∈ hIdeal(A) := by
  intro qR qA
  by_cases ha : a = 0
  · have : Subsingleton (R ⧸ hIdeal(R) ^ a) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [ha, pow_zero, Ideal.one_eq_top])
    have : Subsingleton (A ⧸ hIdeal(A) ^ a) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [ha, pow_zero, Ideal.one_eq_top])
    refine ⟨default, ⟨fun _ => Subsingleton.elim _ _, fun r => ⟨1 ⊗ₜ[ℤ] Ideal.Quotient.mk (hIdeal(R)) r, Subsingleton.elim _ _, ?_⟩⟩,
      fun ψ _ => AlgEquiv.ext (fun _ => Subsingleton.elim _ _)⟩
    rw [sub_self]
    exact Ideal.zero_mem _
  let K := P[d]
  let G := F.constantFrame
  let : Algebra K R := F.g.toRingHom.toAlgebra
  let : Algebra K A := G.g.toRingHom.toAlgebra
  let : IsScalarTower S K R := IsScalarTower.of_algebraMap_eq fun s => (F.g.commutes s).symm
  let : IsScalarTower S K A := IsScalarTower.of_algebraMap_eq fun s => (G.g.commutes s).symm
  let : Algebra.Etale K R := F.etale
  let : Algebra.Etale K A := G.etale
  obtain ⟨e, he⟩ := special_constant_over_frame F rfl rfl
  let rR := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(R)) ha)
  let rA := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(A)) ha)
  obtain ⟨φ, hf⟩ := etale_quotient_iso ha e
  change rA.comp φ.toAlgHom = e.toAlgHom.comp rR at hf
  refine ⟨φ.restrictScalars S, ⟨fun i => φ.commutes (MvPolynomial.X i), fun r => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ (qR r))
    refine ⟨z, hz, Ideal.Quotient.eq.mp ?_⟩
    exact ((congrArg rA hz).trans (AlgHom.congr_fun hf (qR r))).trans (he _)
  · have hc : ψ.toRingEquiv.toRingHom.comp (algebraMap K _) = algebraMap K _ := by
      have heq : ψ.toAlgHom.comp (IsScalarTower.toAlgHom S K (R ⧸ hIdeal(R)^a)) =
          IsScalarTower.toAlgHom S K (A ⧸ hIdeal(A)^a) :=
        MvPolynomial.algHom_ext hψ.1
      exact congrArg AlgHom.toRingHom heq
    let ψP : (R ⧸ hIdeal(R)^a) →ₐ[K] (A ⧸ hIdeal(A)^a) :=
      { ψ.toRingEquiv.toRingHom with commutes' := RingHom.congr_fun hc }
    have hred : rA.comp ψP = e.toAlgHom.comp rR := by
      apply AlgHom.ext
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨z, hz, hz'⟩ := hψ.2 r
      exact (congrArg rA hz.symm).trans ((Ideal.Quotient.eq.mpr hz').trans (he _).symm)
    have heq := (etale_quotient_hom ha e.toAlgHom).unique hred hf
    exact AlgEquiv.ext (AlgHom.congr_fun heq)

section

private theorem adic_eval_factor {B : Type} [CommRing B] (I : Ideal B) {m n : ℕ}
    (hmn : m ≤ n) (x : AdicCompletion I B) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ c =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    have hpow : (I ^ m • ⊤ : Ideal B) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
    exact congrArg (Ideal.Quotient.factor hpow) (c.mk_eq_mk hmn)

private theorem etale_quotient_transition {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra S K] [Algebra S B] [Algebra S C] [Algebra K B] [Algebra K C]
    [IsScalarTower S K B] [IsScalarTower S K C] [Algebra.FormallyEtale K B]
    (e : red(B) ≃ₐ[K] red(C))
    (v : ∀ n : ℕ, (B ⧸ hIdeal(B)^n) ≃ₐ[K] (C ⧸ hIdeal(C)^n))
    (hv : ∀ n (hn : n ≠ 0), (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)).comp (v n).toAlgHom =
      e.toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)))
    {m n : ℕ} (hmn : m ≤ n) (x : B ⧸ hIdeal(B)^n) :
    Ideal.Quotient.factorPow _ hmn (v n x) = v m (Ideal.Quotient.factorPow _ hmn x) := by
  by_cases hm : m = 0
  · have : Subsingleton (C ⧸ hIdeal(C)^m) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [hm, pow_zero, Ideal.one_eq_top])
    exact Subsingleton.elim _ _
  have hn : n ≠ 0 := (lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hmn).ne'
  let tB := Ideal.Quotient.factorₐ K (I := hIdeal(B)^n) (Ideal.pow_le_pow_right hmn)
  let tC := Ideal.Quotient.factorₐ K (I := hIdeal(C)^n) (Ideal.pow_le_pow_right hmn)
  let π := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(C)) hm)
  let q := Ideal.Quotient.mkₐ K (hIdeal(B)^n)
  let f := tC.comp ((v n).toAlgHom.comp q)
  let g := (v m).toAlgHom.comp (tB.comp q)
  have hg : f = g := by
    apply Algebra.FormallyUnramified.lift_unique' π (factor_ker_nilpotent (hIdeal(C)) hm)
    apply AlgHom.ext
    intro b
    have hf₁ : π (f b) =
        (Ideal.Quotient.factorₐ K (Ideal.pow_le_self (I := hIdeal(C)) hn)) (v n (q b)) :=
      Ideal.Quotient.factor_comp_apply (Ideal.pow_le_pow_right hmn)
        (Ideal.pow_le_self hm) (v n (q b))
    exact hf₁.trans ((AlgHom.congr_fun (hv n hn) (q b)).trans
      (AlgHom.congr_fun (hv m hm) (Ideal.Quotient.mk (hIdeal(B)^m) b)).symm)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hg b

private theorem adic_compatible_map {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (I : Ideal B) (J : Ideal C)
    (v : ∀ n : ℕ, (B ⧸ I^n) →ₐ[K] (C ⧸ J^n))
    (hv : ∀ {m n : ℕ} (hmn : m ≤ n) x,
      Ideal.Quotient.factorPow J hmn (v n x) = v m (Ideal.Quotient.factorPow I hmn x)) :
    ∃ f : AdicCompletion I B →ₐ[K] AdicCompletion J C,
      ∀ n x, AdicCompletion.evalₐ J n (f x) = v n (AdicCompletion.evalₐ I n x) := by
  let g (n : ℕ) := (v n).comp ((AdicCompletion.evalₐ I n).restrictScalars K)
  have hg : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hmn)).comp (g n) = g m := by
    intro m n hmn
    apply AlgHom.ext
    intro x
    exact (hv hmn (AdicCompletion.evalₐ I n x)).trans (congrArg (v m) (adic_eval_factor I hmn x))
  let f := AdicCompletion.liftAlgHom J g hg
  refine ⟨f, fun n x => ?_⟩
  have hring : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow J hmn).comp (g n).toRingHom = (g m).toRingHom := by
    intro m n hmn
    exact RingHom.ext (AlgHom.congr_fun (hg hmn))
  exact AdicCompletion.evalₐ_liftRingHom J (fun n => (g n).toRingHom) hring n x

private theorem adic_compatible_equiv {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (I : Ideal B) (J : Ideal C)
    (v : ∀ n : ℕ, (B ⧸ I^n) ≃ₐ[K] (C ⧸ J^n))
    (hv : ∀ {m n : ℕ} (hmn : m ≤ n) x,
      Ideal.Quotient.factorPow J hmn (v n x) = v m (Ideal.Quotient.factorPow I hmn x)) :
    ∃ f : AdicCompletion I B ≃ₐ[K] AdicCompletion J C,
      ∀ n x, AdicCompletion.evalₐ J n (f x) = v n (AdicCompletion.evalₐ I n x) := by
  have hvi {m n : ℕ} (hmn : m ≤ n) (y : C ⧸ J^n) :
      Ideal.Quotient.factorPow I hmn ((v n).symm y) =
        (v m).symm (Ideal.Quotient.factorPow J hmn y) := by
    apply (v m).injective
    rw [AlgEquiv.apply_symm_apply, ← hv hmn, AlgEquiv.apply_symm_apply]
  obtain ⟨f, hf⟩ := adic_compatible_map I J (fun n => (v n).toAlgHom) hv
  obtain ⟨g, hg⟩ := adic_compatible_map J I (fun n => (v n).symm.toAlgHom) hvi
  have hl : g.comp f = AlgHom.id K _ := by
    apply AlgHom.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    exact (hg n (f x)).trans ((congrArg (v n).symm (hf n x)).trans ((v n).symm_apply_apply _))
  have hr : f.comp g = AlgHom.id K _ := by
    apply AlgHom.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    exact (hf n (g x)).trans ((congrArg (v n) (hg n x)).trans ((v n).apply_symm_apply _))
  exact ⟨AlgEquiv.ofAlgHom f g hr hl, hf⟩

private theorem etale_completion_equiv {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra S K] [Algebra S B] [Algebra S C] [Algebra K B] [Algebra K C]
    [IsScalarTower S K B] [IsScalarTower S K C]
    [Algebra.FormallyEtale K B] [Algebra.FormallyEtale K C] (e : red(B) ≃ₐ[K] red(C)) :
    ∃ φ : hat(B) ≃ₐ[K] hat(C),
      ∀ x, AdicCompletion.evalOneₐ _ (φ x) = e (AdicCompletion.evalOneₐ _ x) := by
  have h (n : ℕ) : ∃ ψ : (B ⧸ hIdeal(B)^n) ≃ₐ[K] (C ⧸ hIdeal(C)^n), ∀ hn : n ≠ 0,
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)).comp ψ.toAlgHom =
        e.toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)) := by
    by_cases hn : n = 0
    · have : Subsingleton (B ⧸ hIdeal(B)^n) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [hn, pow_zero, Ideal.one_eq_top])
      have : Subsingleton (C ⧸ hIdeal(C)^n) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [hn, pow_zero, Ideal.one_eq_top])
      exact ⟨default, fun hne => (hne hn).elim⟩
    · obtain ⟨ψ, hψ⟩ := etale_quotient_iso hn e
      exact ⟨ψ, fun _ => hψ⟩
  choose v hv using h
  obtain ⟨φ, hφ⟩ := adic_compatible_equiv _ _ v (etale_quotient_transition e v hv)
  refine ⟨φ, fun x => ?_⟩
  rw [← AdicCompletion.factorₐ_evalₐ_one, hφ 1 x, ← AdicCompletion.factorₐ_evalₐ_one]
  exact AlgHom.congr_fun (hv 1 one_ne_zero) _

end

/-- Paper: Complete Remark I.3.2.3.3, p. 87. The isomorphism of the completed lifts over the
fixed parameters induces the identity on the special fibre and intertwines each
coordinate dilation and each Jackson derivative. -/
theorem lift_iso_hat :
    ∃ φ : hat(R) ≃ₐ[S] hat(A),
      (∀ r : R, AdicCompletion.evalOneₐ _ (φ (algebraMap R _ r)) =
        Ideal.Quotient.mk (hIdeal(A)) (1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (hIdeal(R)) r))) ∧
      (∀ i, φ (F.t i) = F.constantFrame.t i) ∧
      (∀ i x, φ (F.shift i x) = F.constantFrame.shift i (φ x)) ∧
      (∀ i x, φ (F.partialOp i x) = F.constantFrame.partialOp i (φ x)) := by
  let K := P[d]
  let G := F.constantFrame
  let : Algebra K R := F.g.toRingHom.toAlgebra
  let : Algebra K A := G.g.toRingHom.toAlgebra
  let : IsScalarTower S K R := IsScalarTower.of_algebraMap_eq fun s => (F.g.commutes s).symm
  let : IsScalarTower S K A := IsScalarTower.of_algebraMap_eq fun s => (G.g.commutes s).symm
  let : Algebra.Etale K R := F.etale
  let : Algebra.Etale K A := G.etale
  obtain ⟨e, he⟩ := special_constant_over_frame F rfl rfl
  obtain ⟨ψ, hψ⟩ := etale_completion_equiv e
  let φ := ψ.restrictScalars S
  have ht (i : Fin d) : φ (F.t i) = G.t i := ψ.commutes (MvPolynomial.X i)
  have hr (x : hat(R)) : AdicCompletion.evalOneₐ _ (φ x) = e (AdicCompletion.evalOneₐ _ x) := hψ x
  have hs (i : Fin d) (x : hat(R)) : φ (F.shift i x) = G.shift i (φ x) := by
    let σ := φ.toAlgHom.comp ((F.shift i).comp φ.symm.toAlgHom)
    have hσ : σ = G.shift i := (G.exists_shift i).unique (by
      constructor
      · intro j
        have hj : φ.symm (G.t j) = F.t j := φ.symm_apply_eq.mpr (ht j).symm
        change φ (F.shift i (φ.symm (G.t j))) = _
        rw [hj, F.shift_t, apply_ite φ, map_mul, φ.commutes, ht]
      · intro y
        change AdicCompletion.evalOneₐ _ (φ (F.shift i (φ.symm y))) = _
        rw [hr, F.shift_mod_h, ← hr, φ.apply_symm_apply]) ⟨G.shift_t i, G.shift_mod_h i⟩
    exact ((congrArg (fun y => φ (F.shift i y)) (φ.symm_apply_apply x)).symm.trans
      (AlgHom.congr_fun hσ (φ x)))
  refine ⟨φ, fun r => ?_, ht, hs, fun i x => ?_⟩
  · exact (hr _).trans (he _)
  · apply G.ht_regular i
    change algebraMap S _ h * G.t i * φ (F.partialOp i x) =
      algebraMap S _ h * G.t i * G.partialOp i (φ x)
    rw [G.partial_difference, ← ht, ← φ.commutes h, ← map_mul, ← map_mul,
      F.partial_difference, map_sub, hs]

end EtaleFrame

namespace Translation

local notation "t" => (MvPolynomial.X 0 : P[1])
local notation "T" => (algebraMap P[1] (hat(P[1])) t)

/-- Paper: Complete Remark I.3.2.3.3, p. 87. In the constant lift of the framed line, the
parameter and its dilation differ, and the Jackson derivative of the parameter is one. -/
theorem constant_lift_witness :
    let F := frame.toEtaleFrame.constantFrame
    F.t 0 ≠ 0 ∧ F.shift 0 (F.t 0) ≠ F.t 0 ∧ F.partialOp 0 (F.t 0) = 1 := by
  intro F
  let B := red(P[1])
  let A := S ⊗[ℤ] B
  have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
  have hc := frame.toEtaleFrame.constantFrame_coord (0 : Fin 1)
  change F.g t = 1 ⊗ₜ[ℤ] Ideal.Quotient.mk (hIdeal(P[1])) (frame.g t) at hc
  rw [hg, AlgHom.id_apply] at hc
  let z : A := 1 ⊗ₜ[ℤ] Ideal.Quotient.mk (hIdeal(P[1])) t
  have ht : F.t 0 = algebraMap A (hat(A)) z := congrArg (algebraMap A (hat(A))) hc
  let q := AdicCompletion.evalOneₐ (hIdeal(A))
  have hq : q (algebraMap A (hat(A)) z) = Ideal.Quotient.mk (hIdeal(A)) z :=
    AdicCompletion.evalOneₐ_of _ z
  have hn : F.t 0 ≠ 0 := by
    intro hz
    have heq : q (algebraMap A (hat(A)) z) = 0 := (congrArg q (ht.symm.trans hz)).trans (map_zero q)
    have hz' : (Ideal.Quotient.mk (hIdeal(P[1])) t : B) = 0 :=
      (EtaleFrame.specialConstantEquiv_mk (Ideal.Quotient.mk (hIdeal(P[1])) t)).symm.trans
        ((congrArg (EtaleFrame.specialConstantEquiv B) (hq.symm.trans heq)).trans (map_zero (EtaleFrame.specialConstantEquiv B)))
    exact MvPolynomial.X_ne_zero (0 : Fin 1) ((specialPolynomialEquiv_X 1 0).symm.trans
      ((congrArg (specialPolynomialEquiv 1) hz').trans (map_zero (specialPolynomialEquiv 1))))
  exact ⟨hn, etale_shift_coord_ne F 0 hn, etale_partial_coord F 0⟩

/-- Paper: Complete Example I.3.2.3.4, p. 87. Even the equation on the single coefficient
of f¹(t dt) has no solution in the completed line. -/
theorem square_obstruction : ¬ ∃ z : hat(P[1]),
    algebraMap S _ (2+h) * z = algebraMap S _ (2+h) * T + 2 := by
  rintro ⟨z, hz⟩
  obtain ⟨g, hg, _⟩ := line_mod_four 0
  have he := congrArg g hz
  rw [map_mul, hg, zero_mul, map_add g, map_mul, hg, zero_mul, zero_add, map_ofNat] at he
  exact (by decide : (0 : ZMod 4) ≠ 2) he

section

private theorem line_coord : frame.t 0 = T := by
  have hg : frame.g = AlgHom.id S _ := exists_frame.choose_spec.1
  rw [EtaleFrame.t, hg, AlgHom.id_apply]

private theorem line_partial_square :
    frame.partialOp 0 (T ^ 2) = algebraMap S _ (2+h) * T := by
  let F := frame.toEtaleFrame
  rw [← line_coord]
  apply F.ht_regular 0
  change algebraMap S _ h * F.t 0 * F.partialOp 0 (F.t 0 ^ 2) =
    algebraMap S _ h * F.t 0 * (algebraMap S _ (2+h) * F.t 0)
  have hh : algebraMap S (hat(P[1])) h = algebraMap S (hat(P[1])) Polynomial.X - 1 :=
    (map_sub (algebraMap S _) Polynomial.X 1).trans (by rw [map_one])
  rw [F.partial_difference, map_pow, F.shift_t, ite_eq_left rfl, map_add, map_ofNat, hh]
  ring

private theorem line_partial_translated_square :
    frame.partialOp 0 ((T+1)^2) = algebraMap S _ (2+h) * T + 2 := by
  have h₁ : frame.partialOp 0 1 = 0 := by
    apply frame.ht_regular 0
    change algebraMap S _ h * frame.t 0 * frame.partialOp 0 1 = algebraMap S _ h * frame.t 0 * 0
    rw [frame.partial_difference, map_one, sub_self, mul_zero]
  have ht : frame.partialOp 0 T = 1 := by
    rw [← line_coord]
    exact etale_partial_coord frame.toEtaleFrame 0
  rw [show (T+1)^2 = T^2 + (T+T) + 1 by ring, map_add, map_add, map_add,
    line_partial_square, ht, h₁, add_zero, one_add_one_eq_two]


end

/-- Paper: Complete Example I.3.2.3.4, p. 87. No cochain endomorphism with degree-zero
translation on polynomial functions can exist. The contradiction already uses
S-linearity, which every completed-base-linear cochain map satisfies. -/
theorem no_strict_translation :
    let τ := MvPolynomial.aeval (R := S) (fun _ : Fin 1 => t + 1)
    let L := frame.L
    ¬ ∃ f : L ⟶ L, ∀ (p : P[1]) (I : Fin 0 ↪o Fin 1),
      f.f 0 (fun _ => algebraMap P[1] (hat(P[1])) p) I = algebraMap P[1] _ (τ p) := by
  intro τ L
  rintro ⟨f, hf⟩
  let x : L.X 0 := fun _ => T^2
  let w : L.X 1 := fun _ => T
  let I : Fin 1 ↪o Fin 1 := OrderEmbedding.id _
  have hd : L.d 0 1 x = (2+h : S) • w := by
    change frame.L.d 0 1 (fun _ => T^2) = _
    rw [line_d, line_partial_square]
    funext J
    change _ = ((2+h : S) • (fun _ : Fin 1 ↪o Fin 1 => T)) J
    rw [Pi.smul_apply, Algebra.smul_def]
  have ht : f.f 0 x = (fun _ => (T+1)^2 : L.X 0) := by
    funext J
    have he := hf (t^2) J
    rw [map_pow (algebraMap P[1] _), map_pow τ, MvPolynomial.aeval_X, map_pow, map_add, map_one] at he
    exact he
  have he := congrArg (fun g : L.X 0 ⟶ L.X 1 => g x I) (f.comm 0 1)
  change (L.d 0 1 (f.f 0 x)) I = f.f 1 (L.d 0 1 x) I at he
  rw [ht, hd] at he
  change (frame.L.d 0 1 (fun _ => (T+1)^2)) I = f.f 1 ((2+h : S) • w) I at he
  rw [line_d, line_partial_translated_square] at he
  have hm := map_smul (f.f 1).hom (2+h : S) w
  change f.f 1 ((2+h : S) • w) = (2+h : S) • f.f 1 w at hm
  rw [hm] at he
  change algebraMap S _ (2+h) * T + 2 = (2+h : S) • (f.f 1 w I : hat(P[1])) at he
  rw [Algebra.smul_def] at he
  exact square_obstruction ⟨f.f 1 w I, he.symm⟩

/-- Paper: Complete Example I.3.2.3.4, p. 87. There is no completed-base-linear cochain
endomorphism inducing strict translation on functions. In degree zero test on the
canonical image of each polynomial in the completed coefficient module. -/
theorem no_strict_translation_completedBase :
    let τ := MvPolynomial.aeval (R := S) (fun _ : Fin 1 => t + 1)
    let L := frame.L
    let C := (ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj L
    let inc := fun p : P[1] => AdicCompletion.of (Ideal.span {h}) (L.X 0)
      (fun _ => algebraMap P[1] (hat(P[1])) p)
    ¬ ∃ f : C ⟶ C, ∀ p, f.f 0 (inc p) = inc (τ p) := by
  intro τ L C inc
  rintro ⟨f, hf⟩
  let I : Ideal S := Ideal.span {h}
  let e (n : ℕ) : L.X n ≃ₗ[S] AdicCompletion I (L.X n) :=
    LinearEquiv.ofBijective (AdicCompletion.of I (L.X n)) (frame.etale_terms_complete n)
  let F (n : ℕ) : AdicCompletion I (L.X n) →ₗ[AdicCompletion I S] AdicCompletion I (L.X n) :=
    (f.f n).hom
  let g (n : ℕ) : L.X n ⟶ L.X n := ModuleCat.ofHom
    (((e n).symm.toLinearMap.comp ((F n).restrictScalars S)).comp (e n).toLinearMap)
  have hg (n : ℕ) (x : L.X n) : e n (g n x) = f.f n (e n x) :=
    (e n).apply_symm_apply _
  have hd (i j : ℕ) (x : L.X i) : C.d i j (e i x) = e j (L.d i j x) :=
    AdicCompletion.map_of I (L.d i j).hom x
  let f₀ : L ⟶ L :=
    { f := g
      comm' := fun i j _ => by
        ext x
        apply (e j).injective
        change e j (L.d i j (g i x)) = e j (g j (L.d i j x))
        rw [← hd, hg, hg, ← hd]
        exact congrArg (fun a : C.X i ⟶ C.X j => a (e i x)) (f.comm i j) }
  apply no_strict_translation
  refine ⟨f₀, fun p J => ?_⟩
  let x : L.X 0 := fun _ => algebraMap P[1] (hat(P[1])) p
  let y : L.X 0 := fun _ => algebraMap P[1] (hat(P[1])) (τ p)
  have he : e 0 (f₀.f 0 x) = e 0 y := (hg 0 x).trans (hf p)
  exact congrFun ((e 0).injective he) J

end Translation
end Masullo.ADII
