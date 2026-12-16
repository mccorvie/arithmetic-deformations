module

public import Masullo.PartIV.Chapter1.LocalGlobalFull
public import Mathlib.Algebra.Ring.SumsOfSquares
import Masullo.PartIV.Chapter1.LocalGlobalComparison_Imports

/-! Complete §IV.1.7 (2026-12-13), geometric maps between the local and global groups, pp. 394–397. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)

local notation "ιD" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ)
local notation "ιv" => Units.map (RingHom.toMonoidHom (algebraMap F E))

section Obstructions

variable (D)

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. Prescribe
valuation one at a different prime arbitrarily near 1 at v. -/
theorem other_prime_approximation (v' : HeightOneSpectrum (𝓞 F)) (h : v' ≠ D.v) :
    (1 : Eˣ) ∈ closure {b | ∃ d : Fˣ, ιv d = b ∧
      adicOrd v' (algebraMap F (v'.adicCompletion F) (d : F)) = 1} := by
  classical
  rw [mem_closure_iff]
  intro U hU h1
  let S : Finset (HeightOneSpectrum (𝓞 F)) := {D.v, v'}
  let i : S := ⟨D.v, Finset.mem_insert_self _ _⟩
  let j : S := ⟨v', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let W : Set E := Units.val '' U
  let V' : Set (v'.adicCompletion F) := {x | Valued.v x = WithZero.exp (-1 : ℤ)}
  have hW : IsOpen W := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hU
  have hV' : IsOpen V' := isOpen_iff_mem_nhds.mpr fun x hx => by
    have hx' : Valued.v x = WithZero.exp (-1 : ℤ) := hx
    have hn : Valued.v x ≠ 0 := hx'.trans_ne WithZero.exp_ne_zero
    simpa only [V', hx'] using Valued.locally_const hn
  obtain ⟨t, ht⟩ := v'.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
  let B : Set (∀ s : S, s.val.adicCompletion F) :=
    (fun z => z i) ⁻¹' W ∩ (fun z => z j) ⁻¹' V'
  have hB : IsOpen B := (hW.preimage (continuous_apply i)).inter
    (hV'.preimage (continuous_apply j))
  have hBn : B.Nonempty := by
    let z (s : S) : s.val.adicCompletion F :=
      if hs : s.val = v' then hs.symm ▸ t else 1
    refine ⟨z, ?_, ?_⟩
    · show z i ∈ W
      simpa only [z, i, dite_eq_right (Ne.symm h)] using
        (show (1 : E) ∈ W from ⟨1, h1, Units.val_one⟩)
    · show z j ∈ V'
      simpa only [z, j, dite_eq_left rfl] using (show t ∈ V' from ht)
  have hdense : DenseRange (fun x : F => fun s : S => algebraMap F (s.val.adicCompletion F) x) :=
    (show Function.Surjective Prod.fst from fun z => ⟨(z, 0), rfl⟩).denseRange.comp
      (TauCeti.GlobalNumberFields.weakApproximation_denseRange S (∅ : Finset (InfinitePlace F)))
      continuous_fst
  obtain ⟨x, hx, hv⟩ := hdense.exists_mem_open hB hBn
  obtain ⟨b, hb, hbx⟩ := hx
  have hx0 : x ≠ 0 := fun he => b.ne_zero (hbx.trans (he ▸ map_zero _))
  refine ⟨b, hb, Units.mk0 x hx0, Units.ext hbx.symm, ?_⟩
  have he : Valued.v (algebraMap F (v'.adicCompletion F) x) = WithZero.exp (-1 : ℤ) := hv
  rw [adicOrd, Units.val_mk0, he, WithZero.log_exp, neg_neg]

section

private def parityCharacter (v : HeightOneSpectrum (𝓞 F)) : Fˣ →* ℤˣ where
  toFun d := (-1 : ℤˣ) ^ adicOrd v (algebraMap F (v.adicCompletion F) (d : F))
  map_one' := by
    simp only [Units.val_one, map_one, adicOrd, WithZero.log_one, neg_zero, zpow_zero]
  map_mul' d e := by
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    have hn (u : Fˣ) : val (algebraMap F (v.adicCompletion F) (u : F)) ≠ 0 :=
      (val.ne_zero_iff).mpr ((map_ne_zero _).mpr u.ne_zero)
    dsimp only [val] at hn
    simp only [adicOrd, Units.val_mul, map_mul]
    rw [WithZero.log_mul (hn d) (hn e), neg_add, zpow_add]

end

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. The parity
character at v′ is discontinuous for the topology induced at v. -/
theorem other_prime_discontinuous (v' : HeightOneSpectrum (𝓞 F)) (h : v' ≠ D.v) :
    ¬ @Continuous Fˣ ℤˣ (TopologicalSpace.induced ιv inferInstance) ⊥
      (fun d ↦ (-1 : ℤˣ) ^ adicOrd v' (algebraMap F (v'.adicCompletion F) (d : F))) := by
  intro hc
  let χ := parityCharacter v'
  let _ : TopologicalSpace ℤˣ := ⊥
  let _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  let _ : TopologicalSpace Fˣ := TopologicalSpace.induced ιv inferInstance
  have ho : IsOpen (χ ⁻¹' {1}) :=
    hc.isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : Eˣ) ∈ U := by
    have hm : (1 : Fˣ) ∈ χ ⁻¹' {1} := Set.mem_singleton_iff.mpr (map_one χ)
    rw [← hpre] at hm
    simpa only [Set.mem_preimage, map_one] using hm
  obtain ⟨b, hb, d, rfl, hd⟩ := mem_closure_iff.mp (other_prime_approximation D v' h) U hU h1
  have hm : d ∈ ιv ⁻¹' U := hb
  rw [hpre] at hm
  have he : (-1 : ℤˣ) ^ adicOrd v' (algebraMap F (v'.adicCompletion F) (d : F)) = 1 :=
    Set.mem_singleton_iff.mp hm
  rw [hd, zpow_one] at he
  exact (by decide : (-1 : ℤˣ) ≠ 1) he

/-- Paper: Complete Proposition IV.1.7.3.1 (iv:nolift), p. 397. Even
a continuous function extending the natural map of D into D̂ is impossible. -/
theorem no_continuous_extension :
    ¬ ∃ f : Eˣ → Dhat, Continuous f ∧ ∀ d : Fˣ, f (ιv d) = ιD d := by
  rintro ⟨f, hf, hη⟩
  obtain ⟨v', hv'⟩ := exists_ne D.v
  let P := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of ℤˣ)
  let χ : GrpCat.of Fˣ ⟶ (forget₂ ProfiniteGrp GrpCat).obj P :=
    GrpCat.ofHom (parityCharacter v')
  let χhat := ProfiniteGrp.ProfiniteCompletion.lift χ
  have happ (d : Fˣ) : χhat (ιD d) = parityCharacter v' d := by
    have he := ProfiniteGrp.ProfiniteCompletion.lift_eta χ
    exact congrArg (fun k : GrpCat.of Fˣ ⟶ (forget₂ ProfiniteGrp GrpCat).obj P => k d) he
  apply other_prime_discontinuous D v' hv'
  let _ : TopologicalSpace Fˣ := TopologicalSpace.induced ιv inferInstance
  let _ : TopologicalSpace ℤˣ := ⊥
  have hcomp : Continuous (fun d : Fˣ => (χhat (f (ιv d)) : ℤˣ)) :=
    χhat.hom.continuous_toFun.comp (hf.comp continuous_induced_dom)
  exact hcomp.congr (g := fun d : Fˣ => parityCharacter v' d) fun d =>
    (congrArg (fun x : Dhat => χhat x) (hη d)).trans (happ d)

section

private theorem involution_moves_imaginary_unit {L : Type} [Field L] [CharZero L]
    (σ : Gal(AlgebraicClosure L / L)) (hσ : σ ≠ 1)
    (hinv : ∀ x, σ (σ x) = x) (i : AlgebraicClosure L) (hi : i ^ 2 = -1) :
    σ i ≠ i := by
  intro hfix
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra! hall
    exact hσ (AlgEquiv.ext fun x => (hall x).trans (AlgEquiv.one_apply x).symm)
  let z := x - σ x
  have hz0 : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hz : σ z = -z := by
    dsimp only [z]
    rw [map_sub, hinv, neg_sub]
  obtain ⟨y, hy⟩ := IsAlgClosed.isSquare z
  have hy' : y ^ 2 = z := by rw [pow_two, ← hy]
  have hy0 : y ≠ 0 := fun he => hz0 (by simpa only [he, zero_pow (by decide : 2 ≠ 0)] using hy'.symm)
  have hsq : σ y ^ 2 = (i * y) ^ 2 := by
    rw [← map_pow, hy', hz, mul_pow, hi, neg_one_mul, hy']
  apply hy0
  apply CharZero.eq_neg_self_iff.mp
  calc
    y = σ (σ y) := (hinv y).symm
    _ = -y := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
      · calc
          σ (σ y) = i * (i * y) := by
            calc
              σ (σ y) = σ (i * y) := congrArg (fun t => σ t) h
              _ = i * (i * y) := by rw [map_mul, hfix, h]
          _ = -y := by linear_combination y * hi
      · calc
          σ (σ y) = -(i * -(i * y)) := by
            calc
              σ (σ y) = σ (-(i * y)) := congrArg (fun t => σ t) h
              _ = -(i * -(i * y)) := by rw [map_neg, map_mul, hfix, h]
          _ = -y := by linear_combination y * hi

end

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. Degree two
Artin–Schreier obstruction. An involution of an algebraic closure would
make the ground field formally real. See K. Conrad, The Artin–Schreier
theorem, Lemma 2.3 and Theorem 3.1, as recalled on p. 397. -/
theorem involution_excludes_sum_of_squares {L : Type} [Field L] [CharZero L]
    (σ : Gal(AlgebraicClosure L / L)) (hσ : orderOf σ = 2) : ¬ IsSumSq (-1 : L) := by
  let f := algebraMap L (AlgebraicClosure L)
  have htwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hσsq, hσne⟩ := orderOf_eq_prime_iff.mp hσ
  have hinv (x : AlgebraicClosure L) : σ (σ x) = x := by
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using
      congrArg (fun s : Gal(AlgebraicClosure L / L) => s x) hσsq
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure L)
  have hi' : i ^ 2 = -1 := by rw [pow_two, ← hi]
  have hisq : σ i ^ 2 = i ^ 2 := by rw [← map_pow, hi', map_neg, map_one]
  have hif : σ i = -i :=
    (eq_or_eq_neg_of_sq_eq_sq _ _ hisq).resolve_left
      (involution_moves_imaginary_unit σ hσne hinv i hi')
  have fixed_sq (x : L) (hx : IsSumSq x) :
      ∃ t : AlgebraicClosure L, σ t = t ∧ t ^ 2 = f x := by
    induction hx with
    | zero => exact ⟨0, map_zero _, by simp only [zero_pow two_ne_zero, map_zero]⟩
    | @sq_add a s hs ih =>
      obtain ⟨b, hb, hbsq⟩ := ih
      obtain ⟨y, hy⟩ := IsAlgClosed.isSquare (f a + i * b)
      have hysq : y ^ 2 = f a + i * b := by rw [pow_two, ← hy]
      have hysq' : (σ y) ^ 2 = f a - i * b := by
        rw [← map_pow, hysq, map_add, map_mul, hif, hb, σ.commutes, neg_mul, ← sub_eq_add_neg]
      refine ⟨y * σ y, by rw [map_mul, hinv, mul_comm], ?_⟩
      rw [mul_pow, hysq, hysq', map_add, map_mul, ← hbsq]
      linear_combination -(b ^ 2) * hi'
  intro h
  obtain ⟨t, ht, htsq⟩ := fixed_sq (-1) h
  have htsq' : t ^ 2 = -1 := by simpa only [map_neg, map_one] using htsq
  exact involution_moves_imaginary_unit σ hσne hinv t htsq' ht

section

private theorem downstairs_residue_char : CharP (IsLocalRing.ResidueField O) D.w.p := by
  let _ : Fact D.w.p.Prime := ⟨D.w.prime⟩
  apply D.v.charP_residueField_adicCompletionIntegers («K» := F) D.w.p
  rw [D.q_spec.2.2, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 F ⧸ D.v.asIdeal) (residueChar D.v)

private theorem lift_two_squares_first {R : Type*} [CommRing R] [HenselianLocalRing R]
    (h2 : IsUnit (2 : R)) {a b : IsLocalRing.ResidueField R} (ha : a ≠ 0) (hs : a ^ 2 + b ^ 2 = -1) :
    ∃ x y : R, x ^ 2 + y ^ 2 = -1 := by
  obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective b
  have hu : IsLocalRing.residue R x₀ ^ 2 = IsLocalRing.residue R (-1 - y ^ 2) := by
    rw [map_sub, map_neg, map_one, map_pow, ← hs, add_sub_cancel_right]
  obtain ⟨x, hx, -⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    (n := 2) h2 ((IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp ha) hu
  exact ⟨x, y, by rw [hx, sub_add_cancel]⟩

end

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. At odd
residue characteristic the two-square solution lifts. -/
theorem odd_two_squares (h : D.w.p ≠ 2) : ∃ x y : E, x ^ 2 + y ^ 2 = -1 := by
  classical
  let k := IsLocalRing.ResidueField O
  let _ : CharP k D.w.p := downstairs_residue_char D
  have h2 : IsUnit (2 : O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [map_ofNat]
    intro he
    have hd := (CharP.cast_eq_zero_iff k D.w.p 2).mp he
    exact h ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left D.w.prime.ne_one))
  let _ : Fintype k := Fintype.ofFinite k
  have hchar : ringChar k ≠ 2 := (ringChar.eq k D.w.p).trans_ne h
  open Polynomial in
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow (R := k) 2) (degree_X_pow_sub_C (R := k) two_pos (-1))
    (FiniteField.odd_card_of_char_ne_two hchar)
  have hab' : a ^ 2 + b ^ 2 = -1 := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
      ← add_sub_assoc, sub_eq_zero] using hab
  have hl : ∃ x y : O, x ^ 2 + y ^ 2 = -1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro he
        simp only [ha, he, zero_pow two_ne_zero, add_zero] at hab'
        exact (neg_ne_zero.mpr one_ne_zero) hab'.symm
      exact lift_two_squares_first h2 hb ((add_comm _ _).trans hab')
    · exact lift_two_squares_first h2 ha hab'
  obtain ⟨x, y, hxy⟩ := hl
  let j := (D.v.adicCompletionIntegers F).subtype
  refine ⟨j x, j y, ?_⟩
  simpa only [one_mul, map_add, map_pow, map_neg, map_one] using
    congrArg j hxy

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. At 2 the
square root of −7 supplies the first square, to which one adds six ones. -/
theorem dyadic_square (h : D.w.p = 2) : ∃ x : E, x ^ 2 = -7 := by
  let _ : CharP (IsLocalRing.ResidueField O) 2 := h ▸ downstairs_residue_char D
  have h2 : (2 : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.residue_eq_zero_iff _).mp (by
      rw [map_ofNat]
      exact CharP.cast_eq_zero (IsLocalRing.ResidueField O) 2)
  obtain ⟨t, -, ht⟩ :=
    TauCeti.HenselianRing.exists_sq_add_eq_of_mem ((IsLocalRing.maximalIdeal O).neg_mem h2)
  let j := (D.v.adicCompletionIntegers F).subtype
  have ht' : (j t) ^ 2 + j t = -2 := by
    simpa only [map_add, map_pow, map_neg, map_ofNat] using congrArg j ht
  refine ⟨1 + 2 * j t, ?_⟩
  linear_combination 4 * ht'

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. At every
finite place −1 is a sum of squares. -/
theorem minus_one_sum_of_squares : IsSumSq (-1 : E) := by
  by_cases hp : D.w.p = 2
  · obtain ⟨x, hx⟩ := dyadic_square D hp
    have h1 := (IsSumSq.one : IsSumSq (1 : E))
    have h6 : IsSumSq (6 : E) := by
      convert h1.add (h1.add (h1.add (h1.add (h1.add h1)))) using 1
      norm_num
    convert (IsSumSq.mul_self x).add h6 using 1
    rw [← pow_two, hx]
    norm_num
  · obtain ⟨x, y, hxy⟩ := odd_two_squares D hp
    rw [← hxy, pow_two, pow_two]
    exact (IsSumSq.mul_self x).add (IsSumSq.mul_self y)

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. The
absolute Galois group of E has no involution. -/
theorem no_involution (σ : GE) : orderOf σ ≠ 2 := by
  exact fun h => involution_excludes_sum_of_squares σ h (minus_one_sum_of_squares D)

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. The element
−1 survives with order two in the continuous completion, including at 2. -/
theorem local_minus_one_order : orderOf (ScalarGlobalCFT.eta Eˣ (-1)) = 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · simp only [← map_pow, neg_sq, one_pow, map_one]
  · intro he
    let U := TauCeti.unitFiltration E 0
    let _ : TotallyDisconnectedSpace Eˣ := Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
    obtain ⟨π, hπ⟩ := TauCeti.normalizedValuation_surjective («K» := E) (.ofAdd 1)
    let f : Eˣ →ₜ* U := (ContinuousMonoidHom.snd _ _).comp
      (TauCeti.unitsEquivIntProd E π hπ).toContinuousMonoidHom
    have hf : f (-1) = 1 :=
      (ScalarGlobalCFT.lift_eta f (-1)).symm.trans
        ((congrArg (ScalarGlobalCFT.lift f) he).trans (map_one (ScalarGlobalCFT.lift f)))
    have hu : (f (-1) : Eˣ) = -1 := by
      show ((TauCeti.unitsEquivIntProd E π hπ (-1)).2 : Eˣ) = -1
      rw [TauCeti.coe_unitsEquivIntProd_apply_snd, TauCeti.normalizedValuation_neg, map_one,
        (show Multiplicative.toAdd (1 : Multiplicative ℤ) = 0 from rfl), neg_zero, zpow_zero, mul_one]
    have hh : (-1 : Eˣ) = 1 := hu.symm.trans (congrArg (fun u : U => (u : Eˣ)) hf)
    exact one_ne_zero (CharZero.neg_eq_self_iff.mp
      (by simpa only [Units.val_neg, Units.val_one] using congrArg Units.val hh : -(1 : E) = 1))

end Obstructions

variable {A : ClosureData D} {p : Points M A}
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete proof of Proposition IV.1.7.3.1, p. 397. The actual
global loop with coordinates (1,−1) has order two before and after comparison. -/
theorem minus_one_obstruction (e : Pinned p) :
    let γ := (globalIso Ω M).symm (1, ιD (-1))
    orderOf γ = 2 ∧ orderOf (reverseMap Ω e γ) = 2 := by
  let z := ιD (-1)
  let γ := (globalIso Ω M).symm (1, z)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hl : ScalarGlobalCFT.lambdaV F D.v z = ScalarGlobalCFT.eta Eˣ (-1) :=
    (ScalarGlobalCFT.lambdaV_apply F D.v (-1)).trans
      (congrArg (ScalarGlobalCFT.eta Eˣ) (Units.map_neg_one (algebraMap F E)))
  have hz : z ≠ 1 := by
    intro he
    have he' := hl.symm.trans (he ▸ map_one (ScalarGlobalCFT.lambdaV F D.v))
    exact (orderOf_eq_prime_iff.mp (local_minus_one_order D)).2 he'
  have hzsq : z ^ 2 = 1 := by
    let η := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom
    show (η (-1)) ^ 2 = 1
    simp only [← map_pow, neg_sq, one_pow, map_one]
  have hc : (globalCoordinates M Ω γ).2 = z := by
    rw [← globalIso_apply]
    exact congrArg Prod.snd ((globalIso Ω M).apply_symm_apply (1, z))
  refine ⟨((globalIso Ω M).symm.toMulEquiv.orderOf_eq (1, z)).trans ?_, ?_⟩
  · apply orderOf_eq_prime
    · exact Prod.ext (one_pow 2) hzsq
    · exact fun he => hz (congrArg Prod.snd he)
  · rw [reverseMap_apply, hc, hl]
    exact ((thetaAb e.toCoordinates).symm.toMulEquiv.orderOf_eq _).trans (local_minus_one_order D)

/-- Paper: Complete Proposition IV.1.7.3.1 (iv:nolift), p. 397. The
reverse surjection admits no homomorphic lift through G_E → G_E^ab. -/
theorem no_lift (e : Pinned p) :
    ¬ ∃ f : Aut (globalFiber M Ω) →* GE, ∀ γ, ab (f γ) = reverseMap Ω e γ := by
  rintro ⟨f, hf⟩
  let γ := (globalIso Ω M).symm (1, ιD (-1))
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hγ, hrev⟩ := minus_one_obstruction Ω e
  apply no_involution D (f γ)
  apply orderOf_eq_prime
  · rw [← map_pow, (orderOf_eq_prime_iff.mp hγ).1, map_one]
  · intro he
    apply (orderOf_eq_prime_iff.mp hrev).2
    rw [← hf γ, he]
    exact (QuotientGroup.mk' _).map_one

/-- Paper: Complete Proposition IV.1.7.3.1, p. 397. In particular there
is no lift in the category of topological groups. -/
theorem no_continuous_lift (e : Pinned p) :
    ¬ ∃ f : Aut (globalFiber M Ω) →ₜ* GE, ∀ γ, ab (f γ) = reverseMap Ω e γ := by
  rintro ⟨f, hf⟩
  exact no_lift Ω e ⟨f.toMonoidHom, hf⟩

section Witnesses

section

private def splitAlgebra (R : Type) [CommRing R] : CommAlgCat.FiniteEtale.{0} R :=
  CommAlgCat.FiniteEtale.of R (ℤˣ → R)

private def shiftSheets (R : Type) [CommRing R] (s : ℤˣ) : (ℤˣ → R) →ₐ[R] (ℤˣ → R) :=
  AlgHom.pi fun i => Pi.evalAlgHom R (fun _ : ℤˣ => R) (i * s)

private def shiftAction (R : Type) [CommRing R] : ℤˣ →* End (Opposite.op (splitAlgebra R)) where
  toFun s := End.of (CommAlgCat.FiniteEtale.ofHom (shiftSheets R s)).op
  map_one' := congrArg (fun f => End.of (CommAlgCat.FiniteEtale.ofHom f).op)
    (show shiftSheets R 1 = AlgHom.id R (ℤˣ → R) from
      AlgHom.ext fun f => funext fun i => congrArg f (mul_one i))
  map_mul' s t := congrArg (fun f => End.of (CommAlgCat.FiniteEtale.ofHom f).op)
    (show shiftSheets R (s * t) = (shiftSheets R t).comp (shiftSheets R s) from
      AlgHom.ext fun f => funext fun i => congrArg f (by rw [mul_comm s t, mul_assoc]))

private theorem split_algebra_two (R : Type) [CommRing R] :
    Nonempty ((splitAlgebra R).obj ≃ₐ[R] (Fin 2 → R)) := by
  let e : Fin 2 ≃ ℤˣ := Equiv.ofBijective (fun i => if i = 0 then 1 else -1) (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact ((by decide : (1 : ℤˣ) ≠ -1) hij).elim
      · exact ((by decide : (-1 : ℤˣ) ≠ 1) hij).elim
      · rfl
    · intro s
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
  exact ⟨AlgEquiv.piCongrLeft' R (fun _ : ℤˣ => R) e.symm⟩

private theorem shift_orbit_injective (R L : Type) [CommRing R] [Field L] [Algebra R L] :
    let x := (Algebra.ofId R L).comp (Pi.evalAlgHom R (fun _ : ℤˣ => R) 1)
    Function.Injective (fun s : ℤˣ => (CommAlgCat.FiniteEtale.fiber R L).map
      (shiftAction R s).asHom x) := by
  classical
  dsimp only
  intro s t hst
  by_contra hne
  have he := congrArg (fun z : (ℤˣ → R) →ₐ[R] L => z (Pi.single s 1)) hst
  change (Algebra.ofId R L) ((shiftSheets R s) (Pi.single s 1) 1) =
    (Algebra.ofId R L) ((shiftSheets R t) (Pi.single s 1) 1) at he
  simp only [shiftSheets, AlgHom.pi_apply, Pi.evalAlgHom_apply, one_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm hne), map_one, map_zero] at he
  exact one_ne_zero he

private theorem parity_at_uniformizer (v : HeightOneSpectrum (𝓞 F)) :
    ∃ d : Fˣ, parityCharacter v d = -1 := by
  obtain ⟨a, ha⟩ := v.valuation_surjective F (WithZero.exp (-1 : ℤ))
  have ha0 : a ≠ 0 := (v.valuation F).ne_zero_iff.mp (ha.trans_ne WithZero.exp_ne_zero)
  refine ⟨Units.mk0 a ha0, ?_⟩
  show (-1 : ℤˣ) ^ adicOrd v (algebraMap F (v.adicCompletion F) a) = -1
  have he : Valued.v (algebraMap F (v.adicCompletion F) a) = WithZero.exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' a).trans ha
  rw [adicOrd, he, WithZero.log_exp, neg_neg, zpow_one]

private theorem parity_continuous_at_own_prime (v : HeightOneSpectrum (𝓞 F)) :
    @Continuous Fˣ ℤˣ
      (TopologicalSpace.induced (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom)
        inferInstance) ⊥ (parityCharacter v) := by
  let i := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
  let _ : TopologicalSpace Fˣ := TopologicalSpace.induced i inferInstance
  let _ : TopologicalSpace ℤˣ := ⊥
  have hc : Continuous (fun d : Fˣ => (i d : v.adicCompletion F)) :=
    Units.continuous_val.comp continuous_induced_dom
  refine continuous_iff_continuousAt.mpr fun d =>
    Filter.EventuallyEq.continuousAt (y := parityCharacter v d) ?_
  have hn := (Valued.v.ne_zero_iff).mpr (i d).ne_zero
  filter_upwards [hc.continuousAt.eventually (Valued.locally_const hn)] with b hb
  show (-1 : ℤˣ) ^ (-WithZero.log (Valued.v (i b : v.adicCompletion F))) =
    (-1 : ℤˣ) ^ (-WithZero.log (Valued.v (i d : v.adicCompletion F)))
  rw [hb]

private def twoSheetAction {G : Type} [Monoid G] (R : Type) [CommRing R]
    (χ : G →* ℤˣ) : Action (CommAlgCat.FiniteEtale.{0} R)ᵒᵖ G :=
  ⟨Opposite.op (splitAlgebra R), (shiftAction R).comp χ⟩

private theorem shift_orbits_continuous_iff {G R : Type} [Monoid G] [TopologicalSpace G]
    [CommRing R] (Ψ : (CommAlgCat.FiniteEtale.{0} R)ᵒᵖ ⥤ FintypeCat.{0})
    (χ : G →* ℤˣ) (x : Ψ.obj (Opposite.op (splitAlgebra R)))
    (hx : Function.Injective (fun s : ℤˣ => Ψ.map (shiftAction R s).asHom x)) :
    (∀ y : Ψ.obj (twoSheetAction R χ).V, @Continuous G _ inferInstance ⊥
      (fun d => Ψ.map ((twoSheetAction R χ).ρ d).asHom y)) ↔
      @Continuous G ℤˣ inferInstance ⊥ χ := by
  let _ : TopologicalSpace ℤˣ := ⊥
  let _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  let S := Ψ.obj (Opposite.op (splitAlgebra R))
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := ⟨rfl⟩
  constructor
  · intro hh
    let orbit (s : ℤˣ) := Ψ.map (shiftAction R s).asHom x
    have ho : Continuous (fun d => orbit (χ d)) := hh x
    have hi : Continuous (Function.invFun orbit) := continuous_of_discreteTopology
    exact (hi.comp ho).congr fun d => Function.leftInverse_invFun hx (χ d)
  · intro hc y
    exact (continuous_of_discreteTopology (f := fun s => Ψ.map (shiftAction R s).asHom y)).comp hc

private theorem shift_base_orbit (H L : Type) [Field H] [NumberField H] [Field L]
    [IsSepClosed L] [Algebra (HorizontalField H) L] :
    let Ψ := baseFiberFunctor H L
    ∃ x : Ψ.obj (Opposite.op (splitAlgebra (𝓞 H))),
      Function.Injective (fun s : ℤˣ => Ψ.map (shiftAction (𝓞 H) s).asHom x) := by
  let _ : Algebra (𝓞 H) L := ((algebraMap (HorizontalField H) L).comp
    ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  exact ⟨(Algebra.ofId (𝓞 H) L).comp (Pi.evalAlgHom (𝓞 H) (fun _ : ℤˣ => 𝓞 H) 1),
    shift_orbit_injective (𝓞 H) L⟩

private theorem two_sheet_nontrivial {G R : Type} [Monoid G] [CommRing R]
    (Ψ : (CommAlgCat.FiniteEtale.{0} R)ᵒᵖ ⥤ FintypeCat.{0})
    (x : Ψ.obj (Opposite.op (splitAlgebra R)))
    (hx : Function.Injective (fun s : ℤˣ => Ψ.map (shiftAction R s).asHom x))
    (χ : G →* ℤˣ) (d : G) (hd : χ d = -1) : (twoSheetAction R χ).ρ d ≠ 1 := by
  intro he
  have he' : shiftAction R (χ d) = 1 := he
  rw [hd, ← map_one (shiftAction R)] at he'
  exact (by decide : (-1 : ℤˣ) ≠ 1)
    (hx (congrArg (fun e : End (Opposite.op (splitAlgebra R)) => Ψ.map e.asHom x) he'))

end

/-- Paper: Complete IV.1.7.1, p. 394. Continuous and discontinuous
permutations both occur on split two-sheeted covers. The latter give
examples where completion alone cannot extend the descent. -/
theorem split_examples (M : IntegralModel c) (D : Place g) :
    ∃ P Q : Action (CommAlgCat.FiniteEtale.{0} (𝓞 H))ᵒᵖ Fˣ,
      Nonempty (P.V.unop.obj ≃ₐ[𝓞 H] (Fin 2 → 𝓞 H)) ∧
      Nonempty (Q.V.unop.obj ≃ₐ[𝓞 H] (Fin 2 → 𝓞 H)) ∧
      (∃ d, P.ρ d ≠ 1) ∧ (∃ d, Q.ρ d ≠ 1) ∧
      continuousAtPlace M D ((pullbackToQuotient M).obj P) ∧
      ¬ continuousAtPlace M D ((pullbackToQuotient M).obj Q) := by
  classical
  obtain ⟨v', hv'⟩ := exists_ne D.v
  let R := 𝓞 H
  let L := AlgebraicClosure (HorizontalField H)
  let _ : TopologicalSpace Fˣ := TopologicalSpace.induced
    (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom) inferInstance
  let P := twoSheetAction R (parityCharacter D.v)
  let Q := twoSheetAction R (parityCharacter v')
  obtain ⟨x, hx⟩ := shift_base_orbit H L
  let Ψ := baseFiberFunctor H L
  obtain ⟨d₁, hd₁⟩ := parity_at_uniformizer D.v
  obtain ⟨d₂, hd₂⟩ := parity_at_uniformizer v'
  refine ⟨P, Q, split_algebra_two R, split_algebra_two R,
    ⟨d₁, two_sheet_nontrivial Ψ x hx (parityCharacter D.v) d₁ hd₁⟩,
    ⟨d₂, two_sheet_nontrivial Ψ x hx (parityCharacter v') d₂ hd₂⟩, ?_, ?_⟩
  · exact (continuous_iff_sheets M D L P).mpr
      ((shift_orbits_continuous_iff Ψ (parityCharacter D.v) x hx).mpr
        (parity_continuous_at_own_prime D.v))
  · exact fun hq => other_prime_discontinuous D v' hv'
      ((shift_orbits_continuous_iff Ψ (parityCharacter v') x hx).mp
        ((continuous_iff_sheets M D L Q).mp hq))

/-- Paper: Complete (IV.1.7.1.2), p. 394. Nonidentity scalar arrows
on both generic fibres factor with their original tests. The inverse
residue prime is present in the field and lies outside the plus ring. -/
theorem span_examples (M : IntegralModel c) {B : Base D}
    (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    ∃ (U W : X M B) (f : DiscreteArrow U W) (y : (toLarge h W).test.carrier),
      f.d ≠ 1 ∧ f.right.a ≠ 1 ∧ (f.large h).hom = f.left.hom ∧
      (toLarge h W).test.algebraMapB (D.w.p : 𝓞 H) * y = 1 ∧ y ∉ (toLarge h W).test.plus := by
  have hn : Nonempty (Point M (⟨B, ⊤⟩ : Presentation D)) := by
    rcases h with rfl | ⟨A, rfl⟩
    · obtain ⟨A⟩ := closureData_nonempty (D := D)
      obtain ⟨p⟩ := points_nonempty M A
      exact ⟨p.pc.over (cToη A)⟩
    · obtain ⟨p⟩ := points_nonempty M A
      exact ⟨p.pc⟩
  obtain ⟨q⟩ := hn
  let W := q.x
  let a : Fˣ := -1
  let U : X M B := { W with pt := a • W.pt }
  let f : DiscreteArrow U W :=
    ⟨a, 𝟙 W.test, RingHom.id_comp W.coeff, PuncturedTowerPoint.map_id _⟩
  have ha : a ≠ 1 := fun he => one_ne_zero (CharZero.neg_eq_self_iff.mp
    (show -(1 : F) = 1 from congrArg Units.val he))
  have hai : ιv a ≠ 1 := by
    intro he
    have he' := (Units.map_neg_one (algebraMap F E)).symm.trans he
    exact one_ne_zero (CharZero.neg_eq_self_iff.mp
      (show -(1 : E) = 1 from congrArg Units.val he'))
  let r : 𝓞 H := D.w.p
  obtain ⟨b, hb⟩ := generic_inverts h W r (Nat.cast_ne_zero.mpr D.w.prime.ne_zero)
  have hv : Valued.v (algebraMap (𝓞 H) K r) < 1 :=
    (D.w.w.valuedAdicCompletion_eq_valuation («K» := H) r).trans_lt
      ((D.w.w.valuation_lt_one_iff_mem («K» := H) r).mpr D.w.above)
  have ht : IsTopologicallyNilpotent (algebraMap (𝓞 H) V r) :=
    tendsto_subtype_rng.mpr (Valued.tendsto_zero_pow_of_v_lt_one hv)
  have hr : IsTopologicallyNilpotent (W.test.algebraMapB r) := by
    have he := ht.map W.continuous_toV
    rwa [← RingHom.comp_apply, W.commutes] at he
  have hmul : W.test.algebraMapB r * (↑b⁻¹ : W.test.carrier) = 1 := by
    rw [← hb, Units.mul_inv]
  let y : W.test.carrier := ↑b⁻¹
  refine ⟨U, W, f, y, ha, hai, ?_, hmul, ?_⟩
  · rfl
  · intro hy
    let _ : Nontrivial W.test.carrier := (algebraMap W.test.carrier q.Ω : _ →+* _).domain_nontrivial
    have hpb := TauCeti.Huber.mem_powerBoundedSubring.mp (W.test.le_powerBounded hy)
    have hnil := hpb.isTopologicallyNilpotent_mul hr
    rw [mul_comm, hmul] at hnil
    have ht : Filter.Tendsto (fun n : ℕ => (1 : W.test.carrier) ^ n) Filter.atTop (nhds 0) := hnil
    simp only [one_pow] at ht
    exact zero_ne_one (tendsto_nhds_unique ht tendsto_const_nhds)

section

private theorem exists_moved_sheet {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}
    (β : Aut Φ) (hβ : β ≠ 1) : ∃ (Y : C) (x : Φ.obj Y), β.asIso.hom.app Y x ≠ x := by
  by_contra! he
  apply hβ
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  exact FintypeCat.hom_ext _ _ (he Y)

private theorem induced_app_through_path {C C' : Type 1} [Category.{1} C] [Category.{1} C']
    {Φ : C ⥤ FintypeCat.{0}} {Ψ : C' ⥤ FintypeCat.{0}}
    (T : C ⥤ C') (path : Φ ≅ T ⋙ Ψ) (y : Aut Ψ) (Y : C) (x : Φ.obj Y) :
    path.hom.app Y ((induced T path y).asIso.hom.app Y x) =
      y.asIso.hom.app (T.obj Y) (path.hom.app Y x) := by
  have he : (induced T path y).asIso.hom ≫ path.hom =
      path.hom ≫ (Functor.isoWhiskerLeft T y.asIso).hom := by
    rw [induced_apply]
    change (path.hom ≫ (Functor.isoWhiskerLeft T y.asIso).hom ≫ path.inv) ≫ path.hom = _
    simp only [Category.assoc, path.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ => f.app Y x) he

end

/-- One nontrivial scalar is visible on a global continuous cover and
its pullback to the local quotient, using the same fibre path. -/
theorem quotient_example (w : Reduction D) (p : Points M A) :
    ∃ (Y : (continuousAtPlace M D).FullSubcategory)
      (path : vFiber M Ω D ≅ extendCovers M D ⋙ p.integralFiber)
      (γ : Aut (globalFiber M Ω)) (τ : Aut p.pc.fiber)
      (x : (vFiber M Ω D).obj Y),
      let y := p.fromη (p.fromC τ)
      quotient M Ω D γ = induced (extendCovers M D) path y ∧
      vCoordinates M Ω D (quotient M Ω D γ) = comparison w p y ∧
      theta p y ≠ 1 ∧ (quotient M Ω D γ).asIso.hom.app Y x ≠ x ∧
      y.asIso.hom.app ((extendCovers M D).obj Y) (path.hom.app Y x) ≠ path.hom.app Y x := by
  obtain ⟨N, R, τ, z, -, ht, -⟩ := scalarSheet_example p
  let y := p.fromη (p.fromC τ)
  have hθ : theta p y ≠ 1 := fun he =>
    ht (congrArg (fun t : ScalarGlobalCFT.Hat Eˣ => t.val N) he)
  obtain ⟨path, hpath⟩ := comparison_pullback Ω w p
  let β := induced (extendCovers M D) path y
  have hβ : β ≠ 1 := by
    intro he
    have hc : vCoordinates M Ω D β = comparison w p y := hpath y
    rw [he, map_one] at hc
    exact hθ (congrArg Prod.snd hc.symm)
  obtain ⟨Y, x, hx⟩ := exists_moved_sheet β hβ
  obtain ⟨γ, hγ⟩ := quotient_surjective M Ω D β
  refine ⟨Y, path, γ, τ, x, hγ, ?_, hθ, ?_, ?_⟩
  · rw [hγ]
    exact hpath y
  · exact fun he => hx (by simpa only [hγ] using he)
  · intro he
    have hpx := induced_app_through_path (extendCovers M D) path y Y x
    have hpx' : path.hom.app Y (β.asIso.hom.app Y x) = path.hom.app Y x := hpx.trans he
    exact hx ((FintypeCat.equivEquivIso.symm (path.app Y)).injective hpx')

section

private theorem exists_unit_congruence_separating {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (u : Rˣ) (hu : u ≠ 1) :
    ∃ m : ℕ+, (u : R) - 1 ∉ IsLocalRing.maximalIdeal R ^ (m : ℕ) := by
  let I := IsLocalRing.maximalIdeal R
  have hs : ∃ n : ℕ, (u : R) - 1 ∉ I ^ n := by
    by_contra! h
    have hm : (u : R) - 1 ∈ (⨅ n : ℕ, I ^ n : Ideal R) := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hm
    exact hu (Units.ext (sub_eq_zero.mp (Ideal.mem_bot.mp hm)))
  obtain ⟨n, hn⟩ := hs
  have hn0 : n ≠ 0 := by
    intro h
    apply hn
    rw [h, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  exact ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, hn⟩

end

/-- The diagonal test can use genuinely distinct division points at a
finite level, with a nontrivial sheet unit and the inverse congruence. -/
theorem signed_example (e : Pinned p) :
    ∃ ι : E →+* K, letI := ι.toAlgebra
      IsCompatibleCompletion D.v D.w.w D.loc ∧
      ∃ (x : Kˣ) (τ : GK) (u : Oˣ) (m : ℕ+) (a : 𝓞 F)
        (P Q : (K ⊗[V] (PowerSeries V ⧸ M.divisionIdeal D.loc m)) →ₐ[K] AlgebraicClosure K),
        ab τ = ScalarGlobalCFT.localReciprocity H D.w.w (ScalarGlobalCFT.eta Kˣ x) ∧
        theta p (p.fromη (diagonal e τ)) =
          ScalarGlobalCFT.eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u) ∧
        u ≠ 1 ∧ algebraMap (𝓞 F) O a * u - 1 ∈ IsLocalRing.maximalIdeal O ^ (m : ℕ) ∧
        (∀ t, Q t = τ (P t)) ∧ P ≠ Q ∧
        IsScalarDivisionPoint M D.loc m (AlgebraicClosure K) a P Q := by
  obtain ⟨ι, hι, x, τ, u, -, hτ, -, -, -, hθ, hθne⟩ := diagonal_example e
  let _ : Algebra E K := ι.toAlgebra
  have hu : u ≠ 1 := by
    intro he
    apply hθne
    rw [hθ, he, map_one, map_one]
  obtain ⟨m, hm⟩ := exists_unit_congruence_separating u hu
  let I := IsLocalRing.maximalIdeal O ^ (m : ℕ)
  let i := algebraMap (𝓞 F) O
  obtain ⟨a, ha⟩ := D.v.exists_algebraMap_sub_mem_maximalIdeal_pow («K» := F) (↑u⁻¹ : O) (m : ℕ)
  have hac : i a * (u : O) - 1 ∈ I := by
    rw [show i a * (u : O) - 1 = (i a - (↑u⁻¹ : O)) * (u : O) by rw [sub_mul, Units.inv_mul]]
    exact I.mul_mem_right _ ha
  obtain ⟨P, -, hP⟩ := divisionPoints_freeRankOne M D.loc m (AlgebraicClosure K)
  let Q := τ.toAlgHom.comp P
  have hPQ (t) : Q t = τ (P t) := rfl
  have hs := diagonal_signed_local_symbol e hι x τ hτ u hθ m a hac P Q hPQ
  refine ⟨ι, hι, x, τ, u, m, a, P, Q, hτ, hθ, hu, hac, hPQ, ?_, hs⟩
  intro he
  have hone : IsScalarDivisionPoint M D.loc m (AlgebraicClosure K) 1 P P := by
    rw [isScalarDivisionPoint_iff, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
      PowerSeries.map_X]
    rfl
  have ha₀ : a - 1 ∈ D.v.asIdeal ^ (m : ℕ) := (hP a 1 Q hs).mp (he ▸ hone)
  have hia : i a - 1 ∈ I := by
    rw [← map_one i, ← map_sub]
    show a - 1 ∈ I.under (𝓞 F)
    rwa [show I.under (𝓞 F) = D.v.asIdeal ^ (m : ℕ) from
      D.v.under_maximalIdeal_pow_adicCompletionIntegers («K» := F) (m : ℕ)]
  apply hm
  rw [show (u : O) - 1 = (i a * (u : O) - 1) - (i a - 1) * (u : O) by ring]
  exact I.sub_mem hac (I.mul_mem_right _ hia)

section

private theorem place_of_norm_three {L : Type} [Field L] [NumberField L] (g₀ : Ground L L)
    (I : Ideal (𝓞 L)) (hI : I.absNorm = 3) :
    ∃ d : Place g₀, d.q = 3 ∧ d.w.p = 3 ∧ d.w.w = d.v := by
  have hprime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hI]; exact Nat.prime_three)
  have hne : I ≠ ⊥ := fun he => Nat.prime_three.ne_zero (by rw [← hI, he, Ideal.absNorm_bot])
  let v : HeightOneSpectrum (𝓞 L) := ⟨I, hprime, hne⟩
  have hv : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers L)
  obtain ⟨d, hd, hw, hp, _⟩ := place_exists g₀ v v hv π hπ
  have hm := Ideal.absNorm_mem I
  rw [hI] at hm
  have hz := (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  rw [map_natCast] at hz
  have hdiv := (ringChar.spec (𝓞 L ⧸ I) 3).mp hz
  refine ⟨d, ?_, hp.trans ?_, hw.trans hd.symm⟩
  · rw [Place.q, hd]
    exact hI
  · exact (Nat.dvd_prime Nat.prime_three).mp hdiv |>.resolve_left (residueChar_prime v).ne_one

private theorem self_ground_of_pid (L : Type) [Field L] [NumberField L]
    [IsPrincipalIdealRing (𝓞 L)] : Nonempty (Ground L L) := by
  have : Subsingleton (ClassGroup (𝓞 L)) := by
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp
      ((card_classGroup_eq_one_iff (R := 𝓞 L)).mpr inferInstance)
    exact ⟨fun a b => (hx a).trans (hx b).symm⟩
  refine ⟨{
    abelian := inferInstance
    unramified := fun v =>
      (inferInstance : @Algebra.IsUnramifiedAt (𝓞 L) _ _ _ (Algebra.id _) v.asIdeal _)
    infinitePlaces := inferInstance
    artin := {
      toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one 1).symm }
    arithmetic := fun _ w _ => ?_ }⟩
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt («K» := L) (L := L) w.asIdeal w.ne_bot
  rw [Subsingleton.elim σ 1] at hσ
  exact hσ

private theorem sqrt_three_data :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Ground L L) (t : 𝓞 L),
      Module.finrank ℚ L = 2 ∧ (t : L) ^ 2 = 3 ∧ (Ideal.span {t}).absNorm = 3 := by
  let f := Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)
  let _ : Fact (Irreducible f) := ⟨by
    apply (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
    intro q hq
    apply Int.prime_three.not_isSquare
    apply Rat.isSquare_intCast_iff.mp
    exact ⟨q, by rw [← pow_two, hq]; norm_num⟩⟩
  let L := AdjoinRoot f
  obtain ⟨t, hmin, hgen⟩ :=
    TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_adjoinRoot 3 3 (by norm_num)
  have hr : Module.finrank ℚ L = 2 := finrank_rat_eq_two hmin hgen
  have _ : IsTotallyReal L :=
    isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by decide)
  have _ : IsPrincipalIdealRing (𝓞 L) := by
    apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hr, IsTotallyReal.nrComplexPlaces_eq_zero L,
      discr_eq_four_mul_of_mod_four_ne_one hmin hgen Int.prime_three.squarefree (by decide)]
    norm_num
  obtain ⟨g₀⟩ := self_ground_of_pid L
  have ht : (t : L) ^ 2 = 3 := by simpa only [map_ofNat] using coe_gen_sq hmin
  have ht' : t ^ 2 = ((3 : ℕ) : 𝓞 L) := by
    rw [gen_sq hmin, map_ofNat]
    norm_num
  refine ⟨L, inferInstance, inferInstance, g₀, t, hr, ht, Nat.pow_left_injective two_ne_zero ?_⟩
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow, ht', Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, hr]

end

section

-- The twelfth root (t + i) / 2 is integral, and conjugation moves it by a unit
-- even at the primes over 2, where looking at i alone would not suffice.
private theorem inertia_fixes_i {L N : Type} [Field L] [NumberField L] [Field N]
    [NumberField N] [Algebra L N] (t : L) (ht : t ^ 2 = 3) (i : N) (hi : i ^ 2 = -1)
    (P : HeightOneSpectrum (𝓞 N)) (σ : Gal(N/L)) (hσ : σ ∈ P.asIdeal.inertia Gal(N/L)) :
    σ i = i := by
  have hsq : σ i ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
  refine (eq_or_eq_neg_of_sq_eq_sq _ _ hsq).resolve_right fun hneg => ?_
  let a := algebraMap L N t
  have ha : a ^ 2 = 3 := by rw [← map_pow, ht, map_ofNat]
  have hc : ((a + i) / 2) ^ 3 = i := by
    field_simp
    linear_combination (a + 3 * i) * ha + (3 * a + i) * hi
  have hint : IsIntegral ℤ i := IsIntegral.of_pow two_pos (by rw [hi]; exact isIntegral_one.neg)
  let z : 𝓞 N := ⟨(a + i) / 2, IsIntegral.of_pow (by decide : 0 < 3) (hc.symm ▸ hint)⟩
  have hz : (σ • z - z) ^ 2 = (-1 : 𝓞 N) := by
    apply RingOfIntegers.ext
    show (σ ((a + i) / 2) - (a + i) / 2) ^ 2 = -1
    rw [map_div₀, map_add, σ.commutes t, hneg, map_ofNat]
    have he : (a + -i) / 2 - (a + i) / 2 = -i := by ring
    rw [he, neg_sq, hi]
  have hm := P.asIdeal.pow_mem_of_mem (hσ z) 2 two_pos
  rw [hz] at hm
  exact (Ideal.ne_top_iff_one _).mp P.isPrime.ne_top ((P.asIdeal.neg_mem_iff).mp hm)

open scoped IntermediateField

private theorem unramified_adjoin_i {L : Type} [Field L] [NumberField L]
    (t : L) (ht : t ^ 2 = 3) (i : AlgebraicClosure L) (hi : i ^ 2 = -1) :
    IsFiniteUnramifiedSubextension L L⟮i⟯ := by
  let _ : FiniteDimensional L L⟮i⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  let _ : NumberField L⟮i⟯ := { to_finiteDimensional := Module.Finite.trans L L⟮i⟯ }
  have _ : Normal L L⟮i⟯ := by
    apply IntermediateField.normal_iff_forall_map_le.mpr
    intro σ
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    have hsq : σ i ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
    have hmem := IntermediateField.mem_adjoin_simple_self L i
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · exact h.symm ▸ hmem
    · rw [h]
      exact L⟮i⟯.neg_mem hmem
  have _ : IsGalois L L⟮i⟯ := IsGalois.mk
  refine ⟨inferInstance, fun P => ?_⟩
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot («K» := L), Subgroup.eq_bot_iff_forall]
  intro σ hσ
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext L
  rintro x (rfl : x = i)
  exact inertia_fixes_i t ht _ (Subtype.ext hi) P σ hσ

end

section

open scoped IntermediateField

private theorem unramified_imaginary_unit {L : Type} [Field L] [NumberField L]
    (t : L) (ht : t ^ 2 = 3) :
    ∃ x : 𝓞 (maximalUnramifiedExtension L), x ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure L)
  have hi' : i ^ 2 = -1 := by rw [pow_two, ← hi]
  have hle : L⟮i⟯ ≤ maximalUnramifiedExtension L := by
    rw [maximalUnramifiedExtension_def]
    exact le_iSup_of_le L⟮i⟯ (le_iSup_of_le (unramified_adjoin_i t ht i hi') le_rfl)
  let j : maximalUnramifiedExtension L := ⟨i, hle (IntermediateField.mem_adjoin_simple_self L i)⟩
  have hj : j ^ 2 = -1 := Subtype.ext hi'
  have hint : IsIntegral ℤ j := IsIntegral.of_pow two_pos (by rw [hj]; exact isIntegral_one.neg)
  exact ⟨⟨j, hint⟩, RingOfIntegers.ext hj⟩

private theorem cube_moves_i {R : Type} [Field R] (h3 : (3 : R) = 0) (u : R)
    (hu : u ^ 2 = -1) : u ^ 3 ≠ u := by
  intro hf
  have hn : u ≠ 0 := fun h => (neg_ne_zero.mpr one_ne_zero)
    (hu.symm.trans (by rw [h, zero_pow two_ne_zero]))
  have hneg : -u = u := by rw [← neg_one_mul, ← hu, ← pow_succ, hf]
  apply hn
  linear_combination u * h3 + hneg

private theorem coefficient_frobenius_moves_i {L : Type} [Field L] [NumberField L]
    {g₀ : Ground L L} (d : Place g₀) (w : Reduction d) (hq : d.q = 3) (hp : d.w.p = 3)
    (hw : d.w.w = d.v) (x : 𝓞 (maximalUnramifiedExtension L)) (hx : x ^ 2 = -1) :
    delta w (frobeniusAt d) ≠ 1 := by
  let k := IsLocalRing.ResidueField (d.w.w.adicCompletionIntegers L)
  have hcard : Nat.card k = 3 := by
    dsimp only [k]
    rw [hw]
    exact d.q_spec.2.1.symm.trans hq
  have _ : Fact d.w.p.Prime := ⟨d.w.prime⟩
  have _ : CharP k 3 := hp ▸
    d.w.w.charP_residueField_adicCompletionIntegers («K» := L) d.w.p d.w.above
  have h3 : (3 : AlgebraicClosure k) = 0 := by
    have h := congrArg (algebraMap k (AlgebraicClosure k)) (CharP.cast_eq_zero k 3)
    rw [map_natCast, map_zero] at h
    exact h
  have hs : (w.red x) ^ 2 = -1 := by rw [← map_pow, hx, map_neg, map_one]
  intro he
  obtain ⟨y, hy, hred⟩ := delta_frobenius w x
  rw [he, AlgEquiv.one_apply] at hy
  rw [RingOfIntegers.ext hy, hcard] at hred
  exact cube_moves_i h3 _ hs hred.symm

end

/-- A nonconstant coefficient example. In ℚ(√3) the ordinary class
number is one. Adjoining i gives a quadratic extension unramified at
finite primes, with nontrivial Frobenius at the prime of norm three. -/
theorem coefficient_example :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g₀ : Ground L L)
      (d : Place g₀) (w : Reduction d), Module.finrank ℚ L = 2 ∧
      (∃ x : L, x ^ 2 = 3) ∧ d.q = 3 ∧ delta w (frobeniusAt d) ≠ 1 := by
  obtain ⟨L, _, _, g₀, t, hr, ht, hnorm⟩ := sqrt_three_data
  obtain ⟨d, hq, hp, hw⟩ := place_of_norm_three g₀ _ hnorm
  obtain ⟨w⟩ := reduction_nonempty d
  obtain ⟨x, hx⟩ := unramified_imaginary_unit (t : L) ht
  exact ⟨L, inferInstance, inferInstance, g₀, d, w, hr, ⟨t, ht⟩, hq,
    coefficient_frobenius_moves_i d w hq hp hw x hx⟩

section

private theorem xi_nontrivial (c : CoherentGenerators g) (d : Place g) : xi c d ≠ 1 := by
  intro h
  have he : xiInteger c d = 1 :=
    RingOfIntegers.coe_injective (show (xiInteger c d : F) = 1 from congrArg Units.val h)
  have hn : localDegree d.v ≠ 0 :=
    (orderOf_pos (ClassGroup.mk0 (primeIdeal d.v))).ne'
  have hi := xi_ideal c d
  rw [he, Ideal.span_singleton_one] at hi
  exact d.v.isPrime.ne_top (top_le_iff.mp (hi.le.trans (Ideal.pow_le_self hn)))

private theorem frobenius_degree_nontrivial (d : Place g) : degree d (frobeniusAt d) ≠ 1 := by
  rw [degree_frobenius]
  let χ : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun n => (-1 : ℤˣ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun a b => zpow_add _ a.toAdd b.toAdd }
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Multiplicative ℤ) ℤˣ).symm χ
  intro h
  have he := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn
    (Multiplicative ℤ) ℤˣ χ (Multiplicative.ofAdd (1 : ℤ))
  have hf : f (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
      (Multiplicative.ofAdd (1 : ℤ))) = (-1 : ℤˣ) := he.trans (zpow_one _)
  rw [h, map_one] at hf
  exact (by decide : (-1 : ℤˣ) ≠ 1) hf.symm

private theorem global_loop_for_geometric (e : Pinned p) (w : Reduction D) (τ : Aut p.pc.fiber) :
    ∃ γ : Aut (globalFiber M Ω), reverseMap Ω e γ = ab (e.overC τ) ∧
      comparison w p (p.fromη (p.fromC τ)) = vCoordinates M Ω D (quotient M Ω D γ) := by
  obtain ⟨z, hz⟩ := lambdaV_surjective D.v (thetaC p τ)
  let γ := (globalIso Ω M).symm (1, z)
  have hc : globalCoordinates M Ω γ = (1, z) := by
    rw [← globalIso_apply]
    exact (globalIso Ω M).apply_symm_apply (1, z)
  have hv : vCoordinates M Ω D (quotient M Ω D γ) = (1, thetaC p τ) := by
    have hval := (vCoordinates_apply M Ω D γ).trans
      (congrArg (fun t => (t.1, ScalarGlobalCFT.lambdaV F D.v t.2)) hc)
    exact hval.trans (congrArg (fun s => (1, s)) hz)
  have ht := thetaAb_apply e.toCoordinates τ
  refine ⟨γ, ?_, ?_⟩
  · rw [reverseMap_apply, show (globalCoordinates M Ω γ).2 = z from congrArg Prod.snd hc,
      hz, ← ht, ContinuousMulEquiv.symm_apply_apply]
  · rw [geometric_comparison w e.toCoordinates, ht, hv]

end

/-- Paper: Complete IV.1.7, pp. 394–397. A joint instance over ℚ at 2,
including a second odd prime, compatible paths, both comparisons and
a nontrivial full pullback on a geometric loop. No nontriviality is
required of the everywhere unramified group of ℚ. -/
theorem jointComparison :
    let L := AlgebraicClosure (HorizontalField (AlgebraicClosure ℚ))
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀)
      (d : Place g₀) (d' : Place g₀) (a : ClosureData d) (q : Points M₀ a)
      (e : Pinned q) (w : Reduction d)
      (T : ClassifyingPullback (D := d) M₀ (valuationMap d (qScalar d)))
      (τ : Aut q.pc.fiber) (γ : Aut (globalFiber M₀ L)),
      d.q = 2 ∧ d.w.p = 2 ∧ d'.w.p ≠ 2 ∧ d'.v ≠ d.v ∧
      xi c₀ d ≠ 1 ∧ degree d (frobeniusAt d) ≠ 1 ∧
      thetaC q τ ≠ 1 ∧ e.overC τ ≠ 1 ∧ reverseMap L e γ = ab (e.overC τ) ∧
      reverseMap L e γ ≠ 1 ∧
      comparison w q (q.fromη (q.fromC τ)) = vCoordinates M₀ L d (quotient M₀ L d γ) ∧
      fullMap L w (valuationMap d (qScalar d)) q (q.fromη (q.fromC τ)) ≠ 1 ∧
      Nonempty (globalFiber M₀ L ≅ fullPullback (valuationMap d (qScalar d)) T ⋙ q.integralFiber) ∧
      ∃ φ : ∀ v : HeightOneSpectrum (𝓞 ℚ), Aut (globalFiber M₀ L) →ₜ*
          Field.absoluteGaloisGroupAbelianization (v.adicCompletion ℚ),
        (∀ v, AtPlace L M₀ v (φ v)) ∧ φ d.v γ ≠ 1 := by
  classical
  intro L
  obtain ⟨g₀, c₀, M₀, d, a, q, _, _, _, _, _, hp, hq, _⟩ := jointLocalCompletion
  have hnorm : (Ideal.span {((3 : ℕ) : 𝓞 ℚ)}).absNorm = 3 := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  obtain ⟨d', _, h3, _⟩ := place_of_norm_three g₀ _ hnorm
  obtain ⟨e⟩ := pinned_nonempty q
  obtain ⟨w⟩ := reduction_nonempty d
  let α := valuationMap d (qScalar d)
  obtain ⟨T⟩ := classifying_nonempty (α := α) M₀
  obtain ⟨_, τ, _, _, hgen, _, hgen_ne⟩ := fullMap_examples L w q
  let y := q.fromη (q.fromC τ)
  have hfull : fullMap L w α q y ≠ 1 := by
    intro he
    apply hgen_ne
    exact hgen.symm.trans (congrArg Prod.snd
      ((congrArg (globalCoordinates M₀ L) he).trans (map_one _)))
  have hθ : thetaC q τ ≠ 1 := by
    intro he
    apply hfull
    apply (globalIso L M₀).injective
    dsimp only [y]
    rw [globalIso_apply, fullMap_geometric, he, map_one, map_one]
    rfl
  have hab : ab (e.overC τ) ≠ 1 := by
    intro he
    apply hθ
    rw [← thetaAb_apply e.toCoordinates, he, map_one]
  have heC : e.overC τ ≠ 1 := fun he => hab (he ▸ (QuotientGroup.mk' _).map_one)
  obtain ⟨γ, hγ, hcomp⟩ := global_loop_for_geometric L e w τ
  have hrev : reverseMap L e γ ≠ 1 := hγ.trans_ne hab
  have hd' : d'.v ≠ d.v := by
    intro he
    have hdiff := congrArg residueChar he
    rw [← d'.q_spec.2.2, ← d.q_spec.2.2, h3, hp] at hdiff
    exact (by decide : (3 : ℕ) ≠ 2) hdiff
  obtain ⟨path, -⟩ := fullMap_pullback L w α q T
  refine ⟨g₀, c₀, M₀, d, d', a, q, e, w, T, τ, γ, hq, hp, h3.trans_ne (by decide), hd',
    xi_nontrivial c₀ d, frobenius_degree_nontrivial d, hθ, heC, hγ, hrev, hcomp, hfull, ⟨path⟩, ?_⟩
  choose φ hφ using atPlace_exists L M₀
  refine ⟨Function.update φ d.v (reverseMap L e), ?_, ?_⟩
  · intro v
    by_cases hne : v = d.v
    · subst v
      rw [Function.update_self]
      exact ⟨d, a, q, e, rfl, rfl⟩
    · rw [Function.update_of_ne hne]
      exact hφ v
  · rwa [Function.update_self]

end Witnesses

end Masullo.PartIV.Chapter1.LocalGlobalComparison
