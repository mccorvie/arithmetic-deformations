module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Masullo.PartIV.Chapter2.CoverDescentObstruction_Imports

/-! Complete (2026-12-13), §IV.2.6, pp. 431–432, lines 38018–38134.
Here q = X = 1 + h in ℤ[q]. The formal group with q = 1 − h uses the opposite
parameter (E-056). The signs in Hab.a and including [1] = 1 leave the ideals unchanged. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas
open Masullo.ADII Masullo.ADII.Hab Polynomial
open scoped TensorProduct

section Deck
variable {S A G : Type*} [CommRing S] [CommRing A] [Algebra S A] [Group G]
  (pull : Gᵐᵒᵖ →* (A ≃ₐ[S] A)) (M : Type*) [AddCommGroup M] [Module S M]
open MulOpposite
/-- Paper: Complete IV.2.6.1, p. 431. Deck pullbacks fix S. This also applies to the
system of UniversalCoversIntegral pulled back to Y, with no connectedness assumption. -/
@[expose] def deckAction : G →* Module.End S (M ⊗[S] A) where
  toFun g := (pull (op g⁻¹)).toLinearMap.lTensor M
  map_one' := by ext; simp
  map_mul' g k := by ext; simp [AlgEquiv.mul_apply]
variable {M}
/-- Paper: Complete IV.2.6.1, p. 431. The left action uses inverse pullback. -/
theorem deckAction_tmul (g : G) (m : M) (b : A) :
    deckAction pull M g (m ⊗ₜ[S] b) = m ⊗ₜ[S] pull (op g⁻¹) b := rfl

/-- Paper: Complete IV.2.6.1, p. 431. Semilinearity for multiplication on the right factor. -/
theorem deckAction_semilinear (g : G) (a : A) (x : M ⊗[S] A) :
    deckAction pull M g ((LinearMap.mul S A a).lTensor M x) =
      (LinearMap.mul S A (pull (op g⁻¹) a)).lTensor M (deckAction pull M g x) := by
  induction x using TensorProduct.inductionOn <;> simp_all only [map_add,
    LinearMap.lTensor_tmul, LinearMap.mul_apply', deckAction_tmul, map_mul]

/-- Paper: Complete IV.2.6.1, p. 431. Naturality for all S-linear maps, including
each differential of a complex and each component of a chain map. -/
theorem deckAction_natural {N : Type*} [AddCommGroup N] [Module S N]
    (g : G) (f : M →ₗ[S] N) (x : M ⊗[S] A) :
    deckAction pull N g (f.rTensor A x) = f.rTensor A (deckAction pull M g x) := by
  induction x using TensorProduct.inductionOn <;> simp_all only [map_add,
    LinearMap.rTensor_tmul, deckAction_tmul]
end Deck

/-- Paper: Complete IV.2.6.1, p. 431. Scalars move h to [a]₍G₎(h), so one needs
multiplicatively compatible pullback isomorphisms. Invariance under 2 kills
nonzero weights in the logarithmic coordinate z (cf. UniversalCovers.nonzero_weight for families). -/
theorem scalar_weight_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    {j : ℤ} (hj : j ≠ 0) (c : V) (hc : (2 : ℚ) ^ j • c = c) : c = 0 := by
  by_contra hn
  exact hj (zpow_right_injective₀ (by decide : (0 : ℚ) < 2) (by decide)
    (smul_left_injective ℚ hn (hc.trans (by simp))))
local notation "Zq" => Polynomial ℤ
/-- Paper: Complete IV.2.6.2, p. 431. Multiplication closes the substituted denominators. -/
theorem division_mul (m n : ℕ) : qInt (m*n) = qInt m * (qInt n).comp (X ^ m) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ))
  rw [map_one, ← mul_assoc, qInt_eq_sum, qInt_eq_sum, qInt_eq_sum,
    mul_geom_sum, mul_geom_sum, sum_comp, pow_mul]
  simp only [pow_comp, X_comp, mul_geom_sum]

/-- Paper: Complete IV.2.6.2, p. 431. The proposed image of the p-th unit is Φ_{p²}. -/
theorem division_substitution {p : ℕ} (hp : p.Prime) :
    (qInt p).comp (X ^ p) = cyclotomic (p^2) ℤ := by
  rw [cyclotomic_prime_pow_eq_geom_sum (n := 1) hp, pow_one, qInt_eq_sum, sum_comp]
  simp only [pow_comp, X_comp]

section Division
variable {R B : Type*} [CommRing R] [CommRing B]
/-- Paper: Complete IV.2.6.2, p. 431. Denominators for a specified set of indices,
in either the polynomial ring or its completion. -/
@[expose] def divisionFactors (P : ℕ → Prop) (i : Zq →+* R) : Submonoid R :=
  Submonoid.closure {x | ∃ n, P n ∧ i (qInt n) = x}

private theorem invertFactors {P : ℕ → Prop} {i : Zq →+* R} (f : R →+* B)
    (hf : ∀ n, P n → IsUnit (f (i (qInt n)))) :
    ∀ y : divisionFactors P i, IsUnit (f y) := by
  have hle : divisionFactors P i ≤ (IsUnit.submonoid B).comap f :=
    Submonoid.closure_le.mpr (by rintro _ ⟨n, hn, rfl⟩; exact hf n hn)
  exact fun y => hle y.2

private theorem factor_unit {P : ℕ → Prop} (i : Zq →+* R) {n : ℕ} (hn : P n) :
    IsUnit (algebraMap R (Localization (divisionFactors P i)) (i (qInt n))) :=
  IsLocalization.map_units _ (M := divisionFactors P i)
    ⟨_, Submonoid.subset_closure ⟨n, hn, rfl⟩⟩
local notation "Loc" P:max => Localization (divisionFactors P (RingHom.id Zq))
/-- Paper: Complete IV.2.6.2, p. 431. The tower after first inverting division factors. -/
@[expose] def habiroDivisionTower (P : ℕ → Prop) : System (Loc P) where
  level s := (habiroSystem.level s).map (algebraMap Zq (Loc P))
  anti := fun _ _ hle => Ideal.map_mono (habiroSystem.anti hle)

private theorem atRoot {L : Type*} [Field L] (T : System R) (f : R →+* L) (i : Zq →+* R)
    {s : ℕ} (hs : 0 < s) (hT : T.level s = Ideal.span {i (a s)})
    (hr : (f (i X)) ^ s = 1) : ∃ e : T.limit →+* L, ∀ x, e (T.of x) = f x := by
  have hle : T.level s ≤ RingHom.ker f := by
    rw [hT, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, a, map_prod, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.sub_lt hs (by decide : 0 < 1)))
    simp [Nat.sub_add_cancel hs, hr]
  exact ⟨(Ideal.Quotient.lift _ f (fun _ hx => hle hx)).comp
    ((Pi.evalRingHom _ s).comp T.limit.subtype), fun _ => rfl⟩

private theorem failsAtRoot {L : Type*} [Field L] (i : Zq →+* R) (e : R →+* L)
    {p : ℕ} (hp : p.Prime) (hz : IsPrimitiveRoot (e (i X)) (p^2))
    (hu : IsUnit (i (qInt p))) : ¬ ∃ F : R →+* R, F (i X) = i X ^ p := by
  rintro ⟨F, hF⟩; apply (hu.map (e.comp F)).ne_zero
  have hroot := hz.pow_of_dvd hp.ne_zero (dvd_pow_self p (by decide : 2 ≠ 0))
  rw [sq, Nat.mul_div_cancel_left _ hp.pos] at hroot
  simpa only [RingHom.comp_apply, qInt_eq_sum, map_sum, map_pow, hF] using
    hroot.geom_sum_eq_zero hp.one_lt
local notation "Before" => habiroDivisionTower Nat.Prime
local notation "After" => Localization (divisionFactors Nat.Prime ofS)
/-- Paper: Complete IV.2.6.2, p. 431. Evaluation at ζ of order p² survives both
orders of inversion and completion. Neither ring admits the p-th substitution. -/
theorem prime_inversion_obstruction (p : ℕ) [hp : Fact p.Prime] :
    let i := (Before).of.comp (algebraMap Zq (Loc Nat.Prime))
    let j := (algebraMap Habiro After).comp ofS
    (∃ e : (Before).limit →+* CyclotomicField (p^2) ℚ, IsPrimitiveRoot (e (i X)) (p^2)) ∧
    (∃ e : After →+* CyclotomicField (p^2) ℚ, IsPrimitiveRoot (e (j X)) (p^2)) ∧
    (¬ ∃ F : (Before).limit →+* (Before).limit, F (i X) = i X ^ p) ∧
    (¬ ∃ F : After →+* After, F (j X) = j X ^ p) := by
  intro i j
  let L := CyclotomicField (p^2) ℚ
  have : NeZero (↑(p^2 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  have : IsCyclotomicExtension {p^2} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  let z := IsCyclotomicExtension.zeta (p^2) ℚ L
  have hz : IsPrimitiveRoot z (p^2) := IsCyclotomicExtension.zeta_spec _ ℚ L
  let f := eval₂RingHom (Int.castRingHom L) z
  have fx : f X = z := by simp [f]
  have hu (n : ℕ) (hn : n.Prime) : IsUnit (f (qInt n)) := by
    simp only [isUnit_iff_ne_zero, qInt_eq_sum, map_sum, map_pow, fx]
    intro he
    have eq := geom_sum_mul z n; rw [he, zero_mul, eq_comm, sub_eq_zero] at eq
    rcases (Nat.dvd_prime hn).mp (hz.dvd_of_pow_eq_one _ eq) with h|h
    · exact hp.out.not_dvd_one (h ▸ dvd_pow_self p (by decide : 2 ≠ 0))
    · exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (h.symm ▸ hn : (p^2).Prime)
  let l := algebraMap Zq (Loc Nat.Prime)
  let b : Loc Nat.Prime →+* L := IsLocalization.lift
    (invertFactors (P := Nat.Prime) (i := RingHom.id _) f hu)
  have hb (x) : b (l x) = f x := IsLocalization.lift_eq _ _
  obtain ⟨u,hu'⟩ := atRoot Before b l (pow_pos hp.out.pos 2)
    (by change Ideal.map l (Ideal.span {_}) = _; rw [Ideal.map_span, Set.image_singleton])
    (by rw [hb, fx, hz.pow_eq_one])
  obtain ⟨v,hv⟩ := atRoot habiroSystem f (RingHom.id _) (pow_pos hp.out.pos 2)
    rfl (by rw [RingHom.id_apply, fx, hz.pow_eq_one])
  let w : After →+* L := IsLocalization.lift
    (invertFactors (P := Nat.Prime) (i := ofS) v fun n hn => (hv _).symm ▸ hu n hn)
  have h₁ : IsPrimitiveRoot (u (i X)) (p^2) :=
    ((hu' (l X)).trans ((hb X).trans fx)).symm ▸ hz
  have hw (x) : w (j x) = v (ofS x) := IsLocalization.lift_eq _ _
  have h₂ : IsPrimitiveRoot (w (j X)) (p^2) := ((hw X).trans ((hv X).trans fx)).symm ▸ hz
  exact ⟨⟨u,h₁⟩, ⟨w,h₂⟩, failsAtRoot i u hp.out h₁
    ((factor_unit (P := Nat.Prime) (RingHom.id _) hp.out).map (Before).of),
    failsAtRoot j w hp.out h₂ (factor_unit (P := Nat.Prime) ofS hp.out)⟩
local notation "D" => divisionFactors (0 < ·) (RingHom.id Zq)
local notation "U" => Localization D
local notation "ι" => algebraMap Zq U
local notation "PS" => PowerSeries ℚ
/-- Paper: Complete IV.2.6.2, p. 431. The localized defining ideals are exactly (h)^s. -/
theorem habiroDivisionTower_level (s : ℕ) :
    (habiroDivisionTower (0 < ·)).level s = Ideal.span {ι h} ^ s := by
  have hd : IsUnit (ι (d s)) := by
    rw [d_eq_prod, map_prod, IsUnit.prod_iff]
    exact fun k _ => factor_unit (P := (0 < ·)) _ (Nat.succ_pos k)
  change Ideal.map ι (Ideal.span {a s}) = _
  rw [Ideal.map_span, Set.image_singleton, a_eq, map_mul, Ideal.span_singleton_mul_right_unit hd,
    map_pow, map_neg, ← Ideal.span_singleton_pow, Ideal.span_singleton_neg]

private theorem seriesComparison (x : R) (f : R →+* PS) (hx : f x = PowerSeries.X)
    (hs : Function.Surjective (PowerSeries.constantCoeff.comp f))
    (hd : ∀ r, PowerSeries.constantCoeff (f r) = 0 → x ∣ r) :
    Nonempty (AdicCompletion (Ideal.span {x}) R ≃+* PS) ∧
    ∀ s : ℕ, Nonempty ((R ⧸ Ideal.span {x} ^ s) ≃+* PS ⧸ Ideal.span {(PowerSeries.X : PS)} ^ s) := by
  have sur (y : PS) : ∃ r, f x ∣ y - f r := by
    obtain ⟨r, hr⟩ := hs (PowerSeries.constantCoeff y)
    exact ⟨r, by rw [hx, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]; exact hr.symm⟩
  have div (n : ℕ) (r : R) (h : f x ^ n ∣ f r) : x ^ n ∣ r := by
    induction n generalizing r with
    | zero => simp
    | succ n ih =>
      have h₁ := (dvd_pow_self (f x) (Nat.succ_ne_zero n)).trans h
      rw [hx, PowerSeries.X_dvd_iff] at h₁
      obtain ⟨b,rfl⟩ := hd r h₁
      rw [map_mul, pow_succ'] at h; rw [pow_succ']
      exact mul_dvd_mul_left _ (ih _ ((mul_dvd_mul_iff_left
        (hx.trans_ne PowerSeries.X_ne_zero)).mp h))
  let _ := f.toAlgebra
  have e := (AdicCompletion.mapEquivOfSpanSingleton (Algebra.ofId R PS)
    (ξ := x) rfl sur div).toRingEquiv
  change _ ≃+* AdicCompletion (Ideal.span {f x}) PS at e
  rw [hx] at e
  refine ⟨⟨e.trans (AdicCompletion.ofAlgEquiv _).symm.toRingEquiv⟩, fun s => ?_⟩
  rw [← hx]; exact ⟨RingEquiv.ofBijective _ (Ideal.quotientMap_pow_bijective f rfl sur s (div s))⟩

/-- Paper: Complete IV.2.6.2, p. 431. After the ideal identification above, completing
the localization gives rational Taylor series, with the indicated polynomial quotients. -/
theorem division_before_completion :
    Nonempty (AdicCompletion (Ideal.span {ι h}) U ≃+* PS) ∧
    ∀ s : ℕ, Nonempty ((U ⧸ (habiroDivisionTower (0 < ·)).level s) ≃+*
      ℚ[X] ⧸ Ideal.span {(X : ℚ[X])} ^ s) := by
  let f := eval₂RingHom (Int.castRingHom PS) (PowerSeries.X + 1)
  have fx : f X = PowerSeries.X + 1 := by simp [f]
  have fc (n : ℕ) : PowerSeries.constantCoeff (f (qInt n)) = n := by simp [qInt_eq_sum, fx]
  let t : U →+* PS := IsLocalization.lift (invertFactors (P := (0 < ·)) (i := RingHom.id _)
    f fun n hn => PowerSeries.isUnit_iff_constantCoeff.mpr ((fc n).symm ▸
      (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0).isUnit))
  have ht (r) : t (ι r) = f r := IsLocalization.lift_eq _ _
  have sur : Function.Surjective (PowerSeries.constantCoeff.comp t) := by
    intro q
    let y : D := ⟨qInt q.den, Submonoid.subset_closure ⟨_, q.den_pos, rfl⟩⟩
    refine ⟨IsLocalization.mk' U (q.num : Zq) y, ?_⟩
    have he := congrArg (PowerSeries.constantCoeff.comp t) (IsLocalization.mk'_spec U (↑q.num) y)
    rw [map_mul, map_intCast, map_intCast, RingHom.comp_apply _ _ (ι y), ht, fc] at he
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz) (he.trans q.mul_den_eq_num.symm)
  have hd (r : U) (hr : PowerSeries.constantCoeff (t r) = 0) : ι h ∣ r := by
    obtain ⟨⟨b,y⟩, hy⟩ := IsLocalization.surj D r
    rw [← (IsLocalization.map_units U y).dvd_mul_right, hy]; apply _root_.map_dvd
    have eq : PowerSeries.constantCoeff.comp f = (Int.castRingHom ℚ).comp (evalRingHom 1) :=
      Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [fx])
    have he := RingHom.congr_fun eq b
    rw [RingHom.comp_apply, ← ht, ← hy, map_mul, map_mul, hr, zero_mul] at he
    rw [Masullo.ADII.h, ← map_one C, dvd_iff_isRoot, IsRoot.def]
    exact Int.cast_injective (α := ℚ) (he.symm.trans (Int.cast_zero.symm))
  obtain ⟨e,g⟩ := seriesComparison (ι h) t (by rw [ht, Masullo.ADII.h, map_sub, fx,
    map_one, add_sub_cancel_right]) sur hd
  refine ⟨e, fun s => ?_⟩; rw [habiroDivisionTower_level]
  have a := seriesComparison X (coeToPowerSeries.ringHom (R := ℚ)) coe_X
    (fun c => ⟨C c, by change PowerSeries.constantCoeff (↑(C c) : PS) = c; simp⟩)
    (fun r hr => X_dvd_iff.mpr (by exact hr))
  exact ⟨(g s).some.trans (a.2 s).some.symm⟩

/-- Paper: Complete IV.2.6.2, p. 431. Completing first still allows Taylor reduction
into Laurent series in every prime characteristic. -/
theorem division_after_completion (p : ℕ) [Fact p.Prime] :
    Nonempty (Localization (divisionFactors (0 < ·) ofS) →+* LaurentSeries (ZMod p)) := by
  obtain ⟨e, he⟩ : ∃ e : AdicCompletion (Ideal.span (Set.singleton h)) Zq ≃+* PowerSeries ℤ,
    e (algebraMap Zq _ h) = PowerSeries.X := Masullo.ADI.completion_base
  let t := ((PowerSeries.map (Int.castRingHom (ZMod p))).comp e.toRingHom).comp Hab.taylor
  have hx : t (ofS X) = PowerSeries.X + 1 := by
    rw [show (X : Zq) = h + 1 by simp [h], map_add, map_one, map_add, map_one]
    change PowerSeries.map (Int.castRingHom (ZMod p)) (e (Hab.taylor (algebraMap Zq _ h))) + 1 = _
    rw [taylor_algebraMap, he, PowerSeries.map_X]
  refine ⟨IsLocalization.lift (invertFactors (i := ofS) (P := (0 < ·))
    ((HahnSeries.ofPowerSeries ℤ _).comp t) fun n hn => ?_)⟩
  rw [isUnit_iff_ne_zero, RingHom.comp_apply, map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective]
  let g := taylorEquiv (1 : ZMod p)
  have hg : g X = X + 1 := by rw [show g X = Polynomial.taylor 1 X from rfl, taylor_X, map_one]
  have hnz := (map_ne_zero_iff _ g.injective).mpr (monic_geom_sum_X (R := ZMod p) hn.ne').ne_zero
  simpa only [map_sum, map_pow, hg, qInt_eq_sum, hx, coe_X, coe_one, coe_add,
    coeToPowerSeries.ringHom_apply] using
    (map_ne_zero_iff coeToPowerSeries.ringHom (Polynomial.coe_injective _)).mpr hnz

/-- Paper: Complete IV.2.6.2, p. 431. In rational Taylor series p is a unit. -/
theorem no_rational_reduction (p : ℕ) [Fact p.Prime] : IsEmpty (PS →+* LaurentSeries (ZMod p)) := by
  refine ⟨fun f => ?_⟩
  have hu := ((Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℚ) ≠ 0).isUnit.map
    (f.comp PowerSeries.C)).ne_zero
  rw [map_natCast, ← map_natCast (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p)),
    CharP.cast_eq_zero, map_zero] at hu; exact hu rfl

/-- Paper: Complete IV.2.6.2, p. 431. In z = log(1+h) the rational scalars
act by z ↦ az with the de Rham factor fixed, a multiplicative example of deckAction. -/
theorem rational_scaling {V : Type*} [AddCommGroup V] [Module ℚ V] :
    ∃ ρ : ℚˣᵐᵒᵖ →* (PS ≃ₐ[ℚ] PS), ∀ (a : ℚˣ) (m : V) (f : PS),
      deckAction ρ V a (m ⊗ₜ[ℚ] f) = m ⊗ₜ[ℚ] PowerSeries.rescale (a : ℚ) f := by
  let r (a : ℚˣ) : PS →ₐ[ℚ] PS := (PowerSeries.rescale a.val).toRatAlgHom
  have inv (a : ℚˣ) : (r a).comp (r a⁻¹) = AlgHom.id ℚ PS := by
    apply AlgHom.ext; intro x; simp [r, PowerSeries.rescale_rescale]
  let s (a : ℚˣ) := AlgEquiv.ofAlgHom _ _ (inv a) (by simpa using inv a⁻¹)
  refine ⟨⟨⟨fun a => s a.unop⁻¹, ?_⟩, ?_⟩, fun a m f => ?_⟩
  · apply AlgEquiv.ext; intro x; simp [s, r]
  · intro a b; apply AlgEquiv.ext; intro x
    simp [s, r, PowerSeries.rescale_rescale, mul_comm]
  · rw [deckAction_tmul]; change _ ⊗ₜ[ℚ] s (a⁻¹)⁻¹ f = _; rw [inv_inv]; rfl
end Division

section Five
local instance primeFiveCover : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "Z₅" => ℤ_[5]
local notation "Q₅" => ℚ_[5]
local notation "cube" R:max => X ^ 3 - C (2 : R)
local notation "K₃" => AdjoinRoot (cube ℚ)
local notation "quad" a:max => X ^ 2 + C a * X + C (a ^ 2)
/-- Paper: Complete IV.2.6.2.1 (sht:five), p. 432. The finite étale coordinate
algebra of the example, with discriminant a unit after inverting 6. -/
theorem cubic_etale : let B := Localization.Away (6 : ℤ)
    (cube B).discr = -108 ∧ Module.Finite B (AdjoinRoot (cube B)) ∧
      Algebra.Etale B (AdjoinRoot (cube B)) := by
  intro B
  have hm : (cube B).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (cube B).discr = -108 := by rw [discr_X_pow_sub_C]; norm_num
  refine ⟨hd, (AdjoinRoot.powerBasis' hm).finite, hm.etale_adjoinRoot_iff.mpr
    (hm.isUnit_discr_iff.mp ?_)⟩
  rw [hd, ← show algebraMap ℤ B (-108) = -108 by norm_num]
  exact (IsLocalization.Away.algebraMap_isUnit_iff (6 : ℤ)).mpr ⟨3, by decide⟩

/-- Paper: Complete IV.2.6.2.1, p. 432. The rational cubic is a field (reduce at 7). -/
theorem cubic_field : IsField K₃ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm : (cube ℤ).Monic := monic_X_pow_sub_C _ (by decide)
  apply AdjoinRoot.isField_iff_irreducible.mpr
  suffices Irreducible (cube ℤ) by
    have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp this
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat] at h
  apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7))
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_pow_sub_C]; decide)
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]; decide

/-- Paper: Complete IV.2.6.2.1, p. 432. Factorization modulo 5, irreducibility of
X² + 3X + 4, and fifth power on its generator (the conjugate root). -/
theorem cubic_mod_five : let g := X ^ 2 + C (3 : ZMod 5) * X + C 4
    cube (ZMod 5) = (X - 3) * g ∧ Irreducible g ∧ g ∣ X ^ 5 - (-3 - X) := by
  intro g
  have hd : g.natDegree = 2 := by
    simpa only [map_one, one_mul] using natDegree_quadratic (b := 3) (c := 4)
      (one_ne_zero : (1 : ZMod 5) ≠ 0)
  refine ⟨?_, irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_, ?_⟩
  · dsimp [g]; rw [map_ofNat, map_ofNat, map_ofNat]; grind
  · simp only [g, IsRoot.def, eval_add, eval_pow, eval_mul, eval_C, eval_X]; decide
  · refine ⟨X^3 - 3*X^2 + 2, ?_⟩; dsimp [g]; rw [map_ofNat, map_ofNat]; grind

private theorem splitCubic (a : Q₅) (ha : a^3 = 2) :
    ∃ e : Q₅ ⊗[ℚ] K₃ ≃ₐ[Q₅] Q₅ × AdjoinRoot (quad a),
      e (1 ⊗ₜ[ℚ] AdjoinRoot.root (cube ℚ)) = (a, AdjoinRoot.root _) := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have hc : IsCoprime (Ideal.span {X - C a}) (Ideal.span {quad a}) := by
    rw [Ideal.isCoprime_span_singleton_iff, isCoprime_X_sub_C_iff_isUnit_eval]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, isUnit_iff_ne_zero]
    rw [show a^2 + a*a + a^2 = 3*a^2 by ring]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have h : Ideal.span {Polynomial.map (algebraMap ℚ Q₅) (cube ℚ)} =
      Ideal.span {X - C a} ⊓ Ideal.span {quad a} := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc, Ideal.span_singleton_mul_span_singleton]
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat, ← ha, map_pow, map_pow]
    congr 2; ring
  let e := Ideal.quotientInfEquivQuotientProd _ _ hc
  let crt : AdjoinRoot ((cube ℚ).map (algebraMap ℚ Q₅)) ≃ₐ[Q₅] Q₅ × AdjoinRoot (quad a) :=
    (Ideal.quotientEquivAlgOfEq Q₅ h).trans
      ((AlgEquiv.ofCommutes e (fun x => Prod.ext (Ideal.quotientInfEquivQuotientProd_fst _ _ hc _)
        (Ideal.quotientInfEquivQuotientProd_snd _ _ hc _))).trans
          ((quotientSpanXSubCAlgEquiv a).prodCongr AlgEquiv.refl))
  refine ⟨(AdjoinRoot.algebraTensorAlgEquiv Q₅ (cube ℚ)).trans crt,
    (congrArg crt (AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root Q₅ (cube ℚ))).trans ?_⟩
  exact Prod.ext (show eval a X = a from eval_X) rfl

private theorem quadMonic {R : Type*} [CommRing R] (a : R) : (quad a).Monic := by
  rw [add_assoc]; exact monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))

private theorem conjugateFive (a : Q₅) (ha : a^3 = 2) (hi : IsField (AdjoinRoot (quad a))) :
    let L := AdjoinRoot (quad a)
    ∃ σ : L ≃ₐ[Q₅] L, σ ≠ 1 ∧
      σ (AdjoinRoot.root _) = -algebraMap Q₅ L a - AdjoinRoot.root _ := by
  intro L; let x := AdjoinRoot.root (quad a)
  let u := algebraMap Q₅ L a
  have h : x^2 + u*x + u^2 = 0 := by
    have h : aeval x (quad a) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simpa only [map_add, map_pow, map_mul, aeval_X, aeval_C] using h
  let f : L →ₐ[Q₅] L := AdjoinRoot.liftAlgHom _ (Algebra.ofId Q₅ L) (-u-x) (by
    change eval₂ (algebraMap Q₅ L) _ _ = 0
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, map_pow]
    linear_combination h)
  have hf : f x = -u-x := AdjoinRoot.liftAlgHom_root ..
  have inv : f.comp f = AlgHom.id _ _ := AdjoinRoot.algHom_ext (by
    change f (f x) = x
    rw [hf, map_sub, map_neg, show f u = u from f.commutes a, hf]; ring)
  refine ⟨AlgEquiv.ofAlgHom f f inv inv, ?_, hf⟩
  intro he
  have eq : -u-x = x := hf.symm.trans (DFunLike.congr_fun he x)
  have hn : a ≠ 0 := by intro ha'; simp [ha'] at ha
  let _ : Field L := hi.toField
  have hn' : u ≠ 0 := (map_ne_zero_iff _ (algebraMap Q₅ L).injective).mpr hn
  apply (mul_ne_zero (by norm_num : (3 : L) ≠ 0) (pow_ne_zero 2 hn'))
  linear_combination 4*h + (u+2*x)*eq

/-- Paper: Complete IV.2.6.2.1, p. 432. Reduction modulo 5 of the 5-adic integral model. -/
def cubicRedFive : AdjoinRoot (cube Z₅) →+* AdjoinRoot (cube (ZMod 5)) :=
  AdjoinRoot.lift ((AdjoinRoot.of (cube (ZMod 5))).comp PadicInt.toZMod)
    (AdjoinRoot.root (cube (ZMod 5))) (by
      have h0 := AdjoinRoot.eval₂_root (cube (ZMod 5))
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, map_ofNat PadicInt.toZMod,
        h0, sub_self])

/-- Paper: Complete IV.2.6.2.1, p. 432. Canonical map from the 5-adic integral model to `ℚ₅ ⊗_ℚ K₃`. -/
def cubicIncFive : AdjoinRoot (cube Z₅) →+* Q₅ ⊗[ℚ] K₃ :=
  AdjoinRoot.lift ((Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap Z₅ Q₅))
    (1 ⊗ₜ[ℚ] AdjoinRoot.root (cube ℚ)) (by
      have h0 := AdjoinRoot.eval₂_root (cube ℚ)
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply, map_ofNat (algebraMap Z₅ Q₅),
        Algebra.TensorProduct.tmul_pow, one_pow, h0]
      change 1 ⊗ₜ[ℚ] algebraMap ℚ K₃ 2 - algebraMap ℚ Q₅ 2 ⊗ₜ[ℚ] (1 : K₃) = 0
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self])

local notation "A₅" => AdjoinRoot (cube Z₅)
local notation "x₅" => AdjoinRoot.root (cube Z₅)
local notation "Abar" => AdjoinRoot (cube (ZMod 5))

private theorem cubicRedFive_ker :
    RingHom.ker cubicRedFive =
      Ideal.map (algebraMap Z₅ A₅) (IsLocalRing.maximalIdeal Z₅) := by
  have aux (q : (ZMod 5)[X]) (h : q = (cube Z₅).map PadicInt.toZMod) :
      RingHom.ker (AdjoinRoot.map PadicInt.toZMod (cube Z₅) q (dvd_of_eq h)) =
        Ideal.map (AdjoinRoot.of (cube Z₅)) (RingHom.ker PadicInt.toZMod) := by
    subst q
    exact AdjoinRoot.ker_map_map_of_surjective (ZMod.ringHom_surjective _) _
  rw [← PadicInt.ker_toZMod, AdjoinRoot.algebraMap_eq]
  exact aux (cube (ZMod 5)) (by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat PadicInt.toZMod])

-- Formal unramifiedness gives uniqueness modulo every power of the reduction kernel.
-- The Krull intersection theorem applies over ℤ₅ since the integral model is finite.
private theorem cubicFive_ext (ψ φ : A₅ →ₐ[Z₅] A₅)
    (h : ∀ y, cubicRedFive (ψ y) = cubicRedFive (φ y)) : ψ = φ := by
  have hm : (cube Z₅).Monic := monic_X_pow_sub_C _ (by decide)
  have : Module.Finite Z₅ A₅ := hm.finite_adjoinRoot
  have : Algebra.Etale Z₅ A₅ := hm.etale_adjoinRoot_iff.mpr
    (separable_X_pow_sub_C_unit (PadicInt.isUnit_two (p := 5) (by decide)).unit
      (PadicInt.isUnit_natCast_of_coprime (n := 3) (by decide)))
  apply Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker cubicRedFive)
  · rw [cubicRedFive_ker]
    apply eq_bot_iff.mpr
    intro z hz
    have hs := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A₅)
      (IsLocalRing.maximalIdeal Z₅) Ideal.IsPrime.ne_top'
    simp only [Ideal.smul_top_eq_map, Ideal.map_pow] at hs
    exact hs.le ((Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mp hz i)
  · intro y
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, h, sub_self]

private theorem cubicRootPow {R : Type*} [CommRing R] :
    AdjoinRoot.root (cube R) ^ 3 = 2 := by
  have h := AdjoinRoot.eval₂_root (cube R)
  rwa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, sub_eq_zero] at h

/-- Paper: Complete IV.2.6.2.1, p. 432. Both comparison maps send the integral
generator to the indicated root and distinguish zero from one. -/
theorem cubicFive_generators :
    cubicRedFive x₅ = AdjoinRoot.root (cube (ZMod 5)) ∧
    cubicIncFive x₅ = 1 ⊗ₜ[ℚ] AdjoinRoot.root (cube ℚ) ∧
    cubicRedFive 0 ≠ cubicRedFive 1 ∧ cubicIncFive 0 ≠ cubicIncFive 1 := by
  have : Nontrivial Abar := (AdjoinRoot.nontrivial_iff_of_monic
    (monic_X_pow_sub_C _ (by decide))).mpr (by rw [degree_X_pow_sub_C] <;> norm_num)
  let _ := cubic_field.toField
  refine ⟨AdjoinRoot.lift_root _, AdjoinRoot.lift_root _, ?_, ?_⟩ <;>
    rw [map_zero, map_one] <;> exact zero_ne_one

private theorem cubicFive_mod (φ : A₅ →ₐ[Z₅] A₅) (c : Z₅) (hc : PadicInt.toZMod c = 2)
    (hφ : φ x₅ = algebraMap Z₅ A₅ c * x₅ ^ 2) :
    ∀ y, cubicRedFive (φ y) = cubicRedFive y ^ 5 := by
  have : Nontrivial Abar := (AdjoinRoot.nontrivial_iff_of_monic
    (monic_X_pow_sub_C _ (by decide))).mpr (by rw [degree_X_pow_sub_C] <;> norm_num)
  have : CharP Abar 5 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 5) Abar) 5 (by decide)
  suffices cubicRedFive.comp φ.toRingHom = (frobenius Abar 5).comp cubicRedFive from
    fun y => DFunLike.congr_fun this y
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← AdjoinRoot.algebraMap_eq, AlgHom.commutes, frobenius_def]
    rw [AdjoinRoot.algebraMap_eq, cubicRedFive, AdjoinRoot.lift_of, RingHom.comp_apply,
      ← map_pow, ZMod.pow_card]
  · change cubicRedFive (φ x₅) = cubicRedFive x₅ ^ 5
    rw [hφ, map_mul, map_pow, AdjoinRoot.algebraMap_eq, cubicRedFive, AdjoinRoot.lift_of,
      AdjoinRoot.lift_root, RingHom.comp_apply, hc, map_ofNat (AdjoinRoot.of _),
      pow_add _ 3 2, cubicRootPow]

-- For a³ = 2 and c = a⁻¹, the substitution x ↦ cx² preserves x³ = 2.
private theorem cubicFive_lift (a c : Z₅) (ha : a ^ 3 = 2) (hc : c * a = 1) :
    ∃ φ : A₅ →ₐ[Z₅] A₅, φ x₅ = algebraMap Z₅ A₅ c * x₅ ^ 2 := by
  refine ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId Z₅ A₅) (algebraMap Z₅ A₅ c * x₅ ^ 2) ?_,
    AdjoinRoot.liftAlgHom_root ..⟩
  change eval₂ (algebraMap Z₅ A₅) _ _ = 0
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, mul_pow, ← pow_mul,
    Nat.mul_comm 2 3, pow_mul, cubicRootPow, ← map_ofNat (algebraMap Z₅ A₅) 2,
    ← map_pow, ← map_pow, ← map_mul]
  apply congrArg
  rw [sq (2 : Z₅), ← mul_assoc, ← ha, ← mul_pow, hc, one_pow, one_mul]

-- At the linear root, cx² = a. At the quadratic root β, cβ² = -a - β.
private theorem cubicFive_compat (a c : Z₅) (hc : c * a = 1)
    (φ : A₅ →ₐ[Z₅] A₅) (hφ : φ x₅ = algebraMap Z₅ A₅ c * x₅ ^ 2) :
    let b := algebraMap Z₅ Q₅ a
    let L := AdjoinRoot (quad b)
    ∀ (e : Q₅ ⊗[ℚ] K₃ ≃ₐ[Q₅] Q₅ × L) (σ : L ≃ₐ[Q₅] L),
      e (1 ⊗ₜ[ℚ] AdjoinRoot.root (cube ℚ)) = (b, AdjoinRoot.root _) →
      σ (AdjoinRoot.root _) = -algebraMap Q₅ L b - AdjoinRoot.root _ →
      ∀ y, e (cubicIncFive (φ y)) =
        (AlgEquiv.prodCongr (AlgEquiv.refl (A₁ := Q₅)) σ) (e (cubicIncFive y)) := by
  intro b L e σ he hσ
  let f := e.toRingHom.comp cubicIncFive
  let Φ := AlgEquiv.prodCongr (AlgEquiv.refl (A₁ := Q₅)) σ
  have hf (z : Z₅) : f (algebraMap Z₅ A₅ z) = algebraMap Q₅ (Q₅ × L) (algebraMap Z₅ Q₅ z) := by
    rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, cubicIncFive, AdjoinRoot.lift_of,
      RingHom.comp_apply]
    exact e.commutes _
  have hx : f x₅ = (b, AdjoinRoot.root _) := by
    rw [RingHom.comp_apply, cubicIncFive, AdjoinRoot.lift_root]
    exact he
  suffices f.comp φ.toRingHom = Φ.toRingHom.comp f from fun y => DFunLike.congr_fun this y
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change f (φ (algebraMap Z₅ A₅ z)) = Φ (f (algebraMap Z₅ A₅ z))
    rw [φ.commutes, hf, Φ.commutes]
  · change f (φ x₅) = Φ (f x₅)
    rw [hφ, map_mul f, map_pow f, hf, hx]
    let d := algebraMap Z₅ Q₅ c
    have hd : d * b = 1 := by rw [← map_mul, hc, map_one]
    apply Prod.ext
    · change d * b ^ 2 = b
      rw [sq, ← mul_assoc, hd, one_mul]
    · let x := AdjoinRoot.root (quad b)
      let u := algebraMap Q₅ L b
      let v := algebraMap Q₅ L d
      change v * x ^ 2 = σ x
      have hv : v * u = 1 := by rw [← map_mul, hd, map_one]
      have h : x^2 + u*x + u^2 = 0 := by
        have h : aeval x (quad b) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
        simpa only [map_add, map_pow, map_mul, aeval_X, aeval_C] using h
      rw [hσ]
      linear_combination v * h - (x + u) * hv

/-- Paper: Complete IV.2.6.2.1, p. 432. The lifted linear root, unramified quadratic
extension, and unique lift of the residue 5-th power Frobenius on `ℤ₅[x]/(x³ - 2)`,
which fixes `ℚ₅` and acts by `σ ≠ 1` on `L`. -/
theorem cubic_local_five :
    ∃ a : Z₅, a ^ 3 = 2 ∧ PadicInt.toZMod a = 3 ∧ Algebra.Etale Z₅ (AdjoinRoot (quad a)) ∧
    let b := algebraMap Z₅ Q₅ a
    let L := AdjoinRoot (quad b)
    IsField L ∧
    ∃ (e : Q₅ ⊗[ℚ] K₃ ≃ₐ[Q₅] Q₅ × L) (σ : L ≃ₐ[Q₅] L), σ ≠ 1 ∧
      σ (AdjoinRoot.root _) = -algebraMap Q₅ L b - AdjoinRoot.root _ ∧
      ∃ φ : AdjoinRoot (cube Z₅) →ₐ[Z₅] AdjoinRoot (cube Z₅),
        (∀ ψ : AdjoinRoot (cube Z₅) →ₐ[Z₅] AdjoinRoot (cube Z₅),
          (∀ y, cubicRedFive (ψ y) = (cubicRedFive y) ^ 5) ↔ ψ = φ) ∧
        (∀ y, e (cubicIncFive (φ y)) =
          (AlgEquiv.prodCongr (AlgEquiv.refl (A₁ := Q₅)) σ) (e (cubicIncFive y))) := by
  have hm : (cube Z₅).Monic := monic_X_pow_sub_C _ (by decide)
  obtain ⟨a, ha, h₃⟩ := HenselianLocalRing.is_henselian _ hm 3
    (by rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; simp [map_ofNat]; decide)
    (by simp; norm_num; exact_mod_cast PadicInt.isUnit_natCast_of_coprime (n := 3) (p := 5) (by decide))
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_ofNat, sub_eq_zero] at h₃
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
  have hb : (algebraMap Z₅ Q₅ a)^3 = 2 := by rw [← map_pow, ha, map_ofNat]
  suffices hf : IsField (AdjoinRoot (quad (algebraMap Z₅ Q₅ a))) by
    obtain ⟨e, he⟩ := splitCubic _ hb
    obtain ⟨σ, hσ, hroot⟩ := conjugateFive _ hb hf
    have hu : IsUnit a := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
      (ha.symm ▸ PadicInt.isUnit_two (p := 5) (by decide))
    obtain ⟨c, hc⟩ := hu.exists_left_inv
    have hc₂ : PadicInt.toZMod c = 2 := by
      apply mul_right_cancel₀ (by decide : (3 : ZMod 5) ≠ 0)
      have h := congrArg PadicInt.toZMod hc
      rw [map_mul, h₃, map_one] at h
      exact h.trans (by decide)
    obtain ⟨φ, hφ⟩ := cubicFive_lift a c ha hc
    have hmod := cubicFive_mod φ c hc₂ hφ
    refine ⟨a, ha, h₃, (quadMonic a).etale_adjoinRoot_iff.mpr ?_, hf, e, σ, hσ, hroot,
      φ, fun ψ => ⟨fun hψ => cubicFive_ext ψ φ fun y => (hψ y).trans (hmod y).symm,
        fun h => h.symm ▸ hmod⟩, cubicFive_compat a c hc φ hφ e σ he hroot⟩
    have hs := separable_X_pow_sub_C_unit (PadicInt.isUnit_two (p := 5) (by decide)).unit
      (PadicInt.isUnit_natCast_of_coprime (n := 3) (by decide))
    apply hs.of_dvd; refine ⟨X - C a, ?_⟩
    change X^3 - C (2 : Z₅) = _; rw [← ha, map_pow, map_pow]; ring
  · have hi := (quadMonic a).irreducible_of_irreducible_map PadicInt.toZMod (f := quad a)
      (by rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        map_X, map_C, map_C, map_pow, h₃, show (3 : ZMod 5)^2 = 4 by decide]; exact cubic_mod_five.2.1)
    have hq := ((quadMonic a).irreducible_iff_irreducible_map_fraction_map (K := Q₅)).mp hi
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      map_X, map_C, map_C, map_pow] at hq
    exact AdjoinRoot.isField_iff_irreducible.mpr hq

/-- Paper: Complete IV.2.6.2.1, p. 432. The first projection stays injective on series. -/
theorem five_laurent_injective (i : K₃ →+* Q₅) :
    Function.Injective (fun f : LaurentSeries K₃ => f.map i) := by
  have hi : Function.Injective i := by let _ := cubic_field.toField; exact i.injective
  intro f g h; ext n; exact hi (congrArg (fun z => z.coeff n) h)
variable {L : Type*} [CommRing L] [Algebra Q₅ L]
  (e : Q₅ ⊗[ℚ] K₃ ≃ₐ[Q₅] Q₅ × L) (σ : L ≃ₐ[Q₅] L)
local notation "Φ" => AlgEquiv.prodCongr (AlgEquiv.refl (A₁ := Q₅)) σ
local notation "j" x:max => e (1 ⊗ₜ[ℚ] x)
/-- Paper: Complete IV.2.6.2.1, p. 432. No function on constants realizes the
prescribed action. In particular a comparison over ℤ_(5) cannot induce one. -/
theorem five_constants (hσ : σ ≠ 1) (T : K₃ → K₃) : ¬ ∀ x, j (T x) = Φ (j x) := by
  intro h
  let i := (RingHom.fst Q₅ L).comp (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
  have hi : Function.Injective i := by let _ := cubic_field.toField; exact i.injective
  have ht (x) : T x = x := by have hh := congrArg Prod.fst (h x); exact hi hh
  have fix (z) : e z = Φ (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg (fun y => j y) (ht x)).symm.trans (h x))
    | add _ _ h₁ h₂ => rw [map_add, map_add, ← h₁, ← h₂]
  apply hσ; ext y
  exact congrArg Prod.snd ((congrArg Φ (e.apply_symm_apply (0,y))).symm.trans
    ((fix _).symm.trans (e.apply_symm_apply _)))

/-- Paper: Complete IV.2.6.2.1, p. 431. Rational linear extension cannot be Frobenius. -/
theorem five_linear (hσ : σ ≠ 1) (T : K₃ →ₗ[ℚ] K₃) :
    ¬ ∀ z, e (T.baseChange Q₅ z) = Φ (e z) :=
  fun h => five_constants e σ hσ T fun x => by simpa using h (1 ⊗ₜ[ℚ] x)

/-- Paper: Complete IV.2.6.2.1, p. 432. Already the necessary equality on the
degree-zero coefficient of each constant fails, even without semilinearity. -/
theorem five_series (hσ : σ ≠ 1) :
    (∀ F : PowerSeries K₃ → PowerSeries K₃,
      ¬ ∀ x, j (PowerSeries.constantCoeff (F (PowerSeries.C x))) = Φ (j x)) ∧
    (∀ F : LaurentSeries K₃ → LaurentSeries K₃,
      ¬ ∀ x, j ((F (HahnSeries.C x)).coeff 0) = Φ (j x)) :=
  ⟨fun F => five_constants e σ hσ (fun x => PowerSeries.constantCoeff (F (PowerSeries.C x))),
   fun F => five_constants e σ hσ (fun x => (F (HahnSeries.C x)).coeff 0)⟩
end Five
end Masullo.PartIV.Shtukas
