module

public import Masullo.AppendixA.PresentationSites.DerivedAlgebras
import Masullo.AppendixA.PresentationSites.StructureModules_Imports

/-! Complete, Appendix A.

ADI v1, §5.2, p. 57 (TeX lines 3897–3919): presentations with chosen equations and their
structure modules at finite precision.

Definition 5.2.1 (`def:i46-marked-presentation`) allows an arbitrary `S`-flat `Λ`-`S`-algebra `A`
with an augmentation onto an arbitrary `S`-algebra `R` and an ordered regular list generating the
kernel. The presentations of §2.3 (`Masullo.ADI.Presentation`, `Sec2d`) additionally require `A` to
be of finite type and `R` to be smooth over `S`; Definition 5.2.1 does not (for instance
`S ↠ S/(2)` with list `(2)`, or `S[t] × S[xᵢ | i ∈ ℕ] ↠ S` with list `((t, 1))`). We therefore use
the wider `SitePresentation` for the site of §5.2 and redo the corrected powers by the recurrence
`eq:rec` (`sitePower`); on the old presentations they agree with `Presentation.power`
(`Presentation.toSite_power`). The modules `D_v`, `F^b D_v` and `hᵃ D_v + [b]_q! F^b D_v` keep the
form of `Presentation.mixedSpan`, `Presentation.tail` and `Presentation.level` (`Sec2d`, `Sec3c`).
Admissible substitutions and the site are in `Sec5c`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open Masullo.ADII (h qInt d)
open Masullo.ADI
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definition 5.2.1: presentations with chosen equations -/

/-! Recursion helpers for `sitePower`. -/

section

private def sec5b_seq {B : Type} [CommRing B] (u c : ℕ → B) : ℕ → B
  | 0 => 1
  | (n + 1) => u (n + 1) * ∑ j : Fin (n + 1), c (j + 1) * sec5b_seq u c (n - j)
decreasing_by omega

private theorem sec5b_sum_Icc {B : Type} [CommRing B] (f : ℕ → B) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), f j = ∑ j : Fin (n + 1), f (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1)) (n + 1), Finset.range_eq_Ico,
    Finset.sum_Ico_add' f 0 (n + 1) 1]
  rfl

private theorem sec5b_seq_spec {B : Type} [CommRing B] (q u c : ℕ → B)
    (hu : ∀ n, 0 < n → q n * u n = 1) :
    sec5b_seq u c 0 = 1 ∧ ∀ n : ℕ, 0 < n →
      q n * sec5b_seq u c n = ∑ j ∈ Finset.Icc 1 n, c j * sec5b_seq u c (n - j) := by
  refine ⟨by rw [sec5b_seq], fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sec5b_seq, ← mul_assoc, hu _ hn, one_mul, sec5b_sum_Icc]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right]

private theorem sec5b_seq_unique {B : Type} [CommRing B] (q c : ℕ → B)
    (hq : ∀ n, 0 < n → IsUnit (q n)) {P Q : ℕ → B}
    (hP : P 0 = 1 ∧ ∀ n : ℕ, 0 < n → q n * P n = ∑ j ∈ Finset.Icc 1 n, c j * P (n - j))
    (hQ : Q 0 = 1 ∧ ∀ n : ℕ, 0 < n → q n * Q n = ∑ j ∈ Finset.Icc 1 n, c j * Q (n - j)) :
    P = Q := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hP.1, hQ.1]
    · refine (hq n hn).mul_left_cancel ?_
      rw [hP.2 n hn, hQ.2 n hn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih (n - j) (by have := (Finset.mem_Icc.mp hj).1; omega)]

private theorem sec5b_qInt_unit (A : Type) [CommRing A] [Algebra S A] {n : ℕ} (hn : 0 < n) :
    IsUnit (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt n))) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact IsLocalization.map_units (M := scalarDenoms A) (Localization (scalarDenoms A))
    ⟨_, Submonoid.subset_closure ⟨n, rfl⟩⟩

end

/-! Helpers for the two scope witnesses of Definition 5.2.1: the product of two ambient
`Λ`-`S`-algebras and the presentation `S[t] × S[xᵢ | i ∈ ℕ] ↠ S`. -/

section

private def sec5b_prodLambda {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (Λ₁ : TauCeti.PreLambdaStructure B₁) (Λ₂ : TauCeti.PreLambdaStructure B₂) :
    TauCeti.PreLambdaStructure (B₁ × B₂) where
  lambda n x := (Λ₁.lambda n x.1, Λ₂.lambda n x.2)
  lambda_zero x := Prod.ext (Λ₁.lambda_zero _) (Λ₂.lambda_zero _)
  lambda_one x := Prod.ext (Λ₁.lambda_one _) (Λ₂.lambda_one _)
  lambda_add n x y := Prod.ext
    (by simp only [Prod.fst_add, Λ₁.lambda_add, Prod.fst_sum, Prod.fst_mul])
    (by simp only [Prod.snd_add, Λ₂.lambda_add, Prod.snd_sum, Prod.snd_mul])

private def sec5b_fstHom {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (Λ₁ : TauCeti.PreLambdaStructure B₁) (Λ₂ : TauCeti.PreLambdaStructure B₂) :
    TauCeti.PreLambdaHom (sec5b_prodLambda Λ₁ Λ₂) Λ₁ where
  __ := RingHom.fst B₁ B₂
  map_lambda' _ _ := rfl

private def sec5b_sndHom {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (Λ₁ : TauCeti.PreLambdaStructure B₁) (Λ₂ : TauCeti.PreLambdaStructure B₂) :
    TauCeti.PreLambdaHom (sec5b_prodLambda Λ₁ Λ₂) Λ₂ where
  __ := RingHom.snd B₁ B₂
  map_lambda' _ _ := rfl

private theorem sec5b_prod_special {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    {Λ₁ : TauCeti.PreLambdaStructure B₁} {Λ₂ : TauCeti.PreLambdaStructure B₂}
    (h₁ : Λ₁.IsSpecial) (h₂ : Λ₂.IsSpecial) : (sec5b_prodLambda Λ₁ Λ₂).IsSpecial where
  isLine_one := (TauCeti.PreLambdaStructure.isLine_iff _).2 fun _ hn ↦
    Prod.ext (h₁.isLine_one.lambda_eq_zero hn) (h₂.isLine_one.lambda_eq_zero hn)
  lambda_mul n x y := Prod.ext
    ((h₁.lambda_mul n x.1 y.1).trans
      ((sec5b_fstHom Λ₁ Λ₂).map_aeval_lambda_sumElim x y _).symm)
    ((h₂.lambda_mul n x.2 y.2).trans
      ((sec5b_sndHom Λ₁ Λ₂).map_aeval_lambda_sumElim x y _).symm)
  lambda_lambda n m x := Prod.ext
    ((h₁.lambda_lambda n m x.1).trans ((sec5b_fstHom Λ₁ Λ₂).map_aeval_lambda x _).symm)
    ((h₂.lambda_lambda n m x.2).trans ((sec5b_sndHom Λ₁ Λ₂).map_aeval_lambda x _).symm)

private theorem sec5b_prod_adams {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (Λ₁ : TauCeti.PreLambdaStructure B₁) (Λ₂ : TauCeti.PreLambdaStructure B₂) (n : ℕ)
    (x : B₁ × B₂) :
    (sec5b_prodLambda Λ₁ Λ₂).adams n x = (Λ₁.adams n x.1, Λ₂.adams n x.2) :=
  Prod.ext ((sec5b_fstHom Λ₁ Λ₂).map_adams n x) ((sec5b_sndHom Λ₁ Λ₂).map_adams n x)

private def sec5b_prodAmbient {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂] [Algebra S B₁]
    [Algebra S B₂] (L₁ : Masullo.ADII.Ambient B₁) (L₂ : Masullo.ADII.Ambient B₂)
    (hflat : Module.Flat S (B₁ × B₂)) : Masullo.ADII.Ambient (B₁ × B₂) where
  lambda := sec5b_prodLambda L₁.lambda L₂.lambda
  special := sec5b_prod_special L₁.special L₂.special
  adams_q n hn := by
    rw [sec5b_prod_adams]
    exact Prod.ext (L₁.adams_q n hn) (L₂.adams_q n hn)
  flat := hflat

private theorem sec5b_mvPolynomial_not_finiteType :
    ¬ Algebra.FiniteType S (MvPolynomial ℕ S) := by
  rintro ⟨t, ht⟩
  classical
  let s : Finset ℕ := t.biUnion MvPolynomial.vars
  have hle : Algebra.adjoin S (t : Set (MvPolynomial ℕ S)) ≤
      MvPolynomial.supported S (s : Set ℕ) :=
    Algebra.adjoin_le fun p hp ↦ MvPolynomial.mem_supported.mpr fun i hi ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have hX : (MvPolynomial.X n : MvPolynomial ℕ S) ∈ MvPolynomial.supported S (s : Set ℕ) :=
    hle (ht ▸ Algebra.mem_top)
  exact hn (Finset.mem_coe.mp (MvPolynomial.X_mem_supported.mp hX))

private def sec5b_aug : Polynomial S × MvPolynomial ℕ S →ₐ[S] S :=
  (Polynomial.aeval (0 : S)).comp (AlgHom.fst S (Polynomial S) (MvPolynomial ℕ S))

private theorem sec5b_aug_apply (z : Polynomial S × MvPolynomial ℕ S) :
    sec5b_aug z = z.1.eval 0 :=
  congrFun (Polynomial.coe_aeval_eq_eval (0 : S)) z.1

private theorem sec5b_aug_ker :
    Ideal.span {((Polynomial.X, 1) : Polynomial S × MvPolynomial ℕ S)} =
      RingHom.ker sec5b_aug.toRingHom := by
  ext z
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    sec5b_aug_apply]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Prod.fst_mul, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  · intro hz
    obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hz)
    exact ⟨(p, z.2), Prod.ext hp (one_mul _).symm⟩

private theorem sec5b_aug_regular :
    RingTheory.Sequence.IsRegular (Polynomial S × MvPolynomial ℕ S)
      [((Polynomial.X, 1) : Polynomial S × MvPolynomial ℕ S)] := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
    Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [smul_eq_mul, Prod.fst_mul, Prod.snd_mul, one_mul] at h1 h2
    exact Prod.ext (Polynomial.monic_X.isRegular.left h1) h2
  · rw [sec5b_aug_ker]
    intro ht
    have hm : (1 : Polynomial S × MvPolynomial ℕ S) ∈ RingHom.ker sec5b_aug.toRingHom :=
      ht ▸ Submodule.mem_top
    exact one_ne_zero (by simpa only [RingHom.mem_ker, map_one] using hm)

private theorem sec5b_two_regular : RingTheory.Sequence.IsRegular S [(2 : S)] := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
    Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨fun a b hab ↦ mul_left_cancel₀ (two_ne_zero (α := S)) hab, fun ht ↦ ?_⟩
  have hu : IsUnit (2 : S) := Ideal.span_singleton_eq_top.mp ht.symm
  have hu' : IsUnit ((2 : S).eval 1) := hu.map (Polynomial.evalRingHom (1 : ℤ))
  rw [Polynomial.eval_ofNat, Int.isUnit_iff] at hu'
  omega

end

section SitePresentations

/-- Paper: Complete Definition A.5.2.1, p. 530, `def:i46-marked-presentation`. A presentation with chosen
equations of an `S`-algebra `R`: an `S`-flat `Λ`-`S`-algebra `A` (whose Adams operations send `q` to
its powers, `ADII.Ambient`), an augmentation `f : A ↠ R`, and an ordered regular sequence
`v = (v₁, …, v_e)` generating `ker f` (the empty list is allowed when the kernel is zero). No
finiteness condition on `A` and no smoothness of `R` is imposed. -/
structure SitePresentation (A R : Type) [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    extends Masullo.ADII.Ambient A where
  /-- The augmentation `f : A ↠ R`. -/
  ε : A →ₐ[S] R
  /-- `f` is surjective. -/
  onto : Function.Surjective ε
  /-- The length `e` of the chosen list. -/
  arity : ℕ
  /-- The chosen list `v`. -/
  equation : Fin arity → A
  /-- The list generates `ker f`. -/
  generates : Ideal.span (Set.range equation) = RingHom.ker ε.toRingHom
  /-- The list is a regular sequence. -/
  regular : RingTheory.Sequence.IsRegular A (List.ofFn equation)

variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.2.1, p. 530 ("`P_r(v) = hʳλʳ(v/h)` ... Formula `eq:rec` computes this element
without inverting `h`"). In the scalar localization `𝒮_q⁻¹A` the corrected powers of `x ∈ A` are the
unique sequence with `P₀ = 1` and `[n]_q Pₙ = Σ_{j=1}^{n} h^{j−1} λʲ(x) P_{n−j}` for `n ≥ 1`. -/
theorem sitePower (U : SitePresentation A R) (x : A) :
    let ι := algebraMap A (Localization (scalarDenoms A))
    ∃! P : ℕ → Localization (scalarDenoms A), P 0 = 1 ∧ ∀ n : ℕ, 0 < n →
      ι (algebraMap S A (qInt n)) * P n =
        ∑ j ∈ Finset.Icc 1 n, ι ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j x) * P (n - j) := by
  intro ι
  have hq : ∀ n, 0 < n → IsUnit (ι (algebraMap S A (qInt n))) := fun n hn ↦ sec5b_qInt_unit A hn
  refine ⟨sec5b_seq (fun n ↦ Ring.inverse (ι (algebraMap S A (qInt n))))
      (fun j ↦ ι ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j x)),
    sec5b_seq_spec (fun n ↦ ι (algebraMap S A (qInt n))) _ _
      (fun n hn ↦ Ring.mul_inverse_cancel _ (hq n hn)), fun Q hQ ↦ ?_⟩
  exact sec5b_seq_unique (fun n ↦ ι (algebraMap S A (qInt n))) _ hq hQ
    (sec5b_seq_spec (fun n ↦ ι (algebraMap S A (qInt n))) _ _
      (fun n hn ↦ Ring.mul_inverse_cancel _ (hq n hn)))

namespace SitePresentation

variable (U : SitePresentation A R)

/-- Paper: Complete Definition A.5.2.1, p. 530. The corrected power `Pₙ(x) ∈ 𝒮_q⁻¹A`. -/
def power (n : ℕ) (x : A) : Localization (scalarDenoms A) :=
  (sitePower U x).exists.choose n

/-- Paper: Complete Definition A.5.2.1, p. 530. The corrected powers satisfy `P₀ = 1` and the recurrence
`eq:rec`. -/
theorem power_spec (x : A) :
    U.power 0 x = 1 ∧ ∀ n : ℕ, 0 < n →
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt n)) * U.power n x =
        ∑ j ∈ Finset.Icc 1 n, algebraMap A (Localization (scalarDenoms A))
          ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j x) * U.power (n - j) x :=
  (sitePower U x).exists.choose_spec

/-- Paper: Complete Definition A.5.2.1, p. 530, `eq:i46-marked-symbols`. The mixed symbol
`E_ν(v) = ∏ᵢ P_{νᵢ}(vᵢ)`. -/
@[expose] def mixed (ν : Fin U.arity → ℕ) : Localization (scalarDenoms A) :=
  ∏ i, U.power (ν i) (U.equation i)

/-- Paper: Complete Definition A.5.2.1, p. 530, `eq:i46-marked-symbols`. `D_v = Σ_ν A E_ν(v) ⊆ 𝒮_q⁻¹A`. -/
@[expose] def mixedSpan : Submodule A (Localization (scalarDenoms A)) :=
  Submodule.span A (Set.range U.mixed)

/-- Paper: Complete Definition A.5.2.1, p. 530. The mixed symbol `E_ν(v)` as an element of `D_v`. -/
@[expose] def generator (ν : Fin U.arity → ℕ) : U.mixedSpan :=
  ⟨U.mixed ν, Submodule.subset_span ⟨ν, rfl⟩⟩

/-- Paper: Complete Definition A.5.2.1, p. 530, `eq:i46-marked-symbols`. `F^b D_v = Σ_{|ν| ≥ b} A E_ν(v)`. -/
@[expose] def tail (b : ℕ) : Submodule A U.mixedSpan :=
  Submodule.span A (U.generator '' {ν | b ≤ ∑ i, ν i})

/-- Paper: Complete Definition A.5.2.1, p. 530, `eq:i46-structure-module`. The denominator
`hᵃ D_v + [b]_q! F^b D_v`. -/
@[expose] def level (a b : ℕ) : Submodule A U.mixedSpan :=
  (algebraMap S A h ^ a) • (⊤ : Submodule A U.mixedSpan) ⊔ (algebraMap S A (d b)) • U.tail b

section

private theorem sec5b_smul_le_of_dvd {M : Type} [AddCommGroup M] [Module A M]
    {a b : A} (hab : a ∣ b) (W : Submodule A M) : b • W ≤ a • W := by
  obtain ⟨c, rfl⟩ := hab
  rw [mul_smul]
  exact smul_mono_right a (W.smul_le_self_of_tower c)

private theorem sec5b_qFactorial_dvd {n k : ℕ} (hnk : n ≤ k) : d n ∣ d k := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

end

/-- Paper: Complete Definition A.5.2.1, p. 530 (after the definition). For `a ≤ a'` and `b ≤ b'` the
denominator decreases, since `F^{b'} D_v ⊆ F^b D_v` and `[b]_q!` divides `[b']_q!`. -/
theorem level_anti {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : U.level a' b' ≤ U.level a b := by
  have ht : U.tail b' ≤ U.tail b :=
    Submodule.span_mono (Set.image_mono fun _ hν ↦ hb.trans hν)
  simp only [level]
  exact sup_le_sup (sec5b_smul_le_of_dvd (pow_dvd_pow _ ha) _)
    ((sec5b_smul_le_of_dvd (map_dvd (algebraMap S A) (sec5b_qFactorial_dvd hb)) _).trans
      (smul_mono_right _ ht))

/-- Paper: Complete Definition A.5.3.3, p. 534, `eq:i46-completed-structure`. The double completion
`lim_{m,N} D_v/(hᵐ D_v + [N]_q! F^N D_v)` as compatible residues along the cofinal positive diagonal
(as `Presentation.completedModule`, Definition 3.3.1). -/
@[expose] def completedModule : Submodule A (∀ n : ℕ, U.mixedSpan ⧸ U.level (n + 1) (n + 1)) :=
  Masullo.System.sections (fun n ↦ U.level (n + 1) (n + 1))
    (fun _ _ hle ↦ U.level_anti (Nat.succ_le_succ hle) (Nat.succ_le_succ hle))

/-- Paper: Complete Definition A.5.3.3, p. 534. The canonical map `D_v → 𝒪_q(A, v)`. -/
@[expose] def toCompleted : U.mixedSpan →ₗ[A] U.completedModule :=
  LinearMap.codRestrict _ (LinearMap.pi fun n ↦ (U.level (n + 1) (n + 1)).mkQ) (fun _ _ ↦ rfl)

/-- Paper: Complete Lemma A.5.5.7, p. 540 (as Definition 3.3.1). The ordinary divided power envelope of
`A/hA ↠ R/hR` over the zero PD ideal, for the reduced augmentation ideal. -/
@[expose] def classicalEnvelope :=
  ordinaryEnvelope (Crystalline.botDPRing (A ⧸ hIdeal A)) (RingHom.id (A ⧸ hIdeal A))
    ((RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A)))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

end SitePresentation

/-- Paper: Complete Definition A.5.2.1, p. 530. A presentation of §2.3 with regular list is a presentation with
chosen equations. -/
@[expose] def _root_.Masullo.ADI.Presentation.toSite (U : Presentation A R) (hU : U.RegularEquations) :
    SitePresentation A R where
  toAmbient := U.toAmbient
  ε := U.ε
  onto := U.onto
  arity := U.arity
  equation := U.equation
  generates := U.generates
  regular := hU

/-- Paper: Complete Definition A.5.2.1, p. 530 (`P_r(v)` is "the corrected power of Definition 2.3.3"). On a
presentation of §2.3 the corrected powers of kernel elements given by the recurrence agree with
`Presentation.power` (by `Presentation.power_rec`). -/
theorem _root_.Masullo.ADI.Presentation.toSite_power (U : Presentation A R) (hU : U.RegularEquations) (x : A)
    (hx : x ∈ RingHom.ker U.ε.toRingHom) (n : ℕ) :
    (U.toSite hU).power n x = U.power n (algebraMap A (Localization (scalarDenoms A)) x) := by
  have hu := (sitePower (U.toSite hU) x).unique ((U.toSite hU).power_spec x)
    (y₂ := fun n ↦ U.power n (algebraMap A (Localization (scalarDenoms A)) x))
    ⟨U.power_zero _, fun _ hn ↦ U.power_rec x hx hn⟩
  exact congrFun hu n

/-- Paper: Complete Definition A.5.2.1, p. 530. On a presentation of §2.3 the mixed symbols agree. -/
theorem _root_.Masullo.ADI.Presentation.toSite_mixed (U : Presentation A R) (hU : U.RegularEquations)
    (ν : Fin U.arity → ℕ) : (U.toSite hU).mixed ν = U.mixed ν := by
  refine Finset.prod_congr rfl fun i _ ↦ U.toSite_power hU _ ?_ _
  rw [← U.generates]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- Paper: Complete Definition A.5.2.1, p. 530. On a presentation of §2.3 the modules `D_v` agree. -/
theorem _root_.Masullo.ADI.Presentation.toSite_mixedSpan (U : Presentation A R) (hU : U.RegularEquations) :
    (U.toSite hU).mixedSpan = U.mixedSpan := by
  change Submodule.span A (Set.range (U.toSite hU).mixed) = Submodule.span A (Set.range U.mixed)
  rw [funext (U.toSite_mixed hU)]
  rfl

/-- Paper: Complete Definition A.5.2.1, p. 530 (scope). Definition 5.2.1 allows a non-smooth quotient: the
identity of `S` with the list `(2)` presents `S/(2)`. -/
theorem sitePresentation_quotient_witness :
    ∃ U : SitePresentation S (S ⧸ Ideal.span {(2 : S)}), List.ofFn U.equation = [2] := by
  obtain ⟨V, _, _⟩ := Presentation.empty_witness
  have hlist : List.ofFn (fun _ : Fin 1 ↦ (2 : S)) = [2] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
  exact ⟨{ toAmbient := V.toAmbient
           ε := Ideal.Quotient.mkₐ S (Ideal.span {(2 : S)})
           onto := Ideal.Quotient.mkₐ_surjective S _
           arity := 1
           equation := fun _ ↦ 2
           generates := by
             rw [Set.range_const]
             exact (Ideal.Quotient.mkₐ_ker S _).symm
           regular := hlist ▸ sec5b_two_regular }, hlist⟩

/-- Paper: Complete Definition A.5.2.1, p. 530 (scope). Definition 5.2.1 allows an ambient that is not of finite
type: for `B = S[xᵢ | i ∈ ℕ]` and `A = S[t] × B` (componentwise toric operations) with `f(p, b) = p(0)`,
the kernel is generated by the nonzerodivisor `(t, 1)`. -/
theorem sitePresentation_nonFiniteType_witness :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A) (U : SitePresentation A S),
      ¬ Algebra.FiniteType S A ∧ U.arity = 1 := by
  obtain ⟨V, _, _, _, _⟩ := Masullo.ADII.toric_minus_setup
  obtain ⟨Λ, hΛ, hq, _⟩ := toric_polynomial ℕ
  let L₂ : Masullo.ADII.Ambient (MvPolynomial ℕ S) :=
    { lambda := Λ
      special := hΛ
      adams_q := fun n hn ↦ hq.adams_eq_pow hn
      flat := inferInstance }
  have hlist : List.ofFn (fun _ : Fin 1 ↦ ((Polynomial.X, 1) : Polynomial S × MvPolynomial ℕ S)) =
      [(Polynomial.X, 1)] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
  refine ⟨Polynomial S × MvPolynomial ℕ S, inferInstance, inferInstance,
    { toAmbient := sec5b_prodAmbient V.toAmbient L₂ inferInstance
      ε := sec5b_aug
      onto := fun s ↦ ⟨(Polynomial.C s, 0), (sec5b_aug_apply _).trans Polynomial.eval_C⟩
      arity := 1
      equation := fun _ ↦ (Polynomial.X, 1)
      generates := by
        rw [Set.range_const]
        exact sec5b_aug_ker
      regular := hlist ▸ sec5b_aug_regular }, fun hft ↦ ?_, rfl⟩
  exact sec5b_mvPolynomial_not_finiteType
    (Algebra.FiniteType.of_surjective (AlgHom.snd S (Polynomial S) (MvPolynomial ℕ S))
      Prod.snd_surjective)

end SitePresentations

/-! ### Structure modules at finite precision -/

/-! Helpers for `level_one` and `Presentation.toSite_level`. -/

section

private theorem sec5b_h_dvd_d_sub (b : ℕ) : h ∣ d b - ((b.factorial : ℕ) : S) := by
  rw [h, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
    factorial_eval_one, Polynomial.eval_natCast, sub_self]

private theorem sec5b_sup_smul_le {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {a c e : A} (hd : a ∣ c - e) (W : Submodule A M) :
    a • (⊤ : Submodule A M) ⊔ c • W ≤ a • (⊤ : Submodule A M) ⊔ e • W := by
  refine sup_le le_sup_left fun y hy ↦ ?_
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨k, hk⟩ := hd
  have he : c • w = a • (k • w) + e • w := by
    rw [smul_smul, ← add_smul, ← hk, sub_add_cancel]
  rw [he]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hw))

private theorem sec5b_map_smul {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (a : A) (W : Submodule A M) :
    (a • W).map f = a • W.map f := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨f w, ⟨w, hw, rfl⟩, (map_smul f a w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨a • w, ⟨w, hw, rfl⟩, map_smul f a w⟩

end

section StructureModules

variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.2.1, p. 530, `eq:i46-structure-module`. The structure module at
precision `(a, b)`: `𝒪_{q;a,b}(A, v) = D_v / (hᵃ D_v + [b]_q! F^b D_v)`. By
`eq:i46-precision-pair` the same module is written `𝒪_{q;m,N}(A, v)` when `(a, b) = (m, N)`. -/
@[expose] def structureModule (U : SitePresentation A R) (a b : ℕ) : Type :=
  U.mixedSpan ⧸ U.level a b

/-- Paper: Complete Definition A.5.2.1, p. 530. The additive group of `𝒪_{q;a,b}(A, v)`. -/
instance instAddCommGroupStructureModuleSec5b (U : SitePresentation A R) (a b : ℕ) :
    AddCommGroup (structureModule U a b) :=
  inferInstanceAs (AddCommGroup (U.mixedSpan ⧸ U.level a b))

/-- Paper: Complete Definition A.5.2.1, p. 530. `𝒪_{q;a,b}(A, v)` is an `A`-module. -/
instance instModuleStructureModuleSec5b (U : SitePresentation A R) (a b : ℕ) :
    Module A (structureModule U a b) :=
  inferInstanceAs (Module A (U.mixedSpan ⧸ U.level a b))

/-- Paper: Complete Definition A.5.2.1, p. 530. `𝒪_{q;a,b}(A, v)` is an `S`-module through `S → A`. -/
instance instModuleSStructureModuleSec5b (U : SitePresentation A R) (a b : ℕ) :
    Module S (structureModule U a b) :=
  inferInstanceAs (Module S (U.mixedSpan ⧸ U.level a b))

/-- Paper: Complete Definition A.5.2.1, p. 530. The scalar actions of `S` and `A` are compatible. -/
instance instIsScalarTowerStructureModuleSec5b (U : SitePresentation A R) (a b : ℕ) :
    IsScalarTower S A (structureModule U a b) :=
  inferInstanceAs (IsScalarTower S A (U.mixedSpan ⧸ U.level a b))

/-- Paper: Complete Definition A.5.2.1, p. 530. The quotient map `D_v → 𝒪_{q;a,b}(A, v)`. -/
@[expose] def structureMk (U : SitePresentation A R) (a b : ℕ) :
    U.mixedSpan →ₗ[A] structureModule U a b :=
  (U.level a b).mkQ

/-- Paper: Complete Definition A.5.2.1, p. 530. Every class is represented by an element of `D_v`. -/
theorem structureMk_surjective (U : SitePresentation A R) (a b : ℕ) :
    Function.Surjective (structureMk U a b) :=
  Submodule.mkQ_surjective _

/-- Paper: Complete Definition A.5.2.1, p. 530 (after the definition). For `a ≤ a'` and `b ≤ b'` the
transition `𝒪_{q;a',b'} → 𝒪_{q;a,b}` is the quotient map. -/
@[expose] def transition (U : SitePresentation A R) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    structureModule U a' b' →ₗ[A] structureModule U a b :=
  Submodule.factor (U.level_anti ha hb)

/-- Paper: Complete Definition A.5.2.1, p. 530. The transition is the identity on representatives. -/
theorem transition_mk (U : SitePresentation A R) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (y : U.mixedSpan) : transition U ha hb (structureMk U a' b' y) = structureMk U a b y :=
  rfl

/-- Paper: Complete Definition A.5.2.1, p. 530 (after the definition). At `a = 1` the relations on the tail
are multiples of the ordinary factorial: `h D_v + [b]_q! F^b D_v = h D_v + b! F^b D_v`. -/
theorem level_one (U : SitePresentation A R) (b : ℕ) :
    U.level 1 b = (algebraMap S A h ^ 1) • (⊤ : Submodule A U.mixedSpan) ⊔
      ((b.factorial : ℕ) : A) • U.tail b := by
  have hdvd : algebraMap S A h ^ 1 ∣ algebraMap S A (d b) - ((b.factorial : ℕ) : A) := by
    rw [pow_one, ← map_natCast (algebraMap S A), ← map_sub]
    exact map_dvd _ (sec5b_h_dvd_d_sub b)
  rw [SitePresentation.level]
  exact le_antisymm (sec5b_sup_smul_le hdvd _)
    (sec5b_sup_smul_le (by rw [← neg_sub]; exact (dvd_neg).mpr hdvd) _)

/-- Paper: Complete Definition A.5.2.1, p. 530. On a presentation of §2.3 the identification of the modules
`D_v` carries `hᵃ D_v + [b]_q! F^b D_v` onto the corresponding denominator. -/
theorem _root_.Masullo.ADI.Presentation.toSite_level (U : Presentation A R)
    (hU : U.RegularEquations) (a b : ℕ) :
    (U.level a b).map (LinearEquiv.ofEq _ _ (U.toSite_mixedSpan hU).symm).toLinearMap =
      (U.toSite hU).level a b := by
  have hgen : ∀ ν, (LinearEquiv.ofEq _ _ (U.toSite_mixedSpan hU).symm).toLinearMap (U.generator ν) =
      (U.toSite hU).generator ν := fun ν ↦ Subtype.ext (U.toSite_mixed hU ν).symm
  have htail : (U.tail b).map (LinearEquiv.ofEq _ _ (U.toSite_mixedSpan hU).symm).toLinearMap =
      (U.toSite hU).tail b := by
    rw [Presentation.tail, SitePresentation.tail, Submodule.map_span, Set.image_image]
    exact congrArg (Submodule.span A) (Set.image_congr fun ν _ ↦ hgen ν)
  rw [Presentation.level, SitePresentation.level, Submodule.map_sup, sec5b_map_smul,
    sec5b_map_smul, htail, Submodule.map_top,
    LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)]

/-- Paper: Complete Definition A.5.2.1, p. 530. On a presentation of §2.3 the structure module of Definition
5.2.1 is the finite-precision quotient of Definition 3.3.1 (`Sec3c`). -/
@[expose] def _root_.Masullo.ADI.Presentation.toSiteStructure (U : Presentation A R)
    (hU : U.RegularEquations) (a b : ℕ) :
    (U.mixedSpan ⧸ U.level a b) ≃ₗ[A] structureModule (U.toSite hU) a b :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (U.toSite_mixedSpan hU).symm)
    (U.toSite_level hU a b)

/-- Paper: Complete §A.5.3. The class of the all-zero mixed symbol `E_0 = 1` in
`𝒪_{q;a,b}(A, v)`. -/
@[expose] def structureOne (U : SitePresentation A R) (a b : ℕ) : structureModule U a b :=
  structureMk U a b (U.generator fun _ ↦ 0)

/-- Paper: Complete Lemma A.5.3.1 and Proposition A.5.3.2, pp. 532, 533. A toric presentation of `S` by `P[n]`
augmented by `Yᵢ ↦ 2`, with (regular) chosen list `l`. -/
@[expose] def IsAtTwo {n : ℕ} (U : SitePresentation P[n] S) (l : List P[n]) : Prop :=
  (∀ j, U.lambda.IsLine (MvPolynomial.X j)) ∧ U.ε = MvPolynomial.aeval (fun _ ↦ (2 : S)) ∧
    List.ofFn U.equation = l

end StructureModules

end Masullo.ADI.Globalization
