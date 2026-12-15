module

public import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Masullo.Supplement.HabiroTests.ClosedFormObstruction_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.4.1, p. 36 (TeX lines 2823–2873). A closed form without a primitive:
the vertical relative complex `D → D dT` of the presentation `P = S[T]`, `J = (T)`
of a point, with `D = B̂^Ad(P,J)`, and Theorem 10.4.2.

The one-forms `D dT` are identified with `D` through the coefficient of `dT`, so the
relative complex is the single map `∂ : D → D`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The presentation of a point -/

/-- Paper: ADII §10.4.1, p. 36. The presentation `P = S[T]` of the point `S`, with
evaluation `T ↦ 0`, so that `J = (T)`. -/
@[expose] def IsPointPresentation (U : ToricPresentation 1 S) : Prop :=
  U.ε = MvPolynomial.aeval (fun _ : Fin 1 => (0 : S))

/-- Paper: ADII §10.4.1, p. 36. Non-vacuity: the presentation of a point exists. -/
theorem exists_pointPresentation : ∃ U : ToricPresentation 1 S, IsPointPresentation U :=
  ToricPresentation.exists_of_eval (e := 1) (R := S) inferInstance
    (MvPolynomial.aeval (fun _ : Fin 1 => (0 : S)))
    (fun s => ⟨MvPolynomial.C s, by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]⟩)

/-- Paper: ADII §10.4.1, p. 36. For the presentation of a point, `J = (T)`. -/
theorem IsPointPresentation.J_eq {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    U.J = Ideal.span {MvPolynomial.X 0} := by
  have hε : ∀ f : P[1], U.ε f = MvPolynomial.aeval (fun _ : Fin 1 => (0 : S)) f :=
    fun f => by rw [hU]
  apply le_antisymm
  · intro f hf
    have hf' : U.ε f = 0 := hf
    have hf0 : MvPolynomial.aeval (fun _ : Fin 1 => (0 : S)) f = 0 := (hε f).symm.trans hf'
    have key : ∀ g : P[1], g - MvPolynomial.C (MvPolynomial.aeval (fun _ : Fin 1 => (0 : S)) g) ∈
        Ideal.span {(MvPolynomial.X 0 : P[1])} := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        exact zero_mem _
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hp hq
      | mul_X p i _ =>
        rw [map_mul, MvPolynomial.aeval_X, mul_zero, map_zero, sub_zero, Subsingleton.elim i 0]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hk := key f
    rwa [hf0, map_zero, sub_zero] at hk
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h0 : U.ε (MvPolynomial.X 0) = 0 := by rw [hε, MvPolynomial.aeval_X]
    exact h0

/-! ### The Jackson derivative -/

section QDerivHelpers

/-- The scalar denominators in `S` whose images generate `commonDenominators`. -/
private def scalarDenominators : Submonoid S :=
  Submonoid.closure ({x | ∃ j, 1 < j ∧ x = cycl j} ∪ {x | ∃ n : ℤ, n ≠ 0 ∧ x = (n : S)})

private theorem commonDenominators_eq_map (e : ℕ) :
    commonDenominators e = Algebra.algebraMapSubmonoid P[e] scalarDenominators := by
  unfold commonDenominators scalarDenominators Algebra.algebraMapSubmonoid
  rw [MonoidHom.map_mclosure]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨cycl j, Or.inl ⟨j, hj, rfl⟩, rfl⟩
    · exact ⟨(n : S), Or.inr ⟨n, hn, rfl⟩, map_intCast _ n⟩
  · rintro ⟨s, ⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩, rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨n, hn, map_intCast _ n⟩

private theorem isLocalizedModule_common (e : ℕ) :
    IsLocalizedModule scalarDenominators
      (IsScalarTower.toAlgHom S P[e] (Localization (commonDenominators e))).toLinearMap := by
  rw [isLocalizedModule_iff_isLocalization, ← commonDenominators_eq_map]
  infer_instance

private theorem mk_eq_mk'_scalar (e : ℕ) (c : commonDenominators e) :
    ∃ s : scalarDenominators, ∀ b : P[e], Localization.mk b c =
      @IsLocalizedModule.mk' _ _ _ _ _ _ _ _ _
        (IsScalarTower.toAlgHom S P[e] (Localization (commonDenominators e))).toLinearMap
        (isLocalizedModule_common e) b s := by
  have hc : (c : P[e]) ∈ Algebra.algebraMapSubmonoid P[e] scalarDenominators :=
    commonDenominators_eq_map e ▸ c.2
  obtain ⟨s, hs, hsc⟩ := hc
  refine ⟨⟨s, hs⟩, fun b => ?_⟩
  have := isLocalizedModule_common e
  symm
  rw [IsLocalizedModule.mk'_eq_iff, Submonoid.mk_smul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)), hsc,
    Localization.mk_eq_mk', IsLocalization.mk'_spec']
  rfl

end QDerivHelpers

/-- Paper: ADII §10.4.1, p. 36 and §5.1, p. 9. The Jackson derivative `∂(T^a) = [a]_q T^{a−1}`
extends `S`-linearly to the common localization, differentiating the numerator of
every fraction (all denominators are scalars). -/
theorem exists_qDeriv :
    ∃! δ : Localization (commonDenominators 1) →ₗ[S] Localization (commonDenominators 1),
      ∀ (b : P[1]) (c : commonDenominators 1),
        δ (Localization.mk b c) = Localization.mk (jacksonPolynomial 0 b) c := by
  have := isLocalizedModule_common 1
  refine ⟨IsLocalizedModule.map scalarDenominators
    (IsScalarTower.toAlgHom S P[1] (Localization (commonDenominators 1))).toLinearMap
    (IsScalarTower.toAlgHom S P[1] (Localization (commonDenominators 1))).toLinearMap
    (jacksonPolynomial 0), fun b c => ?_, fun δ hδ => ?_⟩
  · obtain ⟨s, hs⟩ := mk_eq_mk'_scalar 1 c
    rw [hs b, hs (jacksonPolynomial 0 b), IsLocalizedModule.map_mk']
  · refine LinearMap.ext fun x => ?_
    induction x using Localization.induction_on with
    | H y =>
      obtain ⟨s, hs⟩ := mk_eq_mk'_scalar 1 y.2
      rw [hδ, hs y.1, hs (jacksonPolynomial 0 y.1), IsLocalizedModule.map_mk']

/-- Paper: ADII §10.4.1, p. 36. The Jackson derivative on the common localization. -/
def qDeriv : Localization (commonDenominators 1) →ₗ[S] Localization (commonDenominators 1) :=
  exists_qDeriv.exists.choose

/-- Paper: ADII §10.4.1, p. 36. `qDeriv` differentiates the numerator of a fraction with
scalar denominator by the Jackson derivative. -/
theorem qDeriv_mk (b : P[1]) (c : commonDenominators 1) :
    qDeriv (Localization.mk b c) = Localization.mk (jacksonPolynomial 0 b) c :=
  exists_qDeriv.exists.choose_spec b c

section QDerivMemHelpers

/-- The twisted product rule for `qDeriv`, with the shift expressed by `hT·∂`. -/
private theorem qDeriv_mul (a b : Localization (commonDenominators 1)) :
    qDeriv (a * b) = qDeriv a * b +
      (a + algebraMap P[1] (Localization (commonDenominators 1))
        (MvPolynomial.C h * MvPolynomial.X 0) * qDeriv a) * qDeriv b := by
  induction a using Localization.induction_on with
  | H a =>
    induction b using Localization.induction_on with
    | H b =>
      have hshift : Localization.mk a.1 a.2 +
          algebraMap P[1] (Localization (commonDenominators 1))
            (MvPolynomial.C h * MvPolynomial.X 0) * qDeriv (Localization.mk a.1 a.2) =
          Localization.mk (jacksonShift 0 a.1) a.2 := by
        rw [qDeriv_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
          Localization.add_mk_self, jacksonPolynomial_difference, add_sub_cancel]
      rw [hshift, Localization.mk_mul, qDeriv_mk, qDeriv_mk, qDeriv_mk, Localization.mk_mul,
        Localization.mk_mul, Localization.add_mk_self, jacksonPolynomial_mul]

private theorem qDeriv_algebraMap (b : P[1]) :
    qDeriv (algebraMap P[1] (Localization (commonDenominators 1)) b) =
      algebraMap P[1] (Localization (commonDenominators 1)) (jacksonPolynomial 0 b) := by
  rw [← Localization.mk_one_eq_algebraMap, qDeriv_mk, Localization.mk_one_eq_algebraMap]

/-- A `P`-subalgebra containing generators and their derivatives contains the
derivative of everything the generators generate. -/
private theorem qDeriv_mem_adjoin (s : Set (Localization (commonDenominators 1)))
    (C : Subalgebra P[1] (Localization (commonDenominators 1))) (hs : s ⊆ C)
    (hd : ∀ x ∈ s, qDeriv x ∈ C) {x : Localization (commonDenominators 1)}
    (hx : x ∈ Algebra.adjoin P[1] s) : qDeriv x ∈ C := by
  have hle : Algebra.adjoin P[1] s ≤ C := Algebra.adjoin_le hs
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hd x hx
  | algebraMap r =>
    rw [qDeriv_algebraMap]
    exact C.algebraMap_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact C.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [qDeriv_mul]
    exact C.add_mem (C.mul_mem ihx (hle hy))
      (C.mul_mem (C.add_mem (hle hx) (C.mul_mem (C.algebraMap_mem _) ihx)) ihy)

/-- In toric coordinates every Adams operation of positive order raises each variable
to its power. -/
private theorem toric_adams_X {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric) (i : Fin e)
    (m : ℕ) (hm : m ≠ 0) : L.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [L.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h0 => hm (by rw [h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    rw [← L.special.adams_adams, hb hb0, ← L.special.coe_adamsRingHom ha0, map_pow,
      L.special.coe_adamsRingHom ha0, ha ha0, ← pow_mul]

private theorem qInt_mul_geom (a b : ℕ) :
    qInt a * ∑ i ∈ Finset.range b, (Polynomial.X ^ a) ^ i = qInt (a * b) := by
  have hne : (Polynomial.X - 1 : S) ≠ 0 := by
    have h1 := Polynomial.X_sub_C_ne_zero (1 : ℤ)
    rwa [map_one] at h1
  apply mul_left_cancel₀ hne
  rw [← mul_assoc, qInt_eq_sum, qInt_eq_sum, mul_geom_sum, mul_geom_sum, mul_geom_sum, pow_mul]

/-- The chain rule (5.1.1) for Adams operations of every positive order. -/
private theorem jacksonPolynomial_adams_general {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric)
    (i : Fin e) (j : ℕ) (hj : j ≠ 0) : ∀ b : P[e],
    jacksonPolynomial i (L.lambda.adams j b) =
      MvPolynomial.C (qInt j) * MvPolynomial.X i ^ (j - 1) *
        L.lambda.adams j (jacksonPolynomial i b) := by
  induction j using Nat.recOnMul with
  | zero => exact absurd rfl hj
  | one =>
    intro b
    rw [L.lambda.adams_one, AddMonoidHom.id_apply, AddMonoidHom.id_apply, qInt_eq_sum,
      Finset.sum_range_one, pow_zero, map_one, Nat.sub_self, pow_zero, one_mul, one_mul]
  | prime p hp => exact fun b => jacksonPolynomial_adams L toric ⟨p, hp⟩ i b
  | mul a c ha hc =>
    intro b
    have ha0 : a ≠ 0 := fun h0 => hj (by rw [h0, zero_mul])
    have hc0 : c ≠ 0 := fun h0 => hj (by rw [h0, mul_zero])
    have hA : ∀ x, L.lambda.adams a x = L.special.adamsRingHom ha0 x :=
      fun x => (congrFun (L.special.coe_adamsRingHom ha0) x).symm
    have hq : L.special.adamsRingHom ha0 (MvPolynomial.C (qInt c)) =
        MvPolynomial.C (∑ k ∈ Finset.range c, (Polynomial.X ^ a) ^ k) := by
      rw [qInt_eq_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_pow, map_pow, map_pow, map_pow, ← hA]
      exact congrArg (· ^ k) (L.adams_q a ha0)
    have hX : L.special.adamsRingHom ha0 (MvPolynomial.X i) = MvPolynomial.X i ^ a :=
      (hA _).symm.trans (toric_adams_X L toric i a ha0)
    have hexp : a - 1 + a * (c - 1) = a * c - 1 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring_nf
      omega
    rw [← L.special.adams_adams a c b, ha ha0, hc hc0, hA, map_mul, map_mul, map_pow, hq, hX,
      ← hA, L.special.adams_adams, ← qInt_mul_geom, map_mul, ← hexp, pow_add, ← pow_mul]
    ring

/-- The tensor product of the primewise fractional algebras is generated by its
factors. -/
private theorem Bf_mem_of_includeFraction {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (A : Subalgebra P[e] (U.toAmbient.Bf U.J))
    (hA : ∀ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p),
      U.toAmbient.includeFraction U.J p x ∈ A)
    (y : U.toAmbient.Bf U.J) : y ∈ A := by
  let Bf := U.toAmbient.Bf U.J
  let F (p : Nat.Primes) := CommAlgCat.of P[e] (U.toAmbient.Ef U.J p)
  let ι (p : Nat.Primes) : F p ⟶ CommAlgCat.of P[e] A :=
    CommAlgCat.ofHom ((Limits.Sigma.ι F p).hom.codRestrict A (hA p))
  let i : CommAlgCat.of P[e] A ⟶ Bf := CommAlgCat.ofHom A.val
  have he : Limits.Sigma.desc ι ≫ i = 𝟙 Bf := by
    apply Limits.Sigma.hom_ext
    intro p
    rw [← Category.assoc, Limits.Sigma.ι_comp_desc]
    exact (show ι p ≫ i = Limits.Sigma.ι F p from rfl).trans
      (Category.comp_id (Limits.Sigma.ι F p)).symm
  have hx := congrArg (fun f : Bf ⟶ Bf => f.hom y) he
  change ((Limits.Sigma.desc ι).hom y).val = y at hx
  exact hx ▸ ((Limits.Sigma.desc ι).hom y).property

/-- `qDeriv` restricts to the Jackson derivative of each prime factor. -/
private theorem qDeriv_factorToCommon (U : ToricPresentation 1 S) (p : Nat.Primes)
    (z : Localization (U.toAmbient.denoms p)) :
    qDeriv (U.factorToCommon p z) =
      U.factorToCommon p (U.toAmbient.jacksonLocalization p 0 z) := by
  induction z using Localization.induction_on with
  | H y =>
    have hmk : ∀ (b : P[1]) (s : U.toAmbient.denoms p),
        U.factorToCommon p (Localization.mk b s) =
          Localization.mk b ⟨s.1, U.denoms_le_common p s.2⟩ := by
      intro b s
      rw [ToricPresentation.factorToCommon, Localization.mk_eq_mk', IsLocalization.map_mk',
        Localization.mk_eq_mk']
      rfl
    have hj : U.toAmbient.jacksonLocalization p 0 (Localization.mk y.1 y.2) =
        Localization.mk (jacksonPolynomial 0 y.1) y.2 :=
      (U.toAmbient.exists_jacksonLocalization p 0).exists.choose_spec y.1 y.2
    rw [hj, hmk, hmk, qDeriv_mk]

/-- Lemma 5.1.1 on the image of `B`: `∂` preserves the image of the fractional algebra. -/
private theorem qDeriv_toCommon_mem (U : ToricPresentation 1 S) (y : U.toAmbient.Bf U.J) :
    qDeriv (U.toCommon y) ∈ (U.toCommon).range := by
  let T : Set (Localization (commonDenominators 1)) :=
    {z | ∃ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p), z = U.factorToCommon p x}
  have hT : T ⊆ (U.toCommon).range := by
    rintro _ ⟨p, x, rfl⟩
    exact ⟨_, U.toCommon_includeFraction p x⟩
  have hd : ∀ z ∈ T, qDeriv z ∈ (U.toCommon).range := by
    rintro _ ⟨p, x, rfl⟩
    rw [qDeriv_factorToCommon]
    exact ⟨_, U.toCommon_includeFraction p
      ⟨_, U.toAmbient.jackson_mem_Ef U.toric U.J p 0 x.2⟩⟩
  have hy : U.toCommon y ∈ Algebra.adjoin P[1] T :=
    (Subalgebra.mem_comap _ _ _).mp (Bf_mem_of_includeFraction U
      ((Algebra.adjoin P[1] T).comap U.toCommon)
      (fun p x => (Subalgebra.mem_comap _ _ _).mpr
        (Algebra.subset_adjoin ⟨p, x, U.toCommon_includeFraction p x⟩)) y)
  exact qDeriv_mem_adjoin T _ hT hd hy

/-- `∂(ψ^j(f)/t_j) = ([j]_q/t_j) T^{j−1} ψ^j(∂f)` is a polynomial. -/
private theorem qDeriv_frac_adams (U : ToricPresentation 1 S) (f : P[1]) {j : ℕ} (hj : 1 < j) :
    qDeriv (frac (U.toAmbient.lambda.adams j f) hj) ∈ (U.toCommon).range := by
  obtain ⟨r, hr⟩ : cycl j ∣ qInt j := by
    rw [qInt_eq_prod_cycl (by omega : 0 < j)]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self j (by omega)⟩)
  have hval : qDeriv (frac (U.toAmbient.lambda.adams j f) hj) =
      algebraMap P[1] (Localization (commonDenominators 1)) (MvPolynomial.C r *
        (MvPolynomial.X 0 ^ (j - 1) * U.toAmbient.lambda.adams j (jacksonPolynomial 0 f))) := by
    have hm : ((⟨algebraMap S P[1] (cycl j), cycl_mem_commonDenominators 1 hj⟩ :
        commonDenominators 1) : P[1]) = MvPolynomial.C (cycl j) := rfl
    rw [frac, qDeriv_mk, jacksonPolynomial_adams_general U.toAmbient U.toric 0 j (by omega), hr,
      map_mul, mul_assoc, mul_assoc, Localization.mk_eq_mk', ← hm,
      IsLocalization.mk'_mul_cancel_left]
  rw [hval]
  exact ⟨algebraMap P[1] _ _, AlgHom.commutes _ _⟩

end QDerivMemHelpers

/-- Paper: ADII §10.4.1, p. 36. `∂` preserves `B^Ad(P,J)`: for the new fractions
`∂(ψ^s(f)/t_s) = ([s]_q/t_s) T^{s−1} ψ^s(∂f)`, and Lemma 5.1.1 treats the primewise
factors. -/
theorem qDeriv_mem {U : ToricPresentation 1 S} (hU : IsPointPresentation U) {x}
    (hx : x ∈ U.enlarged .ad) : qDeriv x ∈ U.enlarged .ad := by
  let E' : Subalgebra P[1] (Localization (commonDenominators 1)) :=
    { toSubsemiring := (U.enlarged .ad).toSubsemiring
      algebraMap_mem' := fun b =>
        Algebra.subset_adjoin (Or.inl ⟨algebraMap P[1] _ b, AlgHom.commutes _ _⟩) }
  have hle : Algebra.adjoin S (Set.range (U.toCommon) ∪ U.generators .ad) ≤
      (Algebra.adjoin P[1] (Set.range (U.toCommon) ∪ U.generators .ad)).restrictScalars S :=
    Algebra.adjoin_le Algebra.subset_adjoin
  have hx' : x ∈ Algebra.adjoin P[1] (Set.range (U.toCommon) ∪ U.generators .ad) := hle hx
  have key : qDeriv x ∈ E' := by
    refine qDeriv_mem_adjoin _ E' (fun z hz => Algebra.subset_adjoin hz) ?_ hx'
    rintro z (⟨y, rfl⟩ | hz)
    · obtain ⟨w, hw⟩ := qDeriv_toCommon_mem U y
      exact Algebra.subset_adjoin (Or.inl ⟨w, hw⟩)
    · obtain ⟨f, -, j, hj, rfl⟩ := hz
      obtain ⟨w, hw⟩ := qDeriv_frac_adams U f hj.one_lt
      exact Algebra.subset_adjoin (Or.inl ⟨w, hw⟩)
  exact key

/-- Paper: ADII §10.4.1, p. 36. The Jackson derivative of `B^Ad(P,J)`. -/
def enlargedDeriv {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    U.enlarged .ad →ₗ[S] U.enlarged .ad :=
  qDeriv.restrict (p := (U.enlarged .ad).toSubmodule) (q := (U.enlarged .ad).toSubmodule)
    (fun _ hx => qDeriv_mem hU hx)

section TaylorHelpers

/-- A lifted map kills a fraction exactly when it kills the numerator. -/
private theorem lift_mk'_eq_zero_iff {A L T : Type*} [CommRing A] (M : Submonoid A) [CommRing L]
    [Algebra A L] [IsLocalization M L] [CommRing T] (g : A →+* T) (hg : ∀ y : M, IsUnit (g y))
    (b : A) (c : M) : IsLocalization.lift hg (IsLocalization.mk' L b c) = 0 ↔ g b = 0 := by
  rw [IsLocalization.lift_mk'_spec, mul_zero]

end TaylorHelpers

/-- Paper: ADII §10.4.1, p. 36. Rational Taylor order drops by at most one under `∂`:
`∂ F^{n+1} ⊂ F^n`. -/
theorem enlargedDeriv_Fν {U : ToricPresentation 1 S} (hU : IsPointPresentation U) {n : ℕ}
    {x : U.enlarged .ad} (hx : x ∈ U.Fν .ad (n + 1)) : enlargedDeriv hU x ∈ U.Fν .ad n := by
  rw [ToricPresentation.Fν, RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.mk'_surjective (commonDenominators 1)
    (x : Localization (commonDenominators 1))
  have hxv : (U.enlarged .ad).val.toRingHom x = IsLocalization.mk' _ b c := hbc.symm
  have hval : (U.enlarged .ad).val.toRingHom (enlargedDeriv hU x) =
      IsLocalization.mk' _ (jacksonPolynomial 0 b) c := by
    have hq : (U.enlarged .ad).val.toRingHom (enlargedDeriv hU x) =
        qDeriv (x : Localization (commonDenominators 1)) := rfl
    rw [hq, ← hbc, ← Localization.mk_eq_mk', qDeriv_mk, Localization.mk_eq_mk']
  rw [hxv, ToricPresentation.taylorExpansion, lift_mk'_eq_zero_iff] at hx
  rw [hval, ToricPresentation.taylorExpansion, lift_mk'_eq_zero_iff]
  obtain ⟨f, hf, -⟩ := U.toPresentation.exists_jacksonTrunc 0 n
  rw [← hf, hx, map_zero]

/-- Paper: ADII §10.4.1, p. 36. Consequently `∂ G^Ad_{n+1} ⊂ G^Ad_n`, as `d_n ∣ d_{n+1}`. -/
theorem enlargedDeriv_Gν {U : ToricPresentation 1 S} (hU : IsPointPresentation U) {n : ℕ}
    {x : U.enlarged .ad} (hx : x ∈ U.Gν .ad (n + 1)) : enlargedDeriv hU x ∈ U.Gν .ad n := by
  rw [ToricPresentation.Gν, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← Algebra.smul_def, map_smul, d_eq_prod, Finset.prod_range_succ, ← d_eq_prod, mul_smul,
    Algebra.smul_def, Algebra.smul_def]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (Ideal.mul_mem_left _ _ (enlargedDeriv_Fν hU hz))

section CompletedDerivHelpers

/-- An additive map lowering the level by one induces an additive map of limits. -/
private theorem exists_levelShift {A : Type} [CommRing A] (F : Masullo.System A) (D : A →+ A)
    (hD : ∀ n x, x ∈ F.level (n + 1) → D x ∈ F.level n) :
    ∃ δ : F.limit →+ F.limit, ∀ (y : F.limit) (n : ℕ) (a : A),
      Ideal.Quotient.mk _ a = y.val (n + 1) → (δ y).val n = Ideal.Quotient.mk _ (D a) := by
  have key : ∀ (n : ℕ) (a b : A),
      Ideal.Quotient.mk (F.level (n + 1)) a = Ideal.Quotient.mk (F.level (n + 1)) b →
      Ideal.Quotient.mk (F.level n) (D a) = Ideal.Quotient.mk (F.level n) (D b) := by
    intro n a b hab
    rw [Ideal.Quotient.eq] at hab ⊢
    rw [← map_sub]
    exact hD n _ hab
  choose lift hlift using fun (n : ℕ) (q : A ⧸ F.level n) => Ideal.Quotient.mk_surjective q
  have spec : ∀ (y : F.limit) (n : ℕ) (a : A), Ideal.Quotient.mk _ a = y.val (n + 1) →
      Ideal.Quotient.mk (F.level n) (D (lift (n + 1) (y.val (n + 1)))) =
        Ideal.Quotient.mk _ (D a) :=
    fun y n a ha => key n _ _ ((hlift _ _).trans ha.symm)
  have compat : ∀ y : F.limit,
      (fun n => Ideal.Quotient.mk (F.level n) (D (lift (n + 1) (y.val (n + 1))))) ∈ F.limit := by
    intro y
    unfold Masullo.System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk]
    exact (spec y n _ (((Ideal.Quotient.factor_mk _ _).symm.trans
      (congrArg _ (hlift (n + 1 + 1) (y.val (n + 1 + 1))))).trans
        (F.compat y (Nat.le_succ (n + 1))))).symm
  refine ⟨AddMonoidHom.mk' (fun y => ⟨_, compat y⟩) fun y y' => ?_, fun y n a ha => spec y n a ha⟩
  refine Subtype.ext (funext fun n => ?_)
  refine (spec (y + y') n (lift (n + 1) (y.val (n + 1)) + lift (n + 1) (y'.val (n + 1))) ?_).trans
    (by rw [map_add, map_add]; rfl)
  rw [map_add, hlift, hlift]
  rfl

/-- A continuous additive extension is determined levelwise. -/
private theorem levelShift_unique {A : Type} [CommRing A] (F : Masullo.System A)
    (δ' : F.limit →+ F.limit) (D : A → A) (h1 : ∀ x, δ' (F.of x) = F.of (D x))
    (h2 : ∀ (n : ℕ) (y : F.limit), y.val (n + 1) = 0 → (δ' y).val n = 0)
    (y : F.limit) (n : ℕ) (a : A) (ha : Ideal.Quotient.mk _ a = y.val (n + 1)) :
    (δ' y).val n = Ideal.Quotient.mk _ (D a) := by
  have h0 : (δ' (y - F.of a)).val n = 0 := by
    refine h2 n _ ?_
    have hs : (y - F.of a).val (n + 1) = y.val (n + 1) - Ideal.Quotient.mk _ a := rfl
    rw [hs, ha, sub_self]
  have hy : δ' y = δ' (y - F.of a) + F.of (D a) := by
    rw [← h1, ← map_add, sub_add_cancel]
  have hs : (δ' (y - F.of a) + F.of (D a)).val n =
      (δ' (y - F.of a)).val n + Ideal.Quotient.mk _ (D a) := rfl
  rw [hy, hs, h0, zero_add]

end CompletedDerivHelpers

/-- Paper: ADII §10.4.1, p. 36. `δ` is the continuous extension of `∂` to `D = B̂^Ad(P,J)`:
it extends `∂` and carries the kernel of level `n + 1` into the kernel of level `n`. -/
@[expose] def IsCompletedDeriv {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    (δ : (U.GνSystem .ad).limit →ₗ[S] (U.GνSystem .ad).limit) : Prop :=
  (∀ x, δ ((U.GνSystem .ad).of x) = (U.GνSystem .ad).of (enlargedDeriv hU x)) ∧
    ∀ (n : ℕ) (y : (U.GνSystem .ad).limit), y.val (n + 1) = 0 → (δ y).val n = 0

/-- Paper: ADII §10.4.1, p. 36. The differential `∂ : D → D dT` exists and is unique
(non-vacuity of `IsCompletedDeriv`). -/
theorem exists_completedDeriv {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    ∃! δ : (U.GνSystem .ad).limit →ₗ[S] (U.GνSystem .ad).limit, IsCompletedDeriv hU δ := by
  obtain ⟨δ, hδ⟩ := exists_levelShift (U.GνSystem .ad) (enlargedDeriv hU).toAddMonoidHom
    (fun n x hx => enlargedDeriv_Gν hU hx)
  have hval : ∀ (s : S) (y : (U.GνSystem .ad).limit) (m : ℕ),
      (s • y).val m = Ideal.Quotient.mk _ (algebraMap S (U.enlarged .ad) s) * y.val m :=
    fun s y m => by rw [Algebra.smul_def]; rfl
  have hsmul : ∀ (s : S) (y : (U.GνSystem .ad).limit), δ (s • y) = s • δ y := by
    intro s y
    refine Subtype.ext (funext fun n => ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
    have h1 := hδ (s • y) n (s • a) (by rw [hval, ← ha, Algebra.smul_def, map_mul])
    have h2 := hδ y n a ha
    rw [h1, hval, h2, LinearMap.toAddMonoidHom_coe, map_smul, Algebra.smul_def, map_mul]
  refine ⟨{ toFun := δ, map_add' := map_add δ, map_smul' := hsmul }, ⟨fun x => ?_, fun n y hy => ?_⟩,
    fun δ' hδ' => ?_⟩
  · exact Subtype.ext (funext fun n => hδ ((U.GνSystem .ad).of x) n x rfl)
  · exact (hδ y n 0 (by rw [map_zero, hy])).trans (by rw [map_zero, map_zero])
  · obtain ⟨h1, h2⟩ := hδ'
    refine LinearMap.ext fun y => Subtype.ext (funext fun n => ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
    exact (levelShift_unique (U.GνSystem .ad) δ'.toAddMonoidHom (enlargedDeriv hU) h1 h2
      y n a ha).trans (hδ y n a ha).symm

/-- Paper: ADII §10.4.1, p. 36. The differential of the relative complex `D → D dT`. -/
def completedDeriv {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    (U.GνSystem .ad).limit →ₗ[S] (U.GνSystem .ad).limit :=
  (exists_completedDeriv hU).exists.choose

/-- Paper: ADII §10.4.1, p. 36. `completedDeriv` is the continuous extension of `∂`. -/
theorem completedDeriv_spec {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    IsCompletedDeriv hU (completedDeriv hU) :=
  (exists_completedDeriv hU).exists.choose_spec

/-! ### The form and its primitive -/

/-- Paper: ADII §10.4.1, p. 36. A series `∑ x_j` with `x_j ∈ G_j` converges in the limit:
the partial sums are compatible. -/
theorem exists_seriesSum {A : Type} [CommRing A] (F : Masullo.System A) (x : ℕ → A)
    (hx : ∀ j, x j ∈ F.level j) :
    ∃! y : F.limit, ∀ n, y.val n = Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, x j) := by
  refine ⟨⟨fun n => Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, x j), ?_⟩, fun n => rfl,
    fun y hy => Subtype.ext (funext fun n => hy n)⟩
  unfold Masullo.System.limit
  rw [TauCeti.mem_ringTowerLimit]
  intro n
  rw [Masullo.System.step, Ideal.Quotient.factor_mk, Finset.sum_range_succ, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hx n), add_zero]

/-- Paper: ADII §10.4.1, p. 36. The sum of such a series. -/
def seriesSum {A : Type} [CommRing A] (F : Masullo.System A) (x : ℕ → A)
    (hx : ∀ j, x j ∈ F.level j) : F.limit :=
  (exists_seriesSum F x hx).exists.choose

/-- Paper: ADII §10.4.1, p. 36. The `n`-th residue of `∑ x_j` is the `n`-th partial sum. -/
theorem seriesSum_val {A : Type} [CommRing A] (F : Masullo.System A) (x : ℕ → A)
    (hx : ∀ j, x j ∈ F.level j) (n : ℕ) :
    (seriesSum F x hx).val n = Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, x j) :=
  (exists_seriesSum F x hx).exists.choose_spec n

/-- Paper: ADII §10.4.1, p. 36. The orders `m_j = 5·3^j`. -/
@[expose] def formOrder (j : ℕ) : ℕ := 5 * 3 ^ j

/-- Paper: ADII §10.4.1, p. 36. `m_j > 1`. -/
theorem one_lt_formOrder (j : ℕ) : 1 < formOrder j := by
  have := Nat.one_le_pow j 3 (by norm_num)
  unfold formOrder
  omega

section FormHelpers

/-- `h^j` has rational Taylor order at least `j`. -/
private theorem h_pow_mem_Fν {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (j : ℕ) :
    algebraMap S (U.enlarged ν) (h ^ j) ∈ U.Fν ν j := by
  rw [ToricPresentation.Fν, RingHom.mem_ker, RingHom.comp_apply]
  have h1 : (U.enlarged ν).val.toRingHom (algebraMap S (U.enlarged ν) (h ^ j)) =
      algebraMap P[e] (Localization (commonDenominators e)) (algebraMap S P[e] (h ^ j)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [h1, ToricPresentation.taylorExpansion, IsLocalization.lift_eq]
  have h2 : (Ideal.Quotient.mk (U.toPresentation.a ^ j)) (algebraMap S P[e] (h ^ j)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) j
  have h3 : U.toPresentation.toT j (algebraMap S P[e] (h ^ j)) =
      Algebra.TensorProduct.includeRight.toRingHom
        (Ideal.Quotient.mk (U.toPresentation.a ^ j) (algebraMap S P[e] (h ^ j))) := rfl
  rw [h3, h2, map_zero]
  rfl

end FormHelpers

/-- Paper: ADII §10.4.1, p. 36. `z_m = T^m/t_m ∈ B^Ad(P,J)` for `m > 1`. -/
theorem frac_mem_enlarged {U : ToricPresentation 1 S} (hU : IsPointPresentation U) {m : ℕ}
    (hm : 1 < m) : frac (MvPolynomial.X 0 ^ m) hm ∈ U.enlarged .ad := by
  have hX : (MvPolynomial.X 0 : P[1]) ∈ U.J := by
    rw [hU.J_eq]
    exact Ideal.mem_span_singleton_self _
  have hadams : U.toAmbient.lambda.adams m (MvPolynomial.X 0) = MvPolynomial.X 0 ^ m :=
    toric_adams_X U.toAmbient U.toric 0 m (by omega)
  by_cases hpp : IsPrimePow m
  · have hr := U.adams_frac_mem_range hX hpp
    rw [hadams] at hr
    exact Algebra.subset_adjoin (Or.inl hr)
  · have h2 : TwoPrimes m := by
      have h1 : m.primeFactors.card ≠ 1 :=
        fun hc => hpp (isPrimePow_iff_card_primeFactors_eq_one.mpr hc)
      have h0 : m.primeFactors.card ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact Nat.nonempty_primeFactors.mpr hm
      unfold TwoPrimes
      omega
    exact Algebra.subset_adjoin (Or.inr ⟨MvPolynomial.X 0, hX, m, h2, by rw [hadams]⟩)

/-- Paper: ADII §10.4.1, p. 36. The element `z_m = T^m/t_m` of `B^Ad(P,J)`. -/
@[expose] def z {U : ToricPresentation 1 S} (hU : IsPointPresentation U) {m : ℕ} (hm : 1 < m) :
    U.enlarged .ad :=
  ⟨frac (MvPolynomial.X 0 ^ m) hm, frac_mem_enlarged hU hm⟩

/-- Paper: ADII §10.4.1, p. 36. A polynomial as an element of `B^Ad(P,J)`. -/
@[expose] def ofP (U : ToricPresentation 1 S) (f : P[1]) : U.enlarged .ad :=
  U.toEnlarged .ad (algebraMap P[1] (U.toAmbient.Bf U.J) f)

/-- Paper: ADII Theorem 10.4.2, p. 36. The `j`-th summand `h^j d_j T^{m_j−1} z_{m_j}` of
`ω/dT`. -/
@[expose] def formTerm {U : ToricPresentation 1 S} (hU : IsPointPresentation U) (j : ℕ) :
    U.enlarged .ad :=
  algebraMap S (U.enlarged .ad) (h ^ j * d j) * ofP U (MvPolynomial.X 0 ^ (formOrder j - 1)) *
    z hU (one_lt_formOrder j)

/-- Paper: ADII Theorem 10.4.2 (proof), p. 36. The `j`-th summand belongs to `G_j`, since
`h^j ∈ F^j`. -/
theorem formTerm_mem {U : ToricPresentation 1 S} (hU : IsPointPresentation U) (j : ℕ) :
    formTerm hU j ∈ U.Gν .ad j := by
  rw [formTerm, mul_comm (h ^ j) (d j), map_mul, mul_assoc, mul_assoc, ToricPresentation.Gν]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (Ideal.mul_mem_right _ _ (h_pow_mem_Fν U .ad j))

/-- Paper: ADII Theorem 10.4.2 (proof), p. 36. Re-indexed from `j = 1`, the summands
`x_j = formTerm (j+1)` lie in `G_j`. -/
theorem formTerm_succ_mem {U : ToricPresentation 1 S} (hU : IsPointPresentation U) (j : ℕ) :
    formTerm hU (j + 1) ∈ (U.GνSystem .ad).level j :=
  U.Gν_antitone .ad (Nat.le_succ j) (formTerm_mem hU (j + 1))

/-- Paper: ADII Equation (10.4.4), p. 36. The coefficient of `dT` in
`ω = ∑_{j ≥ 1} h^j d_j T^{m_j−1} z_{m_j} dT`, a factorially convergent series in `D`. -/
@[expose] def form {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    (U.GνSystem .ad).limit :=
  seriesSum (U.GνSystem .ad) (fun j => formTerm hU (j + 1)) (formTerm_succ_mem hU)

/-- Paper: ADII §10.4.1, p. 36. The multiplicative set `W ⊂ S` generated by the `[r]_q`,
`r ≥ 1`. -/
@[expose] def qIntegers : Submonoid S := Submonoid.closure (Set.range fun r : ℕ => qInt (r + 1))

section FormArithmetic

private theorem formOrder_not_primePow (j : ℕ) : ¬ IsPrimePow (formOrder (j + 1)) := by
  have hd : 15 ∣ formOrder (j + 1) := by
    refine ⟨3 ^ j, ?_⟩
    rw [formOrder, pow_succ]
    ring
  intro hp
  have h15 := isPrimePow_iff_card_primeFactors_eq_one.mp (hp.dvd hd (by decide))
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors Nat.prime_three, Nat.Prime.primeFactors (by decide : Nat.Prime 5)] at h15
  exact absurd h15 (by decide)

private theorem eval_qInt_one (n : ℕ) : (qInt n).eval 1 = n := by
  rw [qInt_eq_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

/-- The factors at 2, 5 and the first j powers of 3 account for the whole
value at 1, and their degrees fit in the available power of T. -/
private theorem primitive_indices (j : ℕ) :
    ∃ t : Finset ℕ, t ⊆ (2 * formOrder j).divisors.erase 1 ∧
      ∑ i ∈ t, i ≤ 2 * formOrder j ∧ (∏ i ∈ t, cycl i).eval 1 = ↑(2 * formOrder j) := by
  induction j with
  | zero =>
    refine ⟨{2, 5}, ?_, ?_, ?_⟩
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      norm_num [Finset.mem_erase, Nat.mem_divisors, formOrder]
    · norm_num [formOrder]
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      norm_num [formOrder, cycl, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime]
  | succ j ih =>
    obtain ⟨t, ht, hsum, heval⟩ := ih
    have he : 2 * formOrder (j + 1) = 2 * formOrder j * 3 := by
      rw [formOrder, formOrder, pow_succ]
      ring
    have hn : 3 ^ (j+1) ∉ t := by
      intro hmem
      have hd := (Nat.mem_divisors.mp (Finset.mem_erase.mp (ht hmem)).2).1
      rw [pow_succ', formOrder, ← mul_assoc] at hd
      exact absurd (Nat.dvd_of_mul_dvd_mul_right (by positivity) hd) (by decide)
    have hl : 1 < 3 ^ (j+1) := Nat.one_lt_pow (by omega) (by decide)
    refine ⟨insert (3 ^ (j+1)) t, ?_, ?_, ?_⟩
    · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hl.ne', ?_⟩, ?_⟩
      · rw [Nat.mem_divisors, formOrder]
        exact ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _, by positivity⟩
      · rw [he]
        exact ht.trans (Finset.erase_subset_erase _ (Nat.divisors_subset_of_dvd
          (by have := one_lt_formOrder j; omega) (dvd_mul_right _ _)))
    · rw [Finset.sum_insert hn, he, pow_succ]
      unfold formOrder at *
      omega
    · rw [Finset.prod_insert hn, Polynomial.eval_mul, heval, cycl,
        Polynomial.eval_one_cyclotomic_prime_pow, he]
      push_cast
      ring

local notation "L" => Localization (commonDenominators 1)
local notation "T" => (MvPolynomial.X 0 : P[1])

private theorem ofP_val (U : ToricPresentation 1 S) (p : P[1]) :
    (ofP U p : L) = algebraMap P[1] L p :=
  U.toCommon.commutes p

private theorem z_clear {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    {m : ℕ} (hm : 1 < m) : cycl m • z hU hm = ofP U (T ^ m) := by
  apply Subtype.ext
  rw [ofP_val, Algebra.smul_def]
  change algebraMap S L (cycl m) * frac (T ^ m) hm = _
  rw [IsScalarTower.algebraMap_apply S P[1] L, frac, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' _ _ ⟨_, cycl_mem_commonDenominators 1 hm⟩

private theorem ofP_mul (U : ToricPresentation 1 S) (p q : P[1]) :
    ofP U p * ofP U q = ofP U (p * q) := by
  rw [ofP, ofP, ofP, map_mul, map_mul]

private theorem cycl_unit_common {i : ℕ} (hi : 1 < i) :
    IsUnit (algebraMap S L (cycl i)) := by
  rw [IsScalarTower.algebraMap_apply S P[1] L]
  exact IsLocalization.map_units L (⟨_, cycl_mem_commonDenominators 1 hi⟩ :
    commonDenominators 1)

private theorem primitive_product {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    (t : Finset ℕ) (ht : ∀ i ∈ t, 1 < i) :
    ∃ b : U.enlarged .ad, (∏ i ∈ t, cycl i) • b = ofP U (T ^ ∑ i ∈ t, i) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨ofP U (T ^ 0), ?_⟩
    rw [Finset.prod_empty, Finset.sum_empty, one_smul]
  | @insert i t hi ih =>
    obtain ⟨b, hb⟩ := ih fun k hk => ht k (Finset.mem_insert_of_mem hk)
    refine ⟨z hU (ht i (Finset.mem_insert_self ..)) * b, ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_smul, ← mul_smul_comm, hb,
      ← smul_mul_assoc, z_clear, ofP_mul, pow_add]

private theorem cancel_common {U : ToricPresentation 1 S} {a : S}
    (ha : IsUnit (algebraMap S L a)) {x y : U.enlarged .ad}
    (he : a • x = a • y) : x = y := by
  rw [Algebra.smul_def, Algebra.smul_def] at he
  exact Subtype.ext (ha.mul_right_inj.mp (congrArg Subtype.val he))

private theorem deriv_power {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    (n : ℕ) : enlargedDeriv hU (ofP U (T ^ n)) = qInt n • ofP U (T ^ (n-1)) := by
  apply Subtype.ext
  rw [Algebra.smul_def]
  change qDeriv (ofP U (T ^ n) : L) = algebraMap S L (qInt n) * (ofP U (T ^ (n-1)) : L)
  rw [ofP_val, ofP_val, qDeriv_algebraMap, jacksonPolynomial_X_pow, map_mul,
    IsScalarTower.algebraMap_apply S P[1] L]
  rfl

/-- Clear the non-unit part of the denominator inside the fractional algebra.
The derivative identity is checked there, before passing to either completion. -/
private theorem primitive_clear {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    (j : ℕ) :
    let m := formOrder (j + 1)
    ∃ a c : S, ∃ b : U.enlarged .ad, c.eval 1 = 1 ∧ cycl m * qInt (2*m) = a * c ∧
      a • b = ofP U (T ^ (2*m)) ∧
      enlargedDeriv hU b = c • (ofP U (T ^ (m-1)) * z hU (one_lt_formOrder (j+1))) := by
  let m := formOrder (j + 1)
  have hm : 1 < m := one_lt_formOrder _
  obtain ⟨t, ht, hs, hev⟩ := primitive_indices (j + 1)
  have ht' (i : ℕ) (hi : i ∈ t) : 1 < i := by
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp (ht hi)
    have := Nat.pos_of_mem_divisors hd
    omega
  let a := ∏ i ∈ t, cycl i
  have ha : IsUnit (algebraMap S L a) := by
    dsimp only [a]
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun i hi => cycl_unit_common (ht' i hi)
  obtain ⟨b, hb⟩ := primitive_product hU t ht'
  have hdiv : a ∣ qInt (2*m) := by
    rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ ht
  obtain ⟨r, hr⟩ := hdiv
  have hr1 : r.eval 1 = 1 := by
    have e := congrArg (Polynomial.eval 1) hr
    rw [eval_qInt_one, Polynomial.eval_mul, show a.eval 1 = ↑(2*m) from hev] at e
    exact mul_left_cancel₀ (by positivity : (↑(2*m) : ℤ) ≠ 0) (e.symm.trans (mul_one _).symm)
  let y := b * ofP U (T ^ (2*m - ∑ i ∈ t, i))
  have hy : a • y = ofP U (T ^ (2*m)) := by
    dsimp only [y]
    rw [← smul_mul_assoc, show a • b = _ from hb, ofP_mul, ← pow_add,
      Nat.add_sub_of_le hs]
  refine ⟨a, cycl m * r, y, ?_, ?_, hy, ?_⟩
  · rw [Polynomial.eval_mul, hr1, mul_one]
    exact Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega : m ≠ 1)
      (formOrder_not_primePow j)
  · rw [hr, mul_left_comm]
  · apply cancel_common ha
    rw [← map_smul, hy, deriv_power, hr, mul_smul, mul_comm (cycl m), mul_smul,
      ← mul_smul_comm, z_clear, ofP_mul, ← pow_add, show m - 1 + m = 2*m - 1 by omega]

end FormArithmetic

section FormOrbit

open TauCeti

private theorem form_orbit_qInt {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  have key : ∀ j, (φ : P → P)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]
  rw [← hφ, key, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]

/-- The quotient rule clears `δₚ(x)` with `s ^ p * φₚ(s)` when `s * x = a`. -/
private theorem form_delta_clear {P A : Type*} [CommRing P] [CommRing A]
    {p : ℕ} [Fact p.Prime] [DeltaRing p P] [DeltaRing p A] {f : P →+* A}
    (hf : DeltaRing.IsDeltaMap p f) {s a : P} {x : A} (h : f s * x = f a) :
    f (s ^ p * DeltaRing.frobenius p P s) * DeltaRing.delta p x =
      f (s ^ p * DeltaRing.delta p a - a ^ p * DeltaRing.delta p s) := by
  rw [map_mul, hf.map_frobenius, map_sub, map_mul, map_mul, hf.map_delta, hf.map_delta,
    map_pow, map_pow, ← h, DeltaRing.frobenius_apply, DeltaRing.delta_mul, mul_pow]
  ring

variable {P : Type*} [CommRing P] [Algebra S P]

/-- The denominators from the Frobenius orbit alone, before rationalization. -/
private def form_orbit (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem form_orbit_stable (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] :
    letI := L.deltaRing p
    form_orbit L p ≤ (form_orbit L p).comap (DeltaRing.frobenius p.val P) := by
  let := L.deltaRing p
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submonoid.mem_comap.mpr
  apply Submonoid.subset_closure
  refine ⟨j + 1, ?_⟩
  have hfrob (x : P) : DeltaRing.frobenius p.val P x = L.lambda.adams p.val x :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) x).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
  exact (Function.iterate_succ_apply' _ _ _).trans (hfrob _).symm

/-- Clear each primewise generator before specializing. In particular no
integer denominator is needed, even at the prime 2. -/
private theorem clear_iterate (L : Ambient P) (p : Nat.Primes) (y : P) (j : ℕ) :
    ∃ s ∈ form_orbit L p, ∃ a : P,
      algebraMap P (Localization (L.denoms p)) s * L.fractionIterate p y j =
        algebraMap P _ a := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  induction j with
  | zero =>
    let b : L.denoms p := ⟨algebraMap S P (qInt p.val),
      (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
        (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    refine ⟨b.val, Submonoid.subset_closure ⟨0, rfl⟩, L.lambda.adams p.val y, ?_⟩
    exact (congrArg (algebraMap P (Localization (L.denoms p)) b.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val y) b)).trans
        (IsLocalization.mk'_spec' _ _ b)
  | succ j ih =>
    obtain ⟨s, hs, a, ha⟩ := ih
    refine ⟨_, (form_orbit L p).mul_mem ((form_orbit L p).pow_mem hs p.val)
      (form_orbit_stable L p hs), ?_⟩
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    exact ⟨_, form_delta_clear (L.localizationCoeff_isDeltaMap p) ha⟩

end FormOrbit

section FormTest

local notation "L" => Localization (commonDenominators 1)
local notation "T" => (MvPolynomial.X 0 : P[1])

variable {K : Type} [Field K] {m : ℕ} {φ : S →+* K}

/-- The specialization data used at the single weight 2m−1. -/
private structure FormTest (φ : S →+* K) (m : ℕ) : Prop where
  large : 1 < m
  mixed : ¬ IsPrimePow m
  order : IsPrimitiveRoot (φ Polynomial.X) m
  two : (2 : K) = 0
  root : φ (cycl m) = 0

private theorem cycl_dvd_qInt {n : ℕ} (hn : 1 < n) : cycl n ∣ qInt n := by
  rw [qInt_eq_prod_cycl (by omega)]
  exact Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩)

private theorem FormTest.order_dvd (H : FormTest φ m) {n : ℕ} (hn : φ (qInt n) = 0) :
    m ∣ n := by
  apply (H.order.pow_eq_one_iff_dvd n).mp
  have he := congrArg φ (mul_geom_sum (Polynomial.X : S) n)
  rw [← qInt_eq_sum, map_mul, hn, mul_zero, map_sub, map_one, map_pow] at he
  exact sub_eq_zero.mp he.symm

private theorem FormTest.cycl_dvd (H : FormTest φ m) {n : ℕ} (hn : 1 < n)
    (hz : φ (cycl n) = 0) : m ∣ n := by
  obtain ⟨r, hr⟩ := cycl_dvd_qInt hn
  exact H.order_dvd (by rw [hr, map_mul, hz, zero_mul])

private theorem FormTest.double (H : FormTest φ m) :
    ∃ r : S, qInt (2*m) = cycl m * r ∧ φ r = 0 := by
  obtain ⟨r, hr⟩ := cycl_dvd_qInt H.large
  refine ⟨r * (1 + Polynomial.X ^ m), ?_, ?_⟩
  · rw [mul_comm 2 m, ← qInt_mul_geom, hr, mul_assoc, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one]
  · rw [map_mul, map_add, map_one, map_pow, H.order.pow_eq_one, one_add_one_eq_two,
      H.two, mul_zero]

/-- Through degree 2m only the factors at m and 2m can vanish. Their
numerators cost m and 2m powers of T respectively. -/
private def allowedDenom (φ : S →+* K) (m n : ℕ) (b : S) : Prop :=
  n ≤ 2*m → ∃ u : S, φ u ≠ 0 ∧
    (b = u ∨ (m ≤ n ∧ b = u * cycl m) ∨
      (2*m ≤ n ∧ (b = u * cycl m ^ 2 ∨ b = u * cycl (2*m))))

private theorem allowed_regular {b : S} (hb : φ b ≠ 0) (m n : ℕ) : allowedDenom φ m n b :=
  fun _ => ⟨b, hb, Or.inl rfl⟩

private theorem allowed_mul {i j : ℕ} {a b : S} (hm : 1 < m)
    (ha : allowedDenom φ m i a) (hb : allowedDenom φ m j b) :
    allowedDenom φ m (i+j) (a*b) := by
  intro hij
  obtain ⟨u, hu, h₁⟩ := ha (by omega)
  obtain ⟨v, hv, h₂⟩ := hb (by omega)
  refine ⟨u*v, by rw [map_mul]; exact mul_ne_zero hu hv, ?_⟩
  rcases h₁ with rfl | ⟨hi, rfl⟩ | ⟨hi, h⟩ <;>
    rcases h₂ with rfl | ⟨hj, rfl⟩ | ⟨hj, h'⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨by omega, by ring⟩)
  · exact Or.inr (Or.inr ⟨by omega, by rcases h' with rfl | rfl <;> [left; right] <;> ring⟩)
  · exact Or.inr (Or.inl ⟨by omega, by ring⟩)
  · exact Or.inr (Or.inr ⟨by omega, Or.inl (by ring)⟩)
  · omega
  · exact Or.inr (Or.inr ⟨by omega, by rcases h with rfl | rfl <;> [left; right] <;> ring⟩)
  · omega
  · omega

private theorem FormTest.allowed_cycl (H : FormTest φ m) {n : ℕ} (hn : 1 < n) :
    allowedDenom φ m n (cycl n) := by
  by_cases hz : φ (cycl n) = 0
  · intro hle
    refine ⟨1, by rw [map_one]; exact one_ne_zero, ?_⟩
    obtain ⟨k, hk⟩ := H.cycl_dvd hn hz
    have hm := H.large
    have hk' : k ≤ 2 := Nat.le_of_mul_le_mul_left
      (by rw [← hk, mul_comm]; exact hle) (by omega : 0 < m)
    interval_cases k
    · simp only [mul_zero] at hk
      omega
    · rw [mul_one] at hk
      exact Or.inr (Or.inl ⟨hk.ge, by rw [hk, one_mul]⟩)
    · rw [mul_comm] at hk
      exact Or.inr (Or.inr ⟨hk.ge, Or.inr (by rw [hk, one_mul])⟩)
  exact allowed_regular hz _ _

private def testMonomials (H : FormTest φ m) : Submonoid L where
  carrier := {x | ∃ (n : ℕ) (b : S), IsUnit (algebraMap S L b) ∧
    b • x = algebraMap P[1] L (T ^ n) ∧ allowedDenom φ m n b}
  one_mem' := ⟨0, 1, by rw [map_one]; exact isUnit_one,
    by rw [pow_zero, map_one, one_smul], allowed_regular (by rw [map_one]; exact one_ne_zero) _ _⟩
  mul_mem' := by
    rintro x y ⟨i, a, ha, hx, ha'⟩ ⟨j, b, hb, hy, hb'⟩
    refine ⟨i+j, a*b, by rw [map_mul]; exact ha.mul hb, ?_, allowed_mul H.large ha' hb'⟩
    rw [pow_add, map_mul, ← hx, ← hy, mul_smul, ← mul_smul_comm, smul_mul_assoc]

private def testAlgebra (H : FormTest φ m) : Subalgebra S L :=
  Algebra.adjoin S (testMonomials H : Set L)

private theorem FormTest.poly (H : FormTest φ m) (p : P[1]) :
    algebraMap P[1] L p ∈ testAlgebra H := by
  have ht : algebraMap P[1] L T ∈ testAlgebra H := by
    refine Algebra.subset_adjoin (show _ ∈ testMonomials H from ⟨1, 1, ?_, ?_, ?_⟩)
    · rw [map_one]; exact isUnit_one
    · rw [one_smul, pow_one]
    · exact allowed_regular (by rw [map_one]; exact one_ne_zero) _ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul, Subsingleton.elim i 0]
    exact mul_mem ha ht

private theorem FormTest.adams_frac (H : FormTest φ m) {U : ToricPresentation 1 S}
    (hU : IsPointPresentation U) {f : P[1]} (hf : f ∈ U.J) {n : ℕ} (hn : 1 < n) :
    frac (U.toAmbient.lambda.adams n f) hn ∈ testAlgebra H := by
  rw [hU.J_eq, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have he : U.toAmbient.lambda.adams n (T*a) =
      T ^ n * U.toAmbient.lambda.adams n a := by
    rw [← U.toAmbient.special.coe_adamsRingHom (by omega : n ≠ 0), map_mul,
      U.toAmbient.special.coe_adamsRingHom, toric_adams_X _ U.toric _ _ (by omega)]
  have hz : frac (T^n) hn ∈ testAlgebra H := by
    refine Algebra.subset_adjoin (show _ ∈ testMonomials H from
      ⟨n, cycl n, cycl_unit_common hn, ?_, H.allowed_cycl hn⟩)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S P[1] L, frac, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' _ _ ⟨_, cycl_mem_commonDenominators 1 hn⟩
  rw [he, mul_comm (T ^ n), frac, Localization.mk_eq_mk',
    ← IsLocalization.mul_mk'_eq_mk'_of_mul]
  rw [frac, Localization.mk_eq_mk'] at hz
  exact mul_mem (H.poly _) hz

private theorem FormTest.orbit_inverse (H : FormTest φ m) (U : ToricPresentation 1 S)
    (p : Nat.Primes) {s : P[1]} (hs : s ∈ form_orbit U.toAmbient p) :
    ∃ t ∈ testAlgebra H, algebraMap P[1] L s * t = 1 := by
  induction hs using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, by rw [map_one, mul_one]⟩
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨t, ht, he⟩ := h₁
    obtain ⟨v, hv, hv'⟩ := h₂
    exact ⟨t * v, mul_mem ht hv, by rw [map_mul, mul_mul_mul_comm, he, hv', one_mul]⟩
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    dsimp only
    rw [form_orbit_qInt U.toAmbient p j, ← IsScalarTower.algebraMap_apply]
    have hp : IsPrimePow (p.val ^ (j+1)) :=
      (isPrimePow_nat_iff _).mpr ⟨p.val, j+1, p.property, by omega, rfl⟩
    have hn : φ (cycl (p.val ^ (j+1))) ≠ 0 :=
      fun he => H.mixed (hp.dvd (H.cycl_dvd hp.one_lt he) H.large.ne')
    have hu := cycl_unit_common hp.one_lt
    obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨t, Algebra.subset_adjoin (show t ∈ testMonomials H from
      ⟨0, _, hu, ?_, allowed_regular hn _ _⟩), ht⟩
    rw [Algebra.smul_def, ht, pow_zero, map_one]

private theorem FormTest.prime_factor (H : FormTest φ m) (U : ToricPresentation 1 S)
    (p : Nat.Primes) (x : U.toAmbient.Ef U.J p) :
    U.factorToCommon p x ∈ testAlgebra H := by
  have hmap (a : P[1]) : U.factorToCommon p
      (algebraMap P[1] (Localization (U.toAmbient.denoms p)) a) = algebraMap P[1] L a := by
    rw [ToricPresentation.factorToCommon, IsLocalization.map_eq, RingHom.id_apply]
  obtain ⟨x, hx⟩ := x
  change U.factorToCommon p x ∈ _
  induction hx using Algebra.adjoin_induction with
  | algebraMap r => rw [hmap]; exact H.poly r
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | mem b hb =>
    obtain ⟨y, -, j, rfl⟩ := hb
    obtain ⟨s, hs, a, ha⟩ := clear_iterate U.toAmbient p y j
    obtain ⟨t, ht, he⟩ := H.orbit_inverse U p hs
    have hc := congrArg (U.factorToCommon p) ha
    rw [map_mul, hmap, hmap] at hc
    have hmem := mul_mem ht (H.poly a)
    rwa [← hc, ← mul_assoc, mul_comm t, he, one_mul] at hmem

private theorem FormTest.enlarged (H : FormTest φ m) {U : ToricPresentation 1 S}
    (hU : IsPointPresentation U) : U.enlarged .ad ≤ testAlgebra H := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨b, rfl⟩ | ⟨f, hf, j, hj, rfl⟩)
  · let A : Subalgebra P[1] L :=
      { (testAlgebra H).toSubsemiring with algebraMap_mem' := H.poly }
    refine Bf_mem_of_includeFraction U (A.comap U.toCommon) ?_ b
    intro p x
    rw [Subalgebra.mem_comap, ToricPresentation.toCommon_includeFraction]
    exact H.prime_factor U p x
  · exact H.adams_frac hU hf hj.one_lt

/- We only need the coefficient of T^(2m−1), multiplied by t_m, from the
specialization on p. 36. We work at level 2m so that [2m]_q kills the
ambiguity in a representative after applying this coefficient test. -/

private theorem scalar_injective : Function.Injective (algebraMap S L) := by
  have hinj : Function.Injective (algebraMap S P[1]) := MvPolynomial.C_injective _ _
  have hreg : commonDenominators 1 ≤ nonZeroDivisors P[1] := by
    apply Submonoid.closure_le.mpr
    rintro x (⟨j, -, rfl⟩ | ⟨n, hn, rfl⟩)
    · refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
      exact Polynomial.cyclotomic_ne_zero j ℤ (hinj (h0.trans (map_zero _).symm))
    · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [IsScalarTower.algebraMap_eq S P[1] L]
  exact (IsLocalization.injective L hreg).comp hinj

/-- Scalars vanishing under specialization, with denominators regular at φ. -/
private def vanishing (φ : S →+* K) : Submodule S L where
  carrier := {x | ∃ u a : S, φ u ≠ 0 ∧ φ a = 0 ∧ u • x = algebraMap S L a}
  zero_mem' := ⟨1, 0, by rw [map_one]; exact one_ne_zero, map_zero _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨u, a, hu, ha, hx⟩ ⟨v, b, hv, hb, hy⟩
    refine ⟨u*v, v*a + u*b, by rw [map_mul]; exact mul_ne_zero hu hv, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, ha, hb, mul_zero, mul_zero, zero_add]
    · rw [smul_add, mul_smul, mul_smul, smul_comm u v x, hx, hy, Algebra.smul_def,
        Algebra.smul_def, map_add, map_mul, map_mul]
  smul_mem' := by
    rintro c x ⟨u, a, hu, ha, hx⟩
    refine ⟨u, c*a, hu, by rw [map_mul, ha, mul_zero], ?_⟩
    rw [smul_comm, hx, Algebra.smul_def, map_mul]

private theorem not_vanishing {a : S} (ha : φ a ≠ 0) : algebraMap S L a ∉ vanishing φ := by
  rintro ⟨u, b, hu, hb, he⟩
  rw [Algebra.smul_def, ← map_mul] at he
  rw [← scalar_injective he, map_mul] at hb
  exact mul_ne_zero hu ha hb

/-- The critical coefficient is killed by differentiation. In the double
pole case the remaining factor is divisible by 1 + q^m, zero at φ. -/
private theorem FormTest.residual (H : FormTest φ m) {b : S} {n : ℕ}
    (hb : allowedDenom φ m n b) (hn : n ≤ 2*m) :
    ∃ u a : S, φ u ≠ 0 ∧ φ a = 0 ∧ u * (cycl m * qInt (2*m)) = b * a := by
  obtain ⟨u, hu, hu'⟩ := hb hn
  obtain ⟨r, hr, hr'⟩ := H.double
  rcases hu' with rfl | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  · exact ⟨b, cycl m * qInt (2*m), hu, by rw [map_mul, H.root, zero_mul], rfl⟩
  · exact ⟨u, qInt (2*m), hu, by rw [hr, map_mul, hr', mul_zero], (mul_assoc ..).symm⟩
  · exact ⟨u, r, hu, hr', by rw [hr]; ring⟩
  · obtain ⟨v, hv⟩ := cycl_dvd_qInt (by have := H.large; omega : 1 < 2*m)
    exact ⟨u, cycl m * v, hu, by rw [map_mul, H.root, zero_mul], by rw [hv]; ring⟩

private theorem FormTest.vanish_map (H : FormTest φ m) (f : L →ₗ[S] L)
    (hf : ∀ n : ℕ, f (algebraMap P[1] L (T ^ n)) = 0 ∨
      (n ≤ 2*m ∧ f (algebraMap P[1] L (T ^ n)) = algebraMap S L (cycl m * qInt (2*m))))
    {x : L} (hx : x ∈ testAlgebra H) : f x ∈ vanishing φ := by
  change x ∈ (Algebra.adjoin S (testMonomials H : Set L)).toSubmodule at hx
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨n, b, hu, he, hb⟩ := (show x ∈ testMonomials H from hx)
    have hbx := (map_smul f b x).symm.trans (congrArg f he)
    rcases hf n with h0 | ⟨hn, hn'⟩
    · rw [h0, Algebra.smul_def] at hbx
      rw [hu.mul_right_inj.mp (hbx.trans (mul_zero _).symm)]
      exact zero_mem _
    obtain ⟨u, a, hu', ha, hua⟩ := H.residual hb hn
    refine ⟨u, a, hu', ha, hu.mul_right_inj.mp ?_⟩
    rw [← Algebra.smul_def, smul_comm b u, hbx, hn', Algebra.smul_def, ← map_mul,
      hua, map_mul]

/-- Extract a single T-coefficient, using scalar localization. -/
private def weightCoeff (n : ℕ) : L →ₗ[S] L := by
  have := isLocalizedModule_common 1
  let f := (IsScalarTower.toAlgHom S P[1] L).toLinearMap
  exact IsLocalizedModule.map scalarDenominators f f
    ((Algebra.linearMap S P[1]).comp (MvPolynomial.lcoeff S (Finsupp.single 0 n)))

private theorem weightCoeff_power (i n : ℕ) :
    weightCoeff i (algebraMap P[1] L (T ^ n)) = if n = i then 1 else 0 := by
  have := isLocalizedModule_common 1
  let f := (IsScalarTower.toAlgHom S P[1] L).toLinearMap
  let g : P[1] →ₗ[S] P[1] :=
    (Algebra.linearMap S P[1]).comp (MvPolynomial.lcoeff S (Finsupp.single 0 i))
  change IsLocalizedModule.map scalarDenominators f f g (f (T ^ n)) = _
  rw [IsLocalizedModule.map_apply]
  change algebraMap P[1] L (algebraMap S P[1] ((T ^ n).coeff (Finsupp.single 0 i))) = _
  simp only [MvPolynomial.coeff_X_pow, Finsupp.unique_single_eq_iff]
  split <;> simp only [map_zero, map_one]

private def weightTest (m : ℕ) : L →ₗ[S] L := cycl m • weightCoeff (2*m-1)

private theorem FormTest.deriv_zero (H : FormTest φ m) {x : L} (hx : x ∈ testAlgebra H) :
    weightTest m (qDeriv x) ∈ vanishing φ := by
  refine H.vanish_map ((weightTest m).comp qDeriv) ?_ hx
  intro n
  have hm := H.large
  rw [LinearMap.comp_apply, qDeriv_algebraMap, jacksonPolynomial_X_pow, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
    weightTest, LinearMap.smul_apply, map_smul, weightCoeff_power]
  split
  · have : n = 2*m := by omega
    exact Or.inr ⟨by omega, by rw [this, ← mul_smul, Algebra.smul_def, mul_one]⟩
  · exact Or.inl (by rw [smul_zero, smul_zero])

private theorem FormTest.level_zero (H : FormTest φ m) {x : L} (hx : x ∈ testAlgebra H) :
    weightTest m (qInt (2*m) • x) ∈ vanishing φ := by
  rw [map_smul]
  refine H.vanish_map (qInt (2*m) • weightTest m) ?_ hx
  intro n
  simp only [weightTest, LinearMap.smul_apply, weightCoeff_power]
  split
  · exact Or.inr ⟨by omega, by rw [← mul_smul, mul_comm, Algebra.smul_def, mul_one]⟩
  · exact Or.inl (by rw [smul_zero, smul_zero])

variable {U : ToricPresentation 1 S}

private theorem weight_z (hU : IsPointPresentation U) (i : ℕ) {n : ℕ} (hn : 1 < n) :
    weightTest i ((ofP U (T ^ (n-1)) * z hU hn : U.enlarged .ad) : L) =
      if n = i then 1 else 0 := by
  let y := ofP U (T ^ (n-1)) * z hU hn
  have he : cycl n • y = ofP U (T ^ (2*n-1)) := by
    dsimp only [y]
    rw [← mul_smul_comm, z_clear, ofP_mul, ← pow_add, show n-1+n = 2*n-1 by omega]
  have hval : cycl n • (y : L) = algebraMap P[1] L (T ^ (2*n-1)) :=
    (map_smul (U.enlarged .ad).val (cycl n) y).symm.trans
      ((congrArg Subtype.val he).trans (ofP_val _ _))
  have hw := congrArg (weightCoeff (2*i-1)) hval
  rw [map_smul, weightCoeff_power] at hw
  change cycl i • weightCoeff (2*i-1) (y : L) = _
  by_cases hni : n = i
  · subst i
    rw [hw, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hni]
    rw [ite_eq_right (by omega : 2*n-1 ≠ 2*i-1), Algebra.smul_def] at hw
    rw [(cycl_unit_common hn).mul_right_inj.mp (hw.trans (mul_zero _).symm), smul_zero]

private theorem weight_form (hU : IsPointPresentation U) (j : ℕ) {N : ℕ} (hj : j < N) :
    weightTest (formOrder (j+1))
      ((U.enlarged .ad).val (∑ k ∈ Finset.range N, formTerm hU (k+1))) =
        algebraMap S L (h ^ (j+1) * d (j+1)) := by
  have hin : Function.Injective formOrder := by
    intro a b hab
    exact (pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hab)
  have he (k : ℕ) : weightTest (formOrder (j+1)) ((U.enlarged .ad).val (formTerm hU (k+1))) =
      if k = j then algebraMap S L (h ^ (k+1) * d (k+1)) else 0 := by
    rw [formTerm, mul_assoc, ← Algebra.smul_def, map_smul, map_smul]
    change (h ^ (k+1) * d (k+1)) • weightTest (formOrder (j+1))
      ((ofP U (T ^ (formOrder (k+1) - 1)) * z hU (one_lt_formOrder (k+1)) : U.enlarged .ad) : L) = _
    simp only [weight_z, hin.eq_iff, Nat.add_right_cancel_iff]
    split <;> rw [Algebra.smul_def] <;> simp only [mul_one, mul_zero]
  rw [map_sum, map_sum]
  simp only [he, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]

private theorem FormTest.kills_level (H : FormTest φ m) (hU : IsPointPresentation U)
    {x : U.enlarged .ad} (hx : x ∈ U.Gν .ad (2*m)) :
    weightTest m ((U.enlarged .ad).val x) ∈ vanishing φ := by
  rw [ToricPresentation.Gν, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have hd : qInt (2*m) ∣ d (2*m) := by
    have := H.large
    rw [d_eq_prod]
    have e := Finset.dvd_prod_of_mem (fun i => qInt (i+1))
      (Finset.mem_range.mpr (by omega : 2*m-1 < 2*m))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)] at e
  obtain ⟨r, hr⟩ := hd
  rw [← Algebra.smul_def, hr, mul_smul, map_smul]
  exact H.level_zero (H.enlarged hU (r • y).property)

private theorem FormTest.obstruction (H : FormTest φ m) (hU : IsPointPresentation U)
    {x : U.enlarged .ad} {y : (U.GνSystem .ad).limit}
    (he : (completedDeriv hU y).val (2*m) = Ideal.Quotient.mk _ x) :
    weightTest m ((U.enlarged .ad).val x) ∈ vanishing φ := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (2*m+1))
  have hD := levelShift_unique (U.GνSystem .ad) (completedDeriv hU).toAddMonoidHom
    (enlargedDeriv hU) (completedDeriv_spec hU).1 (completedDeriv_spec hU).2 y (2*m) b hb
  have hsub := H.kills_level hU (Ideal.Quotient.eq.mp (hD.symm.trans he))
  rw [map_sub, map_sub] at hsub
  have hb' : weightTest m ((U.enlarged .ad).val (enlargedDeriv hU b)) ∈ vanishing φ :=
    H.deriv_zero (H.enlarged hU b.property)
  simpa only [sub_sub_cancel] using (vanishing φ).sub_mem hb' hsub

private theorem formOrder_gt (j : ℕ) : j < formOrder j := by
  have hlt : j < 3 ^ j := Nat.lt_pow_self (by decide)
  unfold formOrder
  omega

private theorem FormTest.nonzero (j : ℕ) (H : FormTest φ (formOrder (j+1))) :
    φ (h ^ (j+1) * d (j+1)) ≠ 0 := by
  rw [map_mul, map_pow, h, map_sub, map_one, d_eq_prod, map_prod]
  refine mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (H.order.ne_one H.large))) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i hi he => ?_
  have := Nat.le_of_dvd (Nat.succ_pos i) (H.order_dvd he)
  have := formOrder_gt (j+1)
  rw [Finset.mem_range] at hi
  omega

private theorem test_bound {w : S} (hw : w ∈ qIntegers) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ φ : S →+* K, FormTest φ (formOrder (j+1)) → φ w ≠ 0 := by
  induction hw using Submonoid.closure_induction with
  | one => exact ⟨0, fun _ _ φ _ => by rw [map_one]; exact one_ne_zero⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨k, hk⟩ := hb
    refine ⟨n+k, fun j hj φ H => ?_⟩
    rw [map_mul]
    exact mul_ne_zero (hn j (by omega) φ H) (hk j (by omega) φ H)
  | mem a ha =>
    obtain ⟨r, rfl⟩ := ha
    refine ⟨r, fun j hj φ H he => ?_⟩
    have := Nat.le_of_dvd (Nat.succ_pos r) (H.order_dvd he)
    have := formOrder_gt (j+1)
    omega

private theorem exists_test (w : qIntegers) :
    ∃ j : ℕ, ∃ φ : S →+* AlgebraicClosure (ZMod 2),
      FormTest φ (formOrder (j+1)) ∧ φ w ≠ 0 := by
  let k := AlgebraicClosure (ZMod 2)
  obtain ⟨j, hj⟩ := test_bound (K := k) w.property
  have h2 : (2 : k) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) k)
      (by decide : (2 : ZMod 2) = 0)
  have : NeZero (↑(formOrder (j+1)) : k) := by
    have h3 : (3 : k) = 1 := by linear_combination h2
    have h5 : (5 : k) = 1 := by linear_combination 2 * h2
    constructor
    rw [formOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, h3, h5,
      one_pow, mul_one]
    exact one_ne_zero
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (formOrder (j+1))
  let φ := (Polynomial.aeval (R := ℤ) ξ).toRingHom
  have H : FormTest φ (formOrder (j+1)) :=
    ⟨one_lt_formOrder _, formOrder_not_primePow _, by
      change IsPrimitiveRoot (Polynomial.aeval ξ (Polynomial.X : S)) _
      rwa [Polynomial.aeval_X], h2, by
      change Polynomial.aeval ξ (Polynomial.cyclotomic _ ℤ) = 0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hξ.isRoot_cyclotomic (by have := one_lt_formOrder (j+1); omega)⟩
  exact ⟨j, φ, H, hj j le_rfl φ H⟩

private theorem clear_localized {M : Type} [AddCommGroup M] [Module S M] (δ : M →ₗ[S] M)
    (v : M) (he : LocalizedModule.mk v (1 : qIntegers) ∈ LinearMap.range
      (IsLocalizedModule.map qIntegers (LocalizedModule.mkLinearMap qIntegers _)
        (LocalizedModule.mkLinearMap qIntegers _) δ)) :
    ∃ w : qIntegers, ∃ y, δ y = w.val • v := by
  obtain ⟨x, hx⟩ := he
  induction x using LocalizedModule.induction_on with
  | h b s =>
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk',
      ← IsLocalizedModule.mk_eq_mk', LocalizedModule.mk_eq] at hx
    obtain ⟨u, hu⟩ := hx
    rw [one_smul] at hu
    exact ⟨u*s, u.val • b, by rw [map_smul, Submonoid.coe_mul, mul_smul]; exact hu⟩

end FormTest

/-- Paper: ADII Theorem 10.4.2, p. 36. `ω` defines a nonzero cohomology class even in
`W⁻¹(D → D dT)`: its image is not a derivative after localization at `W`. -/
theorem form_not_exact {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    LocalizedModule.mk (form hU) (1 : qIntegers) ∉ LinearMap.range
      (IsLocalizedModule.map qIntegers (LocalizedModule.mkLinearMap qIntegers _)
        (LocalizedModule.mkLinearMap qIntegers _) (completedDeriv hU)) := by
  intro he
  obtain ⟨w, y, hy⟩ := clear_localized _ _ he
  obtain ⟨j, φ, H, hw⟩ := exists_test w
  let N := 2 * formOrder (j+1)
  have hj : j < N := by have := formOrder_gt (j+1); unfold N; omega
  let x := ∑ k ∈ Finset.range N, formTerm hU (k+1)
  have heq : (completedDeriv hU y).val N = Ideal.Quotient.mk _ (w.val • x) := by
    rw [hy, Algebra.smul_def, Algebra.smul_def, map_mul]
    change Ideal.Quotient.mk _ (algebraMap S (U.enlarged .ad) w.val) * (form hU).val N = _
    rw [form, seriesSum_val]
  have hz := H.obstruction hU heq
  rw [map_smul, map_smul] at hz
  unfold x at hz
  rw [weight_form hU j hj, Algebra.smul_def, ← map_mul] at hz
  exact not_vanishing (by rw [map_mul]; exact mul_ne_zero hw (H.nonzero j)) hz

section FormCompletion

local notation "Ih" => (Ideal.span (Set.singleton h) : Ideal S)
local notation "T" => (MvPolynomial.X 0 : P[1])

private theorem unit_action (M : Type) [AddCommGroup M] [Module S M]
    {c : S} (hc : c.eval 1 = 1) :
    Function.Bijective (fun x : AdicCompletion Ih M => c • x) := by
  have hd : c - 1 ∈ Ih := by
    apply Ideal.mem_span_singleton.mpr
    have hr : (c - 1).IsRoot 1 := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hc, Polynomial.eval_one, sub_self]
    simpa only [h, Polynomial.C_1] using Polynomial.dvd_iff_isRoot.mpr hr
  let A := AdicCompletion Ih S
  have : IsAdicComplete ((Ih).map (algebraMap S A)) A :=
    (IsAdicComplete.map_algebraMap_iff Ih A).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  have hu := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _
    (Ideal.mem_map_of_mem (algebraMap S A) hd)) 1
  rw [mul_one, map_sub, map_one, sub_add_cancel] at hu
  simp_rw [← IsScalarTower.algebraMap_smul A c]
  exact hu.smul_bijective

private theorem of_limit_smul {U : ToricPresentation 1 S} (c : S) (x : U.enlarged .ad) :
    (U.GνSystem .ad).of (c • x) = c • (U.GνSystem .ad).of x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  rfl

private theorem divide_primitive {M : Type} [AddCommGroup M] [Module S M] (δ : M →ₗ[S] M)
    {b x y : M} {a c r : S} (hc : c.eval 1 = 1) (hx : a • b = x) (hy : δ b = c • y) :
    ∃ u : AdicCompletion Ih M, (a * c) • u = AdicCompletion.of Ih M x ∧
      AdicCompletion.map Ih δ (r • u) = AdicCompletion.of Ih M (r • y) := by
  let f := (AdicCompletion.map Ih δ).restrictScalars S
  obtain ⟨u, hu⟩ := (unit_action M hc).surjective (AdicCompletion.of Ih M b)
  change c • u = _ at hu
  refine ⟨u, ?_, ?_⟩
  · rw [mul_smul, hu, ← map_smul, hx]
  · have hd : f u = AdicCompletion.of Ih M y := by
      apply (unit_action M hc).injective
      change c • f u = c • AdicCompletion.of Ih M y
      rw [← map_smul, hu]
      change AdicCompletion.map Ih δ (AdicCompletion.of Ih M b) = _
      rw [AdicCompletion.map_of, hy, map_smul]
    change f (r • u) = _
    rw [map_smul, hd, map_smul]

private theorem primitive_term {U : ToricPresentation 1 S} (hU : IsPointPresentation U)
    {M : Type} [CommRing M] [Module S M] (f : U.enlarged .ad →+* M)
    (hf : ∀ (a : S) (x : U.enlarged .ad), f (a • x) = a • f x)
    (δ : M →ₗ[S] M) (hδ : ∀ x, δ (f x) = f (enlargedDeriv hU x)) (j : ℕ) :
    ∃ u : AdicCompletion Ih M, (cycl (formOrder (j+1)) * qInt (2 * formOrder (j+1))) • u =
      AdicCompletion.of Ih M (f (ofP U (T ^ (2 * formOrder (j+1))))) ∧
      AdicCompletion.map Ih δ ((h ^ (j+1) * d (j+1)) • u) =
        AdicCompletion.of Ih M (f (formTerm hU (j+1))) := by
  obtain ⟨a, c, b, hc, he, hb, hD⟩ := primitive_clear hU j
  rw [he, formTerm, mul_assoc (algebraMap S _ _), ← Algebra.smul_def, hf]
  apply divide_primitive δ (b := f b) hc
  · rw [← hf, hb]
  · rw [hδ, hD, hf]

private theorem series_split {A : Type} [CommRing A] (F : Masullo.System A)
    (f x : ℕ → A) (hf : ∀ j, f j ∈ F.level j) (hx : ∀ j, x j ∈ F.level j)
    (s : ℕ) (c : A) (he : ∀ j, f (s+j) = c * x j) :
    seriesSum F f hf = (∑ j ∈ Finset.range s, F.of (f j)) + F.of c * seriesSum F x hx := by
  rw [← map_sum]
  refine Subtype.ext (funext fun n => ?_)
  have htop := F.compat (seriesSum F f hf) (Nat.le_add_left n s)
  rw [← htop, seriesSum_val, Ideal.Quotient.factor_mk, Finset.sum_range_add]
  change Ideal.Quotient.mk (F.level n) _ = Ideal.Quotient.mk (F.level n) _ +
    Ideal.Quotient.mk _ c * (seriesSum F x hx).val n
  simp only [seriesSum_val, he, ← Finset.mul_sum, map_add, map_mul]

/-- After removing the first s terms and dividing by h^s the tail still
converges in the factorial topology. -/
private theorem form_tail {U : ToricPresentation 1 S} (hU : IsPointPresentation U) (s : ℕ) :
    ∃ y : (U.GνSystem .ad).limit, form hU =
      (∑ j ∈ Finset.range s, (U.GνSystem .ad).of (formTerm hU (j+1))) + h^s • y := by
  let F := U.GνSystem .ad
  let x (j : ℕ) := algebraMap S (U.enlarged .ad) (h ^ (j+1) * d (s+j+1)) *
    (ofP U (T ^ (formOrder (s+j+1) - 1)) * z hU (one_lt_formOrder (s+j+1)))
  have hx (j : ℕ) : x j ∈ F.level j := by
    have hd : d j ∣ d (s+j+1) := by
      rw [d_eq_prod, d_eq_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono (by omega))
    obtain ⟨r, hr⟩ := hd
    dsimp only [x]
    rw [hr, mul_left_comm (h ^ (j+1)), map_mul, mul_assoc]
    change _ ∈ U.Gν .ad j
    rw [ToricPresentation.Gν, Ideal.mem_span_singleton_mul]
    refine ⟨_, ?_, rfl⟩
    rw [pow_succ, map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (h_pow_mem_Fν U .ad j)))
  have hterm (j : ℕ) : formTerm hU (s+j+1) = algebraMap S (U.enlarged .ad) (h^s) * x j := by
    dsimp only [formTerm, x]
    simp only [Nat.add_assoc, pow_add, map_mul, mul_assoc]
  refine ⟨seriesSum F x hx, ?_⟩
  rw [Algebra.smul_def]
  exact series_split F _ x (formTerm_succ_mem hU) hx s
    (algebraMap S (U.enlarged .ad) (h ^ s)) hterm

private theorem map_congr_pow {M N : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {s : ℕ} {x y : M}
    (he : x ≡ y [SMOD (Ih ^ s • ⊤ : Submodule S M)]) (f : M →ₗ[S] N) :
    f x ≡ f y [SMOD (Ih ^ s • ⊤ : Submodule S N)] := by
  refine (he.map f).mono ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

private theorem sum_in_completion {M : Type} [AddCommGroup M] [Module S M]
    (u : ℕ → AdicCompletion Ih M) :
    ∃ V, ∀ s : ℕ, V ≡ ∑ j ∈ Finset.range s, (h ^ (j+1) * d (j+1)) • u j
      [SMOD (Ih ^ s • ⊤ : Submodule S (AdicCompletion Ih M))] := by
  have : IsAdicComplete Ih (AdicCompletion Ih M) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  let x (j : ℕ) := (h ^ (j+1) * d (j+1)) • u j
  have hc {s n : ℕ} (hs : s ≤ n) :
      ∑ j ∈ Finset.range s, x j ≡ ∑ j ∈ Finset.range n, x j
        [SMOD (Ih ^ s • ⊤ : Submodule S (AdicCompletion Ih M))] := by
    rw [SModEq.sub_mem, ← Finset.sum_range_add_sum_Ico _ hs, sub_add_cancel_left]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have := (Finset.mem_Ico.mp hj).1
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (by omega : s ≤ j+1)
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self h) (j+1)))) Submodule.mem_top
  obtain ⟨V, hV⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete Ih (AdicCompletion Ih M)) hc
  exact ⟨V, fun s => (hV s).symm⟩

end FormCompletion

/-- Paper: ADII Theorem 10.4.2, p. 36. In `D_h = lim_s D/hˢD`, `ω` has the primitive
(10.4.5) `U = ∑_{j ≥ 1} h^j d_j T^{2m_j}/(t_{m_j}[2m_j]_q)`: there are fractions
`u_j = T^{2m_j}/(t_{m_j}[2m_j]_q)` in `D_h`, their series converges `h`-adically to
some `U`, and `∂U = ω`. -/
theorem form_exact_hadic {U : ToricPresentation 1 S} (hU : IsPointPresentation U) :
    ∃ (u : ℕ → AdicCompletion (Ideal.span {h}) (U.GνSystem .ad).limit)
      (V : AdicCompletion (Ideal.span {h}) (U.GνSystem .ad).limit),
      (∀ j, (cycl (formOrder (j + 1)) * qInt (2 * formOrder (j + 1))) • u j =
        AdicCompletion.of _ _ ((U.GνSystem .ad).of (ofP U (MvPolynomial.X 0 ^
          (2 * formOrder (j + 1)))))) ∧
      (∀ s, V - ∑ j ∈ Finset.range s, (h ^ (j + 1) * d (j + 1)) • u j ∈
        (Ideal.span {h} ^ s • ⊤ :
          Submodule S (AdicCompletion (Ideal.span {h}) (U.GνSystem .ad).limit))) ∧
      AdicCompletion.map (Ideal.span {h}) (completedDeriv hU) V =
        AdicCompletion.of _ _ (form hU) := by
  let I : Ideal S := Ideal.span {h}
  let δ := (AdicCompletion.map I (completedDeriv hU)).restrictScalars S
  choose u hu hd using primitive_term hU (U.GνSystem .ad).of of_limit_smul
    (completedDeriv hU) (completedDeriv_spec hU).1
  obtain ⟨V, hV⟩ := sum_in_completion u
  refine ⟨u, V, hu, fun s => SModEq.sub_mem.mp (hV s), ?_⟩
  have : IsAdicComplete I (AdicCompletion I (U.GνSystem .ad).limit) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro s
  refine (map_congr_pow (hV s) δ).trans ?_
  rw [map_sum]
  have e : ∀ j, δ ((h ^ (j+1) * d (j+1)) • u j) =
      AdicCompletion.of I _ ((U.GνSystem .ad).of (formTerm hU (j+1))) := hd
  simp only [e]
  rw [← map_sum (AdicCompletion.of I _)]
  apply map_congr_pow
  obtain ⟨y, hy⟩ := form_tail hU s
  rw [hy, SModEq.sub_mem, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self h) s) Submodule.mem_top)

end Masullo.ADII.Hab
