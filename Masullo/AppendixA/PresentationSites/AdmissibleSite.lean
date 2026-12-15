module

public import Masullo.AppendixA.PresentationSites.StructureModules
import Masullo.AppendixA.PresentationSites.AdmissibleSite_Imports

/-! Complete, Appendix A.

ADI v1, §5.2, pp. 57–58 (TeX lines 3921–3960): admissible substitutions and the site of
admissible presentations.

Definition 5.2.2 (`def:i46-admissible`) and Lemma 5.2.3 (`lem:i46-admissible`): admissible
substitutions (also over a map of quotients `R → R'`) and their action on the structure modules of
Definition 5.2.1 (`Sec5b`); Definition 5.2.4 (`def:i46-marked-site`): the site `𝒯_R` of all
presentations with chosen equations in the sense of Definition 5.2.1 (`SitePresentation`), its
indiscrete topology and its localization at the precision isomorphisms. Example 5.2.1 and
Definition 5.2.5 onwards are in `Sec5d`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open scoped TensorProduct Pointwise
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definition 5.2.2 and Lemma 5.2.3: admissible substitutions -/

section Admissible

variable {A A' A'' R R' R'' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
  [CommRing A''] [Algebra S A''] [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete Definition A.5.2.2, p. 531. An `S`-algebra map carries the positive `q`-integers to the
positive `q`-integers, so it extends to the scalar localizations. -/
theorem scalarDenoms_le_comap (ρ : A →ₐ[S] A') :
    scalarDenoms A ≤ (scalarDenoms A').comap ρ.toRingHom := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨n, rfl⟩
  change ρ (algebraMap S A (qInt (n + 1))) ∈ scalarDenoms A'
  rw [ρ.commutes]
  exact Submonoid.subset_closure ⟨n, rfl⟩

/-- Paper: Complete Definition A.5.2.2, p. 531. The scalar localization `𝒮_q⁻¹A → 𝒮_q⁻¹A'` of `ρ`. -/
def locMap (ρ : A →ₐ[S] A') :
    Localization (scalarDenoms A) →+* Localization (scalarDenoms A') :=
  IsLocalization.map _ ρ.toRingHom (scalarDenoms_le_comap ρ)

/-- Paper: Complete Definition A.5.2.2, p. 531. The scalar localization of `ρ` extends `ρ`. -/
theorem locMap_algebraMap (ρ : A →ₐ[S] A') (x : A) :
    locMap ρ (algebraMap A _ x) = algebraMap A' _ (ρ x) :=
  IsLocalization.map_eq _ x

/-- Paper: Complete Definition A.5.2.2, p. 531, `eq:i46-marked-symbols`. The tail `F^b D_v` as an
`A`-submodule of the scalar localization `𝒮_q⁻¹A`. -/
@[expose] def tailL (U : SitePresentation A R) (b : ℕ) : Submodule A (Localization (scalarDenoms A)) :=
  (U.tail b).map U.mixedSpan.subtype

/-- Paper: Complete Definition A.5.2.2, p. 531 ("at `b = 0` this includes `ρ(D_v) ⊆ D_w`"). The zeroth tail
is the whole module `D_v`. -/
theorem tailL_zero (U : SitePresentation A R) : tailL U 0 = U.mixedSpan := by
  rw [tailL, SitePresentation.tail, Submodule.map_span]
  change Submodule.span A _ = Submodule.span A (Set.range U.mixed)
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.zero_le, true_and, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨ν, rfl⟩, rfl⟩
    exact ⟨ν, rfl⟩
  · rintro ⟨ν, rfl⟩
    exact ⟨_, ⟨ν, rfl⟩, rfl⟩

/-- Paper: Complete Definition A.5.2.2, p. 531, `eq:i46-admissible`. An admissible substitution over a map
of quotients `φ : R → R'` from `(f : A ↠ R, v)` to `(f' : A' ↠ R', w)`: a `Λ`-`S`-map
`ρ : A → A'` (commuting with all exterior powers), with commuting square of augmentations
`f' ρ = φ f`, whose scalar localization preserves every tail: `ρ(F^b D_v) ⊆ F^b D_w` for `b ≥ 0`. -/
@[expose] def IsAdmissibleOver (U : SitePresentation A R) (U' : SitePresentation A' R') (φ : R →ₐ[S] R')
    (ρ : A →ₐ[S] A') : Prop :=
  (∀ n x, ρ (U.lambda.lambda n x) = U'.lambda.lambda n (ρ x)) ∧
    U'.ε.comp ρ = φ.comp U.ε ∧
    ∀ b, ∀ y ∈ tailL U b, locMap ρ y ∈ tailL U' b

/-- Paper: Complete Definition A.5.2.2, p. 531. An admissible substitution between two presentations with
chosen equations of the same `R`: `f' ρ = f` and the filtration condition. -/
@[expose] def IsAdmissible (U : SitePresentation A R) (U' : SitePresentation A' R) (ρ : A →ₐ[S] A') :
    Prop :=
  IsAdmissibleOver U U' (AlgHom.id S R) ρ

variable {U : SitePresentation A R} {U' : SitePresentation A' R'} {φ : R →ₐ[S] R'} {ρ : A →ₐ[S] A'}

/-- Paper: Complete Definition A.5.2.2, p. 531. At `b = 0` an admissible map takes `D_v` into `D_w`. -/
theorem IsAdmissibleOver.mem_mixedSpan (hρ : IsAdmissibleOver U U' φ ρ) {y}
    (hy : y ∈ U.mixedSpan) : locMap ρ y ∈ U'.mixedSpan := by
  have h0 := hρ.2.2 0 y (by rw [tailL_zero]; exact hy)
  rwa [tailL_zero] at h0

/-- Paper: Complete Lemma A.5.2.3, p. 531. The scalar localization of `ρ` is `ρ`-semilinear. -/
theorem locMap_smul (ρ : A →ₐ[S] A') (c : A) (y : Localization (scalarDenoms A)) :
    locMap ρ (c • y) = ρ c • locMap ρ y := by
  rw [Algebra.smul_def, map_mul, locMap_algebraMap, ← Algebra.smul_def]

/-- Paper: Complete Lemma A.5.2.3, p. 531. The `ρ`-semilinear map `D_v → D_w` induced by an admissible map. -/
@[expose] def IsAdmissibleOver.dMap (hρ : IsAdmissibleOver U U' φ ρ) :
    U.mixedSpan →ₛₗ[ρ.toRingHom] U'.mixedSpan where
  toFun y := ⟨locMap ρ (y : Localization (scalarDenoms A)), hρ.mem_mixedSpan y.2⟩
  map_add' y z := Subtype.ext (map_add (locMap ρ) (y : Localization (scalarDenoms A)) z)
  map_smul' c y := Subtype.ext (locMap_smul ρ c (y : Localization (scalarDenoms A)))

/-- Paper: Complete Lemma A.5.2.3, p. 531 ("the quotients are possible by `eq:i46-admissible`"). An admissible
map carries `hᵃ D_v + [b]_q! F^b D_v` into `hᵃ D_w + [b]_q! F^b D_w`. -/
theorem IsAdmissibleOver.dMap_level (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ) :
    U.level a b ≤ (U'.level a b).comap hρ.dMap := by
  refine sup_le ?_ ?_
  · intro y hy
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
    have hh : ρ.toRingHom (algebraMap S A h ^ a) = algebraMap S A' h ^ a := by
      rw [map_pow]
      exact congrArg (· ^ a) (ρ.commutes h)
    rw [hh]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
    have hd : ρ.toRingHom (algebraMap S A (d b)) = algebraMap S A' (d b) := ρ.commutes (d b)
    rw [hd]
    refine Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ?_)
    have hz' : (z : Localization (scalarDenoms A)) ∈ tailL U b :=
      Submodule.mem_map_of_mem (f := U.mixedSpan.subtype) hz
    obtain ⟨w, hw, hwz⟩ := hρ.2.2 b _ hz'
    have hwe : w = hρ.dMap z := Subtype.ext hwz
    rw [← hwe]
    exact hw

/-- Paper: Complete Lemma A.5.2.3, p. 531. The semilinear map `ρ_{a,b} : 𝒪_{q;a,b}(A, v) → 𝒪_{q;a,b}(A', w)`
induced by an admissible substitution: `ρ_{a,b}(c u) = ρ(c) ρ_{a,b}(u)`. -/
@[expose] def IsAdmissibleOver.inducedMap (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ) :
    structureModule U a b →ₛₗ[ρ.toRingHom] structureModule U' a b :=
  Submodule.mapQ _ _ hρ.dMap (hρ.dMap_level a b)

/-- Paper: Complete Lemma A.5.2.3, p. 531. On representatives `ρ_{a,b}` is the scalar localization of `ρ`. -/
theorem IsAdmissibleOver.inducedMap_mk (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ)
    (y : U.mixedSpan) :
    hρ.inducedMap a b (structureMk U a b y) = structureMk U' a b (hρ.dMap y) :=
  rfl

/-- Paper: Complete Lemma A.5.2.3, p. 531. The induced maps commute with reduction in `a, b`. -/
theorem IsAdmissibleOver.inducedMap_transition (hρ : IsAdmissibleOver U U' φ ρ) {a b a' b' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (x : structureModule U a' b') :
    transition U' ha hb (hρ.inducedMap a' b' x) = hρ.inducedMap a b (transition U ha hb x) := by
  obtain ⟨y, rfl⟩ := structureMk_surjective U a' b' x
  rfl

/-- Paper: Complete Lemma A.5.2.3, p. 531. The induced maps are `S`-linear. -/
theorem IsAdmissibleOver.inducedMap_smulS (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ) (s : S)
    (x : structureModule U a b) :
    hρ.inducedMap a b (s • x) = s • hρ.inducedMap a b x := by
  calc hρ.inducedMap a b (s • x) = hρ.inducedMap a b (algebraMap S A s • x) := by
        rw [algebraMap_smul]
    _ = ρ.toRingHom (algebraMap S A s) • hρ.inducedMap a b x := LinearMap.map_smulₛₗ _ _ _
    _ = algebraMap S A' s • hρ.inducedMap a b x :=
        congrArg (· • hρ.inducedMap a b x) (ρ.commutes s)
    _ = s • hρ.inducedMap a b x := algebraMap_smul _ _ _

/-- Paper: Complete Lemma A.5.2.3, p. 531. The induced map as an `S`-linear map. -/
@[expose] def IsAdmissibleOver.inducedMapS (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ) :
    structureModule U a b →ₗ[S] structureModule U' a b where
  toFun := hρ.inducedMap a b
  map_add' := map_add _
  map_smul' := hρ.inducedMap_smulS a b

section Sec5cDisjointHelpers

/-- Coefficientwise comparison of the multiplicative form `F(qt) = Λ(ht) F(t)` with the
recurrence `eq:rec`. -/
private theorem sec5c_a_coeff {B : Type} [CommRing B] (q hh : B) (Q l P : ℕ → B)
    (hQ : ∀ n, hh * Q n = q ^ n - 1) (hl0 : l 0 = 1) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale q (PowerSeries.mk P)) -
        PowerSeries.coeff n (PowerSeries.mk (fun j ↦ hh ^ j * l j) * PowerSeries.mk P) =
      hh * (Q n * P n - ∑ j ∈ Finset.Icc 1 n, hh ^ (j - 1) * l j * P (n - j)) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]
  have hIco : Finset.Ico (0 + 1) n.succ = Finset.Icc 1 n := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff, zero_add]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ hh ^ i * l i * P j) n,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
    hIco, pow_zero, hl0, Nat.sub_zero]
  have hs : ∑ j ∈ Finset.Icc 1 n, hh ^ j * l j * P (n - j) =
      hh * ∑ j ∈ Finset.Icc 1 n, hh ^ (j - 1) * l j * P (n - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j - 1 + 1 = j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', hj1]
  rw [hs]
  linear_combination (-(P n)) * hQ n

private theorem sec5c_a_qInt_mul_h (n : ℕ) : h * qInt n = Polynomial.X ^ n - 1 := by
  rw [mul_comm, Masullo.ADII.qInt_eq_sum, h, geom_sum_mul]

variable {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- The series `Λ_x(ht)` in the scalar localization. -/
private def sec5c_a_lam (V : SitePresentation A R) (x : A) :
    PowerSeries (Localization (scalarDenoms A)) :=
  PowerSeries.mk fun j ↦ algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) ^ j *
    algebraMap A (Localization (scalarDenoms A)) (V.lambda.lambda j x)

private theorem sec5c_a_lam_eq (V : SitePresentation A R) (x : A) :
    sec5c_a_lam V x = PowerSeries.rescale
      (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h))
      (PowerSeries.map (algebraMap A (Localization (scalarDenoms A))) (V.lambda.totalSeries x)) := by
  ext j
  rw [sec5c_a_lam, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    TauCeti.PreLambdaStructure.coeff_totalSeries]

private theorem sec5c_a_lam_sum (V : SitePresentation A R) {κ : Type} (s : Finset κ) (f : κ → A) :
    sec5c_a_lam V (∑ k ∈ s, f k) = ∏ k ∈ s, sec5c_a_lam V (f k) := by
  simp only [sec5c_a_lam_eq, TauCeti.PreLambdaStructure.totalSeries_sum, map_prod]

private theorem sec5c_a_hQ (n : ℕ) :
    algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) *
        algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt n)) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A Polynomial.X) ^ n - 1 := by
  rw [← map_mul, ← map_mul, sec5c_a_qInt_mul_h, map_sub, map_sub, map_pow, map_pow, map_one,
    map_one]

private theorem sec5c_a_h_cancel (V : SitePresentation A R) (z : Localization (scalarDenoms A))
    (hz : algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) * z = 0) : z = 0 := by
  have : Module.Flat S A := V.flat
  have hreg : IsRegular (h : S) := by
    refine IsRegular.of_ne_zero ?_
    have := Polynomial.X_sub_C_ne_zero (1 : ℤ)
    rwa [map_one] at this
  have hsm : IsSMulRegular (Localization (scalarDenoms A)) (h : S) :=
    Module.Flat.isSMulRegular_of_isRegular hreg
  refine hsm ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S A (Localization (scalarDenoms A)),
    mul_zero]
  exact hz

/-- The recurrence `eq:rec` restated with the abbreviations of `sec5c_a_coeff`. -/
private theorem sec5c_a_rec_iff (V : SitePresentation A R) (x : A)
    (P : ℕ → Localization (scalarDenoms A)) (n : ℕ) :
    (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt n)) * P n =
        ∑ j ∈ Finset.Icc 1 n, algebraMap A (Localization (scalarDenoms A))
          ((algebraMap S A h) ^ (j - 1) * V.lambda.lambda j x) * P (n - j)) ↔
      PowerSeries.coeff n (PowerSeries.rescale
          (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A Polynomial.X))
          (PowerSeries.mk P)) =
        PowerSeries.coeff n (sec5c_a_lam V x * PowerSeries.mk P) := by
  have hc := sec5c_a_coeff
    (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A Polynomial.X))
    (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h))
    (fun n ↦ algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt n)))
    (fun j ↦ algebraMap A (Localization (scalarDenoms A)) (V.lambda.lambda j x)) P
    sec5c_a_hQ (by simp only [V.lambda.lambda_zero, map_one]) n
  have hsum : ∑ j ∈ Finset.Icc 1 n, algebraMap A (Localization (scalarDenoms A))
        ((algebraMap S A h) ^ (j - 1) * V.lambda.lambda j x) * P (n - j) =
      ∑ j ∈ Finset.Icc 1 n,
        algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) ^ (j - 1) *
          algebraMap A (Localization (scalarDenoms A)) (V.lambda.lambda j x) * P (n - j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow]
  rw [hsum, sec5c_a_lam]
  constructor
  · intro hrec
    rw [hrec, sub_self, mul_zero] at hc
    exact sub_eq_zero.mp hc
  · intro hco
    rw [hco, sub_self] at hc
    exact sub_eq_zero.mp (sec5c_a_h_cancel V _ hc.symm)

private theorem sec5c_a_power_series (V : SitePresentation A R) (x : A) :
    PowerSeries.rescale (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A Polynomial.X))
        (PowerSeries.mk fun n ↦ V.power n x) =
      sec5c_a_lam V x * PowerSeries.mk fun n ↦ V.power n x := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (sec5c_a_rec_iff V x _ 0).mp ?_
    rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty,
      show qInt 0 = 0 by rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_zero], map_zero, map_zero,
      zero_mul]
  · exact (sec5c_a_rec_iff V x _ n).mp ((V.power_spec x).2 n hn)

private theorem sec5c_a_unique (V : SitePresentation A R) (x : A)
    (F : PowerSeries (Localization (scalarDenoms A))) (h0 : PowerSeries.coeff 0 F = 1)
    (hF : PowerSeries.rescale
      (algebraMap A (Localization (scalarDenoms A)) (algebraMap S A Polynomial.X)) F =
        sec5c_a_lam V x * F) :
    F = PowerSeries.mk fun n ↦ V.power n x := by
  have hmk : F = PowerSeries.mk fun n ↦ PowerSeries.coeff n F := by
    ext n; rw [PowerSeries.coeff_mk]
  have hfun : (fun n ↦ PowerSeries.coeff n F) = fun n ↦ V.power n x := by
    refine (sitePower V x).unique ⟨h0, fun n _ ↦ ?_⟩ (V.power_spec x)
    refine (sec5c_a_rec_iff V x (fun n ↦ PowerSeries.coeff n F) n).mpr ?_
    rw [← hmk, hF]
  rw [hmk, hfun]

private theorem sec5c_a_power_sum (V : SitePresentation A R) {κ : Type} [DecidableEq κ]
    (s : Finset κ) (f : κ → A) :
    (PowerSeries.mk fun n ↦ V.power n (∑ k ∈ s, f k)) =
      ∏ k ∈ s, PowerSeries.mk fun n ↦ V.power n (f k) := by
  symm
  refine sec5c_a_unique V _ _ ?_ ?_
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact (V.power_spec (f k)).1
  · rw [map_prod, sec5c_a_lam_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ sec5c_a_power_series V (f k)

/-- Addition identity of Lemma 2.3.8 for a finite sum. -/
private theorem sec5c_a_power_sum_coeff (V : SitePresentation A R) {κ : Type} [DecidableEq κ]
    (s : Finset κ) (f : κ → A) (n : ℕ) :
    V.power n (∑ k ∈ s, f k) =
      ∑ l ∈ Finset.finsuppAntidiag s n, ∏ k ∈ s, V.power (l k) (f k) := by
  have hc := congrArg (PowerSeries.coeff n) (sec5c_a_power_sum V s f)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod] at hc
  rw [hc]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun k _ ↦ PowerSeries.coeff_mk _ _

variable {A' R' : Type} [CommRing A'] [Algebra S A'] [CommRing R'] [Algebra S R']

/-- A `Λ`-map carries corrected powers to corrected powers. -/
private theorem sec5c_a_locMap_power {U : SitePresentation A R} {V : SitePresentation A' R'}
    {ρ : A →ₐ[S] A'} (hl : ∀ n x, ρ (U.lambda.lambda n x) = V.lambda.lambda n (ρ x))
    (x : A) (n : ℕ) : locMap ρ (U.power n x) = V.power n (ρ x) := by
  have hfun : (fun n ↦ locMap ρ (U.power n x)) = fun n ↦ V.power n (ρ x) := by
    refine (sitePower V (ρ x)).unique ⟨?_, fun n hn ↦ ?_⟩ (V.power_spec (ρ x))
    · rw [(U.power_spec x).1, map_one]
    · have hrec := congrArg (locMap ρ) ((U.power_spec x).2 n hn)
      rw [map_mul, map_sum, locMap_algebraMap, ρ.commutes] at hrec
      rw [hrec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, locMap_algebraMap, map_mul, map_pow, ρ.commutes, hl]
  exact congrFun hfun n

/-- Regrouping a product over pairwise disjoint blocks. -/
private theorem sec5c_a_regroup {B I J : Type} [CommMonoid B] [Fintype I] [Fintype J]
    [DecidableEq I] (T : I → Finset J) (ht : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (x : I → J → ℕ) (hx : ∀ i k, k ∉ T i → x i k = 0) (pw : ℕ → J → B) (h0 : ∀ k, pw 0 k = 1) :
    ∏ i, ∏ k ∈ T i, pw (x i k) k = ∏ k, pw (∑ i, x i k) k := by
  have h1 : ∀ i, ∏ k ∈ T i, pw (x i k) k = ∏ k, pw (x i k) k := fun i ↦
    Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ by rw [hx i k hk, h0]
  rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : ∃ i, x i k ≠ 0
  · obtain ⟨i0, hi0⟩ := hk
    have hz : ∀ i, i ≠ i0 → x i k = 0 := by
      intro i hne
      by_contra hik
      have hki : k ∈ T i := by by_contra hc; exact hik (hx i k hc)
      have hki0 : k ∈ T i0 := by by_contra hc; exact hi0 (hx i0 k hc)
      exact Finset.disjoint_left.mp (ht hne) hki hki0
    rw [Finset.prod_eq_single i0 (fun i _ hne ↦ by rw [hz i hne, h0])
        (fun hni ↦ absurd (Finset.mem_univ _) hni),
      Finset.sum_eq_single i0 (fun i _ hne ↦ hz i hne)
        (fun hni ↦ absurd (Finset.mem_univ _) hni)]
  · have hk' : ∀ i, x i k = 0 := fun i ↦ by
      by_contra hc
      exact hk ⟨i, hc⟩
    simp only [hk', h0, Finset.sum_const_zero, Finset.prod_const_one]

/-- The image of a mixed symbol of total degree `≥ b` lies in the `b`-th tail. -/
private theorem sec5c_a_mixed_mem {U : SitePresentation A R} {V : SitePresentation A' R'}
    {ρ : A →ₐ[S] A'} (hl : ∀ n x, ρ (U.lambda.lambda n x) = V.lambda.lambda n (ρ x))
    (T : Fin U.arity → Finset (Fin V.arity))
    (ht : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (hv : ∀ i, ρ (U.equation i) = ∑ k ∈ T i, V.equation k) (b : ℕ)
    (ν : Fin U.arity → ℕ) (hν : b ≤ ∑ i, ν i) : locMap ρ (U.mixed ν) ∈ tailL V b := by
  have hexp : locMap ρ (U.mixed ν) =
      ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.finsuppAntidiag (T i) (ν i)),
        ∏ i, ∏ k ∈ T i, V.power (x i k) (V.equation k) := by
    have hstep : ∀ i, locMap ρ (U.power (ν i) (U.equation i)) =
        ∑ l ∈ Finset.finsuppAntidiag (T i) (ν i), ∏ k ∈ T i, V.power (l k) (V.equation k) :=
      fun i ↦ by rw [sec5c_a_locMap_power hl, hv, sec5c_a_power_sum_coeff]
    rw [SitePresentation.mixed, map_prod, Finset.prod_congr rfl fun i _ ↦ hstep i]
    exact Finset.prod_univ_sum (fun i ↦ Finset.finsuppAntidiag (T i) (ν i))
      (fun i l ↦ ∏ k ∈ T i, V.power (l k) (V.equation k))
  rw [hexp]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hx' : ∀ i, (T i).sum (x i) = ν i ∧ (x i).support ⊆ T i := fun i ↦
    Finset.mem_finsuppAntidiag.mp (Fintype.mem_piFinset.mp hx i)
  have hzero : ∀ i k, k ∉ T i → x i k = 0 := fun i k hk ↦
    Finsupp.notMem_support_iff.mp fun hc ↦ hk ((hx' i).2 hc)
  rw [sec5c_a_regroup T ht (fun i k ↦ x i k) hzero (fun m k ↦ V.power m (V.equation k))
    (fun k ↦ (V.power_spec (V.equation k)).1)]
  have hmem : V.generator (fun k ↦ ∑ i, x i k) ∈ V.tail b := by
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    change b ≤ ∑ k, ∑ i, x i k
    rw [Finset.sum_comm]
    refine hν.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← (hx' i).1]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact Submodule.mem_map_of_mem (f := V.mixedSpan.subtype) hmem

end Sec5cDisjointHelpers

/-- Paper: Complete Lemma A.5.2.3, p. 531, last assertion, over a map of quotients `φ : R → R'` (Definition
5.2.2). A `Λ`-`S`-map `ρ : A → A'` with commuting square of augmentations `f' ρ = φ f` which takes
each chosen entry `vᵢ` to a sum of distinct entries `Σ_{k ∈ Tᵢ} w_k` of the target list, with
pairwise disjoint sets `Tᵢ` for different `i`, is admissible over `φ` (by the addition identity of
Lemma 2.3.8, `lem:sp`). This covers the factor inclusions and subdivisions of Proposition 3.3.18
(`prop:largerfaces`), also when the quotient changes (e.g. `S[t] → S[x, t]` over `S → S[x]`, both
lists `(t)`). -/
theorem disjointOver {U : SitePresentation A R} {V : SitePresentation A' R'}
    {ρ : A →ₐ[S] A'} {φ : R →ₐ[S] R'}
    (hl : ∀ n x, ρ (U.lambda.lambda n x) = V.lambda.lambda n (ρ x))
    (he : V.ε.comp ρ = φ.comp U.ε) (T : Fin U.arity → Finset (Fin V.arity))
    (ht : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (hv : ∀ i, ρ (U.equation i) = ∑ k ∈ T i, V.equation k) :
    IsAdmissibleOver U V φ ρ := by
  refine ⟨hl, he, fun b y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
  clear hy
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ν, hν, rfl⟩ := hz
    exact sec5c_a_mixed_mem hl T ht hv b ν hν
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add z w _ _ hz hw =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hz hw
  | smul c z _ hz =>
    rw [map_smul, locMap_smul]
    exact Submodule.smul_mem _ _ hz

/-- Paper: Complete Lemma A.5.2.3, p. 531, last assertion, over a fixed quotient `R` (the case `φ = id` of
`disjointOver`). -/
theorem isAdmissible_of_disjoint {U : SitePresentation A R} {U' : SitePresentation A' R}
    {ρ : A →ₐ[S] A'}
    (hl : ∀ n x, ρ (U.lambda.lambda n x) = U'.lambda.lambda n (ρ x))
    (hε : U'.ε.comp ρ = U.ε) (T : Fin U.arity → Finset (Fin U'.arity))
    (hT : Pairwise fun i j ↦ Disjoint (T i) (T j))
    (hv : ∀ i, ρ (U.equation i) = ∑ k ∈ T i, U'.equation k) :
    IsAdmissible U U' ρ :=
  disjointOver hl (by rw [hε]; rfl) T hT hv

section Sec5cLocMapHelpers

private theorem sec5c_locMap_id {A : Type} [CommRing A] [Algebra S A]
    (y : Localization (scalarDenoms A)) : locMap (AlgHom.id S A) y = y := by
  have hid : locMap (AlgHom.id S A) = RingHom.id _ :=
    IsLocalization.ringHom_ext (scalarDenoms A)
      (RingHom.ext fun x ↦ locMap_algebraMap (AlgHom.id S A) x)
  rw [hid]; rfl

private theorem sec5c_locMap_comp {A A' A'' : Type} [CommRing A] [Algebra S A] [CommRing A']
    [Algebra S A'] [CommRing A''] [Algebra S A''] (ρ : A →ₐ[S] A') (σ : A' →ₐ[S] A'')
    (y : Localization (scalarDenoms A)) :
    locMap (σ.comp ρ) y = locMap σ (locMap ρ y) := by
  have hcomp : locMap (σ.comp ρ) = (locMap σ).comp (locMap ρ) :=
    IsLocalization.ringHom_ext (scalarDenoms A) (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, locMap_algebraMap,
        locMap_algebraMap, locMap_algebraMap, AlgHom.comp_apply])
  rw [hcomp]; rfl

private theorem sec5c_inducedMapS_mk {A A' R R' : Type} [CommRing A] [Algebra S A] [CommRing A']
    [Algebra S A'] [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    {U : SitePresentation A R} {U' : SitePresentation A' R'}
    {φ : R →ₐ[S] R'} {ρ : A →ₐ[S] A'} (hρ : IsAdmissibleOver U U' φ ρ) (a b : ℕ)
    (y : U.mixedSpan) :
    hρ.inducedMapS a b (structureMk U a b y) = structureMk U' a b (hρ.dMap y) :=
  rfl

end Sec5cLocMapHelpers

/-- Paper: Complete Lemma A.5.2.3, p. 531. The identity is admissible. -/
theorem isAdmissible_id (U : SitePresentation A R) : IsAdmissible U U (AlgHom.id S A) :=
  ⟨fun _ _ ↦ rfl, rfl, fun b y hy ↦ by rw [sec5c_locMap_id]; exact hy⟩

/-- Paper: Complete Lemma A.5.2.3, p. 531 ("admissible maps compose"). -/
theorem IsAdmissibleOver.comp {U'' : SitePresentation A'' R''} {ψ : R' →ₐ[S] R''} {σ : A' →ₐ[S] A''}
    (hρ : IsAdmissibleOver U U' φ ρ) (hσ : IsAdmissibleOver U' U'' ψ σ) :
    IsAdmissibleOver U U'' (ψ.comp φ) (σ.comp ρ) := by
  refine ⟨fun n x ↦ ?_, ?_, fun b y hy ↦ ?_⟩
  · rw [AlgHom.comp_apply, hρ.1, hσ.1, AlgHom.comp_apply]
  · rw [← AlgHom.comp_assoc, hσ.2.1, AlgHom.comp_assoc, hρ.2.1, AlgHom.comp_assoc]
  · rw [sec5c_locMap_comp]
    exact hσ.2.2 b _ (hρ.2.2 b y hy)

/-- Paper: Complete Lemma A.5.2.3, p. 531 ("admissible maps compose"), over a fixed quotient `R`. -/
theorem IsAdmissible.comp {U : SitePresentation A R} {U' : SitePresentation A' R}
    {U'' : SitePresentation A'' R} {ρ : A →ₐ[S] A'} {σ : A' →ₐ[S] A''}
    (hρ : IsAdmissible U U' ρ) (hσ : IsAdmissible U' U'' σ) : IsAdmissible U U'' (σ.comp ρ) := by
  have hc := IsAdmissibleOver.comp hρ hσ
  rwa [AlgHom.comp_id] at hc

end Admissible

/-! ### Helpers for the non-vacuity witness `precisionIsos_witness` -/

section Sec5cWitness

/-- The identity induces a bijection at every precision. -/
private theorem sec5c_b_id_bijective {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R)
    (hρ : IsAdmissibleOver U U (AlgHom.id S R) (AlgHom.id S A)) (a b : ℕ) :
    Function.Bijective (hρ.inducedMap a b) := by
  have hid : ∀ x, hρ.inducedMap a b x = x := by
    intro x
    obtain ⟨y, rfl⟩ := structureMk_surjective U a b x
    exact (hρ.inducedMap_mk a b y).trans
      (congrArg (structureMk U a b) (Subtype.ext (sec5c_locMap_id _)))
  exact ⟨fun x y hxy ↦ by rw [← hid x, ← hid y]; exact hxy, fun x ↦ ⟨x, hid x⟩⟩

/-- The powers of `q` generate `S` as an additive group. -/
private theorem sec5c_b_closure_pow :
    AddSubgroup.closure (Set.range fun i : ℕ ↦ (Polynomial.X : S) ^ i) = ⊤ := by
  refine eq_top_iff.2 fun p hp ↦ ?_
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | monomial n a =>
    have hm : Polynomial.monomial n a = a • (Polynomial.X ^ n : S) := by
      rw [Polynomial.X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self n)) a

private theorem sec5c_b_isLine_pow {B : Type} [CommRing B] (Λ : TauCeti.PreLambdaStructure B)
    (hΛ : Λ.IsSpecial) {x : B} (hx : Λ.IsLine x) (i : ℕ) : Λ.IsLine (x ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact hΛ.isLine_one
  | succ i ih => rw [pow_succ]; exact ih.mul hΛ hx

/-- The structure map `S → A` commutes with the exterior powers of any two ambient structures. -/
private theorem sec5c_b_lambda_algebraMap {A : Type} [CommRing A] [Algebra S A]
    (L : Masullo.ADII.Ambient S) (hq : L.lambda.IsLine (Polynomial.X : S))
    (L' : Masullo.ADII.Ambient A) (hq' : L'.lambda.IsLine (algebraMap S A Polynomial.X))
    (n : ℕ) (s : S) :
    algebraMap S A (L.lambda.lambda n s) = L'.lambda.lambda n (algebraMap S A s) := by
  have hgen : ∀ x ∈ Set.range fun i : ℕ ↦ (Polynomial.X : S) ^ i,
      PowerSeries.map (algebraMap S A) (L.lambda.totalSeries x) =
        L'.lambda.totalSeries (algebraMap S A x) := by
    rintro _ ⟨i, rfl⟩
    have h1 := (sec5c_b_isLine_pow L.lambda L.special hq i).totalSeries_eq
    have h2 := (sec5c_b_isLine_pow L'.lambda L'.special hq' i).totalSeries_eq
    show PowerSeries.map (algebraMap S A) (L.lambda.totalSeries (Polynomial.X ^ i)) =
      L'.lambda.totalSeries (algebraMap S A (Polynomial.X ^ i))
    rw [h1, map_pow (algebraMap S A) Polynomial.X i, h2]
    simp only [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_pow]
  have key := (TauCeti.PreLambdaHom.ofClosure (Λ := L.lambda) (Λ' := L'.lambda) (algebraMap S A)
    sec5c_b_closure_pow hgen).map_lambda n s
  rwa [TauCeti.PreLambdaHom.coe_ofClosure] at key

/-- With an empty list every mixed symbol is `1`. -/
private theorem sec5c_b_mixed_empty {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (h0 : U.arity = 0) (ν : Fin U.arity → ℕ) :
    U.mixed ν = 1 := by
  have : IsEmpty (Fin U.arity) := by rw [h0]; infer_instance
  exact Finset.prod_of_isEmpty _

/-- With an empty list `D_v` is the image of `A`. -/
private theorem sec5c_b_mem_mixedSpan_empty {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (h0 : U.arity = 0)
    {y : Localization (scalarDenoms A)} (hy : y ∈ U.mixedSpan) :
    ∃ c : A, y = algebraMap A (Localization (scalarDenoms A)) c := by
  have hle : U.mixedSpan ≤ Submodule.span A {(1 : Localization (scalarDenoms A))} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, rfl⟩
    rw [sec5c_b_mixed_empty U h0]
    exact Submodule.mem_span_singleton_self 1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle hy)
  exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩

/-- With an empty list the positive tails vanish. -/
private theorem sec5c_b_tail_empty {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (h0 : U.arity = 0) {b : ℕ} (hb : 1 ≤ b) :
    U.tail b = ⊥ := by
  have : IsEmpty (Fin U.arity) := by rw [h0]; infer_instance
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨ν, hν, rfl⟩
  have hν' : b ≤ ∑ i, ν i := hν
  rw [Finset.sum_of_isEmpty] at hν'
  omega

/-- The symbol `1 = E_0` lies in the zeroth tail. -/
private theorem sec5c_b_one_mem_tailL {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) :
    (1 : Localization (scalarDenoms A)) ∈ tailL U 0 := by
  have hmem : U.generator (fun _ ↦ 0) ∈ U.tail 0 :=
    Submodule.subset_span ⟨fun _ ↦ 0, Nat.zero_le _, rfl⟩
  have h1 : U.mixedSpan.subtype (U.generator fun _ ↦ 0) = 1 := by
    show ∏ i, U.power 0 (U.equation i) = 1
    exact Finset.prod_eq_one fun i _ ↦ (U.power_spec _).1
  have hm := Submodule.mem_map_of_mem (f := U.mixedSpan.subtype) hmem
  rw [h1] at hm
  exact hm

/-- The structure map from the identity presentation of `S` with empty list is admissible. -/
private theorem sec5c_b_admissible {A : Type} [CommRing A] [Algebra S A]
    (U : SitePresentation S S) (h0 : U.arity = 0) (hq : U.lambda.IsLine (Polynomial.X : S))
    (hε : U.ε = AlgHom.id S S) (V : SitePresentation A S)
    (hq' : V.lambda.IsLine (algebraMap S A Polynomial.X)) :
    IsAdmissible U V (Algebra.ofId S A) := by
  refine And.intro
    (fun n x ↦ sec5c_b_lambda_algebraMap U.toAmbient hq V.toAmbient hq' n x) (And.intro ?_ ?_)
  · refine AlgHom.ext fun s ↦ ?_
    rw [hε]
    exact V.ε.commutes s
  · intro b y hy
    have hy' : y ∈ (U.tail b).map U.mixedSpan.subtype := hy
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · obtain ⟨z, -, rfl⟩ := Submodule.mem_map.1 hy'
      obtain ⟨c, hc⟩ := sec5c_b_mem_mixedSpan_empty U h0 z.2
      have hval : locMap (Algebra.ofId S A) (U.mixedSpan.subtype z) =
          algebraMap S A c • (1 : Localization (scalarDenoms A)) := by
        rw [Submodule.subtype_apply, hc, locMap_algebraMap, Algebra.smul_def, mul_one]
        rfl
      rw [hval]
      exact Submodule.smul_mem _ _ (sec5c_b_one_mem_tailL V)
    · rw [sec5c_b_tail_empty U h0 hb, Submodule.map_bot, Submodule.mem_bot] at hy'
      rw [hy', map_zero]
      exact zero_mem _

/-- Source side: with empty list, the class of `h · 1` is nonzero at precision `(2, 1)`. -/
private theorem sec5c_b_source_ne_zero (U : SitePresentation S S) (h0 : U.arity = 0)
    (u : U.mixedSpan)
    (hu : (u : Localization (scalarDenoms S)) = algebraMap S (Localization (scalarDenoms S)) h) :
    structureMk U 2 1 u ≠ 0 := by
  intro hzero
  have hmem : u ∈ (algebraMap S S h ^ 2) • (⊤ : Submodule S U.mixedSpan) ⊔
      (algebraMap S S (d 1)) • U.tail 1 := (Submodule.Quotient.mk_eq_zero _).1 hzero
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨w', hw', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  rw [sec5c_b_tail_empty U h0 le_rfl, Submodule.mem_bot] at hw'
  obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  obtain ⟨c, hc⟩ := sec5c_b_mem_mixedSpan_empty U h0 z.2
  rw [hw', smul_zero, add_zero] at hyw
  have hval := congrArg Subtype.val hyw
  rw [hu, Submodule.coe_smul, hc, Algebra.smul_def, ← map_mul] at hval
  have hinj : Function.Injective (algebraMap S (Localization (scalarDenoms S))) :=
    IsLocalization.injective _ (M := scalarDenoms S) fun s hs ↦
      mem_nonZeroDivisors_of_ne_zero fun hs0 ↦ localization_witness.1 (hs0 ▸ hs)
  have hS : h ^ 2 * c = h := hinj hval
  have hdef : (h : S) = Polynomial.X - 1 := rfl
  have hh : (h : S) ≠ 0 := by
    rw [hdef]
    have := Polynomial.X_sub_C_ne_zero (1 : ℤ)
    rwa [Polynomial.C_1] at this
  have h1 : h * c = 1 := mul_left_cancel₀ hh (by rw [mul_one, ← mul_assoc, ← pow_two]; exact hS)
  have hev := congrArg (Polynomial.eval 1) h1
  rw [hdef, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, zero_mul] at hev
  exact zero_ne_one hev

/-- Target side: for a one-element list `(x)` with `λ²(x) = x − 1`, the recurrence at `n = 2`
puts `h · 1` into `F¹ D_v`, hence into the denominator at precision `(2, 1)`. -/
private theorem sec5c_b_target_mem {A : Type} [CommRing A] [Algebra S A]
    (V : SitePresentation A S) (har : V.arity = 1) (x : A) (heq : ∀ i, V.equation i = x)
    (hl2 : V.lambda.lambda 2 x = x - 1) (w : V.mixedSpan)
    (hw : (w : Localization (scalarDenoms A)) =
      algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h)) :
    w ∈ V.level 2 1 := by
  obtain ⟨hP0, hrec⟩ := V.power_spec x
  have hq1 : qInt 1 = 1 := by
    rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
  have hd1 : d 1 = 1 := by
    rw [Masullo.ADII.d_eq_prod, Finset.prod_range_one, hq1]
  have hP1 : V.power 1 x = algebraMap A (Localization (scalarDenoms A)) x := by
    have h1 := hrec 1 Nat.one_pos
    rw [Finset.Icc_self, Finset.sum_singleton, hq1, map_one, map_one, one_mul, Nat.sub_self,
      pow_zero, one_mul, V.lambda.lambda_one, hP0, mul_one] at h1
    exact h1
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hP2 : algebraMap A (Localization (scalarDenoms A)) (algebraMap S A (qInt 2)) * V.power 2 x =
      algebraMap A (Localization (scalarDenoms A)) x * V.power 1 x +
        algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h) *
          (algebraMap A (Localization (scalarDenoms A)) x - 1) := by
    have h2 := hrec 2 (by norm_num)
    rw [hI, Finset.sum_pair (by decide)] at h2
    simpa only [Nat.sub_self, Nat.reduceSub, pow_zero, one_mul, pow_one, V.lambda.lambda_one, hl2,
      hP0, mul_one, map_mul, map_sub, map_one] using h2
  have hm (n : ℕ) : V.mixed (fun _ ↦ n) = V.power n x := by
    show ∏ i, V.power n (V.equation i) = V.power n x
    rw [Finset.prod_congr rfl fun i _ ↦ by rw [heq i], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, har, pow_one]
  have hg (n : ℕ) (hn : 1 ≤ n) : V.generator (fun _ ↦ n) ∈ V.tail 1 := by
    refine Submodule.subset_span ⟨fun _ ↦ n, ?_, rfl⟩
    show 1 ≤ ∑ _i : Fin V.arity, n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, har, one_smul]
    exact hn
  have hw' : w = (algebraMap S A h + x) • V.generator (fun _ ↦ 1) -
      algebraMap S A (qInt 2) • V.generator (fun _ ↦ 2) := by
    apply Subtype.ext
    rw [hw, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul]
    show _ = (algebraMap S A h + x) • V.mixed (fun _ ↦ 1) -
      algebraMap S A (qInt 2) • V.mixed (fun _ ↦ 2)
    rw [hm 1, hm 2, Algebra.smul_def, Algebra.smul_def, map_add]
    linear_combination
      (-algebraMap A (Localization (scalarDenoms A)) (algebraMap S A h)) * hP1 + hP2
  have hwt : w ∈ V.tail 1 := by
    rw [hw']
    exact sub_mem (Submodule.smul_mem _ _ (hg 1 le_rfl)) (Submodule.smul_mem _ _ (hg 2 (by norm_num)))
  have hsm := Submodule.smul_mem_pointwise_smul w (algebraMap S A (d 1)) (V.tail 1) hwt
  have hw1 : algebraMap S A (d 1) • w = w := by rw [hd1, map_one, one_smul]
  rw [hw1] at hsm
  have hle : (algebraMap S A (d 1)) • V.tail 1 ≤ V.level 2 1 := le_sup_right
  exact hle hsm

/-- The structure map is not injective at precision `(2, 1)`. -/
private theorem sec5c_b_not_injective {A : Type} [CommRing A] [Algebra S A]
    (U : SitePresentation S S) (h0 : U.arity = 0) (V : SitePresentation A S) (har : V.arity = 1)
    (x : A) (heq : ∀ i, V.equation i = x) (hl2 : V.lambda.lambda 2 x = x - 1)
    (hρ : IsAdmissibleOver U V (AlgHom.id S S) (Algebra.ofId S A)) :
    ¬ Function.Injective (hρ.inducedMap 2 1) := by
  intro hinj
  have h1U : (1 : Localization (scalarDenoms S)) ∈ U.mixedSpan := by
    have hm := Submodule.subset_span (R := S) (s := Set.range U.mixed) ⟨fun _ ↦ 0, rfl⟩
    rwa [sec5c_b_mixed_empty U h0] at hm
  have hmemU : algebraMap S (Localization (scalarDenoms S)) h ∈ U.mixedSpan := by
    have hm := U.mixedSpan.smul_mem h h1U
    rwa [Algebra.smul_def, mul_one] at hm
  have hz : hρ.inducedMap 2 1 (structureMk U 2 1 ⟨_, hmemU⟩) = 0 := by
    rw [IsAdmissibleOver.inducedMap_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (sec5c_b_target_mem V har x heq hl2 _ (locMap_algebraMap _ _))
  exact sec5c_b_source_ne_zero U h0 ⟨_, hmemU⟩ rfl (hinj (hz.trans (map_zero _).symm))

end Sec5cWitness

/-! ### Definition 5.2.4: the site of admissible presentations -/

section Site

variable (R : Type) [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.2.4, p. 531. An object of `𝒯_R`: a presentation with chosen equations
`(f : A ↠ R, v)` of `R` in the sense of Definition 5.2.1 (any `S`-flat `Λ`-`S`-algebra, regular list
included in `SitePresentation`). -/
structure MarkedObj where
  /-- The presenting `Λ`-`S`-algebra. -/
  A : CommAlgCat.{0} S
  /-- The augmentation and the chosen list. -/
  U : SitePresentation A R

/-- Paper: Complete Definition A.5.2.4, p. 531. The category `𝒯_R` of admissible maps, with arrows in the
direction of ring homomorphisms. -/
instance instCategoryMarkedObjSec5b : Category (MarkedObj R) where
  Hom X Y := {ρ : X.A →ₐ[S] Y.A // IsAdmissible X.U Y.U ρ}
  id X := ⟨AlgHom.id S X.A, isAdmissible_id X.U⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (AlgHom.comp_id _)
  comp_id _ := Subtype.ext (AlgHom.id_comp _)
  assoc _ _ _ := Subtype.ext (AlgHom.comp_assoc _ _ _)

variable {R}

/-- Paper: Complete Definition A.5.2.4, p. 531. The underlying algebra map of an arrow of `𝒯_R`. -/
@[expose] def MarkedObj.ring {X Y : MarkedObj R} (f : X ⟶ Y) : X.A →ₐ[S] Y.A := f.1

variable (R)

/-- Paper: Complete Definition A.5.2.4, p. 531. The topology on `𝒯_Rᵒᵖ` in which only maximal sieves cover
(as in [M, §5.1]). -/
@[expose] def markedTopology : GrothendieckTopology (MarkedObj R)ᵒᵖ := ⊥

/-- Paper: Complete Definition A.5.2.4, p. 531 (after the definition). Sheaves of `Ŝ`-modules on `𝒯_Rᵒᵖ` are
the covariant diagrams of `Ŝ`-modules on `𝒯_R`. -/
theorem markedSheaves :
    Nonempty (Sheaf (markedTopology R) (ModuleCat.{0} Sh) ≌ (MarkedObj R ⥤ ModuleCat.{0} Sh)) :=
  ⟨(sheafBotEquivalence (C := (MarkedObj R)ᵒᵖ) (ModuleCat.{0} Sh)).trans
    ((opOpEquivalence (MarkedObj R)).congrLeft)⟩

/-- Paper: Complete Definition A.5.2.4, p. 531. The identity of `𝒯_R` induces the identity at every
precision. -/
theorem inducedMapS_id (X : MarkedObj R) (a b : ℕ) :
    (isAdmissible_id X.U).inducedMapS a b = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := structureMk_surjective X.U a b x
  refine (sec5c_inducedMapS_mk (isAdmissible_id X.U) a b y).trans ?_
  exact congrArg (structureMk X.U a b) (Subtype.ext (sec5c_locMap_id _))

/-- Paper: Complete Definition A.5.2.4, p. 531, with Lemma 5.2.3. The induced maps compose. -/
theorem inducedMapS_comp {X Y Z : MarkedObj R} (f : X ⟶ Y) (g : Y ⟶ Z) (a b : ℕ) :
    (f.2.comp g.2).inducedMapS a b = (g.2.inducedMapS a b).comp (f.2.inducedMapS a b) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := structureMk_surjective X.U a b x
  refine (sec5c_inducedMapS_mk (f.2.comp g.2) a b y).trans ?_
  exact congrArg (structureMk Z.U a b) (Subtype.ext (sec5c_locMap_comp _ _ _))

/-- Paper: Complete Definition A.5.2.4, p. 531 (after the definition), with `eq:i46-structure-module`. The
structure sheaf at precision `(a, b)`, as a covariant diagram `𝒯_R → Mod(S)`; its scalar action
factors through `S/(hᵃ)`. -/
@[expose] def structureFunctor (a b : ℕ) : MarkedObj R ⥤ ModuleCat.{0} S where
  obj X := ModuleCat.of S (structureModule X.U a b)
  map f := ModuleCat.ofHom (f.2.inducedMapS a b)
  map_id X := by
    change ModuleCat.ofHom ((isAdmissible_id X.U).inducedMapS a b) = 𝟙 _
    rw [inducedMapS_id]; rfl
  map_comp f g := by
    change ModuleCat.ofHom ((f.2.comp g.2).inducedMapS a b) = _
    rw [inducedMapS_comp]; rfl

/-- Paper: Complete Definition A.5.2.4, p. 531 (after the definition). At precision `(a, b)` the scalar
action factors through `Ŝ/(hᵃ) = S/(hᵃ)`: `hᵃ` kills every structure module. -/
theorem structureModule_torsion (X : MarkedObj R) (a b : ℕ) (x : structureModule X.U a b) :
    (h ^ a : S) • x = 0 := by
  obtain ⟨y, rfl⟩ := structureMk_surjective X.U a b x
  rw [← algebraMap_smul X.A (h ^ a : S) (structureMk X.U a b y), ← map_smul, map_pow]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)

/-- Paper: Complete Definition A.5.2.4, p. 531. The arrows of `𝒯_R` inducing isomorphisms of `S`-modules at
every precision. -/
@[expose] def precisionIsos : MorphismProperty (MarkedObj R) :=
  fun _ _ f ↦ ∀ a b, Function.Bijective (f.2.inducedMap a b)

/-- Paper: Complete Definition A.5.2.4, p. 531. The category obtained from `𝒯_R` by inverting the precision
isomorphisms. -/
@[expose] def InvertedSite : Type 1 := (precisionIsos R).Localization

/-- Paper: Complete Definition A.5.2.4, p. 531. The category structure on the localized site. -/
instance instCategoryInvertedSiteSec5b : Category (InvertedSite R) :=
  inferInstanceAs (Category (precisionIsos R).Localization)

/-- Paper: Complete Definition A.5.2.4, p. 531. The localized site carries the same topology (only maximal
sieves cover). -/
@[expose] def invertedTopology : GrothendieckTopology (InvertedSite R)ᵒᵖ := ⊥

/-- Paper: Complete Definition A.5.2.4, p. 531 (after the definition). The coefficient functors factor
through the localization, applying the inverse module map to each reversed arrow. -/
theorem structureFunctor_inverts (a b : ℕ) :
    (precisionIsos R).IsInvertedBy (structureFunctor R a b) := by
  intro X Y f hf
  have hbij : Function.Bijective (f.2.inducedMapS a b) := hf a b
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (f.2.inducedMapS a b))).2 hbij

/-- Paper: Complete Definition A.5.2.4, p. 531 (after the definition). The structure sheaf at precision
`(a, b)` on the localized site. -/
@[expose] def invertedStructureFunctor (a b : ℕ) : InvertedSite R ⥤ ModuleCat.{0} S :=
  Localization.Construction.lift (structureFunctor R a b) (structureFunctor_inverts R a b)

/-- Paper: Complete Definition A.5.2.4 and Example A.5.2.5, p. 531. Non-vacuity of the localization: identities
are precision isomorphisms, and some arrow of `𝒯_S` is not (the graph inclusion `S → S[T]` of
Example 5.2.1 misses `T` at precision `(1, 2)`), so inverting the precision isomorphisms is not the
localization at all arrows. -/
theorem precisionIsos_witness :
    (∀ X : MarkedObj S, precisionIsos S (𝟙 X)) ∧
      ∃ (X Y : MarkedObj S) (f : X ⟶ Y), ¬ precisionIsos S f := by
  refine ⟨fun X a b ↦ sec5c_b_id_bijective X.U (isAdmissible_id X.U) a b, ?_⟩
  obtain ⟨U0, hε0, har0, hreg0⟩ := Presentation.empty_witness
  obtain ⟨V0, -, hline, hlist, hregV, -⟩ := Presentation.nonLambdaKernel_witness
  have har : V0.arity = 1 := by
    have hlen := congrArg List.length hlist
    rwa [List.length_ofFn, List.length_singleton] at hlen
  have heq : ∀ i, V0.equation i = Polynomial.X + 1 := fun i ↦ by
    have hm : V0.equation i ∈ List.ofFn V0.equation := by
      rw [List.mem_ofFn]
      exact ⟨i, rfl⟩
    rw [hlist] at hm
    exact List.mem_singleton.1 hm
  have hl2 : V0.lambda.lambda 2 (Polynomial.X + 1) = (Polynomial.X + 1) - 1 := by
    have e1 : V0.lambda.lambda 2 Polynomial.X = 0 := hline.lambda_eq_zero le_rfl
    have e2 : V0.lambda.lambda 2 (1 : Polynomial S) = 0 :=
      V0.special.isLine_one.lambda_eq_zero le_rfl
    rw [V0.lambda.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ V0.lambda.lambda i Polynomial.X * V0.lambda.lambda j 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e1, e2, Nat.sub_self, Nat.reduceSub,
      Nat.sub_zero, V0.lambda.lambda_zero, V0.lambda.lambda_one, mul_zero, mul_one,
      zero_add, add_zero, add_sub_cancel_right]
  have hadm : IsAdmissible (U0.toSite hreg0) (V0.toSite hregV) (Algebra.ofId S (Polynomial S)) :=
    sec5c_b_admissible (U0.toSite hreg0) har0 U0.isLine_q hε0 (V0.toSite hregV) V0.isLine_q
  refine ⟨⟨CommAlgCat.of S S, U0.toSite hreg0⟩, ⟨CommAlgCat.of S (Polynomial S), V0.toSite hregV⟩,
    ⟨Algebra.ofId S (Polynomial S), hadm⟩, fun hbij ↦ ?_⟩
  exact sec5c_b_not_injective (U0.toSite hreg0) har0 (V0.toSite hregV) har _ heq hl2 hadm
    (hbij 2 1).1

end Site

end Masullo.ADI.Globalization
