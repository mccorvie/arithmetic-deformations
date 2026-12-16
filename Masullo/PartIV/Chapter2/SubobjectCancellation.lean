module

public import Masullo.PartIV.Chapter2.ElementaryDivisors
import Masullo.PartIV.Chapter2.SubobjectCancellation_Imports

/-! Complete, Part IV, Chapter 2, §IV.2.3.2 ("Subobjects and the contribution from the origin"),
pp. 416–417, including Lemma IV.2.3.2.1 (`sht:cancel`).

This module develops the generic-space subobject formalism for a shtuka `X : Shtuka G (𝓞 F) r`
over `R = A = 𝓞 F` and connects it directly to the proved pillars
`Masullo.PartIV.Chapter2.HN.LocalDeterminant`, `HN.WeightedCancellation`, and `HN.FiniteDivisors`:
* Generic vector space `W = M ⊗_S K` where `K = Frac(S)`, finite-dimensional of dimension `r`.
* Injectivity of both maps `i_w` and `φ_w ∘ i_w` from `S` to `P_j` (for all `j ≥ 0`), inducing
  the field embedding `K ↪ P_j` and the extended subspaces `U_j ⊆ M_j` on every punctured disc
  (including the origin `j = 0`).
* Stability `α_{w,j+1}(f_{j+1}^* U_j) = U_{j+1}` and the bounded lattice `StableSubspace X`.
* Saturated lattices `U_j^+ = M_j^+ ∩ U_j` and quotient lattices `(W/U)_j^+ = M_j^+ / U_j^+`
  (eq. (IV.2.3.2.1) `sht:saturate`), freeness of `(W/U)_j^+` over `P_j^+` (directly via
  `HN.quotient_free_rank`), exactness for flags (directly via `HN.saturated_flag`), local
  additivity for a stable subspace and its quotient (`HN.localDegree_exact`), and preservation of
  induced lattices and degree zero when `α_{w,j+1}` preserves the ambient lattices
  (`HN.divisorDegree_of_map_eq`).
* Lemma IV.2.3.2.1 (`sht:cancel`, p. 417):
  - Saturation correction `c_{w,j} = length_{P_j^+}(T_j^+ / (U_j^+ + U_j'^+))` for `j ≥ 0`
    (`HN.correction`).
  - Zero-space convention `δ_{w,j}(0) = 0`.
  - Equation (IV.2.3.2.2) (`sht:tele`): `δ_{w,j+1}(T) + δ_{w,j+1}(I) - δ_{w,j+1}(U) - δ_{w,j+1}(U')
    = c_{w,j} - c_{w,j+1}` (connecting directly to `HN.localDeterminant_cancellation`).
  - Eventual vanishing `∃ N, ∀ j ≥ N, c_{w,j} = 0` at each place `w` (connecting to
    `HN.FiniteDivisors`).
  - Placewise telescoping sum `∑_{j ≥ 1} (δ(T) + δ(I) - δ(U) - δ(U')) = c_{w,0} ≥ 0`
    (`HN.localCancellation_eq_of_cutoff`).
  - Equation (IV.2.3.2.3) (`sht:submod`): global supermodularity
    `deg(U) + deg(U') ≤ deg(I) + deg(T)` for arbitrary nonnegative place weights `wt` under
    `HasFiniteSupport X` (and also on retaining a finite set of places `S`), connecting directly to
    `HN.weightedDegree_add_ge_of_cutoff`.

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `G : IntegralModel c`,
`hw : w.asIdeal.LiesOver v.asIdeal`, `hfin : HasFiniteSupport X`) are passed explicitly rather than
via proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Generic space `W = M ⊗_S K`, embeddings `S → P_j`, and stable subspaces -/

section GenericSubspaces

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.3.2, p. 416. The generic vector space `W = M ⊗_S K` of a shtuka `X`
over `R = A = 𝓞 F`, where `K = Frac(S) = FractionRing (GlobalDisc F H (𝓞 F))`. -/
@[expose] def GenericSpace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) : Type _ :=
  FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] X.carrier

instance instAddCommGroupGenericSpace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    AddCommGroup (GenericSpace X) :=
  inferInstanceAs
    (AddCommGroup (FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] X.carrier))

instance instModuleGenericSpace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    Module (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) :=
  inferInstanceAs
    (Module (FractionRing (GlobalDisc F H (𝓞 F)))
      (FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] X.carrier))

/-- Paper: Complete IV.2.3.2, p. 416. The generic vector space `W = M ⊗_S K` is finite-dimensional
over `K = Frac(S)`. -/
theorem genericSpace_finite {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    Module.Finite (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) := by
  exact inferInstanceAs (Module.Finite (FractionRing (GlobalDisc F H (𝓞 F)))
    (FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] X.carrier))

/-- Paper: Complete IV.2.3.2, p. 416. The generic vector space `W = M ⊗_S K` has `K`-dimension
equal to the rank `r` of the shtuka `X`. -/
theorem finrank_genericSpace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) = r := by
  let S := GlobalDisc F H (𝓞 F)
  let K := FractionRing S
  let p : PrimeSpectrum K := ⊥
  have h := Module.rankAtStalk_baseChange (R := S) (M := X.carrier) p
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, X.rank_eq] at h
  exact h

section DiscInjectivity

private def baseLocalDiscEquiv (w : HeightOneSpectrum (𝓞 H)) :
    PowerSeries (w.adicCompletionIntegers H) ≃+* LocalDisc F H w (𝓞 F) :=
  RingEquiv.ofBijective (LocalDisc.fromBase F H w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
     PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩

private theorem localFamilyDiscMap_injective (w : HeightOneSpectrum (𝓞 H)) :
    Function.Injective (localFamilyDiscMap F H w (𝓞 F)) := by
  apply PowerSeries.map_injective
  let e := (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (𝓞 H)).symm
  have he : (LocalCoeffRing.fromBaseTensor F H w (𝓞 F)) ∘ e =
      (LocalCoeffRing.fromInt F H w (𝓞 F)) ∘
        algebraMap (𝓞 H) (w.adicCompletionIntegers H) := by
    funext x
    simp only [Function.comp_apply, e, Algebra.TensorProduct.rid_symm_apply,
      LocalCoeffRing.fromBaseTensor_tmul, map_one, mul_one]
  have hinj : Function.Injective ((LocalCoeffRing.fromBaseTensor F H w (𝓞 F)) ∘ e) := by
    rw [he]
    exact (LocalCoeffRing.fromInt_bijective F H w).injective.comp
      (FaithfulSMul.algebraMap_injective _ _)
  intro x y hxy
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  exact congrArg e (hinj hxy)

private theorem toPuncturedDisc_injective (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Function.Injective (toPuncturedDisc G v w (𝓞 F) j) := by
  let D := LocalDisc F H w (𝓞 F)
  let B := LocalDiscInv F H v w (𝓞 F)
  let C := DivisionDisc G v w (𝓞 F) j
  let P := PuncturedDivisionDisc G v w (𝓞 F) j
  let π := localDiscUniformizer F H v w (𝓞 F)
  let t := divisionFactorInv G v w (𝓞 F) j
  let I := Ideal.span {t}
  let e := baseLocalDiscEquiv (F := F) w
  let : IsDomain D := e.symm.injective.isDomain e.symm
  let : IsNoetherianRing D := isNoetherianRing_of_ringEquiv _ e
  let s := canonicalLocalGround g hw
  have hπ : π = e (PowerSeries.C (s.intMap (canonicalLocalUniformizer v))) := by
    rw [canonicalLocalUniformizer_eq, s.intMap_extends]
    rfl
  have hπne : π ≠ 0 := by
    rw [hπ, ne_eq, ← e.map_zero, e.injective.eq_iff, ← PowerSeries.C.map_zero,
      PowerSeries.C_injective.eq_iff]
    exact (localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v)).ne_zero
  let : IsDomain B := IsLocalization.Away.isDomain B hπne
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers π) B inferInstance
  let : IsDomain C := divisionDisc_isDomain G hw j
  let : IsFractionRing C P := puncturedDivisionDisc_isFractionRing G hw j
  have hI : I ≠ ⊤ := by
    intro h
    exact (divisionFactorDisc_irreducible G hw j).not_isUnit
      ((Ideal.span_singleton_eq_top.mp h).map (algebraMap B C))
  have hDB : Function.Injective (algebraMap D B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hπne)
  have hBC : Function.Injective (algebraMap B C) :=
    AdicCompletion.of_injective_iff.mpr (IsHausdorff.of_isDomain I hI)
  exact (IsFractionRing.injective C P).comp (hBC.comp hDB)

end DiscInjectivity

/-- Paper: Complete IV.2.3.2, p. 416. The natural map `i_w : S → P_j` is injective for every
`w ∣ v` and `j : ℕ` (including `j = 0` at the origin), by localization at `(d_{v,j})` and
separation. -/
theorem globalToPuncturedDisc_injective (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Function.Injective (globalToPuncturedDisc G v w (𝓞 F) j) :=
  (toPuncturedDisc_injective G hw j).comp (localFamilyDiscMap_injective w)

/-- Paper: Complete IV.2.3.2, p. 416. The Frobenius-twisted map `φ_w ∘ i_w : S → P_j` is also
injective for every `w ∣ v` and `j : ℕ` (using additionally that `Φ_v` has nonzero linear term). -/
theorem frobGlobalToPuncturedDisc_injective (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Function.Injective
      (legMap G (canonicalLocalGround g hw) (𝓞 F) (toPuncturedDisc G v w (𝓞 F) j) 1) := by
  let s := canonicalLocalGround g hw
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) 0) := puncturedDivisionDiscField G hw 0
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) 1) := puncturedDivisionDiscField G hw 1
  have hcomp : Function.Injective
      ((toPuncturedDisc G v w (𝓞 F) 1).comp (familyLocalFrobenius G s (𝓞 F))) := by
    rw [← puncturedDiscFrob_comp_toPuncturedDisc G (𝓞 F) s 0]
    exact (puncturedDiscFrob G (𝓞 F) s 0).injective.comp (toPuncturedDisc_injective G hw 0)
  have hfrob : Function.Injective (familyLocalFrobenius G s (𝓞 F)) :=
    Function.Injective.of_comp (f := toPuncturedDisc G v w (𝓞 F) 1) hcomp
  rw [legMap, pow_one]
  exact (toPuncturedDisc_injective G hw j).comp (hfrob.comp (localFamilyDiscMap_injective w))

/-- Paper: Complete IV.2.3.2, p. 416. The field embedding `K = Frac(S) ↪ P_j` induced by the
injective homomorphism `i_w : S → P_j` into the field `P_j`. -/
def genericFieldToPuncturedDisc (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    FractionRing (GlobalDisc F H (𝓞 F)) →+* PuncturedDivisionDisc G v w (𝓞 F) j :=
  letI := puncturedDivisionDiscField G hw j
  IsFractionRing.lift (globalToPuncturedDisc_injective G hw j)

/-- Characterizing equation for `genericFieldToPuncturedDisc` on elements of `S`. -/
theorem genericFieldToPuncturedDisc_algebraMap (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (x : GlobalDisc F H (𝓞 F)) :
    genericFieldToPuncturedDisc G hw j
        (algebraMap (GlobalDisc F H (𝓞 F)) (FractionRing (GlobalDisc F H (𝓞 F))) x) =
      globalToPuncturedDisc G v w (𝓞 F) j x := by
  let := puncturedDivisionDiscField G hw j
  exact IsFractionRing.lift_algebraMap (globalToPuncturedDisc_injective G hw j) x

section GenericToPullbackAux

private def genericToPullbackAux {S K P : Type*} [CommRing S] [CommRing K] [Algebra S K]
    [CommRing P] {g : S →+* P} {φ : K →+* P} (hφ : ∀ s : S, φ (algebraMap S K s) = g s)
    (M : Type*) [AddCommGroup M] [Module S M] :
    (K ⊗[S] M) →ₛₗ[φ] PullbackModule g M :=
  letI : Module S (PullbackModule g M) := Module.compHom _ g
  let bilin : K →ₗ[S] M →ₗ[S] PullbackModule g M :=
    { toFun := fun k =>
        { toFun := fun m => PullbackModule.tmul g (φ k) m
          map_add' := fun m₁ m₂ => PullbackModule.tmul_add g (φ k) m₁ m₂
          map_smul' := fun s m => by
            change PullbackModule.tmul g (φ k) (s • m) = g s • PullbackModule.tmul g (φ k) m
            rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, mul_comm] }
      map_add' := fun k₁ k₂ => by
        ext m
        change PullbackModule.tmul g (φ (k₁ + k₂)) m =
          PullbackModule.tmul g (φ k₁) m + PullbackModule.tmul g (φ k₂) m
        rw [map_add]
        exact TensorProduct.add_tmul _ _ m
      map_smul' := fun s k => by
        ext m
        change PullbackModule.tmul g (φ (s • k)) m = g s • PullbackModule.tmul g (φ k) m
        rw [Algebra.smul_def, map_mul, hφ s, PullbackModule.smul_tmul] }
  let fS : K ⊗[S] M →ₗ[S] PullbackModule g M := TensorProduct.lift bilin
  { toFun := fS
    map_add' := fS.map_add
    map_smul' := fun k x => by
      refine TensorProduct.inductionOn (motive := fun x => fS (k • x) = φ k • fS x) x ?_ ?_
      · intro k' m
        change fS ((k * k') ⊗ₜ[S] m) = φ k • fS (k' ⊗ₜ[S] m)
        simp only [fS, TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
          PullbackModule.smul_tmul]
      · intro x₁ x₂ hx₁ hx₂
        rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂] }

private theorem genericToPullbackAux_tmul {S K P : Type*} [CommRing S] [CommRing K] [Algebra S K]
    [CommRing P] {g : S →+* P} {φ : K →+* P} (hφ : ∀ s : S, φ (algebraMap S K s) = g s)
    {M : Type*} [AddCommGroup M] [Module S M] (k : K) (m : M) :
    genericToPullbackAux hφ M (k ⊗ₜ[S] m) = PullbackModule.tmul g (φ k) m := by
  rfl

end GenericToPullbackAux

/-- Paper: Complete IV.2.3.2, p. 416. The canonical semilinear map `W = M ⊗_S K → M_j`
covering `K ↪ P_j`, sending `k ⊗ m` to `φ(k) ⊗ m`. -/
def genericToPunctured {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    GenericSpace X →ₛₗ[genericFieldToPuncturedDisc G hw j]
      PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier :=
  genericToPullbackAux (genericFieldToPuncturedDisc_algebraMap G hw j) X.carrier

/-- Characterizing equation for `genericToPunctured` on pure tensors `k ⊗ m`. -/
theorem genericToPunctured_tmul {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (k : FractionRing (GlobalDisc F H (𝓞 F))) (m : X.carrier) :
    genericToPunctured X hw j (k ⊗ₜ[GlobalDisc F H (𝓞 F)] m) =
      PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j)
        (genericFieldToPuncturedDisc G hw j k) m := by
  exact genericToPullbackAux_tmul (genericFieldToPuncturedDisc_algebraMap G hw j) k m

/-- Paper: Complete IV.2.3.2, p. 416. The `P_j`-subspace `U_j ⊆ M_j` on the `j`-th punctured
disc (including the origin `j = 0`) induced by a `K`-subspace `U ⊆ W`. -/
@[expose] def inducedPuncturedSubspace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Submodule (PuncturedDivisionDisc G v w (𝓞 F) j)
      (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier) :=
  Submodule.span (PuncturedDivisionDisc G v w (𝓞 F) j)
    (genericToPunctured X hw j '' (U : Set (GenericSpace X)))

/-- Scalar extension `f^* U` of a submodule `U ⊆ M` along `f : R →+* S` inside `PullbackModule f M`,
avoiding `ScalarTarget` wrappers in public statements. -/
@[expose] def baseChangePullbackSubmodule {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type*} [AddCommGroup M] [Module R M] (U : Submodule R M) :
    Submodule S (PullbackModule f M) :=
  Submodule.span S (PullbackModule.toBase f M '' (U : Set M))

/-- Paper: Complete IV.2.3.2, p. 416. Local stability of a `K`-subspace `U ⊆ W` at the pair
`(w, j + 1)`: `α_{w,j+1}(f_{j+1}^* U_j) = U_{j+1}`. -/
@[expose] def IsStableAt {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : Prop :=
  (baseChangePullbackSubmodule (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
      (inducedPuncturedSubspace X U hw j)).map (X.edge v w hw j).toLinearMap =
    inducedPuncturedSubspace X U hw (j + 1)

/-- Paper: Complete IV.2.3.2, p. 416. Global stability of a `K`-subspace `U ⊆ W`:
`α_{w,j+1}(f_{j+1}^* U_j) = U_{j+1}` at every finite place `w ∣ v` and every division level
`j + 1 ≥ 1`. -/
@[expose] def IsStable {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ), IsStableAt X U v w hw j

section ZeroSubspace

private theorem inducedPuncturedSubspace_bot {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    inducedPuncturedSubspace X ⊥ hw j = ⊥ := by
  rw [inducedPuncturedSubspace, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_zero_singleton]

private theorem baseChangePullbackSubmodule_bot {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) :
    baseChangePullbackSubmodule f (⊥ : Submodule R M) = ⊥ := by
  rw [baseChangePullbackSubmodule, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_zero_singleton]

end ZeroSubspace

/-- The zero subspace `0 ⊆ W` is stable. -/
theorem isStable_bot {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    IsStable X ⊥ := by
  intro v w hw j
  rw [IsStableAt, inducedPuncturedSubspace_bot, inducedPuncturedSubspace_bot,
    baseChangePullbackSubmodule_bot, Submodule.map_bot]

section PullbackSubmodules

private theorem baseChangePullbackSubmodule_eq {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) (U : Submodule R M) :
    letI : Algebra R S := f.toAlgebra
    baseChangePullbackSubmodule f U = U.baseChange S := by
  let : Algebra R S := f.toAlgebra
  rw [baseChangePullbackSubmodule, Submodule.baseChange_eq_span, Submodule.map_coe]
  simp only [PullbackModule.toBase_apply, TensorProduct.mk_apply]
  rfl

private theorem baseChangePullbackSubmodule_top {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) :
    baseChangePullbackSubmodule f (⊤ : Submodule R M) = ⊤ := by
  let : Algebra R S := f.toAlgebra
  exact (baseChangePullbackSubmodule_eq f _).trans (Submodule.baseChange_top S)

private theorem baseChangePullbackSubmodule_sup {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) (U V : Submodule R M) :
    baseChangePullbackSubmodule f (U ⊔ V) =
      baseChangePullbackSubmodule f U ⊔ baseChangePullbackSubmodule f V := by
  let : Algebra R S := f.toAlgebra
  exact (baseChangePullbackSubmodule_eq f _).trans
    ((Submodule.baseChange_sup S U V).trans
      (congrArg₂ (· ⊔ ·) (baseChangePullbackSubmodule_eq f U).symm
        (baseChangePullbackSubmodule_eq f V).symm))

private theorem baseChangePullbackSubmodule_inf {R S M : Type*} [Field R] [Field S]
    [AddCommGroup M] [Module R M] (f : R →+* S) (U V : Submodule R M) :
    baseChangePullbackSubmodule f (U ⊓ V) =
      baseChangePullbackSubmodule f U ⊓ baseChangePullbackSubmodule f V := by
  let : Algebra R S := f.toAlgebra
  have h : (U ⊓ V).baseChange S = U.baseChange S ⊓ V.baseChange S := by
    rw [← Submodule.map_comap_subtype, Submodule.baseChange_map, Submodule.baseChange_comap,
      Submodule.map_comap_eq, LinearMap.range_baseChange, Submodule.range_subtype]
  exact (baseChangePullbackSubmodule_eq f _).trans
    (h.trans (congrArg₂ (· ⊓ ·) (baseChangePullbackSubmodule_eq f U).symm
      (baseChangePullbackSubmodule_eq f V).symm))

end PullbackSubmodules

section GenericScalarExtension

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}
variable {G : IntegralModel c} {r : ℕ}
variable (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)}
variable {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)

private def tensorPullbackEquiv {R K M : Type*} [CommRing R] [CommRing K]
    [AddCommGroup M] [Module R M] (i : R →+* K) {a : Algebra R K} (h : a = i.toAlgebra) :
    letI : Algebra R K := a
    (K ⊗[R] M) ≃ₗ[K] PullbackModule i M := by
  subst a
  exact LinearEquiv.refl K (PullbackModule i M)

private theorem tensorPullbackEquiv_tmul {R K M : Type*} [CommRing R] [CommRing K]
    [AddCommGroup M] [Module R M] (i : R →+* K) {a : Algebra R K} (h : a = i.toAlgebra)
    (k : K) (m : M) :
    letI : Algebra R K := a
    tensorPullbackEquiv i h (k ⊗ₜ[R] m) = PullbackModule.tmul i k m := by
  subst a
  rfl

private def genericPullbackEquiv :
    PullbackModule (genericFieldToPuncturedDisc G hw j) (GenericSpace X)
      ≃ₗ[PuncturedDivisionDisc G v w (𝓞 F) j]
        PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier :=
  let i := algebraMap (GlobalDisc F H (𝓞 F)) (FractionRing (GlobalDisc F H (𝓞 F)))
  let φ := genericFieldToPuncturedDisc G hw j
  let h : φ.comp i = globalToPuncturedDisc G v w (𝓞 F) j :=
    RingHom.ext (genericFieldToPuncturedDisc_algebraMap G hw j)
  let e : GenericSpace X ≃ₗ[FractionRing (GlobalDisc F H (𝓞 F))] PullbackModule i X.carrier :=
    tensorPullbackEquiv i toAlgebra_algebraMap.symm
  (PullbackModule.mapEquiv φ e).trans
    ((PullbackModule.compEquiv i φ X.carrier).trans (PullbackModule.congr h X.carrier))

private theorem inducedPuncturedSubspace_eq
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) :
    inducedPuncturedSubspace X U hw j =
      (baseChangePullbackSubmodule (genericFieldToPuncturedDisc G hw j) U).map
        (genericPullbackEquiv X hw j).toLinearMap := by
  let φ := genericFieldToPuncturedDisc G hw j
  let e := genericPullbackEquiv X hw j
  have he (x : GenericSpace X) :
      e (PullbackModule.toBase φ (GenericSpace X) x) = genericToPunctured X hw j x := by
    refine TensorProduct.inductionOn (motive := fun x : GenericSpace X =>
      e (PullbackModule.toBase φ (GenericSpace X) x) = genericToPunctured X hw j x) x ?_ ?_
    · intro k m
      let S := GlobalDisc F H (𝓞 F)
      let K := FractionRing S
      let i := algebraMap S K
      let e₀ : GenericSpace X ≃ₗ[K] PullbackModule i X.carrier :=
        tensorPullbackEquiv i toAlgebra_algebraMap.symm
      let h : φ.comp i = globalToPuncturedDisc G v w (𝓞 F) j :=
        RingHom.ext (genericFieldToPuncturedDisc_algebraMap G hw j)
      let e₁ := PullbackModule.compEquiv i φ X.carrier
      let e₂ := PullbackModule.congr h X.carrier
      have ht : e₀ (k ⊗ₜ[S] m) = PullbackModule.tmul i k m :=
        tensorPullbackEquiv_tmul i toAlgebra_algebraMap.symm k m
      let y : GenericSpace X := k ⊗ₜ[S] m
      have hm : PullbackModule.mapEquiv φ e₀ (PullbackModule.toBase φ (GenericSpace X) y) =
          PullbackModule.tmul φ 1 (PullbackModule.tmul i k m) :=
        (congrArg (PullbackModule.mapEquiv φ e₀) (PullbackModule.toBase_apply φ y)).trans
          ((PullbackModule.mapEquiv_tmul φ e₀ 1 y).trans
            (congrArg (PullbackModule.tmul φ 1) ht))
      calc
        _ = e₂ (e₁ (PullbackModule.tmul φ 1 (PullbackModule.tmul i k m))) :=
          congrArg (fun y => e₂ (e₁ y)) hm
        _ = e₂ (PullbackModule.tmul (φ.comp i) (1 * φ k) m) :=
          congrArg e₂ (PullbackModule.compEquiv_tmul i φ 1 k m)
        _ = PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) (1 * φ k) m :=
          PullbackModule.congr_tmul h _ _
        _ = _ := by rw [one_mul, genericToPunctured_tmul]
    · intro x y hx hy
      exact (congrArg e ((PullbackModule.toBase φ (GenericSpace X)).map_add x y)).trans
        ((e.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans
          ((genericToPunctured X hw j).map_add x y).symm))
  rw [inducedPuncturedSubspace, baseChangePullbackSubmodule, Submodule.map_span, Set.image_image]
  congr 1
  exact congrArg (fun f => f '' (U : Set (GenericSpace X))) (funext fun x => (he x).symm)

private theorem inducedPuncturedSubspace_top :
    inducedPuncturedSubspace X ⊤ hw j = ⊤ := by
  rw [inducedPuncturedSubspace_eq, baseChangePullbackSubmodule_top, Submodule.map_top,
    LinearEquiv.range]

private theorem inducedPuncturedSubspace_sup
    (U V : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) :
    inducedPuncturedSubspace X (U ⊔ V) hw j =
      inducedPuncturedSubspace X U hw j ⊔ inducedPuncturedSubspace X V hw j := by
  simp only [inducedPuncturedSubspace_eq, baseChangePullbackSubmodule_sup, Submodule.map_sup]

private theorem inducedPuncturedSubspace_inf
    (U V : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) :
    inducedPuncturedSubspace X (U ⊓ V) hw j =
      inducedPuncturedSubspace X U hw j ⊓ inducedPuncturedSubspace X V hw j := by
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) j) := puncturedDivisionDiscField G hw j
  simp only [inducedPuncturedSubspace_eq, baseChangePullbackSubmodule_inf,
    Submodule.map_inf _ (genericPullbackEquiv X hw j).injective]

end GenericScalarExtension

/-- The ambient generic space `W` is stable. -/
theorem isStable_top {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    IsStable X ⊤ := by
  intro v w hw j
  simp only [IsStableAt, inducedPuncturedSubspace_top, baseChangePullbackSubmodule_top,
    Submodule.map_top, LinearEquiv.range]

section StableAtLattice

private theorem isStableAt_sup {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    {hw : w.asIdeal.LiesOver v.asIdeal} {j : ℕ}
    (h : IsStableAt X U v w hw j) (h' : IsStableAt X U' v w hw j) :
    IsStableAt X (U ⊔ U') v w hw j := by
  simp only [IsStableAt] at h h'
  simp only [IsStableAt, inducedPuncturedSubspace_sup, baseChangePullbackSubmodule_sup,
    Submodule.map_sup, h, h']

private theorem isStableAt_inf {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    {hw : w.asIdeal.LiesOver v.asIdeal} {j : ℕ}
    (h : IsStableAt X U v w hw j) (h' : IsStableAt X U' v w hw j) :
    IsStableAt X (U ⊓ U') v w hw j := by
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) j) := puncturedDivisionDiscField G hw j
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)) :=
    puncturedDivisionDiscField G hw (j + 1)
  simp only [IsStableAt] at h h'
  simp only [IsStableAt, inducedPuncturedSubspace_inf, baseChangePullbackSubmodule_inf,
    Submodule.map_inf _ (X.edge v w hw j).injective, h, h']

end StableAtLattice

/-- Sums of stable subspaces are stable. -/
theorem isStable_sup {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : IsStable X U) (hU' : IsStable X U') :
    IsStable X (U ⊔ U') :=
  fun v w hw j => isStableAt_sup X (hU v w hw j) (hU' v w hw j)

/-- Intersections of stable subspaces are stable. -/
theorem isStable_inf {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : IsStable X U) (hU' : IsStable X U') :
    IsStable X (U ⊓ U') :=
  fun v w hw j => isStableAt_inf X (hU v w hw j) (hU' v w hw j)

/-- Paper: Complete IV.2.3.2–IV.2.3.3, pp. 416–417. The lattice of stable `K`-subspaces of
`W = M ⊗_S K`. -/
@[ext] structure StableSubspace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) where
  /-- Underlying `K`-subspace of `W`. -/
  toSubmodule : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)
  /-- Stability under every local comparison `α_{w, j+1}`. -/
  isStable : IsStable X toSubmodule

instance instLatticeStableSubspace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    Lattice (StableSubspace X) where
  le U V := U.toSubmodule ≤ V.toSubmodule
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := StableSubspace.ext (le_antisymm h₁ h₂)
  sup U V := ⟨U.toSubmodule ⊔ V.toSubmodule, isStable_sup X U.isStable V.isStable⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf U V := ⟨U.toSubmodule ⊓ V.toSubmodule, isStable_inf X U.isStable V.isStable⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂

instance instBoundedOrderStableSubspace {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    BoundedOrder (StableSubspace X) where
  top := ⟨⊤, isStable_top X⟩
  le_top U := show U.toSubmodule ≤ ⊤ from le_top
  bot := ⟨⊥, isStable_bot X⟩
  bot_le U := show (⊥ : Submodule _ _) ≤ U.toSubmodule from bot_le

end GenericSubspaces

/-! ### Saturated lattices (IV.2.3.2.1), subspace degrees, and exactness -/

section SaturatedLattices

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.3.2, (IV.2.3.2.1) (`sht:saturate`), p. 416. The saturated lattice
`U_j^+ = M_j^+ ∩ U_j` over the discrete valuation ring `P^+_{w,j,A}`, directly via
`HN.saturated`. -/
@[expose] def saturatedLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Submodule (DivisionDisc G v w (𝓞 F) j)
      (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier) :=
  letI := divisionDisc_isDomain G hw j
  letI := divisionDisc_isDiscreteValuationRing G hw j
  letI := puncturedDivisionDiscField G hw j
  letI := puncturedDivisionDisc_isFractionRing G hw j
  HN.saturated (ambientLattice X v w j) (inducedPuncturedSubspace X U hw j)

/-- Paper: Complete IV.2.3.2, (IV.2.3.2.1) (`sht:saturate`), p. 416. The quotient lattice
`(W / U)_j^+ = M_j^+ / U_j^+`, realized as the projection of `M_j^+` in `M_j / U_j` (canonically
isomorphic to `M_j^+ / U_j^+` via `HN.quotientProjection`). -/
@[expose] def quotientLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Submodule (DivisionDisc G v w (𝓞 F) j)
      (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier ⧸
        inducedPuncturedSubspace X U hw j) :=
  (ambientLattice X v w j).map
    ((inducedPuncturedSubspace X U hw j).mkQ.restrictScalars (DivisionDisc G v w (𝓞 F) j))

/-- Paper: Complete IV.2.3.2, p. 416. The quotient lattice `(W / U)_j^+ = M_j^+ / U_j^+` is free
over the discrete valuation ring `P^+_{w,j,A}` of rank `dim_{P_j}(M_j / U_j)` (directly via
`HN.quotient_free_rank`). -/
theorem quotientLattice_free_rank {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := puncturedDivisionDiscField G hw j
    Module.Free (DivisionDisc G v w (𝓞 F) j)
        (ambientLattice X v w j ⧸
          (saturatedLattice X U hw j).comap (ambientLattice X v w j).subtype) ∧
      Module.finrank (DivisionDisc G v w (𝓞 F) j)
          (ambientLattice X v w j ⧸
            (saturatedLattice X U hw j).comap (ambientLattice X v w j).subtype) =
        Module.finrank (PuncturedDivisionDisc G v w (𝓞 F) j)
          (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier ⧸
            inducedPuncturedSubspace X U hw j) := by
  have : IsDomain (DivisionDisc G v w (𝓞 F) j) := divisionDisc_isDomain G hw j
  have : IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) j) :=
    divisionDisc_isDiscreteValuationRing G hw j
  let := puncturedDivisionDiscField G hw j
  have : IsFractionRing (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j) :=
    puncturedDivisionDisc_isFractionRing G hw j
  have : (ambientLattice X v w j).IsFullLattice (PuncturedDivisionDisc G v w (𝓞 F) j) :=
    ambientLattice_isFullLattice X hw j
  exact HN.quotient_free_rank (ambientLattice X v w j) (inducedPuncturedSubspace X U hw j)

/-- Paper: Complete IV.2.3.2, p. 416. Exactness of saturation for a flag `U ≤ T`: saturating
`T_j / U_j` inside the quotient lattice `(W / U)_j^+` agrees with projecting `T_j^+` into
`M_j / U_j` (directly via `HN.saturated_flag`). -/
theorem saturatedLattice_flag_exact {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U T : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)} (hUT : U ≤ T)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    letI := puncturedDivisionDiscField G hw j
    letI := puncturedDivisionDisc_isFractionRing G hw j
    HN.saturated (quotientLattice X U hw j)
        ((inducedPuncturedSubspace X T hw j).map (inducedPuncturedSubspace X U hw j).mkQ) =
      (saturatedLattice X T hw j).map
        ((inducedPuncturedSubspace X U hw j).mkQ.restrictScalars (DivisionDisc G v w (𝓞 F) j)) := by
  have : IsDomain (DivisionDisc G v w (𝓞 F) j) := divisionDisc_isDomain G hw j
  have : IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) j) :=
    divisionDisc_isDiscreteValuationRing G hw j
  let := puncturedDivisionDiscField G hw j
  have : IsFractionRing (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j) :=
    puncturedDivisionDisc_isFractionRing G hw j
  have hsub : inducedPuncturedSubspace X U hw j ≤ inducedPuncturedSubspace X T hw j :=
    Submodule.span_mono (Set.image_mono hUT)
  exact HN.saturated_flag (ambientLattice X v w j) hsub

/-- Paper: Complete IV.2.3.2, p. 416. The numerical expression via `HN.divisorDegree` for the
saturated lattices `U_j^+` and `U_{j+1}^+`. It gives the local degree when `U` is stable at the edge. -/
@[expose] def rawSubspaceLocalDegree {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : ℤ :=
  let s := canonicalLocalGround g hw
  letI := divisionDisc_isDomain G hw j
  letI := divisionDisc_isDiscreteValuationRing G hw j
  letI := divisionDisc_isDomain G hw (j + 1)
  letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  letI := puncturedDivisionDiscField G hw j
  letI := puncturedDivisionDiscField G hw (j + 1)
  letI := puncturedDivisionDisc_isFractionRing G hw j
  letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  pullbackDivisorDegree
    (divisionDiscFrob G (𝓞 F) s j) (puncturedDiscFrob G (𝓞 F) s j)
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j)
    (X.edge v w hw j) (ambientLattice X v w j) (ambientLattice X v w (j + 1))
    (inducedPuncturedSubspace X U hw j) (inducedPuncturedSubspace X U hw (j + 1))

/-- Paper: Complete IV.2.3.2, p. 416; Definition IV.2.3.1.1, (IV.2.3.1.2). The numerical
finite-sum expression for the weighted degree of a subspace of `W`. Its domain as a degree
requires stability and finite modification support at the places being summed. -/
@[expose] def rawSubspaceDegreeWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) : ℝ :=
  ∑ᶠ w : HeightOneSpectrum (𝓞 H),
    wt w * ((∑ᶠ j : ℕ, rawSubspaceLocalDegree X U (liesOver_placeBelow F H w) j : ℤ) : ℝ)

/-- Paper: Complete IV.2.3.2–IV.2.3.3, pp. 416–417. The numerical slope expression
`deg(U) / dim_K(U)`. It gives the slope when the degree is defined and `U` has positive dimension. -/
@[expose] def rawSubspaceSlopeWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)) : ℝ :=
  rawSubspaceDegreeWith wt X U / (Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U : ℝ)

section GuardedDegrees

variable {G : IntegralModel c} {r : ℕ}
variable (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r)
variable (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))

/-- Paper: Complete IV.2.3.2, p. 416. The local degree of a subspace stable at the edge
`(w, j + 1)`, computed with its saturated lattices. -/
@[expose] def subspaceLocalDegree {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (_hs : IsStableAt X U v w hw j) : ℤ :=
  rawSubspaceLocalDegree X U hw j

/-- Paper: Complete IV.2.3.2, p. 416; Definition IV.2.3.1.1, (IV.2.3.1.2). The weighted global
degree of a stable subspace of a shtuka with finite support. -/
@[expose] def subspaceDegreeWith (_hf : HasFiniteSupport X) (_hs : IsStable X U) : ℝ :=
  rawSubspaceDegreeWith wt X U

/-- Paper: Complete IV.2.3.3, p. 417. The weighted slope of a nonzero stable subspace of a
shtuka with finite support. -/
@[expose] def subspaceSlopeWith (_hf : HasFiniteSupport X) (_hs : IsStable X U) (_hne : U ≠ ⊥) : ℝ :=
  rawSubspaceSlopeWith wt X U

end GuardedDegrees

section PullbackLocalDegree

variable {O S K E V W : Type*}
variable [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
variable [Field K] [Algebra O K] [IsFractionRing O K]
variable [Field E] [Algebra S E] [IsFractionRing S E]
variable [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
variable [AddCommGroup W] [Module S W] [Module E W] [IsScalarTower S E W]
variable (f₀ : O →+* S) (f : K →+* E)
variable (a : PullbackModule f V ≃ₗ[E] W) (L : Submodule O V) (M : Submodule S W)

private theorem map_latticeBaseChange_pullback
    (hf : f.comp (algebraMap O K) = (algebraMap S E).comp f₀) (A : Submodule O V) :
    let : Algebra O S := f₀.toAlgebra
    let : Algebra K E := f.toAlgebra
    let : Algebra O E := ((algebraMap S E).comp f₀).toAlgebra
    let : IsScalarTower O S E := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq' hf.symm
    let : Module S (PullbackModule f V) := Module.compHom _ (algebraMap S E)
    let : IsScalarTower S E (PullbackModule f V) := ⟨fun s t x => by
      rw [Algebra.smul_def, mul_smul]; rfl⟩
    let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
    (HN.latticeBaseChange S K E A).map (e.toLinearMap.restrictScalars S) =
      Submodule.span S (Set.range fun x : A => PullbackModule.tmul f 1 x.val) := by
  intro instOS instKE instOE towerOSE towerOKE modSV towerSEV e
  rw [HN.latticeBaseChange_eq, Submodule.map_span, Set.image_image, Set.image_eq_range]
  rfl

private theorem map_baseChange_pullback (U : Submodule K V) :
    let : Algebra K E := f.toAlgebra
    let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
    (U.baseChange E).map e.toLinearMap = baseChangePullbackSubmodule f U := by
  dsimp only
  rw [baseChangePullbackSubmodule, Submodule.baseChange_eq_span, Submodule.map_coe,
    Submodule.map_span, Set.image_image]
  simp only [PullbackModule.toBase_apply, TensorProduct.mk_apply]
  rfl

private theorem pullback_saturated_lattice
    (hcomm : f.comp (algebraMap O K) = (algebraMap S E).comp f₀)
    {z : O} (hz : Irreducible z) (hz' : Irreducible (f₀ z)) (U : Submodule K V) :
    let : Module S (PullbackModule f V) := Module.compHom _ (algebraMap S E)
    let : IsScalarTower S E (PullbackModule f V) := ⟨fun s t x => by
      rw [Algebra.smul_def, mul_smul]; rfl⟩
    let N := Submodule.span S (Set.range fun x : L => PullbackModule.tmul f 1 x.val)
    Submodule.span S (Set.range fun x : HN.saturated L U => PullbackModule.tmul f 1 x.val) =
      HN.saturated N (baseChangePullbackSubmodule f U) := by
  let : Algebra O S := f₀.toAlgebra
  let : Algebra K E := f.toAlgebra
  let : Algebra O E := ((algebraMap S E).comp f₀).toAlgebra
  let : IsScalarTower O S E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq' hcomm.symm
  let : Module.Flat O S := HN.flat_of_uniformizer hz hz'
  let : Module S (PullbackModule f V) := Module.compHom _ (algebraMap S E)
  let : IsScalarTower S E (PullbackModule f V) := ⟨fun s t x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
  have h := congrArg (fun A => A.map (e.toLinearMap.restrictScalars S))
    (HN.latticeBaseChange_saturated (S := S) (F := E) L U)
  rw [HN.map_saturated, map_latticeBaseChange_pullback f₀ f hcomm,
    map_latticeBaseChange_pullback f₀ f hcomm, map_baseChange_pullback] at h
  exact h

private theorem pullbackDivisorDegree_eq_localDegree
    (hf : f.comp (algebraMap O K) = (algebraMap S E).comp f₀)
    {z : O} (hz : Irreducible z) (hz' : Irreducible (f₀ z))
    (U : Submodule K V) (T : Submodule E W) :
    let : Module S (PullbackModule f V) := Module.compHom _ (algebraMap S E)
    let : IsScalarTower S E (PullbackModule f V) := ⟨fun s t x => by
      rw [Algebra.smul_def, mul_smul]; rfl⟩
    let N := Submodule.span S (Set.range fun x : L => PullbackModule.tmul f 1 x.val)
    pullbackDivisorDegree f₀ f hf a L M U T =
      HN.localDegree a (HN.saturated N (baseChangePullbackSubmodule f U))
        (HN.saturated M T) := by
  let : Algebra O S := f₀.toAlgebra
  let : Algebra K E := f.toAlgebra
  let : Algebra O E := ((algebraMap S E).comp f₀).toAlgebra
  let : IsScalarTower O S E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq' hf.symm
  let : Module.Flat O S := HN.flat_of_uniformizer hz hz'
  let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
  let : Module S (PullbackModule f V) := Module.compHom _ (algebraMap S E)
  let : IsScalarTower S E (PullbackModule f V) := ⟨fun s t x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have ha : (e.trans a).toLinearMap = a.toLinearMap.comp e.toLinearMap := rfl
  have he := HN.divisorDegree_eq (e.trans a) L M U T
  rw [HN.localDegree_eq, ha, LinearMap.restrictScalars_comp, Submodule.map_comp,
    HN.map_saturated, map_latticeBaseChange_pullback f₀ f hf, map_baseChange_pullback] at he
  rw [pullbackDivisorDegree]
  dsimp only
  rw [HN.localDegree_eq]
  exact he

end PullbackLocalDegree

section FrobUniformizer

private theorem divisionDiscFrob_uniformizer_irreducible {G : IntegralModel c}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Irreducible (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
      (divisionFactorDisc G v w (𝓞 F) j)) :=
  (divisionDiscFrob_uniformizer_associated G hw j).irreducible_iff.mpr
    (divisionFactorDisc_irreducible G hw (j + 1))

end FrobUniformizer

/-- Paper: Complete Lemma IV.2.3.2.1, p. 417. Zero-space convention: `δ_{w,j+1}(0) = 0`. -/
theorem subspaceLocalDegree_bot {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    rawSubspaceLocalDegree X ⊥ hw j = 0 := by
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw j
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  simp only [rawSubspaceLocalDegree, inducedPuncturedSubspace_bot,
    pullbackDivisorDegree_eq_localDegree _ _ _ _ _ _ (divisionFactorDisc_irreducible G hw j)
      (divisionDiscFrob_uniformizer_irreducible hw j),
    baseChangePullbackSubmodule_bot, HN.saturated_eq, Submodule.restrictScalars_bot,
    inf_bot_eq, HN.localDegree_bot]

/-- Compatibility on the full ambient generic space: `δ_{w,j+1}(W) = δ_{w,j+1}(M)`. -/
theorem subspaceLocalDegree_top {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    rawSubspaceLocalDegree X ⊤ hw j = localDegreeAt X hw j := by
  simp only [rawSubspaceLocalDegree, localDegreeAt, inducedPuncturedSubspace_top]

section SubspaceLocalDegree

private theorem rawSubspaceLocalDegree_eq {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let : IsDomain (DivisionDisc G v w (𝓞 F) (j + 1)) := divisionDisc_isDomain G hw (j + 1)
    let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
    let := puncturedDivisionDiscField G hw (j + 1)
    let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
    rawSubspaceLocalDegree X U hw j =
      HN.localDegree (X.edge v w hw j)
        (HN.saturated (frobAmbientLattice X hw j)
          (baseChangePullbackSubmodule (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
            (inducedPuncturedSubspace X U hw j)))
        (saturatedLattice X U hw (j + 1)) := by
  let s := canonicalLocalGround g hw
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw j
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  exact pullbackDivisorDegree_eq_localDegree
    (divisionDiscFrob G (𝓞 F) s j) (puncturedDiscFrob G (𝓞 F) s j)
    (X.edge v w hw j)
    (ambientLattice X v w j) (ambientLattice X v w (j + 1))
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j)
    (divisionFactorDisc_irreducible G hw j) (divisionDiscFrob_uniformizer_irreducible hw j)
    (inducedPuncturedSubspace X U hw j) (inducedPuncturedSubspace X U hw (j + 1))

end SubspaceLocalDegree

/-- Paper: Complete IV.2.3.2, p. 416. Local additivity for a stable subspace `U` and its quotient
`W / U` equipped with the induced quotient lattices (directly via `HN.localDegree_additive`). -/
theorem subspaceLocalDegree_additive {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (hstab : IsStableAt X U v w hw j) :
    localDegreeAt X hw j =
      rawSubspaceLocalDegree X U hw j +
        HN.relativeDegree
          ((frobAmbientLattice X hw j).map
            (((inducedPuncturedSubspace X U hw (j + 1)).mkQ.comp (X.edge v w hw j).toLinearMap).restrictScalars
              (DivisionDisc G v w (𝓞 F) (j + 1))))
          (quotientLattice X U hw (j + 1)) := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let := frobAmbientLattice_isFullLattice X hw j
  let := ambientLattice_isFullLattice X hw (j + 1)
  have h := HN.localDegree_additive (X.edge v w hw j) (frobAmbientLattice X hw j)
    (ambientLattice X v w (j + 1)) hstab
  rw [← subspaceLocalDegree_top, rawSubspaceLocalDegree_eq, rawSubspaceLocalDegree_eq]
  simpa only [inducedPuncturedSubspace_top, baseChangePullbackSubmodule_top, HN.saturated_eq,
    Submodule.restrictScalars_top, inf_top_eq, saturatedLattice, quotientLattice] using h

section IntegralImage

private def integralImageMap {S E M V : Type*} [CommRing S] [CommRing E] [Algebra S E]
    [AddCommGroup M] [Module S M] [AddCommGroup V] [Module S V] [Module E V]
    [IsScalarTower S E V] (e : PullbackModule (algebraMap S E) M ≃ₗ[E] V) : M →ₗ[S] V where
  toFun x := e (PullbackModule.tmul (algebraMap S E) 1 x)
  map_add' x y := by rw [PullbackModule.tmul_add, e.map_add]
  map_smul' s x := by
    rw [PullbackModule.tmul_smul, one_mul, ← mul_one (algebraMap S E s),
      ← PullbackModule.smul_tmul, e.map_smul, algebraMap_smul, RingHom.id_apply]

private theorem integralImageMap_apply {S E M V : Type*} [CommRing S] [CommRing E] [Algebra S E]
    [AddCommGroup M] [Module S M] [AddCommGroup V] [Module S V] [Module E V]
    [IsScalarTower S E V] (e : PullbackModule (algebraMap S E) M ≃ₗ[E] V) (x : M) :
    integralImageMap e x = e (PullbackModule.tmul (algebraMap S E) 1 x) := rfl

private theorem pullback_span_range {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (f : R →+* S) :
    Submodule.span S (Set.range (PullbackModule.toBase f M)) = ⊤ := by
  simpa only [baseChangePullbackSubmodule, Submodule.top_coe, Set.image_univ] using
    (baseChangePullbackSubmodule_top (M := M) f)

private theorem range_eq_span_of_span_range_eq_top {R M V ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] (i : M →ₗ[R] V)
    (u : ι → M) (hu : Submodule.span R (Set.range u) = ⊤) :
    LinearMap.range i = Submodule.span R (Set.range fun m => i (u m)) := by
  rw [← Submodule.map_top, ← hu, Submodule.map_span, ← Set.range_comp]
  rfl

end IntegralImage

section AmbientComparison

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c} {r : ℕ}
variable (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)}
variable {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)

private theorem ambientLattice_range :
    LinearMap.range (integralImageMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)) =
      ambientLattice X v w j := by
  let f := globalToDivisionDisc G v w (𝓞 F) j
  rw [range_eq_span_of_span_range_eq_top _ _ (pullback_span_range (M := X.carrier) f), ambientLattice]
  congr 1
  apply congrArg Set.range
  funext m
  simp only [integralImageMap_apply, PullbackModule.toBase_apply, f,
    divisionToPuncturedEquiv_tmul, map_one, mul_one]


private theorem frobAmbientLattice_range :
    LinearMap.range
        (integralImageMap (frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 F) j
          X.carrier)) = frobAmbientLattice X hw j := by
  let s := canonicalLocalGround g hw
  let f₀ := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  let S := DivisionDisc G v w (𝓞 F) (j + 1)
  let q₀ := globalToDivisionDisc G v w (𝓞 F) j
  let q := globalToPuncturedDisc G v w (𝓞 F) j
  let e := frobDivisionToPuncturedEquiv G s (𝓞 F) j X.carrier
  let L := LinearMap.range (integralImageMap e)
  have hgen (m : X.carrier) :
      PullbackModule.tmul f 1 (PullbackModule.tmul q 1 m) ∈ L := by
    refine ⟨PullbackModule.tmul f₀ 1 (PullbackModule.tmul q₀ 1 m), ?_⟩
    simp only [integralImageMap_apply, e, f₀, q₀, frobDivisionToPuncturedEquiv_tmul,
      map_one, mul_one]
    rfl
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [range_eq_span_of_span_range_eq_top _ _ (pullback_span_range (M := PullbackModule q₀ X.carrier) f₀)]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    induction x using PullbackModule.inductionOn with
    | tmul a m =>
      simp only [SetLike.mem_coe, integralImageMap_apply, PullbackModule.toBase_apply, f₀, q₀, s,
        frobDivisionToPuncturedEquiv_tmul, map_one, mul_one, one_mul]
      rw [← mul_one (algebraMap S _ (f₀ a)), ← PullbackModule.smul_tmul, algebraMap_smul]
      exact Submodule.smul_mem _ (f₀ a) (Submodule.subset_span
        ⟨⟨PullbackModule.tmul q 1 m,
            Submodule.subset_span ⟨m, PullbackModule.toBase_apply q m⟩⟩, rfl⟩)
    | add x y hx hy =>
      simpa only [SetLike.mem_coe, map_add] using Submodule.add_mem (frobAmbientLattice X hw j) hx hy
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.span_induction (p := fun x _ => PullbackModule.tmul f 1 x ∈ L)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩
      rw [PullbackModule.toBase_apply]
      exact hgen m
    · rw [← PullbackModule.toBase_apply, map_zero]
      exact L.zero_mem
    · intro x y _ _ hx hy
      rw [PullbackModule.tmul_add]
      exact L.add_mem hx hy
    · intro a y _ hy
      have h := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j) a
      rw [RingHom.comp_apply, RingHom.comp_apply] at h
      rw [← algebraMap_smul (PuncturedDivisionDisc G v w (𝓞 F) j) a y,
        PullbackModule.tmul_smul, one_mul, h, ← mul_one (algebraMap S _ (f₀ a)),
        ← PullbackModule.smul_tmul, algebraMap_smul]
      exact L.smul_mem (f₀ a) hy

private theorem ambientLattices_map_eq (h : IdentifiesLattices X v w hw j) :
    (frobAmbientLattice X hw j).map
        ((X.edge v w hw j).toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))) =
      ambientLattice X v w (j + 1) := by
  obtain ⟨b, hb⟩ := h
  let S := DivisionDisc G v w (𝓞 F) (j + 1)
  let E := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let a := X.edge v w hw j
  let d := divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) X.carrier
  let e := frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 F) j X.carrier
  have hc : (a.toLinearMap.restrictScalars S).comp (integralImageMap e) =
      (integralImageMap d).comp b.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hb' := LinearMap.congr_fun hb (e (PullbackModule.tmul (algebraMap S E) 1 x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, LinearEquiv.symm_apply_apply]
      at hb'
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, integralImageMap_apply,
      LinearEquiv.coe_toLinearMap]
    exact hb'.symm.trans (congrArg d (PullbackModule.map_tmul (algebraMap S E) b.toLinearMap 1 x))
  rw [← frobAmbientLattice_range, ← ambientLattice_range X (w := w) (v := v),
    ← LinearMap.range_comp, hc, LinearMap.range_comp, b.range, Submodule.map_top]

end AmbientComparison

/-- Paper: Complete IV.2.3.2, p. 417. A comparison identifying the two ambient lattices also
identifies the induced lattices on a stable subspace and its quotient. -/
theorem induced_lattices_of_identifiesLattices {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (hs : IsStableAt X U v w hw j) (hi : IdentifiesLattices X v w hw j) :
    let f := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
    let a := (X.edge v w hw j).toLinearMap
    let q := (inducedPuncturedSubspace X U hw (j + 1)).mkQ
    let L := Submodule.span (DivisionDisc G v w (𝓞 F) (j + 1))
      (Set.range fun x : saturatedLattice X U hw j => PullbackModule.tmul f 1 x.val)
    L.map (a.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))) =
      saturatedLattice X U hw (j + 1) ∧
    (frobAmbientLattice X hw j).map
      ((q.comp a).restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))) =
      quotientLattice X U hw (j + 1) := by
  let s := canonicalLocalGround g hw
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw j
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  have h : Submodule.span (DivisionDisc G v w (𝓞 F) (j + 1))
      (Set.range fun x : saturatedLattice X U hw j =>
        PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) s j) 1 x.val) =
      HN.saturated (frobAmbientLattice X hw j)
        (baseChangePullbackSubmodule (puncturedDiscFrob G (𝓞 F) s j)
          (inducedPuncturedSubspace X U hw j)) :=
    pullback_saturated_lattice (divisionDiscFrob G (𝓞 F) s j)
    (puncturedDiscFrob G (𝓞 F) s j) (ambientLattice X v w j)
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j)
    (divisionFactorDisc_irreducible G hw j) (divisionDiscFrob_uniformizer_irreducible hw j)
    (inducedPuncturedSubspace X U hw j)
  have hm := ambientLattices_map_eq X hw j hi
  dsimp only
  constructor
  · rw [h, HN.map_saturated, hm, hs, saturatedLattice]
  · rw [LinearMap.restrictScalars_comp, Submodule.map_comp, hm, quotientLattice]

/-- Paper: Complete IV.2.3.2, p. 417. A comparison identifying the ambient lattices gives
`δ_{w,j+1}(U) = 0` on a stable subspace (via `HN.divisorDegree_of_map_eq`). -/
theorem subspaceLocalDegree_eq_zero_of_identifiesLattices {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r)
    {U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (hstab : IsStableAt X U v w hw j) (hid : IdentifiesLattices X v w hw j) :
    rawSubspaceLocalDegree X U hw j = 0 := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  rw [rawSubspaceLocalDegree_eq, HN.localDegree_eq, HN.map_saturated,
    ambientLattices_map_eq X hw j hid, hstab, saturatedLattice, HN.relativeDegree_self]

end SaturatedLattices

/-! ### Lemma IV.2.3.2.1 (`sht:cancel`, Cancellation at successive division divisors) -/

section Cancellation

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete Lemma IV.2.3.2.1 (`sht:cancel`), p. 417. The saturation correction
`c_{w,j} = length_{P_j^+}(T_j^+ / (U_j^+ + U_j'^+))` for two subspaces `U, U' ⊆ W` at any level
`j ≥ 0` (including the origin `j = 0`), directly via `HN.correction`. -/
@[expose] def saturationCorrection {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : ℕ :=
  letI := divisionDisc_isDomain G hw j
  letI := divisionDisc_isDiscreteValuationRing G hw j
  letI := puncturedDivisionDiscField G hw j
  letI := puncturedDivisionDisc_isFractionRing G hw j
  HN.correction (ambientLattice X v w j)
    (inducedPuncturedSubspace X U hw j) (inducedPuncturedSubspace X U' hw j)

/-- Paper: Complete Lemma IV.2.3.2.1 (`sht:cancel`), (IV.2.3.2.2) (`sht:tele`), p. 417.
For two stable subspaces `U, U'` with `I = U ∩ U'` and `T = U + U'`, at every place `w ∣ v` and
every division level `j + 1 ≥ 1`:
`δ_{w,j+1}(T) + δ_{w,j+1}(I) - δ_{w,j+1}(U) - δ_{w,j+1}(U') = c_{w,j} - c_{w,j+1}`
(connecting directly to `HN.localDeterminant_cancellation`). -/
theorem cancellation_at_divisor {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (hU : IsStableAt X U v w hw j) (hU' : IsStableAt X U' v w hw j) :
    rawSubspaceLocalDegree X (U ⊔ U') hw j + rawSubspaceLocalDegree X (U ⊓ U') hw j -
        rawSubspaceLocalDegree X U hw j - rawSubspaceLocalDegree X U' hw j =
      (saturationCorrection X U U' hw j : ℤ) -
        (saturationCorrection X U U' hw (j + 1) : ℤ) := by
  let s := canonicalLocalGround g hw
  let O := DivisionDisc G v w (𝓞 F) j
  let S := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) j
  let E := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let V := PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw j
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let := ambientLattice_isFullLattice X hw j
  let := ambientLattice_isFullLattice X hw (j + 1)
  let f₀ := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  let : Algebra O S := f₀.toAlgebra
  let : Algebra K E := f.toAlgebra
  let : Algebra O E := ((algebraMap S E).comp f₀).toAlgebra
  let : IsScalarTower O S E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq'
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j).symm
  let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
  let a := X.edge v w hw j
  have ha : (e.trans a).toLinearMap = a.toLinearMap.comp e.toLinearMap := rfl
  have hstable (Q : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
      (hq : IsStableAt X Q v w hw j) :
      ((inducedPuncturedSubspace X Q hw j).baseChange E).map (e.trans a).toLinearMap =
        inducedPuncturedSubspace X Q hw (j + 1) := by
    rw [ha, Submodule.map_comp, map_baseChange_pullback]
    exact hq
  have hc := HN.localDeterminant_cancellation (divisionFactorDisc_irreducible G hw j)
    (divisionDiscFrob_uniformizer_irreducible hw j) (e.trans a)
    (ambientLattice X v w j) (ambientLattice X v w (j + 1))
    (hstable U hU) (hstable U' hU')
  simpa only [rawSubspaceLocalDegree, pullbackDivisorDegree, saturationCorrection,
    inducedPuncturedSubspace_sup, inducedPuncturedSubspace_inf] using hc

section Denominators

private theorem series_map_eq_zero_iff {R : Type*} [CommRing R] (π : R) (b : PowerSeries R) :
    b.map (Ideal.Quotient.mk (Ideal.span {π})) = 0 ↔ PowerSeries.C π ∣ b := by
  constructor
  · intro h
    have hc (n : ℕ) : π ∣ PowerSeries.coeff n b := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hn := congrArg (PowerSeries.coeff n) h
      simpa only [PowerSeries.coeff_map, map_zero] using hn
    choose c hc using hc
    refine ⟨PowerSeries.mk c, ?_⟩
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc n]
  · rintro ⟨c, rfl⟩
    rw [map_mul, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self π), map_zero, zero_mul]

private theorem dvd_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {π a b : R} (hp : Prime π) (ha : ¬ π ∣ a) (n : ℕ) (h : a ∣ π ^ n * b) : a ∣ b := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    rw [pow_succ', mul_assoc] at hc
    have hpc : π ∣ c := ((hp.dvd_mul.mp (hc ▸ dvd_mul_right π (π ^ n * b)))).resolve_left ha
    obtain ⟨d, rfl⟩ := hpc
    rw [mul_left_comm a π d] at hc
    exact ih ⟨d, mul_left_cancel₀ hp.ne_zero hc⟩

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

private theorem divisionDisc_eventually_isUnit (hw : w.asIdeal.LiesOver v.asIdeal)
    (b : PowerSeries (w.adicCompletionIntegers H)) (hb : b ≠ 0) :
    ∃ N : ℕ, ∀ j ≥ N, IsUnit (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) b)) := by
  let s := canonicalLocalGround g hw
  let π := s.intMap (canonicalLocalUniformizer v)
  let D := PowerSeries (w.adicCompletionIntegers H)
  let B := LocalDiscInv F H v w (𝓞 F)
  let π₀ := localDiscUniformizer F H v w (𝓞 F)
  let I := Ideal.span {π}
  let ρ := PowerSeries.map (Ideal.Quotient.mk I)
  let e := baseLocalDiscEquiv (F := F) w
  have hπ : Irreducible π :=
    localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v)
  have hI : I = IsLocalRing.maximalIdeal _ :=
    localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)
  let : I.IsMaximal := by rw [hI]; infer_instance
  let : Nontrivial (w.adicCompletionIntegers H ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (Ideal.IsMaximal.ne_top inferInstance)
  have hπC : PowerSeries.C π ≠ 0 := by
    exact fun h => hπ.ne_zero (PowerSeries.C_injective (h.trans PowerSeries.C.map_zero.symm))
  have hker : RingHom.ker ρ = Ideal.span {PowerSeries.C π} := by
    ext u
    exact (series_map_eq_zero_iff π u).trans Ideal.mem_span_singleton.symm
  have hprime : Prime (PowerSeries.C π) := by
    rw [← Ideal.span_singleton_prime hπC, ← hker]
    exact RingHom.ker_isPrime _
  let : WfDvdMonoid D := IsNoetherianRing.wfDvdMonoid
  obtain ⟨b', hb', hb'π⟩ := (FiniteMultiplicity.of_prime_left hprime hb).exists_eq_pow_mul_and_not_dvd
  have hred : ρ b' ≠ 0 := fun h => hb'π ((series_map_eq_zero_iff π b').mp h)
  have heπ : e (PowerSeries.C π) = π₀ := by
    have hs : π = algebraMap (𝓞 H) (w.adicCompletionIntegers H)
        (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)) :=
      (congrArg s.intMap (canonicalLocalUniformizer_eq v)).trans (s.intMap_extends _)
    rw [hs]
    rfl
  let : IsDomain (LocalDisc F H w (𝓞 F)) := e.symm.injective.isDomain e.symm
  have hπ₀ : π₀ ≠ 0 := fun h => hπC (e.injective (heπ.trans (h.trans e.map_zero.symm)))
  let l := algebraMap (LocalDisc F H w (𝓞 F)) B
  let f := l.comp e.toRingHom
  have hf : Function.Injective f :=
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hπ₀)).comp e.injective
  refine ⟨(ρ b').order.toNat + 1, fun j hj => ?_⟩
  cases j with
  | zero => omega
  | succ n =>
    let d := G.localDivisionFactor v w (n + 1)
    let C := DivisionDisc G v w (𝓞 F) (n + 1)
    let J := Ideal.span {divisionFactorInv G v w (𝓞 F) (n + 1)}
    let eval : C →ₐ[B] B ⧸ J := AdicCompletion.evalOneₐ J
    let : IsDomain C := divisionDisc_isDomain G hw (n + 1)
    let : IsDiscreteValuationRing C := divisionDisc_isDiscreteValuationRing G hw (n + 1)
    let k := toDivisionDisc G v w (𝓞 F) (n + 1)
    have hunit : IsUnit (k (e (PowerSeries.C π))) := by
      rw [heπ]
      exact (IsLocalization.Away.algebraMap_isUnit (S := B) π₀).map (algebraMap B C)
    have hbmap : k (e b) = (k (e (PowerSeries.C π))) ^ multiplicity (PowerSeries.C π) b * k (e b') := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hb']
    have hdred : ρ d = PowerSeries.X ^ (v.asIdeal.absNorm ^ n * (v.asIdeal.absNorm - 1)) :=
      G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v) n
    have hq : 1 < v.asIdeal.absNorm := by
      have hp := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
      have hn : v.asIdeal.absNorm ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      change 0 < v.asIdeal.absNorm at hp
      omega
    have hdπ : ¬ PowerSeries.C π ∣ d := by
      rw [← series_map_eq_zero_iff, hdred]
      exact pow_ne_zero _ PowerSeries.X_ne_zero
    have hunit' : IsUnit (k (e b')) := by
      by_contra hn
      have hm : k (e b') ∈ IsLocalRing.maximalIdeal C := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact hn
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
        (divisionFactorDisc_irreducible G hw (n + 1))] at hm
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hm
      have hz : eval (k (e b')) = 0 := by
        rw [hx, map_mul]
        have hz₀ : eval (divisionFactorDisc G v w (𝓞 F) (n + 1)) = 0 :=
          (AdicCompletion.evalOneₐ_of J _).trans
            (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
        rw [hz₀, zero_mul]
      have hz' : Ideal.Quotient.mk J (f b') = 0 :=
        (AdicCompletion.evalOneₐ_of J (f b')).symm.trans hz
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz')
      obtain ⟨⟨y₀, p⟩, hp⟩ := IsLocalization.surj (Submonoid.powers π₀) y
      obtain ⟨m, hm⟩ := p.property
      have hfπ : f (PowerSeries.C π) = l π₀ := congrArg l heπ
      have hfE : f (e.symm y₀) = l y₀ := congrArg l (e.apply_symm_apply y₀)
      have hp' : y * f ((PowerSeries.C π) ^ m) = f (e.symm y₀) := by
        rw [map_pow, hfπ, ← map_pow, hfE]
        exact (congrArg (fun q => y * l q) hm).trans hp
      have hmul : f ((PowerSeries.C π) ^ m * b') = f (d * e.symm y₀) := by
        rw [map_mul, map_mul]
        have heq : f b' = f d * y := hy
        rw [heq, mul_left_comm, mul_comm (f ((PowerSeries.C π) ^ m)) y, hp']
      have hdiv : d ∣ b' :=
        dvd_of_dvd_prime_pow_mul hprime hdπ m ⟨e.symm y₀, hf hmul⟩
      have hdvd := map_dvd ρ hdiv
      rw [hdred] at hdvd
      have hn : (ρ b').order.toNat ≤ n := by omega
      have hpow : n < v.asIdeal.absNorm ^ n := Nat.lt_pow_self hq
      have hlt := hn.trans_lt (hpow.trans_le
        (Nat.le_mul_of_pos_right (v.asIdeal.absNorm ^ n) (by omega : 0 < v.asIdeal.absNorm - 1)))
      exact (PowerSeries.coeff_order hred)
        (PowerSeries.X_pow_dvd_iff.mp hdvd _ hlt)
    rw [show toDivisionDisc G v w (𝓞 F) (n + 1) (LocalDisc.fromBase F H w (𝓞 F) b) =
      k (e b) from rfl, hbmap]
    exact (hunit.pow _).mul hunit'

end Denominators

section SplitSum

open scoped nonZeroDivisors

private theorem exists_sum_projection {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U T : Submodule K V) :
    ∃ p : V →ₗ[K] V, (∀ x ∈ U ⊔ T, p x ∈ U) ∧ (∀ x ∈ U ⊔ T, x - p x ∈ T) := by
  obtain ⟨J, hJ, hJT⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ T ≤ T)
  have hJU : Disjoint J U := by
    rw [disjoint_iff, inf_comm J U]
    have hle : J ≤ T := hJT ▸ le_sup_right
    calc
      U ⊓ J = (U ⊓ T) ⊓ J := by rw [inf_assoc, inf_eq_right.mpr hle]
      _ = ⊥ := hJ.eq_bot
  obtain ⟨B, hJB, hBU⟩ := hJU.exists_isCompl
  let p := U.projection B hBU.symm
  refine ⟨p, fun x _ => Submodule.projection_apply_mem hBU.symm x, ?_⟩
  have hsum : U ⊔ T = U ⊔ J := by rw [← hJT, ← sup_assoc, sup_inf_self]
  intro x hx
  rw [hsum] at hx
  obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  rw [show p = U.projection B hBU.symm from rfl, map_add, Submodule.projection_apply_of_mem_left hBU.symm hu,
    Submodule.projection_apply_of_mem_right hBU.symm (hJB ht), add_zero, add_sub_cancel_left]
  exact (hJT ▸ le_sup_right : J ≤ T) ht

private theorem exists_denominator_end {S K M : Type*} [CommRing S] [IsDomain S]
    [Field K] [Algebra S K] [IsFractionRing S K] [AddCommGroup M] [Module S M]
    [Module.Projective S M] [Module.Finite S M] (p : (K ⊗[S] M) →ₗ[K] (K ⊗[S] M)) :
    ∃ (b : S) (q : M →ₗ[S] M), b ≠ 0 ∧ (algebraMap S K b) • p = q.baseChange K := by
  let f := LinearMap.baseChangeHom S K M M
  let := Module.finitePresentation_of_projective S M
  let : Module.Flat S K := IsLocalization.flat K S⁰
  let : IsLocalizedModule S⁰ f := (isLocalizedModule_iff_isBaseChange S⁰ K f).mpr
    (Module.FinitePresentation.isBaseChange_map S M M K)
  obtain ⟨⟨q, b⟩, he⟩ := IsLocalizedModule.surj S⁰ f p
  refine ⟨b, q, mem_nonZeroDivisors_iff_ne_zero.mp b.property, ?_⟩
  simpa only [f, LinearMap.baseChangeHom_apply, Submonoid.smul_def, algebraMap_smul] using he

private theorem correction_eq_zero_of_projection {O K V : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (L : Submodule O V) (U T : Submodule K V) (p : V →ₗ[K] V)
    (hL : ∀ x ∈ L, p x ∈ L)
    (hU : ∀ x ∈ U ⊔ T, p x ∈ U) (hT : ∀ x ∈ U ⊔ T, x - p x ∈ T) :
    HN.correction L U T = 0 := by
  have he : HN.saturated L (U ⊔ T) = HN.saturated L U ⊔ HN.saturated L T := by
    refine le_antisymm ?_ (sup_le (HN.saturated_mono L le_sup_left) (HN.saturated_mono L le_sup_right))
    intro x hx
    rw [HN.saturated_eq, Submodule.mem_inf, Submodule.restrictScalars_mem] at hx
    refine Submodule.mem_sup.mpr ⟨p x, ?_, x - p x, ?_, add_sub_cancel _ _⟩
    · rw [HN.saturated_eq, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨hL x hx.1, hU x hx.2⟩
    · rw [HN.saturated_eq, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨L.sub_mem hx.1 (hL x hx.1), hT x hx.2⟩
  rw [HN.correction_eq, he, Submodule.comap_subtype_self, Module.length_eq_zero, ENat.toNat_zero]

end SplitSum
section LocalizedProjection

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c} {r : ℕ}
variable (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)}
variable {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)

private theorem genericToPunctured_baseChange (q : X.carrier →ₗ[GlobalDisc F H (𝓞 F)] X.carrier)
    (x : GenericSpace X) :
    PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j) q (genericToPunctured X hw j x) =
      genericToPunctured X hw j (q.baseChange (FractionRing (GlobalDisc F H (𝓞 F))) x) := by
  let i := globalToPuncturedDisc G v w (𝓞 F) j
  let φ := genericFieldToPuncturedDisc G hw j
  let l := PullbackModule.map i q
  let Q := q.baseChange (FractionRing (GlobalDisc F H (𝓞 F)))
  let f := genericToPunctured X hw j
  refine TensorProduct.inductionOn (motive := fun x : GenericSpace X => l (f x) = f (Q x))
    x ?_ ?_
  · intro k m
    calc
      _ = l (PullbackModule.tmul i (φ k) m) := congrArg l (genericToPunctured_tmul X hw j k m)
      _ = PullbackModule.tmul i (φ k) (q m) := PullbackModule.map_tmul i q _ _
      _ = f (k ⊗ₜ[GlobalDisc F H (𝓞 F)] q m) := (genericToPunctured_tmul X hw j k (q m)).symm
      _ = _ := congrArg f (LinearMap.baseChange_tmul q k m).symm
  · intro x y hx hy
    have hf : f (x + y) = f x + f y := f.map_add x y
    exact (congrArg l hf).trans ((l.map_add _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((f.map_add _ _).symm.trans (congrArg f (Q.map_add x y).symm))))

private theorem correction_eq_zero_of_integral_denominator
    (U T : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    (b : GlobalDisc F H (𝓞 F)) (q : X.carrier →ₗ[GlobalDisc F H (𝓞 F)] X.carrier)
    (p : GenericSpace X →ₗ[FractionRing (GlobalDisc F H (𝓞 F))] GenericSpace X)
    (hclear : (algebraMap (GlobalDisc F H (𝓞 F)) (FractionRing (GlobalDisc F H (𝓞 F))) b) • p =
      q.baseChange (FractionRing (GlobalDisc F H (𝓞 F))))
    (hU : ∀ x ∈ U ⊔ T, p x ∈ U) (hT : ∀ x ∈ U ⊔ T, x - p x ∈ T)
    (hu : IsUnit (globalToDivisionDisc G v w (𝓞 F) j b))
    (hsup : inducedPuncturedSubspace X (U ⊔ T) hw j =
      inducedPuncturedSubspace X U hw j ⊔ inducedPuncturedSubspace X T hw j) :
    saturationCorrection X U T hw j = 0 := by
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDisc_isFractionRing G hw j
  let O := DivisionDisc G v w (𝓞 F) j
  let E := PuncturedDivisionDisc G v w (𝓞 F) j
  let i := globalToPuncturedDisc G v w (𝓞 F) j
  let f := genericToPunctured X hw j
  let L := ambientLattice X v w j
  let q' := PullbackModule.map i q
  obtain ⟨u, hu⟩ := hu
  let p' := (algebraMap O E (↑u⁻¹)) • q'
  have hp (x : GenericSpace X) : p' (f x) = f (p x) := by
    have h := LinearMap.congr_fun hclear x
    rw [LinearMap.smul_apply] at h
    calc
      _ = (algebraMap O E (↑u⁻¹)) • f (q.baseChange _ x) :=
        congrArg ((algebraMap O E (↑u⁻¹)) • ·) (genericToPunctured_baseChange X hw j q x)
      _ = (algebraMap O E (↑u⁻¹)) • f ((algebraMap _ _ b) • p x) :=
        congrArg (fun y => (algebraMap O E (↑u⁻¹)) • f y) h.symm
      _ = (algebraMap O E (↑u⁻¹)) •
          (genericFieldToPuncturedDisc G hw j (algebraMap _ _ b) • f (p x)) :=
        congrArg ((algebraMap O E (↑u⁻¹)) • ·) (f.map_smulₛₗ _ _)
      _ = _ := by
        rw [smul_smul, genericFieldToPuncturedDisc_algebraMap,
          show i b = algebraMap O E (globalToDivisionDisc G v w (𝓞 F) j b) from rfl,
          ← hu, ← map_mul, Units.inv_mul, map_one, one_smul]
  have hq' : L.map (q'.restrictScalars O) ≤ L := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨m, rfl⟩
    refine Submodule.subset_span ⟨q m, ?_⟩
    simp only [LinearMap.restrictScalars_apply, PullbackModule.toBase_apply, q']
    exact (PullbackModule.map_tmul i q 1 m).symm
  have hL' (x : _) (hx : x ∈ L) : p' x ∈ L := by
    rw [show p' x = (algebraMap O E (↑u⁻¹)) • q' x from rfl, algebraMap_smul]
    exact L.smul_mem _ (hq' ⟨x, hx, rfl⟩)
  have hpU : (inducedPuncturedSubspace X (U ⊔ T) hw j).map p' ≤
      inducedPuncturedSubspace X U hw j := by
    rw [inducedPuncturedSubspace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨p x, hU x hx, (hp x).symm⟩
  have hpT : (inducedPuncturedSubspace X (U ⊔ T) hw j).map (LinearMap.id - p') ≤
      inducedPuncturedSubspace X T hw j := by
    rw [inducedPuncturedSubspace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨x - p x, hT x hx, ?_⟩
    rw [map_sub, LinearMap.sub_apply, LinearMap.id_apply]
    exact congrArg (f x - ·) (hp x).symm
  exact correction_eq_zero_of_projection L _ _ p' hL'
    (fun x hx => hpU ⟨x, hsup.symm ▸ hx, rfl⟩)
    (fun x hx => hpT ⟨x, hsup.symm ▸ hx, rfl⟩)

end LocalizedProjection


/-- Paper: Complete Lemma IV.2.3.2.1 (`sht:cancel`), p. 417. At every finite place `w ∣ v`, the
saturation corrections `c_{w,j}` vanish for all sufficiently large `j` (connecting to
`HN.FiniteDivisors`). -/
theorem saturationCorrection_eventually_zero {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r)
    (U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ N : ℕ, ∀ j ≥ N, saturationCorrection X U U' hw j = 0 := by
  obtain ⟨p, hp, hp'⟩ := exists_sum_projection U U'
  obtain ⟨b, q, hb, hclear⟩ := exists_denominator_end
    (S := GlobalDisc F H (𝓞 F)) (K := FractionRing (GlobalDisc F H (𝓞 F))) p
  let e := baseLocalDiscEquiv (F := F) w
  let b' := e.symm (localFamilyDiscMap F H w (𝓞 F) b)
  have hloc : LocalDisc.fromBase F H w (𝓞 F) b' = localFamilyDiscMap F H w (𝓞 F) b :=
    e.apply_symm_apply _
  have hb' : b' ≠ 0 := by
    intro h
    apply hb
    apply localFamilyDiscMap_injective w
    rw [← hloc, h, map_zero, map_zero]
  obtain ⟨N, hN⟩ := divisionDisc_eventually_isUnit G hw b' hb'
  refine ⟨N, fun j hj => ?_⟩
  apply correction_eq_zero_of_integral_denominator X hw j U U' b q p hclear hp hp'
  · simpa only [hloc, globalToDivisionDisc, RingHom.comp_apply] using hN j hj
  · exact inducedPuncturedSubspace_sup X hw j U U'

/-- Paper: Complete Lemma IV.2.3.2.1 (`sht:cancel`), proof, p. 417. At each place `w ∣ v`,
eventual vanishing of the corrections gives finite support for the combined summand in
(IV.2.3.2.2). Its sum is the origin correction `c_{w,0}`. -/
theorem telescoping_sum_eq_origin_correction {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hU : ∀ j, IsStableAt X U v w hw j) (hU' : ∀ j, IsStableAt X U' v w hw j) :
    (∑ᶠ j : ℕ, (rawSubspaceLocalDegree X (U ⊔ U') hw j + rawSubspaceLocalDegree X (U ⊓ U') hw j -
      rawSubspaceLocalDegree X U hw j - rawSubspaceLocalDegree X U' hw j)) =
      (saturationCorrection X U U' hw 0 : ℤ) := by
  obtain ⟨N, hN⟩ := saturationCorrection_eventually_zero X U U' hw
  have he := fun j => cancellation_at_divisor X hw j (hU j) (hU' j)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) (by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    exact hj ((he j).trans (by rw [hN j h, hN (j+1) (by omega), sub_self])))]
  exact HN.localCancellation_eq_of_cutoff _ _ _ _ _ he (hN N le_rfl)

section WeightedDegrees

private theorem subspaceDegreeWith_supermodular_of_finite_places {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) (S : Finset (HeightOneSpectrum (𝓞 H)))
    (hfin : ∀ w ∈ S, Set.Finite { j : ℕ |
      ¬ IdentifiesLattices X (placeBelow F H w) w (liesOver_placeBelow F H w) j })
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w ∈ S, 0 ≤ wt w)
    (hout : ∀ w ∉ S, wt w = 0 ∨ ∀ j,
      IdentifiesLattices X (placeBelow F H w) w (liesOver_placeBelow F H w) j)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : ∀ w, w ∈ S ∨ wt w ≠ 0 → ∀ j,
      IsStableAt X U (placeBelow F H w) w (liesOver_placeBelow F H w) j)
    (hU' : ∀ w, w ∈ S ∨ wt w ≠ 0 → ∀ j,
      IsStableAt X U' (placeBelow F H w) w (liesOver_placeBelow F H w) j) :
    rawSubspaceDegreeWith wt X U + rawSubspaceDegreeWith wt X U' ≤
      rawSubspaceDegreeWith wt X (U ⊓ U') + rawSubspaceDegreeWith wt X (U ⊔ U') := by
  classical
  let d (Q : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
      (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :=
    rawSubspaceLocalDegree X Q (liesOver_placeBelow F H w) j
  let corr (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :=
    saturationCorrection X U U' (liesOver_placeBelow F H w) j
  have hcut (w : HeightOneSpectrum (𝓞 H)) : ∃ n : ℕ, w ∈ S → ∀ j ≥ n,
      IdentifiesLattices X (placeBelow F H w) w (liesOver_placeBelow F H w) j ∧ corr w j = 0 := by
    by_cases hw : w ∈ S
    · obtain ⟨a, ha⟩ := (hfin w hw).bddAbove
      obtain ⟨b, hb⟩ := saturationCorrection_eventually_zero X U U' (liesOver_placeBelow F H w)
      refine ⟨max (a + 1) b, fun _ j hj => ⟨?_, hb j ((le_max_right _ _).trans hj)⟩⟩
      by_contra hn
      exact (Nat.not_lt_of_ge (ha hn)) ((le_max_left _ _).trans hj)
    · exact ⟨0, fun hw' => (hw hw').elim⟩
  choose N hN using hcut
  have hsum (Q : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
      (hQ : ∀ w, w ∈ S ∨ wt w ≠ 0 → ∀ j,
        IsStableAt X Q (placeBelow F H w) w (liesOver_placeBelow F H w) j) :
      rawSubspaceDegreeWith wt X Q =
        ∑ w ∈ S, wt w * ((∑ j ∈ Finset.range (N w), d Q w j : ℤ) : ℝ) := by
    rw [rawSubspaceDegreeWith, finsum_eq_sum_of_support_subset _ (s := S) ?_]
    · apply Finset.sum_congr rfl
      intro w hw
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N w)) ?_]
      intro j hj
      apply Finset.mem_range.mpr
      by_contra! hge
      exact hj (subspaceLocalDegree_eq_zero_of_identifiesLattices X (U := Q)
        (liesOver_placeBelow F H w) j (hQ w (Or.inl hw) j) (hN w hw j hge).1)
    · intro w hw
      by_contra hn
      rcases hout w hn with hz | hi
      · exact hw (by simp only [hz, zero_mul])
      · by_cases hz : wt w = 0
        · exact hw (by simp only [hz, zero_mul])
        · have hz' (j : ℕ) : rawSubspaceLocalDegree X Q (liesOver_placeBelow F H w) j = 0 :=
            subspaceLocalDegree_eq_zero_of_identifiesLattices X (U := Q)
              (liesOver_placeBelow F H w) j (hQ w (Or.inr hz) j) (hi j)
          exact hw ((congrArg (fun n : ℤ => wt w * (n : ℝ))
            (finsum_eq_zero_of_forall_eq_zero hz')).trans (by rw [Int.cast_zero, mul_zero]))
  have hc (w : HeightOneSpectrum (𝓞 H)) (hw : w ∈ S) (j : ℕ) :
      d (U ⊔ U') w j + d (U ⊓ U') w j - d U w j - d U' w j =
        (corr w j : ℤ) - corr w (j + 1) :=
    cancellation_at_divisor X (liesOver_placeBelow F H w) j
      (hU w (Or.inl hw) j) (hU' w (Or.inl hw) j)
  rw [add_comm (rawSubspaceDegreeWith wt X (U ⊓ U')),
    hsum U hU, hsum U' hU',
    hsum (U ⊔ U') (fun w hw j => isStableAt_sup X (hU w hw j) (hU' w hw j)),
    hsum (U ⊓ U') (fun w hw j => isStableAt_inf X (hU w hw j) (hU' w hw j))]
  exact HN.weightedDegree_add_ge_of_cutoff S wt N (d (U ⊔ U')) (d (U ⊓ U')) (d U) (d U')
    corr hc hwt (fun w hw => (hN w hw (N w) le_rfl).2)

end WeightedDegrees

/-- Paper: Complete Lemma IV.2.3.2.1 (`sht:cancel`), (IV.2.3.2.3) (`sht:submod`), p. 417.
Under the finite-support hypothesis of Definition IV.2.3.1.1, for any two stable subspaces `U, U'`,
`deg(U) + deg(U') ≤ deg(U ∩ U') + deg(U + U')`
(connecting directly to `HN.weightedDegree_add_ge_of_cutoff`).

Generalization: The origin corrections are nonnegative, so the inequality holds with any
nonnegative place weights. The printed weights are `canonicalWeight`. -/
theorem subspaceDegreeWith_supermodular {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) (hfin : HasFiniteSupport X)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : IsStable X U) (hU' : IsStable X U') :
    rawSubspaceDegreeWith wt X U + rawSubspaceDegreeWith wt X U' ≤
      rawSubspaceDegreeWith wt X (U ⊓ U') + rawSubspaceDegreeWith wt X (U ⊔ U') := by
  classical
  let A := {p : HeightOneSpectrum (𝓞 H) × ℕ |
    ¬ IdentifiesLattices X (placeBelow F H p.1) p.1 (liesOver_placeBelow F H p.1) p.2}
  have hA : A.Finite := hfin
  let S := (hA.image Prod.fst).toFinset
  refine subspaceDegreeWith_supermodular_of_finite_places X S ?_ wt
    (fun w _ => hwt w) ?_ (fun w _ => hU (placeBelow F H w) w (liesOver_placeBelow F H w))
    (fun w _ => hU' (placeBelow F H w) w (liesOver_placeBelow F H w))
  · intro w _
    exact hA.preimage (show Function.Injective (fun j : ℕ => (w, j)) from
      fun _ _ h => congrArg Prod.snd h).injOn
  · intro w hw
    refine Or.inr fun j => ?_
    by_contra h
    exact hw ((Set.Finite.mem_toFinset (hA.image Prod.fst)).mpr ⟨(w, j), h, rfl⟩)

/-- Paper: Complete Definition IV.2.3.1.1 (p. 416) and Lemma IV.2.3.2.1 (p. 417). Retained
finite-places variant: on retaining a finite set `S` of finite places of `H` with only finitely
many modifications at each `w ∈ S` and weights supported on `S`, supermodularity still holds for
subspaces stable at all pairs above `S`. -/
theorem subspaceDegreeWith_restricted_supermodular {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) (S : Finset (HeightOneSpectrum (𝓞 H)))
    (hfinS : ∀ w ∈ S, Set.Finite { j : ℕ |
      ¬ IdentifiesLattices X (placeBelow F H w) w (liesOver_placeBelow F H w) j })
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w ∈ S, 0 ≤ wt w)
    (hsupp : ∀ w, w ∉ S → wt w = 0)
    {U U' : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : ∀ w ∈ S, ∀ j, IsStableAt X U (placeBelow F H w) w (liesOver_placeBelow F H w) j)
    (hU' : ∀ w ∈ S, ∀ j, IsStableAt X U' (placeBelow F H w) w (liesOver_placeBelow F H w) j) :
    rawSubspaceDegreeWith wt X U + rawSubspaceDegreeWith wt X U' ≤
      rawSubspaceDegreeWith wt X (U ⊓ U') + rawSubspaceDegreeWith wt X (U ⊔ U') := by
  have hmem (w : HeightOneSpectrum (𝓞 H)) (h : w ∈ S ∨ wt w ≠ 0) : w ∈ S := by
    by_contra hn
    exact (h.resolve_left hn) (hsupp w hn)
  exact subspaceDegreeWith_supermodular_of_finite_places X S hfinS wt hwt
    (fun w hw => Or.inl (hsupp w hw)) (fun w h => hU w (hmem w h))
    (fun w h => hU' w (hmem w h))

end Cancellation

end Masullo.PartIV.Shtukas
