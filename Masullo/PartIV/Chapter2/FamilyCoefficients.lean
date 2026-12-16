module

public import Masullo.PartIV.Chapter2.PullbackModule
public import Masullo.PartIII.Chapter4.DivisionSeries
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.TowerLimit
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Canonical local completion data and family coefficient rings (`sht:base`) -/

section BaseRings

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.2.1.1, pp. 410–411; III.1.2.3.3, p. 237. The canonical local completion
datum `LocalGround g v w` at a finite place `w ∣ v`, obtained from `localGround_nonempty`.
As recorded by `localGround_subsingleton`, this datum is unique. -/
def canonicalLocalGround (g : Ground F H) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    LocalGround g v w :=
  Classical.choice (localGround_nonempty g hw)

/-- Paper: Complete IV.2.1.1, p. 411; III.1.2.3.3, p. 237. The local completion datum
`LocalGround g v w` is uniquely determined (continuous extensions of `𝓞 F → 𝓞 H` and `σ_v`
to Hausdorff completions). -/
theorem localGround_subsingleton (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) : Subsingleton (LocalGround g v w) := by
  refine ⟨fun s t ↦ ?_⟩
  have hintMap : s.intMap = t.intMap := by
    apply RingHom.ext
    intro x
    refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
      s.intMap_continuous t.intMap_continuous ?_) x
    funext a
    exact (s.intMap_extends a).trans (t.intMap_extends a).symm
  have htau : s.tau = t.tau := by
    apply RingEquiv.ext
    intro x
    refine congrFun ((w.denseRange_algebraMap H).equalizer
      s.tau_continuous t.tau_continuous ?_) x
    funext a
    exact (s.tau_extends a).trans (t.tau_extends a).symm
  have htauInt : s.tauInt = t.tauInt := by
    apply RingEquiv.ext
    intro x
    apply Subtype.ext
    rw [s.tauInt_coe, t.tauInt_coe, htau]
  cases s
  cases t
  dsimp only at hintMap htau htauInt
  cases hintMap
  cases htau
  cases htauInt
  rfl

/-- Paper: Complete IV.2.1.1, p. 411. A global element of `A = 𝓞 F` whose `v`-adic valuation is
normalized to `1`, furnishing a uniformizer `ϖ_v` of `F_v`. -/
def canonicalGlobalUniformizer (v : HeightOneSpectrum (𝓞 F)) : 𝓞 F :=
  Classical.choose v.intValuation_exists_uniformizer

/-- Paper: Complete IV.2.1.1, p. 411. Characterizing valuation property: `canonicalGlobalUniformizer v`
has normalized `v`-adic valuation `WithZero.exp (-1 : ℤ)`. -/
theorem canonicalGlobalUniformizer_intValuation (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (canonicalGlobalUniformizer v) = WithZero.exp (-1 : ℤ) := by
  exact Classical.choose_spec v.intValuation_exists_uniformizer

/-- Paper: Complete IV.2.1.1, p. 411. The canonical uniformizer `ϖ_v` of `𝒪_{F_v}` induced by
`canonicalGlobalUniformizer v`. -/
@[expose] def canonicalLocalUniformizer (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletionIntegers F :=
  algebraMap (𝓞 F) (v.adicCompletionIntegers F) (canonicalGlobalUniformizer v)

/-- Paper: Complete IV.2.1.1, p. 411. Characterizing equation relating `canonicalLocalUniformizer v`
and `canonicalGlobalUniformizer v`. -/
theorem canonicalLocalUniformizer_eq (v : HeightOneSpectrum (𝓞 F)) :
    canonicalLocalUniformizer v =
      algebraMap (𝓞 F) (v.adicCompletionIntegers F) (canonicalGlobalUniformizer v) := rfl

/-- Paper: Complete IV.2.1.1, p. 411. `canonicalLocalUniformizer v` is a uniformizer
(irreducible element) of `𝒪_{F_v}`. -/
theorem canonicalLocalUniformizer_irreducible (v : HeightOneSpectrum (𝓞 F)) :
    Irreducible (canonicalLocalUniformizer v) := by
  have hval : Valued.v (canonicalLocalUniformizer v : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ) := by
    rw [canonicalLocalUniformizer_eq, HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
      canonicalGlobalUniformizer_intValuation]
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (Valuation.IsUniformizer.is_generator (TauCeti.isUniformizer_adicCompletion_iff.mpr hval))

section GlobalDiscDefs
variable (F H) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2) (`sht:base`), p. 411. The global formal disc over a
family parameter `A`-algebra `R`: `S_R = (B ⊗_A R)⟦h⟧`. -/
@[expose] def GlobalDisc : Type _ :=
  PowerSeries ((𝓞 H) ⊗[𝓞 F] R)

instance instCommRingGlobalDisc : CommRing (GlobalDisc F H R) :=
  inferInstanceAs (CommRing (PowerSeries ((𝓞 H) ⊗[𝓞 F] R)))

instance instAlgebraGlobalDisc : Algebra (𝓞 F) (GlobalDisc F H R) :=
  inferInstanceAs (Algebra (𝓞 F) (PowerSeries ((𝓞 H) ⊗[𝓞 F] R)))

/-- Characterizing ring isomorphism `S_R ≃+* (B ⊗_A R)⟦h⟧`. -/
@[expose] def GlobalDisc.ringEquiv : GlobalDisc F H R ≃+* PowerSeries ((𝓞 H) ⊗[𝓞 F] R) :=
  RingEquiv.refl _

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. The natural base-change homomorphism
`S = B⟦h⟧ → S_R = (B ⊗_A R)⟦h⟧`. -/
@[expose] def GlobalDisc.fromBase : PowerSeries (𝓞 H) →+* GlobalDisc F H R :=
  PowerSeries.map Algebra.TensorProduct.includeLeftRingHom
end GlobalDiscDefs

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. Functoriality `S_R → S_{R'}` induced by an
`A`-algebra homomorphism `R →ₐ[A] R'`. -/
@[expose] def GlobalDisc.baseChange (F H) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') : GlobalDisc F H R →+* GlobalDisc F H R' :=
  PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. Over `R = A = 𝓞 F`, the canonical map
`S = B⟦h⟧ → S_A = (B ⊗_A A)⟦h⟧` is a ring isomorphism. -/
theorem GlobalDisc.fromBase_bijective (F H) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] : Function.Bijective (GlobalDisc.fromBase F H (𝓞 F)) := by
  let e := Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (𝓞 H)
  exact ⟨PowerSeries.map_injective e.symm.toRingHom e.symm.injective,
    PowerSeries.map_surjective e.symm.toRingHom e.symm.surjective⟩

section LocalCoeffQuotDefs
variable (H) (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2) (`sht:base`), p. 411. The `m`-th truncation
`V_w / 𝔪_w^m = V_w / ϖ^m V_w` of `V_w = 𝒪_{H_w}` at a finite place `w` of `H`. Since `H_w / F_v`
is unramified, `𝔪_w = ϖ V_w` for every uniformizer `ϖ` of `F_v`. -/
@[expose] def LocalCoeffQuot : Type _ :=
  w.adicCompletionIntegers H ⧸ (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m

instance instCommRingLocalCoeffQuot : CommRing (LocalCoeffQuot H w m) :=
  inferInstanceAs (CommRing (w.adicCompletionIntegers H ⧸
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m))

instance instAlgebraIntLocalCoeffQuot :
    Algebra (w.adicCompletionIntegers H) (LocalCoeffQuot H w m) :=
  inferInstanceAs (Algebra (w.adicCompletionIntegers H) (w.adicCompletionIntegers H ⧸
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m))

instance instAlgebraBaseLocalCoeffQuot {F : Type*} [Field F] [NumberField F] [Algebra F H] :
    Algebra (𝓞 F) (LocalCoeffQuot H w m) :=
  ((algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w m)).comp
    ((algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (algebraMap (𝓞 F) (𝓞 H)))).toAlgebra
end LocalCoeffQuotDefs

section LocalCoeffRingDefs
variable (F H) (w : HeightOneSpectrum (𝓞 H))

/-- Transition `A`-algebra map `V_w / 𝔪_w^{m+1} →ₐ[A] V_w / 𝔪_w^m`. -/
@[expose] def LocalCoeffQuot.transition (m : ℕ) :
    LocalCoeffQuot H w (m + 1) →ₐ[𝓞 F] LocalCoeffQuot H w m where
  toRingHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
  commutes' _ := rfl

variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Transition ring map `((V_w / 𝔪_w^{m+1}) ⊗_A R) →+* ((V_w / 𝔪_w^m) ⊗_A R)` in the inverse
system defining `V_{w,R}` in (IV.2.1.1.2). -/
@[expose] def localCoeffTowerStep (m : ℕ) :
    (LocalCoeffQuot H w (m + 1) ⊗[𝓞 F] R) →+* (LocalCoeffQuot H w m ⊗[𝓞 F] R) :=
  (Algebra.TensorProduct.map (LocalCoeffQuot.transition F H w m) (AlgHom.id (𝓞 F) R)).toRingHom

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2) (`sht:base`), p. 411. The arithmetically completed
local coefficient ring `V_{w,R} = lim_m ((V_w / ϖ^m) ⊗_A R)`, formed with arithmetic completion
at `ϖ` *after* base change to the `A`-algebra `R`. -/
@[expose] def LocalCoeffRing : Type _ :=
  TauCeti.ringTowerLimit (A := fun m => LocalCoeffQuot H w m ⊗[𝓞 F] R)
    (localCoeffTowerStep F H w R)

instance instCommRingLocalCoeffRing : CommRing (LocalCoeffRing F H w R) :=
  inferInstanceAs (CommRing (TauCeti.ringTowerLimit (A := fun m => LocalCoeffQuot H w m ⊗[𝓞 F] R)
    (localCoeffTowerStep F H w R)))

/-- Canonical projection `V_{w,R} →+* (V_w / 𝔪_w^m) ⊗_A R` onto the `m`-th truncation. -/
def LocalCoeffRing.π (m : ℕ) :
    LocalCoeffRing F H w R →+* (LocalCoeffQuot H w m ⊗[𝓞 F] R) :=
  TauCeti.ringTowerLimit.π (A := fun k => LocalCoeffQuot H w k ⊗[𝓞 F] R)
    (localCoeffTowerStep F H w R) m

/-- Universal property: `V_{w,R}` is the limit of the tower `((V_w / 𝔪_w^m) ⊗_A R)`. -/
theorem LocalCoeffRing.isRingTowerLimit :
    TauCeti.IsRingTowerLimit (A := fun k => LocalCoeffQuot H w k ⊗[𝓞 F] R)
      (localCoeffTowerStep F H w R) (LocalCoeffRing.π F H w R) :=
  TauCeti.isRingTowerLimit_ringTowerLimit (A := fun k => LocalCoeffQuot H w k ⊗[𝓞 F] R)
    (localCoeffTowerStep F H w R)

/-- Canonical ring homomorphism `V_w →+* V_{w,R}` sending `b` to `(b mod 𝔪_w^m) ⊗ 1`. -/
def LocalCoeffRing.fromInt : w.adicCompletionIntegers H →+* LocalCoeffRing F H w R :=
  (LocalCoeffRing.isRingTowerLimit F H w R).liftRingHom
    (fun m => Algebra.TensorProduct.includeLeftRingHom.comp
      (algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w m)))
    (fun _ => by ext x; rfl)

@[simp] theorem LocalCoeffRing.π_fromInt (m : ℕ) (b : w.adicCompletionIntegers H) :
    LocalCoeffRing.π F H w R m (LocalCoeffRing.fromInt F H w R b) =
      algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w m) b ⊗ₜ[𝓞 F] 1 := by
  exact (LocalCoeffRing.isRingTowerLimit F H w R).π_liftRingHom _ _ m b

/-- Canonical ring homomorphism `R →+* V_{w,R}` sending `r` to `1 ⊗ r`. -/
def LocalCoeffRing.fromParam : R →+* LocalCoeffRing F H w R :=
  (LocalCoeffRing.isRingTowerLimit F H w R).liftRingHom
    (fun m => (Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := LocalCoeffQuot H w m)
      (B := R)).toRingHom)
    (fun _ => by ext r; rfl)

@[simp] theorem LocalCoeffRing.π_fromParam (m : ℕ) (r : R) :
    LocalCoeffRing.π F H w R m (LocalCoeffRing.fromParam F H w R r) =
      (1 : LocalCoeffQuot H w m) ⊗ₜ[𝓞 F] r := by
  exact (LocalCoeffRing.isRingTowerLimit F H w R).π_liftRingHom _ _ m r

instance instAlgebraLocalCoeffRing : Algebra (𝓞 F) (LocalCoeffRing F H w R) :=
  ((LocalCoeffRing.fromParam F H w R).comp (algebraMap (𝓞 F) R)).toAlgebra

/-- Canonical ring homomorphism `(B ⊗_A R) →+* V_{w,R}` combining `B → V_w` and `id_R`. -/
def LocalCoeffRing.fromBaseTensor : ((𝓞 H) ⊗[𝓞 F] R) →+* LocalCoeffRing F H w R :=
  (LocalCoeffRing.isRingTowerLimit F H w R).liftRingHom
    (fun m => (Algebra.TensorProduct.map
      ({ toRingHom := (algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w m)).comp
           (algebraMap (𝓞 H) (w.adicCompletionIntegers H))
         commutes' := fun _ => rfl } : 𝓞 H →ₐ[𝓞 F] LocalCoeffQuot H w m)
      (AlgHom.id (𝓞 F) R)).toRingHom)
    (fun _ => by ext x <;> rfl)

@[simp] theorem LocalCoeffRing.π_fromBaseTensor (m : ℕ) (b : 𝓞 H) (r : R) :
    LocalCoeffRing.π F H w R m (LocalCoeffRing.fromBaseTensor F H w R (b ⊗ₜ[𝓞 F] r)) =
      algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w m)
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b) ⊗ₜ[𝓞 F] r := by
  exact (LocalCoeffRing.isRingTowerLimit F H w R).π_liftRingHom _ _ m (b ⊗ₜ[𝓞 F] r)

@[simp] theorem LocalCoeffRing.fromBaseTensor_tmul (b : 𝓞 H) (r : R) :
    LocalCoeffRing.fromBaseTensor F H w R (b ⊗ₜ[𝓞 F] r) =
      LocalCoeffRing.fromInt F H w R (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b) *
        LocalCoeffRing.fromParam F H w R r := by
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext; intro m
  rw [map_mul, LocalCoeffRing.π_fromBaseTensor, LocalCoeffRing.π_fromInt,
    LocalCoeffRing.π_fromParam, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end LocalCoeffRingDefs

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. For every uniformizer `ϖ` of `F_v`, the
truncation ideal `(IsLocalRing.maximalIdeal V_w) ^ m` equals `Ideal.span {s.intMap ϖ} ^ m`. -/
theorem LocalCoeffQuot.ideal_eq_uniformizer_pow {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (hϖ : Irreducible ϖ) (m : ℕ) :
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m =
      (Ideal.span {s.intMap ϖ}) ^ m := by
  rw [localUniformizer_span_eq_maximalIdeal s ϖ hϖ]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. Over `R = A = 𝓞 F`, the canonical map
`V_w → V_{w,A}` is a ring isomorphism (since `V_w` is `ϖ`-adically complete). -/
theorem LocalCoeffRing.fromInt_bijective (F H) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (w : HeightOneSpectrum (𝓞 H)) :
    Function.Bijective (LocalCoeffRing.fromInt F H w (𝓞 F)) := by
  let I := IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)
  let e (m : ℕ) := (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (LocalCoeffQuot H w m)).symm
  have hπ (a : w.adicCompletionIntegers H) (m : ℕ) :
      LocalCoeffRing.π F H w (𝓞 F) m (LocalCoeffRing.fromInt F H w (𝓞 F) a) =
        e m (Ideal.Quotient.mk (I ^ m) a) :=
    LocalCoeffRing.π_fromInt F H w (𝓞 F) m a
  constructor
  · intro a b hab
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro m
    have heq := congrArg (LocalCoeffRing.π F H w (𝓞 F) m) hab
    rw [hπ, hπ] at heq
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
      (Ideal.Quotient.eq.mp ((e m).injective heq))
  · intro x
    let hlimit := LocalCoeffRing.isRingTowerLimit F H w (𝓞 F)
    choose b hb using fun m ↦ Ideal.Quotient.mk_surjective (I := I ^ m)
      ((e m).symm (LocalCoeffRing.π F H w (𝓞 F) m x))
    have hx (m : ℕ) :
        e m (Ideal.Quotient.mk (I ^ m) (b m)) = LocalCoeffRing.π F H w (𝓞 F) m x :=
      (congrArg (e m) (hb m)).trans ((e m).apply_symm_apply _)
    have hc : AdicCompletion.IsAdicCauchy I (w.adicCompletionIntegers H) b := by
      apply (AdicCompletion.isAdicCauchy_iff I _ b).mpr
      intro m
      have hstep := hlimit.τ_π m x
      rw [← hx (m + 1), ← hx m] at hstep
      have heq : e m (Ideal.Quotient.mk (I ^ m) (b (m + 1))) =
          e m (Ideal.Quotient.mk (I ^ m) (b m)) := hstep
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
        (Ideal.Quotient.eq.mp ((e m).injective heq.symm))
    have hcomplete : IsPrecomplete I (w.adicCompletionIntegers H) := inferInstance
    obtain ⟨a, ha⟩ := hcomplete.prec (f := b) (fun h ↦ hc h)
    refine ⟨a, hlimit.ext fun m ↦ ?_⟩
    rw [hπ, ← hx m]
    apply congrArg (e m)
    exact Ideal.Quotient.eq.mpr (by
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using (ha m).symm)

/-- Paper: Complete IV.2.1.1, p. 411. Arithmetic completion is performed *after* change of
coefficients: if the prime `𝔭_v` becomes the unit ideal in `R` (`𝔭_v R = R`), then `V_{w,R} = 0`
so the place `w ∣ v` contributes no condition.

Deviation: E-044. Page 411 writes "If `ϖ` is already a unit in `R`, the place contributes no condition,
by (IV.2.1.1.2)". Because `ϖ` is a uniformizer of `F_v` rather than necessarily a global generator
of `𝔭_v ⊆ A = 𝓞 F` when `𝔭_v` is non-principal, the exact intrinsic condition on a general
`A`-algebra `R` is `𝔭_v R = R` (`v.asIdeal.map (algebraMap (𝓞 F) R) = ⊤`), which specializes to
`IsUnit (algebraMap (𝓞 F) R ϖ)` whenever `𝔭_v = (ϖ)` is principal and holds in particular when
the residue characteristic `p` is a unit in `R` or `R` is an `F`-algebra. -/
theorem LocalCoeffRing.subsingleton_of_ideal_map_top {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (hunit : v.asIdeal.map (algebraMap (𝓞 F) R) = ⊤) :
    Subsingleton (LocalCoeffRing F H w R) := by
  let := hw
  apply subsingleton_of_zero_eq_one
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
  intro m
  rw [map_zero, map_one]
  have hpow : v.asIdeal ^ m ≤ (w.asIdeal ^ m).comap (algebraMap (𝓞 F) (𝓞 H)) := by
    rw [Ideal.over_def w.asIdeal v.asIdeal, Ideal.under_def]
    exact Ideal.le_comap_pow _ m
  have hzero (a : 𝓞 F) (ha : a ∈ v.asIdeal ^ m) :
      algebraMap (𝓞 F) (LocalCoeffQuot H w m) a = 0 := by
    let I := IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)
    have hmem : algebraMap (𝓞 F) (𝓞 H) a ∈
        (I ^ m).comap (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) := by
      rw [← Ideal.under_def, w.under_maximalIdeal_pow_adicCompletionIntegers]
      exact hpow ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let left : LocalCoeffQuot H w m →ₐ[𝓞 F] LocalCoeffQuot H w m ⊗[𝓞 F] R :=
    Algebra.TensorProduct.includeLeft
  let right : R →ₐ[𝓞 F] LocalCoeffQuot H w m ⊗[𝓞 F] R :=
    Algebra.TensorProduct.includeRight
  have hker : (v.asIdeal ^ m).map (algebraMap (𝓞 F) R) ≤ RingHom.ker right.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    calc
      right (algebraMap (𝓞 F) R a) = left (algebraMap (𝓞 F) (LocalCoeffQuot H w m) a) :=
        (right.commutes a).trans (left.commutes a).symm
      _ = 0 := by rw [hzero a ha, map_zero]
  rw [Ideal.map_pow, hunit, Ideal.top_pow] at hker
  have hone := hker (show (1 : R) ∈ (⊤ : Ideal R) from Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at hone
  exact hone.symm

end BaseRings

end Masullo.PartIV.Shtukas
