module

public import Masullo.PartIV.Chapter2.Shtukas

/-! Functorial base-change homomorphisms along an `A = 𝓞 F`-algebra homomorphism `f : R →ₐ[A] R'`
for all family coefficient and local disc rings of Complete IV.2.1.1–IV.2.1.2 (`S_R`, `V_{w,R}`,
`D_{w,R}`, `U_{w,R}`, `D_{w,R}[1/ϖ]`, `P^+_{w,j,R}`, `P_{w,j,R}`), together with compatibility
with `i_w`, `φ_w`, and `f_{j+1}^*` (used throughout Complete IV.2.2, pp. 413–416). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section FamilyBaseChange

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-! ### Global formal disc `S_R` -/

section GlobalDiscBC

variable (F H)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. The parameter inclusion `R →+* S_R` sending
`r` to the constant series `1 ⊗ r`. -/
@[expose] def GlobalDisc.fromParam (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    R →+* GlobalDisc F H R :=
  PowerSeries.C.comp (Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := 𝓞 H) (B := R)).toRingHom

/-- Functoriality of `GlobalDisc.baseChange` on the identity `A`-algebra homomorphism. -/
@[simp] theorem GlobalDisc.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R) = RingHom.id (GlobalDisc F H R) := by
  have h : (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) (AlgHom.id (𝓞 F) R)).toRingHom =
      RingHom.id ((𝓞 H) ⊗[𝓞 F] R) := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b r => rfl
    | add x y hx hy => simp only [map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
  change PowerSeries.map _ = RingHom.id _
  rw [h]
  exact RingHom.ext fun p => congrFun PowerSeries.map_id p

/-- Functoriality of `GlobalDisc.baseChange` under composition `R → R' → R''`. -/
theorem GlobalDisc.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    GlobalDisc.baseChange F H (g.comp f) =
      (GlobalDisc.baseChange F H g).comp (GlobalDisc.baseChange F H f) := by
  have h : (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) (g.comp f)).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) g).toRingHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b r => rfl
    | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  change PowerSeries.map _ = (PowerSeries.map _).comp (PowerSeries.map _)
  rw [h, PowerSeries.map_comp]

/-- `GlobalDisc.baseChange f` commutes with `GlobalDisc.fromBase : S → S_R`. -/
theorem GlobalDisc.baseChange_comp_fromBase {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (GlobalDisc.baseChange F H f).comp (GlobalDisc.fromBase F H R) =
      GlobalDisc.fromBase F H R' := by
  change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
  rw [← PowerSeries.map_comp]
  congr 1
  ext b
  simp

end GlobalDiscBC

/-! ### Local coefficient ring `V_{w,R}` and local formal disc `D_{w,R}` -/

section LocalCoeffBC

variable (F H) (w : HeightOneSpectrum (𝓞 H))

/-- Paper: Complete IV.2.2.1, p. 413; IV.2.2.2, p. 414. Functoriality `V_{w,R} →+* V_{w,R'}`
induced by an `A`-algebra homomorphism `f : R →ₐ[A] R'`. -/
def LocalCoeffRing.baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalCoeffRing F H w R →+* LocalCoeffRing F H w R' :=
  (LocalCoeffRing.isRingTowerLimit F H w R').liftRingHom
    (fun m =>
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f).toRingHom.comp
        (LocalCoeffRing.π F H w R m))
    (fun m => by
      have hsq :
          (localCoeffTowerStep F H w R' m).comp
              (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w (m + 1))) f).toRingHom =
            (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f).toRingHom.comp
              (localCoeffTowerStep F H w R m) := by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a r => rfl
        | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
      rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
        (LocalCoeffRing.isRingTowerLimit F H w R).comp_eq m])

/-- Characterizing projection equation for `LocalCoeffRing.baseChange`. -/
@[simp] theorem LocalCoeffRing.π_baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (m : ℕ)
    (x : LocalCoeffRing F H w R) :
    LocalCoeffRing.π F H w R' m (LocalCoeffRing.baseChange F H w f x) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f
        (LocalCoeffRing.π F H w R m x) :=
  (LocalCoeffRing.isRingTowerLimit F H w R').π_liftRingHom _ _ m x

@[simp] theorem LocalCoeffRing.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalCoeffRing.baseChange F H w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalCoeffRing F H w R) := by
  apply RingHom.ext
  intro x
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
  intro m
  rw [LocalCoeffRing.π_baseChange, RingHom.id_apply]
  induction LocalCoeffRing.π F H w R m x using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]

theorem LocalCoeffRing.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalCoeffRing.baseChange F H w (g.comp f) =
      (LocalCoeffRing.baseChange F H w g).comp (LocalCoeffRing.baseChange F H w f) := by
  apply RingHom.ext
  intro x
  apply (LocalCoeffRing.isRingTowerLimit F H w R'').ext
  intro m
  rw [RingHom.comp_apply, LocalCoeffRing.π_baseChange, LocalCoeffRing.π_baseChange,
    LocalCoeffRing.π_baseChange]
  induction LocalCoeffRing.π F H w R m x using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]

theorem LocalCoeffRing.baseChange_comp_fromInt {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.fromInt F H w R) =
      LocalCoeffRing.fromInt F H w R' := by
  apply RingHom.ext
  intro b
  apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
  intro m
  rw [RingHom.comp_apply, LocalCoeffRing.π_baseChange, LocalCoeffRing.π_fromInt,
    LocalCoeffRing.π_fromInt]
  simp

theorem LocalCoeffRing.baseChange_comp_fromBaseTensor {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.fromBaseTensor F H w R) =
      (LocalCoeffRing.fromBaseTensor F H w R').comp
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b r =>
    apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
    intro m
    simp
  | add y z hy hz => simp only [RingHom.comp_apply, map_add] at hy hz ⊢; rw [hy, hz]

/-- Paper: Complete IV.2.2.1, p. 413. Because `σ_v` fixes the parameters, `LocalCoeffRing.frob`
commutes with base change along `f : R →ₐ[A] R'`. -/
theorem LocalCoeffRing.baseChange_comp_frob {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    (s : LocalGround g v w) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.frob s R) =
      (LocalCoeffRing.frob s R').comp (LocalCoeffRing.baseChange F H w f) := by sorry

/-- Paper: Complete IV.2.2.1, p. 413; IV.2.2.2, p. 414. Functoriality `D_{w,R} →+* D_{w,R'}`
induced by `f : R →ₐ[A] R'`. -/
@[expose] def LocalDisc.baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDisc F H w R →+* LocalDisc F H w R' :=
  PowerSeries.map (LocalCoeffRing.baseChange F H w f)

@[simp] theorem LocalDisc.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalDisc.baseChange F H w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalDisc F H w R) := by
  change PowerSeries.map _ = RingHom.id _
  rw [LocalCoeffRing.baseChange_id]
  exact RingHom.ext fun p => congrFun PowerSeries.map_id p

theorem LocalDisc.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalDisc.baseChange F H w (g.comp f) =
      (LocalDisc.baseChange F H w g).comp (LocalDisc.baseChange F H w f) := by
  change PowerSeries.map _ = (PowerSeries.map _).comp (PowerSeries.map _)
  rw [LocalCoeffRing.baseChange_comp, PowerSeries.map_comp]

theorem LocalDisc.baseChange_comp_localFamilyDiscMap {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (localFamilyDiscMap F H w R) =
      (localFamilyDiscMap F H w R').comp (GlobalDisc.baseChange F H f) := by
  change (PowerSeries.map _).comp (PowerSeries.map _) =
    (PowerSeries.map _).comp (PowerSeries.map _)
  rw [← PowerSeries.map_comp, ← PowerSeries.map_comp,
    LocalCoeffRing.baseChange_comp_fromBaseTensor]

/-- Paper: Complete IV.2.2.1, p. 413. Because (IV.2.1.1.1) fixes the parameters, the family
local Frobenius `φ_w` commutes with base change `D_{w,R} →+* D_{w,R'}`. -/
theorem LocalDisc.baseChange_comp_familyLocalFrobenius {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} (s : LocalGround g v w)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (familyLocalFrobenius G s R) =
      (familyLocalFrobenius G s R').comp (LocalDisc.baseChange F H w f) := by sorry

end LocalCoeffBC

/-! ### Adic local ring `U_{w,R}`, `D_{w,R}[1/ϖ]`, `P^+_{w,j,R}`, and `P_{w,j,R}` -/

section LocalRingsBC

variable {g : Ground F H} {c : CoherentGenerators g}

section
private lemma localDisc_baseChange_comp_fromBase {w : HeightOneSpectrum (𝓞 H)}
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (LocalDisc.fromBase F H w R) =
      LocalDisc.fromBase F H w R' := by
  change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
  rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
end

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `U_{w,R} →+* U_{w,R'}` induced by
`f : R →ₐ[A] R'`. -/
def AdicLocalRing.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    AdicLocalRing G v w R →+* AdicLocalRing G v w R' :=
  IsLocalization.Away.lift (familyDivisionFactor G v w R 1)
    (g := (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')).comp
      (LocalDisc.baseChange F H w f))
    (by
      rw [RingHom.comp_apply]
      have h : LocalDisc.baseChange F H w f (familyDivisionFactor G v w R 1) =
          familyDivisionFactor G v w R' 1 :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w 1)
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (familyDivisionFactor G v w R' 1))

@[simp] theorem AdicLocalRing.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : LocalDisc F H w R) :
    AdicLocalRing.baseChange G v w f (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R) x) =
      algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R') (LocalDisc.baseChange F H w f x) :=
  IsLocalization.Away.lift_eq (familyDivisionFactor G v w R 1) _ x

@[simp] theorem AdicLocalRing.baseChange_id (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    AdicLocalRing.baseChange G v w (AlgHom.id (𝓞 F) R) = RingHom.id (AdicLocalRing G v w R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (familyDivisionFactor G v w R 1))
  ext x
  simp [AdicLocalRing.baseChange_algebraMap, LocalDisc.baseChange_id]

theorem AdicLocalRing.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    AdicLocalRing.baseChange G v w (g'.comp f) =
      (AdicLocalRing.baseChange G v w g').comp (AdicLocalRing.baseChange G v w f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (familyDivisionFactor G v w R 1))
  ext x
  simp [AdicLocalRing.baseChange_algebraMap, LocalDisc.baseChange_comp]

/-- Paper: Complete IV.2.2.1, p. 413. `AdicLocalRing.baseChange` intertwines the Frobenius legs
`legMap ... a` (`a = 0, 1`) with `GlobalDisc.baseChange`. -/
theorem AdicLocalRing.baseChange_comp_legMap (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (a : ℕ) :
    (AdicLocalRing.baseChange G v w f).comp
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) a) =
      (legMap G s R' (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) a).comp
        (GlobalDisc.baseChange F H f) := by
  ext x
  simp only [legMap, RingHom.comp_apply, AdicLocalRing.baseChange_algebraMap]
  congr 1
  have hpow : ∀ n : ℕ,
      (LocalDisc.baseChange F H w f).comp ((familyLocalFrobenius G s R) ^ n) =
        ((familyLocalFrobenius G s R') ^ n).comp (LocalDisc.baseChange F H w f) := by
    intro n
    induction n with
    | zero =>
      ext y
      rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (LocalDisc.baseChange F H w f).comp
          ((familyLocalFrobenius G s R).comp ((familyLocalFrobenius G s R) ^ k)) =
        ((familyLocalFrobenius G s R').comp ((familyLocalFrobenius G s R') ^ k)).comp
          (LocalDisc.baseChange F H w f)
      rw [← RingHom.comp_assoc, LocalDisc.baseChange_comp_familyLocalFrobenius F H w G s f,
        RingHom.comp_assoc, ih, ← RingHom.comp_assoc]
  have h1 := RingHom.congr_fun (hpow a) (localFamilyDiscMap F H w R x)
  have h2 := RingHom.congr_fun (LocalDisc.baseChange_comp_localFamilyDiscMap F H w f) x
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- Functoriality `D_{w,R}[1/ϖ] →+* D_{w,R'}[1/ϖ]` induced by `f : R →ₐ[A] R'`. -/
def LocalDiscInv.baseChange (F H) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDiscInv F H v w R →+* LocalDiscInv F H v w R' :=
  IsLocalization.Away.lift (localDiscUniformizer F H v w R)
    (g := (algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R')).comp
      (LocalDisc.baseChange F H w f))
    (by
      rw [RingHom.comp_apply]
      have h : LocalDisc.baseChange F H w f (localDiscUniformizer F H v w R) =
          localDiscUniformizer F H v w R' :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) _
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R'))

@[simp] theorem LocalDiscInv.baseChange_algebraMap (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (x : LocalDisc F H w R) :
    LocalDiscInv.baseChange F H v w f
        (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) x) =
      algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R')
        (LocalDisc.baseChange F H w f x) :=
  IsLocalization.Away.lift_eq (localDiscUniformizer F H v w R) _ x

@[simp] theorem LocalDiscInv.baseChange_id (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalDiscInv.baseChange F H v w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalDiscInv F H v w R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (localDiscUniformizer F H v w R))
  ext x
  simp [LocalDiscInv.baseChange_algebraMap, LocalDisc.baseChange_id]

theorem LocalDiscInv.baseChange_comp (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    [CommRing R''] [Algebra (𝓞 F) R''] (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalDiscInv.baseChange F H v w (g'.comp f) =
      (LocalDiscInv.baseChange F H v w g').comp (LocalDiscInv.baseChange F H v w f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (localDiscUniformizer F H v w R))
  ext x
  simp [LocalDiscInv.baseChange_algebraMap, LocalDisc.baseChange_comp]

section
private lemma localDiscInv_baseChange_divisionFactor_le (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    Ideal.span {divisionFactorInv G v w R j} ≤
      (Ideal.span {divisionFactorInv G v w R' j}).comap
        (LocalDiscInv.baseChange F H v w f).toIntAlgHom := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  change LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w R j) ∈
    Ideal.span {divisionFactorInv G v w R' j}
  have h : LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w R j) =
      divisionFactorInv G v w R' j := by
    change LocalDiscInv.baseChange F H v w f
      (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) (familyDivisionFactor G v w R j)) = _
    rw [LocalDiscInv.baseChange_algebraMap]
    congr 1
    exact RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w j)
  rw [h]
  exact Ideal.subset_span (Set.mem_singleton _)
end

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `P^+_{w,j,R} →+* P^+_{w,j,R'}` induced by
`f : R →ₐ[A] R'`. -/
def DivisionDisc.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    DivisionDisc G v w R j →+* DivisionDisc G v w R' j :=
  (AdicCompletion.mapₐ (LocalDiscInv.baseChange F H v w f).toIntAlgHom
    (localDiscInv_baseChange_divisionFactor_le G v w j f)).toRingHom

@[simp] theorem DivisionDisc.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : LocalDiscInv F H v w R) :
    DivisionDisc.baseChange G v w j f
        (algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j) x) =
      algebraMap (LocalDiscInv F H v w R') (DivisionDisc G v w R' j)
        (LocalDiscInv.baseChange F H v w f x) :=
  AdicCompletion.mapₐ_of (LocalDiscInv.baseChange F H v w f).toIntAlgHom
    (localDiscInv_baseChange_divisionFactor_le G v w j f) x

@[simp] theorem DivisionDisc.baseChange_id (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    DivisionDisc.baseChange G v w j (AlgHom.id (𝓞 F) R) =
      RingHom.id (DivisionDisc G v w R j) := by
  ext x
  let x' : AdicCompletion (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R) := x
  have h1 : (LocalDiscInv.baseChange F H v w (AlgHom.id (𝓞 F) R)).toIntAlgHom =
      AlgHom.id ℤ (LocalDiscInv F H v w R) := by
    ext y
    exact RingHom.congr_fun (LocalDiscInv.baseChange_id v w R) y
  change AdicCompletion.mapₐ _ _ x' = x'
  simp only [h1, AdicCompletion.mapₐ_id]
  rfl

theorem DivisionDisc.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    DivisionDisc.baseChange G v w j (g'.comp f) =
      (DivisionDisc.baseChange G v w j g').comp (DivisionDisc.baseChange G v w j f) := by
  ext x
  let x' : AdicCompletion (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R) := x
  have h1 : (LocalDiscInv.baseChange F H v w (g'.comp f)).toIntAlgHom =
      (LocalDiscInv.baseChange F H v w g').toIntAlgHom.comp
        (LocalDiscInv.baseChange F H v w f).toIntAlgHom := by
    ext y
    exact RingHom.congr_fun (LocalDiscInv.baseChange_comp v w g' f) y
  change AdicCompletion.mapₐ _ _ x' = AdicCompletion.mapₐ _ _ (AdicCompletion.mapₐ _ _ x')
  rw [AdicCompletion.mapₐ_mapₐ]
  exact AdicCompletion.mapₐ_congr (fun y => AlgHom.congr_fun h1 y) x'

theorem DivisionDisc.baseChange_comp_toDivisionDisc (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (DivisionDisc.baseChange G v w j f).comp (toDivisionDisc G v w R j) =
      (toDivisionDisc G v w R' j).comp (LocalDisc.baseChange F H w f) := by
  ext x
  simp only [toDivisionDisc, RingHom.comp_apply, DivisionDisc.baseChange_algebraMap,
    LocalDiscInv.baseChange_algebraMap]

theorem DivisionDisc.baseChange_comp_divisionDiscFrob (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (DivisionDisc.baseChange G v w (j + 1) f).comp (divisionDiscFrob G R s j) =
      (divisionDiscFrob G R' s j).comp (DivisionDisc.baseChange G v w j f) := by sorry

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `P_{w,j,R} →+* P_{w,j,R'}` induced by
`f : R →ₐ[A] R'`. -/
def PuncturedDivisionDisc.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    PuncturedDivisionDisc G v w R j →+* PuncturedDivisionDisc G v w R' j :=
  IsLocalization.Away.lift (divisionFactorDisc G v w R j)
    (g := (algebraMap (DivisionDisc G v w R' j) (PuncturedDivisionDisc G v w R' j)).comp
      (DivisionDisc.baseChange G v w j f))
    (by
      rw [RingHom.comp_apply]
      have h1 : LocalDisc.baseChange F H w f (familyDivisionFactor G v w R j) =
          familyDivisionFactor G v w R' j :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w j)
      have h : DivisionDisc.baseChange G v w j f (divisionFactorDisc G v w R j) =
          divisionFactorDisc G v w R' j := by
        change (DivisionDisc.baseChange G v w j f).comp (toDivisionDisc G v w R j)
            (familyDivisionFactor G v w R j) =
          toDivisionDisc G v w R' j (familyDivisionFactor G v w R' j)
        rw [DivisionDisc.baseChange_comp_toDivisionDisc, RingHom.comp_apply, h1]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w R' j))

@[simp] theorem PuncturedDivisionDisc.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : DivisionDisc G v w R j) :
    PuncturedDivisionDisc.baseChange G v w j f
        (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j) x) =
      algebraMap (DivisionDisc G v w R' j) (PuncturedDivisionDisc G v w R' j)
        (DivisionDisc.baseChange G v w j f x) :=
  IsLocalization.Away.lift_eq (divisionFactorDisc G v w R j) _ x

@[simp] theorem PuncturedDivisionDisc.baseChange_id (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    PuncturedDivisionDisc.baseChange G v w j (AlgHom.id (𝓞 F) R) =
      RingHom.id (PuncturedDivisionDisc G v w R j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp [PuncturedDivisionDisc.baseChange_algebraMap, DivisionDisc.baseChange_id]

theorem PuncturedDivisionDisc.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    PuncturedDivisionDisc.baseChange G v w j (g'.comp f) =
      (PuncturedDivisionDisc.baseChange G v w j g').comp
        (PuncturedDivisionDisc.baseChange G v w j f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp [PuncturedDivisionDisc.baseChange_algebraMap, DivisionDisc.baseChange_comp]

theorem PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (PuncturedDivisionDisc.baseChange G v w j f).comp (globalToPuncturedDisc G v w R j) =
      (globalToPuncturedDisc G v w R' j).comp (GlobalDisc.baseChange F H f) := by
  ext x
  simp only [globalToPuncturedDisc, globalToDivisionDisc, RingHom.comp_apply,
    PuncturedDivisionDisc.baseChange_algebraMap]
  congr 1
  rw [← RingHom.comp_apply, DivisionDisc.baseChange_comp_toDivisionDisc, RingHom.comp_apply]
  congr 1
  exact RingHom.congr_fun (LocalDisc.baseChange_comp_localFamilyDiscMap F H w f) x

theorem PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (PuncturedDivisionDisc.baseChange G v w (j + 1) f).comp (puncturedDiscFrob G R s j) =
      (puncturedDiscFrob G R' s j).comp (PuncturedDivisionDisc.baseChange G v w j f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp only [RingHom.comp_apply, PuncturedDivisionDisc.baseChange_algebraMap]
  have h1 := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G R s j) x
  have h2 := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G R' s j)
    (DivisionDisc.baseChange G v w j f x)
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2, PuncturedDivisionDisc.baseChange_algebraMap]
  congr 1
  exact RingHom.congr_fun (DivisionDisc.baseChange_comp_divisionDiscFrob G s j f) x

end LocalRingsBC

end FamilyBaseChange

end Masullo.PartIV.Shtukas
