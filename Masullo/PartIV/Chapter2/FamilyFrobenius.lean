module

public import Masullo.PartIV.Chapter2.FamilyCoefficients

/-! Frobenius on the family coefficient rings and its scalar-extension legs (Complete IV.2.1.1, p. 411). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section BaseRings

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

private lemma tauInt_fixes_base (s : LocalGround g v w) (a : 𝓞 F) :
    s.tauInt (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a)) =
      algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a) := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  change s.tau (algebraMap H (w.adicCompletion H) (algebraMap F H (a : F))) =
    algebraMap H (w.adicCompletion H) (algebraMap F H (a : F))
  rw [s.tau_extends, AlgEquiv.commutes]

private lemma tauInt_map_maximalIdeal_pow (s : LocalGround g v w) (m : ℕ) :
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m ≤
      ((IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) ^ m).comap s.tauInt.toRingHom := by
  have h1 : IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) ≤
      (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).comap s.tauInt.toRingHom := by
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    intro hu
    have hu' : IsUnit (s.tauInt.symm (s.tauInt x)) := hu.map s.tauInt.symm.toRingHom
    rw [RingEquiv.symm_apply_apply] at hu'
    exact hx hu'
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul (ih ha) (h1 hb)

private def localCoeffQuotFrob (s : LocalGround g v w) (m : ℕ) :
    LocalCoeffQuot H w m →ₐ[𝓞 F] LocalCoeffQuot H w m where
  toRingHom := Ideal.quotientMap _ s.tauInt.toRingHom (tauInt_map_maximalIdeal_pow s m)
  commutes' a := by
    change Ideal.Quotient.mk _ (s.tauInt (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) a))) =
      Ideal.Quotient.mk _ (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
        (algebraMap (𝓞 F) (𝓞 H) a))
    rw [tauInt_fixes_base]
end

section CoeffFrob
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1)–(IV.2.1.1.2), p. 411. The arithmetic Frobenius
endomorphism on `V_{w,R}` acting by `σ_v` (`s.tauInt`) on `V_w` and fixing the family ring `R`. -/
def LocalCoeffRing.frob : LocalCoeffRing F H w R →+* LocalCoeffRing F H w R :=
  (LocalCoeffRing.isRingTowerLimit F H w R).liftRingHom
    (fun m => (Algebra.TensorProduct.map (localCoeffQuotFrob s m) (AlgHom.id (𝓞 F) R)).toRingHom.comp
      (LocalCoeffRing.π F H w R m))
    (fun m => by
      have hsq : (localCoeffTowerStep F H w R m).comp
          (Algebra.TensorProduct.map (localCoeffQuotFrob s (m + 1)) (AlgHom.id (𝓞 F) R)).toRingHom =
          (Algebra.TensorProduct.map (localCoeffQuotFrob s m) (AlgHom.id (𝓞 F) R)).toRingHom.comp
            (localCoeffTowerStep F H w R m) := by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a r =>
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
          rfl
        | add x y hx hy =>
          simp only [RingHom.comp_apply, map_add] at hx hy ⊢
          rw [hx, hy]
      rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
        (LocalCoeffRing.isRingTowerLimit F H w R).comp_eq m])

section CoeffFrobHelpers

private theorem localCoeffRing_π_frob (m : ℕ) (x : LocalCoeffRing F H w R) :
    LocalCoeffRing.π F H w R m (LocalCoeffRing.frob s R x) =
      Algebra.TensorProduct.map (localCoeffQuotFrob s m) (AlgHom.id (𝓞 F) R)
        (LocalCoeffRing.π F H w R m x) :=
  (LocalCoeffRing.isRingTowerLimit F H w R).π_liftRingHom _ _ m x

end CoeffFrobHelpers

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1), p. 411. On `V_w`, `LocalCoeffRing.frob s` agrees
with `s.tauInt`. -/
theorem LocalCoeffRing.frob_fromInt (b : w.adicCompletionIntegers H) :
    LocalCoeffRing.frob s R (LocalCoeffRing.fromInt F H w R b) =
      LocalCoeffRing.fromInt F H w R (s.tauInt b) := by
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
  intro m
  rw [localCoeffRing_π_frob, LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromInt,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- Paper: Complete IV.2.1.1, p. 411. The local Frobenius fixes every scalar in the family ring
`R` ("We let `φ_w` fix `R`. Thus we are varying the coefficients of a family."). -/
theorem LocalCoeffRing.frob_fromParam (r : R) :
    LocalCoeffRing.frob s R (LocalCoeffRing.fromParam F H w R r) =
      LocalCoeffRing.fromParam F H w R r := by
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
  intro m
  rw [localCoeffRing_π_frob, LocalCoeffRing.π_fromParam,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
end CoeffFrob

section LocalDiscDefs
variable (F H) (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2) (`sht:base`), p. 411. The completed local formal disc
over a family parameter `A`-algebra `R`: `D_{w,R} = V_{w,R}⟦h⟧`. -/
@[expose] def LocalDisc : Type _ :=
  PowerSeries (LocalCoeffRing F H w R)

instance instCommRingLocalDisc : CommRing (LocalDisc F H w R) :=
  inferInstanceAs (CommRing (PowerSeries (LocalCoeffRing F H w R)))

instance instAlgebraCoeffLocalDisc : Algebra (LocalCoeffRing F H w R) (LocalDisc F H w R) :=
  inferInstanceAs (Algebra (LocalCoeffRing F H w R) (PowerSeries (LocalCoeffRing F H w R)))

instance instAlgebraBaseLocalDisc : Algebra (𝓞 F) (LocalDisc F H w R) :=
  inferInstanceAs (Algebra (𝓞 F) (PowerSeries (LocalCoeffRing F H w R)))

/-- Characterizing ring isomorphism `D_{w,R} ≃+* V_{w,R}⟦h⟧`. -/
@[expose] def LocalDisc.ringEquiv : LocalDisc F H w R ≃+* PowerSeries (LocalCoeffRing F H w R) :=
  RingEquiv.refl _

/-- Canonical base-change homomorphism `D_w = V_w⟦h⟧ →+* D_{w,R} = V_{w,R}⟦h⟧`. -/
@[expose] def LocalDisc.fromBase : PowerSeries (w.adicCompletionIntegers H) →+* LocalDisc F H w R :=
  PowerSeries.map (LocalCoeffRing.fromInt F H w R)

/-- Paper: Complete IV.2.1.1, p. 411. The natural map `i_w : S_R → D_{w,R}` from the global
formal disc to the completed local formal disc in a family over `R`. -/
@[expose] def localFamilyDiscMap : GlobalDisc F H R →+* LocalDisc F H w R :=
  PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w R)
end LocalDiscDefs

section DiscFrob
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

private lemma familyLocalFrobenius_hasSubst :
    PowerSeries.HasSubst (a := LocalDisc.ringEquiv F H w R
      (LocalDisc.fromBase F H w R (localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries))) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    change PowerSeries.constantCoeff
      (PowerSeries.map (LocalCoeffRing.fromInt F H w R)
        (PowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H))
          (G.idealHom (primeIdeal v)).toPowerSeries)) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, (G.idealHom (primeIdeal v)).zero_constantCoeff,
      map_zero, map_zero])

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1)–(IV.2.1.1.2), p. 411. The local Frobenius endomorphism
`φ_w : D_{w,R} →+* D_{w,R}` on `D_{w,R} = V_{w,R}⟦h⟧`, acting by `σ_v` on `V_w`, fixing `R`,
and sending `h` to `Φ_v(h)`. -/
def familyLocalFrobenius : LocalDisc F H w R →+* LocalDisc F H w R :=
  ((LocalDisc.ringEquiv F H w R).symm.toRingHom.comp
    (PowerSeries.substAlgHom (familyLocalFrobenius_hasSubst G (v := v) (w := w) R)).toRingHom).comp
    ((PowerSeries.map (LocalCoeffRing.frob s R)).comp (LocalDisc.ringEquiv F H w R).toRingHom)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1), p. 411. On constants `a ∈ V_{w,R}`, the family
local Frobenius `φ_w` acts by `LocalCoeffRing.frob s R`. -/
@[simp]
theorem familyLocalFrobenius_C (a : LocalCoeffRing F H w R) :
    familyLocalFrobenius G s R (PowerSeries.C a) = PowerSeries.C (LocalCoeffRing.frob s R a) := by
  change (LocalDisc.ringEquiv F H w R).symm
    ((PowerSeries.substAlgHom (familyLocalFrobenius_hasSubst G (v := v) (w := w) R))
      (PowerSeries.map (LocalCoeffRing.frob s R) (PowerSeries.C a))) = _
  rw [PowerSeries.map_C, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
  rfl

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1), p. 411. On the parameter `h = PowerSeries.X`, the
family local Frobenius `φ_w` sends `h` to `Φ_v(h)`. -/
@[simp]
theorem familyLocalFrobenius_X :
    familyLocalFrobenius G s R PowerSeries.X =
      LocalDisc.fromBase F H w R (localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries) := by
  change (LocalDisc.ringEquiv F H w R).symm
    ((PowerSeries.substAlgHom (familyLocalFrobenius_hasSubst G (v := v) (w := w) R))
      (PowerSeries.map (LocalCoeffRing.frob s R) PowerSeries.X)) = _
  rw [PowerSeries.map_X, PowerSeries.substAlgHom_X]
  rfl

section DiscFrobHelpers

private theorem powerSeries_map_subst_of_comp_eq {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (f : A →+* A) (k : B →+* B) (h : k.comp i = i.comp f)
    {φ : PowerSeries A} (hφ : PowerSeries.HasSubst φ) (P : PowerSeries A) :
    (PowerSeries.map k (PowerSeries.map i P)).subst (PowerSeries.map i φ) =
      PowerSeries.map i ((PowerSeries.map f P).subst φ) := by
  have hP : PowerSeries.map k (PowerSeries.map i P) =
      PowerSeries.map i (PowerSeries.map f P) := by
    apply PowerSeries.ext
    intro n
    simpa only [PowerSeries.coeff_map, RingHom.comp_apply] using
      RingHom.congr_fun h (PowerSeries.coeff n P)
  rw [hP]
  exact (PowerSeries.map_subst hφ (h := i) (PowerSeries.map f P)).symm

end DiscFrobHelpers

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1)–(IV.2.1.1.2), p. 411. The family local Frobenius
`φ_w : D_{w,R} →+* D_{w,R}` extends `G.localFrobenius s : D_w →+* D_w` along `D_w → D_{w,R}`. -/
theorem familyLocalFrobenius_fromBase :
    (familyLocalFrobenius G s R).comp (LocalDisc.fromBase F H w R) =
      (LocalDisc.fromBase F H w R).comp (G.localFrobenius s) := by
  apply RingHom.ext
  intro P
  have hΦ : PowerSeries.HasSubst (localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries) :=
    .of_constantCoeff_zero' (by
      rw [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff,
        (G.idealHom (primeIdeal v)).zero_constantCoeff, map_zero])
  have hcoeff : (LocalCoeffRing.frob s R).comp (LocalCoeffRing.fromInt F H w R) =
      (LocalCoeffRing.fromInt F H w R).comp s.tauInt.toRingHom :=
    RingHom.ext (LocalCoeffRing.frob_fromInt s R)
  simp only [familyLocalFrobenius, IntegralModel.localFrobenius, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  exact powerSeries_map_subst_of_comp_eq _ _ _ hcoeff hΦ P

/-- Paper: Complete IV.2.1.1, p. 411. The family local Frobenius `φ_w : D_{w,R} →+* D_{w,R}`
fixes every constant from the family ring `R`. -/
theorem familyLocalFrobenius_fromParam (r : R) :
    familyLocalFrobenius G s R (PowerSeries.C (LocalCoeffRing.fromParam F H w R r)) =
      PowerSeries.C (LocalCoeffRing.fromParam F H w R r) := by
  rw [familyLocalFrobenius_C, LocalCoeffRing.frob_fromParam]
end DiscFrob

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1); IV.2.1.2, p. 411. The division series `d_{v,j}`
viewed in `D_{w,R} = V_{w,R}⟦h⟧` (reusing `DivisionSeries.IntegralModel.localDivisionFactor`),
including `j = 0` with `d_{v,0} = h` and `j = 1` with `d_{v,1} = t_v`. -/
@[expose] def familyDivisionFactor {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (j : ℕ) : LocalDisc F H w R :=
  LocalDisc.fromBase F H w R (G.localDivisionFactor v w j)

/-- Paper: Complete IV.2.1.2, p. 411. In `D_{w,R}`, `φ_w` maps `d_{v,0} = h` to `h · t_v`. -/
theorem familyLocalFrobenius_divisionFactor_zero {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    familyLocalFrobenius G s R (familyDivisionFactor G v w R 0) =
      familyDivisionFactor G v w R 0 * familyDivisionFactor G v w R 1 := by
  have hzero : G.localDivisionFactor v w 0 = PowerSeries.X := by
    rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap,
      PowerSeries.map_X]
  have hbase := RingHom.congr_fun (familyLocalFrobenius_fromBase G s R)
    (G.localDivisionFactor v w 0)
  simp only [RingHom.comp_apply] at hbase
  simp only [familyDivisionFactor]
  rw [hbase, G.localFrobenius_divisionFactor_zero s, map_mul, ← hzero]

/-- Paper: Complete IV.2.1.2, p. 411. In `D_{w,R}`, `φ_w` maps `d_{v,j+1}` to `d_{v,j+2}` for
every `j : ℕ` (i.e. `d_{v,j-1} ↦ d_{v,j}` for `j > 1`). -/
theorem familyLocalFrobenius_divisionFactor_succ {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ) :
    familyLocalFrobenius G s R (familyDivisionFactor G v w R (j + 1)) =
      familyDivisionFactor G v w R (j + 2) := by
  simpa only [RingHom.comp_apply, G.localFrobenius_divisionFactor_succ s j, familyDivisionFactor]
    using RingHom.congr_fun (familyLocalFrobenius_fromBase G s R)
      (G.localDivisionFactor v w (j + 1))

end BaseRings

/-! ### Extensions of scalars along the Frobenius legs (`sht:legs`) -/

section Legs

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.3) (`sht:legs`), p. 411. For a `D_{w,R}`-algebra `P`
(specified by `ρ : D_{w,R} →+* P`) and `a ≥ 0`, the leg homomorphism
`ρ ∘ φ_w^a ∘ i_w : S_R →+* P`. The scalar extension `M^{(a)}_{w,P} = P ⊗_{S_R, φ_w^a i_w} M` is
`PullbackModule (legMap G s R ρ a) M`. -/
@[expose] def legMap (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] {P : Type*} [CommRing P] (ρ : LocalDisc F H w R →+* P) (a : ℕ) :
    GlobalDisc F H R →+* P :=
  ρ.comp (((familyLocalFrobenius G s R) ^ a).comp (localFamilyDiscMap F H w R))

end Legs

end Masullo.PartIV.Shtukas
