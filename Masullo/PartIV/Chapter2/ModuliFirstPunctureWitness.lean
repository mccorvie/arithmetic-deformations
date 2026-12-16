module

public import Masullo.PartIV.Chapter2.ModuliExamples
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-! Non-degeneracy of the arithmetic single-puncture deformation in Complete IV.2.2.4. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct Matrix

private theorem constantCoeff_map_forWitness {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map f p) = f (PowerSeries.constantCoeff p) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map]

section
variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

private theorem piEquiv_one' :
    PullbackModule.piEquiv f 1 (PullbackModule.tmul f 1 (1 : Fin 1 → A)) = 1 := by
  ext i
  simp only [PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]

private theorem piEquiv_symm_one' :
    (PullbackModule.piEquiv f 1).symm 1 = PullbackModule.tmul f 1 (1 : Fin 1 → A) :=
  (PullbackModule.piEquiv f 1).symm_apply_eq.mpr (piEquiv_one' f).symm

private theorem lineVector_smul (v : Fin 1 → A) : v = (v 0) • (1 : Fin 1 → A) := by
  ext i
  fin_cases i
  simp

private theorem piEquiv_tmul_one_apply (b : B) :
    PullbackModule.piEquiv f 1 (PullbackModule.tmul f b (1 : Fin 1 → A)) 0 = b := by
  simp only [PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]

end

section
variable {B I : Type*} [CommRing B] {L : I → Type*} [∀ i, CommRing (L i)]
variable (D : ModuliDiagram B I L)

private theorem unitComparison_generator (x : I) :
    D.matrixCompEquiv 1 (fun _ => 1) x (PullbackModule.tmul (D.sMap x) 1 (1 : Fin 1 → B)) =
    PullbackModule.tmul (D.iMap x) 1 (1 : Fin 1 → B) := by
  change ((PullbackModule.piEquiv (D.sMap x) 1).trans
    (((Matrix.GeneralLinearGroup.toLin (1 : GL (Fin 1) (L x))).toLinearEquiv).trans
      (PullbackModule.piEquiv (D.iMap x) 1).symm))
    (PullbackModule.tmul (D.sMap x) 1 (1 : Fin 1 → B)) = _
  simp only [LinearEquiv.trans_apply, piEquiv_one', map_one]
  exact piEquiv_symm_one' (D.iMap x)

private theorem unitDifferential_entry (x : I) (u : Module.End B (Fin 1 → B)) :
    let X := (D.actionToModuli 1).obj ⟨fun _ => 1⟩
    PullbackModule.piEquiv (D.iMap x) 1
      (D.deformationDiff X u x (PullbackModule.tmul (D.iMap x) 1 (1 : Fin 1 → B))) 0 =
      D.iMap x (u 1 0) - D.sMap x (u 1 0) := by
  let a := D.iMap x
  let b := D.sMap x
  let e := D.matrixCompEquiv 1 (fun _ => 1) x
  let p := PullbackModule.tmul a 1 (1 : Fin 1 → B)
  let q := PullbackModule.tmul b 1 (1 : Fin 1 → B)
  have h : e q = p := unitComparison_generator D x
  have hs : e.symm p = q := e.symm_apply_eq.mpr h.symm
  have hi (f : B →+* L x) :
      PullbackModule.map f u (PullbackModule.tmul f 1 (1 : Fin 1 → B)) =
        f (u 1 0) • PullbackModule.tmul f 1 (1 : Fin 1 → B) := by
    rw [PullbackModule.map_tmul]
    conv_lhs => rw [lineVector_smul (u 1)]
    rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, one_mul, mul_one]
  change PullbackModule.piEquiv a 1
    (PullbackModule.map a u p - e (PullbackModule.map b u (e.symm p))) 0 = _
  rw [hs, hi a, hi b, map_smul, h, map_sub, map_smul, map_smul, piEquiv_one']
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, a, b]
end

section
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

private theorem singlePuncture_nonzero_of_unit (x : PunctureIndex F H)
    (h : ∀ a, (fixedShtukaDiagram G R).iMap x a - (fixedShtukaDiagram G R).sMap x a ≠ 1) :
    singlePunctureDeformationMap G R x 1 ≠ 0 := by
  classical
  intro hzero
  let D := fixedShtukaDiagram G R
  let X := fixedTrivialLine G R
  let δ := D.deformationDiff X
  let c₁ : ∀ j, Module.End (FixedPuncturedDisc G j.v j.w R (j.level + 1))
      (PullbackModule (D.iMap j) X.obj.carrier) :=
    fun j => if hj : j = x then hj ▸ LinearMap.id else 0
  have hq : (QuotientAddGroup.mk c₁ : D.DeformationH1 X) = 0 := by
    have hc (j : PunctureIndex F H) :
        (if hj : j = x then hj ▸
          ((algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
            (FixedPuncturedDisc G x.v x.w R (x.level + 1)) 1) •
            (LinearMap.id : Module.End _ (PullbackModule (D.iMap x) X.obj.carrier))) else 0) = c₁ j := by
      by_cases hj : j = x
      · subst j; simp [c₁]
      · simp [c₁, hj]
    exact (congrArg (fun v => (QuotientAddGroup.mk v : D.DeformationH1 X)) (funext hc)).symm.trans
      hzero
  obtain ⟨u, hu⟩ : c₁ ∈ δ.range := (QuotientAddGroup.eq_zero_iff c₁).mp hq
  have entry (j : PunctureIndex F H) :=
    congrArg (fun v => PullbackModule.piEquiv (D.iMap j) 1
      (v j (PullbackModule.tmul (D.iMap j) 1 (1 : Fin 1 → FixedGlobalDisc F H R))) 0) hu
  let a := u (1 : Fin 1 → FixedGlobalDisc F H R) 0
  have ex := (unitDifferential_entry D x u).symm.trans (entry x)
  have ex' : D.iMap x a - D.sMap x a =
      PullbackModule.piEquiv (D.iMap x) 1 (PullbackModule.tmul (D.iMap x) 1
        (1 : Fin 1 → FixedGlobalDisc F H R)) 0 := by
    have hx : c₁ x = LinearMap.id := by unfold c₁; rw [dite_eq_left rfl]
    rw [hx, LinearMap.id_apply] at ex
    exact ex
  exact h a (ex'.trans (piEquiv_tmul_one_apply (D.iMap x) 1))

end

section
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 ℚ)}

private def puncturedFromBase (hw : v.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    PuncturedDivisionDisc G v v (𝓞 ℚ) j ≃+* FixedPuncturedDisc G v v ℚ j :=
  IsLocalization.ringEquivOfRingEquiv _ _
    (RingEquiv.ofBijective _ (fixedDivisionDisc_field_bijective G hw j).1)
    (by
      change (Submonoid.powers (divisionFactorDisc G v v (𝓞 ℚ) j)).map _ =
        Submonoid.powers (fixedDivisionFactor G v v ℚ j)
      rw [Submonoid.map_powers]
      rfl)

private theorem puncturedFromBase_apply (hw : v.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (d : DivisionDisc G v v (𝓞 ℚ) j) :
    puncturedFromBase G hw j (algebraMap _ _ d) =
      algebraMap (FixedDivisionDisc G v v ℚ j) _ (FixedDivisionDisc.fromBase G v v ℚ j d) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ d

private theorem fixedGlobalToDivisionDisc_base (j : ℕ) (p : PowerSeries (𝓞 ℚ)) :
    fixedGlobalToDivisionDisc G v v ℚ j (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) =
      FixedDivisionDisc.fromBase G v v ℚ j
        (globalToDivisionDisc G v v (𝓞 ℚ) j (GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p)) := by
  apply (FixedDivisionDisc.isRingTowerLimit G v v ℚ j).ext
  intro m
  rw [π_fixedGlobalToDivisionDisc_tmul, FixedDivisionDisc.π_fromBase]

private theorem eq_base_tensor (z : PowerSeries (𝓞 ℚ) ⊗[𝓞 ℚ] ℚ) :
    ∃ a : 𝓞 ℚ, a ≠ 0 ∧ ∃ p : PowerSeries (𝓞 ℚ), a • z = p ⊗ₜ[𝓞 ℚ] (1 : ℚ) := by
  refine TensorProduct.inductionOn (motive := fun t => ∃ a : 𝓞 ℚ, a ≠ 0 ∧
    ∃ p : PowerSeries (𝓞 ℚ), a • t = p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) z ?_ ?_
  · intro p r
    obtain ⟨⟨b, a⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 ℚ)) r
    change r * algebraMap (𝓞 ℚ) ℚ a = algebraMap (𝓞 ℚ) ℚ b at h
    refine ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp a.property, b • p, ?_⟩
    calc
      (a : 𝓞 ℚ) • (p ⊗ₜ[𝓞 ℚ] r) = p ⊗ₜ[𝓞 ℚ] (a • r) := (TensorProduct.tmul_smul _ _ _).symm
      _ = p ⊗ₜ[𝓞 ℚ] (b • (1 : ℚ)) := congrArg (fun t : ℚ => p ⊗ₜ[𝓞 ℚ] t) (by
        change algebraMap (𝓞 ℚ) ℚ a * r = algebraMap (𝓞 ℚ) ℚ b * 1
        rw [mul_comm, h, mul_one])
      _ = (b • p) ⊗ₜ[𝓞 ℚ] (1 : ℚ) := by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · intro z w hz hw
    obtain ⟨a, ha, p, hp⟩ := hz
    obtain ⟨b, hb, q, hq⟩ := hw
    refine ⟨a * b, mul_ne_zero ha hb, b • p + a • q, ?_⟩
    rw [smul_add, mul_comm a b, mul_smul, hp, mul_comm b a, mul_smul, hq,
      TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']

end

section
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 ℚ)}

private def baseLocalCoefficients : LocalCoeffRing ℚ ℚ v (𝓞 ℚ) ≃+* v.adicCompletionIntegers ℚ :=
  (RingEquiv.ofBijective _ (LocalCoeffRing.fromInt_bijective ℚ ℚ v)).symm

private def baseConstantCoeff : LocalDisc ℚ ℚ v (𝓞 ℚ) →+* v.adicCompletion ℚ :=
  (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).comp
    ((baseLocalCoefficients (v := v)).toRingHom.comp PowerSeries.constantCoeff)

private theorem baseConstantCoeff_fromBase (p : PowerSeries (v.adicCompletionIntegers ℚ)) :
    baseConstantCoeff (LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) p) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) p.constantCoeff := by
  change algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
    (baseLocalCoefficients ((PowerSeries.map (LocalCoeffRing.fromInt ℚ ℚ v (𝓞 ℚ)) p).constantCoeff)) = _
  rw [constantCoeff_map_forWitness]
  exact congrArg _ ((RingEquiv.ofBijective _ (LocalCoeffRing.fromInt_bijective ℚ ℚ v)).symm_apply_apply _)

private def adicConstantCoeff (s : LocalGround g v v) :
    AdicLocalRing G v v (𝓞 ℚ) →+* v.adicCompletion ℚ :=
  IsLocalization.Away.lift (familyDivisionFactor G v v (𝓞 ℚ) 1)
    (g := baseConstantCoeff) (by
      rw [familyDivisionFactor, baseConstantCoeff_fromBase, isUnit_iff_ne_zero]
      intro hz
      have hspan := G.localDivisionFactor_one_constantCoeff_span s
        (canonicalLocalUniformizer v) (canonicalLocalUniformizer_irreducible v)
      rw [localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)] at hspan
      have hc : (G.localDivisionFactor v v 1).constantCoeff = 0 := by
        exact Subtype.ext hz
      rw [hc, Ideal.span_singleton_zero] at hspan
      exact (IsDiscreteValuationRing.not_a_field (v.adicCompletionIntegers ℚ)) hspan.symm)

private theorem adicConstantCoeff_algebraMap (s : LocalGround g v v)
    (p : LocalDisc ℚ ℚ v (𝓞 ℚ)) :
    adicConstantCoeff G s (algebraMap _ _ p) = baseConstantCoeff p :=
  IsLocalization.Away.lift_eq _ _ p

private theorem localFamily_fromBase (p : PowerSeries (𝓞 ℚ)) :
    localFamilyDiscMap ℚ ℚ v (𝓞 ℚ) (GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p) =
      LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) (localDiscMap v p) := by
  change PowerSeries.map (LocalCoeffRing.fromBaseTensor ℚ ℚ v (𝓞 ℚ))
      (PowerSeries.map Algebra.TensorProduct.includeLeftRingHom p) =
    PowerSeries.map (LocalCoeffRing.fromInt ℚ ℚ v (𝓞 ℚ))
      (PowerSeries.map (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)) p)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, ← PowerSeries.map_comp]
  congr 2
  apply RingHom.ext
  intro a
  apply (LocalCoeffRing.isRingTowerLimit ℚ ℚ v (𝓞 ℚ)).ext
  intro m
  change LocalCoeffRing.π ℚ ℚ v (𝓞 ℚ) m
      (LocalCoeffRing.fromBaseTensor ℚ ℚ v (𝓞 ℚ) (a ⊗ₜ[𝓞 ℚ] (1 : 𝓞 ℚ))) =
    LocalCoeffRing.π ℚ ℚ v (𝓞 ℚ) m
      (LocalCoeffRing.fromInt ℚ ℚ v (𝓞 ℚ) (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a))
  rw [LocalCoeffRing.π_fromBaseTensor, LocalCoeffRing.π_fromInt]

end

section
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 ℚ)}

private theorem tauInt_fixesGlobalInteger (s : LocalGround g v v) (a : 𝓞 ℚ) :
    s.tauInt (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a) =
      algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a := by
  have h := (s.intMap_extends a).trans
    (congrArg (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)) (Algebra.algebraMap_self_apply a))
  exact (congrArg s.tauInt h.symm).trans ((s.tauInt_intMap _).trans h)

private theorem baseFrobenius_const (s : LocalGround g v v) (p : PowerSeries (𝓞 ℚ)) :
    PowerSeries.constantCoeff (G.localFrobenius s (localDiscMap v p)) =
      algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) p.constantCoeff := by
  have ha : (localDiscMap v (G.idealHom (primeIdeal v)).toPowerSeries).constantCoeff = 0 := by
    rw [localDiscMap, constantCoeff_map_forWitness,
      (G.idealHom (primeIdeal v)).zero_constantCoeff, map_zero]
  rw [IntegralModel.localFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  refine (PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha _).trans ?_
  rw [constantCoeff_map_forWitness, localDiscMap, constantCoeff_map_forWitness]
  exact tauInt_fixesGlobalInteger s _

private theorem adicLeg_constantCoeff (s : LocalGround g v v) (p : PowerSeries (𝓞 ℚ)) :
    let ρ := algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))
    let b := GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p
    adicConstantCoeff G s (legMap G s (𝓞 ℚ) ρ 0 b) =
        algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
          (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) p.constantCoeff) ∧
      adicConstantCoeff G s (legMap G s (𝓞 ℚ) ρ 1 b) =
        algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
          (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) p.constantCoeff) := by
  dsimp only
  simp only [legMap, RingHom.comp_apply, pow_zero, pow_one,
    adicConstantCoeff_algebraMap, localFamily_fromBase]
  change baseConstantCoeff (LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) (localDiscMap v p)) = _ ∧ _
  have h := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 ℚ)) (localDiscMap v p)
  change familyLocalFrobenius G s (𝓞 ℚ) (LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) (localDiscMap v p)) =
    LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) (G.localFrobenius s (localDiscMap v p)) at h
  rw [h, baseConstantCoeff_fromBase, baseConstantCoeff_fromBase, baseFrobenius_const,
    localDiscMap, constantCoeff_map_forWitness]
  exact ⟨rfl, rfl⟩

private theorem fixedLeg_first_fromBase (hw : v.asIdeal.LiesOver v.asIdeal) (p : PowerSeries (𝓞 ℚ)) :
    let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
    let s := canonicalLocalGround g hw
    let ρ := algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))
    let b := GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p
    let k := puncturedFromBase G hw 1
    (fixedShtukaDiagram G ℚ).iMap x (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) =
      k (adicToPuncturedDisc G (𝓞 ℚ) hw 0 (legMap G s (𝓞 ℚ) ρ 0 b)) ∧
    (fixedShtukaDiagram G ℚ).sMap x (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) =
      k (adicToPuncturedDisc G (𝓞 ℚ) hw 0 (legMap G s (𝓞 ℚ) ρ 1 b)) := by
  dsimp only
  constructor
  · change algebraMap (FixedDivisionDisc G v v ℚ 1) _
      (fixedGlobalToDivisionDisc G v v ℚ 1 (p ⊗ₜ[𝓞 ℚ] (1 : ℚ))) = _
    rw [fixedGlobalToDivisionDisc_base]
    refine (puncturedFromBase_apply G hw 1 _).symm.trans ?_
    exact congrArg (puncturedFromBase G hw 1)
      ((RingHom.congr_fun
        (adicToPuncturedDisc_comp_legMap_zero G (𝓞 ℚ) (canonicalLocalGround g hw) 0)
        (GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p)).symm)
  · change fixedPuncturedDiscFrob G v v ℚ (canonicalLocalGround g hw) 0
      (algebraMap (FixedDivisionDisc G v v ℚ 0) _
        (fixedGlobalToDivisionDisc G v v ℚ 0 (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)))) = _
    rw [fixedPuncturedDiscFrob_algebraMap, fixedGlobalToDivisionDisc_base,
      (fixedDivisionDiscFrob_characterize G v v ℚ (canonicalLocalGround g hw) 0 _ 1).1]
    refine (puncturedFromBase_apply G hw 1 _).symm.trans ?_
    apply congrArg (puncturedFromBase G hw 1)
    refine Eq.trans ?_ (RingHom.congr_fun
      (adicToPuncturedDisc_comp_legMap_one G (𝓞 ℚ) (canonicalLocalGround g hw) 0)
      (GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) p))
    exact (RingHom.congr_fun
      (puncturedDiscFrob_comp_algebraMap G (𝓞 ℚ) (canonicalLocalGround g hw) 0) _).symm

end

section
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 ℚ)}

private theorem adicLeg_baseScalar (s : LocalGround g v v) (a : 𝓞 ℚ) :
    let ρ := algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))
    let b := GlobalDisc.fromBase ℚ ℚ (𝓞 ℚ) (PowerSeries.C a)
    legMap G s (𝓞 ℚ) ρ 0 b = legMap G s (𝓞 ℚ) ρ 1 b := by
  dsimp only
  simp only [legMap, RingHom.comp_apply, pow_zero, pow_one, localFamily_fromBase]
  have h := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 ℚ))
    (localDiscMap v (PowerSeries.C a))
  change familyLocalFrobenius G s (𝓞 ℚ) (LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ)
    (localDiscMap v (PowerSeries.C a))) = LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ)
      (G.localFrobenius s (localDiscMap v (PowerSeries.C a))) at h
  change algebraMap (LocalDisc ℚ ℚ v (𝓞 ℚ)) (AdicLocalRing G v v (𝓞 ℚ))
    (LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ) (localDiscMap v (PowerSeries.C a))) = _
  rw [h, localDiscMap, PowerSeries.map_C, G.localFrobenius_C, tauInt_fixesGlobalInteger]

private theorem fixedLeg_no_unitDifference (hw : v.asIdeal.LiesOver v.asIdeal)
    (z : FixedGlobalDisc ℚ ℚ ℚ) :
    let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
    (fixedShtukaDiagram G ℚ).iMap x z - (fixedShtukaDiagram G ℚ).sMap x z ≠ 1 := by
  dsimp only
  intro hz
  obtain ⟨a, ha, p, hp⟩ := eq_base_tensor z
  let x : PunctureIndex ℚ ℚ := ⟨v, v, hw, 0⟩
  let i := (fixedShtukaDiagram G ℚ).iMap x
  let s := (fixedShtukaDiagram G ℚ).sMap x
  let a₀ : FixedGlobalDisc ℚ ℚ ℚ := PowerSeries.C a ⊗ₜ[𝓞 ℚ] (1 : ℚ)
  have hx0 : a₀ * z = (p ⊗ₜ[𝓞 ℚ] (1 : ℚ) : FixedGlobalDisc ℚ ℚ ℚ) := by
    let z' : PowerSeries (𝓞 ℚ) ⊗[𝓞 ℚ] ℚ := z
    change algebraMap (𝓞 ℚ) (PowerSeries (𝓞 ℚ) ⊗[𝓞 ℚ] ℚ) a * z' =
      p ⊗ₜ[𝓞 ℚ] (1 : ℚ)
    rw [← Algebra.smul_def]
    exact hp
  have hlegs := fixedLeg_first_fromBase G hw (PowerSeries.C a)
  have hlegs' := fixedLeg_first_fromBase G hw p
  dsimp only at hlegs hlegs'
  have hsc : i a₀ = s a₀ :=
    hlegs.1.trans ((congrArg (fun r => puncturedFromBase G hw 1
      (adicToPuncturedDisc G (𝓞 ℚ) hw 0 r))
      (adicLeg_baseScalar G (canonicalLocalGround g hw) a)).trans hlegs.2.symm)
  have ha₀ : i (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) - s (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) = i a₀ := by
    rw [← hx0, map_mul, map_mul, ← hsc, ← mul_sub]
    change i a₀ * ((fixedShtukaDiagram G ℚ).iMap x z - (fixedShtukaDiagram G ℚ).sMap x z) = _
    rw [hz, mul_one]
  change (fixedShtukaDiagram G ℚ).iMap x (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) -
    (fixedShtukaDiagram G ℚ).sMap x (p ⊗ₜ[𝓞 ℚ] (1 : ℚ)) =
      (fixedShtukaDiagram G ℚ).iMap x (PowerSeries.C a ⊗ₜ[𝓞 ℚ] (1 : ℚ)) at ha₀
  rw [hlegs'.1, hlegs'.2, hlegs.1, ← map_sub, ← map_sub] at ha₀
  have hab := adicToPuncturedDisc_injective_base G hw ((puncturedFromBase G hw 1).injective ha₀)
  have he := congrArg (adicConstantCoeff G (canonicalLocalGround g hw)) hab
  have hpEv := adicLeg_constantCoeff G (canonicalLocalGround g hw) p
  have haEv := adicLeg_constantCoeff G (canonicalLocalGround g hw) (PowerSeries.C a)
  dsimp only at hpEv haEv
  rw [map_sub, hpEv.1, hpEv.2, sub_self, haEv.1, PowerSeries.constantCoeff_C] at he
  apply ha
  apply RingOfIntegers.coe_injective
  apply WithVal.toVal_injective (v.valuation ℚ)
  rw [map_zero, WithVal.toVal_zero]
  apply UniformSpace.Completion.coe_injective
  rw [UniformSpace.Completion.coe_zero]
  change 0 = ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a :
    v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) at he
  rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply] at he
  exact congrArg HeightOneSpectrum.adicCompletion.toCompletion he.symm


/-- Paper: Complete IV.2.2.4, pp. 415–416. Over the rational ground, the unit
perturbation at the first division puncture is nonzero in the deformation cokernel.
Clearing the rational parameter denominator reduces to the injective first adic
restriction. The two adic legs have the same constant coefficient, so their
difference cannot equal the cleared nonzero scalar. -/
theorem firstPuncture_nonzero (hw : v.asIdeal.LiesOver v.asIdeal) :
    singlePunctureDeformationMap G ℚ ⟨v, v, hw, 0⟩ 1 ≠ 0 :=
  singlePuncture_nonzero_of_unit G ℚ _ (fixedLeg_no_unitDifference G hw)

end

end Masullo.PartIV.Shtukas
