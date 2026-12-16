module

public import Masullo.PartIV.Chapter2.FirstOrderDeformations
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Masullo.PartIV.Chapter2.SubobjectCancellation
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.BaseChange

/-! Complete IV.2.2, pp. 414–416. The unit and division-divisor examples
and the linear obstruction from single-puncture deformations of the fixed-disc line. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped DualNumber TensorProduct

/-! ### Example IV.2.2.2.1 (`sht:unit`): the unit and the division divisor (p. 414) -/

section UnitAndDivisionDivisor

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Scalar elements `a ∈ A = 𝓞 F` have identical images under the two legs of the adic diagram
over `R = A`. -/
theorem adicDiagram_legs_eq_algebraMap (G : IntegralModel c) (x : PlaceIndex F H) (a : 𝓞 F) :
    (adicShtukaDiagram G (𝓞 F)).sMap x (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a) =
      (adicShtukaDiagram G (𝓞 F)).iMap x (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a) := by
  have hbase : localFamilyDiscMap F H x.w (𝓞 F)
      (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a) =
        PowerSeries.C (LocalCoeffRing.fromParam F H x.w (𝓞 F) a) := by
    change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H x.w (𝓞 F))
      (algebraMap (𝓞 F) (PowerSeries ((𝓞 H) ⊗[𝓞 F] (𝓞 F))) a) = _
    rw [PowerSeries.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply', Algebra.algebraMap_self_apply,
      PowerSeries.map_C, LocalCoeffRing.fromBaseTensor_tmul, map_one, map_one, one_mul]
  simp only [adicShtukaDiagram, legMap, RingHom.comp_apply, pow_one, pow_zero,
    hbase, familyLocalFrobenius_fromParam]
  rfl

private theorem scalar_comm_abstract {R S : Type*} [CommRing R] [CommRing S]
    (sMap iMap : R →+* S) (u : Rˣ) (heq : sMap (u : R) = iMap (u : R)) :
    let comp : PullbackModule sMap (Fin 1 → R) ≃ₗ[S] PullbackModule iMap (Fin 1 → R) :=
      (PullbackModule.piEquiv sMap 1).trans (PullbackModule.piEquiv iMap 1).symm
    let act : (Fin 1 → R) ≃ₗ[R] (Fin 1 → R) := LinearEquiv.smulOfUnit u
    comp.toLinearMap.comp (PullbackModule.map sMap act.toLinearMap) =
      (PullbackModule.map iMap act.toLinearMap).comp comp.toLinearMap := by
  intro comp act
  apply PullbackModule.semilinear_ext
  intro m
  change comp (PullbackModule.map sMap act.toLinearMap (PullbackModule.tmul sMap 1 m)) =
    PullbackModule.map iMap act.toLinearMap (comp (PullbackModule.tmul sMap 1 m))
  rw [PullbackModule.map_tmul]
  have hsm : ∀ w : Fin 1 → R, act.toLinearMap w = (u : R) • w := fun _ => rfl
  rw [hsm m, PullbackModule.tmul_smul, one_mul, ← mul_one (sMap (u : R)),
    ← PullbackModule.smul_tmul, map_smul, heq]
  apply (PullbackModule.piEquiv iMap 1).injective
  simp only [comp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul]
  have hvec : PullbackModule.piEquiv sMap 1 (PullbackModule.tmul sMap 1 m) =
      Pi.single (0 : Fin 1) (sMap (m 0)) := by
    ext j; fin_cases j; simp [PullbackModule.piEquiv_tmul]
  rw [hvec, PullbackModule.piEquiv_symm_single, PullbackModule.map_tmul, hsm,
    PullbackModule.tmul_smul]
  ext j; fin_cases j
  simp [PullbackModule.piEquiv_tmul, mul_comm]

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. Scalar action of `A^\times`
on the unit adic shtuka (`M = S`, `C_w = 1`) over `R = A`. -/
def unitAutAdicHom (G : IntegralModel c) :
    (𝓞 F)ˣ →* Aut (trivialAdicShtuka G (𝓞 F) 1) where
  toFun u :=
    let e (v : (𝓞 F)ˣ) : trivialAdicShtuka G (𝓞 F) 1 ⟶ trivialAdicShtuka G (𝓞 F) 1 :=
      { toLinearEquiv := LinearEquiv.smulOfUnit (M := Fin 1 → GlobalDisc F H (𝓞 F))
          (Units.map (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F))).toMonoidHom v)
        comm := fun v₀ w₀ hw₀ =>
          scalar_comm_abstract
            (legMap G (canonicalLocalGround g hw₀) (𝓞 F)
              (algebraMap (LocalDisc F H w₀ (𝓞 F)) (AdicLocalRing G v₀ w₀ (𝓞 F))) 1)
            (legMap G (canonicalLocalGround g hw₀) (𝓞 F)
              (algebraMap (LocalDisc F H w₀ (𝓞 F)) (AdicLocalRing G v₀ w₀ (𝓞 F))) 0)
            (Units.map (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F))).toMonoidHom v)
            (adicDiagram_legs_eq_algebraMap G ⟨v₀, w₀, hw₀⟩ (v : 𝓞 F)) }
    Aut.of
      { hom := e u
        inv := e u⁻¹
        hom_inv_id := by
          apply AdicShtukaEquiv.ext
          apply LinearEquiv.ext
          intro m; funext i
          change (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) *
              ((algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u : 𝓞 F)) * m i) = m i
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        inv_hom_id := by
          apply AdicShtukaEquiv.ext
          apply LinearEquiv.ext
          intro m; funext i
          change (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u : 𝓞 F)) *
              ((algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) * m i) = m i
          rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }
  map_one' := by
    apply congrArg Aut.of
    apply Iso.ext
    apply AdicShtukaEquiv.ext
    apply LinearEquiv.ext
    intro m; funext i
    change (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (1 : 𝓞 F)) * m i = m i
    rw [map_one, one_mul]
  map_mul' u₁ u₂ := by
    apply congrArg Aut.of
    apply Iso.ext
    apply AdicShtukaEquiv.ext
    apply LinearEquiv.ext
    intro m; funext i
    change (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) ((u₁ * u₂ : (𝓞 F)ˣ) : 𝓞 F)) * m i =
      (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u₁ : 𝓞 F)) *
        ((algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u₂ : 𝓞 F)) * m i)
    rw [Units.val_mul, map_mul, mul_assoc]

/-- Characterizing equation for `unitAutAdicHom`: `u ∈ A^\times` acts by scalar multiplication. -/
theorem unitAutAdicHom_apply (G : IntegralModel c) (u : (𝓞 F)ˣ)
    (m : (trivialAdicShtuka G (𝓞 F) 1).carrier) :
    (unitAutAdicHom G u).asIso.hom.toLinearEquiv m =
      (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u : 𝓞 F)) • m := by
  rfl

section

open UniqueFactorizationMonoid
open scoped ENat

open PowerSeries in
private theorem fixed_series_is_constant {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (φ : PowerSeries V →+* PowerSeries V) (τ : V ≃+* V)
    (t : PowerSeries V) (ht : Irreducible t.constantCoeff)
    (hφC : ∀ a, φ (C a) = C (τ a)) (hφX : φ X = X * t)
    (p : PowerSeries V) (hp : φ p = p) : p = C p.constantCoeff := by
  have hconst (q : PowerSeries V) : (φ q).constantCoeff = τ q.constantCoeff := by
    obtain ⟨b, hb⟩ : X ∣ q - C q.constantCoeff := by
      rw [X_dvd_iff, map_sub, constantCoeff_C, sub_self]
    have h := congrArg (fun z => constantCoeff (φ z)) hb
    simp only [map_sub, map_mul, hφC, hφX, constantCoeff_C, constantCoeff_X, zero_mul,
      sub_eq_zero] at h
    exact h
  let q := p - C p.constantCoeff
  have hq : φ q = q := by
    have hc : τ p.constantCoeff = p.constantCoeff := (hconst p).symm.trans
      (congrArg constantCoeff hp)
    dsimp only [q]
    rw [map_sub, hp, hφC, hc]
  have hpow : ∀ n : ℕ, (X : PowerSeries V) ^ (n + 1) ∣ q := by
    intro n
    induction n with
    | zero =>
      dsimp only [q]
      rw [pow_one, X_dvd_iff, map_sub, constantCoeff_C, sub_self]
    | succ n ih =>
      have hzlt := X_pow_dvd_iff.mp ih
      obtain ⟨a, ha⟩ := ih
      have he : q = X ^ (n + 1) * (t ^ (n + 1) * φ a) := by
        calc
          q = φ q := hq.symm
          _ = X ^ (n + 1) * (t ^ (n + 1) * φ a) := by
            rw [ha, map_mul, map_pow, hφX, mul_pow, mul_assoc]
      rw [X_pow_dvd_iff]
      intro d hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
      · exact hzlt _ hlt
      · have hak : a.constantCoeff = t.constantCoeff ^ (n + 1) * τ a.constantCoeff := by
          have h := congrArg (coeff (n + 1)) (ha.symm.trans he)
          simpa only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
            coeff_zero_eq_constantCoeff, map_mul, map_pow, hconst] using h
        have hzero : a.constantCoeff = 0 := by
          by_contra hne
          obtain ⟨m, u, hu⟩ :=
            IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne ht
          have hval := congrArg (IsDiscreteValuationRing.addVal V) hak
          have hτ : τ a.constantCoeff = ↑(Units.map τ.toMonoidHom u) *
              τ t.constantCoeff ^ m := by
            rw [hu, map_mul, map_pow, Units.coe_map]
            rfl
          have hτval : IsDiscreteValuationRing.addVal V (τ a.constantCoeff) = (m : ℕ∞) :=
            hτ ▸ IsDiscreteValuationRing.addVal_def' _ (ht.map τ.toMulEquiv) m
          have haval : IsDiscreteValuationRing.addVal V a.constantCoeff = (m : ℕ∞) :=
            hu ▸ IsDiscreteValuationRing.addVal_def' _ ht m
          rw [IsDiscreteValuationRing.addVal_mul, ht.addVal_pow, hτval, haval,
            ← Nat.cast_add] at hval
          have hnm := ENat.natCast_inj.mp hval
          omega
        rw [ha, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          coeff_zero_eq_constantCoeff, hzero]
  have hz : q = 0 := PowerSeries.ext fun n => by
    simpa only [map_zero] using (X_pow_dvd_iff.mp (hpow n)) n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp hz

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

private theorem firstFactor_constantCoeff_irreducible (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) :
    Irreducible (G.localDivisionFactor v w 1).constantCoeff := by
  have hϖ := canonicalLocalUniformizer_irreducible v
  exact (Ideal.span_singleton_eq_span_singleton.mp
    (G.localDivisionFactor_one_constantCoeff_span s _ hϖ)).irreducible_iff.mpr
      (localUniformizer_irreducible s _ hϖ)

private theorem localFamily_fromBase (w : HeightOneSpectrum (𝓞 H)) (p : PowerSeries (𝓞 H)) :
    localFamilyDiscMap F H w (𝓞 F) (GlobalDisc.fromBase F H (𝓞 F) p) =
      LocalDisc.fromBase F H w (𝓞 F) (localDiscMap w p) := by
  change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w (𝓞 F))
      (PowerSeries.map Algebra.TensorProduct.includeLeftRingHom p) =
    PowerSeries.map (LocalCoeffRing.fromInt F H w (𝓞 F))
      (PowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) p)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, ← PowerSeries.map_comp]
  congr 2
  ext a : 1
  exact (LocalCoeffRing.fromBaseTensor_tmul F H w (𝓞 F) a 1).trans (by
    rw [map_one, mul_one]
    rfl)

private theorem base_legs_equal_iff (G : IntegralModel c) (x : PlaceIndex F H)
    (p : PowerSeries (𝓞 H)) :
    (adicShtukaDiagram G (𝓞 F)).sMap x (GlobalDisc.fromBase F H (𝓞 F) p) =
      (adicShtukaDiagram G (𝓞 F)).iMap x (GlobalDisc.fromBase F H (𝓞 F) p) ↔
    G.globalFrobenius x.v p = p := by
  let s := canonicalLocalGround g x.liesOver
  let a := algebraMap (LocalDisc F H x.w (𝓞 F)) (AdicLocalRing G x.v x.w (𝓞 F))
  have hl := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 F)) (localDiscMap x.w p)
  have hg := RingHom.congr_fun (G.localDiscMap_comp_globalFrobenius s) p
  simp only [RingHom.comp_apply] at hl hg
  simp only [adicShtukaDiagram, legMap, pow_one, pow_zero, RingHom.one_def, RingHom.id_apply,
    RingHom.comp_apply, localFamily_fromBase]
  rw [show familyLocalFrobenius G (canonicalLocalGround g x.liesOver) (𝓞 F)
    (LocalDisc.fromBase F H x.w (𝓞 F) (localDiscMap x.w p)) = _ from hl, ← hg]
  let e := RingEquiv.ofBijective (LocalDisc.fromBase F H x.w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H x.w).injective,
      PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H x.w).surjective⟩
  have ht : G.localDivisionFactor x.v x.w 1 ≠ 0 := fun h =>
    (firstFactor_constantCoeff_irreducible G s).ne_zero (by rw [h, map_zero])
  have ha : Function.Injective a := by
    have : IsDomain (LocalDisc F H x.w (𝓞 F)) := e.symm.injective.isDomain e.symm
    apply IsLocalization.injective (M := Submonoid.powers (familyDivisionFactor G x.v x.w (𝓞 F) 1))
    apply Submonoid.powers_le.mpr
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    exact (map_zero e) ▸ e.injective.ne ht
  have hi : Function.Injective (localDiscMap x.w) :=
    PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact (ha.comp (e.injective.comp hi)).eq_iff

private theorem exists_place_above (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPV⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPV⟩

private theorem global_fixed_is_constant (G : IntegralModel c) (x : PlaceIndex F H)
    (p : PowerSeries (𝓞 H)) (hp : G.globalFrobenius x.v p = p) : p = PowerSeries.C p.constantCoeff := by
  let s := canonicalLocalGround g x.liesOver
  have h := RingHom.congr_fun (G.localDiscMap_comp_globalFrobenius s) p
  rw [RingHom.comp_apply, RingHom.comp_apply, hp] at h
  have hX : G.localFrobenius s PowerSeries.X = PowerSeries.X * G.localDivisionFactor x.v x.w 1 := by
    rw [← G.localFrobenius_divisionFactor_zero s, IntegralModel.localDivisionFactor,
      IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
  have hc := fixed_series_is_constant (G.localFrobenius s) s.tauInt
    (G.localDivisionFactor x.v x.w 1) (firstFactor_constantCoeff_irreducible G s)
    (G.localFrobenius_C s) hX _ h.symm
  apply PowerSeries.map_injective (algebraMap (𝓞 H) (x.w.adicCompletionIntegers H))
    (FaithfulSMul.algebraMap_injective _ _)
  rw [PowerSeries.map_C, ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map]
  simpa only [localDiscMap, PowerSeries.coeff_zero_eq_constantCoeff] using hc

private theorem fixed_by_primeArtin (a : H)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), g.sigma (primeIdeal v) a = a) :
    ∀ σ : Gal(H/F), σ a = a := by
  intro σ
  obtain ⟨I, rfl⟩ := (g.artin.surjective.comp ClassGroup.mk0_surjective) σ
  change g.sigma I a = a
  classical
  let vs := ((normalizedFactors I.val).attach.map fun p =>
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor p.val p.property)).toList
  have hv : (vs.map primeIdeal).prod = I := by
    apply Subtype.ext
    have hval : (((vs.map primeIdeal).prod : Ideal (𝓞 F))) =
        ((vs : Multiset (HeightOneSpectrum (𝓞 F))).map HeightOneSpectrum.asIdeal).prod := by
      rw [Submonoid.coe_list_prod, List.map_map]
      exact (Multiset.prod_coe _).symm
    rw [hval]
    simp only [vs, Multiset.coe_toList, Multiset.map_map, Function.comp_def,
      HeightOneSpectrum.ofPrime_asIdeal, Multiset.attach_map_val]
    exact associated_iff_eq.mp (prod_normalizedFactors (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
  rw [← hv]
  clear hv
  induction vs with
  | nil => simp only [List.map_nil, List.prod_nil, Ground.sigma, map_one, AlgEquiv.one_apply]
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, Ground.sigma, map_mul, map_mul, AlgEquiv.mul_apply]
    change g.sigma (primeIdeal v) (g.sigma (vs.map primeIdeal).prod a) = a
    rw [ih, h v]

private theorem base_scalar_fromBase (a : 𝓞 F) :
    GlobalDisc.fromBase F H (𝓞 F) (PowerSeries.C (algebraMap (𝓞 F) (𝓞 H) a)) =
      algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a := by
  change PowerSeries.map Algebra.TensorProduct.includeLeftRingHom (PowerSeries.C _) =
    algebraMap (𝓞 F) (PowerSeries ((𝓞 H) ⊗[𝓞 F] (𝓞 F))) a
  rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
  rfl

private theorem base_scalar_injective :
    Function.Injective (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F))) := by
  intro a b hab
  rw [← base_scalar_fromBase, ← base_scalar_fromBase] at hab
  exact (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H)) (PowerSeries.C_injective
    ((GlobalDisc.fromBase_bijective F H).injective hab))

private theorem fixed_adic_range (G : IntegralModel c) (z : GlobalDisc F H (𝓞 F))
    (hz : ∀ x, (adicShtukaDiagram G (𝓞 F)).sMap x z =
      (adicShtukaDiagram G (𝓞 F)).iMap x z) :
    ∃ a : 𝓞 F, algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a = z := by
  let := g.abelian
  obtain ⟨p, rfl⟩ := (GlobalDisc.fromBase_bijective F H).surjective z
  have hfix (v : HeightOneSpectrum (𝓞 F)) : G.globalFrobenius v p = p := by
    obtain ⟨w, hw⟩ := exists_place_above (H := H) v
    exact (base_legs_equal_iff G ⟨v, w, hw⟩ p).mp (hz ⟨v, w, hw⟩)
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩
  obtain ⟨w, hw⟩ := exists_place_above (H := H) v
  have hp := global_fixed_is_constant G ⟨v, w, hw⟩ p (hfix v)
  let b := p.constantCoeff
  have hb (v' : HeightOneSpectrum (𝓞 F)) : g.sigma (primeIdeal v') (b : H) = b := by
    have h := hfix v'
    rw [hp, G.globalFrobenius_C] at h
    exact congrArg (algebraMap (𝓞 H) H) (PowerSeries.C_injective h)
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (fixed_by_primeArtin (g := g) (b : H) hb)
  let aInt : 𝓞 F := ⟨a, (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := H)).mp
    (ha.symm ▸ b.property)⟩
  have haInt : algebraMap (𝓞 F) (𝓞 H) aInt = b := RingOfIntegers.coe_injective ha
  exact ⟨aInt, by rw [← base_scalar_fromBase, haInt, ← hp]⟩

private theorem rankOnePi_smul {R : Type*} [CommRing R]
    (e : (Fin 1 → R) ≃ₗ[R] (Fin 1 → R)) (m : Fin 1 → R) :
    e m = e (fun _ => 1) 0 • m := by
  have hm : m = m 0 • (fun _ => (1 : R) : Fin 1 → R) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact (mul_one (m 0)).symm
  funext i
  have h := congrFun (map_smul e (m 0) (fun _ => 1)) i
  rw [← hm] at h
  rw [Subsingleton.elim i (0 : Fin 1)] at h ⊢
  exact h.trans (mul_comm _ _)

private theorem rankOnePi_legs {R S : Type*} [CommRing R] [CommRing S]
    (s i : R →+* S) (e : (Fin 1 → R) ≃ₗ[R] (Fin 1 → R))
    (h : let comp := (PullbackModule.piEquiv s 1).trans (PullbackModule.piEquiv i 1).symm
         comp.toLinearMap.comp (PullbackModule.map s e.toLinearMap) =
           (PullbackModule.map i e.toLinearMap).comp comp.toLinearMap) :
    s (e (fun _ => 1) 0) = i (e (fun _ => 1) 0) := by
  let comp := (PullbackModule.piEquiv s 1).trans (PullbackModule.piEquiv i 1).symm
  let b : Fin 1 → R := fun _ => 1
  have hb : comp (PullbackModule.tmul s 1 b) = PullbackModule.tmul i 1 b := by
    apply (PullbackModule.piEquiv i 1).injective
    funext j
    simp only [comp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      PullbackModule.piEquiv_tmul, b, map_one]
  have he := LinearMap.congr_fun h (PullbackModule.tmul s 1 b)
  change comp (PullbackModule.map s e.toLinearMap (PullbackModule.tmul s 1 b)) =
    PullbackModule.map i e.toLinearMap (comp (PullbackModule.tmul s 1 b)) at he
  rw [hb, PullbackModule.map_tmul, PullbackModule.map_tmul] at he
  simpa only [comp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    PullbackModule.piEquiv_tmul, one_mul, LinearEquiv.coe_toLinearMap, b] using
    congrArg (fun z => PullbackModule.piEquiv i 1 z 0) he

private theorem adic_aut_scalar (G : IntegralModel c)
    (e : AdicShtukaEquiv (trivialAdicShtuka G (𝓞 F) 1) (trivialAdicShtuka G (𝓞 F) 1)) :
    ∃ a : 𝓞 F, ∀ m, e.toLinearEquiv m = algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a • m := by
  obtain ⟨a, ha⟩ := fixed_adic_range G (e.toLinearEquiv (fun _ => 1) 0) fun x =>
    rankOnePi_legs ((adicShtukaDiagram G (𝓞 F)).sMap x)
      ((adicShtukaDiagram G (𝓞 F)).iMap x) e.toLinearEquiv (e.comm x.v x.w x.liesOver)
  exact ⟨a, fun m => (rankOnePi_smul e.toLinearEquiv m).trans
    (congrArg (· • m) ha.symm)⟩

end


/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. For `R = A`, the
automorphism group of the unit adic shtuka (`M = S`, `C_w = 1`) is `A^\times`. -/
theorem unitAutAdicHom_bijective (G : IntegralModel c) :
    Function.Bijective (unitAutAdicHom G) := by
  constructor
  · intro u v h
    apply Units.ext
    apply base_scalar_injective (F := F) (H := H)
    let m : (trivialAdicShtuka G (𝓞 F) 1).carrier := fun _ => 1
    have hm := congrArg (fun (a : Aut (trivialAdicShtuka G (𝓞 F) 1)) =>
      a.asIso.hom.toLinearEquiv m) h
    rw [unitAutAdicHom_apply, unitAutAdicHom_apply] at hm
    have he := congrFun hm (0 : Fin 1)
    change algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u : 𝓞 F) * 1 =
      algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (v : 𝓞 F) * 1 at he
    simpa only [mul_one] using he
  · intro e
    obtain ⟨a, ha⟩ := adic_aut_scalar G e.asIso.hom
    obtain ⟨b, hb⟩ := adic_aut_scalar G e.asIso.hom.symm
    have hab : a * b = 1 := by
      apply base_scalar_injective (F := F) (H := H)
      rw [map_mul, map_one]
      let m : (trivialAdicShtuka G (𝓞 F) 1).carrier := fun _ => 1
      have h : e.asIso.hom.toLinearEquiv (e.asIso.hom.symm.toLinearEquiv m) = m :=
        e.asIso.hom.toLinearEquiv.apply_symm_apply m
      rw [ha, hb] at h
      have he := congrFun h (0 : Fin 1)
      change algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) a *
        (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) b * 1) = 1 at he
      simpa only [mul_one] using he
    refine ⟨Units.mkOfMulEqOne a b hab, ?_⟩
    apply Aut.ext
    apply Iso.ext
    apply AdicShtukaEquiv.ext
    apply LinearEquiv.ext
    intro m
    rw [unitAutAdicHom_apply, ha]
    rfl


/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. Scalar action of `A^\times`
on the unit punctured shtuka (`M = S`, `C_{w,j} = 1`) over `R = A`, obtained by restricting
`unitAutAdicHom` along `Sht^{ad} → Sht`. -/
def unitAutPuncturedHom (G : IntegralModel c) :
    (𝓞 F)ˣ →* Aut (trivialAdicShtuka G (𝓞 F) 1).toShtuka where
  toFun u :=
    Aut.of
      { hom := (unitAutAdicHom G u).asIso.hom.toShtukaEquiv
        inv := (unitAutAdicHom G u).asIso.inv.toShtukaEquiv
        hom_inv_id := by
          apply ShtukaEquiv.ext
          exact congrArg AdicShtukaEquiv.toLinearEquiv
            (unitAutAdicHom G u).asIso.hom_inv_id
        inv_hom_id := by
          apply ShtukaEquiv.ext
          exact congrArg AdicShtukaEquiv.toLinearEquiv
            (unitAutAdicHom G u).asIso.inv_hom_id }
  map_one' := by
    apply congrArg Aut.of
    apply Iso.ext
    apply ShtukaEquiv.ext
    exact congrArg AdicShtukaEquiv.toLinearEquiv
      (congrArg (fun a : Aut _ => a.asIso.hom) (unitAutAdicHom G).map_one)
  map_mul' u₁ u₂ := by
    apply congrArg Aut.of
    apply Iso.ext
    apply ShtukaEquiv.ext
    exact congrArg AdicShtukaEquiv.toLinearEquiv
      (congrArg (fun a : Aut _ => a.asIso.hom) ((unitAutAdicHom G).map_mul u₁ u₂))

/-- Characterizing equation for `unitAutPuncturedHom`: `u ∈ A^\times` acts by scalar
multiplication. -/
theorem unitAutPuncturedHom_apply (G : IntegralModel c) (u : (𝓞 F)ˣ)
    (m : (trivialAdicShtuka G (𝓞 F) 1).toShtuka.carrier) :
    (unitAutPuncturedHom G u).asIso.hom.toLinearEquiv m =
      (algebraMap (𝓞 F) (GlobalDisc F H (𝓞 F)) (u : 𝓞 F)) • m := by
  rfl

section

private theorem pullback_scalar_end {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (f : A →+* B) (e : Module.End A M)
    (a : A) (he : ∀ m, e m = a • m) :
    PullbackModule.map f e = f a • LinearMap.id := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [PullbackModule.map_tmul, he, PullbackModule.tmul_smul,
    LinearMap.smul_apply, LinearMap.id_apply, PullbackModule.smul_tmul, one_mul, mul_one]

-- Test the commutative square on the preimage of the target basis vector.
private theorem scalar_eq_of_line_comparison {B M N : Type*} [CommRing B]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (a : M ≃ₗ[B] N) (c : N ≃ₗ[B] (Fin 1 → B)) (r s : B)
    (h : a.toLinearMap.comp (r • LinearMap.id) = (s • LinearMap.id).comp a.toLinearMap) :
    r = s := by
  have he := LinearMap.congr_fun h (a.symm (c.symm 1))
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, map_smul, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      congrArg (fun z => c z 0) he

private theorem punctured_unit_legs (G : IntegralModel c)
    (e : ShtukaEquiv (trivialAdicShtuka G (𝓞 F) 1).toShtuka
      (trivialAdicShtuka G (𝓞 F) 1).toShtuka) (x : PlaceIndex F H) :
    let z := e.toLinearEquiv (fun _ => 1) 0
    (adicShtukaDiagram G (𝓞 F)).sMap x z = (adicShtukaDiagram G (𝓞 F)).iMap x z := by
  intro z
  let s := canonicalLocalGround g x.liesOver
  let f := puncturedDiscFrob G (𝓞 F) s 0
  let l := globalToPuncturedDisc G x.v x.w (𝓞 F) 0
  let i := globalToPuncturedDisc G x.v x.w (𝓞 F) 1
  let E := (trivialAdicShtuka G (𝓞 F) 1).toShtuka
  let a := E.edge x.v x.w x.liesOver 0
  have hs : ∀ m, e.toLinearEquiv.toLinearMap m = z • m := rankOnePi_smul e.toLinearEquiv
  have hs' : ∀ m, PullbackModule.map l e.toLinearEquiv.toLinearMap m = l z • m := by
    rw [pullback_scalar_end l _ z hs]
    intro m
    rw [LinearMap.smul_apply, LinearMap.id_apply]
  have hc : a.toLinearMap.comp (PullbackModule.map f (PullbackModule.map l e.toLinearEquiv.toLinearMap)) =
      (PullbackModule.map i e.toLinearEquiv.toLinearMap).comp a.toLinearMap :=
    e.comm x.v x.w x.liesOver 0
  rw [pullback_scalar_end f _ (l z) hs', pullback_scalar_end i _ z hs] at hc
  have heq := scalar_eq_of_line_comparison a (PullbackModule.piEquiv i 1) (f (l z)) (i z) hc
  -- Both sides come from the adic ring, which embeds into the first punctured disc.
  apply adicToPuncturedDisc_injective_base G x.liesOver
  have hₛ := RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_one G (𝓞 F) s 0) z
  have hᵢ := RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_zero G (𝓞 F) s 0) z
  exact hₛ.symm.trans (heq.trans hᵢ.symm)

end

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. For `R = A`, the
automorphism group of the unit punctured shtuka (`M = S`, `C_{w,j} = 1`) is also `A^\times`. -/
theorem unitAutPuncturedHom_bijective (G : IntegralModel c) :
    Function.Bijective (unitAutPuncturedHom G) := by
  constructor
  · intro u v h
    apply (unitAutAdicHom_bijective G).injective
    apply Aut.ext
    apply Iso.ext
    apply AdicShtukaEquiv.ext
    exact congrArg (fun a : Aut (trivialAdicShtuka G (𝓞 F) 1).toShtuka =>
      a.asIso.hom.toLinearEquiv) h
  · intro e
    let z := e.asIso.hom.toLinearEquiv (fun _ => 1) 0
    let E := trivialAdicShtuka G (𝓞 F) 1
    let lifted : E ⟶ E :=
      { toLinearEquiv := e.asIso.hom.toLinearEquiv
        comm := fun v w hw => by
          let a := E.adicComp v w hw
          let x : PlaceIndex F H := ⟨v, w, hw⟩
          let s := (adicShtukaDiagram G (𝓞 F)).sMap x
          let i := (adicShtukaDiagram G (𝓞 F)).iMap x
          let f : Module.End (GlobalDisc F H (𝓞 F)) E.carrier :=
            e.asIso.hom.toLinearEquiv.toLinearMap
          have hf : ∀ m, f m = z • m := rankOnePi_smul e.asIso.hom.toLinearEquiv
          have hleg : s z = i z := punctured_unit_legs G e.asIso.hom x
          change a.toLinearMap.comp (PullbackModule.map s f) =
            (PullbackModule.map i f).comp a.toLinearMap
          rw [pullback_scalar_end s f z hf, pullback_scalar_end i f z hf, hleg]
          apply LinearMap.ext
          intro m
          exact a.map_smul (i z) m }
    obtain ⟨u, hu⟩ := (unitAutAdicHom_bijective G).surjective (Aut.of (asIso lifted))
    refine ⟨u, ?_⟩
    apply Aut.ext
    apply Iso.ext
    apply ShtukaEquiv.ext
    exact congrArg (fun a : Aut E => a.asIso.hom.toLinearEquiv) hu

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. The rank-1 adic shtuka
over `R = A` with `M = S` and prescribed orders `C_w = t_v^{m_w}` (`m_w ∈ ℤ`) at the first
division divisors. -/
@[expose] def divisionDivisorAdicLine (G : IntegralModel c) (m : PlaceIndex F H → ℤ) :
    AdicShtuka G (𝓞 F) 1 where
  carrier := GlobalDisc F H (𝓞 F)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk (𝓞 F)
  adicComp v w hw :=
    let u : (AdicLocalRing G v w (𝓞 F))ˣ :=
      (IsLocalization.Away.algebraMap_isUnit (familyDivisionFactor G v w (𝓞 F) 1)).unit ^
        (m ⟨v, w, hw⟩)
    ((PullbackModule.selfEquiv
        (legMap G (canonicalLocalGround g hw) (𝓞 F)
          (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))) 1)).trans
      (LinearEquiv.smulOfUnit u)).trans
      (PullbackModule.selfEquiv
        (legMap G (canonicalLocalGround g hw) (𝓞 F)
          (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))) 0)).symm

section
variable {A B : Type*} [CommRing A] [CommRing B] {M : Type*} [AddCommGroup M] [Module A M]

-- A generator stays a generator after each successive pullback of the line.
private theorem tensorGenerator (f : A →+* B) (e : M)
    (h : ∀ m, ∃ a : A, m = a • e) (z : PullbackModule f M) :
    ∃ b : B, z = b • PullbackModule.tmul f 1 e := by
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    obtain ⟨a, rfl⟩ := h m
    exact ⟨b * f a, by rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, mul_one]⟩
  | add m n hm hn =>
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, rfl⟩ := hn
    exact ⟨a + b, (add_smul ..).symm⟩

private theorem linearMap_eq_on_generator {N : Type*} [AddCommGroup N] [Module A N]
    (f g : M →ₗ[A] N) {e : M} (h : ∀ m, ∃ a : A, m = a • e)
    (he : f e = g e) : f = g := by
  ext m
  obtain ⟨a, rfl⟩ := h m
  rw [map_smul, map_smul, he]

end

section

private theorem restrict_scalar_line (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (u : (AdicLocalRing G v w (𝓞 F))ˣ) :
    let ρ := algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))
    restrictAdicComparison G (𝓞 F) s (GlobalDisc F H (𝓞 F))
      (((PullbackModule.selfEquiv (legMap G s (𝓞 F) ρ 1)).trans
        (LinearEquiv.smulOfUnit u)).trans
          (PullbackModule.selfEquiv (legMap G s (𝓞 F) ρ 0)).symm) 0 =
      trivialLineEdge G (𝓞 F) s 0
        (Units.map (adicToPuncturedDisc G (𝓞 F) s.liesOver 0).toMonoidHom u) := by
  dsimp only
  apply LinearEquiv.toLinearMap_injective
  refine linearMap_eq_on_generator _ _ (tensorGenerator (puncturedDiscFrob G (𝓞 F) s 0) _
    (tensorGenerator (globalToPuncturedDisc G v w (𝓞 F) 0) (1 : GlobalDisc F H (𝓞 F))
      (fun m => ⟨m, (mul_one m).symm⟩))) ?_
  simp only [LinearEquiv.coe_toLinearMap, restrictAdicComparison_tmul, trivialLineEdge,
    LinearEquiv.trans_apply, PullbackModule.selfEquiv_tmul, PullbackModule.selfEquiv_symm_apply,
    PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, LinearEquiv.smulOfUnit,
    DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_one, mul_one, one_mul]

end

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. At the first
division divisor, the comparison is `d_{v,1}^{m_w}` times a unit of the unpunctured disc. -/
theorem divisionDivisorAdicLine_first_edge {F H : Type*} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (m : PlaceIndex F H → ℤ) (x : PlaceIndex F H) :
    ∃ a : (DivisionDisc G x.v x.w (𝓞 F) 1)ˣ,
      (divisionDivisorAdicLine G m).toShtuka.edge x.v x.w x.liesOver 0 =
        trivialLineEdge G (𝓞 F) (canonicalLocalGround g x.liesOver) 0
          (Units.map (algebraMap (DivisionDisc G x.v x.w (𝓞 F) 1)
              (PuncturedDivisionDisc G x.v x.w (𝓞 F) 1)).toMonoidHom a *
            (IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G x.v x.w (𝓞 F) 1)).unit ^
              (m x)) := by
  let k := adicToPuncturedDisc G (𝓞 F) x.liesOver 0
  let u := (IsLocalization.Away.algebraMap_isUnit (S := AdicLocalRing G x.v x.w (𝓞 F))
    (familyDivisionFactor G x.v x.w (𝓞 F) 1)).unit
  have hu : Units.map k.toMonoidHom u =
      (IsLocalization.Away.algebraMap_isUnit (S := PuncturedDivisionDisc G x.v x.w (𝓞 F) 1)
        (divisionFactorDisc G x.v x.w (𝓞 F) 1)).unit := by
    apply Units.ext
    simp only [k, u, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, ← RingHom.comp_apply, adicToPuncturedDisc_comp_algebraMap]
    rfl
  refine ⟨1, ?_⟩
  simp only [map_one, one_mul, ← hu, ← map_zpow]
  exact restrict_scalar_line G (canonicalLocalGround g x.liesOver) (u ^ m x)

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. The `j`th restriction
(`j > 1`, Lean index `j + 1`) of `divisionDivisorAdicLine G m` has order zero (identifies
lattices). -/
theorem divisionDivisorAdicLine_identifiesLattices_higher (G : IntegralModel c)
    (m : PlaceIndex F H → ℤ) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IdentifiesLattices (divisionDivisorAdicLine G m).toShtuka v w hw (j + 1) :=
  adicShtuka_toShtuka_identifiesLattices (divisionDivisorAdicLine G m) v w hw j

section

private theorem self_equiv_apply {A : Type*} [CommRing A] (e : A ≃ₗ[A] A) (a : A) :
    e a = a * e 1 := by
  simpa only [smul_eq_mul, mul_one] using e.map_smul a 1

private theorem self_equiv_isUnit {A : Type*} [CommRing A] (e : A ≃ₗ[A] A) : IsUnit (e 1) := by
  refine IsUnit.of_mul_eq_one (e.symm 1) ?_
  rw [mul_comm, ← self_equiv_apply, LinearEquiv.apply_symm_apply]

private theorem exponent_eq_of_integral_units {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) {t : A} (ht : ¬ IsUnit t)
    (u : Bˣ) (hu : (u : B) = i t) (a b : Aˣ) (m n : ℤ)
    (he : u ^ m * Units.map i.toMonoidHom a = u ^ n * Units.map i.toMonoidHom b) :
    m = n := by
  have hnat (k : ℕ) (c : Aˣ) (hc : u ^ k = Units.map i.toMonoidHom c) : k = 0 := by
    have h := congrArg Units.val hc
    simp only [Units.val_pow_eq_pow_val, hu, ← map_pow, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h
    have hc' := hi h
    by_contra hk
    exact ht ((isUnit_pow_iff hk).mp (hc'.symm ▸ c.isUnit))
  have hdiff : u ^ (m - n) = Units.map i.toMonoidHom (b / a) := by
    rw [zpow_sub, map_div, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    exact he.trans (mul_comm _ _)
  apply sub_eq_zero.mp
  generalize m - n = k at hdiff ⊢
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hdiff
    exact congrArg Int.ofNat (hnat k _ hdiff)
  | negSucc k =>
    rw [zpow_negSucc, inv_eq_iff_eq_inv, ← map_inv] at hdiff
    exact (Nat.succ_ne_zero _ (hnat (k + 1) _ hdiff)).elim

private theorem linear_line_comm_scalar {A B : Type*} [CommRing A] [CommRing B]
    (s i : A →+* B) (u v : Bˣ) (e : A ≃ₗ[A] A)
    (h :
      let edge (q : Bˣ) :=
        ((PullbackModule.selfEquiv s).trans (LinearEquiv.smulOfUnit q)).trans
          (PullbackModule.selfEquiv i).symm
      (edge v).toLinearMap.comp (PullbackModule.map s e.toLinearMap) =
        (PullbackModule.map i e.toLinearMap).comp (edge u).toLinearMap) :
    (u : B) * i (e 1) = (v : B) * s (e 1) := by
  have he := LinearMap.congr_fun h (PullbackModule.tmul s 1 1)
  have he' := congrArg (PullbackModule.selfEquiv i) he
  simpa only [LinearMap.comp_apply, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, PullbackModule.selfEquiv_tmul, PullbackModule.selfEquiv_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
    Units.smul_def, smul_eq_mul, map_one, one_mul, mul_one] using he'.symm

end

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. At a fixed place, two
different orders `m₁ x₀ ≠ m₂ x₀` in the adic division-divisor line cannot be identified by a
global unit. -/
theorem divisionDivisorAdicLine_not_equiv_of_ne (G : IntegralModel c)
    {m₁ m₂ : PlaceIndex F H → ℤ} {x₀ : PlaceIndex F H} (hne : m₁ x₀ ≠ m₂ x₀) :
    IsEmpty (AdicShtukaEquiv (divisionDivisorAdicLine G m₁) (divisionDivisorAdicLine G m₂)) := by
  refine ⟨fun E => hne ?_⟩
  let A := GlobalDisc F H (𝓞 F)
  let D := LocalDisc F H x₀.w (𝓞 F)
  let B := AdicLocalRing G x₀.v x₀.w (𝓞 F)
  let O := DivisionDisc G x₀.v x₀.w (𝓞 F) 1
  let P := PuncturedDivisionDisc G x₀.v x₀.w (𝓞 F) 1
  let ρ : D →+* B := algebraMap D B
  let k : B →+* P := adicToPuncturedDisc G (𝓞 F) x₀.liesOver 0
  let i := algebraMap O P
  let l := canonicalLocalGround g x₀.liesOver
  let θ : ℕ → A →+* B := legMap G l (𝓞 F) ρ
  let f (j : ℕ) : A →+* O :=
    legMap G l (𝓞 F) (toDivisionDisc G x₀.v x₀.w (𝓞 F) 1) j
  have hρ : k.comp ρ = i.comp (toDivisionDisc G x₀.v x₀.w (𝓞 F) 1) :=
    adicToPuncturedDisc_comp_algebraMap G (𝓞 F) x₀.liesOver 0
  have hk (j : ℕ) : k.comp (θ j) = i.comp (f j) := by
    simp only [θ, f, legMap, ← RingHom.comp_assoc, hρ]
  let u := (IsLocalization.Away.algebraMap_isUnit (S := B)
    (familyDivisionFactor G x₀.v x₀.w (𝓞 F) 1)).unit
  let e : A ≃ₗ[A] A := E.toLinearEquiv
  have he := linear_line_comm_scalar (θ 1) (θ 0) (u ^ m₁ x₀) (u ^ m₂ x₀) e
    (E.comm x₀.v x₀.w x₀.liesOver)
  let q := Units.map k.toMonoidHom u
  have hq : (q : P) = i (divisionFactorDisc G x₀.v x₀.w (𝓞 F) 1) := by
    simpa only [q, u, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, RingHom.comp_apply, ρ, toDivisionDisc, divisionFactorDisc,
      divisionFactorInv] using RingHom.congr_fun hρ (familyDivisionFactor G x₀.v x₀.w (𝓞 F) 1)
  let z := (self_equiv_isUnit e).unit
  let a := Units.map (f 0).toMonoidHom z
  let b := Units.map (f 1).toMonoidHom z
  have h : q ^ m₁ x₀ * Units.map i.toMonoidHom a =
      q ^ m₂ x₀ * Units.map i.toMonoidHom b := by
    apply Units.ext
    have h' := congrArg k he
    have hf (j : ℕ) : k (θ j (e 1)) = i (f j (e 1)) := RingHom.congr_fun (hk j) (e 1)
    simpa only [map_mul, hf, q, a, b, z, ← map_zpow, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, IsUnit.unit_spec] using h'
  let : IsDomain O := divisionDisc_isDomain G x₀.liesOver 1
  let : IsFractionRing O P := puncturedDivisionDisc_isFractionRing G x₀.liesOver 1
  exact exponent_eq_of_integral_units i (IsFractionRing.injective O P)
    (divisionFactorDisc_irreducible G x₀.liesOver 1).not_isUnit q hq a b _ _ h

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. In the global punctured
problem over `R = A`, the rank-1 shtuka with `M = S` and independently prescribed orders
`C_{w,j} = d_{v,j}^{m_{w,j}}` (`m_{w,j} ∈ ℤ`). -/
@[expose] def divisionDivisorLine (G : IntegralModel c) (m : PunctureIndex F H → ℤ) :
    Shtuka G (𝓞 F) 1 where
  carrier := GlobalDisc F H (𝓞 F)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk (𝓞 F)
  edge v w hw j :=
    let u : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
      (IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit ^
        (m ⟨v, w, hw, j⟩)
    trivialLineEdge G (𝓞 F) (canonicalLocalGround g hw) j u

section

private theorem restricted_line_comm_scalar {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C]
    (l : A →+* B) (f : B →+* C) (i : A →+* C) (u v : Cˣ) (e : A ≃ₗ[A] A)
    (h :
      let edge (q : Cˣ) :=
        (((PullbackModule.compEquiv l f A).trans (PullbackModule.selfEquiv (f.comp l))).trans
          (LinearEquiv.smulOfUnit q)).trans (PullbackModule.selfEquiv i).symm
      (edge v).toLinearMap.comp (PullbackModule.map f (PullbackModule.map l e.toLinearMap)) =
        (PullbackModule.map i e.toLinearMap).comp (edge u).toLinearMap) :
    (u : C) * i (e 1) = (v : C) * f (l (e 1)) := by
  have he := LinearMap.congr_fun h (PullbackModule.tmul f 1 (PullbackModule.tmul l 1 1))
  have he' := congrArg (PullbackModule.selfEquiv i) he
  simpa only [LinearMap.comp_apply, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, PullbackModule.selfEquiv_tmul,
    PullbackModule.selfEquiv_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def,
    smul_eq_mul, RingHom.comp_apply, map_one, one_mul, mul_one] using he'.symm

end

/-- Paper: Complete IV.2.2.2, Example IV.2.2.2.1 (`sht:unit`), p. 414. At a fixed puncture
`(w, j)`, two different orders `m₁ x₀ ≠ m₂ x₀` in the global division-divisor line cannot be
identified by a global unit (since both images of a global unit have order zero there). -/
theorem divisionDivisorLine_not_equiv_of_ne (G : IntegralModel c)
    {m₁ m₂ : PunctureIndex F H → ℤ} {x₀ : PunctureIndex F H} (hne : m₁ x₀ ≠ m₂ x₀) :
    IsEmpty (ShtukaEquiv (divisionDivisorLine G m₁) (divisionDivisorLine G m₂)) := by
  refine ⟨fun E => hne ?_⟩
  let A := GlobalDisc F H (𝓞 F)
  let j := x₀.level
  let O := DivisionDisc G x₀.v x₀.w (𝓞 F) (j + 1)
  let P := PuncturedDivisionDisc G x₀.v x₀.w (𝓞 F) (j + 1)
  let ι := algebraMap O P
  let s := canonicalLocalGround g x₀.liesOver
  let f := puncturedDiscFrob G (𝓞 F) s j
  let l := globalToPuncturedDisc G x₀.v x₀.w (𝓞 F) j
  let i := globalToPuncturedDisc G x₀.v x₀.w (𝓞 F) (j + 1)
  let iPlus := globalToDivisionDisc G x₀.v x₀.w (𝓞 F) (j + 1)
  let sPlus := (divisionDiscFrob G (𝓞 F) s j).comp
    (globalToDivisionDisc G x₀.v x₀.w (𝓞 F) j)
  have hi (z : A) : i z = ι (iPlus z) := rfl
  have hs (z : A) : f (l z) = ι (sPlus z) :=
    RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j) _
  let t := divisionFactorDisc G x₀.v x₀.w (𝓞 F) (j + 1)
  let q := (IsLocalization.Away.algebraMap_isUnit (S := P) t).unit
  let e : A ≃ₗ[A] A := E.toLinearEquiv
  have he := restricted_line_comm_scalar l f i (q ^ m₁ x₀) (q ^ m₂ x₀) e
    (E.comm x₀.v x₀.w x₀.liesOver j)
  let z := (self_equiv_isUnit e).unit
  let a := Units.map iPlus.toMonoidHom z
  let b := Units.map sPlus.toMonoidHom z
  have h : q ^ m₁ x₀ * Units.map ι.toMonoidHom a =
      q ^ m₂ x₀ * Units.map ι.toMonoidHom b := by
    apply Units.ext
    rw [hi, hs] at he
    simpa only [a, b, z, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, IsUnit.unit_spec] using he
  let : IsDomain O := divisionDisc_isDomain G x₀.liesOver (j + 1)
  let : IsFractionRing O P := puncturedDivisionDisc_isFractionRing G x₀.liesOver (j + 1)
  exact exponent_eq_of_integral_units ι (IsFractionRing.injective O P)
    (divisionFactorDisc_irreducible G x₀.liesOver (j + 1)).not_isUnit q
    (IsUnit.unit_spec _) a b _ _ h

end UnitAndDivisionDivisor

/-! ### §IV.2.2.4: Direct obstruction to local finite type over `F` and finite extensions `K / F` -/

section FiniteTypeObstruction

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.2.4, p. 415. The trivial line in `Sht^{fix}_{G,1}(R)` (`M = S(R)`
with unit comparisons at every puncture). -/
@[expose] def fixedTrivialLine (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] : (fixedShtukaDiagram G R).toGroupoid 1 :=
  ((fixedShtukaDiagram G R).actionToModuli 1).obj ⟨fun _ => 1⟩

/-- Paper: Complete IV.2.2.4, pp. 415–416. The endomorphism family for a deformation at one
puncture. Its component there is multiplication by the image of `b` in the punctured ring. -/
@[expose] def singlePunctureEnd (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x₀ : PunctureIndex F H) :
    FixedDivisionDisc G x₀.v x₀.w R (x₀.level + 1) →+
      (∀ x : PunctureIndex F H,
        Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
          (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier)) :=
  letI := Classical.decEq (PunctureIndex F H)
  { toFun := fun b x =>
      if hx : x = x₀ then
        hx ▸ ((algebraMap (FixedDivisionDisc G x₀.v x₀.w R (x₀.level + 1))
          (FixedPuncturedDisc G x₀.v x₀.w R (x₀.level + 1)) b) • LinearMap.id)
      else 0
    map_zero' := by
      funext x
      split_ifs with hx
      · subst hx; simp
      · rfl
    map_add' := fun b₁ b₂ => by
      funext x
      simp only [Pi.add_apply]
      split_ifs with hx
      · subst hx; simp [map_add, add_smul]
      · exact (add_zero (0 : Module.End _ _)).symm }

/-- Paper: Complete IV.2.2.4, pp. 415–416. The additive map sending `b ∈ P^+_{w₀, j₀+1}(R)` to
the cohomology class in `H^1` of the first-order perturbation `1 + ε b` supported at the single
puncture `x₀ = (v₀, w₀, j₀)` of the trivial line `fixedTrivialLine G R`. -/
@[expose] def singlePunctureDeformationMap (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x₀ : PunctureIndex F H) :
    FixedDivisionDisc G x₀.v x₀.w R (x₀.level + 1) →+
      (fixedShtukaDiagram G R).DeformationH1 (fixedTrivialLine G R) :=
  (QuotientAddGroup.mk' ((fixedShtukaDiagram G R).deformationDiff (fixedTrivialLine G R)).range).comp
    (singlePunctureEnd G R x₀)

/-- Canonical parameter map `R →+* P_{w, j+1}(R)` for a puncture `x = (v, w, j)`. -/
@[expose] def fixedPuncturedParamMap (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H) :
    R →+* FixedPuncturedDisc G x.v x.w R (x.level + 1) :=
  (algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
    (FixedPuncturedDisc G x.v x.w R (x.level + 1))).comp
    (FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1))

section

private theorem pullback_end_smul {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (f : A →+* B) (a : A) (u : Module.End A M) :
    PullbackModule.map f (a • u) = f a • PullbackModule.map f u := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [PullbackModule.map_tmul, LinearMap.smul_apply, PullbackModule.tmul_smul,
    LinearMap.smul_apply, PullbackModule.map_tmul, PullbackModule.smul_tmul, one_mul, mul_one]

private theorem deformationDiffAt_smul {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (s i : A →+* B)
    (α : PullbackModule s M ≃ₗ[B] PullbackModule i M) (a : A) (b : B)
    (hs : s a = b) (hi : i a = b) (u : Module.End A M) :
    PullbackModule.map i (a • u) -
      α.toLinearMap.comp ((PullbackModule.map s (a • u)).comp α.symm.toLinearMap) =
    b • (PullbackModule.map i u -
      α.toLinearMap.comp ((PullbackModule.map s u).comp α.symm.toLinearMap)) := by
  rw [pullback_end_smul, pullback_end_smul, hs, hi, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_sub]

private theorem fixedGlobalToDivisionDisc_param (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ) (r : R) :
    fixedGlobalToDivisionDisc G v w R j ((1 : PowerSeries (𝓞 H)) ⊗ₜ[𝓞 F] r) =
      FixedDivisionDisc.fromParam G v w R j r := by
  apply (FixedDivisionDisc.isRingTowerLimit G v w R j).ext
  intro m
  rw [π_fixedGlobalToDivisionDisc_tmul, FixedDivisionDisc.π_fromParam, map_one, map_one, map_one]

private theorem fixedDiagram_legs_param (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H) (r : R) :
    let a : FixedGlobalDisc F H R := (1 : PowerSeries (𝓞 H)) ⊗ₜ[𝓞 F] r
    (fixedShtukaDiagram G R).sMap x a = fixedPuncturedParamMap G R x r ∧
      (fixedShtukaDiagram G R).iMap x a = fixedPuncturedParamMap G R x r := by
  intro a
  constructor
  · change fixedPuncturedDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level
      ((algebraMap _ (FixedPuncturedDisc G x.v x.w R x.level))
        (fixedGlobalToDivisionDisc G x.v x.w R x.level a)) = _
    rw [fixedGlobalToDivisionDisc_param, fixedPuncturedDiscFrob_algebraMap,
      (fixedDivisionDiscFrob_characterize G x.v x.w R (canonicalLocalGround g x.liesOver)
        x.level 0 r).2]
    rfl
  · change (algebraMap _ (FixedPuncturedDisc G x.v x.w R (x.level + 1)))
      (fixedGlobalToDivisionDisc G x.v x.w R (x.level + 1) a) = _
    rw [fixedGlobalToDivisionDisc_param]
    rfl

end

/-- The image of `deformationDiff` at `fixedTrivialLine G R` is closed under scalar multiplication
by `R` via `fixedPuncturedParamMap` (making `H^1` an `R`-module). -/
theorem fixedDeformationDiff_range_smul (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (r : R)
    (y : ∀ x : PunctureIndex F H,
      Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
        (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier))
    (hy : y ∈ ((fixedShtukaDiagram G R).deformationDiff (fixedTrivialLine G R)).range) :
    (fun x => (fixedPuncturedParamMap G R x r) • y x) ∈
      ((fixedShtukaDiagram G R).deformationDiff (fixedTrivialLine G R)).range := by
  obtain ⟨u, rfl⟩ := hy
  let a : FixedGlobalDisc F H R := (1 : PowerSeries (𝓞 H)) ⊗ₜ[𝓞 F] r
  refine ⟨a • u, funext fun x => ?_⟩
  obtain ⟨hs, hi⟩ := fixedDiagram_legs_param G R x r
  exact deformationDiffAt_smul ((fixedShtukaDiagram G R).sMap x)
    ((fixedShtukaDiagram G R).iMap x) ((fixedTrivialLine G R).iso.eval x)
    a (fixedPuncturedParamMap G R x r) hs hi u

/-- The canonical `R`-module structure on `DeformationH1 (fixedTrivialLine G R)` induced by the
`R`-algebra structure on each `P_{w,j}(R)` (kept as a `def` rather than a global instance to avoid
scalar diamonds when `R = 𝓞 F`). -/
@[instance_reducible] def fixedDeformationH1Module (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] :
    Module R ((fixedShtukaDiagram G R).DeformationH1 (fixedTrivialLine G R)) :=
  letI : ∀ x : PunctureIndex F H,
      Module R (Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
        (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier)) :=
    fun x => Module.compHom _ (fixedPuncturedParamMap G R x)
  letI : Module R
      (∀ x : PunctureIndex F H,
        Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
          (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier)) :=
    Pi.module _ _ R
  let sub : Submodule R
      (∀ x : PunctureIndex F H,
        Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
          (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier)) :=
    { toAddSubmonoid :=
        ((fixedShtukaDiagram G R).deformationDiff (fixedTrivialLine G R)).range.toAddSubmonoid
      smul_mem' := fun r _ hy => fixedDeformationDiff_range_smul G R r _ hy }
  Submodule.Quotient.module sub

/-- Characterizing equation for `fixedDeformationH1Module`: scalar multiplication by `r : R` on a
quotient class `[y]` acts componentwise by `fixedPuncturedParamMap`. -/
theorem fixedDeformationH1Module_smul_mk (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (r : R)
    (y : ∀ x : PunctureIndex F H,
      Module.End (FixedPuncturedDisc G x.v x.w R (x.level + 1))
        (PullbackModule ((fixedShtukaDiagram G R).iMap x) (fixedTrivialLine G R).obj.carrier)) :
    letI := fixedDeformationH1Module G R
    let q : (fixedShtukaDiagram G R).DeformationH1 (fixedTrivialLine G R) := QuotientAddGroup.mk y
    r • q = (QuotientAddGroup.mk (fun x => (fixedPuncturedParamMap G R x r) • y x) :
      (fixedShtukaDiagram G R).DeformationH1 (fixedTrivialLine G R)) := by
  rfl

section

private theorem localFamily_base_scalar (w : HeightOneSpectrum (𝓞 H)) (a : 𝓞 F) :
    localFamilyDiscMap F H w (𝓞 F)
      (GlobalDisc.fromBase F H (𝓞 F) (algebraMap (𝓞 F) (PowerSeries (𝓞 H)) a)) =
        algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a := by
  rw [localFamily_fromBase, localDiscMap, PowerSeries.algebraMap_apply, PowerSeries.map_C]
  change PowerSeries.map (LocalCoeffRing.fromInt F H w (𝓞 F))
    (PowerSeries.C
      (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a))) =
    algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a
  rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
  congr 1
  change LocalCoeffRing.fromInt F H w (𝓞 F) _ =
    LocalCoeffRing.fromParam F H w (𝓞 F) (algebraMap (𝓞 F) (𝓞 F) a)
  rw [Algebra.algebraMap_self_apply]
  apply (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F)).ext
  intro m
  rw [LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromParam]
  change (algebraMap (𝓞 F) (LocalCoeffQuot H w m) a) ⊗ₜ[𝓞 F] (1 : 𝓞 F) = _
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

private theorem fixedGlobalToDivisionDisc_pure (G : IntegralModel c) (K : Type*) [CommRing K]
    [Algebra (𝓞 F) K] (x : PlaceIndex F H) (j : ℕ) (p : PowerSeries (𝓞 H)) (k : K) :
    fixedGlobalToDivisionDisc G x.v x.w K j (p ⊗ₜ[𝓞 F] k) =
      FixedDivisionDisc.fromBase G x.v x.w K j
        (globalToDivisionDisc G x.v x.w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) p)) *
      FixedDivisionDisc.fromParam G x.v x.w K j k := by
  apply (FixedDivisionDisc.isRingTowerLimit G x.v x.w K j).ext
  intro m
  rw [π_fixedGlobalToDivisionDisc_tmul, map_mul, FixedDivisionDisc.π_fromBase,
    FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem fixedDisc_injections (G : IntegralModel c) (K : Type*) [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K]
    (x : PlaceIndex F H) (j : ℕ) :
    Function.Injective (fixedGlobalToDivisionDisc G x.v x.w K j) ∧
    Function.Injective (algebraMap (FixedDivisionDisc G x.v x.w K j)
      (FixedPuncturedDisc G x.v x.w K j)) := by
  let A := 𝓞 F
  let D := DivisionDisc G x.v x.w (𝓞 F) j
  let O := FixedDivisionDisc G x.v x.w K j
  let P := FixedPuncturedDisc G x.v x.w K j
  let S := PowerSeries (𝓞 H)
  let fieldD := divisionDiscBaseFieldMap G x.liesOver j
  let : Algebra F D := fieldD.toAlgebra
  let : Algebra A D := (fieldD.comp (algebraMap A F)).toAlgebra
  let : IsScalarTower A F D := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra F O := ((FixedDivisionDisc.fromParam G x.v x.w K j).comp (algebraMap F K)).toAlgebra
  let fromD : D →ₐ[F] O :=
    { toRingHom := FixedDivisionDisc.fromBase G x.v x.w K j
      commutes' := fun a => RingHom.congr_fun
        (fixedDivisionDisc_fromBase_comp_fieldMap G x.liesOver j K) a }
  let fromK : K →ₐ[F] O :=
    { toRingHom := FixedDivisionDisc.fromParam G x.v x.w K j
      commutes' := fun _ => rfl }
  let L := Algebra.TensorProduct.lift fromD fromK (fun _ _ => mul_comm _ _)
  have hL : Function.Bijective L := fixedDivisionDisc_finiteExt_bijective G x.liesOver j K
  constructor
  · let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors A) F D K
    let b : S →ₐ[A] D :=
      { toRingHom := (globalToDivisionDisc G x.v x.w (𝓞 F) j).comp (GlobalDisc.fromBase F H (𝓞 F))
        commutes' := fun a => by
          change toDivisionDisc G x.v x.w (𝓞 F) j
            (localFamilyDiscMap F H x.w (𝓞 F)
              (GlobalDisc.fromBase F H (𝓞 F) (algebraMap A S a))) =
              fieldD (algebraMap A F a)
          rw [localFamily_base_scalar]
          exact (divisionDiscBaseFieldMap_algebraMap G x.liesOver j a).symm }
    let mapB := Algebra.TensorProduct.map b (AlgHom.id A K)
    have hb : Function.Injective b := by
      have hinj := (globalToPuncturedDisc_injective G x.liesOver j).comp
        (GlobalDisc.fromBase_bijective F H).injective
      exact Function.Injective.of_comp (f := algebraMap D (PuncturedDivisionDisc G x.v x.w (𝓞 F) j))
        hinj
    let : Module.Flat A F := IsLocalization.flat F (nonZeroDivisors A)
    let : Module.Flat A K := Module.Flat.trans A F K
    have hB : Function.Injective mapB := Module.Flat.rTensor_preserves_injective_linearMap (M := K)
      b.toLinearMap hb
    have he (z : FixedGlobalDisc F H K) : fixedGlobalToDivisionDisc G x.v x.w K j z =
        L (e.symm (mapB z)) := by
      induction z using TensorProduct.inductionOn with
      | add p q hp hq =>
        exact (map_add (fixedGlobalToDivisionDisc G x.v x.w K j) p q).trans
          ((congrArg₂ (· + ·) hp hq).trans
            (map_add (L.toRingHom.comp (e.symm.toRingHom.comp mapB.toRingHom)) p q).symm)
      | tmul p k =>
        rw [fixedGlobalToDivisionDisc_pure G K x j p k]
        rfl
    exact fun p q h => hB (e.symm.injective (hL.injective ((he p).symm.trans (h.trans (he q)))))
  · let t := divisionFactorDisc G x.v x.w (𝓞 F) j
    let U := fixedDivisionFactor G x.v x.w K j
    let : IsDomain D := divisionDisc_isDomain G x.liesOver j
    have ht : t ≠ 0 := (divisionFactorDisc_irreducible G x.liesOver j).ne_zero
    let u := LinearMap.mulLeft F t
    have hu : Function.Injective u := mul_right_injective₀ ht
    let U' : D ⊗[F] K := t ⊗ₜ[F] 1
    have hmul (z : D ⊗[F] K) : U' * z = (u.rTensor K) z := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [mul_add, map_add, ha, hb]
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul]
        rfl
    have hU : L U' = U := by
      change FixedDivisionDisc.fromBase G x.v x.w K j t *
        FixedDivisionDisc.fromParam G x.v x.w K j 1 = U
      rw [map_one, mul_one]
      rfl
    apply IsLocalization.injective (M := Submonoid.powers U) P
    apply Submonoid.powers_le.mpr
    rw [mem_nonZeroDivisors_iff_left]
    intro z hz
    obtain ⟨p, rfl⟩ := hL.surjective z
    rw [← hU, ← map_mul, hmul, ← L.map_zero] at hz
    have hp := (Module.Flat.rTensor_preserves_injective_linearMap (M := K) u hu)
      ((hL.injective hz).trans ((u.rTensor K).map_zero).symm)
    rw [hp, map_zero]

private def fixedGlobalFrobenius (G : IntegralModel c) (K : Type*) [CommRing K]
    [Algebra (𝓞 F) K] (v : HeightOneSpectrum (𝓞 F)) :
    FixedGlobalDisc F H K →+* FixedGlobalDisc F H K :=
  (Algebra.TensorProduct.map
    ({ toRingHom := G.globalFrobenius v
       commutes' := fun a => by
         change G.globalFrobenius v (algebraMap (𝓞 F) (PowerSeries (𝓞 H)) a) = _
         rw [PowerSeries.algebraMap_apply, G.globalFrobenius_C]
         exact congrArg PowerSeries.C ((RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).commutes a)
      } : PowerSeries (𝓞 H) →ₐ[𝓞 F] PowerSeries (𝓞 H)) (AlgHom.id (𝓞 F) K)).toRingHom

private theorem fixedDiagram_sMap_frobenius (G : IntegralModel c) (K : Type*) [CommRing K]
    [Algebra (𝓞 F) K] (x : PunctureIndex F H) (p : FixedGlobalDisc F H K) :
    (fixedShtukaDiagram G K).sMap x p =
      (fixedShtukaDiagram G K).iMap x (fixedGlobalFrobenius G K x.v p) := by
  let v := x.v
  let w := x.w
  let j := x.level
  let s := canonicalLocalGround g x.liesOver
  let y : PlaceIndex F H := ⟨v, w, x.liesOver⟩
  let d := divisionDiscFrob G (𝓞 F) s j
  have hbase (q : PowerSeries (𝓞 H)) :
      d (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) q)) =
        globalToDivisionDisc G v w (𝓞 F) (j + 1)
          (GlobalDisc.fromBase F H (𝓞 F) (G.globalFrobenius v q)) := by
    change ((d.comp (toDivisionDisc G v w (𝓞 F) j))
      (localFamilyDiscMap F H w (𝓞 F) (GlobalDisc.fromBase F H (𝓞 F) q))) =
      toDivisionDisc G v w (𝓞 F) (j + 1)
        (localFamilyDiscMap F H w (𝓞 F) (GlobalDisc.fromBase F H (𝓞 F) (G.globalFrobenius v q)))
    have h₁ := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 F)) (localDiscMap w q)
    have h₂ := RingHom.congr_fun (G.localDiscMap_comp_globalFrobenius s) q
    simp only [RingHom.comp_apply] at h₁ h₂
    dsimp only [d]
    rw [divisionDiscFrob_comp_toDivisionDisc, RingHom.comp_apply,
      localFamily_fromBase, localFamily_fromBase, h₁, ← h₂]
  induction p using TensorProduct.inductionOn with
  | add p q hp hq =>
    exact (map_add ((fixedShtukaDiagram G K).sMap x) p q).trans
      ((congrArg₂ (· + ·) hp hq).trans
        (map_add (((fixedShtukaDiagram G K).iMap x).comp
          (fixedGlobalFrobenius G K x.v)) p q).symm)
  | tmul p k =>
    change fixedPuncturedDiscFrob G v w K s j
      ((algebraMap _ (FixedPuncturedDisc G v w K j))
        (fixedGlobalToDivisionDisc G v w K j (p ⊗ₜ[𝓞 F] k))) =
      (algebraMap _ (FixedPuncturedDisc G v w K (j + 1)))
        (fixedGlobalToDivisionDisc G v w K (j + 1) (G.globalFrobenius v p ⊗ₜ[𝓞 F] k))
    rw [fixedPuncturedDiscFrob_algebraMap, fixedGlobalToDivisionDisc_pure G K y j p k,
      fixedGlobalToDivisionDisc_pure G K y (j + 1) (G.globalFrobenius v p) k, map_mul]
    obtain ⟨h₁, h₂⟩ := fixedDivisionDiscFrob_characterize G v w K s j
      (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) p)) k
    rw [h₁, h₂, hbase]

end

section
variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

private theorem piEquiv_line_generator :
    PullbackModule.piEquiv f 1 (PullbackModule.tmul f 1 (1 : Fin 1 → A)) = 1 := by
  ext i
  simp only [PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]

private theorem piEquiv_symm_line_generator :
    (PullbackModule.piEquiv f 1).symm 1 = PullbackModule.tmul f 1 (1 : Fin 1 → A) :=
  (PullbackModule.piEquiv f 1).symm_apply_eq.mpr (piEquiv_line_generator f).symm

private theorem lineVector_smul (v : Fin 1 → A) : v = (v 0) • (1 : Fin 1 → A) := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact (mul_one (v 0)).symm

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
  simp only [LinearEquiv.trans_apply, piEquiv_line_generator, map_one]
  exact piEquiv_symm_line_generator (D.iMap x)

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
  rw [hs, hi a, hi b, map_smul, h, map_sub, map_smul, map_smul, piEquiv_line_generator]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, a, b]
end

/-- Paper: Complete IV.2.2.4, pp. 415–416. For every finite extension `K / F` (including `K = F`)
and every puncture `x₀ = (v₀, w₀, j₀)`, the map `singlePunctureDeformationMap G K x₀` from
`P^+_{w₀, j₀+1}(K)` into `H^1` of the trivial line is injective. -/
theorem singlePunctureDeformationMap_injective (G : IntegralModel c)
    (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra (𝓞 F) K]
    [IsScalarTower (𝓞 F) F K] (x₀ : PunctureIndex F H) :
    Function.Injective (singlePunctureDeformationMap G K x₀) := by
  classical
  let D := fixedShtukaDiagram G K
  let X := fixedTrivialLine G K
  let δ := D.deformationDiff X
  let e := singlePunctureEnd G K x₀
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have hq : (QuotientAddGroup.mk (e b) : D.DeformationH1 X) = 0 := hb
  obtain ⟨u, hu⟩ : e b ∈ δ.range := (QuotientAddGroup.eq_zero_iff (e b)).mp hq
  let a := u (1 : Fin 1 → FixedGlobalDisc F H K) 0
  have entry (x : PunctureIndex F H) :=
    congrArg (fun v => PullbackModule.piEquiv (D.iMap x) 1
      (v x (PullbackModule.tmul (D.iMap x) 1 (1 : Fin 1 → FixedGlobalDisc F H K))) 0) hu
  let y : PunctureIndex F H := ⟨x₀.v, x₀.w, x₀.liesOver, x₀.level + 1⟩
  have hy : y ≠ x₀ := fun h => Nat.succ_ne_self _ (congrArg PunctureIndex.level h)
  have hy0 : e b y = 0 := by
    simp only [e, singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_right hy]
  have hx0 : e b x₀ = (algebraMap _ (FixedPuncturedDisc G x₀.v x₀.w K (x₀.level + 1))) b •
      LinearMap.id := by
    simp only [e, singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_true]
  have hfix : a = fixedGlobalFrobenius G K x₀.v a := by
    have h : D.iMap y a - D.sMap y a = 0 := by
      have he := (unitDifferential_entry D y u).symm.trans (entry y)
      rw [hy0, LinearMap.zero_apply] at he
      exact he.trans (congrFun ((PullbackModule.piEquiv (D.iMap y) 1).map_zero) 0)
    have hyinj := fixedDisc_injections G K ⟨y.v, y.w, y.liesOver⟩ (y.level + 1)
    exact (hyinj.2.comp hyinj.1) ((sub_eq_zero.mp h).trans (fixedDiagram_sMap_frobenius G K y a))
  have h := (unitDifferential_entry D x₀ u).symm.trans (entry x₀)
  rw [hx0, LinearMap.smul_apply, LinearMap.id_apply] at h
  let c := (algebraMap _ (FixedPuncturedDisc G x₀.v x₀.w K (x₀.level + 1))) b
  have hscalar : D.iMap x₀ a - D.sMap x₀ a = c := by
    have he := (PullbackModule.piEquiv (D.iMap x₀) 1).map_smul c
      (PullbackModule.tmul (D.iMap x₀) 1 (1 : Fin 1 → FixedGlobalDisc F H K))
    rw [piEquiv_line_generator] at he
    have he' := congrFun he (0 : Fin 1)
    change _ = c * 1 at he'
    rw [mul_one] at he'
    exact h.trans he'
  have hzero : D.iMap x₀ a = D.sMap x₀ a :=
    (congrArg (D.iMap x₀) hfix).trans (fixedDiagram_sMap_frobenius G K x₀ a).symm
  rw [hzero, sub_self] at hscalar
  have hi := (fixedDisc_injections G K ⟨x₀.v, x₀.w, x₀.liesOver⟩ (x₀.level + 1)).2
  exact hi (hscalar.symm.trans (map_zero _).symm)

section

private def singlePunctureLinearMap (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H) :
    letI := (FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1)).toAlgebra
    letI := fixedDeformationH1Module G R
    FixedDivisionDisc G x.v x.w R (x.level + 1) →ₗ[R]
      (fixedShtukaDiagram G R).DeformationH1 (fixedTrivialLine G R) := by
  letI := (FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1)).toAlgebra
  letI := fixedDeformationH1Module G R
  refine { singlePunctureDeformationMap G R x with map_smul' := ?_ }
  intro r b
  let D := fixedShtukaDiagram G R
  let X := fixedTrivialLine G R
  let p := FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1)
  refine Eq.trans ?_ (fixedDeformationH1Module_smul_mk G R r (singlePunctureEnd G R x b)).symm
  change (QuotientAddGroup.mk (singlePunctureEnd G R x (p r * b)) : D.DeformationH1 X) = _
  apply congrArg (fun y => (QuotientAddGroup.mk y : D.DeformationH1 X))
  funext y
  by_cases hy : y = x
  · subst y
    simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_true,
      fixedPuncturedParamMap, p, RingHom.comp_apply, map_mul, smul_smul]
  · simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      dite_eq_right hy, smul_zero]

end

section
variable {A B : Type*} [CommRing A] [CommRing B]

private theorem piEquiv_retract (f : A →+* B) (p : B →+* A)
    (hp : ∀ a, p (f a) = a) (m : Fin 1 → A) :
    PullbackModule.piEquiv p 1 (PullbackModule.tmul p 1
      (PullbackModule.piEquiv f 1 (PullbackModule.tmul f 1 m))) = m := by
  funext i
  simp only [PullbackModule.piEquiv_tmul, one_mul, hp]

private theorem freeLineGenerator (m : Fin 1 → A) : ∃ a : A, m = a • (1 : Fin 1 → A) :=
  ⟨m 0, lineVector_smul m⟩

end

section PerturbationWitnesses

-- In the standard basis, pushforward acts on a comparison by applying the local ring map
-- to its single entry. We use this for both inclusion into dual numbers and reduction.
universe uB uI uT

variable {B₁ B₂ : Type uB} {I : Type uI} [CommRing B₁] [CommRing B₂]
variable {T₁ T₂ : I → Type uT} [∀ x, CommRing (T₁ x)] [∀ x, CommRing (T₂ x)]
variable {D₁ : ModuliDiagram B₁ I T₁} {D₂ : ModuliDiagram B₂ I T₂}

private theorem matrixCompEquiv_line_generator (D : ModuliDiagram B₁ I T₁)
    (C : D.GLProd 1) (x : I) :
    D.matrixCompEquiv 1 C x (PullbackModule.tmul (D.sMap x) 1 (1 : Fin 1 → B₁)) =
      PullbackModule.tmul (D.iMap x) ((C x : Matrix (Fin 1) (Fin 1) _) 0 0) 1 := by
  apply (PullbackModule.piEquiv (D.iMap x) 1).injective
  simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, PullbackModule.piEquiv_tmul, Pi.one_apply, map_one, mul_one]
  ext i
  fin_cases i
  change (Matrix.GeneralLinearGroup.toLin (C x) : (Fin 1 → T₁ x) → Fin 1 → T₁ x) 1 0 = _
  rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Pi.one_apply, mul_one]

private theorem pushforwardComp_line_generator
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀)
    (C : D₁.GLProd 1) (x : I) :
    pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 C x)
        (PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))) =
      PullbackModule.tmul (D₂.iMap x) (fₓ x ((C x : Matrix (Fin 1) (Fin 1) _) 0 0))
        (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁)) := by
  simp only [pushforwardComp, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, map_one, mul_one,
    PullbackModule.mapEquiv_tmul]
  rw [matrixCompEquiv_line_generator D₁ C x, PullbackModule.compEquiv_tmul, one_mul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem pushforwardEnd_smul_id
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (x : I) {M : Type*} [AddCommGroup M] [Module B₁ M]
    (b : T₁ x) :
    pushforwardEnd f₀ (fₓ x) (hi x)
      (b • (LinearMap.id : Module.End (T₁ x) (PullbackModule (D₁.iMap x) M))) =
      fₓ x b • LinearMap.id := by
  let he := ((PullbackModule.compEquiv f₀ (D₂.iMap x) M).trans
    (PullbackModule.congr (hi x).symm M)).trans (PullbackModule.compEquiv (D₁.iMap x) (fₓ x) M).symm
  have hm : PullbackModule.map (fₓ x)
      (b • (LinearMap.id : Module.End (T₁ x) (PullbackModule (D₁.iMap x) M))) =
      fₓ x b • LinearMap.id := by
    rw [pullback_end_smul, PullbackModule.map_id]
  apply LinearMap.ext
  intro z
  change he.symm (PullbackModule.map (fₓ x) (b • LinearMap.id) (he z)) = fₓ x b • z
  rw [hm, LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.symm_apply_apply]

private theorem linePerturbation
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀)
    (eps : B₂) (C : D₂.GLProd 1) (a : ∀ x, T₁ x)
    (hC : ∀ x, (C x : Matrix (Fin 1) (Fin 1) _) 0 0 =
      1 + D₂.iMap x eps * fₓ x (a x)) :
    ModuliDiagram.IsPerturbation f₀ fₓ hi hs eps
      ((D₁.actionToModuli 1).obj ⟨fun _ => 1⟩) ((D₂.actionToModuli 1).obj ⟨C⟩)
      (PullbackModule.piEquiv f₀ 1).symm (fun x => a x • LinearMap.id) := by
  intro x
  refine linearMap_eq_on_generator _ _ (tensorGenerator (D₂.sMap x) (1 : Fin 1 → B₂)
    freeLineGenerator) ?_
  let u : Module.End (T₂ x) (PullbackModule (D₂.iMap x) (PullbackModule f₀ (Fin 1 → B₁))) :=
    LinearMap.id + D₂.iMap x eps • pushforwardEnd f₀ (fₓ x) (hi x) (a x • LinearMap.id)
  have hu : u = LinearMap.id + D₂.iMap x eps • (fₓ x (a x) • LinearMap.id) :=
    congrArg (fun t => LinearMap.id + D₂.iMap x eps • t)
      (pushforwardEnd_smul_id f₀ fₓ hi x (M := Fin 1 → B₁) (a x))
  change PullbackModule.map (D₂.iMap x) (PullbackModule.piEquiv f₀ 1).symm.toLinearMap
      (D₂.matrixCompEquiv 1 C x (PullbackModule.tmul (D₂.sMap x) 1 (1 : Fin 1 → B₂))) =
    u
      (pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 (fun _ => 1) x)
        (PullbackModule.map (D₂.sMap x) (PullbackModule.piEquiv f₀ 1).symm.toLinearMap
          (PullbackModule.tmul (D₂.sMap x) 1 (1 : Fin 1 → B₂))))
  rw [matrixCompEquiv_line_generator D₂ C x]
  simp only [PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap, piEquiv_symm_line_generator]
  rw [pushforwardComp_line_generator f₀ fₓ hi hs (fun _ => 1) x]
  simp only [hu, Units.val_one, Matrix.one_apply_eq, map_one, smul_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, hC]
  let z := PullbackModule.tmul (D₂.iMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))
  calc
    _ = (1 + D₂.iMap x eps * fₓ x (a x)) • z := by
      rw [PullbackModule.smul_tmul, mul_one]
    _ = _ := by rw [add_smul, one_smul]

private def reduceScalarLine
    (f₀ : B₁ →+* B₂) (fₓ : ∀ x, T₁ x →+* T₂ x)
    (hi : ∀ x, (fₓ x).comp (D₁.iMap x) = (D₂.iMap x).comp f₀)
    (hs : ∀ x, (fₓ x).comp (D₁.sMap x) = (D₂.sMap x).comp f₀) (C : D₁.GLProd 1)
    (hC : ∀ x, fₓ x ((C x : Matrix (Fin 1) (Fin 1) _) 0 0) = 1) :
    (ModuliDiagram.pushforward f₀ fₓ hi hs 1).obj ((D₁.actionToModuli 1).obj ⟨C⟩) ⟶
      (D₂.actionToModuli 1).obj ⟨fun _ => 1⟩ where
  hom := PullbackModule.piEquiv f₀ 1
  comm := by
    apply PiGroupoid.Hom.ext
    intro x
    apply LinearEquiv.toLinearMap_injective
    refine linearMap_eq_on_generator _ _ (tensorGenerator (D₂.sMap x) _
      (tensorGenerator f₀ (1 : Fin 1 → B₁) freeLineGenerator)) ?_
    let z := PullbackModule.tmul (D₂.sMap x) 1 (PullbackModule.tmul f₀ 1 (1 : Fin 1 → B₁))
    change D₂.matrixCompEquiv 1 (fun _ => 1) x
        (PullbackModule.mapEquiv (D₂.sMap x) (PullbackModule.piEquiv f₀ 1) z) =
      PullbackModule.mapEquiv (D₂.iMap x) (PullbackModule.piEquiv f₀ 1)
        (pushforwardComp f₀ (fₓ x) (hi x) (hs x) (D₁.matrixCompEquiv 1 C x) z)
    simp only [z, PullbackModule.mapEquiv_tmul, piEquiv_line_generator,
      pushforwardComp_line_generator, hC]
    rw [matrixCompEquiv_line_generator D₂ (fun _ => 1) x, Units.val_one, Matrix.one_apply_eq]

end PerturbationWitnesses

section

private theorem fixedScalarLine_lattices (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H)
    (q : (FixedDivisionDisc G x.v x.w R (x.level + 1))ˣ)
    (C : (fixedShtukaDiagram G R).GLProd 1)
    (hC : (C x : Matrix (Fin 1) (Fin 1) _) 0 0 =
      (algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
        (FixedPuncturedDisc G x.v x.w R (x.level + 1))) (q : FixedDivisionDisc G x.v x.w R
          (x.level + 1))) :
    FixedShtuka.IdentifiesLattices (((fixedShtukaDiagram G R).actionToModuli 1).obj ⟨C⟩) x := by
  let P := FixedDivisionDisc G x.v x.w R (x.level + 1)
  let Q := FixedPuncturedDisc G x.v x.w R (x.level + 1)
  let D := fixedShtukaDiagram G R
  let i := fixedGlobalToDivisionDisc G x.v x.w R (x.level + 1)
  let s := (fixedDivisionDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level).comp
    (fixedGlobalToDivisionDisc G x.v x.w R x.level)
  let ι := algebraMap P Q
  have hs : ι.comp s = D.sMap x := by
    apply RingHom.ext
    intro a
    exact (fixedPuncturedDiscFrob_algebraMap G x.v x.w R (canonicalLocalGround g x.liesOver) x.level
      (fixedGlobalToDivisionDisc G x.v x.w R x.level a)).symm
  have hi : ι.comp i = D.iMap x := rfl
  let M := Fin 1 → FixedGlobalDisc F H R
  -- Multiplication by the integral unit gives the isomorphism before localization.
  let e := ((PullbackModule.piEquiv s 1).trans (LinearEquiv.smulOfUnit q)).trans
    (PullbackModule.piEquiv i 1).symm
  refine ⟨e, hs, hi, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  refine linearMap_eq_on_generator _ _ (tensorGenerator (D.sMap x) (1 : M) freeLineGenerator) ?_
  let z : PullbackModule (D.sMap x) M := PullbackModule.tmul (D.sMap x) 1 1
  change ((PullbackModule.congr hs M).symm.trans
      ((PullbackModule.compEquiv s ι M).symm.trans
        ((PullbackModule.mapEquiv ι e).trans
          ((PullbackModule.compEquiv i ι M).trans (PullbackModule.congr hi M))))) z =
    D.matrixCompEquiv 1 C x z
  rw [show D.matrixCompEquiv 1 C x z =
    PullbackModule.tmul (D.iMap x) (ι (q : P)) (1 : M) from
    (matrixCompEquiv_line_generator D C x).trans (by rw [hC])]
  simp only [z, e, LinearEquiv.trans_apply, PullbackModule.congr_symm, PullbackModule.congr_tmul,
    PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def, map_smul]
  rw [piEquiv_line_generator s, piEquiv_symm_line_generator i, PullbackModule.tmul_smul,
    one_mul, PullbackModule.compEquiv_tmul i ι _ 1 (1 : M), map_one, mul_one,
    PullbackModule.congr_tmul]

-- Construct all comparisons over the unpunctured discs, then localize their entries.
private theorem integralPerturbationMatrices (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (plus : ∀ y : PunctureIndex F H, FixedDivisionDisc G y.v y.w R (y.level + 1)) :
    let D := fixedShtukaDiagram G (DualNumber R)
    let fₓ (y : PunctureIndex F H) :=
      FixedPuncturedDisc.baseChange G y.v y.w R (y.level + 1) (dualNumberIncl F R)
    let eps : FixedGlobalDisc F H (DualNumber R) :=
      Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))
        (TrivSqZeroExt.inr (1 : R))
    let a (y : PunctureIndex F H) :=
      algebraMap (FixedDivisionDisc G y.v y.w R (y.level + 1))
        (FixedPuncturedDisc G y.v y.w R (y.level + 1)) (plus y)
    ∃ C : D.GLProd 1, (∀ y, plus y = 0 → C y = 1) ∧
      (∀ y, (C y : Matrix (Fin 1) (Fin 1) _) 0 0 = 1 + D.iMap y eps * fₓ y (a y)) ∧
      ∀ y, FixedShtuka.IdentifiesLattices ((D.actionToModuli 1).obj ⟨C⟩) y := by
  intro D fₓ eps a
  let epsilon : DualNumber R := TrivSqZeroExt.inr 1
  let P (y : PunctureIndex F H) := FixedDivisionDisc G y.v y.w R (y.level + 1)
  let Pε (y : PunctureIndex F H) := FixedDivisionDisc G y.v y.w (DualNumber R) (y.level + 1)
  let Qε (y : PunctureIndex F H) := FixedPuncturedDisc G y.v y.w (DualNumber R) (y.level + 1)
  let φ (y : PunctureIndex F H) : P y →+* Pε y :=
    FixedDivisionDisc.baseChange G y.v y.w R (y.level + 1) (dualNumberIncl F R)
  let η (y : PunctureIndex F H) : DualNumber R →+* Pε y :=
    FixedDivisionDisc.fromParam G y.v y.w (DualNumber R) (y.level + 1)
  let t (y : PunctureIndex F H) := η y epsilon * φ y (plus y)
  have ht (y : PunctureIndex F H) : t y * t y = 0 := by
    have hsq : epsilon * epsilon = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
    have hη : η y epsilon * η y epsilon = 0 := by rw [← map_mul, hsq, map_zero]
    dsimp only [t]
    rw [mul_mul_mul_comm, hη, zero_mul]
  have hn (y : PunctureIndex F H) : IsNilpotent (t y) := ⟨2, by rw [pow_two, ht]⟩
  let q (y : PunctureIndex F H) := (hn y).isUnit_one_add.unit
  let C : D.GLProd 1 := fun y => Units.map (Matrix.scalar (Fin 1)).toMonoidHom
    (Units.map (algebraMap (Pε y) (Qε y)).toMonoidHom (q y))
  have hCt (y : PunctureIndex F H) :
      (C y : Matrix (Fin 1) (Fin 1) (Qε y)) 0 0 = 1 + algebraMap (Pε y) (Qε y) (t y) := by
    change Matrix.scalar (Fin 1) (algebraMap (Pε y) (Qε y) (1 + t y)) 0 0 = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_add, map_one]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro y hy
    have hty : t y = 0 := by simp only [t, hy, map_zero, mul_zero]
    have hq : q y = 1 := Units.ext (by
      change 1 + t y = 1
      rw [hty, add_zero])
    simp only [C, hq, map_one]
  · intro y
    have hparam : D.iMap y eps = algebraMap (Pε y) (Qε y) (η y epsilon) :=
      (fixedDiagram_legs_param G (DualNumber R) y epsilon).2
    have hchange : fₓ y (a y) = algebraMap (Pε y) (Qε y) (φ y (plus y)) :=
      FixedPuncturedDisc.baseChange_algebraMap G y.v y.w R (y.level + 1) (dualNumberIncl F R) _
    rw [hCt, hparam, hchange]
    exact congrArg (1 + ·) (map_mul (algebraMap (Pε y) (Qε y)) (η y epsilon) (φ y (plus y)))
  · intro y
    refine fixedScalarLine_lattices G (DualNumber R) y (q y) C ?_
    rw [hCt]
    change _ = algebraMap (Pε y) (Qε y) (1 + t y)
    rw [map_add, map_one]

private theorem fixedGlobal_retract (F H : Type*) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (z : FixedGlobalDisc F H R) :
    FixedGlobalDisc.baseChange F H (dualNumberProj F R)
      (FixedGlobalDisc.baseChange F H (dualNumberIncl F R) z) = z := by
  rw [← RingHom.comp_apply, ← FixedGlobalDisc.baseChange_comp, dualNumberProj_comp_incl]
  exact DFunLike.congr_fun (Algebra.TensorProduct.map_id (R := 𝓞 F) (S := 𝓞 F)
    (A := PowerSeries (𝓞 H)) (B := R)) z

end

section MarkedTangent

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

/-- Paper: Complete IV.2.2.4, p. 415. The comparison `1 + ε b` on one puncture,
with unit comparisons elsewhere and standard-basis reduction, identifies the lattices at
every puncture. Proposition IV.2.2.3.1 sends this marked lift to the class of the
single-puncture endomorphism family. -/
theorem singlePunctureMarked (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    let D := fixedShtukaDiagram G (DualNumber R)
    let red := FixedShtuka.pullback.{u, u, u, u, u} G (dualNumberProj F R) 1
    let f₀ := FixedGlobalDisc.baseChange F H (dualNumberIncl F R)
    let fₓ (x : PunctureIndex F H) :=
      FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) (dualNumberIncl F R)
    let eps : FixedGlobalDisc F H (DualNumber R) :=
      Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := PowerSeries (𝓞 H))
        (TrivSqZeroExt.inr (1 : R))
    let X := fixedTrivialLine G R
    let e := Classical.choose (fixedShtuka_firstOrder_H1.{u, u, u, u} G R 1 X)
    ∀ (x : PunctureIndex F H) (b : FixedDivisionDisc G x.v x.w R (x.level + 1)),
      ∃ (C : D.GLProd 1) (ρ : red.obj ((D.actionToModuli 1).obj ⟨C⟩) ⟶ X),
        let L := (D.actionToModuli 1).obj ⟨C⟩
        let θ : L.obj.carrier ≃ₗ[FixedGlobalDisc F H (DualNumber R)]
            PullbackModule f₀ X.obj.carrier := (PullbackModule.piEquiv f₀ 1).symm
        (∀ y, y ≠ x → C y = 1) ∧
        ((C x : Matrix (Fin 1) (Fin 1) _) 0 0 =
          1 + fixedPuncturedParamMap G (DualNumber R) x (TrivSqZeroExt.inr (1 : R)) *
            algebraMap (FixedDivisionDisc G x.v x.w (DualNumber R) (x.level + 1))
              (FixedPuncturedDisc G x.v x.w (DualNumber R) (x.level + 1))
              (FixedDivisionDisc.baseChange G x.v x.w R (x.level + 1) (dualNumberIncl F R) b)) ∧
        ρ.hom = PullbackModule.piEquiv (FixedGlobalDisc.baseChange F H (dualNumberProj F R)) 1 ∧
        (∀ y, FixedShtuka.IdentifiesLattices L y) ∧
        ModuliDiagram.IsPerturbation (D₁ := fixedShtukaDiagram G R) (D₂ := D) f₀ fₓ
          (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl F R))
          (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl F R))
          eps X L θ (singlePunctureEnd G R x b) ∧
        e (Quotient.mk (FirstOrderLift.setoid red X) ⟨L, ρ⟩) =
          singlePunctureDeformationMap G R x b := by
  classical
  intro D red f₀ fₓ eps X e x b
  let D₀ := fixedShtukaDiagram G R
  let p₀ := FixedGlobalDisc.baseChange F H (dualNumberProj F R)
  let pₓ (y : PunctureIndex F H) :=
    FixedPuncturedDisc.baseChange G y.v y.w (DualNumber R) (y.level + 1) (dualNumberProj F R)
  let P (y : PunctureIndex F H) := FixedDivisionDisc G y.v y.w R (y.level + 1)
  let Q (y : PunctureIndex F H) := FixedPuncturedDisc G y.v y.w R (y.level + 1)
  let plus (y : PunctureIndex F H) : P y := if h : y = x then h ▸ b else 0
  let a (y : PunctureIndex F H) : Q y := algebraMap (P y) (Q y) (plus y)
  have ha : ∀ y, singlePunctureEnd G R x b y = a y • LinearMap.id := by
    intro y
    by_cases hy : y = x
    · subst y
      simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, a, plus, dite_true]
      rfl
    · simp only [singlePunctureEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, a, plus,
        dite_eq_right hy, map_zero, zero_smul]
  obtain ⟨C, hone, hC, hlat⟩ := integralPerturbationMatrices G R plus
  have hp₀ : p₀ eps = 0 := by
    change (1 : PowerSeries (𝓞 H)) ⊗ₜ[𝓞 F] (0 : R) = 0
    exact TensorProduct.tmul_zero _ _
  have hred (y : PunctureIndex F H) : pₓ y ((C y : Matrix (Fin 1) (Fin 1) _) 0 0) = 1 := by
    have h := RingHom.congr_fun (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj F R) y) eps
    change pₓ y (D.iMap y eps) = D₀.iMap y (p₀ eps) at h
    rw [hC, map_add, map_one, map_mul, h, hp₀, map_zero, zero_mul, add_zero]
  let ρ := reduceScalarLine (D₁ := D) (D₂ := D₀) p₀ pₓ
    (fixedPuncturedDisc_baseChange_comm_i G (dualNumberProj F R))
    (fixedPuncturedDisc_baseChange_comm_s G (dualNumberProj F R)) C hred
  have hpert : ModuliDiagram.IsPerturbation (D₁ := D₀) (D₂ := D) f₀ fₓ
      (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl F R))
      (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl F R)) eps X
        ((D.actionToModuli 1).obj ⟨C⟩) (PullbackModule.piEquiv f₀ 1).symm
        (singlePunctureEnd G R x b) := by
    rw [funext ha]
    exact linePerturbation f₀ fₓ
      (fixedPuncturedDisc_baseChange_comm_i G (dualNumberIncl F R))
      (fixedPuncturedDisc_baseChange_comm_s G (dualNumberIncl F R)) eps C a hC
  refine ⟨C, ρ, ?_, ?_, rfl, hlat, hpert, ?_⟩
  · exact fun y hy => hone y (by simp only [plus, dite_eq_right hy])
  · refine (hC x).trans (congrArg (1 + ·) (congrArg₂ (· * ·) ?_ ?_))
    · exact (fixedDiagram_legs_param G (DualNumber R) x (TrivSqZeroExt.inr (1 : R))).2
    · have hplus : plus x = b := by simp only [plus, dite_true]
      rw [← hplus]
      exact FixedPuncturedDisc.baseChange_algebraMap G x.v x.w R (x.level + 1)
        (dualNumberIncl F R) (plus x)
  · exact (Classical.choose_spec (fixedShtuka_firstOrder_H1.{u, u, u, u} G R 1 X))
      ⟨_, ρ⟩ (PullbackModule.piEquiv f₀ 1).symm (singlePunctureEnd G R x b)
      (piEquiv_retract f₀ p₀ (fixedGlobal_retract F H R)) hpert

/-- Paper: Complete IV.2.2.4, pp. 415–416. At any finite field extension of the base field,
the single-puncture deformation map is a linear injection for the canonical scalar actions. -/
theorem singlePunctureLinear (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K] (x : PunctureIndex F H) :
    letI := (FixedDivisionDisc.fromParam G x.v x.w K (x.level + 1)).toAlgebra
    letI := fixedDeformationH1Module G K
    ∃ L : FixedDivisionDisc G x.v x.w K (x.level + 1) →ₗ[K]
        (fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K),
      Function.Injective L ∧ ∀ b, L b = singlePunctureDeformationMap G K x b := by
  exact ⟨singlePunctureLinearMap G K x, singlePunctureDeformationMap_injective G K x,
    fun _ => rfl⟩

end MarkedTangent

/-- Paper: Complete IV.2.2.4, p. 416. For every puncture `(v, w, j)`, the `F`-vector space
`P^+_{w, j+1, A}` is infinite-dimensional over `F`. -/
theorem divisionDisc_not_finite_over_baseField (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI : Algebra F (DivisionDisc G v w (𝓞 F) (j + 1)) :=
      (divisionDiscBaseFieldMap G hw (j + 1)).toAlgebra
    ¬ Module.Finite F (DivisionDisc G v w (𝓞 F) (j + 1)) := by
  intro hfinite
  let D := DivisionDisc G v w (𝓞 F) (j + 1)
  let : IsDomain D := divisionDisc_isDomain G hw (j + 1)
  let : Algebra F D := (divisionDiscBaseFieldMap G hw (j + 1)).toAlgebra
  let : Module.Finite F D := hfinite
  let t := divisionFactorDisc G v w (𝓞 F) (j + 1)
  have ht : Irreducible t := divisionFactorDisc_irreducible G hw (j + 1)
  let μ : D →ₗ[F] D := LinearMap.mulLeft F t
  have hμ : Function.Injective μ := mul_right_injective₀ ht.ne_zero
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.mp hμ) 1
  exact ht.not_isUnit (IsUnit.of_mul_eq_one b hb)

section

private theorem finite_of_tensor_embedding {F K D P : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing D] [Algebra F D] [CommRing P] [Algebra F P] [Module.Finite F P]
    {ℓ : D ⊗[F] K →ₐ[F] P} (hℓ : Function.Injective ℓ) : Module.Finite F D := by
  let ι : D →ₐ[F] D ⊗[F] K := Algebra.TensorProduct.includeLeft
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeLeft_injective (RingHom.injective (algebraMap F K))
  exact Module.Finite.of_injective (ℓ.comp ι).toLinearMap (hℓ.comp hι)

end

/-- Paper: Complete IV.2.2.4, pp. 415–416. Linear obstruction at the trivial line with all
local orders zero. For every finite extension `K / F` and puncture `x₀`, any `K`-subspace
`W` of the tangent space `H^1` of the trivial line that contains the single-puncture classes
`singlePunctureDeformationMap G K x₀` admits no linear surjection from a finite-dimensional
`K`-vector space. This is the linear obstruction used in the paper's argument with a smooth
atlas to rule out local finite type as an algebraic stack over `F`. -/
theorem fixedTrivialLine_zeroOrder_no_finite_surjection (G : IntegralModel c)
    (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra (𝓞 F) K]
    [IsScalarTower (𝓞 F) F K] (x₀ : PunctureIndex F H) :
    letI : Module K ((fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K)) :=
      fixedDeformationH1Module G K
    ∀ (W : Submodule K ((fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K))),
      (∀ b : FixedDivisionDisc G x₀.v x₀.w K (x₀.level + 1),
        singlePunctureDeformationMap G K x₀ b ∈ W) →
      ∀ (T : Type*) [AddCommGroup T] [Module K T] [Module.Finite K T]
        (π : T →ₗ[K] W), ¬ Function.Surjective π := by
  intro W hW T _ _ _ π hπ
  let P := FixedDivisionDisc G x₀.v x₀.w K (x₀.level + 1)
  let fromParam := FixedDivisionDisc.fromParam G x₀.v x₀.w K (x₀.level + 1)
  let : Module K ((fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K)) :=
    fixedDeformationH1Module G K
  let : Algebra K P := fromParam.toAlgebra
  let L := (singlePunctureLinearMap G K x₀).codRestrict W hW
  have hL : Function.Injective L := fun _ _ h =>
    singlePunctureDeformationMap_injective G K x₀ (congrArg Subtype.val h)
  let : Module.Finite K W := Module.Finite.of_surjective π hπ
  let : Module.Finite K P := Module.Finite.of_injective L hL
  -- Restrict scalars to F and use the embedding of the base disc via d ↦ d ⊗ 1.
  let : Algebra F P := (fromParam.comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K P := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite F P := Module.Finite.trans K P
  let : Algebra F (DivisionDisc G x₀.v x₀.w (𝓞 F) (x₀.level + 1)) :=
    (divisionDiscBaseFieldMap G x₀.liesOver (x₀.level + 1)).toAlgebra
  have h := fixedDivisionDisc_finiteExt_bijective G x₀.liesOver (x₀.level + 1) K
  exact divisionDisc_not_finite_over_baseField G x₀.liesOver x₀.level
    (finite_of_tensor_embedding (K := K) (P := P) h.injective)

/-- Paper: Complete IV.2.2.4, p. 416. A tangent map from a finite-dimensional space
cannot contain the single-puncture classes in its image. -/
theorem fixedTrivialLine_zeroOrder_not_in_range (G : IntegralModel c)
    (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra (𝓞 F) K]
    [IsScalarTower (𝓞 F) F K] (x : PunctureIndex F H) :
    letI := fixedDeformationH1Module G K
    ∀ (T : Type*) [AddCommGroup T] [Module K T] [Module.Finite K T]
      (π : T →ₗ[K] (fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K)),
      ¬ ∀ b, singlePunctureDeformationMap G K x b ∈ LinearMap.range π := by
  intro T _ _ _ π h
  let : Module K ((fixedShtukaDiagram G K).DeformationH1 (fixedTrivialLine G K)) :=
    fixedDeformationH1Module G K
  exact fixedTrivialLine_zeroOrder_no_finite_surjection G K x (LinearMap.range π) h
    T π.rangeRestrict π.surjective_rangeRestrict

-- TODO(later): For a smooth locally finite type atlas of the zero-order stack, choose a point
-- over the trivial line after a finite field extension and identify the differential of the
-- atlas with a finite-dimensional linear map whose image contains the marked classes above.

end FiniteTypeObstruction

end Masullo.PartIV.Shtukas
