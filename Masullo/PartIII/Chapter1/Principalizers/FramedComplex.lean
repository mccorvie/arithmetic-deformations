module

public import Masullo.PartIII.Chapter1.Principalizers.Coherence
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartIII.Chapter1.Principalizers.FramedComplex_Imports

/-! Complete, Part III, Chapter 1.

ADIII v1, §2.1–2.2. The coefficient tower, the framed complex, right cosets
and the simultaneous transfer identity through Definition 2.10. Abelianizations carry their multiplicative law except inside additive modules. -/

public section

noncomputable section

namespace Masullo.ADIII

section HilbertLayersHelpers

open NumberField IsDedekindDomain

/-- A prime with a degree-one prime in the Hilbert field of an extension is principal downstairs
and hence splits completely in the Hilbert field of the base. -/
private theorem hilbertLayers_splits {K L E D : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field E] [NumberField E] [Field D] [NumberField D] [Algebra K L]
    [Algebra K E] [Algebra L D]
    [Algebra K D] [IsScalarTower K L D] (e : Ground K E) (e' : Ground L D)
    (v : HeightOneSpectrum (𝓞 K))
    (h : ∃ w : HeightOneSpectrum (𝓞 D), w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    (v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E := by
  obtain ⟨w, rfl, hdeg⟩ := h
  have := e.abelian
  have := e'.abelian
  let P : HeightOneSpectrum (𝓞 L) := w.under (𝓞 L)
  have hwP : w.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  have hPv : P.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
    ⟨(Ideal.under_under w.asIdeal).symm⟩
  have htower := Ideal.inertiaDeg_tower (R := 𝓞 K) (q := P.asIdeal) (r := w.asIdeal)
  rw [hdeg] at htower
  have hP1 : P.asIdeal.inertiaDeg (𝓞 K) = 1 := Nat.eq_one_of_mul_eq_one_right htower.symm
  have hw1 : w.asIdeal.inertiaDeg (𝓞 L) = 1 := Nat.eq_one_of_mul_eq_one_left htower.symm
  -- the prime of `L` below `w` is principal
  have hurD : ∀ (Q : Ideal (𝓞 D)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 L) Q := fun Q _ _ ↦
    e'.unramified ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩
  have hmem : P ∈ Chebotarev.frobeniusPrimeSet L D (ConjClasses.mk 1) :=
    (Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one hurD w.asIdeal).2 hw1
  obtain ⟨Q, hQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hmem
  have hQP : (Q : Ideal (𝓞 D)).LiesOver P.asIdeal := Q.2.2
  have hQprime : (Q : Ideal (𝓞 D)).IsPrime := Q.2.1
  let wQ : HeightOneSpectrum (𝓞 D) :=
    ⟨Q, hQprime, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot (Q : Ideal (𝓞 D))⟩
  have hfrobD : IsArithFrobAt (𝓞 L) (e'.artin (ClassGroup.mk0 (primeIdeal P))) (Q : Ideal (𝓞 D)) :=
    e'.arithmetic P wQ hQP
  have hunr : Algebra.IsUnramifiedAt (𝓞 L) (Q : Ideal (𝓞 D)) := e'.unramified wQ
  have hartD : e'.artin (ClassGroup.mk0 (primeIdeal P)) = 1 :=
    isArithFrobAt_eq_of_isUnramifiedAt hfrobD hQ
  have hclsP : ClassGroup.mk0 (primeIdeal P) = 1 := (map_eq_one_iff _ e'.artin.injective).1 hartD
  have hprinP : P.asIdeal.IsPrincipal := (ClassGroup.mk0_eq_one_iff _).1 hclsP
  -- its norm is the prime `v`, which is therefore principal
  have hPmax : P.asIdeal.IsMaximal := P.isMaximal
  have hvmax : (w.under (𝓞 K)).asIdeal.IsMaximal := (w.under (𝓞 K)).isMaximal
  have hnorm := Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal (w.under (𝓞 K)).asIdeal
  rw [hP1, pow_one, ← Ideal.span_singleton_generator P.asIdeal, Ideal.relNorm_singleton] at hnorm
  have hclsv : ClassGroup.mk0 (primeIdeal (w.under (𝓞 K))) = 1 :=
    (ClassGroup.mk0_eq_one_iff _).2 ⟨⟨_, hnorm.symm⟩⟩
  -- so the Artin symbol of `v` in `E` is trivial
  have hurE : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver (w.under (𝓞 K)).asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    e.unramified ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot Q⟩
  obtain ⟨R, hR, hRover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (w.under (𝓞 K)).asIdeal
  let wR : HeightOneSpectrum (𝓞 E) :=
    ⟨R, hR.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot R⟩
  have hfrobE : IsArithFrobAt (𝓞 K) (e.artin (ClassGroup.mk0 (primeIdeal (w.under (𝓞 K))))) R :=
    e.arithmetic (w.under (𝓞 K)) wR hRover
  rw [hclsv, map_one] at hfrobE
  exact Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.1
    (Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hurE R hfrobE)

/-- An intermediate field regarded over a smaller intermediate field, with the inclusion algebra. -/
private def extendScalarsAlgEquiv {H Ω : Type*} [Field H] [Field Ω] [Algebra H Ω]
    {K E : IntermediateField H Ω} (h : K ≤ E) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    E ≃ₐ[K] IntermediateField.extendScalars h :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  AlgEquiv.ofCommutes
    ({toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl } : E ≃+* IntermediateField.extendScalars h) fun _ ↦ rfl

end HilbertLayersHelpers

section CoefficientTower

open NumberField

variable {H : Type*} [Field H] [baseNumberField : NumberField H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [closureField : IsAlgClosure H Ω]
include baseNumberField closureField

/-- Paper: Complete §III.1.3.1. The ordinary Hilbert fields in a fixed algebraic closure
are nested under base extension, including the real-place splitting condition. -/
theorem hilbertLayers_mono (K L E D : IntermediateField H Ω) (hKL : K ≤ L) (hKE : K ≤ E)
    (hLD : L ≤ D) [NumberField K] [NumberField L] [NumberField E] [NumberField D]
    (e : letI := (IntermediateField.inclusion hKE).toRingHom.toAlgebra
         Ground K E)
    (e' : letI := (IntermediateField.inclusion hLD).toRingHom.toAlgebra
          Ground L D) : E ≤ D := by
  have hKD : K ≤ D := hKL.trans hLD
  let algKE : Algebra K E := (IntermediateField.inclusion hKE).toRingHom.toAlgebra
  let algLD : Algebra L D := (IntermediateField.inclusion hLD).toRingHom.toAlgebra
  let algKL : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let algKD : Algebra K D := (IntermediateField.inclusion hKD).toRingHom.toAlgebra
  have : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fE := extendScalarsAlgEquiv hKE
  let fD := extendScalarsAlgEquiv hKD
  have : NumberField (IntermediateField.extendScalars hKE) :=
    NumberField.of_ringEquiv _ _ fE.toRingEquiv
  have : NumberField (IntermediateField.extendScalars hKD) :=
    NumberField.of_ringEquiv _ _ fD.toRingEquiv
  have := e.abelian
  have : Normal K (IntermediateField.extendScalars hKE) := Normal.of_algEquiv fE
  rw [← IntermediateField.extendScalars_le_extendScalars_iff hKE hKD,
    IntermediateField.le_iff_eventually_exists_inertiaDeg_eq_one_imp_splitCompletely]
  refine Filter.Eventually.of_forall fun v hv ↦ ?_
  rw [fD.exists_inertiaDeg_eq_congr] at hv
  rw [Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv fE),
    ← fE.toLinearEquiv.finrank_eq]
  exact hilbertLayers_splits e e' v hv

/-- Paper: Complete §III.1.3.1. Modulo uᵐ all coefficients of an integral point-ring element
already occur in one finite ordinary Hilbert layer. The layer may depend on m.
Together with coefficient inclusions this describes the completed point ring before (2.1.8). -/
theorem hilbertLayers_truncatedCoefficients (m : ℕ) (a : Fin m → integralClosure ℤ Ω) :
    ∃ (K E : IntermediateField H Ω) (h : K ≤ E) (_ : NumberField K) (_ : NumberField E),
      letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Nonempty (Ground K E) ∧ ∃ b : Fin m → 𝓞 E, ∀ i, ((b i : E) : Ω) = (a i : Ω) := by
  let S := Set.range fun i ↦ (a i : Ω)
  let K := IntermediateField.adjoin H S
  have : Finite S := Set.finite_range _
  have : FiniteDimensional H K := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField K := NumberField.of_module_finite H K
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H
  obtain ⟨L, hL, d⟩ := exists_hilbertLayer K Ω
  let E := L.restrictScalars H
  have h : K ≤ E := fun x hx ↦ L.algebraMap_mem (⟨x, hx⟩ : K)
  let x (i : Fin m) : E := ⟨a i, h (IntermediateField.subset_adjoin H S ⟨i, rfl⟩)⟩
  have hx (i : Fin m) : IsIntegral ℤ (x i) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := Ω)).mp (a i).property
  exact ⟨K, E, h, inferInstance, hL, d, fun i ↦ ⟨x i, hx i⟩, fun _ ↦ rfl⟩

end CoefficientTower

section Framed

open NumberField IsDedekindDomain

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete §III.1.3.1. The quotient [a](u)/u on the integral formal module, obtained
by shifting coefficients since [a](0) = 0. At a natural number n this is sₙ. -/
@[expose] def IntegralModel.scalarQuotient (a : 𝓞 F) : PowerSeries (𝓞 H) :=
  PowerSeries.mk fun j ↦ PowerSeries.coeff (j+1) (M.action.act a).toPowerSeries

/-- Paper: Complete §III.1.3.1. Multiplying the quotient by u recovers the scalar series,
and its constant coefficient is the tangent scalar. -/
theorem IntegralModel.scalarQuotient_spec (a : 𝓞 F) :
    PowerSeries.X * M.scalarQuotient a = (M.action.act a).toPowerSeries ∧
      (M.scalarQuotient a).constantCoeff = algebraMap (𝓞 F) (𝓞 H) a := by
  constructor
  · apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (M.action.act a).zero_constantCoeff]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, IntegralModel.scalarQuotient, PowerSeries.coeff_mk]
  · rw [IntegralModel.scalarQuotient, PowerSeries.constantCoeff_mk, M.action.coeff_one_act]

/-- Paper: Complete §III.1.3.1. The formal factorial is the product s₁⋯sₙ, including 0! = 1. -/
@[expose] def IntegralModel.framedFactorial (n : ℕ) : PowerSeries (𝓞 H) :=
  ∏ i ∈ Finset.range n, M.scalarQuotient (i + 1 : ℕ)

/-- Paper: Complete §III.1.3.1. Differential of the framed polynomial line, in the dx basis,
over its power-series coefficient ring. -/
@[expose] def IntegralModel.framedLineDerivative (f : Polynomial (PowerSeries (𝓞 H))) :
    Polynomial (PowerSeries (𝓞 H)) :=
  f.sum fun n a ↦ Polynomial.monomial (n-1) (a * M.scalarQuotient n)

/-- Paper: Complete §III.1.3.1. On setting u = 0 the differential on polynomials is the
ordinary de Rham differential. The d = 0 complex has just the coefficient ring. -/
theorem IntegralModel.framedLine_specialFiber (f : Polynomial (PowerSeries (𝓞 H))) :
    (M.framedLineDerivative f).map PowerSeries.constantCoeff =
      Polynomial.derivative (f.map PowerSeries.constantCoeff) := by
  rw [Polynomial.derivative_map, IntegralModel.framedLineDerivative, Polynomial.derivative_apply]
  simp only [Polynomial.sum, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.map_monomial, map_mul, (M.scalarQuotient_spec _).2, map_natCast]

section ScalarSubstitution

private theorem scalarQuotient_zero : M.scalarQuotient 0 = 0 := by
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec 0).1, M.action.act_zero, mul_zero]

private theorem scalarQuotient_one : M.scalarQuotient 1 = 1 := by
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec 1).1, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
    mul_one]

private theorem scalarSubst_mul (a b : 𝓞 F) (f : PowerSeries (𝓞 H)) :
    PowerSeries.subst (M.action.act (a*b)).toPowerSeries f =
      PowerSeries.subst (M.action.act a).toPowerSeries
        (PowerSeries.subst (M.action.act b).toPowerSeries f) := by
  rw [mul_comm a b, M.action.act_mul, TauCeti.FormalGroupHom.comp_toPowerSeries,
    PowerSeries.subst_comp_subst_apply (M.action.act b).hasSubst (M.action.act a).hasSubst]

private theorem scalarQuotient_mul (a b : 𝓞 F) :
    M.scalarQuotient (a*b) =
      M.scalarQuotient a * (M.scalarQuotient b).subst (M.action.act a).toPowerSeries := by
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec (a*b)).1, mul_comm a b, M.action.act_mul,
    TauCeti.FormalGroupHom.comp_toPowerSeries, ← (M.scalarQuotient_spec b).1,
    PowerSeries.subst_mul (M.action.act a).hasSubst, PowerSeries.subst_X (M.action.act a).hasSubst,
    ← (M.scalarQuotient_spec a).1, mul_assoc]

private theorem scalarQuotient_subst_comm (a b : 𝓞 F) :
    (M.scalarQuotient b).subst (M.action.act a).toPowerSeries * M.scalarQuotient a =
      M.scalarQuotient b * (M.scalarQuotient a).subst (M.action.act b).toPowerSeries := by
  rw [mul_comm, ← scalarQuotient_mul, ← scalarQuotient_mul, mul_comm]

private def polynomialCoefficientMap {S : Type*} [CommRing S] (e : ℕ → ℕ)
    (φ : ℕ → S →+ S) : Polynomial S →+ Polynomial S where
  toFun p := p.sum fun n a ↦ Polynomial.monomial (e n) (φ n a)
  map_zero' := Polynomial.sum_zero_index _
  map_add' p q := Polynomial.sum_add_index _ _ _
    (fun _ ↦ by rw [map_zero, map_zero])
    (fun _ _ _ ↦ by rw [map_add, map_add])

private theorem polynomialCoefficientMap_monomial {S : Type*} [CommRing S]
    (e : ℕ → ℕ) (φ : ℕ → S →+ S) (i : ℕ) (b : S) :
    polynomialCoefficientMap e φ (Polynomial.monomial i b) =
      Polynomial.monomial (e i) (φ i b) :=
  Polynomial.sum_monomial_index b (fun j a ↦ Polynomial.monomial (e j) (φ j a))
    (by rw [map_zero, map_zero])

end ScalarSubstitution

/-- Paper: Complete §III.1.3.1. On the framed line the unit substitution and the action on
xⁿ⁻¹ dx satisfy the cochain equation. kₐ and its substitution at [n] are both units,
so their quotient in the multiplier on forms is defined integrally. -/
theorem IntegralModel.framedUnitSubstitution :
    ∃ Φ : (𝓞 F)ˣ → Polynomial (PowerSeries (𝓞 H)) →+ Polynomial (PowerSeries (𝓞 H)),
      (∀ (a : (𝓞 F)ˣ) (i : ℕ) (b : PowerSeries (𝓞 H)),
        let u := (M.action.act a).toPowerSeries
        let k := M.scalarQuotient a
        let n := i+1
        let t := k.subst (M.action.act n).toPowerSeries
        IsUnit k ∧ IsUnit t ∧ (M.scalarQuotient n).subst u * k = M.scalarQuotient n * t ∧
          Polynomial.C t * Φ a (Polynomial.monomial i b) = Polynomial.monomial i (b.subst u * k)) ∧
      (∀ a f, Φ a (M.framedLineDerivative f) = M.framedLineDerivative
        (f.sum fun i b ↦ Polynomial.monomial i (b.subst (M.action.act a).toPowerSeries))) ∧
      ∀ a b f, Φ (a*b) f = Φ a (Φ b f) := by
  let S := PowerSeries (𝓞 H)
  let sub (a : 𝓞 F) : S →+* S := (PowerSeries.substAlgHom (M.action.act a).hasSubst).toRingHom
  have hsub (a : 𝓞 F) (b : S) :
      sub a b = b.subst (M.action.act a).toPowerSeries :=
    congrFun (PowerSeries.coe_substAlgHom (M.action.act a).hasSubst) b
  let σ (a : 𝓞 F) : Sˣ →* Sˣ := Units.map (sub a).toMonoidHom
  have hσcoe (a : 𝓞 F) (v : Sˣ) : (σ a v : S) = sub a (v : S) := rfl
  have hu (a : (𝓞 F)ˣ) : IsUnit (M.scalarQuotient a) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, (M.scalarQuotient_spec _).2]
    exact a.isUnit.map (algebraMap (𝓞 F) (𝓞 H))
  let κ (a : (𝓞 F)ˣ) : Sˣ := (hu a).unit
  have hκ (a : (𝓞 F)ˣ) : (κ a : S) = M.scalarQuotient a := (hu a).unit_spec
  have hσ (n : ℕ) (a : (𝓞 F)ˣ) : (σ (n : 𝓞 F) (κ a) : S) =
      (M.scalarQuotient a).subst (M.action.act n).toPowerSeries := by
    simp only [hσcoe, hsub, hκ]
  have hcomp (a b : 𝓞 F) (v : S) : sub (a*b) v = sub a (sub b v) := by
    simp only [hsub, scalarSubst_mul]
  have hswap (a b : 𝓞 F) (v : Sˣ) : σ a (σ b v) = σ b (σ a v) := by
    apply Units.ext
    simp only [hσcoe, ← hcomp, mul_comm a b]
  have hκmul (a b : (𝓞 F)ˣ) : κ (a*b) = κ a * σ a (κ b) := by
    apply Units.ext
    simp only [Units.val_mul, hσcoe, hsub, hκ,
      scalarQuotient_mul]
  let μ (a : (𝓞 F)ˣ) (i : ℕ) : Sˣ := κ a / σ ((i+1 : ℕ) : 𝓞 F) (κ a)
  have hμmul (a b : (𝓞 F)ˣ) (i : ℕ) : μ (a*b) i = μ a i * σ a (μ b i) := by
    dsimp only [μ]
    rw [hκmul, map_mul, hswap, map_div, mul_div_mul_comm]
  have hμ (a : (𝓞 F)ˣ) (i : ℕ) :
      ((σ ((i+1 : ℕ) : 𝓞 F) (κ a) : Sˣ) : S) * (μ a i : S) = M.scalarQuotient a := by
    have h : σ ((i+1 : ℕ) : 𝓞 F) (κ a) * μ a i = κ a := by
      dsimp only [μ]
      rw [mul_comm, div_mul_cancel]
    rw [← hκ a, ← Units.val_mul, h]
  let Φ (a : (𝓞 F)ˣ) : Polynomial S →+ Polynomial S :=
    polynomialCoefficientMap id fun i ↦ (AddMonoidHom.mulRight (μ a i : S)).comp (sub a).toAddMonoidHom
  have hΦ (a : (𝓞 F)ˣ) (i : ℕ) (b : S) :
      Φ a (Polynomial.monomial i b) = Polynomial.monomial i (sub a b * (μ a i : S)) :=
    polynomialCoefficientMap_monomial _ _ _ _
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro a i b
    refine ⟨hu a, hσ (i+1) a ▸ (σ ((i+1 : ℕ) : 𝓞 F) (κ a)).isUnit, ?_, ?_⟩
    · exact scalarQuotient_subst_comm M a (i+1 : ℕ)
    · rw [hΦ, Polynomial.C_mul_monomial, ← hσ (i+1) a, ← hsub a b]
      congr 1
      rw [mul_left_comm, hμ]
  · intro a p
    let D : Polynomial S →+ Polynomial S :=
      polynomialCoefficientMap (· - 1) fun i ↦ AddMonoidHom.mulRight (M.scalarQuotient i)
    let functions : Polynomial S →+ Polynomial S :=
      polynomialCoefficientMap id fun _ ↦ (sub a).toAddMonoidHom
    have hF : functions p = p.sum fun i b ↦ Polynomial.monomial i
        (b.subst (M.action.act a).toPowerSeries) := by
      change (p.sum fun i b ↦ Polynomial.monomial i (sub a b)) = _
      simp only [hsub]
    have h : (Φ a).comp D = D.comp functions := by
      apply Polynomial.addHom_ext
      intro n b
      have hD (i : ℕ) (v : S) :
          D (Polynomial.monomial i v) = Polynomial.monomial (i-1) (v * M.scalarQuotient i) :=
        polynomialCoefficientMap_monomial _ _ _ _
      have hF' : functions (Polynomial.monomial n b) = Polynomial.monomial n (sub a b) :=
        polynomialCoefficientMap_monomial _ _ _ _
      simp only [AddMonoidHom.comp_apply, hD, hF']
      cases n with
      | zero =>
        simp only [Nat.cast_zero, scalarQuotient_zero, mul_zero, map_zero]
      | succ n =>
        rw [Nat.succ_sub_one, hΦ]
        apply congrArg (Polynomial.monomial n)
        rw [map_mul (sub a)]
        apply (σ ((n+1 : ℕ) : 𝓞 F) (κ a)).isUnit.mul_left_cancel
        have hs := scalarQuotient_subst_comm M a (n+1 : ℕ)
        rw [← hσ (n+1) a, ← hsub] at hs
        calc
          _ = sub a b * (sub a (M.scalarQuotient (n+1 : ℕ)) *
              (((σ ((n+1 : ℕ) : 𝓞 F) (κ a) : Sˣ) : S) * (μ a n : S))) := by ring
          _ = _ := by rw [hμ, hs]; ring
    rw [← hF]
    exact DFunLike.congr_fun h p
  · intro a b p
    have h : Φ (a*b) = (Φ a).comp (Φ b) := by
      apply Polynomial.addHom_ext
      intro i v
      simp only [AddMonoidHom.comp_apply, hΦ, hμmul, Units.val_mul, hσcoe,
        map_mul, hcomp, mul_assoc]
      congr 1
      ring
    exact DFunLike.congr_fun h p

/-- Paper: Complete §III.1.3.1. The r-th forward difference at zero of the coefficient of uʲ in sₙ. -/
@[expose] def IntegralModel.newtonCoeff (j r : ℕ) : 𝓞 H :=
  ∑ k ∈ Finset.range (r + 1), (-1) ^ (r-k) * (r.choose k : 𝓞 H) *
    PowerSeries.coeff j (M.scalarQuotient k)

section NewtonInterpolation

private theorem coeff_scaled_subst_polynomial {K : Type*} [Field K]
    (L U : PowerSeries K) (hL : L.constantCoeff = 0) (m : ℕ) (hm : 0 < m) :
    ∃ p : Polynomial K, p.natDegree ≤ m ∧ p.eval 0 = 0 ∧
      ∀ a : K, p.eval a = PowerSeries.coeff m (U.subst (a • L)) := by
  let b (r : ℕ) := PowerSeries.coeff r U * PowerSeries.coeff m (L ^ r)
  let p : Polynomial K := ∑ r ∈ Finset.range (m+1), Polynomial.monomial r (b r)
  have hdeg : p.natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  have heval (a : K) :
      p.eval a = ∑ r ∈ Finset.range (m+1), b r * a ^ r := by
    simp only [p, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  refine ⟨p, hdeg, ?_, fun a ↦ ?_⟩
  · rw [heval, Finset.sum_eq_zero]
    intro r _
    cases r with
    | zero => simp only [b, pow_zero, PowerSeries.coeff_one, ite_eq_right hm.ne', mul_zero,
        zero_mul]
    | succ r => rw [zero_pow r.succ_ne_zero, mul_zero]
  · have hs : (a • L).constantCoeff = 0 := by
      rw [PowerSeries.constantCoeff_smul, hL, smul_zero]
    rw [heval, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hs),
      finsum_eq_sum_of_support_subset (s := Finset.range (m+1))]
    · apply Finset.sum_congr rfl
      intro r _
      rw [smul_pow, PowerSeries.coeff_smul]
      simp only [b, smul_eq_mul]
      ring
    · intro r hr
      by_contra hn
      simp only [Finset.coe_range, Set.mem_Iio] at hn
      have hz := PowerSeries.nat_le_order_iff.mp
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r hs) m (by omega : m < r)
      exact hr (by dsimp only; rw [hz, smul_zero])

private theorem polynomial_newton_sum {K : Type*} [Field K] (p : Polynomial K)
    (d : ℕ) (hd : p.natDegree ≤ d) (hp : p.eval 0 = 0) (n : ℕ) :
    p.eval (n : K) =
      ∑ r ∈ Finset.Icc 1 d, (fwdDiff (1 : K))^[r] p.eval 0 * (n.choose r : K) := by
  let a (r : ℕ) := (fwdDiff (1 : K))^[r] p.eval 0 * (n.choose r : K)
  have hGreg : p.eval (n : K) = ∑ r ∈ Finset.range (n+1), a r := by
    simpa only [a, zero_add, nsmul_eq_mul, mul_one, mul_comm] using
      (shift_eq_sum_fwdDiff_iter (h := (1 : K)) p.eval n 0)
  rw [hGreg]
  have hn : Finset.range (n+1) ⊆ Finset.range (max n d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))
  have hI : Finset.Icc 1 d ⊆ Finset.range (max n d + 1) := by
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hr).2.trans (le_max_right _ _)))
  calc
    _ = ∑ r ∈ Finset.range (max n d + 1), a r := Finset.sum_subset (f := a) hn (by
      intro r _ hr
      have hnr : n < r := by rw [Finset.mem_range] at hr; omega
      simp only [a, Nat.choose_eq_zero_of_lt hnr, Nat.cast_zero, mul_zero])
    _ = _ := (Finset.sum_subset (f := a) hI (by
      intro r _ hr
      by_cases hr₀ : r = 0
      · subst r
        simp only [a, Function.iterate_zero, id_eq, hp, zero_mul]
      · have hdr : d < r := by rw [Finset.mem_Icc] at hr; omega
        have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hd.trans_lt hdr)) 0
        simp only [a, hzero, Pi.zero_apply, zero_mul])).symm

end NewtonInterpolation

/-- Paper: Complete §III.1.3.1. Each coefficient is a polynomial in n of degree at most j+1,
with zero value at zero and the printed integral binomial expansion on natural numbers. -/
theorem IntegralModel.newtonInterpolation (j : ℕ) :
    ∃ p : Polynomial H, p.natDegree ≤ j+1 ∧ p.eval 0 = 0 ∧
      ∀ n : ℕ, p.eval (n : H) = ((PowerSeries.coeff j (M.scalarQuotient n) : 𝓞 H) : H) ∧
        PowerSeries.coeff j (M.scalarQuotient n) =
          ∑ r ∈ Finset.Icc 1 (j+1), M.newtonCoeff j r * (n.choose r : 𝓞 H) := by
  let L := idealLog c
  let U := L.substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)
  obtain ⟨p, hdeg, hzero, heval⟩ :=
    coeff_scaled_subst_polynomial L U (idealLog_constantCoeff c) (j+1) (Nat.succ_pos j)
  have hp (n : ℕ) : p.eval (n : H) =
      algebraMap (𝓞 H) H (PowerSeries.coeff j (M.scalarQuotient n)) := by
    have hn : algebraMap (𝓞 F) H (n : 𝓞 F) = n := map_natCast _ _
    rw [heval, ← hn, ← scalarSeries, ← M.action_map, PowerSeries.coeff_map,
      IntegralModel.scalarQuotient, PowerSeries.coeff_mk]
  have hΔ (r : ℕ) :
      (fwdDiff (1 : H))^[r] p.eval 0 = algebraMap (𝓞 H) H (M.newtonCoeff j r) := by
    rw [fwdDiff_iter_eq_sum_shift, IntegralModel.newtonCoeff, map_sum]
    simp only [zero_add, Nat.smul_one_eq_cast, hp, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, map_mul, map_pow, map_neg, map_one,
      map_natCast]
  refine ⟨p, hdeg, hzero, fun n ↦ ⟨hp n, RingOfIntegers.coe_injective ?_⟩⟩
  rw [← hp n, polynomial_newton_sum p (j+1) hdeg hzero, map_sum]
  simp only [map_mul, map_natCast, hΔ]

variable {d : ℕ} {T : Type*} [CommRing T] [Algebra (𝓞 H) T]

/-- Paper: Complete §III.1.3.1. A Taylor lift on an étale frame specializes to the identity
on every element and translates the ith coordinate by z, fixing the others. -/
structure FrameTaylor (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T) where
  etale : f.toRingHom.Etale
  lift : Fin d → T →ₐ[𝓞 H] PowerSeries T
  origin (i a) : (lift i a).constantCoeff = a
  shift (i j) : lift i (f (MvPolynomial.X j)) =
    PowerSeries.C (f (MvPolynomial.X j)) + if i = j then PowerSeries.X else 0

section EtaleLifting

private theorem etale_adic_lift {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra A S] [Algebra.FormallyEtale A B]
    (J : Ideal S) [IsAdicComplete J S] (f : B →ₐ[A] S ⧸ J) :
    ∃! g : B →ₐ[A] S, (Ideal.Quotient.mkₐ A J).comp g = f := by
  have hfinite (n : ℕ) : ∃! g : B →ₐ[A] S ⧸ J ^ (n+1),
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_self n.succ_ne_zero)).comp g = f := by
    let hle : J ^ (n+1) ≤ J := Ideal.pow_le_self n.succ_ne_zero
    let q := Ideal.Quotient.factorₐ A hle
    have hnil : IsNilpotent (RingHom.ker q.toRingHom) := by
      refine ⟨n+1, ?_⟩
      change RingHom.ker (Ideal.Quotient.factor hle) ^ (n+1) = ⊥
      rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
    let g := Algebra.FormallySmooth.liftOfSurjective f q (Ideal.Quotient.factor_surjective hle) hnil
    have hg : q.comp g = f :=
      Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
    exact ⟨g, hg, fun g' hg' ↦
      Algebra.FormallyUnramified.lift_unique' q hnil g' g (hg'.trans hg.symm)⟩
  choose G hG huniq using hfinite
  simp only at hG huniq
  have htransition {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))).comp (G n) =
        G m := huniq m _ (by rw [← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp, hG n])
  let g (n : ℕ) : B →ₐ[A] S ⧸ J ^ n :=
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right n.le_succ)).comp (G n)
  have hg {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmn)).comp (g n) = g m := by
    dsimp only [g]
    rw [← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp, ← htransition hmn,
      ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp]
  refine ⟨IsAdicComplete.liftAlgHom J g hg, ?_, fun l hl ↦ ?_⟩
  · dsimp only
    rw [← Ideal.Quotient.factorₐ_comp_mk A (Ideal.pow_le_self one_ne_zero : J ^ 1 ≤ J),
      AlgHom.comp_assoc, IsAdicComplete.mkₐ_comp_liftAlgHom]
    dsimp only [g]
    rw [← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp, hG 1]
  · dsimp only at hl
    refine IsAdicComplete.algHom_ext J fun n ↦ ?_
    rw [IsAdicComplete.mkₐ_comp_liftAlgHom]
    have hn : (Ideal.Quotient.mkₐ A (J ^ (n+1))).comp l = G n :=
      huniq n _ (by rw [← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp_mk, hl])
    rw [← Ideal.Quotient.factorₐ_comp_mk A
      (Ideal.pow_le_pow_right n.le_succ : J ^ (n+1) ≤ J ^ n), AlgHom.comp_assoc, hn]

private theorem powerSeries_etale_lift {A B U : Type*} [CommRing A] [CommRing B] [CommRing U]
    (f : A →+* B) (hf : f.Etale) (g : A →+* PowerSeries U) (base : B →+* U)
    (h : PowerSeries.constantCoeff.comp g = base.comp f) :
    ∃! l : B →+* PowerSeries U, l.comp f = g ∧ PowerSeries.constantCoeff.comp l = base := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A (PowerSeries U) := g.toAlgebra
  let : Algebra A U := (PowerSeries.constantCoeff.comp g).toAlgebra
  let : Algebra.Etale A B := hf.toAlgebra
  let e : PowerSeries U →ₐ[A] U :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun _ ↦ rfl }
  let b : B →ₐ[A] U :=
    { toRingHom := base
      commutes' := fun a ↦ (RingHom.congr_fun h a).symm }
  let J := RingHom.ker e.toRingHom
  let : IsAdicComplete J (PowerSeries U) := by
    change IsAdicComplete (RingHom.ker (PowerSeries.constantCoeff (R := U))) (PowerSeries U)
    rw [RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff ⊥
  have he : Function.Surjective e := fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  let q := Ideal.quotientKerAlgEquivOfSurjective he
  have hq (x : PowerSeries U) : q (Ideal.Quotient.mkₐ A J x) = e x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk he x
  let f₀ := q.symm.toAlgHom.comp b
  have hred (l : B →ₐ[A] PowerSeries U) :
      (Ideal.Quotient.mkₐ A J).comp l = f₀ ↔ PowerSeries.constantCoeff.comp l.toRingHom = base := by
    constructor
    · intro hl
      ext x
      have h₁ := congrArg q (AlgHom.congr_fun hl x)
      exact (hq (l x)).symm.trans (h₁.trans (q.apply_symm_apply (b x)))
    · intro hl
      ext x
      apply q.injective
      exact (hq (l x)).trans
        ((RingHom.congr_fun hl x).trans (q.apply_symm_apply (b x)).symm)
  obtain ⟨l, hl, huniq⟩ := etale_adic_lift J f₀
  refine ⟨l.toRingHom, ⟨RingHom.ext l.commutes, (hred l).mp hl⟩, fun l' hl' ↦ ?_⟩
  let k : B →ₐ[A] PowerSeries U :=
    { toRingHom := l'
      commutes' := fun a ↦ RingHom.congr_fun hl'.1 a }
  exact congrArg AlgHom.toRingHom (huniq k ((hred k).mpr hl'.2))

end EtaleLifting

/-- Paper: Complete §III.1.3.1. Every étale frame has its unique tuple of Taylor lifts. -/
theorem frameTaylor_existsUnique (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T) (hf : f.toRingHom.Etale) :
    Nonempty (FrameTaylor f) ∧ Subsingleton (FrameTaylor f) := by
  classical
  let A := MvPolynomial (Fin d) (𝓞 H)
  let e : PowerSeries T →ₐ[𝓞 H] T :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r ↦ by
        rw [PowerSeries.algebraMap_apply]
        exact PowerSeries.constantCoeff_C _ }
  let shift (i j : Fin d) : PowerSeries T :=
    PowerSeries.C (f (MvPolynomial.X j)) + if i = j then PowerSeries.X else 0
  let g (i : Fin d) : A →ₐ[𝓞 H] PowerSeries T := MvPolynomial.aeval (shift i)
  have hg (i : Fin d) : e.comp (g i) = f := by
    apply MvPolynomial.algHom_ext
    intro j
    change PowerSeries.constantCoeff (MvPolynomial.aeval (shift i) (MvPolynomial.X j)) = _
    rw [MvPolynomial.aeval_X]
    simp only [shift, map_add, PowerSeries.constantCoeff_C, apply_ite
      (PowerSeries.constantCoeff (R := T)), PowerSeries.constantCoeff_X, map_zero, ite_self, add_zero]
  have hLift (i : Fin d) : ∃! l : T →+* PowerSeries T,
      l.comp f.toRingHom = (g i).toRingHom ∧
      PowerSeries.constantCoeff.comp l = RingHom.id T :=
    powerSeries_etale_lift f.toRingHom hf (g i).toRingHom (RingHom.id T)
      (congrArg AlgHom.toRingHom (hg i))
  choose L hL huniq using hLift
  let l (i : Fin d) : T →ₐ[𝓞 H] PowerSeries T :=
    { toRingHom := L i
      commutes' := fun r ↦ by
        have h := RingHom.congr_fun (hL i).1 (algebraMap (𝓞 H) A r)
        change (L i) (f (algebraMap (𝓞 H) A r)) = g i (algebraMap (𝓞 H) A r) at h
        rw [f.commutes, (g i).commutes] at h
        exact h }
  let t : FrameTaylor f :=
    { etale := hf
      lift := l
      origin := fun i a ↦ RingHom.congr_fun (hL i).2 a
      shift := fun i j ↦ (RingHom.congr_fun (hL i).1 (MvPolynomial.X j)).trans
        (MvPolynomial.aeval_X (shift i) j) }
  have hEq (s : FrameTaylor f) : s.lift = l := by
    funext i
    have hcomp : (s.lift i).comp f = g i := by
      apply MvPolynomial.algHom_ext
      intro j
      exact (s.shift i j).trans (MvPolynomial.aeval_X (shift i) j).symm
    exact AlgHom.ext (RingHom.congr_fun (huniq i _ ⟨congrArg AlgHom.toRingHom hcomp,
      RingHom.ext (s.origin i)⟩))
  have extLift (s s' : FrameTaylor f) (h : s.lift = s'.lift) : s = s' := by
    cases s
    cases s'
    cases h
    rfl
  exact ⟨⟨t⟩, ⟨fun s s' ↦ extLift s s' ((hEq s).trans (hEq s').symm)⟩⟩

/-- Paper: Complete §III.1.3.1. The integral operator Dᵢ on the u-adic coefficient series
of the framed algebra. Only finitely many Taylor coefficients enter each output coefficient. -/
@[expose] def IntegralModel.framedDirection {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i : Fin d) (a : PowerSeries T) : PowerSeries T :=
  PowerSeries.mk fun k ↦ ∑ j ∈ Finset.range (k+1), ∑ r ∈ Finset.Icc 1 (j+1),
    algebraMap (𝓞 H) T (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r-1) *
      PowerSeries.coeff r (t.lift i (PowerSeries.coeff (k-j) a))

section SeriesLinearity

private theorem convolution_sum_swap {U : Type*} [AddCommMonoid U] (k : ℕ)
    (F : ℕ → ℕ → U) :
    (∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k-j+1), F j l) =
      ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k-l+1), F j l := by
  have h (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      Finset.range (k-j+1) = (Finset.range (k+1)).filter (fun l ↦ j+l ≤ k) := by
    rw [Finset.mem_range] at hj
    ext l
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    _ = ∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        if j+l ≤ k then F j l else 0 := by
      exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Finset.sum_filter]
    _ = ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        if l+j ≤ k then F j l else 0 := by
      rw [Finset.sum_comm]
      simp only [add_comm]
    _ = _ := Finset.sum_congr rfl fun l hl ↦ by rw [h l hl, Finset.sum_filter]

private theorem coeff_series_smul {R U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (b : PowerSeries R) (a : PowerSeries U) (k : ℕ) :
    PowerSeries.coeff k (b • a) =
      ∑ l ∈ Finset.range (k+1), PowerSeries.coeff l b • PowerSeries.coeff (k-l) a := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_map, ← Algebra.smul_def]

private def seriesConvolution {R U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (L : ℕ → U →ₗ[R] U) : PowerSeries U →ₗ[PowerSeries R] PowerSeries U where
  toFun a := PowerSeries.mk fun k ↦
    ∑ j ∈ Finset.range (k+1), L j (PowerSeries.coeff (k-j) a)
  map_add' a b := PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]
  map_smul' b a := PowerSeries.ext fun k ↦ by
    simp only [RingHom.id_apply, PowerSeries.coeff_mk, coeff_series_smul, map_sum,
      map_smul, Finset.smul_sum]
    rw [convolution_sum_swap]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsub_right_comm]

end SeriesLinearity

section TaylorCoefficients

private def swapTaylorSeries {B : Type*} [CommRing B] :
    PowerSeries (PowerSeries B) →+* PowerSeries (PowerSeries B) where
  toFun f := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff n (PowerSeries.coeff m f)
  map_zero' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_zero]
  map_one' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp only [hn, hm, ite_true, ite_false, map_zero, PowerSeries.coeff_one]
  map_add' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

private theorem coeff_coeff_swapTaylor {B : Type*} [CommRing B]
    (f : PowerSeries (PowerSeries B)) (r s : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff s (swapTaylorSeries f)) =
      PowerSeries.coeff s (PowerSeries.coeff r f) := by
  simp only [swapTaylorSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

private theorem swapTaylor_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (PowerSeries.C f) = f.map PowerSeries.C := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  rw [coeff_coeff_swapTaylor, PowerSeries.coeff_map]
  by_cases hm : m = 0 <;> simp only [PowerSeries.coeff_C, hm, ite_true, ite_false, map_zero]

private theorem swapTaylor_map_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (f.map PowerSeries.C) = PowerSeries.C f := by
  rw [← swapTaylor_C]
  exact PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by rw [coeff_coeff_swapTaylor,
    coeff_coeff_swapTaylor]

private theorem swapTaylor_X {B : Type*} [CommRing B] :
    swapTaylorSeries (PowerSeries.X : PowerSeries (PowerSeries B)) =
      PowerSeries.C PowerSeries.X := by
  rw [← PowerSeries.map_X (PowerSeries.C (R := B)), swapTaylor_map_C]

private theorem taylor_coeff_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i j : Fin d) (r s : ℕ) (a : T) :
    PowerSeries.coeff r (t.lift i (PowerSeries.coeff s (t.lift j a))) =
      PowerSeries.coeff s (t.lift j (PowerSeries.coeff r (t.lift i a))) := by
  let U := PowerSeries (PowerSeries T)
  let swap : U →ₐ[𝓞 H] U :=
    { toRingHom := swapTaylorSeries
      commutes' := fun b ↦ by
        change swapTaylorSeries (algebraMap (𝓞 H) U b) = _
        simp only [U, PowerSeries.algebraMap_apply, swapTaylor_C, PowerSeries.map_C] }
  let G (l m : Fin d) : T →ₐ[𝓞 H] U :=
    (PowerSeries.mapAlgHom (t.lift l)).comp (t.lift m)
  have hG (l m k : Fin d) :
      G l m (f (MvPolynomial.X k)) =
        PowerSeries.C (PowerSeries.C (f (MvPolynomial.X k))) +
          (if l = k then PowerSeries.C PowerSeries.X else 0) +
          (if m = k then PowerSeries.X else 0) := by
    change (t.lift m (f (MvPolynomial.X k))).map (t.lift l).toRingHom = _
    rw [t.shift m, map_add, PowerSeries.map_C]
    change PowerSeries.C (t.lift l (f (MvPolynomial.X k))) +
      PowerSeries.map (t.lift l).toRingHom (if m = k then PowerSeries.X else 0) = _
    rw [t.shift l, map_add]
    by_cases hl : l = k <;> by_cases hm : m = k <;>
      simp only [hl, hm, ite_true, ite_false, PowerSeries.map_X, map_zero]
  have hcomp : (G i j).comp f = (swap.comp (G j i)).comp f := by
    apply MvPolynomial.algHom_ext
    intro k
    change G i j (f (MvPolynomial.X k)) = swapTaylorSeries (G j i (f (MvPolynomial.X k)))
    rw [hG i j k, hG j i k]
    simp only [map_add, swapTaylor_C, PowerSeries.map_C, swapTaylor_X,
      apply_ite swapTaylorSeries, map_zero, PowerSeries.map_X]
    ac_rfl
  have horigin : PowerSeries.constantCoeff.comp (G i j).toRingHom = (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    change PowerSeries.constantCoeff (PowerSeries.map (t.lift i).toRingHom (t.lift j x)) =
      t.lift i x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, t.origin]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hswap : PowerSeries.constantCoeff.comp (swap.comp (G j i)).toRingHom =
      (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.constantCoeff
      (swapTaylorSeries (PowerSeries.map (t.lift j).toRingHom (t.lift i x)))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_swapTaylor,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact t.origin _ _
  have hreduce : PowerSeries.constantCoeff.comp ((G i j).comp f).toRingHom =
      (t.lift i).toRingHom.comp f.toRingHom := by
    apply RingHom.ext
    intro x
    exact RingHom.congr_fun horigin (f x)
  obtain ⟨_, _, hu⟩ := powerSeries_etale_lift f.toRingHom t.etale ((G i j).comp f).toRingHom
    (t.lift i).toRingHom hreduce
  have heq := (hu (G i j).toRingHom ⟨rfl, horigin⟩).trans
    (hu (swap.comp (G j i)).toRingHom ⟨congrArg AlgHom.toRingHom hcomp.symm, hswap⟩).symm
  have h := congrArg (fun v : U ↦ PowerSeries.coeff r (PowerSeries.coeff s v))
    (RingHom.congr_fun heq a)
  change PowerSeries.coeff r (PowerSeries.coeff s ((t.lift j a).map (t.lift i).toRingHom)) =
    PowerSeries.coeff r (PowerSeries.coeff s
      (swapTaylorSeries ((t.lift i a).map (t.lift j).toRingHom))) at h
  simp only [coeff_coeff_swapTaylor, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at h
  exact h

private theorem taylor_coeff_mul_weight {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) (r n : ℕ) (b : 𝓞 H) (a : T) :
    PowerSeries.coeff r (t.lift i (algebraMap (𝓞 H) T b * f (MvPolynomial.X j)^n * a)) =
      algebraMap (𝓞 H) T b * f (MvPolynomial.X j)^n * PowerSeries.coeff r (t.lift i a) := by
  simp only [map_mul, map_pow, t.shift, ite_eq_right hij, add_zero, AlgHom.commutes,
    PowerSeries.algebraMap_apply]
  rw [← map_pow, ← map_mul, PowerSeries.coeff_C_mul]

private def directionCoefficient {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i : Fin d) (j : ℕ) (a : T) : T :=
  ∑ r ∈ Finset.Icc 1 (j+1),
    algebraMap (𝓞 H) T (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r-1) *
      PowerSeries.coeff r (t.lift i a)

private theorem directionCoefficient_sum {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    {ι : Type*} (t : FrameTaylor f) (i : Fin d) (j : ℕ) (s : Finset ι) (a : ι → T) :
    directionCoefficient M t i j (∑ x ∈ s, a x) =
      ∑ x ∈ s, directionCoefficient M t i j (a x) := by
  simp only [directionCoefficient, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem directionCoefficient_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) (p q : ℕ) (a : T) :
    directionCoefficient M t i p (directionCoefficient M t j q a) =
      directionCoefficient M t j q (directionCoefficient M t i p a) := by
  simp only [directionCoefficient, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [taylor_coeff_mul_weight t hij, taylor_coeff_mul_weight t hij.symm,
    taylor_coeff_commute t i j]
  ring

private theorem coeff_C_add_X_pow {B : Type*} [CommRing B] (x : B) (n r : ℕ) :
    PowerSeries.coeff r ((PowerSeries.C x + PowerSeries.X)^n) =
      x^(n-r) * (n.choose r : B) := by
  rw [add_comm, add_pow, map_sum]
  simp only [← map_pow PowerSeries.C, PowerSeries.coeff_mul_natCast, PowerSeries.coeff_X_pow_mul']
  by_cases hr : r ≤ n
  · rw [Finset.sum_eq_single r]
    · simp only [le_rfl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_C]
    · intro b _ hb
      by_cases h : b ≤ r
      · have hsub : r-b ≠ 0 := by omega
        simp only [h, ite_true, PowerSeries.coeff_C, ite_eq_right hsub, zero_mul]
      · simp only [h, ite_false, zero_mul]
    · simp only [Finset.mem_range, Nat.lt_succ_iff, hr, not_true_eq_false, false_implies]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr), Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b < r := by rw [Finset.mem_range] at hb; omega
    have hsub : r-b ≠ 0 := by omega
    simp only [hb'.le, ite_true, PowerSeries.coeff_C, ite_eq_right hsub, zero_mul]

private theorem direction_power {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i : Fin d) (n : ℕ) :
    M.framedDirection t i (PowerSeries.C (f (MvPolynomial.X i) ^ (n+1))) =
      (M.scalarQuotient (n+1 : ℕ)).map (algebraMap (𝓞 H) T) *
        PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  apply PowerSeries.ext
  intro k
  rw [IntegralModel.framedDirection, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map, Finset.sum_eq_single k]
  · obtain ⟨_, _, _, hNewton⟩ := M.newtonInterpolation k
    rw [(hNewton (n+1)).2, map_sum, Finset.sum_mul, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [map_pow, t.shift]
    simp only [ite_true, coeff_C_add_X_pow, map_mul, map_natCast]
    by_cases h : r ≤ n+1
    · have hpow : (r-1)+(n+1-r) = n := by have := (Finset.mem_Icc.mp hr).1; omega
      calc
        _ = algebraMap (𝓞 H) T (M.newtonCoeff k r) *
            (f (MvPolynomial.X i)^(r-1) * f (MvPolynomial.X i)^(n+1-r)) *
              ((n+1).choose r : T) := by ring
        _ = _ := by rw [← pow_add, hpow]; ring
    · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero, mul_zero,
        zero_mul]
  · intro j hj hj'
    have hs : k-j ≠ 0 := by rw [Finset.mem_range] at hj; omega
    simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero, mul_zero, Finset.sum_const_zero]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

end TaylorCoefficients

/-- Paper: Complete §III.1.3.1. The framed operators commute and on powers of the ith
coordinate they give the indicated coefficient sₙ times the preceding power. -/
theorem IntegralModel.framedDirection_spec {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i : Fin d) :
    (∀ j, Function.Commute (M.framedDirection t i) (M.framedDirection t j)) ∧
      ∀ n : ℕ, M.framedDirection t i (PowerSeries.C (f (MvPolynomial.X i) ^ (n+1))) =
        (M.scalarQuotient (n+1 : ℕ)).map (algebraMap (𝓞 H) T) *
          PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  refine ⟨fun j a ↦ ?_, direction_power M t i⟩
  by_cases hij : i = j
  · subst j
    rfl
  · have hcoeff (l : Fin d) (k : ℕ) (b : PowerSeries T) :
        PowerSeries.coeff k (M.framedDirection t l b) =
          ∑ r ∈ Finset.range (k+1), directionCoefficient M t l r (PowerSeries.coeff (k-r) b) :=
      PowerSeries.coeff_mk _ _
    apply PowerSeries.ext
    intro k
    simp only [hcoeff, directionCoefficient_sum]
    rw [convolution_sum_swap]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsub_right_comm, directionCoefficient_commute M t hij]

/-- Paper: Complete §III.1.3.1. The Taylor formula gives linear endomorphisms over the
power-series coefficient ring. -/
theorem IntegralModel.exists_framedLinear {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) :
    ∃ D : Fin d → Module.End (PowerSeries (𝓞 H)) (PowerSeries T),
      ∀ i a, D i a = M.framedDirection t i a := by
  let L (i : Fin d) (j : ℕ) : T →ₗ[𝓞 H] T :=
    ∑ r ∈ Finset.Icc 1 (j+1),
      (algebraMap (𝓞 H) T (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r-1)) •
        (((PowerSeries.coeff r).restrictScalars (𝓞 H)).comp (t.lift i).toLinearMap)
  refine ⟨fun i ↦ seriesConvolution (L i), fun i a ↦ PowerSeries.ext fun k ↦ ?_⟩
  simp only [seriesConvolution, L, IntegralModel.framedDirection, LinearMap.coe_mk,
    AddHom.coe_mk, PowerSeries.coeff_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply]

/-- Paper: Complete §III.1.3.1. The Koszul differential on the ordered exterior symbols dxᵢ. -/
@[expose] def IntegralModel.framedDifferential {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (k : ℕ) :
    ((Fin k ↪o Fin d) → PowerSeries T) →ₗ[PowerSeries (𝓞 H)] ((Fin (k+1) ↪o Fin d) → PowerSeries T) :=
  let D := (M.exists_framedLinear t).choose
  LinearMap.pi fun I ↦ ∑ j : Fin (k+1), ((-1 : ℤ) ^ j.val) •
    ((D (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

section KoszulSigns

private def deletePairSwap {k : ℕ} (p : Fin (k+2) × Fin (k+1)) :
    Fin (k+2) × Fin (k+1) :=
  (p.1.succAbove p.2, p.2.predAbove p.1)

private theorem deletePairSwap_involutive {k : ℕ} :
    Function.Involutive (deletePairSwap (k := k)) := by
  rintro ⟨i, j⟩
  have h := Fin.succAbove_succAbove_predAbove i j
  apply Prod.ext h
  apply Fin.succAbove_right_injective (p := i)
  change i.succAbove ((j.predAbove i).predAbove (i.succAbove j)) = i.succAbove j
  simpa only [h] using Fin.succAbove_succAbove_predAbove (i.succAbove j) (j.predAbove i)

private theorem deletePairSwap_sign {k : ℕ} (p : Fin (k+2) × Fin (k+1)) :
    (-1 : ℤ) ^ ((deletePairSwap p).1.val + (deletePairSwap p).2.val) =
      -((-1 : ℤ) ^ (p.1.val + p.2.val)) := by
  obtain ⟨i, j⟩ := p
  change (-1 : ℤ) ^ ((i.succAbove j).val + (j.predAbove i).val) =
    -((-1 : ℤ) ^ (i.val + j.val))
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc, Fin.val_pred]
    have hp : j.val < i.val := h
    have he : j.val + (i.val-1) + 1 = i.val+j.val := by omega
    rw [← he, pow_succ]
    ring
  · have h' : i ≤ j.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.predAbove_of_le_castSucc _ _ h']
    simp only [Fin.val_succ, Fin.coe_castPred]
    rw [show j.val + 1 + i.val = i.val + j.val + 1 by omega, pow_succ]
    ring

private theorem koszul_sum_cancel {W : Type*} [AddCommGroup W] {k : ℕ}
    (v : Fin (k+2) × Fin (k+1) → W) (hv : ∀ p, v (deletePairSwap p) = v p) :
    ∑ p, (-1 : ℤ) ^ (p.1.val + p.2.val) • v p = 0 := by
  apply Finset.sum_ninvolution deletePairSwap
  · intro p
    rw [deletePairSwap_sign, hv, neg_smul, add_neg_cancel]
  · intro p _ h
    exact p.1.succAbove_ne p.2 (congrArg Prod.fst h)
  · intro p
    exact Finset.mem_univ _
  · exact deletePairSwap_involutive

end KoszulSigns

/-- Paper: Complete §III.1.3.1. Commutation of the coordinate operators makes the
consecutive Koszul differentials compose to zero. -/
theorem IntegralModel.framedDifferential_sq {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (k : ℕ) :
    (M.framedDifferential t (k+1)).comp (M.framedDifferential t k) = 0 := by
  let D := (M.exists_framedLinear t).choose
  have hD (i : Fin d) (a : PowerSeries T) : D i a = M.framedDirection t i a :=
    (M.exists_framedLinear t).choose_spec i a
  have hcomm (i j : Fin d) (a : PowerSeries T) : D i (D j a) = D j (D i a) := by
    simp only [hD]
    exact (M.framedDirection_spec t i).1 j a
  apply LinearMap.ext
  intro a
  funext I
  simp only [LinearMap.comp_apply, IntegralModel.framedDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add, Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  let v (p : Fin (k+2) × Fin (k+1)) :=
    D (I p.1) (D (I (p.1.succAbove p.2))
      (a (p.2.succAboveOrderEmb.trans (p.1.succAboveOrderEmb.trans I))))
  change ∑ p, (-1 : ℤ) ^ (p.1.val+p.2.val) • v p = 0
  apply koszul_sum_cancel v
  rintro ⟨i, j⟩
  have h := Fin.succAbove_succAbove_predAbove i j
  have hEmb :
      (j.predAbove i).succAboveOrderEmb.trans ((i.succAbove j).succAboveOrderEmb.trans I) =
        j.succAboveOrderEmb.trans (i.succAboveOrderEmb.trans I) :=
    DFunLike.ext _ _ fun b ↦ congrArg I (Fin.succAbove_succAbove_succAbove_predAbove i j b)
  change D (I (i.succAbove j)) (D (I ((i.succAbove j).succAbove (j.predAbove i)))
      (a ((j.predAbove i).succAboveOrderEmb.trans ((i.succAbove j).succAboveOrderEmb.trans I)))) =
    D (I i) (D (I (i.succAbove j)) (a (j.succAboveOrderEmb.trans (i.succAboveOrderEmb.trans I))))
  rw [h, hEmb, hcomm]

/-- Paper: Complete §III.1.3.1. The framed cochain complex over B[[u]], with degree k
indexed by increasing k-tuples of coordinates. -/
@[expose] def IntegralModel.framedComplex {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) : CochainComplex (ModuleCat (PowerSeries (𝓞 H))) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of _ ((Fin k ↪o Fin d) → PowerSeries T))
    (fun k ↦ ModuleCat.ofHom (M.framedDifferential t k))
    (fun k ↦ congrArg ModuleCat.ofHom (M.framedDifferential_sq t k))

section ScalarQuotientValues

private theorem rational_scalarQuotient_two {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c)
    (hgroup : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1) :
    M.scalarQuotient 2 = 2 - PowerSeries.X := by
  have hlaw : M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    apply MvPowerSeries.ext
    intro n
    apply RingOfIntegers.coe_injective
    simp only [← MvPowerSeries.coeff_map, M.law_map, hgroup, map_sub, map_add, map_mul,
      MvPowerSeries.map_X]
  have htwo := M.action.act_add 1 1
  rw [one_add_one_eq_two, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries, hlaw] at htwo
  have hsub : MvPowerSeries.HasSubst (![PowerSeries.X, PowerSeries.X] :
      Fin 2 → PowerSeries (𝓞 ℚ)) :=
    MvPowerSeries.hasSubst_finTwo PowerSeries.HasSubst.X' PowerSeries.HasSubst.X'
  rw [MvPowerSeries.subst_sub hsub, MvPowerSeries.subst_add hsub, MvPowerSeries.subst_mul hsub,
    MvPowerSeries.subst_X hsub, MvPowerSeries.subst_X hsub] at htwo
  apply PowerSeries.X_mul_cancel
  rw [(M.scalarQuotient_spec 2).1, htwo]
  change PowerSeries.X + PowerSeries.X - PowerSeries.X * PowerSeries.X = _
  ring

private theorem newtonCoeff_one (j : ℕ) :
    M.newtonCoeff j 1 = PowerSeries.coeff j (1 : PowerSeries (𝓞 H)) := by
  rw [IntegralModel.newtonCoeff, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, scalarQuotient_zero, scalarQuotient_one,
    map_zero, mul_zero, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, one_mul]

private theorem framedDirection_C_coordinate {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] T}
    (t : FrameTaylor f) (i : Fin d) :
    M.framedDirection t i (PowerSeries.C (f (MvPolynomial.X i))) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [IntegralModel.framedDirection, PowerSeries.coeff_mk, Finset.sum_eq_single k]
  · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_C, Finset.sum_eq_single 1]
    · simp only [t.shift, ite_true, map_add, PowerSeries.coeff_C, one_ne_zero, ite_false,
        PowerSeries.coeff_one_X, zero_add, Nat.sub_self, pow_zero, mul_one, newtonCoeff_one,
        PowerSeries.coeff_one, apply_ite (algebraMap (𝓞 H) T), map_one, map_zero]
    · intro r hr hr'
      have hr₀ : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      simp only [t.shift, ite_true, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X,
        ite_eq_right hr₀, ite_eq_right hr', add_zero, mul_zero]
    · simp only [Finset.mem_Icc, le_rfl, Nat.le_add_left, and_self, not_true_eq_false,
        false_implies]
  · intro j hj hj'
    have hsub : k-j ≠ 0 := by rw [Finset.mem_range] at hj; omega
    simp only [PowerSeries.coeff_C, ite_eq_right hsub, map_zero, mul_zero, Finset.sum_const_zero]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

end ScalarQuotientValues

/-- Paper: Complete §III.1.3.1. On the rational polynomial frame of Example 1.2.1 the
formal scalar quotient for 2 is the nonconstant series 2−u. The Taylor operator takes
the coordinate to one, and its first nonlinear Newton coefficient is −1. -/
theorem rationalFrameWitness :
    let T := MvPolynomial (Fin 1) (𝓞 ℚ)
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (t : FrameTaylor (AlgHom.id (𝓞 ℚ) T)),
      M.scalarQuotient 2 = 2 - PowerSeries.X ∧ M.framedFactorial 2 = M.scalarQuotient 2 ∧
      M.newtonCoeff 1 2 = -1 ∧ M.framedDirection t 0 (PowerSeries.C (MvPolynomial.X 0)) = 1 := by
  obtain ⟨g, c, _, _, _, _, _, hgroup⟩ := rationalExample
  let M := (globalRelativeFormalModule c).some
  let T := MvPolynomial (Fin 1) (𝓞 ℚ)
  let shift (i : Fin 1) (j : Fin 1) : PowerSeries T :=
    PowerSeries.C (MvPolynomial.X j) + if i = j then PowerSeries.X else 0
  let t : FrameTaylor (AlgHom.id (𝓞 ℚ) T) :=
    ⟨RingHom.Etale.of_bijective Function.bijective_id, fun i ↦ MvPolynomial.aeval (shift i),
      fun i a ↦ by
        let e : PowerSeries T →ₐ[𝓞 ℚ] T :=
          { toRingHom := PowerSeries.constantCoeff
            commutes' := fun r ↦ by
              rw [PowerSeries.algebraMap_apply]
              exact PowerSeries.constantCoeff_C _ }
        have h : e.comp (MvPolynomial.aeval (shift i)) = AlgHom.id (𝓞 ℚ) T := by
          apply MvPolynomial.algHom_ext
          intro j
          change PowerSeries.constantCoeff (MvPolynomial.aeval (shift i) (MvPolynomial.X j)) = _
          rw [MvPolynomial.aeval_X]
          simp only [shift, map_add, PowerSeries.constantCoeff_C, apply_ite
            (PowerSeries.constantCoeff (R := T)), PowerSeries.constantCoeff_X, map_zero, ite_self,
            add_zero]
          rfl
        exact DFunLike.congr_fun h a,
      fun i j ↦ MvPolynomial.aeval_X (shift i) j⟩
  have htwo := rational_scalarQuotient_two M hgroup
  refine ⟨g, c, M, t, htwo, ?_, ?_, framedDirection_C_coordinate M t 0⟩
  · simp only [IntegralModel.framedFactorial, Finset.prod_range_succ, Finset.prod_range_zero,
      zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, scalarQuotient_one, one_mul]
  · have hCtwo : (2 : PowerSeries (𝓞 ℚ)) = PowerSeries.C 2 :=
      (map_ofNat PowerSeries.C 2).symm
    simp only [IntegralModel.newtonCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, scalarQuotient_zero, scalarQuotient_one, htwo, hCtwo,
      PowerSeries.coeff_one, PowerSeries.coeff_C, PowerSeries.coeff_one_X, map_zero,
      map_sub, ite_eq_right one_ne_zero]
    norm_num [Nat.choose]

-- TODO(paper-gap): ADIII pp. 10–11 ask for coherent change of frames, a period
-- datum, and comparison maps for an unframed functor. The nine questions and their
-- prerequisites are recorded in the task report. The following is the printed test.

section CyclotomicObstruction

private theorem cyclotomic_difference_not_dvd {B : Type*} [CommRing B] [IsDomain B]
    {z : B} (hz : IsPrimitiveRoot z 9) (h3 : (3 : B) ≠ 0) (hn : ¬ IsUnit (3 : B)) :
    ¬ (9 : B) ∣ 3 * (z^6-1) := by
  have hc : (z^6)^3 = 1 := by
    rw [← pow_mul]
    exact (hz.pow_eq_one_iff_dvd 18).2 (by decide)
  have hne : z^6 - 1 ≠ 0 := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hq : (z^6)^2 + z^6 + 1 = 0 := by
    apply (mul_left_cancel₀ hne)
    linear_combination hc
  have hs : (z^6-1)^2 = -3*z^6 := by linear_combination hq
  rintro ⟨b, hb⟩
  have hb' : z^6-1 = 3*b := by
    apply mul_left_cancel₀ h3
    linear_combination hb
  rw [hb'] at hs
  have hd : 3 * (-(b^2)) = z^6 := by
    apply mul_left_cancel₀ h3
    linear_combination -hs
  exact hn (isUnit_of_dvd_unit ⟨_, hd.symm⟩
    ((isUnit_pow_iff (n := 3) (by decide)).mp (hc.symm ▸ isUnit_one)))

end CyclotomicObstruction

/-- Paper: Complete Example III.1.3.1.8, p. 246. Over the completion above 3 in the ordinary Hilbert
field of ℚ(ζ₉), the two prescribed pullbacks of x² dx differ by a nonexact integral
form. The coefficient of x⁸ in a derivative is divisible by nine. -/
theorem ramifiedFrameObstruction {L : Type*} [Field L] [NumberField L]
    [Algebra (CyclotomicField 9 ℚ) L] (g : Ground (CyclotomicField 9 ℚ) L) :
    ∃ (v : HeightOneSpectrum (𝓞 (CyclotomicField 9 ℚ))) (ζ : 𝓞 (CyclotomicField 9 ℚ)),
      v.asIdeal.absNorm = 3 ∧ IsPrimitiveRoot ζ 9 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.LiesOver v.asIdeal →
        let B := w.adicCompletionIntegers L
        let z : B := algebraMap (𝓞 L) B (algebraMap _ (𝓞 L) ζ)
        let fx : Polynomial B := Polynomial.X ^ 3
        let fy : Polynomial B := Polynomial.C (z^2) * Polynomial.X ^ 3
        fx^2 * Polynomial.derivative fx = Polynomial.C 3 * Polynomial.X^8 ∧
          fy^2 * Polynomial.derivative fy = Polynomial.C (3*z^6) * Polynomial.X^8 ∧
          ¬ (9 : B) ∣ 3*(z^6-1) ∧
          ∀ h : Polynomial B, Polynomial.derivative h ≠
            fy^2 * Polynomial.derivative fy - fx^2 * Polynomial.derivative fx := by
  let K := CyclotomicField 9 ℚ
  let : NeZero ((9 : ℕ) : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {9} ℚ K := CyclotomicField.isCyclotomicExtension 9 ℚ
  let ζ₀ := IsCyclotomicExtension.zeta 9 ℚ K
  have hζ₀ : IsPrimitiveRoot ζ₀ 9 := IsCyclotomicExtension.zeta_spec 9 ℚ K
  let ζ : 𝓞 K := ⟨ζ₀, hζ₀.isIntegral (by decide)⟩
  have hζ : IsPrimitiveRoot ζ 9 := hζ₀.of_map_of_injective RingOfIntegers.coe_injective
  let p : Ideal (𝓞 K) := Ideal.span {ζ - 1}
  have hnorm : p.absNorm = 3 := by
    have hp : IsPrimePow (9 : ℕ) := (isPrimePow_nat_iff 9).2 ⟨3, 2, Nat.prime_three,
      by decide, by decide⟩
    have hm : (9 : ℕ).minFac = 3 := Nat.prime_three.pow_minFac (k := 2) (by decide)
    have hn : Algebra.norm ℚ (ζ₀ - 1) = 3 := by
      simpa only [ζ₀, hm, Nat.cast_ofNat] using
        IsCyclotomicExtension.norm_zeta_sub_one_of_isPrimePow K hp
          (Polynomial.cyclotomic.irreducible_rat (by decide)) (by decide)
    have hn' : Algebra.norm ℤ (ζ - 1) = 3 := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int, Int.cast_ofNat]
      exact hn
    dsimp only [p]
    rw [Ideal.absNorm_span_singleton, hn']
    decide
  have hprime : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ Nat.prime_three)
  have hbot : p ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hnorm
    omega
  let v : HeightOneSpectrum (𝓞 K) := ⟨p, hprime, hbot⟩
  refine ⟨v, ζ, hnorm, hζ, fun w hw ↦ ?_⟩
  intro B z fx fy
  have hz : IsPrimitiveRoot z 9 := (hζ.map_of_injective
    (RingOfIntegers.algebraMap.injective K L)).map_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 L) B)
  have hp3 : (3 : 𝓞 K) ∈ p := by
    have h := Ideal.absNorm_mem p
    rw [hnorm] at h
    exact h
  have hw3 : (3 : 𝓞 L) ∈ w.asIdeal := by
    have h : (3 : 𝓞 K) ∈ v.asIdeal := hp3
    rw [Ideal.over_def (p := v.asIdeal) (P := w.asIdeal),
      Ideal.mem_under (A := 𝓞 K) (P := w.asIdeal), map_ofNat] at h
    exact h
  have hnonunit : ¬ IsUnit (3 : B) :=
    (w.isUnit_natCast_adicCompletionIntegers_iff (K := L) 3).not.mpr (not_not_intro hw3)
  have h3 : (3 : B) ≠ 0 := by
    rw [← map_ofNat (algebraMap (𝓞 L) B)]
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) B)).not.mpr
      (OfNat.ofNat_ne_zero 3)
  have hn := cyclotomic_difference_not_dvd hz h3 hnonunit
  have hx : fx^2 * Polynomial.derivative fx = Polynomial.C 3 * Polynomial.X^8 := by
    dsimp only [fx]
    rw [Polynomial.derivative_X_pow]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hy : fy^2 * Polynomial.derivative fy = Polynomial.C (3*z^6) * Polynomial.X^8 := by
    dsimp only [fy]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      mul_pow, ← map_pow, ← mul_assoc]
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    rw [show (z^2)^2 = z^4 by ring]
    simp only [map_mul, map_pow]
    ring
  refine ⟨hx, hy, hn, fun h he ↦ hn ⟨h.coeff 9, ?_⟩⟩
  have hcoeff := congrArg (fun a : Polynomial B ↦ a.coeff 8) he
  rw [hx, hy] at hcoeff
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ite_true, mul_one, Nat.reduceAdd, Nat.cast_ofNat] at hcoeff
  linear_combination -hcoeff

end Framed

open scoped IsMulCommutative

variable {P : Type*} [Group P] [Finite P]

local notation "Ab" => Group.Abelianization
local notation "pr" => Group.Abelianization.of
local notation "G" => Group.Abelianization P
local notation "A" => commutator P
local notation "R" => MonoidAlgebra ℤ (Group.Abelianization P)

section TransferHelpers

private theorem transfer_subgroup_congr {C : Type*} [CommGroup C]
    {V W : Subgroup P} (h : W = V) (ϕ : W →* C) :
    MonoidHom.transfer ϕ =
      MonoidHom.transfer (ϕ.comp (MulEquiv.subgroupCongr h.symm).toMonoidHom) := by
  subst W
  rfl

private theorem transferAlong_subtype_apply (V : Subgroup P) (z : P) :
    transferAlong V.subtype V.subtype_injective (pr z) =
      MonoidHom.transfer (pr : V →* Ab V) z := by
  rw [transferAlong, Group.Abelianization.lift_apply_of]
  rw [transfer_subgroup_congr V.range_subtype]
  have h : ((pr : V →* Ab V).comp (MonoidHom.ofInjective V.subtype_injective).symm.toMonoidHom).comp
      (MulEquiv.subgroupCongr V.range_subtype.symm).toMonoidHom = (pr : V →* Ab V) := by
    apply MonoidHom.ext
    intro x
    apply congrArg (pr : V →* Ab V)
    apply Subtype.ext
    exact MonoidHom.apply_ofInjective_symm (f := V.subtype) V.subtype_injective _
  rw [h]

end TransferHelpers

/-- Paper: Complete Definition III.1.3.2.1 and Lemma III.1.3.2.2, pp. 246, 247. For every right transversal the
product of the classes of s z (s′)⁻¹ agrees with the same transfer homomorphism. -/
theorem transfer_rightCosets (V : Subgroup P) (T : V.RightTransversal) (z : P) :
    letI := Fintype.ofFinite T.val
    transferAlong V.subtype V.subtype_injective (pr z) =
      ∏ s : T.val, pr (⟨(s.val * z) * (T.property.toRightFun (s.val * z) : P)⁻¹,
        T.property.mul_inv_toRightFun_mem (s.val * z)⟩ : V) := by
  classical
  let := Fintype.ofFinite T.val
  let E := (QuotientGroup.quotientRightRelEquivQuotientLeftRel V).symm.trans
    T.property.rightQuotientEquiv
  let f : P ⧸ V → P := fun q ↦ (E q : P)⁻¹
  have hf (q : P ⧸ V) : (f q : P ⧸ V) = q := by
    have h := T.property.mk''_rightQuotientEquiv
      ((QuotientGroup.quotientRightRelEquivQuotientLeftRel V).symm q)
    exact (congrArg (QuotientGroup.quotientRightRelEquivQuotientLeftRel V) h).trans
      (Equiv.apply_symm_apply _ _)
  let S : V.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  rw [transferAlong_subtype_apply, MonoidHom.transfer_def _ S]
  let := V.fintypeQuotientOfFiniteIndex
  have hS (q : P ⧸ V) : (S.property.leftQuotientEquiv q : P) = f q :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  have hq (s : T.val) : E.symm s = (Quotient.mk'' ((s : P)⁻¹) : P ⧸ V) := rfl
  refine Fintype.prod_equiv E _ _ ?_
  intro q
  obtain ⟨s, rfl⟩ := E.symm.surjective q
  have hs : E (E.symm s) = s := E.apply_symm_apply s
  have hshift : E (z⁻¹ • E.symm s) = T.property.toRightFun (s.val * z) := by
    rw [hq]
    change T.property.rightQuotientEquiv (Quotient.mk'' ((z⁻¹ * (s : P)⁻¹)⁻¹)) = _
    rw [mul_inv_rev, inv_inv, inv_inv]
    rfl
  simp only [hs]
  apply congrArg (pr : V →* Ab V)
  apply Subtype.ext
  change (S.property.leftQuotientEquiv (E.symm s) : P)⁻¹ *
    ((z • S).property.leftQuotientEquiv (E.symm s) : P) =
      (s.val * z) * (T.property.toRightFun (s.val * z) : P)⁻¹
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hS, hS, smul_eq_mul]
  dsimp only [f]
  rw [hs, hshift, inv_inv, mul_assoc]

/-- Paper: Complete Example III.1.3.2.3, p. 247. For a generator of order four the two right cosets
give u² on u and one on u², in the abelianization of the index-two subgroup. -/
theorem transfer_indexTwo :
    let u := Multiplicative.ofAdd (1 : ZMod 4)
    let V := Subgroup.zpowers (u ^ 2)
    ∃ v : V, v.val = u ^ 2 ∧ pr v ≠ 1 ∧
      transferAlong V.subtype V.subtype_injective (pr u) = pr v ∧
      transferAlong V.subtype V.subtype_injective (pr (u ^ 2)) = 1 := by
  dsimp only
  let u := Multiplicative.ofAdd (1 : ZMod 4)
  let V := Subgroup.zpowers (u ^ 2)
  let v : V := ⟨u ^ 2, Subgroup.mem_zpowers _⟩
  have hu : orderOf u = 4 := (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one _)
  have hu2 : orderOf (u ^ 2) = 2 := by
    rw [orderOf_pow, hu]
    decide
  have hindex : V.index = 2 := by
    rw [Subgroup.index_eq_card_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_zpowers, hu2]
    decide
  have htransfer : transferAlong V.subtype V.subtype_injective (pr u) = pr v := by
    rw [transferAlong_subtype_apply, MonoidHom.transfer_eq_pow (pr : V →* Ab V) u
      (fun k r _ ↦ by rw [mul_comm r⁻¹, mul_assoc, inv_mul_cancel, mul_one])]
    exact congrArg (pr : V →* Ab V) (Subtype.ext (by simp only [hindex, v]))
  have hv : pr v ≠ 1 := by
    intro h
    have hk : v ∈ (pr : V →* Ab V).ker := h
    rw [Group.Abelianization.ker_of, commutator_eq_bot] at hk
    have hv1 : u ^ 2 = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hk)
    rw [hv1, orderOf_one] at hu2
    omega
  have hv2 : v ^ 2 = 1 := by
    apply Subtype.ext
    have h := pow_orderOf_eq_one (u ^ 2)
    rw [hu2] at h
    exact h
  refine ⟨v, rfl, hv, htransfer, ?_⟩
  rw [map_pow, map_pow, htransfer]
  simpa only [map_pow, map_one] using congrArg (pr : V →* Ab V) hv2

variable {d : ℕ}

/-- Paper: Complete Lemma III.1.3.2.4, p. 247. The inverse image Pᵢ of the product with coordinate i omitted. -/
@[expose] def CyclicFactors.transferSubgroup (q : CyclicFactors G d) (i : Fin d) : Subgroup P :=
  (((Pi.evalMonoidHom _ i).comp q.coord.toMonoidHom).comp pr).ker

instance instTransferSubgroupNormalSec2b (q : CyclicFactors G d) (i : Fin d) :
    (q.transferSubgroup i).Normal := inferInstanceAs (MonoidHom.ker _).Normal

/-- Paper: Complete Lemma III.1.3.2.4, p. 247. The commutator subgroup lies in every Pᵢ. -/
theorem CyclicFactors.commutator_le (q : CyclicFactors G d) (i : Fin d) :
    A ≤ q.transferSubgroup i := by
  intro x hx
  have hx' : pr x = 1 := MonoidHom.mem_ker.mp
    ((Group.Abelianization.ker_of P).symm ▸ hx)
  simp only [CyclicFactors.transferSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply,
    hx', map_one]

/-- Paper: Complete Lemma III.1.3.2.4, p. 247. Transfer from U to the abelian commutator subgroup.
The inclusion used for transfer is the actual inclusion A ≤ U. -/
@[expose] def transferToDerived [IsMulCommutative A] (U : Subgroup P) (h : A ≤ U) :
    Ab U →* A :=
  Group.Abelianization.lift (MonoidHom.transfer (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

section CyclicProduct

private theorem cyclicFactors_prod_zmod {Q : Type*} [CommGroup Q] {r : ℕ}
    (q : CyclicFactors Q r) (z : ∀ i, Multiplicative (ZMod (q.order i))) :
    (∏ i, q.generator i ^ (z i).toAdd.val) = q.coord.symm z := by
  simp only [CyclicFactors.generator, ← map_pow, ← map_prod, ← Pi.mulSingle_pow]
  apply congrArg q.coord.symm
  refine Eq.trans (Finset.prod_congr rfl ?_) (Finset.univ_prod_mulSingle z)
  intro i _
  let : NeZero (q.order i) := ⟨(q.positive i).ne'⟩
  congr 1
  apply Multiplicative.ext
  change (z i).toAdd.val • (1 : ZMod (q.order i)) = (z i).toAdd
  rw [Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]

end CyclicProduct

/-- Paper: Complete Definition III.1.3.2.5, p. 247. The chosen lifts can be completed to a generating
family by adjoining elements of the derived subgroup. Their extra cyclic coordinates
are trivial, of order one. -/
theorem exists_additionalGenerators (q : CyclicFactors G d) (x : Fin d → P)
    (hx : ∀ i, pr (x i) = q.generator i) :
    ∃ (m : ℕ) (y : Fin m → A), Subgroup.closure
      (Set.range x ∪ Set.range (fun j ↦ (y j : P))) = ⊤ := by
  classical
  let e := (Finite.exists_equiv_fin A).choose_spec.some.symm
  refine ⟨_, e, ?_⟩
  let S := Subgroup.closure (Set.range x ∪ Set.range (fun j ↦ (e j : P)))
  have hA : A ≤ S := by
    intro a ha
    obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
    exact Subgroup.subset_closure (Or.inr ⟨j, congrArg Subtype.val hj⟩)
  have hi (i : Fin d) : q.generator i ∈ S.map pr :=
    ⟨x i, Subgroup.subset_closure (Or.inl (Set.mem_range_self i)), hx i⟩
  have hmap (a : P) : pr a ∈ S.map pr := by
    rw [← q.coord.symm_apply_apply (pr a), ← cyclicFactors_prod_zmod]
    exact (S.map pr).prod_mem fun i _ ↦ pow_mem (hi i) _
  apply top_unique
  intro a _
  obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp (hmap a)
  have hab : a * b⁻¹ ∈ A := by
    rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_mul, map_inv, hba,
      mul_inv_cancel]
  exact (inv_mul_cancel_right a b) ▸ S.mul_mem (hA hab) hb

/-- Paper: Complete Definition III.1.3.2.5, p. 247. The integral group ring difference operator g−1. -/
@[expose] def transferDelta {Q : Type*} [CommGroup Q] (g : Q) : MonoidAlgebra ℤ Q :=
  MonoidAlgebra.of ℤ Q g - 1

/-- Paper: Complete Definition III.1.3.2.5, p. 247. The cyclic sum in the integral group ring. -/
@[expose] def transferNorm {Q : Type*} [CommGroup Q] (g : Q) (n : ℕ) : MonoidAlgebra ℤ Q :=
  ∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ Q (g ^ k)

/-- Paper: Complete Definition III.1.3.2.5, p. 247. The norm annihilates the corresponding difference. -/
theorem transferNorm_mul_delta {Q : Type*} [CommGroup Q] {g : Q} (n : ℕ) (h : g ^ n = 1) :
    transferNorm g n * transferDelta g = 0 := by
  simp only [transferNorm, transferDelta, map_pow]
  rw [geom_sum_mul, ← map_pow, h, map_one, sub_self]

/-- Paper: Complete Definition III.1.3.2.5, p. 247. The product of all cyclic sums is the full group norm.
A factor of order one contributes the unit operator. -/
theorem product_transferNorm {Q : Type*} [CommGroup Q] [Fintype Q] (q : CyclicFactors Q d) :
    ∏ i, transferNorm (q.generator i) (q.order i) = ∑ s : Q, MonoidAlgebra.of ℤ Q s := by
  classical
  let positiveOrder (i : Fin d) : NeZero (q.order i) := ⟨(q.positive i).ne'⟩
  let e (i : Fin d) : Fin (q.order i) ≃ Multiplicative (ZMod (q.order i)) :=
    ((@ZMod.finEquiv _ (positiveOrder i)).toEquiv).trans Multiplicative.ofAdd
  have hval {n : ℕ} [NeZero n] (k : Fin n) : (ZMod.finEquiv n k).val = k.val := by
    cases n with
    | zero => exact k.elim0
    | succ n => rfl
  simp only [transferNorm, ← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  simp only [← map_prod]
  refine Fintype.sum_equiv ((Equiv.piCongrRight e).trans q.coord.symm.toEquiv) _ _ fun a ↦ ?_
  apply congrArg (MonoidAlgebra.of ℤ Q)
  change (∏ i, q.generator i ^ (a i).val) = q.coord.symm (fun i ↦ e i (a i))
  rw [← cyclicFactors_prod_zmod q (fun i ↦ e i (a i))]
  exact Finset.prod_congr rfl fun i _ ↦
    congrArg (fun n : ℕ ↦ q.generator i ^ n) (@hval _ (positiveOrder i) (a i)).symm

/-- Paper: Complete Definition III.1.3.2.6, p. 248. A normalized section of the abelianization projection. -/
structure TransferSection (P : Type*) [Group P] where
  rep : Group.Abelianization P → P
  projects (g) : pr (rep g) = g
  rep_one : rep 1 = 1

/-- Paper: Complete Definition III.1.3.2.6, p. 248. The coefficient of x at its coset representative lies in A. -/
theorem TransferSection.coefficient_mem (s : TransferSection P) (x : P) :
    x * (s.rep (pr x))⁻¹ ∈ A := by
  rw [← Group.Abelianization.ker_of P, MonoidHom.mem_ker, map_mul, map_inv,
    s.projects, mul_inv_cancel]

local notation "M" => Additive (commutator P) × ({g : Group.Abelianization P // g ≠ 1} →₀ ℤ)

/-- Paper: Complete Definition III.1.3.2.6, p. 248. On the actual sum of A and the free summands
indexed by nonidentity elements, D(a s_g) has coordinates a and e_g, with e₁ = 0. -/
@[expose] def TransferSection.derivative (s : TransferSection P) (x : P) : M := by
  classical
  exact (Additive.ofMul ⟨_, s.coefficient_mem x⟩,
    if h : pr x = 1 then 0 else Finsupp.single ⟨pr x, h⟩ 1)

end Masullo.ADIII
