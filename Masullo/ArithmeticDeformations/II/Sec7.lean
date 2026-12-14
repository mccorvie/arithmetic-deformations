module

public import Masullo.ArithmeticDeformations.II.Sec7i
public import Mathlib.Algebra.Homology.Double
import Masullo.ArithmeticDeformations.II.Sec7_Imports

/-! ADII v1, §7, pp. 13–16. Functoriality, étale hyperdescent and globalization.
Example 7.3.1 computes the point and the completed Jackson line. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P" => MvPolynomial (Fin 1) S
local notation "t" => (MvPolynomial.X (0 : Fin 1) : P)
local notation "SmoothZ" => smoothRings.FullSubcategory
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Example 7.3.1, p. 16. On the integral point, the empty finite
presentation has constant coefficient algebra and its normalization is the
completed base concentrated in degree zero. -/
theorem point_empty_stage (A : SmoothZ) (_ : A.obj ≃+* ℤ) :
    ∃ (V : generatingSets A.obj), V.val = ∅ ∧
      Nonempty (finiteCech (stage A V) ≅ (Functor.const SimplexCategory).obj (CommAlgCat.of Sh Sh)) ∧
      Nonempty (normalize (finiteCech (stage A V)) ≅
        (CochainComplex.single₀ (ModuleCat.{0} Sh)).obj (ModuleCat.of Sh Sh)) := by sorry

/-- Paper: Example 7.3.1, p. 16. On the line the differential on completed
polynomials is the completed S-linear Jackson derivative in its single variable. -/
@[expose] def lineDerivative : AdicCompletion Ih P →ₗ[Sh] AdicCompletion Ih P :=
  AdicCompletion.map Ih (jacksonPolynomial (0 : Fin 1))

section JacksonLineHelpers

private theorem s7_jackson_monomial (m : Fin 1 →₀ ℕ) (a : S) :
    jacksonPolynomial (0 : Fin 1) (MvPolynomial.monomial m a) =
      qInt (m 0) • MvPolynomial.monomial (m - Finsupp.single 0 1) a :=
  Finsupp.lsum_single S (fun d : Fin 1 →₀ ℕ =>
    qInt (d 0) • MvPolynomial.monomial (d - Finsupp.single 0 1)) m a

private theorem s7_qInt_zero : qInt 0 = 0 := by
  rw [qInt_eq_sum]; rfl

private theorem s7_jackson_pow (k : ℕ) :
    jacksonPolynomial (0 : Fin 1) (t ^ k) = qInt k • t ^ (k - 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, s7_jackson_monomial, MvPolynomial.X_pow_eq_monomial,
    Finsupp.single_eq_same, ← Finsupp.single_tsub]

/-- The coefficient of `t^n` after the Jackson derivative is `[n+1]_q` times the
coefficient of `t^(n+1)`, on uncompleted polynomials. -/
private theorem s7_coeff_jackson (n : ℕ) :
    (MvPolynomial.lcoeff S (Finsupp.single (0 : Fin 1) n)) ∘ₗ jacksonPolynomial (0 : Fin 1) =
      qInt (n+1) • MvPolynomial.lcoeff S (Finsupp.single (0 : Fin 1) (n+1)) := by
  refine MvPolynomial.linearMap_ext fun m => LinearMap.ext fun a => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, s7_jackson_monomial, map_smul,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  obtain ⟨k, rfl⟩ : ∃ k, m = Finsupp.single 0 k :=
    ⟨m 0, Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]⟩
  rw [Finsupp.single_eq_same, ← Finsupp.single_tsub]
  simp only [(Finsupp.single_injective (0 : Fin 1)).eq_iff]
  rcases k with _ | k
  · rw [s7_qInt_zero, zero_smul]
    split_ifs <;> simp_all
  · simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
    split_ifs <;> simp_all

/-- Completion commutes with scaling a linear functional by an element of `S`. -/
private theorem s7_map_smul (f : P →ₗ[S] S) (c : S) (z : AdicCompletion Ih P) :
    AdicCompletion.map Ih (c • f) z = algebraMap S Sh c * AdicCompletion.map Ih f z := by
  rw [← Algebra.smul_def]
  refine AdicCompletion.ext fun n => ?_
  rw [AdicCompletion.map_val_apply, AdicCompletion.val_smul_apply, AdicCompletion.map_val_apply]
  induction z.val n using Submodule.Quotient.induction_on with
  | H x => rfl

end JacksonLineHelpers

/-- Paper: Example 7.3.1, p. 16. The constant monomial has zero Jackson differential. -/
theorem lineDerivative_one : lineDerivative (AdicCompletion.of Ih P 1) = 0 := by
  rw [lineDerivative, AdicCompletion.map_of, ← pow_zero t, s7_jackson_pow, s7_qInt_zero, zero_smul,
    map_zero]

/-- Paper: Example 7.3.1, p. 16. On t to the power m+1 the differential
has coefficient [m+1]q in degree m. -/
theorem lineDerivative_power (m : ℕ) :
    lineDerivative (AdicCompletion.of Ih P (t^(m+1))) =
      algebraMap S Sh (qInt (m+1)) • AdicCompletion.of Ih P (t^m) := by
  rw [lineDerivative, AdicCompletion.map_of, s7_jackson_pow, Nat.add_sub_cancel, map_smul,
    algebraMap_smul]

/-- Paper: Example 7.3.1, p. 16. The line has two copies of the h-adically
completed polynomial module in cochain degrees zero and one. -/
@[expose] def lineComplex : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  HomologicalComplex.double (ModuleCat.ofHom lineDerivative) (c := ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl)

/-- Paper: Example 7.3.1, p. 16. This two-term Jackson complex represents the
value of the common functor on the integral affine line. -/
theorem line_comparison (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) :
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    Nonempty (Q.obj lineComplex ≅ Q.obj (cochains.obj A)) := by sorry

/-- Paper: Example 7.3.1, p. 16. The coefficient of t to the m extends
linearly to the completed polynomial module by taking compatible coefficients. -/
@[expose] def lineCoeff (m : ℕ) : AdicCompletion Ih P →ₗ[Sh] Sh :=
  AdicCompletion.map Ih (MvPolynomial.lcoeff S (Finsupp.single (0 : Fin 1) m))

section LineCoeffHelpers

private theorem s7_lineCoeff_coe (n : ℕ) : ⇑(lineCoeff n) =
    ⇑(AdicCompletion.map Ih (MvPolynomial.lcoeff S (Finsupp.single (0 : Fin 1) n))) := rfl

/-- Coefficient extraction after the completed Jackson derivative. -/
private theorem s7_lineCoeff_lineDerivative (n : ℕ) (z : AdicCompletion Ih P) :
    lineCoeff n (lineDerivative z) = algebraMap S Sh (qInt (n+1)) * lineCoeff (n+1) z := by
  rw [s7_lineCoeff_coe, s7_lineCoeff_coe, lineDerivative, AdicCompletion.map_comp_apply,
    s7_coeff_jackson, s7_map_smul]

private theorem s7_lineCoeff_of (n m : ℕ) :
    lineCoeff n (AdicCompletion.of Ih P (t ^ m)) = if m = n then 1 else 0 := by
  rw [s7_lineCoeff_coe, AdicCompletion.map_of, MvPolynomial.lcoeff_apply,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hmn : m = n
  · rw [ite_eq_left (congrArg _ hmn), ite_eq_left hmn]
    exact map_one (algebraMap S Sh)
  · rw [ite_eq_right (fun h => hmn (Finsupp.single_injective 0 h)), ite_eq_right hmn]
    exact map_zero (AdicCompletion.of Ih S)

private theorem s7_aug_algebraMap (p : S) :
    completedBaseAug (algebraMap S Sh p) = Polynomial.eval 1 p := by
  dsimp only [completedBaseAug]
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))).commutes p]
  rfl

private theorem s7_eval_qInt (k : ℕ) : Polynomial.eval 1 (qInt k) = k := by
  rw [qInt_eq_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

private theorem s7_iso_inv_hom {X Y : ModuleCat.{0} Sh} (e : X ≅ Y) (y : Y) :
    e.hom (e.inv y) = y := by
  rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]

private theorem s7_iso_hom_inv {X Y : ModuleCat.{0} Sh} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x := by
  rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]

end LineCoeffHelpers

/-- Paper: Example 7.3.1, p. 16. The canonical identification of degree-one
cohomology with the completed cokernel sends a cycle to the class of its
one-form coefficient. -/
theorem line_homology :
    let e := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom lineDerivative)
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl) (by decide)
    ∃ φ : lineComplex.homology 1 ≅ ModuleCat.of Sh (AdicCompletion Ih P ⧸ LinearMap.range lineDerivative),
      ∀ z : lineComplex.cycles 1, φ.hom (lineComplex.homologyπ 1 z) =
        Submodule.Quotient.mk (e.hom (lineComplex.iCycles 1 z)) := by
  intro e
  let K := lineComplex
  have hrel : (ComplexShape.up ℕ).Rel 0 1 := rfl
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 := (ComplexShape.up ℕ).prev_eq' hrel
  have hnext : (ComplexShape.up ℕ).next 1 = 2 := (ComplexShape.up ℕ).next_eq' rfl
  have hd12 : K.d 1 2 = 0 := HomologicalComplex.double_d_eq_zero₀ _ _ 1 2 (by decide)
  let e0 := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom lineDerivative) hrel
  have hd01 : K.d 0 1 = e0.hom ≫ ModuleCat.ofHom lineDerivative ≫ e.inv :=
    HomologicalComplex.double_d _ hrel (by decide)
  let ψ := K.iCyclesIso 1 2 hnext hd12
  let Q := ModuleCat.of Sh (AdicCompletion Ih P ⧸ LinearMap.range lineDerivative)
  let g : K.cycles 1 ⟶ Q :=
    K.iCycles 1 ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.range lineDerivative).mkQ
  have hinj : Function.Injective (K.iCycles 1) := fun a b hab => by
    rw [← s7_iso_hom_inv ψ a, ← s7_iso_hom_inv ψ b]
    exact congrArg ψ.inv hab
  have hti (x : K.X 0) : K.iCycles 1 (K.toCycles 0 1 x) = e.inv (lineDerivative (e0.hom x)) := by
    rw [← ModuleCat.comp_apply, K.toCycles_i, hd01]
    rfl
  have hexact : Function.Exact (K.toCycles 0 1).hom g.hom := by
    intro y
    constructor
    · intro hy
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
      refine ⟨e0.inv w, hinj ((hti (e0.inv w)).trans ?_)⟩
      rw [s7_iso_inv_hom, hw]
      exact s7_iso_hom_inv e _
    · rintro ⟨x, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change e.hom (K.iCycles 1 (K.toCycles 0 1 x)) ∈ _
      rw [hti x, s7_iso_inv_hom]
      exact LinearMap.mem_range_self _ _
  have hsurj : Function.Surjective g.hom := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨ψ.inv (e.inv x), ?_⟩
    change Submodule.Quotient.mk (e.hom (K.iCycles 1 (ψ.inv (e.inv x)))) = _
    exact congrArg _ ((congrArg e.hom (s7_iso_inv_hom ψ (e.inv x))).trans (s7_iso_inv_hom e x))
  let hc := ModuleCat.isColimitCokernelCofork (K.toCycles 0 1) g hexact hsurj
  refine ⟨IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel 0 1 hprev) hc, fun z => ?_⟩
  have := IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel 0 1 hprev) hc
    WalkingParallelPair.one
  rw [← ModuleCat.comp_apply]
  exact congrArg (fun f => f z) this

/-- Paper: Example 7.3.1, p. 16. For every m+1 the indicated monomial class splits
off the cyclic quotient, retracted by coefficient extraction modulo [m+1]q. -/
theorem line_summand (m : ℕ) :
    let H := AdicCompletion Ih P ⧸ LinearMap.range lineDerivative
    let J : Ideal Sh := Ideal.span {algebraMap S Sh (qInt (m+1))}
    ∃ (incl : (Sh ⧸ J) →ₗ[Sh] H) (retr : H →ₗ[Sh] Sh ⧸ J),
        incl 1 = Submodule.Quotient.mk (AdicCompletion.of Ih P (t^m)) ∧
        (∀ z : AdicCompletion Ih P, retr (Submodule.Quotient.mk z) = Ideal.Quotient.mk J (lineCoeff m z)) ∧
        retr.comp incl = LinearMap.id := by
  intro H J
  let u : H := Submodule.Quotient.mk (AdicCompletion.of Ih P (t^m))
  have hJ : J ≤ LinearMap.ker (LinearMap.toSpanSingleton Sh H u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      ← Submodule.Quotient.mk_smul, ← lineDerivative_power, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have hR : LinearMap.range lineDerivative ≤ LinearMap.ker (J.mkQ ∘ₗ lineCoeff m) := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, s7_lineCoeff_lineDerivative]
    exact J.mul_mem_right _ (Ideal.subset_span rfl)
  refine ⟨J.liftQ _ hJ, (LinearMap.range lineDerivative).liftQ _ hR, ?_, fun z => rfl, ?_⟩
  · rw [← map_one (Ideal.Quotient.mk J), ← Ideal.Quotient.mk_eq_mk, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply]
    exact one_smul Sh u
  · refine Submodule.linearMap_qext _ (LinearMap.ext_ring ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_smul, Submodule.liftQ_apply, LinearMap.comp_apply,
      s7_lineCoeff_of, ite_eq_left rfl]
    rfl

/-- Paper: Example 7.3.1, p. 16. Specialization of each positive Jackson
monomial differential gives the integer m+1 times t to the m. -/
theorem line_classical (m : ℕ) :
    let x := lineDerivative (AdicCompletion.of Ih P (t^(m+1)))
    (∀ n, completedBaseAug (lineCoeff n x) = if n = m then ((m : ℤ)+1) else 0) := by
  intro x n
  rw [show x = lineDerivative (AdicCompletion.of Ih P (t^(m+1))) from rfl,
    s7_lineCoeff_lineDerivative, s7_lineCoeff_of, map_mul, s7_aug_algebraMap, s7_eval_qInt]
  split_ifs with h1 h2 h2
  · subst h2; rw [map_one]; push_cast; ring
  · omega
  · omega
  · rw [map_zero, mul_zero]

/-- Paper: Example 7.3.1, p. 16. At m+1 = 2 the class of t dt in the
completed cokernel survives, and coefficient extraction sends it to one. -/
theorem line_nonzero :
    Submodule.Quotient.mk (p := LinearMap.range lineDerivative) (AdicCompletion.of Ih P t) ≠ 0 ∧
      lineCoeff 1 (AdicCompletion.of Ih P t) = 1 := by
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have h1 := congrArg (fun y => completedBaseAug (lineCoeff 1 y)) hz
    rw [s7_lineCoeff_lineDerivative, ← pow_one t, s7_lineCoeff_of, ite_eq_left rfl, map_one,
      map_mul, s7_aug_algebraMap, s7_eval_qInt] at h1
    omega
  · rw [← pow_one t, s7_lineCoeff_of, ite_eq_left rfl]

end Masullo.ADII.Affine
