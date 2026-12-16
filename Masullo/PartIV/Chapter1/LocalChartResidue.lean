module

public import Masullo.PartIV.Chapter1.LocalChartTorsion
public import Masullo.PartIV.Chapter1.LocalChartIdempotents
import Masullo.PartIV.Chapter1.LocalChartResidue_Imports

/-! Complete IV.1.4 (2026-12-13), inertia and the unramified coefficient model (p. 387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

variable {v : ChartPlace H}

open LocalChart

/-- Paper: Complete IV.1.4.2.2, p. 387. Integral and mixed charts in the
same parameter after finite extension. The maps to the mixed charts are
the restrictions on Laurent series. The constants there include all of L. -/
structure SplittingCharts (T : TowerParameter v M) (D : CoeffField v)
    (N : ℕ) where
  charts : Exhaustion D N
  point : ChartPoint T charts.integral
  mixed : ∀ m, ChartPoint T (charts.mixed m)
  scalar : ∀ m, D.L →+* (charts.mixed m).test.carrier
  scalar_coeff : ∀ m b i, (charts.mixed m).coeff (scalar m b) i =
    if i.val = 0 then b else 0
  continuous : ∀ m, Continuous ((scalar m).comp (algebraMap (v.w.adicCompletion H) D.L))
  plus : ∀ m b, Valued.v b ≤ 1 → scalar m b ∈ (charts.mixed m).test.plus
  commutes : ∀ m, ((scalar m).comp (algebraMap (v.w.adicCompletion H) D.L)).comp
    (algebraMap (𝓞 H) (v.w.adicCompletion H)) = (charts.mixed m).test.algebraMapB
  restrict_pt : ∀ m, point.pt.map (charts.res m) = (mixed m).pt

section MixedConstants

open Topology

private theorem mixedConstant_exists {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab)) (x : D.L) :
    ∃ y, ∀ i, A.coeff y i = if i.val = 0 then x else 0 := by
  let f : exponents v.p → D.L := fun i ↦ if i.val = 0 then x else 0
  have hc (r : ℚ) : Converges D r f := by
    intro c
    apply (Set.finite_singleton (0 : exponents v.p)).subset
    intro i hi
    exact Subtype.ext (Classical.byContradiction (fun h ↦ hi.1 (ite_eq_right h)))
  obtain ⟨y, hy⟩ := (A.range f).mpr ⟨hc _, hc _⟩
  exact ⟨y, congrFun hy⟩

private theorem constant_mul_coeff {D : CoeffField v} {B : Band} (A : LaurentChart D B)
    {x : D.L} {z : A.test.carrier} (hz : ∀ i, A.coeff z i = if i.val = 0 then x else 0)
    (y : A.test.carrier) (i : exponents v.p) : A.coeff (z * y) i = x * A.coeff y i := by
  have hs (j : exponents v.p) (hj : j ≠ 0) : A.coeff z j * A.coeff y (i - j) = 0 := by
    have hj' : j.val ≠ 0 := fun h ↦ hj (Subtype.ext h)
    rw [hz, ite_eq_right hj', zero_mul]
  rw [(A.convolution z y i).unique (hasSum_single 0 hs), sub_zero, hz,
    ite_eq_left (show (0 : exponents v.p).val = 0 from rfl)]

private def mixedConstant {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab)) :
    D.L →+* A.test.carrier := by
  let f x := (mixedConstant_exists A x).choose
  have hf (x : D.L) (i : exponents v.p) :
      A.coeff (f x) i = if i.val = 0 then x else 0 := (mixedConstant_exists A x).choose_spec i
  exact {
    toFun := f
    map_one' := A.ext (fun i ↦ (hf 1 i).trans (A.one i).symm)
    map_zero' := A.ext (fun i ↦ by rw [hf, map_zero, Pi.zero_apply, ite_self])
    map_mul' := fun x y ↦ A.ext fun i ↦ by
      rw [hf, constant_mul_coeff A (hf x), hf, mul_ite, mul_zero]
    map_add' := fun x y ↦ A.ext fun i ↦ by
      rw [hf, map_add, Pi.add_apply, hf, hf]
      split <;> simp only [add_zero] }

private theorem mixedConstant_coeff {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab))
    (x : D.L) (i : exponents v.p) :
    A.coeff (mixedConstant A x) i = if i.val = 0 then x else 0 :=
  (mixedConstant_exists A x).choose_spec i

private theorem mixedConstant_bounded {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab))
    {x : D.L} {r c : ℚ} (h : x ≠ 0 → -c ≤ r * ord D x) :
    BoundedAt D r c (A.coeff (mixedConstant A x)) := by
  intro i hi
  rw [mixedConstant_coeff] at hi ⊢
  by_cases hz : i.val = 0
  · simp only [ite_eq_left hz] at hi ⊢
    simpa only [weight, hz, zero_add] using h hi
  · exact (hi (ite_eq_right hz)).elim

private theorem valuationBall_mem_nhds {K : Type u} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] {x : K} (hx : x ≠ 0) :
    {y : K | Valued.v y < Valued.v x} ∈ 𝓝 0 := by
  have he : {y : K | Valued.v y < Valued.v x} =
      {y : K | Valued.v.restrict y < Valued.v.restrict x} :=
    Set.ext (fun y ↦ by
      change Valued.v y < Valued.v x ↔ Valued.v.restrict y < Valued.v.restrict x
      exact (Valuation.restrict_lt_iff Valued.v).symm)
  rw [he]
  exact (Valued.isOpen_ball K _).mem_nhds (by
    simpa only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff, map_zero] using
      (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr hx)))

private theorem uniformizer_ne_zero (D : CoeffField v) : D.uniformizer ≠ 0 :=
  Valued.v.ne_zero_iff.mp (D.normalized.trans_ne WithZero.exp_ne_zero)

private theorem mixedConstant_continuous {D : CoeffField v} {a b : ℚ}
    {ha : 0 < a} {hab : a < b} (A : LaurentChart D (.mixed a b ha hab)) :
    Continuous (mixedConstant A) := by
  apply continuous_of_continuousAt_zero (mixedConstant A)
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨c, hc⟩ := (A.topology U).mp hU
  -- At exponent zero the two endpoint conditions give two lower bounds on the order.
  let q := max (-c / a) (-c / b)
  have he : (0 : ℚ) < D.e := by exact_mod_cast D.e.pos
  obtain ⟨n, hn⟩ := exists_nat_gt (q * D.e)
  apply Filter.mem_of_superset (valuationBall_mem_nhds (pow_ne_zero n (uniformizer_ne_zero D)))
  intro x hx
  apply hc
  have horder (h : x ≠ 0) : q ≤ ord D x := by
    have hv : Valued.v x < WithZero.exp (-(n : ℤ)) := by
      simpa only [Set.mem_ofPred_eq, map_pow, D.normalized,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one] using hx
    have hlog := (WithZero.log_lt_iff_lt_exp (Valued.v.ne_zero_iff.mpr h)).mpr hv
    have hn' : (n : ℤ) ≤ -WithZero.log (Valued.v x) := by omega
    have hcast : (-(WithZero.log (Valued.v x) : ℤ) : ℚ) ≥ n := by exact_mod_cast hn'
    exact (le_div_iff₀ he).mpr (hn.le.trans hcast)
  have bound (r : ℚ) (hr : 0 < r) (hq : -c / r ≤ q) :
      BoundedAt D r c (A.coeff (mixedConstant A x)) :=
    mixedConstant_bounded A (fun h ↦
      ((div_le_iff₀ hr).mp (hq.trans (horder h))).trans_eq (mul_comm _ _))
  exact ⟨bound a ha (le_max_left _ _), bound b (ha.trans hab) (le_max_right _ _)⟩

private theorem coeffField_algebraMap_continuous (D : CoeffField v) :
    Continuous (algebraMap (v.w.adicCompletion H) D.L) := by
  apply continuous_of_continuousAt_zero (algebraMap (v.w.adicCompletion H) D.L)
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero D.L _).tendsto_right_iff]
  intro γ _
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
    (x := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) ((map_ne_zero _).mpr γ.ne_zero)
  have hπ : (v.π : v.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (by rw [v.uniformizer]; exact WithZero.exp_ne_zero)
  apply Filter.mem_of_superset (valuationBall_mem_nhds (pow_ne_zero n hπ))
  intro x hx
  change Valued.v.restrict (algebraMap (v.w.adicCompletion H) D.L x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, D.extends_val]
  have hv : Valued.v x ≤ WithZero.exp (-(n : ℤ)) := le_of_lt (by
    simpa only [Set.mem_ofPred_eq, map_pow, v.uniformizer, ← WithZero.exp_nsmul,
      nsmul_eq_mul, mul_neg_one] using hx)
  have h1 : Valued.v x ≤ 1 := hv.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hp := pow_le_pow_of_le_one zero_le h1 D.e.pos
  rw [pow_one] at hp
  exact hp.trans_lt (hv.trans_lt hn)

end MixedConstants

/-- Paper: Complete IV.1.4.2.2, p. 387. The analytic charts work over every
finite extension of K, including ramified splitting fields. -/
theorem splittingCharts_nonempty (T : TowerParameter v M) (D : CoeffField v)
    (N : ℕ) (hN : 1 < N) : Nonempty (SplittingCharts T D N) := by
  let X := exhaust (laurentChart_nonempty D (.integral N hN)).some
  let x := (chartPoint_nonempty T X.integral).some
  let y := fun m ↦ (chartPoint_nonempty T (X.mixed m)).some
  refine ⟨⟨X, x, y, fun m ↦ mixedConstant (X.mixed m),
    fun m ↦ mixedConstant_coeff (X.mixed m), ?_, ?_, ?_, ?_⟩⟩
  · intro m
    exact (mixedConstant_continuous (X.mixed m)).comp (coeffField_algebraMap_continuous D)
  · intro m b hb
    rw [(X.mixed m).plus, Huber.mem_powerBoundedSubring]
    have hpu : Huber.IsPseudoUniformizer D.uniformizer := Huber.isPseudoUniformizer_iff.mpr
      ⟨isUnit_iff_ne_zero.mpr (uniformizer_ne_zero D),
        Valued.tendsto_zero_pow_of_le_exp_neg_one D.normalized.le⟩
    exact Huber.IsPowerBounded.map_of_isPseudoUniformizer hpu
      (mixedConstant_continuous (X.mixed m)).continuousAt
      ((Huber.isBounded_valuationSubring D.L).isPowerBounded_of_mem
        ((Valued.v.mem_valuationSubring_iff b).mpr hb))
  · intro m
    apply RingHom.ext
    intro b
    apply (X.mixed m).ext
    intro i
    exact (mixedConstant_coeff (X.mixed m) _ i).trans ((X.mixed m).constants b i).symm
  · intro m
    exact (x.restrict (y m) (X.res m) (X.res_coeff m)).1

variable {T : TowerParameter v M} {D : CoeffField v} {N : ℕ}

/-- The actual test over K at a finite upper endpoint. -/
@[expose] def SplittingCharts.band (S : SplittingCharts T D N) (m : {M : ℕ // N < M}) :
    LocalTestOverX M v.w where
  toTestOverX := ⟨(S.charts.mixed m).test, (S.mixed m).pt⟩
  toK := (S.scalar m).comp (algebraMap (v.w.adicCompletion H) D.L)
  continuous_toK := S.continuous m
  toK_map_plus b hb := S.plus m _ (by
    rw [D.extends_val]
    exact pow_le_one₀ zero_le ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp hb))
  toK_comp_algebraMapB := S.commutes m

/-- Restriction as a morphism of tests over X, for evaluating Y. -/
@[expose] def SplittingCharts.res (S : SplittingCharts T D N) (m : {M : ℕ // N < M}) :
    S.point.testOverV.toTestOverX ⟶ (S.band m).toTestOverX :=
  ⟨S.charts.res m, S.restrict_pt m⟩

/-- Paper: Complete IV.1.4.2.2, p. 387. Inertia acts trivially on the
residue field of L. Reduction is modulo its maximal ideal. -/
@[expose] def LocalChart.CoeffField.Inertia (D : CoeffField v)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) : Prop :=
  ∀ b, Valued.v b ≤ 1 → Valued.v (σ b - b) < 1

namespace HorizontalComparison

variable (C : HorizontalComparison M)

/-- Paper: Complete IV.1.4.2.2, p. 387. L splits the local coefficient
algebra when evaluation on its L-valued points gives a product of copies of L. -/
@[expose] def Splits (D : CoeffField v) : Prop :=
  let K := v.w.adicCompletion H
  let P := K ⊗[H] C.P.V.unop.obj
  ∃ e : (D.L ⊗[K] P) ≃ₐ[D.L] ((P →ₐ[K] D.L) → D.L),
    ∀ r s, e (1 ⊗ₜ[K] r) s = s r

section FieldSplitting

private theorem split_coordinates (L : Type u) [Field L] (n : ℕ) :
    Function.Bijective (fun i : Fin n ↦ Pi.evalAlgHom L (fun _ : Fin n ↦ L) i) := by
  classical
  constructor
  · intro i j h
    by_contra hij
    have he := AlgHom.congr_fun h (Pi.single i (1 : L))
    have hzero : (1 : L) = 0 := by
      simpa only [Pi.evalAlgHom_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] using he
    exact one_ne_zero hzero
  · intro f
    let p : PrimeSpectrum (Fin n → L) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
    obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
    refine ⟨i, (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L (Fin n → L)).injective ?_⟩
    refine (PrimeSpectrum.ext ?_).trans hq
    have hbot : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
    rw [Algebra.IsFiniteSplit.coe_algHomEquivPrimeSpectrum, PrimeSpectrum.comap_asIdeal,
      hbot, RingHom.ker_eq_comap_bot]
    rfl

private theorem canonical_split (K L P : Type u) [Field K] [Field L] [CommRing P]
    [Algebra K L] [Algebra K P] [Algebra.IsFiniteSplit L (L ⊗[K] P)] :
    ∃ e : (L ⊗[K] P) ≃ₐ[L] ((P →ₐ[K] L) → L), ∀ r s, e (1 ⊗ₜ[K] r) s = s r := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L (L ⊗[K] P)
  let labels : Fin n ≃ (P →ₐ[K] L) :=
    (Equiv.ofBijective _ (split_coordinates L n)).trans
      ((e.arrowCongr (AlgEquiv.refl : L ≃ₐ[L] L)).symm.trans
        (AlgHom.liftEquiv K L P L).symm)
  refine ⟨e.trans (AlgEquiv.piCongrLeft' L (fun _ ↦ L) labels), ?_⟩
  intro r s
  obtain ⟨i, rfl⟩ := labels.surjective s
  have he : labels i r = e (1 ⊗ₜ[K] r) i := rfl
  rw [AlgEquiv.trans_apply, AlgEquiv.piCongrLeft'_apply, he]
  exact congrArg (e (1 ⊗ₜ[K] r)) (labels.symm_apply_apply i)

private theorem split_over_numberField (A : Type u) [CommRing A] [Algebra H A]
    [Module.Finite H A] [Algebra.Etale H A] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra H E) (_ : NumberField E),
      IsGalois H E ∧ Algebra.IsFiniteSplit E (E ⊗[H] A) := by
  obtain ⟨B, _, _, _, _, _, hsplit⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (Module.rankAtStalk_eq_finrank_of_free (R := H) (M := A))
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective H B).nontrivial
  let m : MaximalSpectrum B := Classical.choice inferInstance
  let Q := B ⧸ m.asIdeal
  let : Field Q := Ideal.Quotient.field m.asIdeal
  let f : Q →ₐ[H] AlgebraicClosure H := IsAlgClosed.lift
  let E := IntermediateField.normalClosure H Q (AlgebraicClosure H)
  let g : B →ₐ[H] E :=
    (f.codRestrict E.toSubalgebra (fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩)).comp
      (Ideal.Quotient.mkₐ H m.asIdeal)
  let : Algebra B E := g.toRingHom.toAlgebra
  have : IsScalarTower H B E := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  refine ⟨E, inferInstance, inferInstance, NumberField.of_module_finite H E, inferInstance, ?_⟩
  exact Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange H B E E A)

end FieldSplitting

open scoped AdicCompletionExtension in
/-- Paper: Complete IV.1.4.2.2, p. 387. A finite Galois splitting field exists. -/
theorem splittingField_exists (v : ChartPlace H) :
    ∃ D : CoeffField v, IsGalois (v.w.adicCompletion H) D.L ∧ C.Splits D := by
  classical
  let A := C.P.V.unop.obj
  have : Module.Finite H A := inferInstanceAs (Module.Finite H C.P.V.unop)
  have : Algebra.Etale H A := inferInstanceAs (Algebra.Etale H C.P.V.unop)
  obtain ⟨E, _, _, _, _, _⟩ := split_over_numberField (H := H) A
  have : v.w.asIdeal.IsMaximal := v.w.isMaximal
  obtain ⟨q, hq, hqv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.w.asIdeal
  let w : HeightOneSpectrum (𝓞 E) := ⟨q, hq.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.w.ne_bot q⟩
  have : w.asIdeal.LiesOver v.w.asIdeal := hqv
  let K := v.w.adicCompletion H
  let L := w.adicCompletion E
  have he := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.w.ne_bot
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  let D : CoeffField v := {
    L := L
    e := ⟨_, he⟩
    extends_val := fun x ↦ by
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      exact HeightOneSpectrum.valued_adicCompletionExtension H E v.w w x
    uniformizer := π
    normalized := hπ }
  have hsplit : Algebra.IsFiniteSplit L (L ⊗[H] A) := Algebra.IsFiniteSplit.of_algEquiv
    (Algebra.TensorProduct.cancelBaseChange H E L L A)
  have hsplit' : Algebra.IsFiniteSplit L (L ⊗[K] (K ⊗[H] A)) :=
    Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange H K L L A).symm
  exact ⟨D, HeightOneSpectrum.isGalois_adicCompletion v.w w, canonical_split K L (K ⊗[H] A)⟩

/-- The finite étale algebra of Y on the integral splitting chart. -/
@[expose] def chartAlgebra (S : SplittingCharts T D N) :
    CommAlgCat.FiniteEtale.{u} S.charts.integral.test.carrier :=
  C.Y.cover.alg S.point.testOverV.toTestOverX

/-- Paper: Complete IV.1.4.2.2, p. 387. An extended sheet indexed by s
restricts to the factor where the *given* mixed isomorphism acts by
evaluation at s. Orthogonality and the sum decomposition are retained. -/
structure ExtendedSheets (S : SplittingCharts T D N) where
  idempotent : ((v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) →ₐ[v.w.adicCompletion H] D.L) →
    (C.chartAlgebra S).obj
  rankOne : ∀ s, IsSheet S.charts.integral.test.carrier (idempotent s)
  orthogonal : ∀ s t, s ≠ t → idempotent s * idempotent t = 0
  total : ∀ [Fintype ((v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) →ₐ[v.w.adicCompletion H] D.L)],
    ∑ s, idempotent s = 1
  agrees : ∀ m s (r : C.P.V.unop.obj),
    let W := S.band m
    letI : Algebra H W.test.carrier := W.instAlgebraH
    let e := C.Y.cover.pullbackMap (S.res m) (idempotent s)
    C.mixedIso v W (1 ⊗ₜ[H] r) * e =
      algebraMap W.toTestOverX.test.carrier (C.Y.cover.alg W.toTestOverX).obj
        (S.scalar m (s ((1 : v.w.adicCompletion H) ⊗ₜ[H] r))) * e

section SheetExtension

private def bandTransition (S : SplittingCharts T D N)
    (m k : {M : ℕ // N < M}) (h : m ≤ k) : (S.band k).Hom (S.band m) := by
  let f := S.charts.transition m k h
  refine ⟨⟨f, ((S.mixed k).restrict (S.mixed m) f (S.charts.transition_coeff m k h)).1⟩, ?_⟩
  ext b
  apply (S.charts.mixed m).ext
  intro i
  exact (congrFun (S.charts.transition_coeff m k h _) i).trans
    ((S.scalar_coeff k _ i).trans (S.scalar_coeff m _ i).symm)

private theorem bandTransition_scalar (S : SplittingCharts T D N)
    (m k : {M : ℕ // N < M}) (h : m ≤ k) (b : D.L) :
    (bandTransition S m k h).hom.toRingHom (S.scalar k b) = S.scalar m b := by
  apply (S.charts.mixed m).ext
  intro i
  exact (congrFun (S.charts.transition_coeff m k h _) i).trans
    ((S.scalar_coeff k b i).trans (S.scalar_coeff m b i).symm)

-- Work over arbitrary tests so that the tensor product always uses the map of tests.
private def coverBaseChange (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  AlgEquiv.ofBijective (baseChangeHom M f (Y.pullbackMap f) (Y.pullbackMap_algebraMap f))
    (Y.isBaseChange f)

private theorem coverBaseChange_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (b : V.test.carrier) (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    coverBaseChange Y f (b ⊗ₜ[U.test.carrier] x) =
      algebraMap V.test.carrier (Y.alg V).obj b * Y.pullbackMap f x := rfl

private theorem coverBaseChange_one (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (x : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
    coverBaseChange Y f ((1 : V.test.carrier) ⊗ₜ[U.test.carrier] x) = Y.pullbackMap f x := by
  exact (coverBaseChange_tmul Y f 1 x).trans
    (by rw [map_one, one_mul])

private theorem cover_comp_apply (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (f : U ⟶ V) (g : V ⟶ W) (x : (Y.alg U).obj) :
    Y.pullbackMap (f ≫ g) x = Y.pullbackMap g (Y.pullbackMap f x) :=
  RingHom.congr_fun (Y.pullbackMap_comp f g) x

private theorem cover_scalar_apply (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (f : U ⟶ V) (b : U.test.carrier) :
    Y.pullbackMap f (algebraMap U.test.carrier (Y.alg U).obj b) =
      algebraMap V.test.carrier (Y.alg V).obj (f.hom.toRingHom b) :=
  RingHom.congr_fun (Y.pullbackMap_algebraMap f) b

variable {I : Type u} [Fintype I] [DecidableEq I]

-- Transport the given mixed comparison along the splitting over L, keeping its labels.
private def bandProductEquiv (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m : {M : ℕ // N < M}) :
    (C.Y.cover.alg (S.band m).toTestOverX).obj ≃ₐ[(S.band m).test.carrier]
      (I → (S.band m).test.carrier) := by
  let K := v.w.adicCompletion H
  let A := C.P.V.unop.obj
  let W := S.band m
  let R := W.test.carrier
  let : Algebra H R := W.instAlgebraH
  let : Algebra H D.L := ((algebraMap K D.L).comp (algebraMap H K)).toAlgebra
  let : Algebra D.L R := (S.scalar m).toAlgebra
  have : IsScalarTower H K D.L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower H D.L R := IsScalarTower.of_algebraMap_eq' rfl
  let eH := (Algebra.TensorProduct.cancelBaseChange H K D.L D.L A).symm.trans e
  exact (C.mixedIso v W).symm.trans <|
    (Algebra.TensorProduct.cancelBaseChange H D.L R R A).symm.trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) eH).trans
        (Algebra.TensorProduct.piScalarRight D.L R R I)

private theorem bandProductEquiv_tmul (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m : {M : ℕ // N < M})
    (b : (S.charts.mixed m).test.carrier) (r : C.P.V.unop.obj) (s : I) :
    let W := S.band m
    letI : Algebra H W.test.carrier := W.instAlgebraH
    bandProductEquiv C S e m (C.mixedIso v W (b ⊗ₜ[H] r)) s =
      S.scalar m (e (1 ⊗ₜ[v.w.adicCompletion H] (1 ⊗ₜ[H] r)) s) * b := by
  dsimp only [bandProductEquiv]
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

private theorem bandProductEquiv_natural (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m k : {M : ℕ // N < M}) (h : m ≤ k)
    (x : (C.Y.cover.alg (S.band k).toTestOverX).obj) (s : I) :
    bandProductEquiv C S e m (C.Y.cover.pullbackMap (bandTransition S m k h).toHom x) s =
      (bandTransition S m k h).hom.toRingHom (bandProductEquiv C S e k x s) := by
  let : Algebra H (S.band k).test.carrier := (S.band k).instAlgebraH
  let : Algebra H (S.band m).test.carrier := (S.band m).instAlgebraH
  obtain ⟨z, rfl⟩ := (C.mixedIso v (S.band k)).surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b r =>
    rw [(C.mixedIso_spec v).natural (bandTransition S m k h) b r]
    exact (bandProductEquiv_tmul C S e m ((bandTransition S m k h).hom.toRingHom b) r s).trans
      (by
        rw [bandProductEquiv_tmul C S e k b r s]
        let f := (bandTransition S m k h).hom.toRingHom
        exact (congrArg (fun z ↦ z * f b) (bandTransition_scalar S m k h _).symm).trans
          (map_mul f _ b).symm)

private theorem sheet_of_product {R E : Type u} [CommRing R] [CommRing E] [Algebra R E]
    (p : E ≃ₐ[R] (I → R)) (s : I) : IsSheet R (p.symm (Pi.single s 1)) := by
  refine ⟨?_, fun x ↦ ⟨p x s, ?_, fun b hb ↦ ?_⟩⟩
  · exact (show IsIdempotentElem (Pi.single s (1 : R)) by
      rw [IsIdempotentElem, ← Pi.single_mul, one_mul]).map p.symm
  · apply p.injective
    ext t
    by_cases h : t = s
    · subst t
      simp only [map_smul, map_mul, AlgEquiv.apply_symm_apply, Pi.smul_apply, Pi.mul_apply,
        Pi.single_eq_same, smul_eq_mul]
    · simp only [map_smul, map_mul, AlgEquiv.apply_symm_apply, Pi.smul_apply, Pi.mul_apply,
        Pi.single_eq_of_ne h, smul_zero, mul_zero]
  · have he := congrArg (fun z ↦ p z s) hb
    simpa only [map_smul, map_mul, AlgEquiv.apply_symm_apply, Pi.smul_apply, Pi.mul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] using he

-- This version presents the source as the scalar extension of the integral cover.
private def bandSplit (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m : {M : ℕ // N < M}) :
    ((S.charts.mixed m).test.carrier ⊗[S.charts.integral.test.carrier] (C.chartAlgebra S).obj)
      ≃ₐ[(S.charts.mixed m).test.carrier] (I → (S.charts.mixed m).test.carrier) := by
  let p := (coverBaseChange C.Y.cover (S.res m)).trans (bandProductEquiv C S e m)
  exact p

private theorem bandSplit_tmul (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m : {M : ℕ // N < M}) (b : (S.charts.mixed m).test.carrier)
    (x : (C.chartAlgebra S).obj) :
    bandSplit C S e m (b ⊗ₜ[S.charts.integral.test.carrier] x) =
      bandProductEquiv C S e m (algebraMap (S.band m).test.carrier
        (C.Y.cover.alg (S.band m).toTestOverX).obj b * C.Y.cover.pullbackMap (S.res m) x) :=
  congrArg (bandProductEquiv C S e m) (coverBaseChange_tmul C.Y.cover (S.res m) b x)

private theorem bandSplit_natural (S : SplittingCharts T D N)
    (e : (D.L ⊗[v.w.adicCompletion H] (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj))
      ≃ₐ[D.L] (I → D.L)) (m k : {M : ℕ // N < M}) (h : m ≤ k)
    (z : (S.charts.mixed k).test.carrier ⊗[S.charts.integral.test.carrier] (C.chartAlgebra S).obj)
    (s : I) :
    bandSplit C S e m (Algebra.TensorProduct.map (S.charts.transitionAlg m k h)
        (AlgHom.id _ _) z) s = S.charts.transitionAlg m k h (bandSplit C S e k z s) := by
  have hr : S.res k ≫ (bandTransition S m k h).toHom = S.res m := by
    apply TestOverX.Hom.ext
    apply UniformTateTest.Hom.ext
    exact RingHom.ext (S.charts.transition_res m k h)
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b x =>
    have hc := cover_comp_apply C.Y.cover (S.res k) (bandTransition S m k h).toHom x
    rw [hr] at hc
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, bandSplit_tmul, bandSplit_tmul]
    let a := algebraMap (S.band k).test.carrier (C.Y.cover.alg (S.band k).toTestOverX).obj b
    have hb := cover_scalar_apply C.Y.cover (bandTransition S m k h).toHom b
    have hm := map_mul (C.Y.cover.pullbackMap (bandTransition S m k h).toHom) a
      (C.Y.cover.pullbackMap (S.res k) x)
    exact (congrArg (fun w ↦ bandProductEquiv C S e m w s)
      ((congrArg₂ (· * ·) hb.symm hc).trans hm.symm)).trans
        (bandProductEquiv_natural C S e m k h _ s)

-- The coordinate idempotents form compatible families. After extension we can test
-- orthogonality and the sum on any one band by injectivity of restriction.
private theorem extend_product (X : Exhaustion D N)
    (E : Type u) [CommRing E] [Algebra X.integral.test.carrier E]
    [Module.Finite X.integral.test.carrier E] [Algebra.Etale X.integral.test.carrier E]
    (p : ∀ m, ((X.mixed m).test.carrier ⊗[X.integral.test.carrier] E)
      ≃ₐ[(X.mixed m).test.carrier] (I → (X.mixed m).test.carrier))
    (hp : ∀ m k h z s, p m (Algebra.TensorProduct.map (X.transitionAlg m k h)
      (AlgHom.id X.integral.test.carrier E) z) s = X.transitionAlg m k h (p k z s)) :
    ∃ x : I → E, (∀ s, IsSheet X.integral.test.carrier (x s)) ∧
      (∀ s t, s ≠ t → x s * x t = 0) ∧ (∀ [Fintype I], ∑ s, x s = 1) ∧
      ∀ m s, p m ((1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] x s) =
        Pi.single s 1 := by
  let d (s : I) : X.MixedIdempotent E := {
    val := fun m ↦ (p m).symm (Pi.single s 1)
    idem := fun m ↦ (sheet_of_product (p m) s).1
    compatible := fun m k h ↦ by
      apply (p m).injective
      funext t
      rw [hp, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      by_cases ht : t = s
      · subst t
        rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, map_zero] }
  choose x hx using fun s ↦ (X.extend_idempotent (d s)).exists
  have hres (m) (s : I) :
      p m ((1 : (X.mixed m).test.carrier) ⊗ₜ[X.integral.test.carrier] x s) =
        Pi.single s 1 := (congrArg (p m) ((hx s).2 m)).trans ((p m).apply_symm_apply _)
  let m : {M : ℕ // N < M} := ⟨N + 1, Nat.lt_succ_self N⟩
  let ι : E →ₐ[X.integral.test.carrier]
      (X.mixed m).test.carrier ⊗[X.integral.test.carrier] E := Algebra.TensorProduct.includeRight
  have hi : Function.Injective ι := X.finite_restriction_injective E m
  have hi' (s : I) : p m (ι (x s)) = Pi.single s 1 := hres m s
  refine ⟨x, fun s ↦ X.sheet_persists (x s) (hx s).1 m ?_, ?_, ?_, hres⟩
  · rw [(hx s).2 m]
    exact sheet_of_product (p m) s
  · intro s t hst
    apply hi
    apply (p m).injective
    rw [map_mul, map_mul, hi', hi', map_zero, map_zero, ← Pi.single_mul_left,
      Pi.single_eq_of_ne hst, mul_zero, Pi.single_zero]
  · intro inst
    apply hi
    apply (p m).injective
    rw [map_sum, map_sum, map_one, map_one]
    funext s
    simp only [hi', Finset.sum_apply]
    exact Fintype.sum_pi_single s (fun _ ↦ (1 : (X.mixed m).test.carrier))

private theorem product_agrees {R E : Type u} [CommRing R] [CommRing E] [Algebra R E]
    (p : E ≃ₐ[R] (I → R)) {s : I} {x y : E} {a : R}
    (hx : p x = Pi.single s 1) (hy : p y s = a) : y * x = algebraMap R E a * x := by
  apply p.injective
  rw [map_mul, map_mul, hx, ← Pi.single_mul_right, ← Pi.single_mul_right, hy, p.commutes,
    Pi.algebraMap_apply, Algebra.algebraMap_self_apply]

end SheetExtension

/-- Paper: Complete IV.1.4.2.2, p. 387. Extend the sheet idempotents of
Lemma IV.1.4.2.1 over the integral base change. -/
theorem extendedSheets_nonempty (S : SplittingCharts T D N)
    (hg : IsGalois (v.w.adicCompletion H) D.L) (hs : C.Splits D) :
    Nonempty (C.ExtendedSheets S) := by
  classical
  -- Only the splitting is needed to extend the sheets.
  let K := v.w.adicCompletion H
  let P := K ⊗[H] C.P.V.unop.obj
  let I := P →ₐ[K] D.L
  let E := (C.chartAlgebra S).obj
  have : Module.Finite H C.P.V.unop.obj := inferInstanceAs (Module.Finite H C.P.V.unop)
  let : Fintype I := Fintype.ofFinite I
  have : Module.Finite S.charts.integral.test.carrier E :=
    inferInstanceAs (Module.Finite S.charts.integral.test.carrier (C.chartAlgebra S))
  have : Algebra.Etale S.charts.integral.test.carrier E :=
    inferInstanceAs (Algebra.Etale S.charts.integral.test.carrier (C.chartAlgebra S))
  obtain ⟨e, he⟩ := hs
  obtain ⟨x, hx, ho, ht, hr⟩ :=
    extend_product S.charts E (bandSplit C S e) (bandSplit_natural C S e)
  refine ⟨⟨x, hx, ho, ht, ?_⟩⟩
  intro m s r
  let W := S.band m
  let : Algebra H W.test.carrier := W.instAlgebraH
  have hres : bandProductEquiv C S e m (C.Y.cover.pullbackMap (S.res m) (x s)) =
      Pi.single s 1 := by
    exact (congrArg (bandProductEquiv C S e m)
      (coverBaseChange_one C.Y.cover (S.res m) (x s)).symm).trans (hr m s)
  refine product_agrees (bandProductEquiv C S e m) hres ?_
  exact (bandProductEquiv_tmul C S e m 1 r s).trans (by rw [he]; exact mul_one _)

variable {C} {S : SplittingCharts T D N}

/-- Paper: Complete IV.1.4.2.2, p. 387. Distinct labels remain distinct
after reducing the extended sheets modulo the upstairs uniformizer. -/
theorem ExtendedSheets.reduction_injective (e : C.ExtendedSheets S) :
    Function.Injective (fun s ↦ Ideal.Quotient.mk
      (S.charts.reductionIdeal (C.chartAlgebra S).obj)
      (e.idempotent s)) := by
  intro s t h
  by_contra hne
  exact S.charts.distinct_reductions (e.rankOne s) (e.rankOne t) (e.orthogonal s t hne) h

section CoefficientMaps

open ValuativeRel

private theorem automorphism_val (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) (x : D.L) :
    Valued.v (σ x) = Valued.v x := by
  let K := v.w.adicCompletion H
  let w : Valuation D.L (WithZero (Multiplicative ℤ)) := Valued.v
  have hw : (w.comap (algebraMap K D.L)).IsEquiv (valuation K) := by
    have hr : (w.comap (algebraMap K D.L)).IsEquiv
        (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) := by
      refine Valuation.isEquiv_iff_val_le_one.mpr (fun {z} ↦ ?_)
      rw [Valuation.comap_apply]
      dsimp only [w]
      rw [D.extends_val]
      exact pow_le_one_iff_of_nonneg zero_le D.e.ne_zero
    exact hr.trans (ValuativeRel.isEquiv _ _)
  have hσ : ((w.comap σ.toAlgHom.toRingHom).comap (algebraMap K D.L)).IsEquiv
      (valuation K) := by
    have hc : σ.toAlgHom.toRingHom.comp (algebraMap K D.L) = algebraMap K D.L :=
      RingHom.ext (fun b ↦ σ.commutes b)
    rw [← Valuation.comap_comp, hc]
    exact hw
  have hs := Valuation.surjective_of_map_eq_exp_neg_one w D.normalized
  have he := Valuation.eq_of_isEquiv_of_surjective hs (w := w.comap σ.toAlgHom.toRingHom)
    (hs.comp σ.surjective) (algebraicExtensionValuation_isEquiv hw hσ)
  exact congrArg (fun u ↦ u x) he.symm

private theorem automorphism_continuous (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) :
    Continuous σ := by
  apply continuous_of_continuousAt_zero σ
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
  refine Valued.mem_nhds_zero.mpr ⟨γ, fun x hx ↦ hγ ?_⟩
  exact (Valued.v.restrict_lt_iff_lt_embedding).mpr
    ((automorphism_val σ x).trans_lt (Valued.v.restrict_lt_iff_lt_embedding.mp hx))

private theorem ground_ord (D : CoeffField v) (x : v.w.adicCompletion H) :
    ord D (algebraMap (v.w.adicCompletion H) D.L x) = ord (baseField v) x := by
  have he : (D.e : ℚ) ≠ 0 := by exact_mod_cast D.e.ne_zero
  have h₁ : ((baseField v).e : ℕ) = 1 := rfl
  simp only [ord, D.extends_val, WithZero.log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    h₁, Nat.cast_one, div_one]
  rw [← mul_neg, mul_div_cancel_left₀ _ he]
  rfl

private theorem map_expansion {D' : CoeffField v} (τ : D.L →ₐ[v.w.adicCompletion H] D'.L)
    (ho : ∀ x, ord D' (τ x) = ord D x) {B : Band} {a : exponents v.p → D.L}
    (ha : Expands D a B) : Expands D' (τ ∘ a) B := by
  have hc (r) (h : Converges D r a) : Converges D' r (τ ∘ a) := by
    intro c
    refine (h c).subset fun i hi ↦ ⟨fun hz ↦ hi.1 (by rw [Function.comp_apply, hz, map_zero]), ?_⟩
    simpa only [weight, Function.comp_apply, ho] using hi.2
  cases B with
  | mixed => exact ⟨hc _ ha.1, hc _ ha.2⟩
  | integral =>
    refine ⟨fun i ↦ ?_, hc _ ha.2⟩
    by_cases h : a i = 0
    · simp only [Function.comp_apply, h, map_zero, zero_le_one]
    · rw [Function.comp_apply, integral_iff _ _ ((map_ne_zero τ).mpr h), ho]
      exact (integral_iff _ _ h).mp (ha.1 i)

private theorem map_bound {D' : CoeffField v} (τ : D.L →ₐ[v.w.adicCompletion H] D'.L)
    (ho : ∀ x, ord D' (τ x) = ord D x) {B : Band} {a : exponents v.p → D.L} {c : ℚ}
    (ha : B.bound D a c) : B.bound D' (τ ∘ a) c := by
  have hu (r) (h : BoundedAt D r c a) : BoundedAt D' r c (τ ∘ a) := by
    intro i hi
    rw [Function.comp_apply, weight, ho]
    exact h i (fun hz ↦ hi (by rw [Function.comp_apply, hz, map_zero]))
  cases B with
  | mixed => exact ⟨hu _ ha.1, hu _ ha.2⟩
  | integral => exact hu _ ha

-- Both K → L and the Galois action preserve the normalized order. In either case
-- coefficientwise transport preserves convolution and all the endpoint bounds.
private theorem chart_map {D' : CoeffField v} {B : Band}
    (A : LaurentChart D B) (Z : LaurentChart D' B) (τ : D.L →ₐ[v.w.adicCompletion H] D'.L)
    (ho : ∀ x, ord D' (τ x) = ord D x) (ht : Continuous τ) :
    ∃ f : A.test ⟶ Z.test, ∀ x i, Z.coeff (f.toRingHom x) i = τ (A.coeff x i) := by
  choose g hg using fun x ↦ (Z.range _).mpr (map_expansion τ ho (A.expands x))
  let f : A.test.carrier →+* Z.test.carrier := {
    toFun := g
    map_zero' := Z.ext fun i ↦ by simp only [hg, map_zero, Pi.zero_apply, Function.comp_apply]
    map_one' := Z.ext fun i ↦ by
      rw [hg, Function.comp_apply, A.one, Z.one]
      split <;> simp only [map_one, map_zero]
    map_add' := fun x y ↦ Z.ext fun i ↦ by
      simp only [hg, map_add, Function.comp_apply, Pi.add_apply]
    map_mul' := fun x y ↦ Z.ext fun i ↦ by
      rw [hg, Function.comp_apply]
      have h := (A.convolution x y i).map τ ht
      apply HasSum.unique h
      simpa only [hg, Function.comp_def, map_mul] using Z.convolution (g x) (g y) i }
  have hf : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨c, hc⟩ := (Z.topology U).mp hU
    refine (A.topology _).mpr ⟨c, fun x hx ↦ hc (g x) ?_⟩
    rw [hg]
    exact map_bound τ ho hx
  refine ⟨⟨f, hf, ?_, ?_⟩, fun x ↦ congrFun (hg x)⟩
  · intro x hx
    rw [A.plus, Huber.mem_powerBoundedSubring] at hx
    rw [Z.plus, Huber.mem_powerBoundedSubring]
    obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := A.test.carrier)
    exact hx.map_of_isPseudoUniformizer ht hf.continuousAt
  · refine RingHom.ext fun b ↦ Z.ext fun i ↦ ?_
    rw [RingHom.comp_apply, show Z.coeff (f (A.test.algebraMapB b)) = _ from hg _,
      Function.comp_apply, A.constants, Z.constants]
    split
    · exact τ.commutes _
    · exact map_zero τ

private theorem map_chart_root (T : TowerParameter v M) {W Z : IntegralLocalTest M v.w}
    (f : IntegralLocalTest.Hom W Z) (n : ℕ) :
    f.hom.toRingHom (T.root W n) = T.root Z n := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  have hcomp : IsTowerEvaluation v Z (f.hom.toRingHom.comp φ) := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun U hU ↦ ?_⟩
    · rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun x : PuncturedTowerPoint M.action Z.test ↦ x.coord
        ⟨v.p ^ i, pow_pos v.prime.pos i⟩) f.map_pt
    · have hpre := f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds
        (show U ∈ nhds (f.hom.toRingHom 0) by rwa [map_zero])
      obtain ⟨m, hm⟩ := hφ.continuous _ hpre
      exact ⟨m, fun x hx ↦ hm x hx⟩
  have he := (existsUnique_towerEvaluation v Z).unique hcomp
    (existsUnique_towerEvaluation v Z).exists.choose_spec
  exact RingHom.congr_fun he _

private theorem chart_map_point {D' : CoeffField v} {B : Band}
    {A : LaurentChart D B} {Z : LaurentChart D' B}
    (x : ChartPoint T A) (y : ChartPoint T Z) (τ : D.L →ₐ[v.w.adicCompletion H] D'.L)
    (f : A.test ⟶ Z.test) (hf : ∀ b i, Z.coeff (f.toRingHom b) i = τ (A.coeff b i)) :
    x.pt.map f = y.pt := by
  let W : IntegralLocalTest M v.w :=
    ⟨⟨Z.test, x.pt.map f⟩, y.toV, y.continuous, y.plus, y.commutes⟩
  have hc : f.toRingHom.comp x.toV = y.toV := by
    refine RingHom.ext fun b ↦ Z.ext fun i ↦ ?_
    rw [RingHom.comp_apply, hf, x.constants, y.constants]
    split
    · exact τ.commutes _
    · exact map_zero τ
  let φ : IntegralLocalTest.Hom x.testOverV W := ⟨⟨f, rfl⟩, hc⟩
  have hr (n i) : Z.coeff (T.root W n) i =
      if i.val = (rootIndex v.p n).val then 1 else 0 := by
    rw [← map_chart_root T φ n]
    exact (hf _ i).trans ((congrArg τ (x.roots n i)).trans
      (by split <;> simp only [map_one, map_zero]))
  -- Both points now have the prescribed roots on Z, so restrict along the identity.
  let z : ChartPoint T Z := ⟨W.pt, y.toV, y.continuous, y.plus, y.commutes, y.constants, hr⟩
  exact (PuncturedTowerPoint.map_id z.pt).symm.trans (z.restrict y (𝟙 Z.test) (fun _ ↦ rfl)).1

private theorem uniformizer_dvd_of_coeff_lt_one {hN : 1 < N}
    (A : LaurentChart D (.integral N hN)) (z : A.test.carrier)
    (hz : ∀ i, Valued.v (A.coeff z i) < 1) : A.uniformizer ∣ z := by
  have hπ' := uniformizer_ne_zero D
  have hπ := Valued.v.ne_zero_iff.mpr hπ'
  let q (i : exponents v.p) := A.coeff z i / D.uniformizer
  have hq (i : exponents v.p) : q i ≠ 0 ↔ A.coeff z i ≠ 0 :=
    div_ne_zero_iff.trans (and_iff_left hπ')
  have hbound (i : exponents v.p) : Valued.v (q i) ≤ 1 := by
    by_cases hi : A.coeff z i = 0
    · simp only [q, hi, zero_div, map_zero, zero_le_one]
    · have hlog := (WithZero.log_lt_iff_lt_exp (Valued.v.ne_zero_iff.mpr hi)).mpr
        (WithZero.exp_zero (M := ℤ) ▸ hz i)
      have hle : WithZero.log (Valued.v (A.coeff z i)) ≤ -1 := by omega
      dsimp only [q]
      rw [Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr hπ), D.normalized]
      exact WithZero.le_exp_of_log_le hle
  have hweight (i : exponents v.p) (hi : A.coeff z i ≠ 0) :
      weight D N i (A.coeff z i) = weight D N i (q i) + N / (D.e : ℚ) := by
    simp only [weight, ord, q]
    rw [Valuation.map_div,
      WithZero.log_div (Valued.v.ne_zero_iff.mpr hi) hπ, D.normalized, WithZero.log_exp]
    push_cast
    ring
  have hconv : Converges D N q := by
    intro c
    apply ((A.expands z).2 (c + N / (D.e : ℚ))).subset
    intro i hi
    have hnz := (hq i).mp hi.1
    exact ⟨hnz, (hweight i hnz).trans_le (add_le_add_left hi.2 _)⟩
  obtain ⟨y, hy⟩ := (A.range q).mpr ⟨hbound, hconv⟩
  refine ⟨y, A.ext (fun i ↦ ?_)⟩
  rw [constant_mul_coeff A A.uniformizer_coeff, hy]
  exact (mul_div_cancel₀ (A.coeff z i) hπ').symm

end CoefficientMaps

section InertiaAction

-- On a pure tensor the cover action fixes the factor from U exactly and the
-- scalar from V modulo a. Surjectivity of the base change map gives the result.
private theorem cover_fixed_mod (Y : FiniteEtaleCover M) {U V : TestOverX M} (f : U ⟶ V)
    (φ : V ⟶ V) (hf : f ≫ φ = f) (a : V.test.carrier)
    (hφ : ∀ b, a ∣ φ.hom.toRingHom b - b) (x : (Y.alg V).obj) :
    let red := Ideal.Quotient.mk (Ideal.span {algebraMap V.test.carrier (Y.alg V).obj a})
    red (Y.pullbackMap φ x) = red x := by
  intro red
  let : Algebra U.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
  have hr (b : V.test.carrier) :
      red (algebraMap V.test.carrier (Y.alg V).obj (φ.hom.toRingHom b)) =
        red (algebraMap V.test.carrier (Y.alg V).obj b) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_span_singleton.mpr (map_dvd _ (hφ b))
  obtain ⟨z, rfl⟩ := (coverBaseChange Y f).surjective x
  induction z using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul b y =>
    have hy := cover_comp_apply Y f φ y
    rw [hf] at hy
    rw [coverBaseChange_tmul, map_mul, cover_scalar_apply, ← hy, map_mul, map_mul, hr]

private theorem chart_aut {B : Band} {A : LaurentChart D B} (x : ChartPoint T A)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) :
    ∃ φ : A.test ⟶ A.test, x.pt.map φ = x.pt ∧
      ∀ b i, A.coeff (φ.toRingHom b) i = σ (A.coeff b i) := by
  have ho (z : D.L) : ord D (σ z) = ord D z := by
    simp only [ord, automorphism_val]
  obtain ⟨φ, hφ⟩ := chart_map A A σ.toAlgHom ho (automorphism_continuous σ)
  exact ⟨φ, chart_map_point x x σ.toAlgHom φ hφ, hφ⟩

private theorem ground_chart_fixed (S : SplittingCharts T D N)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L)
    (φ : S.point.testOverV.toTestOverX ⟶ S.point.testOverV.toTestOverX)
    (hφ : ∀ b i, S.charts.integral.coeff (φ.hom.toRingHom b) i =
      σ (S.charts.integral.coeff b i)) :
    ∃ (U : TestOverX M) (f : U ⟶ S.point.testOverV.toTestOverX), f ≫ φ = f := by
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) (.integral N S.charts.hN)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  let τ : (baseField v).L →ₐ[v.w.adicCompletion H] D.L :=
    Algebra.ofId (v.w.adicCompletion H) D.L
  obtain ⟨g, hg⟩ := chart_map A S.charts.integral τ (ground_ord D)
    (coeffField_algebraMap_continuous D)
  let f : x.testOverV.toTestOverX ⟶ S.point.testOverV.toTestOverX :=
    ⟨g, chart_map_point x S.point τ g hg⟩
  refine ⟨_, f, TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun b ↦ ?_))⟩
  apply S.charts.integral.ext
  intro i
  exact (hφ (g.toRingHom b) i).trans
    ((congrArg σ (hg b i)).trans ((σ.commutes (A.coeff b i)).trans (hg b i).symm))

private theorem band_aut (S : SplittingCharts T D N)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L)
    (φ : S.point.testOverV.toTestOverX ⟶ S.point.testOverV.toTestOverX)
    (hφ : ∀ b i, S.charts.integral.coeff (φ.hom.toRingHom b) i =
      σ (S.charts.integral.coeff b i)) (m : {M : ℕ // N < M}) :
    ∃ ψ : (S.band m).Hom (S.band m), φ ≫ S.res m = S.res m ≫ ψ.toHom ∧
      ∀ b, ψ.hom.toRingHom (S.scalar m b) = S.scalar m (σ b) := by
  obtain ⟨f, hp, hf⟩ := chart_aut (S.mixed m) σ
  have hc (b : D.L) : f.toRingHom (S.scalar m b) = S.scalar m (σ b) := by
    apply (S.charts.mixed m).ext
    intro i
    rw [hf, S.scalar_coeff, S.scalar_coeff]
    split
    · rfl
    · exact map_zero σ
  have hk : f.toRingHom.comp (S.band m).toK = (S.band m).toK :=
    RingHom.ext fun b ↦ (hc _).trans (congrArg (S.scalar m) (σ.commutes b))
  refine ⟨⟨⟨f, hp⟩, hk⟩, ?_, hc⟩
  refine TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun b ↦ ?_))
  apply (S.charts.mixed m).ext
  intro i
  exact (congrFun (S.charts.res_coeff m (φ.hom.toRingHom b)) i).trans ((hφ b i).trans
    ((hf _ i).trans (congrArg σ (congrFun (S.charts.res_coeff m b) i))).symm)

private theorem cover_aut (S : SplittingCharts T D N) (C : HorizontalComparison M)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) (hσ : D.Inertia σ) (m : {M : ℕ // N < M}) :
    ∃ (φ : S.point.testOverV.toTestOverX ⟶ S.point.testOverV.toTestOverX)
      (ψ : (S.band m).Hom (S.band m)), φ ≫ S.res m = S.res m ≫ ψ.toHom ∧
      (∀ b, ψ.hom.toRingHom (S.scalar m b) = S.scalar m (σ b)) ∧
      ∀ x,
        let red := Ideal.Quotient.mk (S.charts.reductionIdeal (C.chartAlgebra S).obj)
        red (C.Y.cover.pullbackMap φ x) = red x := by
  obtain ⟨f, hp, hf⟩ := chart_aut S.point σ
  let φ : S.point.testOverV.toTestOverX ⟶ S.point.testOverV.toTestOverX := ⟨f, hp⟩
  obtain ⟨U, g, hg⟩ := ground_chart_fixed S σ φ hf
  obtain ⟨ψ, he, hc⟩ := band_aut S σ φ hf m
  have hd (b : S.charts.integral.test.carrier) :
      S.charts.integral.uniformizer ∣ f.toRingHom b - b := by
    apply uniformizer_dvd_of_coeff_lt_one S.charts.integral
    intro i
    rw [map_sub, Pi.sub_apply, hf]
    exact hσ _ ((S.charts.integral.expands b).1 i)
  exact ⟨φ, ψ, he, hc, fun x ↦ cover_fixed_mod C.Y.cover g φ hg S.charts.integral.uniformizer hd x⟩

private theorem moved_product_zero {L E : Type u} [Field L] [CommRing E]
    (j : L →+* E) (ψ : E →+* E) (a x : E) (b c : L)
    (ha : ψ a = a) (hb : ψ (j b) = j c) (h : a * x = j b * x) (hne : c ≠ b) :
    ψ x * x = 0 := by
  have h' := congrArg ψ h
  rw [map_mul, map_mul, ha, hb] at h'
  apply ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map j).mul_left_cancel
  rw [mul_zero, map_sub, sub_mul, ← mul_assoc, ← h', mul_assoc, mul_left_comm (j b),
    ← h, mul_left_comm (ψ x), sub_self]

private theorem cover_res_injective (S : SplittingCharts T D N) (C : HorizontalComparison M)
    (m : {M : ℕ // N < M}) : Function.Injective (C.Y.cover.pullbackMap (S.res m)) := by
  have : Module.Finite S.charts.integral.test.carrier (C.chartAlgebra S).obj :=
    inferInstanceAs (Module.Finite S.charts.integral.test.carrier (C.chartAlgebra S))
  have : Algebra.Etale S.charts.integral.test.carrier (C.chartAlgebra S).obj :=
    inferInstanceAs (Algebra.Etale S.charts.integral.test.carrier (C.chartAlgebra S))
  intro x y hxy
  exact S.charts.finite_restriction_injective (C.chartAlgebra S).obj m
    ((coverBaseChange C.Y.cover (S.res m)).injective
      ((coverBaseChange_one C.Y.cover (S.res m) x).trans
        (hxy.trans (coverBaseChange_one C.Y.cover (S.res m) y).symm)))

-- A sheet with a moved eigenvalue is orthogonal to its translate on a mixed band.
-- This identity extends by injectivity. After reduction the product is the sheet itself.
private theorem moved_sheet_zero (e : C.ExtendedSheets S)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) (hσ : D.Inertia σ)
    (s : (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) →ₐ[v.w.adicCompletion H] D.L)
    (r : C.P.V.unop.obj)
    (hne : σ (s ((1 : v.w.adicCompletion H) ⊗ₜ[H] r)) ≠ s ((1 : v.w.adicCompletion H) ⊗ₜ[H] r)) :
    Ideal.Quotient.mk (S.charts.reductionIdeal (C.chartAlgebra S).obj) (e.idempotent s) = 0 := by
  let m : {M : ℕ // N < M} := ⟨N + 1, Nat.lt_succ_self N⟩
  obtain ⟨φ, ψ, hcomm, hc, hred⟩ := cover_aut S C σ hσ m
  let Y := C.Y.cover
  let W := S.band m
  let : Algebra H W.test.carrier := W.instAlgebraH
  let j := (algebraMap W.test.carrier (Y.alg W.toTestOverX).obj).comp (S.scalar m)
  let a := C.mixedIso v W (1 ⊗ₜ[H] r)
  have ha : Y.pullbackMap ψ.toHom a = a :=
    ((C.mixedIso_spec v).natural ψ 1 r).trans (by rw [map_one])
  have hj (b : D.L) : Y.pullbackMap ψ.toHom (j b) = j (σ b) :=
    (cover_scalar_apply Y ψ.toHom (S.scalar m b)).trans
      (congrArg (algebraMap W.test.carrier (Y.alg W.toTestOverX).obj) (hc b))
  let x : (Y.alg S.point.testOverV.toTestOverX).obj := e.idempotent s
  have hz : Y.pullbackMap φ x * x = 0 := by
    apply cover_res_injective S C m
    have he := cover_comp_apply Y φ (S.res m) x
    rw [hcomm, cover_comp_apply] at he
    rw [map_mul, map_zero, ← he]
    exact moved_product_zero j (Y.pullbackMap ψ.toHom) a _ _ _ ha (hj _) (e.agrees m s r) hne
  let red := Ideal.Quotient.mk (S.charts.reductionIdeal (C.chartAlgebra S).obj)
  calc
    red x = red (x * x) := congrArg red (e.rankOne s).1.eq.symm
    _ = red (Y.pullbackMap φ x * x) := by
      exact (map_mul red _ _).trans
        ((congrArg (· * red x) (hred x).symm).trans (map_mul red _ _).symm)
    _ = 0 := by rw [hz]; exact map_zero red

end InertiaAction

/-- Paper: Complete IV.1.4.2.2, p. 387. Inertia changes the coefficients
only by elements of the maximal ideal, so it fixes the reduced sheets. -/
theorem ExtendedSheets.inertia_reduction (e : C.ExtendedSheets S)
    (hg : IsGalois (v.w.adicCompletion H) D.L) (hs : C.Splits D)
    (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) (hσ : D.Inertia σ)
    (s : (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) →ₐ[v.w.adicCompletion H] D.L) :
    let red := Ideal.Quotient.mk
      (S.charts.reductionIdeal (C.chartAlgebra S).obj)
    red (e.idempotent (σ.toAlgHom.comp s)) = red (e.idempotent s) := by
  intro red
  by_cases h : σ.toAlgHom.comp s = s
  · rw [h]
  let K := v.w.adicCompletion H
  let : Algebra H D.L := ((algebraMap K D.L).comp (algebraMap H K)).toAlgebra
  have : IsScalarTower H K D.L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨r, hr⟩ : ∃ r : C.P.V.unop.obj, σ (s ((1 : K) ⊗ₜ[H] r)) ≠ s ((1 : K) ⊗ₜ[H] r) := by
    by_contra! hall
    exact h ((AlgHom.liftEquiv H K C.P.V.unop.obj D.L).symm.injective
      (AlgHom.ext fun b ↦ hall b))
  -- The same r detects movement of the next label, by injectivity of σ.
  exact (moved_sheet_zero e σ hσ (σ.toAlgHom.comp s) r (σ.injective.ne hr)).trans
    (moved_sheet_zero e σ hσ s r hr).symm

variable (C)

/-- Paper: Complete Lemma IV.1.4.2.2, p. 387. Inertia fixes each sheet
of P_H over a finite Galois splitting field. -/
theorem inertia_fixes (D : CoeffField v) (hg : IsGalois (v.w.adicCompletion H) D.L)
    (hs : C.Splits D) (σ : D.L ≃ₐ[v.w.adicCompletion H] D.L) (hσ : D.Inertia σ)
    (s : (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj) →ₐ[v.w.adicCompletion H] D.L) :
    σ.toAlgHom.comp s = s := by
  obtain ⟨U⟩ := towerParameter_nonempty v M
  obtain ⟨Z⟩ := splittingCharts_nonempty U D 2 (by decide)
  obtain ⟨e⟩ := C.extendedSheets_nonempty Z hg hs
  exact e.reduction_injective (e.inertia_reduction hg hs σ hσ s)

/-- Paper: Complete Lemma IV.1.4.2.2 (iv:endpoint), p. 387. The normalization
of V in P_H ×_H K is finite. -/
theorem localNormalization_finite (v : ChartPlace H) :
    Module.Finite (v.w.adicCompletionIntegers H)
      (integralClosure (v.w.adicCompletionIntegers H) (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj)) := by
  let V := v.w.adicCompletionIntegers H
  let K := v.w.adicCompletion H
  let P := K ⊗[H] C.P.V.unop.obj
  have : Module.Finite H C.P.V.unop.obj := inferInstanceAs (Module.Finite H C.P.V.unop)
  have : Algebra.Etale H C.P.V.unop.obj := inferInstanceAs (Algebra.Etale H C.P.V.unop)
  obtain ⟨I, _, L, _, _, e, hsep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K P).mp inferInstance
  let (i : I) : Algebra V (L i) := ((algebraMap K (L i)).comp (algebraMap V K)).toAlgebra
  have (i : I) : IsScalarTower V K (L i) := IsScalarTower.of_algebraMap_eq' rfl
  have (i : I) : Module.Finite V (integralClosure V (L i)) := by
    have : FiniteDimensional K (L i) := .of_surjective
      ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap)
      ((Function.surjective_eval i).comp e.surjective)
    have := hsep i
    exact IsIntegralClosure.finite V K (L i) _
  let f : integralClosure V P →ₐ[V] (∀ i, integralClosure V (L i)) :=
    AlgHom.pi fun i ↦ ((Pi.evalAlgHom V L i).comp (e.restrictScalars V).toAlgHom).mapIntegralClosure
  refine Module.Finite.of_injective f.toLinearMap (fun x y h ↦ Subtype.ext (e.injective ?_))
  funext i
  exact congrArg Subtype.val (congrFun h i)

section UnramifiedFactors

open ValuativeRel IntermediateField
open scoped ValuativeRel

private theorem eval_after_splitting (K L Ω P : Type u) [Field K] [Field L] [Field Ω]
    [CommRing P] [Algebra K L] [Algebra K Ω] [Algebra K P]
    (f : L →ₐ[K] Ω) (a : P →ₐ[K] Ω) [Fintype (P →ₐ[K] L)]
    (e : (L ⊗[K] P) ≃ₐ[L] ((P →ₐ[K] L) → L))
    (he : ∀ r s, e (1 ⊗ₜ[K] r) s = s r) : ∃ s : P →ₐ[K] L, a = f.comp s := by
  classical
  let : Algebra L Ω := f.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let q := ((AlgHom.liftEquiv K L P Ω) a).comp e.symm.toAlgHom
  have ht : (∑ s : P →ₐ[K] L, q (Pi.single s 1)) = 1 := by
    have hsum : (∑ s : P →ₐ[K] L, Pi.single s (1 : L)) = 1 := by
      funext s
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single s (fun _ ↦ (1 : L))
    rw [← map_sum, hsum, map_one]
  obtain ⟨s, hs⟩ : ∃ s : P →ₐ[K] L, q (Pi.single s 1) ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ h i).symm.trans ht)
  have hcoord (x : (P →ₐ[K] L) → L) : q x = f (x s) := by
    apply mul_right_cancel₀ hs
    have hc : q (algebraMap L ((P →ₐ[K] L) → L) (x s)) = f (x s) := q.commutes _
    rw [← map_mul, ← hc, ← map_mul, ← Pi.single_mul_right, ← Pi.single_mul_right,
      Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
  refine ⟨s, AlgHom.ext (fun r ↦ ?_)⟩
  have h := hcoord (e (1 ⊗ₜ[K] r))
  simpa only [q, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    AlgHom.liftEquiv_tmul, one_smul, he] using h

private theorem coeffField_valuation_equiv (v : ChartPlace H) (D : CoeffField v)
    (J : Type u) [Field J] [Algebra (v.w.adicCompletion H) J] [ValuativeRel J]
    [ValuativeExtension (v.w.adicCompletion H) J] (e : D.L →ₐ[v.w.adicCompletion H] J) :
    (Valued.v : Valuation D.L (WithZero (Multiplicative ℤ))).IsEquiv
      ((valuation J).comap e.toRingHom) := by
  let K := v.w.adicCompletion H
  apply algebraicExtensionValuation_isEquiv (K := K)
  · have hr : ((Valued.v : Valuation D.L (WithZero (Multiplicative ℤ))).comap
        (algebraMap K D.L)).IsEquiv (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) := by
      refine Valuation.isEquiv_iff_val_le_one.mpr (fun {x} ↦ ?_)
      rw [Valuation.comap_apply, D.extends_val]
      exact pow_le_one_iff_of_nonneg zero_le D.e.ne_zero
    exact hr.trans (ValuativeRel.isEquiv _ _)
  · refine Valuation.isEquiv_iff_val_le_one.mpr (fun {x} ↦ ?_)
    change valuation J (e (algebraMap K D.L x)) ≤ 1 ↔ valuation K x ≤ 1
    rw [e.commutes]
    exact (ValuativeRel.isEquiv ((valuation J).comap (algebraMap K J)) (valuation K)).le_one_iff_le_one

private theorem restrict_absolute_inertia (v : ChartPlace H) (D : CoeffField v)
    (hg : IsGalois (v.w.adicCompletion H) D.L)
    (f : D.L →ₐ[v.w.adicCompletion H] AlgebraicClosure (v.w.adicCompletion H))
    (σ : AlgebraicClosure (v.w.adicCompletion H) ≃ₐ[v.w.adicCompletion H]
      AlgebraicClosure (v.w.adicCompletion H)) (hσ : σ ∈ inertiaSubgroup (v.w.adicCompletion H)) :
    ∃ τ : D.L ≃ₐ[v.w.adicCompletion H] D.L, D.Inertia τ ∧ ∀ x, f (τ x) = σ (f x) := by
  let K := v.w.adicCompletion H
  let J := f.fieldRange
  let e : D.L ≃ₐ[K] J := AlgEquiv.ofInjectiveField f
  have : Module.Finite K J := .equiv e.toLinearEquiv
  have : IsGalois K J := IsGalois.of_algEquiv e
  let : ValuativeRel J := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) J
  let : TopologicalSpace J := finiteIntermediateFieldTopology K (AlgebraicClosure K) J
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) J
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) J
  let ρ := AlgEquiv.restrictNormal σ J
  let τ := e.trans (ρ.trans e.symm)
  have hτ (b : D.L) : e (τ b) = ρ (e b) := e.apply_symm_apply _
  have hw := coeffField_valuation_equiv v D J e.toAlgHom
  refine ⟨τ, ?_, fun b ↦ (congrArg Subtype.val (hτ b)).trans (AlgEquiv.restrictNormal_apply J σ _)⟩
  intro b hb
  let z : 𝒪[J] := ⟨e b, hw.le_one_iff_le_one.mp hb⟩
  have hm := LocalFieldsRamification.mem_lowerRamificationGroup_iff.mp
    (restrictNormal_mem_lowerRamificationGroup_zero J hσ) z
  have hm' : ρ • z - z ∈ IsLocalRing.maximalIdeal 𝒪[J] := by
    simpa only [zero_add, Int.toNat_one, pow_one] using hm
  apply hw.lt_one_iff_lt_one.mpr
  rw [Valuation.comap_apply, map_sub]
  change valuation J (e (τ b) - e b) < 1
  rw [hτ b]
  have hv := (Valuation.mem_maximalIdeal_iff (v := valuation J)).mp hm'
  change valuation J (((ρ • z : 𝒪[J]) : J) - (z : J)) < 1 at hv
  rw [AlgEquiv.coe_smul_integerRing] at hv
  exact hv

private theorem integralClosure_etale_of_inertia (v : ChartPlace H) (L : Type u)
    [Field L] [Algebra (v.w.adicCompletion H) L] [Module.Finite (v.w.adicCompletion H) L]
    [Algebra (v.w.adicCompletionIntegers H) L]
    [IsScalarTower (v.w.adicCompletionIntegers H) (v.w.adicCompletion H) L]
    (f : L →ₐ[v.w.adicCompletion H] AlgebraicClosure (v.w.adicCompletion H))
    (hf : ∀ (σ : AlgebraicClosure (v.w.adicCompletion H) ≃ₐ[v.w.adicCompletion H]
      AlgebraicClosure (v.w.adicCompletion H)),
      σ ∈ inertiaSubgroup (v.w.adicCompletion H) → ∀ x, σ (f x) = f x) :
    Algebra.Etale (v.w.adicCompletionIntegers H) (integralClosure (v.w.adicCompletionIntegers H) L) := by
  let K := v.w.adicCompletion H
  let V := v.w.adicCompletionIntegers H
  let J := f.fieldRange
  let e : L ≃ₐ[K] J := AlgEquiv.ofInjectiveField f
  have : Module.Finite K J := .equiv e.toLinearEquiv
  let : ValuativeRel J := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) J
  let : TopologicalSpace J := finiteIntermediateFieldTopology K (AlgebraicClosure K) J
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) J
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) J
  have hJ : IsUnramified K J := (inertiaSubgroup_le_fixingSubgroup_iff J).mp (fun σ hσ ↦
    (mem_fixingSubgroup_iff _ _).mpr (fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      exact hf σ hσ x))
  have : Algebra.Etale 𝒪[K] 𝒪[J] := (isUnramified_iff_etale K J).mp hJ
  let b := (v.w.integerEquivAdicCompletionIntegers (K := H)).symm
  let : Algebra V 𝒪[K] := b.toRingHom.toAlgebra
  have : Algebra.Etale V 𝒪[K] := (RingHom.Etale.of_bijective b.bijective).toAlgebra
  let : Algebra V 𝒪[J] := ((algebraMap 𝒪[K] 𝒪[J]).comp b.toRingHom).toAlgebra
  have : IsScalarTower V 𝒪[K] 𝒪[J] := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale V 𝒪[J] := .comp V 𝒪[K] 𝒪[J]
  let : Algebra V J := ((algebraMap K J).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K J := IsScalarTower.of_algebraMap_eq' rfl
  have hmem (x : J) : IsIntegral V x ↔ valuation J x ≤ 1 :=
    v.w.valuation_integers_adicCompletionIntegers.isIntegral_iff_valuation_le_one x
  let j : 𝒪[J] ≃ₐ[V] integralClosure V J := AlgEquiv.ofCommutes
    { toFun := fun x ↦ ⟨x.val, (hmem _).mpr x.property⟩,
      invFun := fun x ↦ ⟨x.val, (hmem _).mp x.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    (fun x ↦ Subtype.ext (by
      change algebraMap K J (b x : K) = algebraMap K J (x : K)
      rw [v.w.coe_integerEquivAdicCompletionIntegers_symm]))
  exact Algebra.Etale.of_equiv (j.trans (e.restrictScalars V).symm.mapIntegralClosure)

end UnramifiedFactors

/-- Paper: Complete Lemma IV.1.4.2.2 (iv:endpoint), p. 387. Unramifiedness
at w, expressed by étaleness of the actual local normalization. -/
theorem unramified_at (v : ChartPlace H) :
    Algebra.Etale (v.w.adicCompletionIntegers H)
      (integralClosure (v.w.adicCompletionIntegers H) (v.w.adicCompletion H ⊗[H] C.P.V.unop.obj)) := by
  let V := v.w.adicCompletionIntegers H
  let K := v.w.adicCompletion H
  let P := K ⊗[H] C.P.V.unop.obj
  have : Module.Finite H C.P.V.unop.obj := inferInstanceAs (Module.Finite H C.P.V.unop)
  have : Algebra.Etale H C.P.V.unop.obj := inferInstanceAs (Algebra.Etale H C.P.V.unop)
  obtain ⟨D, hg, hs⟩ := C.splittingField_exists v
  obtain ⟨eD, heD⟩ := hs
  let : Fintype (P →ₐ[K] D.L) := Fintype.ofFinite _
  let f : D.L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨I, _, L, _, _, e, _⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K P).mp inferInstance
  let (i : I) : Algebra V (L i) := ((algebraMap K (L i)).comp (algebraMap V K)).toAlgebra
  have (i : I) : IsScalarTower V K (L i) := IsScalarTower.of_algebraMap_eq' rfl
  have (i : I) : Algebra.Etale V (integralClosure V (L i)) := by
    let j := (Pi.evalAlgHom K L i).comp e.toAlgHom
    have hj : Function.Surjective j := (Function.surjective_eval i).comp e.surjective
    have : Module.Finite K (L i) := .of_surjective j.toLinearMap hj
    let a : L i →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    obtain ⟨s, hs⟩ := eval_after_splitting K D.L (AlgebraicClosure K) P f (a.comp j) eD heD
    refine integralClosure_etale_of_inertia v (L i) a (fun σ hσ y ↦ ?_)
    obtain ⟨x, rfl⟩ := hj y
    obtain ⟨τ, hτ, hEq⟩ := restrict_absolute_inertia v D hg f σ hσ
    have hi := AlgHom.congr_fun (C.inertia_fixes D hg ⟨eD, heD⟩ τ hτ s) x
    have ha := AlgHom.congr_fun hs x
    exact congrArg σ ha |>.trans ((hEq (s x)).symm.trans ((congrArg f hi).trans ha.symm))
  exact Algebra.Etale.of_equiv (((e.restrictScalars V).mapIntegralClosure).trans
    (integralClosurePiAlgEquiv V L)).symm

end HorizontalComparison

end Masullo.PartIV.Chapter1
