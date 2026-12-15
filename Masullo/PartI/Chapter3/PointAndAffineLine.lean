module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Sections
public import Mathlib.Algebra.Homology.Double
import Masullo.PartI.Chapter3.PointAndAffineLine.Imports

/-! Part I, Chapter 3, Example I.3.2.4.3. The point and the affine line.
The Jackson complex computes the completed line and records the individual
monomial summands in degree one and their specialization at q = 1. -/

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

section PointHelpers

private theorem s7_limit_leftInverse {B C : Type} [CommRing B] [CommRing C]
    (F : Masullo.System B) (G : Masullo.System C) (e : B ≃+* C)
    (hf : ∀ n, F.level n ≤ (G.level n).comap e.toRingHom)
    (hg : ∀ n, G.level n ≤ (F.level n).comap e.symm.toRingHom) :
    Function.LeftInverse (G.map F e.symm.toRingHom id monotone_id hg)
      (F.map G e.toRingHom id monotone_id hf) := by
  intro x
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (hg n) (Ideal.quotientMap _ _ (hf n) (x.val n)) = x.val n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (e.symm_apply_apply b)

variable {B R : Type} [CommRing B] [Algebra S B] [CommRing R] [Algebra S R]

-- Identify the two models of the H-limit before applying the empty-list calculation.
private theorem s7_fraction_limit (V : Setup B R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] B)) :
    Nonempty (V.ccD ≃ₐ[B] V.toPresentation.localCcD poly) := by
  let X := OrderRing.onD V
  let Y := OrderRing.localD V.toPresentation poly
  let f := PresentationMap.id V.toAmbient V.toPresentation.J
  have hid (x : B) : f.toRingHom x = x := by
    change (TauCeti.PreLambdaHom.id V.toAmbient.lambda) x = x
    rw [TauCeti.PreLambdaHom.coe_id]
    rfl
  have hf (n : ℕ) : X.H n ≤ (Y.H n).comap V.fractionEquiv.toRingHom := by
    refine X.map_H Y f _ (RingHom.ext fun x => ?_) ?_ n
    · rw [RingHom.comp_apply, RingHom.comp_apply, hid]
      exact V.fractionEquiv.commutes x
    · rw [show f.completedMap = RingHom.id _ from completedMap_id _ _]
      rfl
  have hg (n : ℕ) : Y.H n ≤ (X.H n).comap V.fractionEquiv.symm.toRingHom := by
    refine Y.map_H X f _ (RingHom.ext fun x => ?_) ?_ n
    · rw [RingHom.comp_apply, RingHom.comp_apply, hid]
      exact V.fractionEquiv.symm.commutes x
    · rw [show f.completedMap = RingHom.id _ from completedMap_id _ _]
      exact RingHom.ext fun x => V.fractionEquiv.apply_symm_apply x
  let e := V.fractionEquiv.toRingEquiv
  refine ⟨AlgEquiv.ofBijective (show V.ccD →ₐ[B] V.toPresentation.localCcD poly from
    { X.mapHLimit Y e.toRingHom hf with commutes' := fun x => ?_ }) ?_⟩
  · exact (Masullo.System.map_of X.HSystem Y.HSystem _ id monotone_id hf _).trans
      (congrArg Y.HSystem.of (V.fractionEquiv.commutes x))
  · exact ⟨(s7_limit_leftInverse X.HSystem Y.HSystem e hf hg).injective,
      (s7_limit_leftInverse Y.HSystem X.HSystem e.symm hg hf).surjective⟩

-- An isomorphism extending the scalars of S must give the specified action of Sh.
private theorem s7_bijective_base {C : Type} [CommRing C] (f : Sh →+* C)
    (e : Sh ≃+* C) (he : ∀ s : S, f (algebraMap S Sh s) = e (algebraMap S Sh s)) :
    Function.Bijective f := by
  let g : Sh →ₐ[S] Sh :=
    { e.symm.toRingHom.comp f with
      commutes' := fun s => (congrArg e.symm (he s)).trans (e.symm_apply_apply _) }
  have hfix (x : Sh) : g x = x := by
    refine AdicCompletion.ext fun n => ?_
    let π := AdicCompletion.eval Ih S n
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have hπ : π (algebraMap S Sh s) = π x := hs
    have hker : Ih ^ n • (⊤ : Submodule S Sh) = LinearMap.ker π :=
      AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)
    have hsub : x - algebraMap S Sh s ∈ Ih ^ n • (⊤ : Submodule S Sh) := by
      rw [hker, LinearMap.mem_ker, map_sub, hπ, sub_self]
    have hm : g (x - algebraMap S Sh s) ∈ Ih ^ n • (⊤ : Submodule S Sh) :=
      Submodule.smul_top_le_comap_smul_top _ g.toLinearMap hsub
    rw [hker, LinearMap.mem_ker, map_sub, g.commutes, map_sub, hπ, sub_eq_zero] at hm
    exact hm
  have hfe : f = e.toRingHom := RingHom.ext fun x => e.symm.injective
    ((hfix x).trans (e.symm_apply_apply x).symm)
  rw [hfe]
  exact e.bijective

private theorem s7_empty_list (U : Presentation B R) (hj : U.J = ⊥) :
    ∃ V : Setup B R, V.toPresentation = U ∧ V.indices = ∅ := by
  refine ⟨{ U with
    indices := ∅
    lower := isLowerSet_empty
    x := fun i => i.property.elim
    generates := ?_
    regular := ?_ }, rfl, rfl⟩
  · rw [Set.range_eq_empty, Ideal.span_empty]
    exact hj.symm
  · intro n hn
    cases n with
    | zero =>
      rw [List.ofFn_zero]
      exact ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _,
        fun _ => RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
    | succ n => exact (hn 0).elim

private theorem s7_empty_completion (U : Presentation B R) (hj : U.J = ⊥)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] B)) :
    Nonempty (completed (CommAlgCat.of B B) ≃ₐ[B] U.localCcD poly) := by
  obtain ⟨V, rfl, hv⟩ := s7_empty_list U hj
  obtain ⟨e, -, -⟩ := empty_ccD V hv
  obtain ⟨e'⟩ := s7_fraction_limit V poly
  exact ⟨e.trans e'⟩

private theorem s7_base_completion (e : S ≃ₐ[S] B) :
    ∃ φ : Sh ≃+* completed (CommAlgCat.of B B),
      ∀ s : S, φ (algebraMap S Sh s) =
        algebraMap B (completed (CommAlgCat.of B B)) (algebraMap S B s) := by
  have he (s : S) : e s = algebraMap S B s := e.commutes s
  have hi : (Ih).map e = Ideal.span {algebraMap S B h} := by
    change (Ideal.span {h}).map e = _
    rw [Ideal.map_span, Set.image_singleton, he]
  refine ⟨(AdicCompletion.congrₐ e hi).toRingEquiv, fun s => ?_⟩
  exact (AdicCompletion.congrₐ_of e hi s).trans
    (congrArg (AdicCompletion.of _ B) (he s))

-- With no variables every polynomial is a scalar. Faithfulness of S → R
-- therefore makes the presenting ideal zero in every simplicial degree.
private theorem s7_empty_scalars {n : ℕ} (U : ToricPresentation n R)
    (hn : n = 0) (hr : Function.Injective (algebraMap S R)) :
    Function.Bijective (algebraMap Sh (coefficient U)) := by
  subst n
  let B₀ := MvPolynomial (Fin 0) S
  have hj : U.J = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨s, rfl⟩ := (show Function.Surjective (algebraMap S B₀) from
      MvPolynomial.C_surjective _) x
    have hz : U.ε (algebraMap S B₀ s) = 0 := hx
    rw [AlgHom.commutes, ← map_zero (algebraMap S R)] at hz
    rw [hr hz, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨φ, hφ⟩ := s7_base_completion (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).symm
  obtain ⟨ψ⟩ := s7_empty_completion U.toPresentation hj ⟨0, ⟨AlgEquiv.refl⟩⟩
  refine s7_bijective_base _ (φ.trans ψ.toRingEquiv) fun s => ?_
  refine Eq.trans ?_ ((congrArg ψ (hφ s)).trans (ψ.commutes _)).symm
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S s) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ s).trans ((toCompletion (U.Bf U.J)).commutes (algebraMap S B₀ s)))

private theorem s7_empty_cech {n : ℕ} (U : ToricPresentation n R)
    (hn : n = 0) (hr : Function.Injective (algebraMap S R)) :
    Nonempty (finiteCech U ≅ (Functor.const SimplexCategory).obj (CommAlgCat.of Sh Sh)) := by
  let e (a : SimplexCategory) : Sh ≃ₐ[Sh] (finiteCech U).obj a :=
    AlgEquiv.ofBijective (Algebra.ofId _ _)
      (s7_empty_scalars (U.blocks a.len) (by rw [hn, Nat.mul_zero]) hr)
  refine ⟨(NatIso.ofComponents (fun a => CommAlgCat.isoMk (e a)) ?_ :
    (Functor.const SimplexCategory).obj (CommAlgCat.of Sh Sh) ≅ finiteCech U).symm⟩
  intro a b f
  ext

local notation "baseDiagram" => Functor.obj (Functor.const SimplexCategory) (CommAlgCat.of Sh Sh)

private theorem s7_constant_zero (n : ℕ) : IsZero ((normalize baseDiagram).X (n+1)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (normalizedTerm baseDiagram (n+1))
  refine subsingleton_of_forall_eq 0 fun x => Subtype.ext ?_
  have hx : x.val ∈ normalizedTerm baseDiagram (n+1) := x.property
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx
  exact hx 0

private theorem s7_constant_normalize :
    Nonempty (normalize baseDiagram ≅
      (CochainComplex.single₀ (ModuleCat.{0} Sh)).obj (ModuleCat.of Sh Sh)) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => match n with
    | 0 => (Submodule.topEquiv : (⊤ : Submodule Sh Sh) ≃ₗ[Sh] Sh).toModuleIso
    | n+1 => (s7_constant_zero n).iso
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ _ (Nat.succ_ne_zero n))) ?_⟩
  intro i j hij
  obtain rfl : i + 1 = j := hij
  exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ _ (Nat.succ_ne_zero i)).eq_of_tgt _ _

end PointHelpers

/-- Paper: Example I.3.2.4.3, p. 89. On the integral point, the empty finite
presentation has constant coefficient algebra and its normalization is the
completed base concentrated in degree zero. -/
theorem point_empty_stage (A : SmoothZ) (_ : A.obj ≃+* ℤ) :
    ∃ (V : generatingSets A.obj), V.val = ∅ ∧
      Nonempty (finiteCech (stage A V) ≅ (Functor.const SimplexCategory).obj (CommAlgCat.of Sh Sh)) ∧
      Nonempty (normalize (finiteCech (stage A V)) ≅
        (CochainComplex.single₀ (ModuleCat.{0} Sh)).obj (ModuleCat.of Sh Sh)) := by
  rename_i e
  have hgen : (∅ : Finset A.obj) ∈ generatingSets A.obj := by
    refine top_unique fun x _ => ?_
    have hx : algebraMap ℤ A.obj (e x) = x := e.injective
      ((map_intCast e (e x)).trans Int.cast_id)
    exact hx ▸ (Algebra.adjoin ℤ ((∅ : Finset A.obj) : Set A.obj)).algebraMap_mem (e x)
  let V : generatingSets A.obj := ⟨∅, hgen⟩
  let φ := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e.toIntAlgEquiv).trans
    (Algebra.TensorProduct.rid ℤ S S)
  have hr : Function.Injective (algebraMap S (TensorProduct ℤ S A.obj)) :=
    Function.LeftInverse.injective (g := φ) (fun s => φ.commutes s)
  obtain ⟨i⟩ := s7_empty_cech (stage A V) Finset.card_empty hr
  obtain ⟨j⟩ := s7_constant_normalize
  exact ⟨V, rfl, ⟨i⟩, ⟨normalization.mapIso i ≪≫ j⟩⟩

/-- Paper: Example I.3.2.4.3, p. 89. On the line the differential on completed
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

/-- Paper: Example I.3.2.4.3, p. 89. The constant monomial has zero Jackson differential. -/
theorem lineDerivative_one : lineDerivative (AdicCompletion.of Ih P 1) = 0 := by
  rw [lineDerivative, AdicCompletion.map_of, ← pow_zero t, s7_jackson_pow, s7_qInt_zero, zero_smul,
    map_zero]

/-- Paper: Example I.3.2.4.3, p. 89. On t to the power m+1 the differential
has coefficient [m+1]q in degree m. -/
theorem lineDerivative_power (m : ℕ) :
    lineDerivative (AdicCompletion.of Ih P (t^(m+1))) =
      algebraMap S Sh (qInt (m+1)) • AdicCompletion.of Ih P (t^m) := by
  rw [lineDerivative, AdicCompletion.map_of, s7_jackson_pow, Nat.add_sub_cancel, map_smul,
    algebraMap_smul]

/-- Paper: Example I.3.2.4.3, p. 89. The line has two copies of the h-adically
completed polynomial module in cochain degrees zero and one. -/
@[expose] def lineComplex : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  HomologicalComplex.double (ModuleCat.ofHom lineDerivative) (c := ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl)

section LineComparisonHelpers

local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A

-- For an S-algebra, completing at the extended principal ideal has the
-- same quotients as completing the underlying S-module.
private theorem s7_power_mem (R : Type) [CommRing R] [Algebra S R] (n : ℕ)
    {M : Type} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M] (x : M) :
    x ∈ ((hIdeal(R)) ^ n • (⊤ : Submodule R M)) ↔
      x ∈ (Ih ^ n • (⊤ : Submodule S M)) := by
  have hi : (Ih).map (algebraMap S R) = hIdeal(R) := by
    change (Ideal.span {h}).map (algebraMap S R) = _
    rw [Ideal.map_span, Set.image_singleton]
  change x ∈ ((hIdeal(R)) ^ n • (⊤ : Submodule R M)).restrictScalars S ↔ _
  rw [← hi, ← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]

private theorem s7_eval_zero (R : Type) [CommRing R] [Algebra S R] (n : ℕ) (y : hat(R)) :
    AdicCompletion.eval (hIdeal(R)) R n y = 0 ↔ y ∈ (Ih ^ n • (⊤ : Submodule S hat(R))) := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
    (Submodule.fg_span_singleton _)]
  exact s7_power_mem R n y

-- Module completion over S takes the h-adic completion map of R to an isomorphism.
private theorem s7_complete_unit (R : Type) [CommRing R] [Algebra S R] :
    Function.Bijective (AdicCompletion.map Ih (IsScalarTower.toAlgHom S R hat(R)).toLinearMap) := by
  let f := (IsScalarTower.toAlgHom S R hat(R)).toLinearMap
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine AdicCompletion.ext fun n => ?_
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have he : f r ∈ Ih ^ n • (⊤ : Submodule S hat(R)) := by
      have hz := congrArg (fun z : AdicCompletion Ih hat(R) => z.val n) hx
      rw [AdicCompletion.map_val_apply, ← hr] at hz
      exact (Submodule.Quotient.mk_eq_zero _).mp hz
    rw [← hr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((s7_power_mem R n r).mp
      ((Submodule.Quotient.mk_eq_zero _).mp ((s7_eval_zero R n (f r)).mpr he)))
  · apply AdicCompletion.map_surjective_of_mkQ_comp_surjective
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
    refine ⟨r, (Submodule.Quotient.eq _).mpr ?_⟩
    have hm := (s7_eval_zero R 1 (f r - y)).mp (by rw [map_sub, sub_eq_zero]; exact hr)
    rw [pow_one] at hm
    exact hm

private def s7_lineFrame : EtaleFrame 1 P :=
  ⟨AlgHom.id S P, RingHom.Etale.containsIdentities _⟩

private def s7_inc : P →ₐ[S] hat(P) := IsScalarTower.toAlgHom S P hat(P)

private theorem s7_line_shift :
    (s7_lineFrame.shift 0).comp s7_inc = s7_inc.comp (jacksonShift 0) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [Fin.fin_one_eq_zero i, AlgHom.comp_apply, AlgHom.comp_apply, jacksonShift,
    MvPolynomial.aeval_X, ite_eq_left rfl, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  exact (s7_lineFrame.shift_t 0 0).trans (ite_eq_left rfl)

-- Cancel ht in the completed polynomial ring to compare the two Jackson operators.
private theorem s7_line_partial (p : P) :
    s7_lineFrame.partialOp 0 (s7_inc p) = s7_inc (jacksonPolynomial 0 p) := by
  apply s7_lineFrame.ht_regular 0
  change algebraMap S _ h * s7_lineFrame.t 0 * s7_lineFrame.partialOp 0 (s7_inc p) =
    algebraMap S _ h * s7_lineFrame.t 0 * s7_inc (jacksonPolynomial 0 p)
  have hs : s7_lineFrame.shift 0 (s7_inc p) = s7_inc (jacksonShift 0 p) :=
    AlgHom.congr_fun s7_line_shift p
  rw [s7_lineFrame.partial_difference, hs, ← map_sub, ← jacksonPolynomial_difference,
    map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

private def s7_polynomialForm (b : ℕ) : P →ₗ[S] s7_lineFrame.L.X b :=
  LinearMap.pi fun _ : Fin b ↪o Fin 1 => s7_inc.toLinearMap

-- Whenever there is an exterior symbol in one variable, it is unique.
private theorem s7_form_bijective (b : ℕ) (j : Fin b ↪o Fin 1) :
    Function.Bijective (AdicCompletion.map Ih (s7_polynomialForm b)) := by
  let e : hat(P) ≃ₗ[S] s7_lineFrame.L.X b :=
    { toFun := fun x _ => x
      invFun := fun f => f j
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i =>
        congrArg f (DFunLike.ext j i fun _ => Subsingleton.elim _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : s7_polynomialForm b = e.toLinearMap ∘ₗ s7_inc.toLinearMap := rfl
  rw [he, ← AdicCompletion.map_comp]
  exact (AdicCompletion.congr Ih e).bijective.comp (s7_complete_unit P)

private theorem s7_form_d :
    (s7_lineFrame.L.d 0 1).hom ∘ₗ s7_polynomialForm 0 =
      s7_polynomialForm 1 ∘ₗ jacksonPolynomial 0 := by
  refine LinearMap.ext fun p => funext fun I => ?_
  change jacksonDifferential s7_lineFrame.partialOp 0 (fun _ => s7_inc p) I =
    s7_inc (jacksonPolynomial 0 p)
  rw [jacksonDifferential, LinearMap.pi_apply, Fin.sum_univ_one, LinearMap.smul_apply,
    Fin.val_zero, pow_zero, one_smul, LinearMap.comp_apply, LinearMap.proj_apply,
    Fin.fin_one_eq_zero (I 0), s7_line_partial]

local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

private def s7_form_iso (b : ℕ) (j : Fin b ↪o Fin 1) :
    ModuleCat.of Sh (AdicCompletion Ih P) ≅ ((Hh).obj s7_lineFrame.L).X b :=
  (LinearEquiv.ofBijective _ (s7_form_bijective b j)).toModuleIso

-- Completing the polynomial identity intertwines the differentials on all coefficients.
private theorem s7_form_square :
    (s7_form_iso 0 OrderEmbedding.ofIsEmpty).hom ≫ ((Hh).obj s7_lineFrame.L).d 0 1 =
      ModuleCat.ofHom lineDerivative ≫ (s7_form_iso 1 (OrderEmbedding.id _)).hom := by
  apply ModuleCat.hom_ext
  change (AdicCompletion.map Ih (s7_lineFrame.L.d 0 1).hom) ∘ₗ
      AdicCompletion.map Ih (s7_polynomialForm 0) =
    (AdicCompletion.map Ih (s7_polynomialForm 1)) ∘ₗ AdicCompletion.map Ih (jacksonPolynomial 0)
  rw [AdicCompletion.map_comp, AdicCompletion.map_comp, s7_form_d]

private theorem s7_forms_zero (n : ℕ) : IsZero (((Hh).obj s7_lineFrame.L).X (n+2)) := by
  apply ToricPresentation.hCompletion.map_isZero
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => funext fun I => ?_⟩
  have hcard := Fintype.card_le_of_injective I I.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

private theorem s7_line_complex_iso :
    Nonempty (lineComplex ≅ (Hh).obj s7_lineFrame.L) := by
  let f := ModuleCat.ofHom lineDerivative
  have hrel : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let e₀ := HomologicalComplex.doubleXIso₀ f hrel
  let e₁ := HomologicalComplex.doubleXIso₁ f hrel (by decide)
  let u := s7_form_iso 0 OrderEmbedding.ofIsEmpty
  let v := s7_form_iso 1 (OrderEmbedding.id _)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => match n with
    | 0 => e₀ ≪≫ u
    | 1 => e₁ ≪≫ v
    | n+2 => (HomologicalComplex.isZero_double_X f hrel (n+2) (by omega) (by omega)).iso
        (s7_forms_zero n)) ?_⟩
  intro i j hij
  obtain rfl : i+1 = j := hij
  cases i with
  | zero =>
    change (e₀.hom ≫ u.hom) ≫ ((Hh).obj s7_lineFrame.L).d 0 1 =
      (HomologicalComplex.double f hrel).d 0 1 ≫ e₁.hom ≫ v.hom
    rw [HomologicalComplex.double_d f hrel (by decide), Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (e₀.hom ≫ ·) s7_form_square
  | succ n => exact (s7_forms_zero n).eq_of_tgt _ _

private def s7_line_fiber : (P ⧸ hIdeal(P)) ≃+* Polynomial ℤ :=
  let e : (S ⧸ Ih) ≃+* ℤ :=
    (Ideal.quotEquivOfEq (show Ih = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} by
      rw [h, Polynomial.C_1]; rfl)).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let i : hIdeal(P) = (Ih).map (algebraMap S P) := by
    change _ = (Ideal.span {h}).map (algebraMap S P)
    rw [Ideal.map_span, Set.image_singleton]
  (Ideal.quotEquivOfEq i).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor P Ih).toRingEquiv.trans
      ((MvPolynomial.algebraTensorAlgEquiv S (S ⧸ Ih)).toRingEquiv.trans
        ((MvPolynomial.mapEquiv (Fin 1) e).trans (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv)))

end LineComparisonHelpers

/-- Paper: Example I.3.2.4.3, p. 89. This two-term Jackson complex represents the
value of the common functor on the integral affine line. -/
theorem line_comparison (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) :
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    Nonempty (Q.obj lineComplex ≅ Q.obj (cochains.obj A)) := by
  rename_i e
  intro Q
  obtain ⟨U, hu⟩ := ToricPresentation.exists_of_eval inferInstance (AlgHom.id S P)
    Function.surjective_id
  let F : FramedPresentation 1 0 P := ⟨s7_lineFrame, U, fun i => by rw [hu]; rfl⟩
  obtain ⟨i⟩ := s7_line_complex_iso
  exact ⟨Q.mapIso i ≪≫ framedEquiv F A (s7_line_fiber.trans e.symm)⟩

/-- Paper: Example I.3.2.4.3, p. 89. The coefficient of t to the m extends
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

/-- Paper: Example I.3.2.4.3, p. 89. The canonical identification of degree-one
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

/-- Paper: Example I.3.2.4.3, p. 89. For every m+1 the indicated monomial class splits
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

/-- Paper: Example I.3.2.4.3, p. 89. Specialization of each positive Jackson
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

/-- Paper: Example I.3.2.4.3, p. 89. At m+1 = 2 the class of t dt in the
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
