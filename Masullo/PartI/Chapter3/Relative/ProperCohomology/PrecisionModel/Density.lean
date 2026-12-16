module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars
import Masullo.PartI.Chapter3.Absolute.ParameterChange.Fractions
import Mathlib.Algebra.Ring.GeomSum
import StacksFrontier.RingTheory.AdicCompletion.KerEval

/-! ADII 9.3.1 and Complete I.3.5.5.1. Rational tests on the Taylor nerve
are determined by polynomial coefficients. The Taylor bound and the
factorial bound play different roles in this argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

section

variable {M : Type} [AddCommGroup M]

/-- A map on an expanded Habiro algebra sees only finite Taylor precision. -/
@[expose] def TaylorBound (D : CommAlgCat.{0} Habiro) (g : completeAlgebra.obj D → M) : Prop :=
  ∃ m : ℕ, ∀ x, g (t(completeAlgebra.obj D) ^ m * x) = 0

/-- Two finite Taylor tests agreeing on the expansion unit agree everywhere. -/
theorem taylor_ext (D : CommAlgCat.{0} Habiro) (g k : completeAlgebra.obj D →+ M)
    (hg : TaylorBound D g) (hk : TaylorBound D k)
    (he : ∀ x, g (expand.app D x) = k (expand.app D x)) (y : completeAlgebra.obj D) :
    g y = k y := by
  obtain ⟨m, hm⟩ := hg
  obtain ⟨n, hn⟩ := hk
  let I := Ideal.span {t(D)}
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (m+n) y)
  have hz : y - expand.app D x ∈ RingHom.ker (AdicCompletion.evalₐ I (m+n)).toRingHom :=
    RingHom.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr hx.symm))
  rw [AdicCompletion.ker_evalₐ_eq_map_pow I (Submodule.fg_span_singleton _), Ideal.map_pow,
    Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply, Ideal.span_singleton_pow] at hz
  change y - expand.app D x ∈ Ideal.span {t(completeAlgebra.obj D) ^ (m+n)} at hz
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hz
  have h₁ : g y = g (expand.app D x) := by
    rw [← sub_eq_zero, ← map_sub, hz, pow_add, mul_assoc]
    exact hm _
  have h₂ : k y = k (expand.app D x) := by
    rw [← sub_eq_zero, ← map_sub, hz, add_comm m n, pow_add, mul_assoc]
    exact hn _
  exact h₁.trans ((he x).trans h₂.symm)

variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)
local notation "B" => U.toAmbient.Bf U.J
local notation "ι" => algebraMap P[e] B
local notation "c" => algebraMap S P[e]

/-- A finite test on the factorial completion is determined by a residue. -/
@[expose] def StageBound (g : U.habiroEnvelope → M) : Prop :=
  ∃ n, ∀ x y : U.habiroEnvelope, (show U.fractional.HSystem.limit from x).val n =
    (show U.fractional.HSystem.limit from y).val n → g x = g y

/-- At any fixed Taylor precision an element of the primewise coproduct
is represented by a polynomial after multiplication by a nonzero integer. -/
theorem fractional_multiple (m : ℕ) (z : B) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ p : P[e], ∃ w : B, k • z = ι p + (ι (c h)) ^ m * w := by
  obtain ⟨s, hs, x, hx⟩ := Parameter.clear_B U.toAmbient U.J z
  let a := Polynomial.eval 1 s
  have ha : a ≠ 0 := hs.1
  obtain ⟨b, hb⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
  rw [Polynomial.C_1, ← show h = Polynomial.X - 1 from rfl, eq_intCast Polynomial.C] at hb
  have hd := (Commute.all (a : S) (a - s)).sub_dvd_pow_sub_pow m
  rw [sub_sub_cancel] at hd
  obtain ⟨u, hu⟩ := hd
  have hu' : ((a ^ m : ℤ) : S) = s * u + h ^ m * (-b) ^ m := by
    have he : (a : S) - s = h * -b := by rw [mul_neg, ← hb, neg_sub]
    rw [Int.cast_pow, ← hu, he, mul_pow, sub_add_cancel]
  refine ⟨a ^ m, pow_ne_zero _ ha, x * c u, ι (c ((-b)^m)) * z, ?_⟩
  have hc := congrArg ((ι).comp c) hu'
  simp only [RingHom.comp_apply, map_intCast, map_mul, map_pow, map_add] at hc
  rw [zsmul_eq_mul, hc, add_mul, mul_right_comm _ _ z, hx, map_mul, mul_assoc, map_pow, map_pow]

private theorem same_fraction (g : U.habiroEnvelope →+ M) (hg : StageBound U g)
    {n : ℕ} (hn : hg.choose ≤ n) (x : U.habiroEnvelope) (z : B)
    (hz : Ideal.Quotient.mk (U.fractional.HSystem.level n) z =
      (show U.fractional.HSystem.limit from x).val n) : g x = g (U.toHabiroEnvelope z) := by
  apply hg.choose_spec
  exact (U.fractional.HSystem.compat x hn).symm.trans
    (congrArg (Ideal.Quotient.factor (U.fractional.HSystem.anti hn)) hz.symm)

private theorem stage_ext_aux (g : U.habiroEnvelope →+ M) {n m : ℕ}
    (hg : ∀ x, g (t(U.habiroEnvelope) ^ n * x) = 0) (hn : n ≤ m)
    {k : ℤ} {z w : B} {p : P[e]} (h : k • z = ι p + (ι (c h)) ^ m * w) :
    k • g (U.toHabiroEnvelope z) = g (U.toHabiroEnvelope (ι p)) := by
  rw [← map_zsmul, ← map_zsmul, h, map_add, map_mul, map_pow, U.toHabiroEnvelope_algebraMap,
    map_add, ← Nat.add_sub_of_le hn, pow_add, mul_assoc, hg, add_zero]

/-- Polynomial tests determine any additive map into a rational module
bounded in both the parameter and the factorial system. -/
theorem stage_ext [Module ℚ M] (g k : U.habiroEnvelope →+ M)
    (hg : StageBound U g) (hk : StageBound U k)
    (h₁ : ∃ n : ℕ, ∀ x, g (t(U.habiroEnvelope) ^ n * x) = 0)
    (h₂ : ∃ n : ℕ, ∀ x, k (t(U.habiroEnvelope) ^ n * x) = 0)
    (he : ∀ p : P[e], g (U.toHabiroEnvelope (ι p)) = k (U.toHabiroEnvelope (ι p)))
    (x : U.habiroEnvelope) : g x = k x := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    ((show U.fractional.HSystem.limit from x).val (max hg.choose hk.choose))
  rw [same_fraction U g hg (le_max_left _ _) x z hz,
      same_fraction U k hk (le_max_right _ _) x z hz]
  obtain ⟨a, ha, p, w, hw⟩ := fractional_multiple U (max m n) z
  apply smul_right_injective M (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)
  simp only [Int.cast_smul_eq_zsmul]
  exact (stage_ext_aux U g hm (le_max_left _ _) hw).trans
    ((he p).trans (stage_ext_aux U k hn (le_max_right _ _) hw).symm)

end

section

variable {M : Type} [AddCommGroup M] {e l : ℕ} {T T' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
    {U : ToricPresentation e T} {V : ToricPresentation l T'}

/-- A change of presentation preserves the factorial bound. -/
theorem stageBound_map (u : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    {g : V.habiroEnvelope → M} (hg : StageBound V g) :
    StageBound U (fun x => g (ToricPresentation.habiroEnvelopeMap u x)) := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, fun x y h => hn _ _ (congrArg (Ideal.quotientMap _
    (ToricPresentation.fractionalMap u) (ToricPresentation.fractionalMap_H u n)) h)⟩

theorem taylorBound_map {D D' : CommAlgCat.{0} Habiro} (u : D ⟶ D')
    {g : completeAlgebra.obj D' → M} (hg : TaylorBound D' g) :
    TaylorBound D (fun x => g (completeAlgebra.map u x)) := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, fun x => ?_⟩
  change g ((completeAlgebra.map u).hom _) = _
  rw [map_mul, map_pow, AlgHom.commutes]
  exact hm _

theorem taylorBound_stage {D : CommAlgCat.{0} Habiro} (u : U.habiroEnvelope ⟶ D)
    {g : completeAlgebra.obj D → M} (hg : TaylorBound D g) :
    ∃ n : ℕ, ∀ x, g (expand.app D (u (t(U.habiroEnvelope)^n * x))) = 0 := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, fun x => ?_⟩
  let f := ((expand.app D).hom.comp u.hom)
  change g (f _) = _
  rw [map_mul, map_pow, AlgHom.commutes]
  exact hm _

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

/-- The expanded inclusion of one finite factorial stage. -/
@[expose] def insertStage (V : generators F E) (a : SimplexCategory) :
    (toric F V a).habiroEnvelope →+* ((expandedNerve F).obj E).obj a :=
  ((RelativeNerve.inclusion F V).app a ≫ expand.app ((RelativeNerve.nerve F E).obj a)).hom.toRingHom

/-- Two finite bounds for an additive evaluation on a full Taylor term. -/
@[expose] def Bounded (E : Sm) (a : SimplexCategory) (g : ((expandedNerve F).obj E).obj a → M) : Prop :=
  TaylorBound ((RelativeNerve.nerve F E).obj a) g ∧
    ∀ V : generators F E, StageBound (toric F V a) (fun x => g (insertStage F V a x))

theorem bounded_comp {g : ((expandedNerve F).obj E).obj a → M} (hg : Bounded F E a g) (k : M →+ M') :
    Bounded F E a (fun x => k (g x)) := by
  obtain ⟨⟨m, hm⟩, hV⟩ := hg
  refine ⟨⟨m, fun x => (congrArg k (hm x)).trans (map_zero k)⟩, fun V => ?_⟩
  obtain ⟨n, hn⟩ := hV V
  exact ⟨n, fun x y h => congrArg k (hn x y h)⟩

theorem bounded_simplex (θ : a ⟶ b) {g : ((expandedNerve F).obj E).obj b → M} (hg : Bounded F E b g) :
    Bounded F E a (fun x => g (((expandedNerve F).obj E).map θ x)) := by
  refine ⟨taylorBound_map ((RelativeNerve.nerve F E).map θ) hg.1, fun V => ?_⟩
  have he (x : (toric F V a).habiroEnvelope) :
      ((expandedNerve F).obj E).map θ (insertStage F V a x) =
        insertStage F V b ((stage F V).map θ x) :=
    (ConcreteCategory.congr_hom (expand.naturality ((RelativeNerve.nerve F E).map θ)).symm _).trans
      (congrArg (expand.app _) (simplex_inclusion_apply F V θ x))
  simp only [he]
  exact stageBound_map (substitution F (𝟙 E) V V (fun _ hv => hv) θ).toPresentationMap (hg.2 V)

theorem bounded_natural (f : E ⟶ E') {g : ((expandedNerve F).obj E').obj a → M} (hg : Bounded F E' a g) :
    Bounded F E a (fun x => g (((expandedNerve F).map f).app a x)) := by
  refine ⟨taylorBound_map ((nerveMap F f).app a) hg.1, fun V => ?_⟩
  obtain ⟨W, hw⟩ := exists_target F f V
  have he (x : (toric F V a).habiroEnvelope) :
      ((expandedNerve F).map f).app a (insertStage F V a x) =
        insertStage F W a ((stageMap F f V W hw).app a x) :=
    (ConcreteCategory.congr_hom (expand.naturality ((nerveMap F f).app a)).symm _).trans
      (congrArg (expand.app _) (nerveMap_inclusion_apply F f V W hw a x))
  simp only [he]
  exact stageBound_map (substitution F f V W hw (𝟙 a)).toPresentationMap (hg.2 W)

/-- Test equality of finite additive evaluations on the full Taylor
nerve by testing all finite polynomial presentations. -/
theorem bounded_ext [Module ℚ M] (g k : ((expandedNerve F).obj E).obj a →+ M)
    (hg : Bounded F E a g) (hk : Bounded F E a k)
    (he : ∀ (V : generators F E) (p : p(V,a)), g (insertStage F V a (coefficient F V a p)) =
      k (insertStage F V a (coefficient F V a p))) (x : ((expandedNerve F).obj E).obj a) : g x = k x := by
  refine taylor_ext _ g k hg.1 hk.1 ?_ x
  intro y
  obtain ⟨V, z, rfl⟩ := exists_representative F a y
  let i := (RelativeNerve.inclusion F V).app a
  exact stage_ext (toric F V a) (g.comp (insertStage F V a).toAddMonoidHom)
    (k.comp (insertStage F V a).toAddMonoidHom) (hg.2 V) (hk.2 V)
    (taylorBound_stage (U := toric F V a) i hg.1)
    (taylorBound_stage (U := toric F V a) i hk.1) (he V) z

end Masullo.ADII.Scholze.RelativeTotal.Precision
