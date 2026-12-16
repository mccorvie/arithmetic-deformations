module

public import Masullo.PartIV.Chapter2.FirstOrderDeformations
public import Masullo.PartIV.Chapter2.ModuliLocalConditions
import Masullo.PartIV.Chapter2.StrataObstruction_Imports

/-! Complete IV.2.4.3, p. 420. The obstruction to algebraicity is tested on
automorphisms of the trivial bundle. The fully faithful matrix chart of IV.2.2
identifies these with the stabilizer of the identity comparison. Full local
conditions containing that object have exactly the same automorphisms. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

open TrivSqZeroExt

section Square
variable (F : Type u) [Field F] [NumberField F]

local notation "A" => 𝓞 F
local notation "Q" => F ⧸ (1 : Submodule (𝓞 F) F)
local notation "T" => TrivSqZeroExt (𝓞 F) F
local notation "C₀" => TrivSqZeroExt (𝓞 F) Q

local instance instRightFieldStrata : Module Aᵐᵒᵖ F :=
  Module.compHom F (RingEquiv.toOpposite A).symm.toRingHom

local instance instCentralFieldStrata : IsCentralScalar A F := ⟨fun _ _ => rfl⟩

local instance instRightQuotStrata : Module Aᵐᵒᵖ Q :=
  Module.compHom Q (RingEquiv.toOpposite A).symm.toRingHom

local instance instCentralQuotStrata : IsCentralScalar A Q := ⟨fun _ _ => rfl⟩

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The square-zero quotient
and the map from the dual numbers induced by the inclusion A → F. -/
@[expose] def obstructionQuot : T →ₐ[A] C₀ :=
  TrivSqZeroExt.map (1 : Submodule A F).mkQ

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Projection of the fibre
product to T, preserving the first summand and including the second into F. -/
@[expose] def obstructionIncl : DualNumber A →ₐ[A] T :=
  TrivSqZeroExt.map (Algebra.linearMap A F)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Explicit effect on ε. -/
theorem obstruction_eps :
    obstructionIncl F DualNumber.eps = inr (1 : F) ∧
    obstructionQuot F (inr (1 : F)) = 0 := by
  constructor
  · change obstructionIncl F (inr 1) = _
    rw [obstructionIncl, map_inr, Algebra.linearMap_apply, map_one]
  · have h : (Submodule.Quotient.mk (1 : F) : Q) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨1, one_smul A (1 : F)⟩
    rw [obstructionQuot, map_inr, Submodule.mkQ_apply, h]
    rfl

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Surjectivity and square-zero kernel. -/
theorem obstruction_squareZero :
    Function.Surjective (obstructionQuot F) ∧ RingHom.ker (obstructionQuot F) ^ 2 = ⊥ := by
  constructor
  · intro x
    obtain ⟨y, hy⟩ := (1 : Submodule A F).mkQ_surjective x.snd
    refine ⟨(x.fst, y), TrivSqZeroExt.ext ?_ ?_⟩
    · exact fst_map (1 : Submodule A F).mkQ (x.fst, y)
    · exact (snd_map (1 : Submodule A F).mkQ (x.fst, y)).trans hy
  · rw [pow_two, eq_bot_iff, Ideal.mul_le]
    have aux : ∀ t ∈ RingHom.ker (obstructionQuot F), t = inr t.snd := by
      intro t ht
      have h := congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp ht)
      rw [obstructionQuot, fst_map, fst_zero] at h
      exact TrivSqZeroExt.ext h rfl
    intro x hx y hy
    rw [aux x hx, aux y hy, inr_mul_inr]
    exact Ideal.zero_mem _

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The map to the ring
pullback is bijective, expressed by its graph on compatible pairs. -/
theorem obstruction_pullback :
    ∀ t : T, ∀ a : A, obstructionQuot F t = algebraMap A C₀ a ↔
      ∃! d : DualNumber A, obstructionIncl F d = t ∧ dualNumberProj F A d = a := by
  intro t a
  constructor
  · intro e
    have ha := congrArg TrivSqZeroExt.fst e
    have hb := congrArg TrivSqZeroExt.snd e
    rw [obstructionQuot, fst_map] at ha
    rw [obstructionQuot, snd_map, Submodule.mkQ_apply] at hb
    change t.fst = a at ha
    change (Submodule.Quotient.mk t.snd : Q) = 0 at hb
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at hb
    obtain ⟨b, hb⟩ := hb
    refine ⟨(a, b), ⟨TrivSqZeroExt.ext ?_ ?_, rfl⟩, ?_⟩
    · exact (fst_map (Algebra.linearMap A F) (a,b)).trans ha.symm
    · exact (snd_map (Algebra.linearMap A F) (a,b)).trans hb
    · rintro d ⟨hd, hd'⟩
      refine TrivSqZeroExt.ext hd' (IsFractionRing.injective A F ?_)
      have eq := congrArg TrivSqZeroExt.snd hd
      rw [obstructionIncl, snd_map, Algebra.linearMap_apply] at eq
      exact eq.trans hb.symm
  · rintro ⟨d, ⟨rfl, rfl⟩, _⟩
    apply TrivSqZeroExt.ext
    · rw [obstructionQuot, fst_map, obstructionIncl, fst_map]
      rfl
    · rw [obstructionQuot, snd_map, obstructionIncl, snd_map, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_one.mpr ⟨d.snd, rfl⟩)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The two square-zero
summands are divisible by each nonzero base element. -/
theorem obstruction_divisible (a : A) (ha : a ≠ 0) :
    Function.Surjective (fun x : F => a • x) ∧
    Function.Surjective (fun x : Q => a • x) := by
  have hf : Function.Surjective (fun x : F => a • x) := by
    have hn : algebraMap A F a ≠ 0 := fun e =>
      ha (IsFractionRing.injective A F (e.trans (map_zero _).symm))
    intro x
    refine ⟨x / algebraMap A F a, ?_⟩
    exact (Algebra.smul_def a _).trans (mul_div_cancel₀ _ hn)
  refine ⟨hf, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := (1 : Submodule A F).mkQ_surjective x
  obtain ⟨z, rfl⟩ := hf y
  exact ⟨(1 : Submodule A F).mkQ z, (map_smul _ _ _).symm⟩

variable (H : Type u) [Field H] [NumberField H] [Algebra F H]

section DivisibleCompletion

variable {N : Type u} [AddCommGroup N] [Module (𝓞 F) N] [Module (𝓞 F)ᵐᵒᵖ N]
  [IsCentralScalar (𝓞 F) N]

private theorem obstruction_tmul_inr_zero (w : HeightOneSpectrum (𝓞 H))
    (divisible : ∀ a : A, a ≠ 0 → Function.Surjective (fun x : N => a • x))
    (m : ℕ) (b : LocalCoeffQuot H w m) (x : N) :
    b ⊗ₜ[A] (inr x : TrivSqZeroExt A N) = 0 := by
  let v := w.under A
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero m v.ne_bot)
  have hpow : v.asIdeal ^ m ≤ (w.asIdeal ^ m).comap (algebraMap A (𝓞 H)) :=
    Ideal.le_comap_pow _ m
  have hzero : algebraMap A (LocalCoeffQuot H w m) a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hmem := hpow ha
    rw [Ideal.mem_comap] at hmem
    change algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap A (𝓞 H) a) ∈
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) ^ m
    rw [← Ideal.mem_comap, ← Ideal.under_def, w.under_maximalIdeal_pow_adicCompletionIntegers]
    exact hmem
  obtain ⟨y, rfl⟩ := divisible a ha₀ x
  rw [inr_smul, ← TensorProduct.smul_tmul, Algebra.smul_def a b, hzero, zero_mul,
    TensorProduct.zero_tmul]

private theorem obstruction_divisible_completion (w : HeightOneSpectrum (𝓞 H))
    (divisible : ∀ a : A, a ≠ 0 → Function.Surjective (fun x : N => a • x)) :
    Function.Bijective (LocalCoeffRing.fromInt F H w (TrivSqZeroExt A N)) ∧
      ∀ x : N, LocalCoeffRing.fromParam F H w (TrivSqZeroExt A N) (inr x) = 0 := by
  let p := LocalCoeffRing.baseChange F H w (fstHom A A N)
  let i := LocalCoeffRing.baseChange F H w (inlAlgHom A A N)
  have hp : Function.Injective p := by
    refine Function.LeftInverse.injective (g := i) ?_
    intro z
    apply (LocalCoeffRing.isRingTowerLimit F H w (TrivSqZeroExt A N)).ext
    intro m
    dsimp only [i, p]
    rw [LocalCoeffRing.π_baseChange, LocalCoeffRing.π_baseChange]
    induction LocalCoeffRing.π F H w (TrivSqZeroExt A N) m z using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        fstHom_apply, inlAlgHom_apply]
      conv_rhs => rw [← inl_fst_add_inr_snd_eq t, TensorProduct.tmul_add,
        obstruction_tmul_inr_zero F H w divisible, add_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomp : p.comp (LocalCoeffRing.fromInt F H w (TrivSqZeroExt A N)) =
      LocalCoeffRing.fromInt F H w A :=
    LocalCoeffRing.baseChange_comp_fromInt F H w (fstHom A A N)
  have hbij := LocalCoeffRing.fromInt_bijective F H w
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := hbij.injective
    rw [← hcomp] at h
    exact Function.Injective.of_comp h
  · intro z
    obtain ⟨b, hb⟩ := hbij.surjective (p z)
    exact ⟨b, hp ((RingHom.congr_fun hcomp b).trans hb)⟩
  · intro x
    apply (LocalCoeffRing.isRingTowerLimit F H w (TrivSqZeroExt A N)).ext
    intro m
    rw [LocalCoeffRing.π_fromParam, map_zero]
    exact obstruction_tmul_inr_zero F H w divisible m 1 x

end DivisibleCompletion

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Completion after tensoring
kills both summands at every finite place. The isomorphisms are the canonical maps. -/
theorem obstruction_completions (w : HeightOneSpectrum (𝓞 H)) :
    Function.Bijective (LocalCoeffRing.fromInt F H w T) ∧
    Function.Bijective (LocalCoeffRing.fromInt F H w C₀) ∧
    (∀ x : F, LocalCoeffRing.fromParam F H w T (inr x) = 0) ∧
    (∀ y : Q, LocalCoeffRing.fromParam F H w C₀ (inr y) = 0) := by
  have hf := obstruction_divisible_completion F H w (fun a ha => (obstruction_divisible F a ha).1)
  have hq := obstruction_divisible_completion F H w (fun a ha => (obstruction_divisible F a ha).2)
  exact ⟨hf.1, hq.1, hf.2, hq.2⟩

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The scalar 1+hε before
imposing comparison compatibility. -/
@[expose] def obstructionScalar (R : Type u) [CommRing R] [Algebra A R] (ε : R) :
    GlobalDisc F H R :=
  1 + (GlobalDisc.ringEquiv F H R).symm PowerSeries.X * GlobalDisc.fromParam F H R ε

section GlobalScalar

private theorem obstructionScalar_baseChange {R S : Type u} [CommRing R] [Algebra A R]
    [CommRing S] [Algebra A S] (f : R →ₐ[A] S) (e : R) :
    GlobalDisc.baseChange F H f (obstructionScalar F H R e) = obstructionScalar F H S (f e) := by
  have hx : GlobalDisc.baseChange F H f ((GlobalDisc.ringEquiv F H R).symm PowerSeries.X) =
      (GlobalDisc.ringEquiv F H S).symm PowerSeries.X :=
    PowerSeries.map_X (Algebra.TensorProduct.map (AlgHom.id A (𝓞 H)) f).toRingHom
  have he : GlobalDisc.baseChange F H f (GlobalDisc.fromParam F H R e) =
      GlobalDisc.fromParam F H S (f e) := by
    change PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id A (𝓞 H)) f).toRingHom
      (PowerSeries.C (1 ⊗ₜ[A] e)) = PowerSeries.C (1 ⊗ₜ[A] f e)
    rw [PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  simp only [obstructionScalar, map_add, map_one, map_mul, hx, he]

private theorem obstructionScalar_zero (R : Type u) [CommRing R] [Algebra A R] :
    obstructionScalar F H R 0 = 1 := by
  rw [obstructionScalar, map_zero, mul_zero, add_zero]

private theorem obstruction_map_scalar {B C : Type u} [Semiring B] [Semiring C]
    (f : B →+* C) (r : ℕ) (b : B) :
    (Matrix.scalar (Fin r) b).map f = Matrix.scalar (Fin r) (f b) := by
  rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero f), Matrix.scalar_apply]

private theorem obstruction_globalIncl_injective :
    Function.Injective (GlobalDisc.baseChange F H (obstructionIncl F)) := by
  let f := obstructionIncl F
  have hf : Function.Injective f := by
    intro x y h
    apply TrivSqZeroExt.ext
    · simpa only [f, obstructionIncl, fst_map] using congrArg (fun t : T => t.fst) h
    · apply IsFractionRing.injective A F
      simpa only [f, obstructionIncl, snd_map, Algebra.linearMap_apply] using
        congrArg (fun t : T => t.snd) h
  let : Module.Flat A (𝓞 H) := inferInstance
  exact PowerSeries.map_injective _
    (Module.Flat.lTensor_preserves_injective_linearMap (M := 𝓞 H) f.toLinearMap hf)

end GlobalScalar

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The matrix on T and
the identity on A agree over C. There is only one possible global lift. -/
theorem obstruction_unique_matrix (r : ℕ) :
    let M := Matrix.scalar (Fin r) (obstructionScalar F H T (inr 1))
    IsUnit M ∧ M.map (GlobalDisc.baseChange F H (obstructionQuot F)) = 1 ∧
    ∀ D : Matrix (Fin r) (Fin r) (GlobalDisc F H (DualNumber A)),
      (D.map (GlobalDisc.baseChange F H (obstructionIncl F)) = M ∧
        D.map (GlobalDisc.baseChange F H (dualNumberProj F A)) = 1) ↔
        D = Matrix.scalar (Fin r) (obstructionScalar F H (DualNumber A) DualNumber.eps) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply IsUnit.map (Matrix.scalar (Fin r))
    apply IsNilpotent.isUnit_one_add
    refine ⟨2, ?_⟩
    rw [mul_pow, ← map_pow (GlobalDisc.fromParam F H T), pow_two (inr (1 : F) : T),
      inr_mul_inr, map_zero, mul_zero]
  · rw [obstruction_map_scalar, obstructionScalar_baseChange, (obstruction_eps F).2,
      obstructionScalar_zero, map_one]
  · intro D
    have hT : (Matrix.scalar (Fin r) (obstructionScalar F H (DualNumber A) DualNumber.eps)).map
        (GlobalDisc.baseChange F H (obstructionIncl F)) =
        Matrix.scalar (Fin r) (obstructionScalar F H T (inr 1)) := by
      rw [obstruction_map_scalar, obstructionScalar_baseChange, (obstruction_eps F).1]
    have hA : (Matrix.scalar (Fin r) (obstructionScalar F H (DualNumber A) DualNumber.eps)).map
        (GlobalDisc.baseChange F H (dualNumberProj F A)) = 1 := by
      have h : dualNumberProj F A DualNumber.eps = 0 := rfl
      rw [obstruction_map_scalar, obstructionScalar_baseChange, h, obstructionScalar_zero, map_one]
    constructor
    · rintro ⟨h, _⟩
      apply Matrix.ext
      intro i j
      apply obstruction_globalIncl_injective F H
      exact congrArg (fun M => M i j) (h.trans hT.symm)
    · rintro rfl
      exact ⟨hT, hA⟩

variable {F H}
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Automorphisms of the identity
comparison in the free chart of (IV.2.2.1.1). -/
@[expose] def trivialChartAut {B I : Type u} [CommRing B] {L : I → Type u}
    [∀ i, CommRing (L i)] (D : ModuliDiagram B I L) {r : ℕ} (M : GL (Fin r) B) : Prop :=
  ∀ i, M.val.map (D.iMap i) = M.val.map (D.sMap i)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The compatibility test
is precisely the automorphism condition for the identity tuple. -/
theorem trivialChartAut_iff {B I : Type u} [CommRing B] {L : I → Type u}
    [∀ i, CommRing (L i)] (D : ModuliDiagram B I L) (r : ℕ) (M : GL (Fin r) B) :
    trivialChartAut D M ↔ M • (show D.GLProd r from fun _ => 1) = (show D.GLProd r from fun _ => 1) := by
  constructor
  · intro h
    funext i
    change Matrix.GeneralLinearGroup.map (D.iMap i) M * 1 *
      (Matrix.GeneralLinearGroup.map (D.sMap i) M)⁻¹ = 1
    rw [mul_one, mul_inv_eq_one]
    exact Units.ext (h i)
  · intro h i
    have e := congrFun h i
    change Matrix.GeneralLinearGroup.map (D.iMap i) M * 1 *
      (Matrix.GeneralLinearGroup.map (D.sMap i) M)⁻¹ = 1 at e
    rw [mul_one, mul_inv_eq_one] at e
    exact congrArg Units.val e

section LocalScalar

private theorem obstructionScalar_local (w : HeightOneSpectrum (𝓞 H))
    (R : Type u) [CommRing R] [Algebra A R] (e : R) :
    localFamilyDiscMap F H w R (obstructionScalar F H R e) =
      1 + (LocalDisc.ringEquiv F H w R).symm PowerSeries.X *
        (LocalDisc.ringEquiv F H w R).symm
          (PowerSeries.C (LocalCoeffRing.fromParam F H w R e)) := by
  have hx : localFamilyDiscMap F H w R ((GlobalDisc.ringEquiv F H R).symm PowerSeries.X) =
      (LocalDisc.ringEquiv F H w R).symm PowerSeries.X :=
    PowerSeries.map_X (LocalCoeffRing.fromBaseTensor F H w R)
  have he : localFamilyDiscMap F H w R (GlobalDisc.fromParam F H R e) =
      (LocalDisc.ringEquiv F H w R).symm (PowerSeries.C (LocalCoeffRing.fromParam F H w R e)) := by
    change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w R)
      (PowerSeries.C (1 ⊗ₜ[A] e)) = PowerSeries.C (LocalCoeffRing.fromParam F H w R e)
    rw [PowerSeries.map_C, LocalCoeffRing.fromBaseTensor_tmul, map_one, map_one, one_mul]
  simp only [obstructionScalar, map_add, map_one, map_mul, hx, he]

end LocalScalar

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Both integral images over T
are already the identity, before either localization. -/
theorem obstruction_local_identity (x : PlaceIndex F H) :
    let u := obstructionScalar F H T (inr 1)
    let a := localFamilyDiscMap F H x.w T u
    a = 1 ∧ familyLocalFrobenius G (canonicalLocalGround g x.liesOver) T a = 1 := by
  dsimp only
  have he := (obstruction_completions F H x.w).2.2.1 1
  simp only [obstructionScalar_local, he, map_zero, mul_zero, add_zero, map_one, and_self]

section FirstPuncture

-- The two coordinates of a dual number can be assembled independently in an inverse limit.
private def dualMap {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) :
    DualNumber B →+* DualNumber C where
  toFun z := (f z.fst, f z.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    simp only [DualNumber.snd_mul, map_add, map_mul]
    rfl)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)

private theorem dualTuple_limit {B : ℕ → Type*} [∀ n, CommRing (B n)]
    {τ : ∀ n, B (n + 1) →+* B n} {L : Type*} [CommRing L] {π : ∀ n, L →+* B n}
    (h : TauCeti.IsRingTowerLimit τ π) :
    TauCeti.IsRingTowerLimit (fun n => dualMap (τ n)) (fun n => dualMap (π n)) where
  comp_eq n := RingHom.ext fun z => TrivSqZeroExt.ext (h.τ_π n z.fst) (h.τ_π n z.snd)
  existsUnique z hz := by
    obtain ⟨a, ha, ua⟩ := h.existsUnique (fun n => (z n).fst)
      (fun n => congrArg TrivSqZeroExt.fst (hz n))
    obtain ⟨b, hb, ub⟩ := h.existsUnique (fun n => (z n).snd)
      (fun n => congrArg TrivSqZeroExt.snd (hz n))
    exact ⟨(a, b), fun n => TrivSqZeroExt.ext (ha n) (hb n), fun y hy =>
      TrivSqZeroExt.ext (ua _ (fun n => congrArg TrivSqZeroExt.fst (hy n)))
        (ub _ (fun n => congrArg TrivSqZeroExt.snd (hy n)))⟩

private theorem dualMap_apply {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    (x : DualNumber B) : dualMap f x = (f x.fst, f x.snd) := rfl

private def seriesDualMap (B : Type*) [CommRing B] :
    PowerSeries (DualNumber B) →+* DualNumber (PowerSeries B) where
  toFun f := (PowerSeries.map (fstHom B B B).toRingHom f,
    PowerSeries.mk (fun n => (PowerSeries.coeff n f).snd))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    apply PowerSeries.ext
    intro n
    simp only [snd_mk, PowerSeries.coeff_mk, map_zero, snd_zero])
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    apply PowerSeries.ext
    intro n
    simp only [snd_mk, snd_one, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split <;> rfl)
  map_add' f g := TrivSqZeroExt.ext (map_add _ _ _) (by
    change PowerSeries.mk (fun n => (PowerSeries.coeff n (f + g)).snd) =
      PowerSeries.mk (fun n => (PowerSeries.coeff n f).snd) +
        PowerSeries.mk (fun n => (PowerSeries.coeff n g).snd)
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add, snd_add])
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ _ _) (by
    let p := PowerSeries.map (fstHom B B B).toRingHom
    let s (f : PowerSeries (DualNumber B)) := PowerSeries.mk (fun n => (PowerSeries.coeff n f).snd)
    change s (f * g) = p f * s g + s f * p g
    apply PowerSeries.ext
    intro n
    simp only [p, s, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply, snd_sum, DualNumber.snd_mul,
      Finset.sum_add_distrib])

private theorem seriesDualMap_fst (B : Type*) [CommRing B] (f : PowerSeries (DualNumber B)) :
    (seriesDualMap B f).fst = PowerSeries.map (fstHom B B B).toRingHom f := rfl

private theorem seriesDualMap_snd (B : Type*) [CommRing B] (f : PowerSeries (DualNumber B)) :
    (seriesDualMap B f).snd = PowerSeries.mk (fun n => (PowerSeries.coeff n f).snd) := rfl

private theorem seriesDualMap_map_inl {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (p : PowerSeries B) :
    seriesDualMap C (PowerSeries.map ((inlHom C C).comp f) p) = inl (PowerSeries.map f p) := by
  apply TrivSqZeroExt.ext
  · apply PowerSeries.ext
    intro n
    simp only [seriesDualMap_fst, PowerSeries.coeff_map, fst_inl, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, fstHom_apply, RingHom.comp_apply]
    rfl
  · apply PowerSeries.ext
    intro n
    simp only [seriesDualMap_snd, PowerSeries.coeff_mk, PowerSeries.coeff_map,
      RingHom.comp_apply, snd_inl, map_zero]
    rfl

private theorem seriesDualMap_C_eps (B : Type*) [CommRing B] :
    seriesDualMap B (PowerSeries.C DualNumber.eps) = DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · simp only [seriesDualMap_fst, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      fstHom_apply, DualNumber.fst_eps, map_zero]
  · apply PowerSeries.ext
    intro n
    simp only [seriesDualMap_snd, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_one,
      DualNumber.snd_eps]
    split <;> rfl

private def tensorDualHom (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    B ⊗[R] DualNumber R →ₐ[R] DualNumber B :=
  Algebra.TensorProduct.lift (inlAlgHom R B B)
    (DualNumber.lift ⟨(Algebra.ofId R (DualNumber B), (DualNumber.eps : DualNumber B)),
      DualNumber.eps_mul_eps, fun _ => .all _ _⟩) (fun _ _ => .all _ _)

private theorem tensorDualHom_tmul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) (d : DualNumber R) :
    tensorDualHom R B (b ⊗ₜ[R] d) =
      (b * algebraMap R B d.fst, b * algebraMap R B d.snd) := by
  apply TrivSqZeroExt.ext <;>
    simp [tensorDualHom, DualNumber.lift_apply_apply, algebraMap_eq_inl']

private def tensorDualToTensor {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] :
    B ⊗[R] DualNumber R →+* DualNumber (B ⊗[R] R) :=
  (dualMap (Algebra.TensorProduct.rid R R B).symm.toRingHom).comp (tensorDualHom R B).toRingHom

private theorem tensorDualToTensor_tmul {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) (d : DualNumber R) :
    tensorDualToTensor (b ⊗ₜ[R] d) = (b ⊗ₜ[R] d.fst, b ⊗ₜ[R] d.snd) := by
  rw [tensorDualToTensor, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    tensorDualHom_tmul]
  change (dualMap _ : DualNumber B →+* DualNumber (B ⊗[R] R))
    ((b * algebraMap R B d.fst, b * algebraMap R B d.snd) : DualNumber B) = _
  apply TrivSqZeroExt.ext
  all_goals
    change (Algebra.TensorProduct.rid R R B).symm (b * algebraMap R B _) = _
    simp only [Algebra.TensorProduct.rid_symm_apply,
      mul_comm b, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one, fst_mk, snd_mk]

private def localDualHom (w : HeightOneSpectrum (𝓞 H)) :
    LocalCoeffRing F H w (DualNumber (𝓞 F)) →+* DualNumber (LocalCoeffRing F H w (𝓞 F)) :=
  (dualTuple_limit (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F))).liftRingHom
    (fun n => tensorDualToTensor.comp (LocalCoeffRing.π F H w (DualNumber (𝓞 F)) n))
    (fun n => by
      have hc : (dualMap (localCoeffTowerStep F H w (𝓞 F) n)).comp tensorDualToTensor =
          tensorDualToTensor.comp (localCoeffTowerStep F H w (DualNumber (𝓞 F)) n) := by
        apply RingHom.ext
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul b d =>
          simp only [RingHom.comp_apply, localCoeffTowerStep, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            tensorDualToTensor_tmul]
          exact TrivSqZeroExt.ext rfl rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [← RingHom.comp_assoc, hc, RingHom.comp_assoc,
        (LocalCoeffRing.isRingTowerLimit F H w (DualNumber (𝓞 F))).comp_eq n])

private theorem localDualHom_π (w : HeightOneSpectrum (𝓞 H)) (n : ℕ)
    (z : LocalCoeffRing F H w (DualNumber (𝓞 F))) :
    dualMap (LocalCoeffRing.π F H w (𝓞 F) n) (localDualHom w z) =
      tensorDualToTensor (LocalCoeffRing.π F H w (DualNumber (𝓞 F)) n z) :=
  (dualTuple_limit (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F))).π_liftRingHom _ _ n z

private theorem localDualHom_fromInt (w : HeightOneSpectrum (𝓞 H))
    (b : w.adicCompletionIntegers H) :
    localDualHom (F := F) w (LocalCoeffRing.fromInt F H w (DualNumber (𝓞 F)) b) =
      inl (LocalCoeffRing.fromInt F H w (𝓞 F) b) := by
  apply (dualTuple_limit (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F))).ext
  intro n
  rw [localDualHom_π, LocalCoeffRing.π_fromInt, tensorDualToTensor_tmul]
  rw [dualMap_apply, fst_inl, snd_inl, LocalCoeffRing.π_fromInt, map_zero, fst_one, snd_one]
  exact TrivSqZeroExt.ext rfl (by simp)

private theorem localDualHom_eps (w : HeightOneSpectrum (𝓞 H)) :
    localDualHom (F := F) w (LocalCoeffRing.fromParam F H w (DualNumber (𝓞 F)) DualNumber.eps) =
      DualNumber.eps := by
  apply (dualTuple_limit (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F))).ext
  intro n
  rw [localDualHom_π, LocalCoeffRing.π_fromParam, tensorDualToTensor_tmul]
  rw [dualMap_apply]
  apply TrivSqZeroExt.ext
  · change (1 : LocalCoeffQuot H w n) ⊗ₜ[𝓞 F] (0 : 𝓞 F) =
      LocalCoeffRing.π F H w (𝓞 F) n 0
    simp only [TensorProduct.tmul_zero, map_zero]
  · change (1 : LocalCoeffQuot H w n) ⊗ₜ[𝓞 F] (1 : 𝓞 F) =
      LocalCoeffRing.π F H w (𝓞 F) n 1
    rw [map_one]
    rfl

private theorem adicCompletionTower {B : Type*} [CommRing B] (I : Ideal B) :
    TauCeti.IsRingTowerLimit (fun n => Ideal.Quotient.factor (Ideal.pow_le_pow_right
      (Nat.le_succ n) (I := I))) (fun n => (AdicCompletion.evalₐ I n).toRingHom) where
  comp_eq n := by
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I B z
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ n) a
  existsUnique z hz := by
    choose a ha using fun n => Ideal.Quotient.mk_surjective (z n)
    let s : AdicCompletion.AdicCauchySequence I B := ⟨a, fun {m n} hmn => by
      have h := (Ideal.Quotient.eq_factor_of_eq_factor_succ
        (fun _ _ h => Ideal.pow_le_pow_right h) z (fun n => (hz n).symm) hmn).symm
      rw [← ha n, Ideal.Quotient.factor_mk, ← ha m] at h
      change Submodule.Quotient.mk (p := (I ^ m • ⊤ : Ideal B)) (a m) =
        Submodule.Quotient.mk (a n)
      have hi : (I ^ m • ⊤ : Ideal B) = I ^ m := by simp
      rw [hi, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.mk_eq_mk]
      exact h.symm⟩
    refine ⟨AdicCompletion.mk I B s, ?_, fun y hy => AdicCompletion.ext_evalₐ ?_⟩
    · intro n
      exact (AdicCompletion.evalₐ_mk I n s).trans (ha n)
    · intro n
      exact (hy n).trans ((AdicCompletion.evalₐ_mk I n s).trans (ha n)).symm

-- Sending the completion parameter to a scalar lets the ring map descend at each power.
private def adicDualQuot {B C : Type*} [CommRing B] [CommRing C]
    (b : B) (c : C) (f : B →+* DualNumber C) (hf : f b = inl c) (n : ℕ) :
    B ⧸ (Ideal.span {b}) ^ n →+* DualNumber (C ⧸ (Ideal.span {c}) ^ n) :=
  Ideal.Quotient.lift _ ((dualMap (Ideal.Quotient.mk ((Ideal.span {c}) ^ n))).comp f)
    (fun x hx => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      have hc : (Ideal.Quotient.mk ((Ideal.span {c}) ^ n)) (c ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
      have hz : f (b ^ n) = inl (c ^ n) := by rw [map_pow, hf, inl_pow]
      have hzero : dualMap (Ideal.Quotient.mk ((Ideal.span {c}) ^ n)) (inl (c ^ n)) = 0 :=
        TrivSqZeroExt.ext hc (map_zero _)
      simp only [RingHom.comp_apply, map_mul, hz, hzero, zero_mul])

private def adicDualHom {B C : Type*} [CommRing B] [CommRing C]
    (b : B) (c : C) (f : B →+* DualNumber C) (hf : f b = inl c) :
    AdicCompletion (Ideal.span {b}) B →+* DualNumber (AdicCompletion (Ideal.span {c}) C) :=
  let I := Ideal.span {b}
  let J := Ideal.span {c}
  let g := adicDualQuot b c f hf
  (dualTuple_limit (adicCompletionTower J)).liftRingHom
    (fun n => (g n).comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun n => by
      have he : (dualMap (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)))).comp
          (g (n + 1)) = (g n).comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))) := by
        apply RingHom.ext
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, Ideal.Quotient.factor_mk, g, adicDualQuot]
        exact TrivSqZeroExt.ext rfl rfl
      rw [← RingHom.comp_assoc, he, RingHom.comp_assoc, (adicCompletionTower I).comp_eq n])

private theorem adicDualHom_of {B C : Type*} [CommRing B] [CommRing C]
    (b : B) (c : C) (f : B →+* DualNumber C) (hf : f b = inl c) (z : B) :
    adicDualHom b c f hf (AdicCompletion.of _ _ z) =
      dualMap (algebraMap C (AdicCompletion (Ideal.span {c}) C)) (f z) := by
  apply (dualTuple_limit (adicCompletionTower (Ideal.span {c}))).ext
  intro n
  have h : dualMap (AdicCompletion.evalₐ (Ideal.span {c}) n).toRingHom
      (adicDualHom b c f hf (AdicCompletion.of _ _ z)) =
        adicDualQuot b c f hf n (AdicCompletion.evalₐ (Ideal.span {b}) n (AdicCompletion.of _ _ z)) :=
    (dualTuple_limit (adicCompletionTower (Ideal.span {c}))).π_liftRingHom _ _ n _
  rw [h, AdicCompletion.evalₐ_of, adicDualQuot, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  apply TrivSqZeroExt.ext <;> exact (AdicCompletion.evalₐ_of _ n _).symm

private theorem puncturedDualDetector (x : PlaceIndex F H) :
    ∃ f : PuncturedDivisionDisc G x.v x.w (DualNumber A) 1 →+*
        DualNumber (PuncturedDivisionDisc G x.v x.w A 1),
      (∀ p : PowerSeries (x.w.adicCompletionIntegers H),
        f (toPuncturedDisc G x.v x.w (DualNumber A) 1
          (LocalDisc.fromBase F H x.w (DualNumber A) p)) =
          inl (toPuncturedDisc G x.v x.w A 1 (LocalDisc.fromBase F H x.w A p))) ∧
      f (toPuncturedDisc G x.v x.w (DualNumber A) 1 (PowerSeries.C
        (LocalCoeffRing.fromParam F H x.w (DualNumber A) DualNumber.eps))) = DualNumber.eps := by
  let R := DualNumber A
  let w := x.w
  let v := x.v
  let C := LocalCoeffRing F H w A
  let k := (dualMap (LocalDisc.ringEquiv F H w A).symm.toRingHom).comp
    ((seriesDualMap C).comp ((PowerSeries.map (localDualHom (F := F) w)).comp
      (LocalDisc.ringEquiv F H w R).toRingHom))
  have hk (p : PowerSeries (w.adicCompletionIntegers H)) :
      k (LocalDisc.fromBase F H w R p) = inl (LocalDisc.fromBase F H w A p) := by
    have hcomp : (localDualHom (F := F) w).comp (LocalCoeffRing.fromInt F H w R) =
        (inlHom C C).comp (LocalCoeffRing.fromInt F H w A) :=
      RingHom.ext (localDualHom_fromInt w)
    change dualMap (LocalDisc.ringEquiv F H w A).symm.toRingHom
      (seriesDualMap C (PowerSeries.map (localDualHom (F := F) w)
        (PowerSeries.map (LocalCoeffRing.fromInt F H w R) p))) = _
    have he := RingHom.congr_fun
      (PowerSeries.map_comp (LocalCoeffRing.fromInt F H w R) (localDualHom (F := F) w)).symm p
    rw [RingHom.comp_apply] at he
    rw [he, hcomp, seriesDualMap_map_inl]
    exact TrivSqZeroExt.ext rfl (map_zero (LocalDisc.ringEquiv F H w A).symm)
  have hkε : k (PowerSeries.C (LocalCoeffRing.fromParam F H w R DualNumber.eps)) =
      DualNumber.eps := by
    change dualMap (LocalDisc.ringEquiv F H w A).symm.toRingHom
      (seriesDualMap C (PowerSeries.map (localDualHom (F := F) w)
        (PowerSeries.C (LocalCoeffRing.fromParam F H w R DualNumber.eps)))) = _
    rw [PowerSeries.map_C, localDualHom_eps, seriesDualMap_C_eps]
    exact TrivSqZeroExt.ext (map_zero _) (map_one _)
  let i := algebraMap (LocalDisc F H w A) (LocalDiscInv F H v w A)
  let k' := (dualMap i).comp k
  have hπ : k' (localDiscUniformizer F H v w R) = inl (i (localDiscUniformizer F H v w A)) := by
    rw [RingHom.comp_apply, localDiscUniformizer, hk, ← localDiscUniformizer, dualMap_apply]
    exact TrivSqZeroExt.ext rfl (map_zero i)
  let fInv : LocalDiscInv F H v w R →+* DualNumber (LocalDiscInv F H v w A) :=
    IsLocalization.Away.lift _ (g := k') (hπ.symm ▸ (isUnit_inl_iff.mpr
      (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v w A)
        (localDiscUniformizer F H v w A))))
  have hInv (y : LocalDisc F H w R) :
      fInv (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) y) = dualMap i (k y) :=
    IsLocalization.Away.lift_eq _ _ y
  have ht : fInv (divisionFactorInv G v w R 1) = inl (divisionFactorInv G v w A 1) := by
    rw [divisionFactorInv, hInv, familyDivisionFactor, hk, dualMap_apply]
    exact TrivSqZeroExt.ext rfl (map_zero i)
  let fDiv : DivisionDisc G v w R 1 →+* DualNumber (DivisionDisc G v w A 1) :=
    adicDualHom _ _ fInv ht
  have hDiv (y : LocalDisc F H w R) :
      fDiv (toDivisionDisc G v w R 1 y) = dualMap (toDivisionDisc G v w A 1) (k y) := by
    rw [toDivisionDisc, RingHom.comp_apply]
    change adicDualHom _ _ fInv ht (AdicCompletion.of _ _
      (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) y)) = _
    rw [adicDualHom_of, hInv]
    rfl
  let j := algebraMap (DivisionDisc G v w A 1) (PuncturedDivisionDisc G v w A 1)
  let f' := (dualMap j).comp fDiv
  have hd : f' (divisionFactorDisc G v w R 1) = inl (j (divisionFactorDisc G v w A 1)) := by
    change dualMap j (fDiv (toDivisionDisc G v w R 1 (familyDivisionFactor G v w R 1))) = _
    rw [hDiv, familyDivisionFactor, hk]
    apply TrivSqZeroExt.ext
    · rfl
    · change j (toDivisionDisc G v w A 1 0) = 0
      rw [map_zero, map_zero]
  let f : PuncturedDivisionDisc G v w R 1 →+* DualNumber (PuncturedDivisionDisc G v w A 1) :=
    IsLocalization.Away.lift _ (g := f') (hd.symm ▸ isUnit_inl_iff.mpr
      (IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w A 1)))
  have hP (y : LocalDisc F H w R) :
      f (toPuncturedDisc G v w R 1 y) = dualMap (toPuncturedDisc G v w A 1) (k y) := by
    rw [toPuncturedDisc, RingHom.comp_apply, show f (_ : PuncturedDivisionDisc G v w R 1) =
      f' (toDivisionDisc G v w R 1 y) from IsLocalization.Away.lift_eq _ _ _, RingHom.comp_apply, hDiv]
    rfl
  refine ⟨f, fun p => ?_, ?_⟩
  · rw [hP, hk]
    exact TrivSqZeroExt.ext rfl (map_zero (toPuncturedDisc G v w A 1))
  · change f (toPuncturedDisc G v w R 1 ((LocalDisc.ringEquiv F H w R).symm
      (PowerSeries.C (LocalCoeffRing.fromParam F H w R DualNumber.eps)))) = _
    exact (hP _).trans (by
      rw [show k ((LocalDisc.ringEquiv F H w R).symm
        (PowerSeries.C (LocalCoeffRing.fromParam F H w R DualNumber.eps))) = _ from hkε]
      exact TrivSqZeroExt.ext (map_zero _) (map_one _))

private theorem baseFirstPuncture_nonzero (x : PlaceIndex F H) :
    let t := G.localDivisionFactor x.v x.w 1
    let p := PowerSeries.X * (1 - t)
    toPuncturedDisc G x.v x.w A 1 (LocalDisc.fromBase F H x.w A p) ≠ 0 := by
  let s := canonicalLocalGround g x.liesOver
  let t := G.localDivisionFactor x.v x.w 1
  have hs := G.localDivisionFactor_one_constantCoeff_span s (canonicalLocalUniformizer x.v)
    (canonicalLocalUniformizer_irreducible x.v)
  rw [localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible x.v)] at hs
  have h₀ : t.constantCoeff ≠ 0 := by
    intro h
    change Ideal.span {t.constantCoeff} = _ at hs
    rw [h, Ideal.span_singleton_zero] at hs
    exact (IsDiscreteValuationRing.not_a_field (x.w.adicCompletionIntegers H)) hs.symm
  have h₁ : t.constantCoeff ≠ 1 := by
    intro h
    change Ideal.span {t.constantCoeff} = _ at hs
    rw [h, Ideal.span_singleton_one] at hs
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hs.symm
  have ht : t ≠ 0 := fun h => h₀ (h ▸ map_zero PowerSeries.constantCoeff)
  let e : PowerSeries (x.w.adicCompletionIntegers H) ≃+* LocalDisc F H x.w A :=
    RingEquiv.ofBijective (LocalDisc.fromBase F H x.w A)
      ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H x.w).injective,
       PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H x.w).surjective⟩
  let : IsDomain (LocalDisc F H x.w A) := e.symm.injective.isDomain e.symm
  have ht' : familyDivisionFactor G x.v x.w A 1 ≠ 0 :=
    fun hz => ht (e.injective (hz.trans (map_zero e).symm))
  have ha : Function.Injective (algebraMap (LocalDisc F H x.w A) (AdicLocalRing G x.v x.w A)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ht')
  have hf : Function.Injective (toPuncturedDisc G x.v x.w A 1) := by
    rw [← adicToPuncturedDisc_comp_algebraMap G A x.liesOver 0]
    exact (adicToPuncturedDisc_injective_base G x.liesOver).comp ha
  dsimp only
  intro hz
  have h' : PowerSeries.X * (1 - t) = 0 := e.injective
    ((hf (hz.trans (map_zero (toPuncturedDisc G x.v x.w A 1)).symm)).trans (map_zero e).symm)
  exact (mul_ne_zero PowerSeries.X_ne_zero (sub_ne_zero.mpr (fun ht =>
    h₁ ((congrArg PowerSeries.constantCoeff ht).symm.trans (map_one _))))) h'

private theorem firstPunctureScalar_nonzero (x : PlaceIndex F H) :
    let R := DualNumber A
    let ε := LocalCoeffRing.fromParam F H x.w R DualNumber.eps
    let h := (LocalDisc.ringEquiv F H x.w R).symm PowerSeries.X
    toPuncturedDisc G x.v x.w R 1 ((LocalDisc.ringEquiv F H x.w R).symm
      (PowerSeries.C ε) * (h - familyLocalFrobenius G (canonicalLocalGround g x.liesOver) R h)) ≠ 0 := by
  obtain ⟨f, hf, hε⟩ := puncturedDualDetector G x
  let R := DualNumber A
  let t := G.localDivisionFactor x.v x.w 1
  let s := canonicalLocalGround g x.liesOver
  let h := (LocalDisc.ringEquiv F H x.w R).symm PowerSeries.X
  have hx : LocalDisc.fromBase F H x.w R PowerSeries.X = h :=
    PowerSeries.map_X _
  have hφ : familyLocalFrobenius G s R h =
      h * LocalDisc.fromBase F H x.w R t := by
    have hzero : G.localDivisionFactor x.v x.w 0 = PowerSeries.X := by
      rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
    have h' := familyLocalFrobenius_divisionFactor_zero G s R
    have ha : familyDivisionFactor G x.v x.w R 0 = h :=
      (congrArg (LocalDisc.fromBase F H x.w R) hzero).trans hx
    rw [ha] at h'
    exact h'
  have hdiff : h - familyLocalFrobenius G s R h =
      LocalDisc.fromBase F H x.w R (PowerSeries.X * (1 - t)) := by
    rw [hφ, map_mul, map_sub, map_one, hx, mul_sub, mul_one]
  dsimp only
  intro hz
  change (toPuncturedDisc G x.v x.w R 1) ((LocalDisc.ringEquiv F H x.w R).symm
    (PowerSeries.C (LocalCoeffRing.fromParam F H x.w R DualNumber.eps)) *
      (h - familyLocalFrobenius G s R h)) = 0 at hz
  have h0 := congrArg f hz
  have hc : f (toPuncturedDisc G x.v x.w R 1 ((LocalDisc.ringEquiv F H x.w R).symm
      (PowerSeries.C (LocalCoeffRing.fromParam F H x.w R DualNumber.eps)))) = DualNumber.eps := hε
  rw [map_zero, hdiff, map_mul, map_mul, hf, hc] at h0
  apply baseFirstPuncture_nonzero G x
  have he := congrArg TrivSqZeroExt.snd h0
  simpa only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, fst_inl, snd_inl,
    zero_mul, one_mul, zero_add, snd_zero] using he


end FirstPuncture

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. On the first puncture
the two legs differ by the nonzero scalar ε(h−Φ_v(h)). -/
theorem obstruction_first_disc (x : PlaceIndex F H) :
    let R := DualNumber A
    let u := obstructionScalar F H R DualNumber.eps
    let y : PunctureIndex F H := ⟨x.v, x.w, x.liesOver, 0⟩
    let d := (shtukaDiagram G R).iMap y u - (shtukaDiagram G R).sMap y u
    let ε := LocalCoeffRing.fromParam F H x.w R DualNumber.eps
    let h := (LocalDisc.ringEquiv F H x.w R).symm PowerSeries.X
    d = toPuncturedDisc G x.v x.w R 1 ((LocalDisc.ringEquiv F H x.w R).symm
      (PowerSeries.C ε) * (h - familyLocalFrobenius G (canonicalLocalGround g x.liesOver) R h)) ∧
      d ≠ 0 := by
  dsimp only
  let R := DualNumber A
  let y : PunctureIndex F H := ⟨x.v, x.w, x.liesOver, 0⟩
  let s := canonicalLocalGround g x.liesOver
  let a := obstructionScalar F H R DualNumber.eps
  let φ := familyLocalFrobenius G s R
  let ρ := toPuncturedDisc G x.v x.w R 1
  let h := (LocalDisc.ringEquiv F H x.w R).symm PowerSeries.X
  let e := (LocalDisc.ringEquiv F H x.w R).symm
    (PowerSeries.C (LocalCoeffRing.fromParam F H x.w R DualNumber.eps))
  have hd : (shtukaDiagram G R).iMap y a - (shtukaDiagram G R).sMap y a =
      ρ (e * (h - φ h)) := by
    rw [shtukaDiagram_sMap_eq_legMap]
    change ρ (localFamilyDiscMap F H x.w R a) - ρ (φ (localFamilyDiscMap F H x.w R a)) = _
    rw [← map_sub, show localFamilyDiscMap F H x.w R a = 1 + h * e from
      obstructionScalar_local x.w R DualNumber.eps]
    congr 1
    have he : φ e = e := familyLocalFrobenius_fromParam G s R DualNumber.eps
    rw [map_add, map_one, map_mul, he]
    ring
  exact ⟨hd, hd.symm ▸ firstPunctureScalar_nonzero G x⟩

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Necessary fullness on
automorphisms of the trivial object in this infinitesimal pushout (Stacks, Tag 07WN).
The T and A matrices are compared over C and must lift simultaneously. -/
@[expose] def infinitesimalFull (r : ℕ)
    (P : ∀ R : Type u, [CommRing R] → [Algebra A R] → GL (Fin r) (GlobalDisc F H R) → Prop) :
    Prop :=
  ∀ (M : GL (Fin r) (GlobalDisc F H T)) (B : GL (Fin r) (GlobalDisc F H A)),
    P T M → P A B →
    M.val.map (GlobalDisc.baseChange F H (obstructionQuot F)) =
      B.val.map (GlobalDisc.baseChange F H (Algebra.ofId A C₀)) →
    ∃ D : GL (Fin r) (GlobalDisc F H (DualNumber A)), P (DualNumber A) D ∧
      D.val.map (GlobalDisc.baseChange F H (obstructionIncl F)) = M.val ∧
      D.val.map (GlobalDisc.baseChange F H (dualNumberProj F A)) = B.val

section TrivialIntegralComparison

private theorem obstruction_trivial_identifies (R : Type u) [CommRing R] [Algebra A R]
    (r : ℕ) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IdentifiesLattices (trivialShtuka G R r) v w hw j := by
  let s := canonicalLocalGround g hw
  let f := globalToDivisionDisc G v w R j
  let f' := globalToDivisionDisc G v w R (j + 1)
  let k := algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))
  let d := divisionDiscFrob G R s j
  let p := globalToPuncturedDisc G v w R (j + 1)
  let M := Fin r → GlobalDisc F H R
  let e := ((PullbackModule.compEquiv f d M).trans (PullbackModule.piEquiv (d.comp f) r)).trans
    (PullbackModule.piEquiv f' r).symm
  have h (a : PuncturedDivisionDisc G v w R (j + 1)) (z : PullbackModule f' M) (i : Fin r) :
      PullbackModule.piEquiv p r
        (divisionToPuncturedEquiv G v w R (j + 1) M (PullbackModule.tmul k a z)) i =
        a * k (PullbackModule.piEquiv f' r z i) := by
    induction z using PullbackModule.inductionOn with
    | tmul b m =>
      rw [divisionToPuncturedEquiv_tmul, PullbackModule.piEquiv_tmul, PullbackModule.piEquiv_tmul]
      dsimp only
      rw [map_mul, mul_assoc]
      rfl
    | add y z hy hz =>
      simp only [PullbackModule.tmul_add, map_add, Pi.add_apply, mul_add, hy, hz]
  have hlift : (divisionToPuncturedEquiv G v w R (j + 1) M).toLinearMap.comp
      ((PullbackModule.map k e.toLinearMap).comp
        (frobDivisionToPuncturedEquiv G s R j M).symm.toLinearMap) =
      (trivialRankEdge G R s r j).toLinearMap := by
    apply PullbackModule.semilinear_ext
      (g := RingHom.id (PuncturedDivisionDisc G v w R (j + 1)))
    intro z
    induction z using PullbackModule.inductionOn with
    | add y z hy hz => simp only [PullbackModule.tmul_add, map_add, hy, hz]
    | tmul q m =>
      apply (PullbackModule.piEquiv p r).injective
      funext i
      dsimp only [s, k, p] at h ⊢
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        frobDivisionToPuncturedEquiv_symm_tmul, PullbackModule.map_tmul, h, e,
        trivialRankEdge, LinearEquiv.trans_apply]
      dsimp only [f, f', d, s]
      simp only [LinearEquiv.apply_symm_apply, PullbackModule.compEquiv_tmul,
        PullbackModule.piEquiv_tmul, RingHom.comp_apply, map_one, mul_one, one_mul]
      rw [PullbackModule.piEquiv_tmul]
      simp only [one_mul, RingHom.comp_apply]
      have hm := RingHom.congr_fun
        (frobDivisionToPunctured_ringHom_eq G (canonicalLocalGround g hw) R j) (m i)
      simpa only [RingHom.comp_apply] using
        congrArg ((puncturedDiscFrob G R (canonicalLocalGround g hw) j q) * ·) hm
  rw [identifiesLattices_iff]
  exact ⟨e, hlift⟩

private theorem obstructionScalar_ne_one :
    obstructionScalar F H T (inr 1) ≠ 1 := by
  intro h
  have he := congrArg (fun p => PowerSeries.coeff 1 (GlobalDisc.ringEquiv F H T p)) h
  have hinj : Function.Injective (TensorProduct.mk A (𝓞 H) T 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective T
  have hz : (1 : 𝓞 H) ⊗ₜ[A] (inr (1 : F) : T) = 0 := by
    change PowerSeries.coeff 1 (1 + PowerSeries.X *
      PowerSeries.C ((1 : 𝓞 H) ⊗ₜ[A] (inr (1 : F) : T))) = PowerSeries.coeff 1 1 at he
    simpa only [map_add, PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero, PowerSeries.coeff_one_mul,
      PowerSeries.coeff_one_X, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, zero_add, one_mul] using he
  have heps : (inr (1 : F) : T) = 0 :=
    hinj (hz.trans (map_zero (TensorProduct.mk A (𝓞 H) T 1)).symm)
  exact one_ne_zero (congrArg (fun t : T => t.snd) heps)

end TrivialIntegralComparison

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Joint witness with
positive rank, integral edges and a nonidentity compatible automorphism on T. -/
theorem obstruction_witness (r : ℕ) (hr : 0 < r) :
    Nonempty (PlaceIndex F H) ∧
    Nonempty (ShtukaWithLocalConditions G r T (fun x => LocalCondition.zeroOrder G x r)) ∧
    ∃ M : GL (Fin r) (GlobalDisc F H T),
      M.val = Matrix.scalar (Fin r) (obstructionScalar F H T (inr 1)) ∧ M ≠ 1 ∧
      trivialChartAut (shtukaDiagram G T) M ∧ trivialChartAut (adicShtukaDiagram G T) M ∧
      M.val.map (GlobalDisc.baseChange F H (obstructionQuot F)) = 1 := by
  obtain ⟨p, hp₀, hp⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField H)
  let w : HeightOneSpectrum (𝓞 H) := ⟨p, hp.isPrime, hp₀⟩
  let v := w.under A
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let X := trivialShtuka G T r
  have hX : Nonempty (ShtukaWithLocalConditions G r T (fun x => LocalCondition.zeroOrder G x r)) := by
    let L : PiGroupoid (fun x => LocalLattice G x r T) := (shtukaToLocalLattice G T r).obj X
    let Z : ∀ x, LocalLattice G x r T → Prop := fun x => (LocalCondition.zeroOrder G x r).mem T
    let Y : PiGroupoid (fun x => FullSubgroupoid (Z x)) := ⟨fun x => ⟨L.eval x,
      (LocalCondition.zeroOrder_shtuka_iff G x r T X).mpr
        (obstruction_trivial_identifies G T r x.liesOver x.level)⟩⟩
    exact ⟨@TwoFiberProduct.mk _ _ _ (instGroupoidShtuka G T r)
      (@instGroupoidPiGroupoid _ _ (fun x =>
        @instGroupoidFullSubgroupoid _ (instGroupoidLocalLattice G x r T) (Z x)))
      (@instGroupoidPiGroupoid _ _ (fun x => instGroupoidLocalLattice G x r T))
      (shtukaToLocalLattice G T r)
      (@piFullSubgroupoidIncl _ _ (fun x => instGroupoidLocalLattice G x r T) Z) X Y (𝟙 L)⟩
  let u := obstructionScalar F H T (inr 1)
  obtain ⟨M, hM⟩ := (obstruction_unique_matrix F H r).1
  refine ⟨⟨⟨v, w, hw⟩⟩, hX, M, hM, ?_, ?_, ?_, hM ▸ (obstruction_unique_matrix F H r).2.1⟩
  · intro h
    have he : Matrix.scalar (Fin r) u = 1 := hM.symm.trans (congrArg Units.val h)
    have he' := congrArg (fun D : Matrix (Fin r) (Fin r) (GlobalDisc F H T) =>
      D ⟨0, hr⟩ ⟨0, hr⟩) he
    exact obstructionScalar_ne_one (F := F) (H := H) (by
      simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using he')
  · intro x
    have h := obstruction_local_identity G ⟨x.v, x.w, x.liesOver⟩
    rw [hM, obstruction_map_scalar, obstruction_map_scalar, shtukaDiagram_sMap_eq_legMap]
    congr 1
    change toPuncturedDisc G x.v x.w T (x.level + 1) (localFamilyDiscMap F H x.w T u) =
      toPuncturedDisc G x.v x.w T (x.level + 1)
        (familyLocalFrobenius G (canonicalLocalGround g x.liesOver) T
          (localFamilyDiscMap F H x.w T u))
    exact congrArg (toPuncturedDisc G x.v x.w T (x.level + 1)) (h.1.trans h.2.symm)
  · intro x
    have h := obstruction_local_identity G x
    rw [hM, obstruction_map_scalar, obstruction_map_scalar]
    congr 1
    change algebraMap (LocalDisc F H x.w T) (AdicLocalRing G x.v x.w T)
        (localFamilyDiscMap F H x.w T u) =
      algebraMap (LocalDisc F H x.w T) (AdicLocalRing G x.v x.w T)
        (familyLocalFrobenius G (canonicalLocalGround g x.liesOver) T
          (localFamilyDiscMap F H x.w T u))
    exact congrArg (algebraMap (LocalDisc F H x.w T) (AdicLocalRing G x.v x.w T))
      (h.1.trans h.2.symm)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. A diagonal entry of the
only candidate lift contradicts compatibility on the first puncture. -/
theorem obstruction_no_lift {r : ℕ} (hr : 0 < r) (x : PlaceIndex F H)
    (D : GL (Fin r) (GlobalDisc F H (DualNumber A)))
    (h : D.val = Matrix.scalar (Fin r) (obstructionScalar F H (DualNumber A) DualNumber.eps)) :
    ¬ trivialChartAut (shtukaDiagram G (DualNumber A)) D := by
  intro hD
  let i : Fin r := ⟨0, hr⟩
  have e := congrArg (fun M => M i i) (hD ⟨x.v, x.w, x.liesOver, 0⟩)
  rw [h] at e
  simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at e
  exact (obstruction_first_disc G x).2 (sub_eq_zero.mpr e)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Adic compatibility
implies compatibility on every puncture of the same place. -/
theorem trivialChartAut_restrict (R : Type u) [CommRing R] [Algebra A R]
    {r : ℕ} (D : GL (Fin r) (GlobalDisc F H R)) (h : trivialChartAut (adicShtukaDiagram G R) D) :
    trivialChartAut (shtukaDiagram G R) D := by
  intro x
  let s := canonicalLocalGround g x.liesOver
  ext i j
  have e := congrArg (fun M => M i j) (h ⟨x.v, x.w, x.liesOver⟩)
  exact (RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_zero G R s x.level)
    (D.val i j)).symm.trans ((congrArg (adicToPuncturedDisc G R s.liesOver x.level) e).trans
      (RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_one G R s x.level) (D.val i j)).symm)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Failure of the necessary
algebraicity test for the unrestricted functor and every full local condition
containing the identity, in particular order zero. -/
theorem punctured_not_infinitesimalFull (r : ℕ) (hr : 0 < r) :
    ¬ infinitesimalFull (F := F) (H := H) r
      (fun R _ _ M => trivialChartAut (shtukaDiagram G R) M) := by
  intro full
  obtain ⟨⟨x⟩, _, M, hM, _, hp, ha, he⟩ := obstruction_witness G r hr
  have hone : trivialChartAut (shtukaDiagram G A) (1 : GL (Fin r) (GlobalDisc F H A)) :=
    fun i => (Matrix.map_one _ (map_zero _) (map_one _)).trans
      (Matrix.map_one _ (map_zero _) (map_one _)).symm
  obtain ⟨D, hD, hT, hA⟩ := full M 1 hp hone
    (he.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h := ((obstruction_unique_matrix F H r).2.2 D.val).mp ⟨hT.trans hM, hA⟩
  exact obstruction_no_lift G hr x D h hD

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. The same failure for
the adic variant, including the full integral subproblem. -/
theorem adic_not_infinitesimalFull (r : ℕ) (hr : 0 < r) :
    ¬ infinitesimalFull (F := F) (H := H) r
      (fun R _ _ M => trivialChartAut (adicShtukaDiagram G R) M) := by
  intro full
  obtain ⟨⟨x⟩, _, M, hM, _, hp, ha, he⟩ := obstruction_witness G r hr
  have hone : trivialChartAut (adicShtukaDiagram G A) (1 : GL (Fin r) (GlobalDisc F H A)) :=
    fun i => (Matrix.map_one _ (map_zero _) (map_one _)).trans
      (Matrix.map_one _ (map_zero _) (map_one _)).symm
  obtain ⟨D, hD, hT, hA⟩ := full M 1 ha hone
    (he.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h := ((obstruction_unique_matrix F H r).2.2 D.val).mp ⟨hT.trans hM, hA⟩
  exact obstruction_no_lift G hr x D h (trivialChartAut_restrict G _ D hD)

/-- Paper: Complete Proposition IV.2.4.3.1, p. 420. Rank zero tests the
strict positivity hypothesis. The unique matrix always lifts. -/
theorem infinitesimalFull_zero :
    infinitesimalFull (F := F) (H := H) 0
      (fun R _ _ M => trivialChartAut (shtukaDiagram G R) M) := by
  intro M B _ _ _
  refine ⟨1, ?_, ?_, ?_⟩
  · intro x
    ext i
    exact Fin.elim0 i
  · ext i
    exact Fin.elim0 i
  · ext i
    exact Fin.elim0 i

/-- Paper: Complete IV.2.4.3, p. 420. A uniformizer is a unit of the first
integral division disc (hence of order zero) but a nonunit after inverting t. -/
theorem strata_uniformizer (x : PlaceIndex F H) :
    let π := localDiscUniformizer F H x.v x.w A
    IsUnit (toDivisionDisc G x.v x.w A 1 π) ∧
      ¬ IsUnit (algebraMap (LocalDisc F H x.w A) (AdicLocalRing G x.v x.w A) π) := by
  dsimp only
  constructor
  · exact (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H x.v x.w A)
      (localDiscUniformizer F H x.v x.w A)).map
        (algebraMap (LocalDiscInv F H x.v x.w A) (DivisionDisc G x.v x.w A 1))
  · let s := canonicalLocalGround g x.liesOver
    let a := s.intMap (canonicalLocalUniformizer x.v)
    let I := Ideal.span {a}
    have hϖ := canonicalLocalUniformizer_irreducible x.v
    have hI : I.IsMaximal := by
      dsimp only [I, a]
      rw [localUniformizer_span_eq_maximalIdeal s _ hϖ]
      infer_instance
    let : I.IsPrime := hI.isPrime
    let e : PowerSeries (x.w.adicCompletionIntegers H) ≃+* LocalDisc F H x.w A :=
      RingEquiv.ofBijective (LocalDisc.fromBase F H x.w A)
      ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H x.w).injective,
       PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H x.w).surjective⟩
    have hπ : e (PowerSeries.C a) = localDiscUniformizer F H x.v x.w A := by
      dsimp only [a]
      rw [canonicalLocalUniformizer_eq, s.intMap_extends]
      rfl
    have ht : e (G.localDivisionFactor x.v x.w 1) = familyDivisionFactor G x.v x.w A 1 := rfl
    intro hu
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
      (S := AdicLocalRing G x.v x.w A) (familyDivisionFactor G x.v x.w A 1)).mp hu
    have hd : PowerSeries.C a ∣ G.localDivisionFactor x.v x.w 1 ^ n :=
      (map_dvd_iff e).mp (by simpa only [map_pow, hπ, ht] using hn)
    let f := PowerSeries.map (Ideal.Quotient.mk I)
    have hzero : f (PowerSeries.C a) = 0 := by
      dsimp only [f]
      rw [PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a),
        map_zero]
    have hred : f (G.localDivisionFactor x.v x.w 1) ≠ 0 := by
      rw [show f (G.localDivisionFactor x.v x.w 1) = _ from
        G.localDivisionFactor_mod_uniformizer s _ hϖ 0]
      exact pow_ne_zero _ PowerSeries.X_ne_zero
    have hk := map_dvd f hd
    rw [hzero, map_pow, zero_dvd_iff] at hk
    exact (pow_ne_zero n hred) hk

section NilpotentUniformizer

private theorem obstruction_uniformizer_param (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type u) [CommRing R] [Algebra A R] :
    localDiscUniformizer F H v w R =
      ((LocalDisc.ringEquiv F H w R).symm.toRingHom.comp
        (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w R)))
          (algebraMap A R (canonicalGlobalUniformizer v)) := by
  let a := canonicalGlobalUniformizer v
  have h : LocalCoeffRing.fromInt F H w R
      (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap A (𝓞 H) a)) =
      LocalCoeffRing.fromParam F H w R (algebraMap A R a) := by
    apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
    intro m
    rw [LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromParam]
    change (algebraMap A (LocalCoeffQuot H w m) a) ⊗ₜ[A] (1 : R) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact TensorProduct.smul_tmul a 1 1
  change PowerSeries.map (LocalCoeffRing.fromInt F H w R)
    (PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap A (𝓞 H) a))) =
    PowerSeries.C (LocalCoeffRing.fromParam F H w R (algebraMap A R a))
  rw [PowerSeries.map_C, h]

private theorem obstruction_subsingleton_of_unit_nilpotent {B : Type u} [CommRing B] {b : B}
    (hu : IsUnit b) (hn : IsNilpotent b) : Subsingleton B := by
  by_contra h
  let : Nontrivial B := not_subsingleton_iff_nontrivial.mp h
  exact hn.not_isUnit hu

end NilpotentUniformizer

/-- Paper: Complete IV.2.4.5, p. 423. Inverting the uniformizer removes the
closed fibre, including for nilpotent tests. Both disc conventions give zero
after puncturing. -/
theorem punctures_vanish_on_nilpotents (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type u) [CommRing R] [Algebra A R]
    (nil : IsNilpotent (algebraMap A R (canonicalGlobalUniformizer v))) (j : ℕ) :
    Subsingleton (PuncturedDivisionDisc G v w R j) ∧
      Subsingleton (FixedPuncturedDisc G v w R j) := by
  let a := canonicalGlobalUniformizer v
  let π := localDiscUniformizer F H v w R
  have hπ : IsNilpotent π := by
    dsimp only [π]
    rw [obstruction_uniformizer_param]
    exact nil.map _
  have hu : IsUnit (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) π) :=
    IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v w R) π
  have hzero := obstruction_subsingleton_of_unit_nilpotent hu
    (hπ.map (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)))
  constructor
  · let f := (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)).comp
      (algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j))
    exact subsingleton_of_zero_eq_one ((map_zero f).symm.trans
      ((congrArg f (hzero.elim 0 1)).trans (map_one f)))
  · let b := toDivisionDisc G v w A j (localDiscUniformizer F H v w A)
    have hb : IsUnit b :=
      (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v w A)
        (localDiscUniformizer F H v w A)).map
          (algebraMap (LocalDiscInv F H v w A) (DivisionDisc G v w A j))
    have he : FixedDivisionDisc.fromBase G v w R j b =
        FixedDivisionDisc.fromParam G v w R j (algebraMap A R a) := by
      apply (FixedDivisionDisc.isRingTowerLimit G v w R j).ext
      intro m
      rw [FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromParam]
      have hq : FixedDivisionQuot.mk G v w j m b = algebraMap A (FixedDivisionQuot G v w j m) a := by
        dsimp only [b]
        rw [obstruction_uniformizer_param v w A]
        change FixedDivisionQuot.mk G v w j m
          (toDivisionDisc G v w A j (PowerSeries.C
            (LocalCoeffRing.fromParam F H w A (algebraMap A A a)))) =
          FixedDivisionQuot.mk G v w j m (toDivisionDisc G v w A j
            (algebraMap A (PowerSeries (LocalCoeffRing F H w A)) a))
        rw [PowerSeries.algebraMap_apply]
        rfl
      rw [hq]
      simp only [Algebra.algebraMap_eq_smul_one]
      exact TensorProduct.smul_tmul a 1 1
    let k := algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j)
    exact obstruction_subsingleton_of_unit_nilpotent
      ((he ▸ hb.map (FixedDivisionDisc.fromBase G v w R j)).map k)
      ((nil.map (FixedDivisionDisc.fromParam G v w R j)).map k)

end Square
end Masullo.PartIV.Shtukas
