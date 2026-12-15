module

public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks
public import Mathlib.Algebra.Homology.TotalComplex
import Masullo.PartI.Chapter1.DoubleComplex.NormalizedComplex_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §6.1. Normalization in the simplex direction and the signed total complex. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory SimplexCategory
open scoped Simplicial
local notation "S" => Polynomial ℤ

variable (A : SimplexCategory ⥤ CommAlgCat.{0} S)

/-- Paper: Complete §I.1.7.1. The normalized coefficients in degree zero are all
coefficients. In positive degree they are the intersection of the codegeneracy kernels. -/
@[expose] def normalizedCoeff : (a : ℕ) → Submodule S (A.obj ⦋a⦌)
  | 0 => ⊤
  | a + 1 => ⨅ i : Fin (a + 1), LinearMap.ker (A.map (σ i)).hom.toLinearMap

/-- Paper: Complete §I.1.7.1. A positive-degree coefficient is normalized exactly
when folding each adjacent pair of blocks kills it. -/
theorem mem_normalizedCoeff (a : ℕ) (z : A.obj ⦋a+1⦌) :
    z ∈ normalizedCoeff A (a+1) ↔ ∀ i : Fin (a+1), A.map (σ i) z = 0 := by
  simp only [normalizedCoeff, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- Paper: Complete §I.1.7.1. The horizontal differential before normalization
has a+2 summands and starts with positive sign. -/
@[expose] def cofaceSum (a : ℕ) : A.obj ⦋a⦌ →ₗ[S] A.obj ⦋a+1⦌ :=
  ∑ i : Fin (a+2), ((-1 : ℤ) ^ i.val) • (A.map (δ i)).hom.toLinearMap

section

private theorem map_comp_apply {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) (v : A.obj x) :
    A.map (f ≫ g) v = A.map g (A.map f v) := by
  rw [A.map_comp]
  rfl

end

/-- Paper: Complete §I.1.7.1. The coface sum preserves normalization. -/
theorem cofaceSum_mem (a : ℕ) (z : normalizedCoeff A a) :
    cofaceSum A a z ∈ normalizedCoeff A (a+1) := by
  rw [mem_normalizedCoeff]
  intro j
  have hexpand : A.map (σ j) (cofaceSum A a z) =
      ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • A.map (δ i ≫ σ j) z.val := by
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_comp_apply]
    rfl
  rw [hexpand]
  let term : Fin (a + 2) → A.obj ⦋a⦌ := fun i => ((-1 : ℤ) ^ i.val) • A.map (δ i ≫ σ j) z.val
  have hzero : ∀ i : Fin (a + 2), i ≠ j.castSucc → i ≠ j.succ → term i = 0 := by
    intro i h1 h2
    cases a with
    | zero =>
      exfalso
      have hj : j.val = 0 := by omega
      have hi1 : i.val ≠ 0 := fun h => h1 (Fin.ext (by simp only [Fin.val_castSucc]; omega))
      have hi2 : i.val ≠ 1 := fun h => h2 (Fin.ext (by simp only [Fin.val_succ]; omega))
      omega
    | succ a' =>
      have hz : ∀ k : Fin (a' + 1), A.map (σ k) z.val = 0 :=
        (mem_normalizedCoeff A a' z.val).mp z.property
      have hne1 : i.val ≠ j.val := fun h => h1 (Fin.ext h)
      have hne2 : i.val ≠ j.val + 1 := fun h => h2 (Fin.ext h)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hj0 : j ≠ 0 := fun h => by subst h; simp only [Fin.val_zero] at hlt; omega
        have hi_last : i ≠ Fin.last (a' + 2) := fun h => by
          subst h; simp only [Fin.val_last] at hlt; omega
        let i' : Fin (a' + 2) := i.castPred hi_last
        let j' : Fin (a' + 1) := j.pred hj0
        have hi_eq : i'.castSucc = i := Fin.castSucc_castPred i hi_last
        have hj_eq : j'.succ = j := Fin.succ_pred j hj0
        have hle : i' ≤ j'.castSucc := by
          rw [Fin.le_def]
          simp only [i', j', Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred]
          omega
        dsimp only [term]
        rw [← hi_eq, ← hj_eq, δ_comp_σ_of_le hle, map_comp_apply, hz j', map_zero, smul_zero]
      · have hgt' : j.succ < i := by
          rw [Fin.lt_def]
          simp only [Fin.val_succ]
          omega
        dsimp only [term]
        rw [δ_comp_σ_of_gt' hgt', map_comp_apply, hz _, map_zero, smul_zero]
  have hsub : ∑ i : Fin (a + 2), term i =
      ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (a + 2))), term i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hzero i hi.1 hi.2
  rw [hsub, Finset.sum_pair (Fin.castSucc_lt_succ (i := j)).ne]
  dsimp only [term]
  rw [δ_comp_σ_self, δ_comp_σ_succ, A.map_id]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- Paper: Complete §I.1.7.1. The differential on normalized coefficients. -/
@[expose] def normalizedStep (a : ℕ) : normalizedCoeff A a →ₗ[S] normalizedCoeff A (a+1) :=
  ((cofaceSum A a).comp (normalizedCoeff A a).subtype).codRestrict _ (cofaceSum_mem A a)

section

private theorem coface_swap_sign {a : ℕ} (u : Fin (a + 3)) (v : Fin (a + 2)) :
    (-1 : ℤ) ^ ((u.succAbove v).val + (v.predAbove u).val) =
      -((-1 : ℤ) ^ (u.val + v.val)) := by
  rcases lt_or_ge v.castSucc u with huv | huv
  · rw [Fin.succAbove_of_castSucc_lt _ _ huv, Fin.predAbove_of_castSucc_lt _ _ huv]
    have h : v.castSucc.val + (u.pred (Fin.ne_zero_of_lt huv)).val + 1 = u.val + v.val := by
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    rw [← h, pow_succ, mul_neg_one, neg_neg]
  · rw [Fin.succAbove_of_le_castSucc _ _ huv, Fin.predAbove_of_le_castSucc _ _ huv]
    have h : v.succ.val + (u.castPred (Fin.ne_of_lt (lt_of_le_of_lt huv (Fin.castSucc_lt_last v)))).val =
        u.val + v.val + 1 := by
      simp only [Fin.val_succ, Fin.coe_castPred]
      omega
    rw [h, pow_succ, mul_neg_one]

private theorem δ_comp_δ_swap {a : ℕ} (u : Fin (a + 3)) (v : Fin (a + 2)) :
    (δ (v.predAbove u) : ⦋a⦌ ⟶ ⦋a + 1⦌) ≫ δ (u.succAbove v) =
      (δ v : ⦋a⦌ ⟶ ⦋a + 1⦌) ≫ δ u := by
  rcases lt_or_ge v.castSucc u with huv | huv
  · rw [Fin.succAbove_of_castSucc_lt _ _ huv, Fin.predAbove_of_castSucc_lt _ _ huv]
    exact (δ_comp_δ' huv).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ huv, Fin.predAbove_of_le_castSucc _ _ huv]
    exact δ_comp_δ'' huv

end

/-- Paper: Complete §I.1.7.1. Consecutive normalized coface sums compose to zero. -/
theorem normalizedStep_sq (a : ℕ) :
    (normalizedStep A (a+1)).comp (normalizedStep A a) = 0 := by
  classical
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  have hval : (((normalizedStep A (a + 1)).comp (normalizedStep A a)) z).val =
      cofaceSum A (a + 1) (cofaceSum A a z.val) := rfl
  rw [hval, LinearMap.zero_apply, Submodule.coe_zero]
  have hexpand : cofaceSum A (a + 1) (cofaceSum A a z.val) =
      ∑ uv : Fin (a + 3) × Fin (a + 2),
        ((-1 : ℤ) ^ (uv.1.val + uv.2.val)) • A.map (δ uv.2 ≫ δ uv.1) z.val := by
    rw [Fintype.sum_prod_type]
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      Finset.smul_sum, smul_smul, ← pow_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [add_comm v.val u.val, map_comp_apply]
    rfl
  rw [hexpand]
  let swap : Fin (a + 3) × Fin (a + 2) → Fin (a + 3) × Fin (a + 2) :=
    fun uv => (uv.1.succAbove uv.2, uv.2.predAbove uv.1)
  refine Finset.sum_ninvolution swap ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩
    simp only [swap, δ_comp_δ_swap, coface_swap_sign, neg_smul, add_neg_cancel]
  · intro uv _ eq
    exact Fin.succAbove_ne uv.1 uv.2 (congrArg Prod.fst eq)
  · intro uv
    exact Finset.mem_univ _
  · rintro ⟨u, v⟩
    simp only [swap, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

/-- Paper: Complete §I.1.7.1. The normalized cochain complex of the cosimplicial algebra. -/
@[expose] def normalizedCochains : CochainComplex (ModuleCat.{0} S) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of S (normalizedCoeff A a))
    (fun a => ModuleCat.ofHom (normalizedStep A a))
    (fun a => congrArg ModuleCat.ofHom (normalizedStep_sq A a))

namespace ToricPresentation

variable {e : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Differentiate the ith coordinate of the last
block. The other a+1 blocks are coefficient variables. -/
@[expose] def starPartial (a : ℕ) (i : Fin e) :=
  (U.blocks (a+1)).partialOp ((@finProdFinEquiv (a+2) e) (Fin.last (a+1), i))

/-- Paper: ADII Equation (6.1.1), p. 10. Every simplex operator fixes the starred block
and commutes with each of its derivatives, including on completed coefficients. -/
theorem starPartial_map {a b : SimplexCategory} (f : a ⟶ b) (i : Fin e) (z : U.starred.obj a) :
    U.starPartial b.len i (U.starred.map f z) = U.starred.map f (U.starPartial a.len i z) := by
  let h := blockIndex (keepStar f.toOrderHom) (e := e)
  let g := (exists_rename (U := U.blocks (a.len + 1)) (U.blocks (b.len + 1)) h
    (U.blockIndex_eval (keepStar f.toOrderHom))).choose
  have hg : g.toRingHom = (MvPolynomial.rename h (R := S)).toRingHom :=
    (exists_rename (U := U.blocks (a.len + 1)) (U.blocks (b.len + 1)) h
      (U.blockIndex_eval (keepStar f.toOrderHom))).choose_spec
  let i₀ : Fin ((a.len + 2) * e) := (@finProdFinEquiv (a.len + 2) e) (Fin.last (a.len + 1), i)
  let j₀ : Fin ((b.len + 2) * e) := (@finProdFinEquiv (b.len + 2) e) (Fin.last (b.len + 1), i)
  have hfixed : g.toRingHom (MvPolynomial.X i₀) = MvPolynomial.X j₀ := by
    rw [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    congr 1
    simp only [h, i₀, j₀, blockIndex, Equiv.symm_apply_apply, keepStar, Fin.lastCases_last]
  have hindep : ∀ l ≠ i₀, j₀ ∉ (g.toRingHom (MvPolynomial.X l)).vars := by
    intro l hl hmem
    rw [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      MvPolynomial.vars_X, Finset.mem_singleton] at hmem
    have heq := finProdFinEquiv.injective hmem.symm
    have hp1 : keepStar f.toOrderHom (finProdFinEquiv.symm l).1 = Fin.last (b.len + 1) :=
      congrArg Prod.fst heq
    have hp2 : (finProdFinEquiv.symm l).2 = i := congrArg Prod.snd heq
    refine Fin.lastCases (motive := fun u => keepStar f.toOrderHom u = Fin.last (b.len + 1) →
        finProdFinEquiv (u, (finProdFinEquiv.symm l).2) = l → False) ?_ ?_
        (finProdFinEquiv.symm l).1 hp1 (finProdFinEquiv.apply_symm_apply l)
    · intro _ hl'
      apply hl
      rw [← hl', hp2]
    · intro k hk _
      simp only [keepStar, Fin.lastCases_castSucc] at hk
      exact Fin.castSucc_ne_last _ hk
  exact Presentation.jacksonCcD_natural (U.blocks (a.len + 1)).toric (U.blocks (b.len + 1)).toric
    g i₀ j₀ hfixed hindep z

section

private def castEnd {X Y : CommAlgCat.{0} S} (h : X = Y) (f : Y →ₗ[S] Y) : X →ₗ[S] X :=
  h ▸ f

private def starPartialEnd (a : ℕ) (i : Fin e) :
    U.starred.obj ⦋a⦌ →ₗ[S] U.starred.obj ⦋a⦌ :=
  castEnd (X := U.starred.obj ⦋a⦌) (Y := (U.blocks (a + 1)).coeff) rfl (U.starPartial a i)

private theorem starPartialEnd_apply (a : ℕ) (i : Fin e) (x : U.starred.obj ⦋a⦌) :
    U.starPartialEnd a i x = U.starPartial a i x := rfl

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Each starred derivative preserves the
intersection of all codegeneracy kernels. -/
theorem exists_normalizedPartial (a : ℕ) (i : Fin e) :
    ∃! f : normalizedCoeff U.starred a →ₗ[S] normalizedCoeff U.starred a,
      ∀ z, (f z).val = U.starPartial a i z.val := by
  have hmem : ∀ z : normalizedCoeff U.starred a,
      U.starPartialEnd a i z.val ∈ normalizedCoeff U.starred a := by
    cases a with
    | zero =>
      intro _
      exact Submodule.mem_top
    | succ a' =>
      intro z
      rw [mem_normalizedCoeff]
      intro k
      have hk := (mem_normalizedCoeff U.starred a' z.val).mp z.property k
      rw [U.starPartialEnd_apply (a' + 1) i z.val, ← U.starPartial_map (σ k) i z.val,
        ← U.starPartialEnd_apply a' i, hk, map_zero]
  refine ⟨((U.starPartialEnd a i).comp (normalizedCoeff U.starred a).subtype).codRestrict _ hmem,
    fun z => U.starPartialEnd_apply a i z.val, fun g hg => ?_⟩
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact (hg z).trans (U.starPartialEnd_apply a i z.val).symm

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The coordinate derivative restricted to normalized coefficients. -/
@[expose] def normalizedPartial (a : ℕ) (i : Fin e) :
    normalizedCoeff U.starred a →ₗ[S] normalizedCoeff U.starred a :=
  (U.exists_normalizedPartial a i).exists.choose

section

private theorem normalizedPartial_val (a : ℕ) (i : Fin e) (z : normalizedCoeff U.starred a) :
    (U.normalizedPartial a i z).val = U.starPartial a i z.val :=
  (U.exists_normalizedPartial a i).exists.choose_spec z

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Starred coordinate derivatives still commute after restriction. -/
theorem normalizedPartial_commute (a : ℕ) (i j : Fin e) :
    Function.Commute (U.normalizedPartial a i) (U.normalizedPartial a j) := by
  intro z
  apply Subtype.ext
  rw [normalizedPartial_val, normalizedPartial_val, normalizedPartial_val, normalizedPartial_val]
  exact CompletionPair.jacksonCcD_commute
    (CompletionPair.localPolynomial (U.blocks (a + 1)).toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩)
    (U.blocks (a + 1)).toric
    ((@finProdFinEquiv (a + 2) e) (Fin.last (a + 1), i))
    ((@finProdFinEquiv (a + 2) e) (Fin.last (a + 1), j)) z.val

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Column a of NₐM uses ordered exterior
symbols in the e starred directions, including the empty wedge. -/
@[expose] def column (a : ℕ) : CochainComplex (ModuleCat.{0} S) ℕ :=
  jacksonComplex (U.normalizedPartial a) (U.normalizedPartial_commute a)

section

private theorem normalizedStep_normalizedPartial (a : ℕ) (i : Fin e)
    (z : normalizedCoeff U.starred a) :
    normalizedStep U.starred a (U.normalizedPartial a i z) =
      U.normalizedPartial (a + 1) i (normalizedStep U.starred a z) := by
  apply Subtype.ext
  have h1 : (normalizedStep U.starred a (U.normalizedPartial a i z)).val =
      cofaceSum U.starred a (U.starPartialEnd a i z.val) := by
    have hstep : (normalizedStep U.starred a (U.normalizedPartial a i z)).val =
        cofaceSum U.starred a (U.normalizedPartial a i z).val := rfl
    rw [hstep, normalizedPartial_val, ← U.starPartialEnd_apply a i z.val]
  have h2 : (U.normalizedPartial (a + 1) i (normalizedStep U.starred a z)).val =
      U.starPartialEnd (a + 1) i (cofaceSum U.starred a z.val) := by
    rw [normalizedPartial_val]
    rfl
  rw [h1, h2]
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U.starPartialEnd_apply a i z.val, U.starPartialEnd_apply (a + 1) i]
  exact congrArg (((-1 : ℤ) ^ k.val) • ·) (U.starPartial_map (δ k) i z.val).symm

end

/-- Paper: ADII Equation (6.1.1), p. 10. The alternating coface sum acts coefficientwise
on each wedge in the normalized columns and intertwines the vertical differentials. -/
theorem exists_columnStep (a : ℕ) :
    ∃! f : U.column a ⟶ U.column (a+1), ∀ b (x : (U.column a).X b) (I : Fin b ↪o Fin e),
      (f.f b x) I = normalizedStep U.starred a (x I) := by
  let step : ∀ b : ℕ, ((Fin b ↪o Fin e) → normalizedCoeff U.starred a) →ₗ[S]
      ((Fin b ↪o Fin e) → normalizedCoeff U.starred (a + 1)) :=
    fun b => {
      toFun := fun x I => normalizedStep U.starred a (x I)
      map_add' := fun x y => funext fun I => map_add (normalizedStep U.starred a) (x I) (y I)
      map_smul' := fun r x => funext fun I => map_smul (normalizedStep U.starred a) r (x I)
    }
  let g : U.column a ⟶ U.column (a + 1) := {
    f := fun b => ModuleCat.ofHom (step b)
    comm' := by
      rintro b _ rfl
      have hlin : (jacksonDifferential (U.normalizedPartial (a + 1)) b).comp (step b) =
          (step (b + 1)).comp (jacksonDifferential (U.normalizedPartial a) b) := by
        apply LinearMap.ext
        intro x
        funext I
        simp only [LinearMap.comp_apply, step, LinearMap.coe_mk, AddHom.coe_mk,
          jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact congrArg (((-1 : ℤ) ^ j.val) • ·)
          (U.normalizedStep_normalizedPartial a (I j) _).symm
      dsimp only [column, jacksonComplex, CochainComplex.of]
      rw [CochainComplex.of_d, CochainComplex.of_d, ← ModuleCat.ofHom_comp,
        ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom hlin
  }
  refine ⟨g, fun _ _ _ => rfl, fun f hf => ?_⟩
  apply HomologicalComplex.hom_ext
  intro b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  exact hf b x I

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The horizontal column map δₐ. -/
@[expose] def columnStep (a : ℕ) : U.column a ⟶ U.column (a+1) := (U.exists_columnStep a).exists.choose

/-- Paper: ADII Equation (6.1.1), p. 10. The horizontal differential squares to zero in every row. -/
theorem columnStep_sq (a : ℕ) : U.columnStep a ≫ U.columnStep (a+1) = 0 := by
  apply HomologicalComplex.hom_ext
  intro b
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  funext I
  have hstep : ∀ (n : ℕ) (y : (U.column n).X b) (J : Fin b ↪o Fin e),
      ((U.columnStep n).f b y) J = normalizedStep U.starred n (y J) :=
    fun n => (U.exists_columnStep n).exists.choose_spec b
  have h1 : (((U.columnStep (a + 1)).f b).hom (((U.columnStep a).f b).hom x)) I =
      normalizedStep U.starred (a + 1) (normalizedStep U.starred a (x I)) :=
    (hstep (a + 1) _ I).trans (congrArg (normalizedStep U.starred (a + 1)) (hstep a x I))
  have hsq : normalizedStep U.starred (a + 1) (normalizedStep U.starred a (x I)) = 0 := by
    have h := LinearMap.congr_fun (normalizedStep_sq U.starred a) (x I)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    exact h
  exact h1.trans hsq

/-- Package a sequence of columns with a square-zero cochain map between adjacent columns. -/
@[expose] def ofColumns (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ)
    (d₁ : ∀ a, X a ⟶ X (a+1)) (sq : ∀ a, d₁ a ≫ d₁ (a+1) = 0) :
    HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ) := CochainComplex.of X d₁ sq

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The normalized first-quadrant double complex,
with horizontal index first and the starred Jackson complex second. -/
@[expose] def bicomplex : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ) :=
  ofColumns U.column U.columnStep U.columnStep_sq

/-- Paper: ADII Equation (6.1.1), p. 10. The total differential has horizontal sign
one and vertical sign (−1)ᵃ in column a. -/
@[expose, instance_reducible] def affineTensorSigns : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun i => (-1 : ℤˣ) ^ i.toAdd) (fun a b => pow_add _ a.toAdd b.toAdd)
  rel_add p q r (hpq : p+1 = q) := by dsimp; omega
  add_rel p q r (hpq : p+1 = q) := by dsimp; omega
  ε'_succ := by rintro p _ rfl; exact (pow_succ _ p).trans (mul_neg_one _)

attribute [local instance] affineTensorSigns

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Totalize the normalized columns by the direct sum
over a+b=n. Each diagonal is finite. -/
@[expose] def affineTotal : CochainComplex (ModuleCat.{0} S) ℕ :=
  U.bicomplex.total (.up ℕ)

section

private theorem jacksonPolynomial_X_self {n : ℕ} (i : Fin n) :
    jacksonPolynomial i (MvPolynomial.X i) = 1 := by
  have hq : qInt 1 = 1 := by
    simp only [qInt_eq_sum, Finset.sum_range_one, pow_zero]
  have hmono : jacksonPolynomial i (MvPolynomial.monomial (Finsupp.single i 1) (1 : S)) =
      qInt ((Finsupp.single i 1) i) •
        MvPolynomial.monomial (Finsupp.single i 1 - Finsupp.single i 1) (1 : S) :=
    Finsupp.lsum_single S (fun d : Fin n →₀ ℕ =>
      qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) (Finsupp.single i 1) 1
  rw [MvPolynomial.X, hmono, Finsupp.single_eq_same, hq, one_smul, tsub_self,
    MvPolynomial.monomial_zero', map_one]

end

/-- Paper: ADII Equation (6.1.1), p. 10. For the plane over the origin the old
coordinate has nonzero normalized coface difference, and differentiating a
starred coordinate gives one in the normalized zeroth column. -/
theorem normalized_witness :
    let U : ToricPresentation 2 S := ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let x := (U.blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
    let t := (U.blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (1, (0 : Fin 2))))
    ∃ z : normalizedCoeff U.cech 0, z.val = x ∧ normalizedStep U.cech 0 z ≠ 0 ∧
      U.starPartial 0 0 t = 1 ∧ t ≠ 0 := by
  intro U x t
  let x' : U.cech.obj ⦋0⦌ := x
  let z : normalizedCoeff U.cech 0 := ⟨x', Submodule.mem_top⟩
  have hδ0 : ⇑((δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) = (Fin.succ : Fin 1 → Fin 2) := by
    funext j
    fin_cases j
    rfl
  have hδ1 : ⇑((δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) = (Fin.castSucc : Fin 1 → Fin 2) := by
    funext j
    fin_cases j
    rfl
  have hdiff : (normalizedStep U.cech 0 z).val =
      U.blockMap (Fin.succ : Fin 1 → Fin 2) x - U.blockMap Fin.castSucc x := by
    let b0 : U.cech.obj ⦋0 + 1⦌ := U.blockMap (Fin.succ : Fin 1 → Fin 2) x
    let b1 : U.cech.obj ⦋0 + 1⦌ := U.blockMap (Fin.castSucc : Fin 1 → Fin 2) x
    have hval : (normalizedStep U.cech 0 z).val = cofaceSum U.cech 0 x' := rfl
    have h1 : (normalizedStep U.cech 0 z).val = b0 - b1 := by
      rw [hval, cofaceSum, LinearMap.sum_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
        neg_one_zsmul, LinearMap.neg_apply, ← sub_eq_add_neg]
      have hm0 : (U.cech.map (δ (0 : Fin 2))).hom.toLinearMap x' = b0 := by
        have h : (U.cech.map (δ (0 : Fin 2))).hom.toLinearMap x' =
            U.blockMap ((δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) x := rfl
        exact h.trans (congrArg (fun f => U.blockMap f x) hδ0)
      have hm1 : (U.cech.map (δ (1 : Fin 2))).hom.toLinearMap x' = b1 := by
        have h : (U.cech.map (δ (1 : Fin 2))).hom.toLinearMap x' =
            U.blockMap ((δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) x := rfl
        exact h.trans (congrArg (fun f => U.blockMap f x) hδ1)
      rw [hm0, hm1]
    have hsub : ∀ {X Y : CommAlgCat.{0} S} (h : X = Y) (u v : X),
        (h ▸ (u - v) : Y) = (h ▸ u) - (h ▸ v) := by
      rintro X _ rfl _ _
      rfl
    exact h1.trans (hsub (X := U.cech.obj ⦋0 + 1⦌) (Y := (U.blocks 1).coeff) rfl b0 b1)
  have hdiff_ne : U.blockMap (Fin.succ : Fin 1 → Fin 2) x - U.blockMap Fin.castSucc x ≠ 0 :=
    block_witness.1
  have hstep_ne : normalizedStep U.cech 0 z ≠ 0 := by
    intro h0
    apply hdiff_ne
    rw [← hdiff]
    exact congrArg Subtype.val h0
  have ht1 : U.starPartial 0 0 t = 1 := by
    let idx : Fin ((1 + 1) * 2) := (@finProdFinEquiv 2 2) (1, (0 : Fin 2))
    let poly : ∃ n, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] MvPolynomial (Fin ((1 + 1) * 2)) S) :=
      ⟨(1 + 1) * 2, ⟨AlgEquiv.refl⟩⟩
    let c := CompletionPair.localPolynomial (U.blocks 1).toPresentation poly
    have h1 := c.jacksonCcD_of (U.blocks 1).toric idx
      (algebraMap (MvPolynomial (Fin ((1 + 1) * 2)) S) _ (MvPolynomial.X idx))
    have h2 := congrArg (OrderRing.localD (U.blocks 1).toPresentation poly).HSystem.of
      (c.jacksonD_coeff (U.blocks 1).toric idx (MvPolynomial.X idx))
    have h3 : (OrderRing.localD (U.blocks 1).toPresentation poly).HSystem.of
        (algebraMap (MvPolynomial (Fin ((1 + 1) * 2)) S) _
          (jacksonPolynomial idx (MvPolynomial.X idx))) = 1 := by
      rw [jacksonPolynomial_X_self, map_one, map_one]
    exact (h1.trans h2).trans h3
  have ht_ne : t ≠ 0 := by
    intro ht0
    have h10 : (1 : (U.blocks 1).coeff) = 0 := by
      rw [← ht1, ht0, map_zero]
    have hw0 : U.blockMap (Fin.succ : Fin 1 → Fin 2) x - U.blockMap Fin.castSucc x = 0 := by
      rw [← mul_one (U.blockMap (Fin.succ : Fin 1 → Fin 2) x - U.blockMap Fin.castSucc x),
        h10, mul_zero]
    exact hdiff_ne hw0
  exact ⟨z, rfl, hstep_ne, ht1, ht_ne⟩

end ToricPresentation
end Masullo.ADII
