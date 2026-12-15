module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Universal
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Reduction
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! The comparison modulo (h,p) is unchanged by taking the natural retract
onto the normalized terms. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Limits SimplexCategory Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "sH" => algebraMap S Sh h

section Coefficients

variable (p : Nat.Primes) (B : CommAlgCat.{0} Sh)

private theorem regular_of_cancel (ht : Function.Injective (parameter B * ·))
    (hc : ∀ x y : B, (p.val : B) * x = parameter B * y → parameter B ∣ x) :
    PairRegular sH (p.val : Sh) (ModuleCat.of Sh B) := by
  constructor
  · intro x y hxy
    apply ht
    change (sH) • (x : B) = (sH) • (y : B) at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    exact hxy
  · intro x y he
    change (p.val : Sh) • (x : B) = (sH) • (y : B) at he
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast] at he
    obtain ⟨z, hz⟩ := hc x y he
    exact ⟨z, hz.trans (Algebra.smul_def _ _).symm⟩

private theorem mem_prime (x : B) :
    x ∈ primeIdeal p B ↔ ∃ u v : B, x = (sH) • u + (p.val : Sh) • v := by
  rw [primeIdeal, Ideal.span_insert]
  simp only [Algebra.smul_def, map_natCast]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨u, v, he.symm.trans (add_comm _ _)⟩
  · rintro ⟨u, v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ v),
      _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ u), add_comm _ _⟩

/-- The actual completion map is a comparison on regular terms for (h,p). -/
public theorem coefficient_comparison (ht : Function.Injective (parameter B * ·))
    (hc : ∀ x y : B, (p.val : B) * x = parameter B * y → parameter B ∣ x) :
    PairComparison sH (p.val : Sh) (ModuleCat.ofHom
      (IsScalarTower.toAlgHom Sh B (AdicCompletion (primeIdeal p B) B)).toLinearMap) := by
  let T := primeCompletion p B
  let i := IsScalarTower.toAlgHom Sh B (AdicCompletion (primeIdeal p B) B)
  have hm : (primeIdeal p B).map i = primeIdeal p T := by
    change (Ideal.span {(p.val : B), parameter B}).map i =
      Ideal.span {(p.val : AdicCompletion (primeIdeal p B) B),
        algebraMap Sh (AdicCompletion (primeIdeal p B) B) (sH)}
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, parameter, AlgHom.commutes]
  refine ⟨regular_of_cancel p B ht hc, ?_, ?_, ?_⟩
  · have hreg := completed_regular _ _ ht hc (primeIdeal p B) rfl
    change Function.Injective (i (parameter B) * ·) ∧
      ∀ x y, i (p.val : B) * x = i (parameter B) * y → i (parameter B) ∣ x at hreg
    rw [parameter, AlgHom.commutes, map_natCast] at hreg
    exact regular_of_cancel p T hreg.1 hreg.2
  · intro y
    obtain ⟨x, hx⟩ := approx (primeIdeal p B) (Submodule.fg_span (Set.toFinite _)) y 1
    rw [pow_one] at hx
    refine ⟨x, (mem_prime p T _).mp ?_⟩
    rw [← hm]
    exact hx
  · intro x b c he
    have hx := (mem_prime p T (i x)).mpr ⟨b, c, he⟩
    rw [← hm] at hx
    change algebraMap B _ (x : B) ∈ (primeIdeal p B).map
      (algebraMap B (AdicCompletion (primeIdeal p B) B)) at hx
    rw [← AdicCompletion.ker_evalOneₐ_eq_map (primeIdeal p B) (Submodule.fg_span (Set.toFinite _)),
      RingHom.mem_ker] at hx
    exact (mem_prime p B x).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

end Coefficients

section Projector

open AlgebraicTopology DoldKan Opposite

/- Use the dual Dold–Kan projector directly on the intersection of the
codegeneracy kernels. Its naturality makes each normalized arrow a retract. -/
variable {C : Type*} [Category* C] [Preadditive C]

private def projector (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_natural {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    projector X n ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ projector Y n :=
  congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f))

private theorem projector_kills (X : CosimplicialObject C) {n : ℕ} (i : Fin (n+1)) :
    projector X (n+1) ≫ X.σ i = 0 :=
  (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem projector_fixed (X : CosimplicialObject C) {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (hvan : DegeneraciesVanish (X := X.op) (n := n) a.op) :
    a ≫ projector X n = a := by
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hvan
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

end Projector

section Normalize

open AlgebraicTopology Comparison

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

private theorem filtered_mem_succ (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (m : ℕ)
    (x : D.obj ⦋m+1⦌) : x ∈ normalizedTerm D (m+1) ↔ ∀ i : Fin (m+1), D.map (σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem project_mem (n : ℕ) (x : D.obj ⦋n⦌) :
    projector (D ⋙ underlying) n x ∈ normalizedTerm D n := by
  cases n with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule Sh (D.obj ⦋0⦌)))
  | succ n =>
    apply (filtered_mem_succ D n _).mpr
    intro i
    exact ConcreteCategory.congr_hom (projector_kills (D ⋙ underlying) i) x

private def project (n : ℕ) : D.obj ⦋n⦌ →ₗ[Sh] normalizedTerm D n :=
  (projector (D ⋙ underlying) n).hom.codRestrict _ (project_mem D n)

private theorem project_fixed (n : ℕ) (x : normalizedTerm D n) :
    project D n x.val = x := by
  apply Subtype.ext
  let X : CosimplicialObject (ModuleCat.{0} Sh) := D ⋙ underlying
  let a : (normalize D).X n ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (normalizedTerm D n).subtype
  have hvan : DoldKan.DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (DoldKan.degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (DoldKan.degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        exact (filtered_mem_succ D n y.val).mp y.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  exact ConcreteCategory.congr_hom (projector_fixed X a hvan) x

private theorem regular_normalized (n : ℕ) (a : Sh)
    (hr : PairRegular sH a (ModuleCat.of Sh (D.obj ⦋n⦌))) :
    PairRegular sH a ((normalize D).X n) := by
  constructor
  · exact IsSMulRegular.of_injective (normalizedTerm D n).subtype Subtype.val_injective hr.regular
  · intro x y he
    obtain ⟨z, hz⟩ := hr.cancel x.val y.val (congrArg Subtype.val he)
    refine ⟨project D n z, ?_⟩
    exact (project_fixed D n x).symm.trans
      ((congrArg (project D n) hz).trans (map_smul _ _ _))

variable {D} {E : SimplexCategory ⥤ CommAlgCat.{0} Sh}

private theorem project_natural (f : D ⟶ E) (n : ℕ) (x : D.obj ⦋n⦌) :
    (normalizeMap f).f n (project D n x) = project E n (f.app ⦋n⦌ x) := by
  apply Subtype.ext
  rw [normalizeMap_apply_val]
  exact ConcreteCategory.congr_hom (projector_natural (Functor.whiskerRight f underlying) n) x

/-- The natural projection onto the codegeneracy kernels allows lifts
and divisibility witnesses to be chosen in the normalized terms. -/
public theorem normalize_comparison (a : Sh) (f : D ⟶ E) (n : ℕ)
    (h : PairComparison sH a (ModuleCat.ofHom (f.app ⦋n⦌).hom.toLinearMap)) :
    PairComparison sH a ((normalizeMap f).f n) := by
  refine ⟨regular_normalized D n a h.source, regular_normalized E n a h.target, ?_, ?_⟩
  · intro (y : normalizedTerm E n)
    obtain ⟨x, b, c, he⟩ := h.lift y.val
    refine ⟨project D n x, project E n b, project E n c, ?_⟩
    change y.val - f.app ⦋n⦌ x = (sH) • (b : E.obj ⦋n⦌) + a • (c : E.obj ⦋n⦌) at he
    have he' := congrArg (project E n) he
    rw [map_sub, project_fixed, ← project_natural f n x, map_add, map_smul, map_smul] at he'
    exact he'
  · intro (x : normalizedTerm D n) b c he
    have hx : f.app ⦋n⦌ x.val = (sH) • b.val + a • c.val :=
      (normalizeMap_apply_val f n x).symm.trans (congrArg Subtype.val he)
    obtain ⟨u, v, huv⟩ := h.reflect x.val b.val c.val hx
    refine ⟨project D n u, project D n v, ?_⟩
    change x.val = (sH) • (u : D.obj ⦋n⦌) + a • (v : D.obj ⦋n⦌) at huv
    have ht := congrArg (project D n) huv
    rw [project_fixed, map_add, map_smul, map_smul] at ht
    exact ht

end Normalize

end Masullo.ADII.Scholze.PrimeAction
