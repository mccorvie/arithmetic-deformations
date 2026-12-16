module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! Representatives of relative differential forms in the precise normalized
special fibre. Use the Dold–Kan projection on the original products of labels.
The ordered map kills the positive cofaces, so projection preserves its value. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

open AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "X(" E ")" => Functor.obj (diagonalModules F) E
local notation "DR(" E ")" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

open DoldKan Opposite Limits

private theorem normalize_preserving {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (M : ModuleCat.{0} A) (n : ℕ)
    (b : X.obj ⦋n⦌ ⟶ M) (hb : ∀ k (e : n = k+1), ∀ (i : Fin (k+1)) (x : X.obj ⦋k⦌),
      b (e.symm ▸ (X.δ i.succ x : X.obj ⦋k+1⦌)) = 0)
    (x : X.obj ⦋n⦌) : ∃ y : term X n, b y.val = b x := by
  cases n with
  | zero => exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  | succ n =>
    let p : X.obj ⦋n+1⦌ ⟶ X.obj ⦋n+1⦌ := ((PInfty (X := X.op)).f (n+1)).unop
    have hp (i : Fin (n+1)) : p ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    have hv : HigherFacesVanish (X := X.op) (n := n) (n+1) b.op := by
      intro i _
      have hi : X.δ i.succ ≫ b = 0 :=
        ModuleCat.hom_ext (LinearMap.ext (hb n rfl i))
      exact (congrArg Quiver.Hom.op hi).trans (op_zero _ _)
    have hf : b.op ≫ (PInfty (X := X.op)).f (n+1) = b.op := by
      rw [PInfty_f]
      exact hv.comp_P_eq_self
    have he : p ≫ b = b := congrArg Quiver.Hom.unop hf
    exact ⟨⟨p x, (mem_term X _ _).mpr (fun i => ConcreteCategory.congr_hom (hp i) x)⟩,
      ConcreteCategory.congr_hom he x⟩

variable (E : (smoothAlgebras R).FullSubcategory) {n : ℕ}
local notation "S(" E ")" => Functor.obj (specialModules F) E
local notation "A(" E "," n ")" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

/-- The image of the actual Habiro coordinate with label x. -/
@[expose] def label (n : ℕ) (j : Fin (n+1)) (x : E.obj) : A(E,n) :=
  Ideal.Quotient.mk (fibreIdeal _) (nerveY F E ⦋n⦌ j x)

theorem comparison_label (j : Fin (n+1)) (x : E.obj) :
    ((comparison F).app E).app ⦋n⦌ (label F E n j x) = vertex F E ⦋n⦌ j x := by
  obtain ⟨V,hV⟩ := exists_label F (E := E) x
  let v : V.val := ⟨x,hV⟩
  change fibreEvaluation F E ⦋n⦌ (Ideal.Quotient.mk (fibreIdeal _)
    (nerveY F E ⦋n⦌ j v.val)) = _
  erw [← inclusion_Y F V ⦋n⦌ j v, ← stageι_specialize, fibreEvaluation_stage,
    stageSpecialize_Y]
  exact evaluate_label F V ⦋n⦌ j v

/-- Ordered evaluation on the special fibre, before applying normalization. -/
@[expose] def onLabels (n : ℕ) : A(E,n) →ₗ[R] Ω(E,n) :=
  (forms F E n).comp (((comparison F).app E).app ⦋n⦌).hom.toLinearMap

theorem onLabels_prod (a : Fin (n+1) → E.obj) :
    onLabels F E n (∏ i, label F E n i (a i)) =
      a 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (a i.succ)) := by
  have h : (((comparison F).app E).app ⦋n⦌).hom (∏ i, label F E n i (a i)) =
      word F E a := by
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => comparison_label F E i (a i))
  exact (congrArg (forms F E n) h).trans (forms_word F E a)

private theorem positive (i : Fin (n+1)) (x : (S(E)).obj ⦋n⦌) :
    onLabels F E (n+1) ((S(E)).δ i.succ x) = 0 := by
  let y := ((comparison F).app E).app ⦋n⦌ x
  have h := ConcreteCategory.congr_hom (((comparison F).app E).naturality
    (SimplexCategory.δ i.succ)) x
  exact (congrArg (forms F E (n+1)) h).trans ((forms_coface F i.succ y).trans
    (ite_eq_right (Fin.succ_ne_zero _)))

/-- The concrete special comparison on a normalized representative. -/
theorem specialToForms_apply (n : ℕ) (z : term S(E) n) :
    ((specialToForms F).app E).f n z = onLabels F E n z.val := by
  let y : term X(E) n := ((normalizedComparison F).app E).f n z
  have h : y.val = ((moduleComparison F).app E).app ⦋n⦌ z.val :=
    normalization_map_val ((moduleComparison F).app E) n z
  exact congrArg (forms F E n) ((inclusion_val X(E) n y).trans h)

/-- Every generator of the exterior power has a normalized lift in the
original filtered colimit of finite stages, even when labels repeat. -/
theorem normalized_lift (a : Fin (n+1) → E.obj) :
    ∃ z : term S(E) n, onLabels F E n z.val =
      a 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (a i.succ)) := by
  obtain ⟨z,hz⟩ := normalize_preserving S(E) (ModuleCat.of R Ω(E,n)) n
    (ModuleCat.ofHom (onLabels F E n)) (by
      intro k e i x
      subst n
      exact positive F E i x) (show A(E,n) from ∏ i, label F E n i (a i))
  exact ⟨z, hz.trans (onLabels_prod F E a)⟩

/-- Degreewise surjectivity of the natural map from the normalized special
fibre to the relative de Rham complex. -/
theorem specialToForms_surjective (n : ℕ) :
    Function.Surjective (((specialToForms F).app E).f n) := by
  intro y
  change Ω(E,n) at y
  have hy : y ∈ Submodule.span E.obj
      (exteriorPower.ιMulti E.obj n '' {a : Fin n → KaehlerDifferential R E.obj |
        Set.range a ⊆ Set.range (D R E.obj)}) := by
    rw [exteriorPower.ιMulti_span_of_span E.obj n _ (span_range_derivation R E.obj)]
    exact Submodule.mem_top
  suffices h : ∀ r : E.obj, ∃ z : term S(E) n, onLabels F E n z.val = r • y by
    obtain ⟨z,hz⟩ := h 1
    rw [one_smul] at hz
    exact ⟨z, (specialToForms_apply F E n z).trans hz⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,hw,rfl⟩ := hy
    have h (i : Fin n) : ∃ x, D R E.obj x = w i := hw (Set.mem_range_self i)
    choose a ha using h
    intro r
    simpa only [Fin.cons_zero, Fin.cons_succ, ha] using normalized_lift F E (Fin.cons r a)
  | zero =>
    intro r
    exact ⟨0, (map_zero (onLabels F E n)).trans (smul_zero _).symm⟩
  | add y z _ _ hy hz =>
    intro r
    obtain ⟨a, ha⟩ := hy r
    obtain ⟨b, hb⟩ := hz r
    exact ⟨a+b, (map_add (onLabels F E n) a.val b.val).trans
      ((congrArg₂ (· + ·) ha hb).trans (smul_add _ _ _).symm)⟩
  | smul c y _ hy =>
    intro r
    rw [smul_smul]
    exact hy _

end Masullo.ADII.Scholze.SpecialComparison
