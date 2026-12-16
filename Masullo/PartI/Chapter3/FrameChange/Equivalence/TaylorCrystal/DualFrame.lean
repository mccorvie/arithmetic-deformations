module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Complete I.3.5.6.1. Descent by a split coefficient map and dual generators. -/

noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

variable {A B N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- Generators modulo an ideal in the Jacobson radical generate a finite module. -/
public theorem span_top_of_mod [Module.Finite B N] (J : Ideal B) (hJ : J ≤ Ring.jacobson B)
    (X : Set N) (h : ∀ x : N, ∃ y ∈ Submodule.span B X,
        x - y ∈ J • (⊤ : Submodule B N)) : Submodule.span B X = ⊤ := by
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ
  intro x _
  obtain ⟨y, hy, hx⟩ := h x
  exact Submodule.mem_sup.mpr ⟨y, hy, x-y, hx, add_sub_cancel _ _⟩

section Span
variable (ρ : B →ₗ[A] A) (X : Submodule A N) (Y : Submodule A (Module.Dual B N))

private theorem retract_mul (b c : B) (hc : c ∈ Set.range (algebraMap A B)) :
    algebraMap A B (ρ (b * c)) = algebraMap A B (ρ b) * c := by
  obtain ⟨a, rfl⟩ := hc
  rw [mul_comm b, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, mul_comm]

private theorem retract_single (hρ : ρ 1 = 1) {c : B} (hc : c ∈ Set.range (algebraMap A B)) :
    algebraMap A B (ρ c) = c := by
  simpa only [one_mul, hρ, map_one] using retract_mul ρ 1 c hc

private theorem lift_coefficient
    (hY : Submodule.span B (Y : Set (Module.Dual B N)) = ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, y x ∈ Set.range (algebraMap A B))
    (f : Module.Dual B N) :
    ∃ g : Module.Dual B N, ∀ x : X, g x = algebraMap A B (ρ (f x)) := by
  have h' : ∀ b : B, ∃ g : Module.Dual B N,
      ∀ x : X, g x = algebraMap A B (ρ (b * f x)) := by
    have hf : f ∈ Submodule.span B (Y : Set (Module.Dual B N)) := hY.symm ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem y hy =>
      intro b
      exact ⟨algebraMap A B (ρ b) • y,
        fun x => (retract_mul ρ b (y x) (h _ x.property y hy)).symm⟩
    | zero => exact fun b => ⟨0, fun x => by simp only [LinearMap.zero_apply, mul_zero, map_zero]⟩
    | add y z _ _ ih ik =>
      intro b
      obtain ⟨g, hg⟩ := ih b
      obtain ⟨g', hg'⟩ := ik b
      exact ⟨g + g', fun x => by rw [LinearMap.add_apply, hg, hg', LinearMap.add_apply,
        mul_add, map_add, map_add]⟩
    | smul a y _ ih =>
      intro b
      simpa only [LinearMap.smul_apply, smul_eq_mul, mul_assoc] using ih (b * a)
  simpa only [one_mul] using h' 1

end Span
section Coordinates
variable (ρ : B →ₗ[A] A) (X : Submodule A N) (Y : Submodule A (Module.Dual B N))
    {ι : Type} [Fintype ι] (v : ι → X)

/-- Applying the coefficient retraction to a frame expansion still gives
the original vector on the descended submodule. -/
private theorem descend_sum (hρ : ρ 1 = 1)
    (hY : Submodule.span B (Y : Set (Module.Dual B N)) = ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, y x ∈ Set.range (algebraMap A B))
    (x : X) (a : ι → B) (ha : ∑ i, a i • (v i : N) = (x : N))
    (sep : ∀ n m : N, (∀ y : Module.Dual B N, y n = y m) → n = m) :
    ∑ i, ρ (a i) • v i = x := by
  apply Subtype.ext
  apply sep
  have H : ∀ y ∈ Y, y ((∑ i, ρ (a i) • v i : X) : N) = y x := by
    intro y hy
    have he := congrArg (fun b => algebraMap A B (ρ b)) (congrArg y ha)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [retract_single ρ hρ (h _ x.property y hy)] at he
    rw [Submodule.coe_sum, map_sum, ← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [SetLike.mk_smul_mk]
    change y (ρ (a i) • (v i : N)) = _
    rw [← IsScalarTower.algebraMap_smul B, map_smul, smul_eq_mul,
      retract_mul ρ (a i) _ (h _ (v i).property y hy)]
  intro y
  have hy : y ∈ Submodule.span B (Y : Set (Module.Dual B N)) := by rw [hY]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact H y hy
  | zero => rfl
  | add y z _ _ ey ez => rw [LinearMap.add_apply, LinearMap.add_apply, ey, ez]
  | smul b y _ ey => rw [LinearMap.smul_apply, LinearMap.smul_apply, ey]

private theorem exists_frame [Module.Finite B N] [Module.Projective B N]
    (hX : Submodule.span B (X : Set N) = ⊤) :
    ∃ (s : Finset N) (v : s → X) (w : s → Module.Dual B N),
      ∀ n : N, ∑ i, w i n • (v i : N) = n := by
  classical
  have fg : (Submodule.span B (X : Set N)).FG := by rw [hX]; exact Module.Finite.fg_top
  obtain ⟨s, hx, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  let u : s → N := fun i => i.val
  have hr : LinearMap.range (Fintype.linearCombination B u) = ⊤ := by
    rw [Fintype.range_linearCombination, show Set.range u = (s : Set N) from
      Subtype.range_coe, ← hs, hX]
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  refine ⟨s, fun i => ⟨i, hx i.property⟩, fun i => (LinearMap.proj i).comp r, fun n => ?_⟩
  exact DFunLike.congr_fun hr n

end Coordinates

private theorem descend_base {ι : Type} [Fintype ι] (X : Submodule A N)
    (v : ι → X) (z : ι → Module.Dual A X) (w : ι → Module.Dual B N)
    (hX : Submodule.span B (X : Set N) = ⊤)
    (hw : ∀ i (x : X), w i x = algebraMap A B (z i x))
    (hz : ∀ x : X, ∑ i, z i x • v i = x) :
    IsBaseChange B X.subtype := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ f
  let g : N →ₗ[B] Q := ∑ i, (w i).smulRight (f (v i))
  have hg : (g.restrictScalars A).comp X.subtype = f := by
    ext x
    change g x = f x
    calc
      g x = ∑ i, z i x • f (v i) := by
        simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, hw,
          IsScalarTower.algebraMap_smul]
      _ = f (∑ i, z i x • v i) := by rw [map_sum]; simp only [map_smul]
      _ = f x := by rw [hz]
  refine ⟨g, hg, fun g' hg' => LinearMap.ext_on hX ?_⟩
  intro n hn
  exact DFunLike.congr_fun (hg'.trans hg.symm) (⟨n,hn⟩ : X)

/-- Descent of a finite projective module along a split coefficient map.
Primal and dual generators need only pair in the base ring. A dual frame
over the larger ring is projected coefficient by coefficient using the
retraction and the dual generators give lifts of its projected functionals. -/
public theorem dual_frame_descent [Module.Finite B N] [Module.Projective B N]
    (ρ : B →ₗ[A] A) (hρ : ρ 1 = 1)
    (X : Submodule A N) (Y : Submodule A (Module.Dual B N))
    (hX : Submodule.span B (X : Set N) = ⊤)
    (hY : Submodule.span B (Y : Set (Module.Dual B N)) = ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, y x ∈ Set.range (algebraMap A B)) :
    Module.Finite A X ∧ Module.Projective A X ∧ IsBaseChange B X.subtype := by
  classical
  obtain ⟨s,v,w,hw⟩ := exists_frame X hX
  have sep (n m : N) (e : ∀ y : Module.Dual B N, y n = y m) : n = m :=
    (hw n).symm.trans ((Finset.sum_congr rfl fun i _ => congrArg
      (fun b : B => b • (v i : N)) (e (w i))).trans (hw m))
  let z : s → Module.Dual A X :=
    fun i => ρ.comp (((w i).restrictScalars A).comp X.subtype)
  have hz (x : X) : ∑ i, z i x • v i = x :=
    descend_sum ρ X Y v hρ hY h x _ (hw x) sep
  let i : X →ₗ[A] (s → A) := LinearMap.pi z
  let r := Fintype.linearCombination A v
  have hr : r.comp i = LinearMap.id := LinearMap.ext hz
  choose w' hw' using fun j => lift_coefficient ρ X Y hY h (w j)
  exact ⟨Module.Finite.of_surjective r (fun x => ⟨i x, hz x⟩), Module.Projective.of_split i r hr,
    descend_base X v z w' hX hw' hz⟩

end Masullo.ADII.Scholze.TaylorCrystal
