module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-! Complete II.3.8.4.1. Passing from vanishing of Ext to vanishing of higher
derived functors of sections by dimension shifting. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
open CategoryTheory Abelian Limits
open Stacks.Cohomology.RightDerivedDelta
universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  (P : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive] [PreservesFiniteLimits G]

private theorem surj {S : ShortComplex C} (h : S.ShortExact) (n : ℕ)
    (hz : Subsingleton (Ext.{w} P S.X₁ (n+1))) (x : Ext.{w} P S.X₃ n) :
    ∃ y : Ext.{w} P S.X₂ n, y.comp (Ext.mk₀ S.g) (add_zero n) = x :=
  Ext.covariant_sequence_exact₃ P h x (n₁ := n+1) rfl (hz.elim _ _)

private theorem reduce {S : ShortComplex C} (h : S.ShortExact) [Injective S.X₂]
    (n : ℕ) (hz : Subsingleton (Ext.{w} P S.X₁ (n+1+1))) :
    Subsingleton (Ext.{w} P S.X₃ (n+1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y,rfl⟩ := surj P h _ hz x
  rw [Ext.eq_zero_of_injective y, Ext.zero_comp]

private theorem epi_zero
    (e : ∀ X, Ext.{w} P X 0 ≃+ G.obj X)
    (he : ∀ {X Y} (f : X ⟶ Y) (x : Ext.{w} P X 0),
      G.map f (e X x) = e Y (x.comp (Ext.mk₀ f) (add_zero 0)))
    {S : ShortComplex C} (h : S.ShortExact) (hz : Subsingleton (Ext.{w} P S.X₁ 1)) :
    Epi ((G.rightDerived 0).map S.g) := by
  have : Epi (G.map S.g) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨z,rfl⟩ := (e S.X₃).surjective y
    obtain ⟨x,rfl⟩ := surj P h 0 hz z
    exact ⟨e S.X₂ x,he S.g x⟩
  exact epi_of_epi_fac (G.rightDerivedZeroIsoSelf.inv.naturality S.g).symm

/-- Vanishing in one positive degree suffices, via the natural degree-zero
identification and the two long exact sequences. -/
theorem derived_of_ext
    (e : ∀ X, Ext.{w} P X 0 ≃+ G.obj X)
    (he : ∀ {X Y} (f : X ⟶ Y) (x : Ext.{w} P X 0),
      G.map f (e X x) = e Y (x.comp (Ext.mk₀ f) (add_zero 0)))
    (n : ℕ) (X : C) (hx : Subsingleton (Ext.{w} P X (n+1))) :
    IsZero ((G.rightDerived (n+1)).obj X) := by
  induction n generalizing X with
  | _ =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι X))
    have h : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι X))
        mono_f := inferInstanceAs (Mono (Injective.ι X)) }
    have : Injective S.X₂ := Injective.injective_under X
    first
    | exact isZero_rightDerived_succ_X₁_of_epi h G 0 (epi_zero P G e he h hx)
        (G.isZero_rightDerived_obj_injective_succ _ _)
    | apply isZero_rightDerived_succ_X₁_of_injective h G
      exact (by solve_by_elim [reduce P h])

end Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
