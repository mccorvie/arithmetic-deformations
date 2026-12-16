module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Completion
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import Mathlib.Algebra.Homology.Linear

/-!
# Detecting derived p-equivalences on strict diagrams

For a map inverted by completion, multiplication by p is invertible on
its cone. We apply this criterion in the derived category of diagrams
before applying the derived limit. This uses only evaluation of one
distinguished triangle, with no choice of lifts of vertex isomorphisms.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {A : Type u} [CommRing A] (p : ℕ)
local notation "P" => Ideal.span {(p : A)}
local notation "F" => completionFunctor P (Submodule.fg_span_singleton _)
local notation "η" => completionUnit P (Submodule.fg_span_singleton _)
local notation "D" => DerivedCategory (ModuleCat A)

section Reflection

private theorem completion_test (X Y : D) (hY : IsDerivedComplete P Y) :
    Function.Bijective (fun g : (F).obj X ⟶ Y => (η).app X ≫ g) := by
  have h : (P).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators P h).val
  rw [(completionGenerators P h).property] at H
  exact H.2 X Y hY

private theorem complete_image (X : D) : IsDerivedComplete P ((F).obj X) := by
  have h : (P).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators P h).val
  rw [(completionGenerators P h).property] at H
  exact H.1 X

/-- Completion inverts a map exactly when precomposition is bijective
against every derived p-complete target. -/
public theorem pCompletion_map_iff {X Y : D} (g : X ⟶ Y) :
    IsIso ((F).map g) ↔ ∀ W : D, IsDerivedComplete P W →
      Function.Bijective (fun k : Y ⟶ W => g ≫ k) := by
  have test (W : D) (hW : IsDerivedComplete P W) :
      Function.Bijective (fun k : (F).obj Y ⟶ W => (F).map g ≫ k) ↔
        Function.Bijective (fun k : Y ⟶ W => g ≫ k) := by
    rw [← Function.Bijective.of_comp_iff' (completion_test p X W hW),
      ← Function.Bijective.of_comp_iff (completion_test p Y W hW) (f := fun k : Y ⟶ W => g ≫ k)]
    apply iff_of_eq
    apply congrArg Function.Bijective
    funext k
    dsimp only [Function.comp_apply]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ k) ((η).naturality g).symm
  constructor
  · intro hg W hW
    exact (test W hW).mp ((isIso_iff_coyoneda_map_bijective _).mp hg W)
  · intro h
    have t (W : D) (hW : IsDerivedComplete P W) := (test W hW).mpr (h W hW)
    obtain ⟨k, hk : (F).map g ≫ _ = 𝟙 _⟩ := (t _ (complete_image p X)).surjective (𝟙 _)
    refine ⟨k, hk, (t _ (complete_image p Y)).injective ?_⟩
    rw [← Category.assoc, hk, Category.id_comp, Category.comp_id]

private theorem cone_orthogonal {T : Triangle D} (hT : T ∈ distTriang D)
    (hi : IsIso ((F).map T.mor₁)) {W : D} (hW : IsDerivedComplete P W) (x : T.obj₃ ⟶ W) :
    x = 0 := by
  have test := (pCompletion_map_iff p T.mor₁).mp hi
  have h₂ : T.mor₂ ≫ x = 0 := by
    apply (test W hW).injective
    change T.mor₁ ≫ T.mor₂ ≫ x = T.mor₁ ≫ 0
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp, comp_zero]
  obtain ⟨v, hv⟩ := T.yoneda_exact₃ hT x h₂
  let a := (shiftEquiv D (1 : ℤ)).toAdjunction
  obtain ⟨w, hw⟩ := (test _ (isDerivedComplete_shift P hW (-(1 : ℤ)))).surjective
    (a.homEquiv T.obj₁ W v)
  have h : v = T.mor₁⟦(1 : ℤ)⟧' ≫ (a.homEquiv T.obj₂ W).symm w := by
    apply (a.homEquiv T.obj₁ W).injective
    exact hw.symm.trans ((congrArg (T.mor₁ ≫ ·)
      ((a.homEquiv T.obj₂ W).apply_symm_apply w).symm).trans
        (a.homEquiv_naturality_left _ _).symm)
  rw [hv, h, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

-- The scalar on its own cone has square zero by exactness at the cone.
private theorem scalar_cone_complete {Z W : D} (g : Z ⟶ W) (h : W ⟶ Z⟦(1 : ℤ)⟧)
    (ht : Triangle.mk ((p : A) • 𝟙 Z) g h ∈ distTriang D) :
    IsDerivedComplete P W := by
  have hg : g ≫ ((p : A) • 𝟙 W) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp g, ← Linear.smul_comp]
    exact comp_distTriang_mor_zero₁₂ _ ht
  have hh : ((p : A) • 𝟙 W) ≫ h = 0 := by
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id h, ← Linear.comp_smul,
      ← (shiftFunctor D (1 : ℤ)).map_id, ← Functor.map_smul]
    exact comp_distTriang_mor_zero₃₁ _ ht
  obtain ⟨k, hk : (p : A) • 𝟙 W = h ≫ _⟩ := Triangle.yoneda_exact₃ _ ht _ hg
  have hs : ((p : A) • 𝟙 W) ≫ ((p : A) • 𝟙 W) = 0 := by
    exact (congrArg (((p : A) • 𝟙 W) ≫ ·) hk).trans
      (by rw [← Category.assoc, hh, zero_comp])
  intro r hr
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hr
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, End.ext ?_⟩
  rw [pow_two]
  change (((p : A) * b) • 𝟙 W) ≫ (((p : A) * b) • 𝟙 W) = 0
  rw [mul_comm, mul_smul, Linear.smul_comp, Linear.comp_smul, hs, smul_zero, smul_zero]

/-- A map inverted by derived completion has uniquely p-divisible cone. -/
public theorem cone_invertible {T : Triangle D} (hT : T ∈ distTriang D)
    (hi : IsIso ((F).map T.mor₁)) : IsIso (p • 𝟙 T.obj₃) := by
  rw [← Nat.cast_smul_eq_nsmul A]
  obtain ⟨W, g, h, ht⟩ := distinguished_cocone_triangle ((p : A) • 𝟙 T.obj₃)
  have hg := cone_orthogonal p hT hi (scalar_cone_complete p g h ht) g
  obtain ⟨v, hv : 𝟙 _ = _ ≫ ((p : A) • 𝟙 T.obj₃)⟩ :=
    Triangle.coyoneda_exact₂ _ ht (𝟙 _) (by exact (Category.id_comp g).trans hg)
  refine ⟨v, ?_, hv.symm⟩
  rw [Linear.smul_comp, Category.id_comp]
  simpa only [Linear.comp_smul, Category.comp_id] using hv.symm

end Reflection

end Masullo.ADIV.Interpolation.HodgeTateSpectral
