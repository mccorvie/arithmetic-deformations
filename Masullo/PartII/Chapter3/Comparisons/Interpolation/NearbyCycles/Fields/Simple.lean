module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! Complete II.3.8.4.1. Simplicity of the degree-zero mod-p coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Fields
open CategoryTheory Category Limits
attribute [local instance] HasDerivedCategory.standard
universe u
variable (p : ℕ) [Fact p.Prime]


private theorem isIso_end
    (a : AddCommGrpCat.of (ULift.{u} (ZMod p)) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod p)))
    (ha : a ≠ 0) : IsIso a := by
  let b : ZMod p →+ ZMod p := AddEquiv.ulift.toAddMonoidHom.comp
    (a.hom.comp AddEquiv.ulift.symm.toAddMonoidHom)
  have hb (x : ZMod p) : b x = x * b 1 := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    simpa only [zsmul_eq_mul, mul_one] using map_zsmul b n 1
  have hn : b 1 ≠ 0 := by
    intro h
    apply ha
    ext ⟨x⟩
    exact (hb x).trans (by rw [h, mul_zero]; rfl)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x⟩ ⟨y⟩ h
  have eq : b x = b y := congrArg ULift.down h
  rw [hb x, hb y] at eq
  exact congrArg ULift.up (mul_right_cancel₀ hn eq)

/-- A nonzero arrow between two copies of the derived point coefficients
is an isomorphism. -/
public theorem isIso_of_ne_zero {X Y : DerivedCategory AddCommGrpCat.{u}}
    (i : X ≅ (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u} (ZMod p))))
    (j : Y ≅ (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u} (ZMod p))))
    (f : X ⟶ Y) (hf : f ≠ 0) : IsIso f := by
  let S := DerivedCategory.singleFunctor AddCommGrpCat.{u} 0
  obtain ⟨a, ha⟩ := S.map_surjective (i.inv ≫ f ≫ j.hom)
  have : a ≠ 0 := by
    intro h
    rw [h, Functor.map_zero] at ha
    apply hf
    rw [← cancel_epi i.inv, ← cancel_mono j.hom, assoc, ← ha, comp_zero, zero_comp]
  have := isIso_end p a this
  have h := S.map_isIso a
  rw [ha, isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Fields
