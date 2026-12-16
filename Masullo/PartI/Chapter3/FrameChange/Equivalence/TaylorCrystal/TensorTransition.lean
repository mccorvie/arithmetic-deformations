module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorSection
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange

/-! Complete I.3.5.6.1. The tensor product is compatible with the
localization maps at consecutive orders. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.TensorSection
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  (M N : ModuleCat.{0} A)

local notation "P" => ModuleCat.of A (M ⊗[A] N)

theorem combine_change (k : B →ₐ[A] C) (x : B ⊗[A] M) (y : B ⊗[A] N) :
    k.toLinearMap.rTensor (M ⊗[A] N) (combine M N B x y) =
      combine M N C (k.toLinearMap.rTensor M x) (k.toLinearMap.rTensor N y) := by
  let a := algebraMap A B
  let b := algebraMap A C
  have hk : k.toRingHom.comp a = b := RingHom.ext k.commutes
  have h (Q : ModuleCat.{0} A) (x : B ⊗[A] Q) :
      moved a k.toRingHom hk Q ((tensorIso a rfl Q).hom x) =
        (tensorIso b rfl Q).hom (k.toLinearMap.rTensor Q x) :=
    tensor_change Q rfl rfl k hk x
  have he := moved_mul M N a k.toRingHom hk ((tensorIso a rfl M).hom x) ((tensorIso a rfl N).hom y)
  rw [mul_tensor M N a rfl,h,h,h,mul_tensor M N b rfl] at he
  exact (ModuleCat.mono_iff_injective (tensorIso b rfl P).hom).mp inferInstance he

end Masullo.ADII.Scholze.TaylorCrystal.TensorSection
