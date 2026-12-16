module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Scalars
import Mathlib.Algebra.Regular.SMul

/-! Complete I.3.5.7. Integral Jackson quotient on a module generated
by a prescribed family of sections. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B]

theorem gen_induct (f : A →+* B) (M : ModuleCat.{0} A) (P : (extendScalars f).obj M → Prop)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (a : B) (v : M), P (a • gen f M v))
    (x : (extendScalars f).obj M) : P x := by
  let := f.toAlgebra
  let e := tensorIso f rfl M
  obtain ⟨x,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2 x
  change P (e.hom (show B ⊗[A] M from x))
  induction (show B ⊗[A] M from x) using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul a v => rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,tensorIso_gen]; exact hs a v

theorem quotient_exists (f : A →+* B) (M : ModuleCat.{0} A)
    (σ : B →+* B) (s : B) (D : B →+ B) (T : (extendScalars f).obj M →+ (extendScalars f).obj M)
    (hs : IsSMulRegular ((extendScalars f).obj M) s)
    (hd : ∀ a, s * D a = σ a - a)
    (ht : ∀ a x, T (a • x) = σ a • T x)
    (hg : ∀ x : M, ∃ y, T (gen f M x) - gen f M x = s • y) :
    ∃ U : (extendScalars f).obj M →+ (extendScalars f).obj M,
      (∀ x, s • U x = T x - x) ∧ (∀ a x, U (a • x) = D a • x + σ a • U x) := by
  have he (a : B) (x y : (extendScalars f).obj M) (h : T x - x = s • y) :
      T (a • x) - a • x = s • (D a • x + σ a • y) := by
    rw [ht,smul_add,← mul_smul,hd,sub_smul,smul_comm s,← h,smul_sub]
    abel
  have hv (x : (extendScalars f).obj M) : ∃ y, T x - x = s • y := by
    apply gen_induct f M (fun x => ∃ y, T x - x = s • y) _ _ x
    · rintro a b ⟨y,hy⟩ ⟨z,hz⟩
      exact ⟨y+z,by rw [map_add,add_sub_add_comm,hy,hz,smul_add]⟩
    · intro a v
      obtain ⟨y,hy⟩ := hg v
      exact ⟨_,he a _ y hy⟩
  choose u hu using hv
  let U : (extendScalars f).obj M →+ (extendScalars f).obj M :=
    { toFun := u
      map_zero' := hs (by change s • u 0 = s • (0 : (extendScalars f).obj M)
                          rw [← hu,map_zero,sub_zero,smul_zero])
      map_add' x y := hs (by change s • u (x+y) = s • (u x + u y)
                             rw [smul_add,← hu,← hu,← hu,map_add,add_sub_add_comm]) }
  exact ⟨U,fun x => (hu x).symm,fun a x => hs ((hu _).symm.trans (he _ _ _ (hu x)))⟩

end Masullo.ADII.Scholze.TaylorCrystal
