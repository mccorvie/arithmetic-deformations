module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentBound
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Tangent
public import Mathlib.RingTheory.Derivation.Basic

/-! Complete I.3.5.7. The Jacobian sum and the ordinary derivative both
satisfy the boundedness condition for tangent uniqueness. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Tangent
variable {A C L : Type} [CommRing A] [CommRing C] [CommRing L]
  {d : ℕ} {f : A →+* C} (u : Tangent f) (v : Fin d → Tangent f) (a : Fin d → C)

def total : Tangent f where
  d := u.d + ∑ i, a i • (v i).d
  rule x y := by
    simp only [AddMonoidHom.add_apply,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,
      smul_eq_mul,Tangent.rule,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem total_apply (x : A) :
    (total u v a).d x = u.d x + ∑ i, a i * (v i).d x := by
  simp only [total,AddMonoidHom.add_apply,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,
    smul_eq_mul]

variable (f) (δ : Derivation ℤ C C)

@[expose] def after : Tangent f where
  d := δ.toLinearMap.toAddMonoidHom.comp f.toAddMonoidHom
  rule x y := by
    change δ (f (x*y)) = f x * δ (f y) + δ (f x) * f y
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (f y)]

variable {p : ℕ} [Algebra L C]
local notation "ι" => algebraMap L C

theorem after_bound (hf : Uniform p ι f) (hd : ∀ y, ∃ w, δ (ι y) = ι w) :
    Uniform p ι (after f δ).d := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n,fun z => ?_⟩
  obtain ⟨b,hb⟩ := hn z
  obtain ⟨c,hc⟩ := hd b
  have hh : δ ((p : C)^n) = 0 := by
    rw [← Nat.cast_pow,Derivation.map_natCast]
  rw [← hb,Derivation.leibniz,hh,smul_zero,add_zero] at hc
  exact ⟨c,hc⟩

variable {f}
theorem total_bound [IsLocalization.Away (p : L) C]
    (hu : Uniform p ι u.d) (hv : ∀ i, Uniform p ι (v i).d) :
    Uniform p ι (total u v a).d := by
  rw [show ⇑(total u v a).d = _ from funext (total_apply u v a)]
  exact hu.add (Uniform.sum _ _ fun i => (hv i).mul (a i))

end Masullo.ADII.Scholze.TaylorCrystal.Tangent
