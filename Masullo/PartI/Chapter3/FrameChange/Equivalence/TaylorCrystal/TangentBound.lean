module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogEval
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Complete I.3.5.7. The denominator of a finite logarithm after
evaluation is bounded uniformly in the input. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
variable {A L C : Type} [CommRing L] [CommRing C] (p : ℕ) (j : L →+* C)

@[expose] def Uniform (u : A → C) : Prop := ∃ n : ℕ, ∀ z, ∃ y, (p : C)^n * u z = j y

namespace Uniform
variable {p j} {u v : A → C}

theorem add (hu : Uniform p j u) (hv : Uniform p j v) :
    Uniform p j (fun z => u z + v z) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,hm⟩ := hv
  refine ⟨n+m,fun z => ?_⟩
  obtain ⟨x,hx⟩ := hn z
  obtain ⟨y,hy⟩ := hm z
  refine ⟨(p : L)^m*x + (p : L)^n*y,?_⟩
  rw [mul_add,pow_add,mul_assoc _ _ (v z),hy,mul_comm ((p : C)^n),mul_assoc,hx,
    map_add,map_mul,map_mul,map_pow,map_pow,map_natCast]

theorem sum {ι : Type} (s : Finset ι) (f : ι → A → C)
    (h : ∀ i, Uniform p j (f i)) : Uniform p j (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun z => ⟨0,by simp only [Finset.sum_empty,mul_zero,map_zero]⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [Algebra L C] [IsLocalization.Away (p : L) C]
local notation "ι" => algebraMap L C

theorem mul (hu : Uniform p ι u) (c : C) : Uniform p ι (fun z => c * u z) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj (p : L) c
  rw [map_natCast,mul_comm] at hb
  refine ⟨m+n,fun z => ?_⟩
  obtain ⟨x,hx⟩ := hn z
  exact ⟨b*x,by rw [pow_add,mul_mul_mul_comm,hb,hx,map_mul]⟩

theorem eval {m : ℕ} (P : LogData m C) {B : Type} [CommRing B]
    (f : B →+* C) (hf : Uniform p ι f) (x : B) (T : B →+ B) :
    Uniform p ι (P.eval f.toAddMonoidHom x T) := by
  simp only [show ⇑(P.eval f.toAddMonoidHom x T) = _ from
    funext (P.eval_apply f.toAddMonoidHom x T),smul_eq_mul]
  apply mul
  apply sum
  intro i
  apply mul
  obtain ⟨n,hn⟩ := hf
  exact ⟨n,fun z => hn _⟩

end Uniform
end Masullo.ADII.Scholze.TaylorCrystal
