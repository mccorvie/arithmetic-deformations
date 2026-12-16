module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechInjective

/-! Complete II.3.8.4.1. Correcting a lifted cocycle and passing
positive Čech exactness through an objectwise quotient. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

variable {A I B : C ⥤ AddCommGrpCat.{u+1}} (i : A ⟶ I) (g : I ⟶ B)

/-- The obstruction to lifting a cocycle that already lifts as a
cochain is a positive Čech class with values in the kernel. -/
public theorem PowersOf.correct (hi : ∀ Z, Function.Injective (i.app Z))
    (he : ∀ Z, Function.Exact (i.app Z) (g.app Z))
    (h : D.Positive A) (n : ℕ) (v : I.obj (D.obj n))
    (hv : D.diff B n (g.app _ v) = 0) :
    ∃ w : I.obj (D.obj n), D.diff I n w = 0 ∧ g.app _ w = g.app _ v := by
  rw [← D.diff_map] at hv
  obtain ⟨t, ht⟩ := (he _ _).mp hv
  have h₁ : D.diff A (n+1) t = 0 := by
    apply hi _
    rw [D.diff_map, ht, D.diff_diff]
    exact (map_zero (i.app _).hom).symm
  obtain ⟨s, hs⟩ := (h n t).mp h₁
  refine ⟨v - i.app _ s, ?_, ?_⟩
  · rw [map_sub, ← D.diff_map, hs, ht, sub_self]
  · have hz := (he _ (i.app _ s)).mpr ⟨s, rfl⟩
    change (g.app _).hom (v - i.app _ s) = _
    rw [map_sub]
    exact (congrArg (g.app _ v - ·) hz).trans (sub_zero _)

/-- Positive exactness descends to an objectwise quotient if the
kernel and the middle presheaf have positive exactness. -/
public theorem PowersOf.quotient (hi : ∀ Z, Function.Injective (i.app Z))
    (he : ∀ Z, Function.Exact (i.app Z) (g.app Z))
    (hg : ∀ Z, Function.Surjective (g.app Z))
    (ha : D.Positive A) (hI : D.Positive I) : D.Positive B := by
  intro n z
  constructor
  · intro hz
    obtain ⟨v, rfl⟩ := hg _ z
    obtain ⟨w, hw, hw'⟩ := D.correct i g hi he ha (n+1) v hz
    obtain ⟨u, hu⟩ := (hI n w).mp hw
    refine ⟨g.app _ u, ?_⟩
    rw [← D.diff_map, hu, hw']
  · rintro ⟨u, rfl⟩
    exact D.diff_diff _ _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
