module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Rows

/-! Complete II.3.8.4.1. Perfection leaves the two-term Artin–Schreier complex
unchanged up to quasi-isomorphism, even with nilpotents. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (s : A →+ A) (t : B →+ B) (f : A →+ B)

private theorem kernel_sum (comm : ∀ a, f (s a) = t (f a)) (n : ℕ) (x : A)
    (hx : f x = 0) (h : s^[n] x = 0) :
    ∃ z, f z = 0 ∧ x = z - s z := by
  induction n generalizing x with
  | zero => exact ⟨0,map_zero _,by rw [show x = 0 from h,map_zero,sub_zero]⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih (s x) (by rw [comm,hx,map_zero]) h
    exact ⟨x+z,by rw [map_add,hx,hz,add_zero],by rw [map_add,he]; abel⟩

private theorem lift_cokernel (n : ℕ) (x : A) (y : B) (h : t^[n] y = f x) :
    ∃ z, y = f x + (z - t z) := by
  induction n generalizing y with
  | zero => exact ⟨0,by rw [map_zero,sub_zero,add_zero];exact h⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (t y) h
    exact ⟨y+z,by rw [map_add,hz]; abel⟩

private theorem lift_image (comm : ∀ a, f (s a) = t (f a)) (n : ℕ) (x : A) (y : B)
    (he : f x = y - t y) (h : ∃ z, t^[n] y = f z) : ∃ z, y = f z := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (s x) (t y) (by rw [comm,he,map_sub]) h
    exact ⟨x+z,by rw [map_add,he,← hz,sub_add_cancel]⟩

/-- Elementwise direct-limit criterion. No uniform bound on the exponents is needed. -/
theorem row_of_iterates (comm : ∀ a, f (s a) = t (f a))
    (image : ∀ y, ∃ n : ℕ, ∃ x, t^[n] y = f x)
    (kernel : ∀ x, f x = 0 → ∃ n : ℕ, s^[n] x = 0) :
    Row (fun x => x - s x) (fun y => y - t y) f := by
  constructor
  · intro y
    obtain ⟨n,x,h⟩ := image y
    exact ⟨x,lift_cokernel t f n x y h⟩
  · intro x y he
    obtain ⟨n,hn⟩ := image y
    obtain ⟨z,rfl⟩ := lift_image s t f comm n x y he hn
    have hz : f (x - (z - s z)) = 0 := by rw [map_sub,map_sub,comm,he,sub_self]
    obtain ⟨m,hm⟩ := kernel _ hz
    obtain ⟨w,hw,hw'⟩ := kernel_sum s t f comm m _ hz hm
    exact ⟨z+w,by rw [map_add,show x = w - s w + (z - s z) from sub_eq_iff_eq_add.mp hw']; abel,
      by rw [map_add,hw,add_zero]⟩
  · intro x he hx
    obtain ⟨m,hm⟩ := kernel x hx
    exact (Function.iterate_fixed (sub_eq_zero.mp he).symm m).symm.trans hm

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
