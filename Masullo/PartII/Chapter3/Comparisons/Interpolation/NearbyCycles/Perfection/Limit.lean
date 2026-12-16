module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Iterates
public import Mathlib.Algebra.Colimit.Ring

/-! Complete II.3.8.4.1. The sequential direct limit of a ring under an endomorphism.
The endomorphism can have kernel, and the ring can be zero. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory
universe u

namespace Sequence
variable {A B : Type u} [CommRing A] [CommRing B] (s : A →+* A) (t : B →+* B)

@[expose] def step (i j : ℕ) (_ : i ≤ j) : A →+* A := s ^ (j-i)

theorem step_apply (i j : ℕ) (h : i ≤ j) (x : A) :
    step s i j h x = s^[j-i] x := by rw [step,RingHom.coe_pow]

private theorem directed :
    DirectedSystem (fun _ : ℕ => A) (fun i j h => ⇑(step s i j h)) where
  map_self i x := by rw [step_apply,Nat.sub_self];rfl
  map_map k j i hij hjk x := by
    rw [step_apply,step_apply,step_apply,← Function.iterate_add_apply,
      show k-j+(j-i) = k-i by lia]

/-- The actual colimit ring, bundled to insulate the cosimplicial constructions. -/
@[expose] def limit : CommRingCat.{u} :=
  CommRingCat.of (Ring.DirectLimit (fun _ : ℕ => A) (fun i j h => step s i j h))

@[expose] def insert (i : ℕ) : A →+* limit s :=
  Ring.DirectLimit.of (fun _ : ℕ => A) (fun i j h => step s i j h) i

theorem exists_insert (x : limit s) : ∃ i y, insert s i y = x :=
  Ring.DirectLimit.exists_of (G := fun _ : ℕ => A) (f := fun i j h => step s i j h) x

theorem insert_step {i j : ℕ} (h : i ≤ j) (x : A) :
    insert s j (step s i j h x) = insert s i x :=
  Ring.DirectLimit.of_f (G := fun _ : ℕ => A) (f := fun i j h => step s i j h) h x

theorem kernel (x : A) (h : insert s 0 x = 0) : ∃ n : ℕ, s^[n] x = 0 := by
  have := directed s
  obtain ⟨j,hj,hx⟩ := Ring.DirectLimit.of.zero_exact (G := fun _ : ℕ => A) (f' := step s) h
  exact ⟨j,by simpa only [step_apply,Nat.sub_zero] using hx⟩

/-- The map on colimits induced by an equivariant ring homomorphism. -/
@[expose] def map (f : A →+* B) (h : ∀ x, f (s x) = t (f x)) : limit s →+* limit t :=
  Ring.DirectLimit.lift (fun _ : ℕ => A) (fun i j e => step s i j e) (limit t)
    (fun i => (insert t i).comp f) (fun i j hij x => by
      have hc : Function.Semiconj f s t := h
      rw [RingHom.comp_apply,RingHom.comp_apply,step_apply,hc.iterate_right (j-i) x,
        ← step_apply t i j hij,insert_step])

theorem map_insert (f : A →+* B) (h : ∀ x, f (s x) = t (f x)) (i : ℕ) (x : A) :
    map s t f h (insert s i x) = insert t i (f x) := by
  unfold map insert
  erw [Ring.DirectLimit.lift_of]
  rfl

/-- Enough inverse iterates exist in the colimit by construction. -/
theorem image (r : limit s →+* limit s)
    (h : ∀ i x, r (insert s i x) = insert s i (s x)) (y : limit s) :
    ∃ n : ℕ, ∃ x, r^[n] y = insert s 0 x := by
  obtain ⟨i,x,rfl⟩ := exists_insert s y
  have hc : Function.Semiconj (insert s i) s r := fun a => (h i a).symm
  refine ⟨i,x,(hc.iterate_right i x).symm.trans ?_⟩
  simpa only [step_apply,Nat.sub_zero] using insert_step s (Nat.zero_le i) x

end Sequence
end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
