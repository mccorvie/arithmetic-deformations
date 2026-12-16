module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Diagram
public import Mathlib.FieldTheory.Perfect

/-! Complete II.3.8.4.1. Inverse Frobenius on the direct limit, including the zero ring. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory PrimeComparison.ArtinSchreier
universe u

namespace Sequence
variable {A : Type u} [CommRing A] (s : A →+* A)

/-- The inverse to the action of the transition endomorphism on its direct limit. -/
@[expose] def shift : limit s →+* limit s :=
  Ring.DirectLimit.lift (fun _ : ℕ => A) (fun i j h => step s i j h) (limit s)
    (fun i => insert s (i+1)) (fun i j hij x => by
      have ht := insert_step s (Nat.add_le_add_right hij 1) x
      rw [step_apply,Nat.add_sub_add_right] at ht
      rw [step_apply]
      exact ht)

theorem shift_insert (i : ℕ) (x : A) : shift s (insert s i x) = insert s (i+1) x := by
  unfold shift insert
  erw [Ring.DirectLimit.lift_of]

end Sequence

variable (p : Nat.Primes) (A : CommRingCat.{u})

/-- The explicit inverse Frobenius on the pointwise perfection. -/
@[expose] def root : (ring p).obj A →+* (ring p).obj A :=
  Sequence.shift (frob p A)

theorem root_stage (i : ℕ) (x : (modPrime p).obj A) :
    root p A (((stage p i).app A).hom x) = ((stage p (i+1)).app A).hom x :=
  Sequence.shift_insert (frob p A) i x

theorem root_pow (y : (ring p).obj A) : root p A (y ^ p.val) = y := by
  obtain ⟨i,x,rfl⟩ := stage_surjective p A y
  rw [← map_pow,root_stage,stage_step]

theorem pow_root (y : (ring p).obj A) : root p A y ^ p.val = y :=
  (map_pow (root p A) y p.val).symm.trans (root_pow p A y)

/-- Bijectivity holds also when the reduction is the zero ring. -/
theorem bijective_power : Function.Bijective (fun x : (ring p).obj A => x ^ p.val) :=
  ⟨Function.LeftInverse.injective (g := root p A) (root_pow p A),
    Function.RightInverse.surjective (g := root p A) (pow_root p A)⟩

theorem perfectRing : PerfectRing ((ring p).obj A) p.val :=
  ⟨bijective_power p A⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
