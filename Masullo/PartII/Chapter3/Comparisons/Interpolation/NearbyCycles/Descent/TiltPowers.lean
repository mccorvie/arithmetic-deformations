module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurPrimitive

/-! Complete II.3.8.4.1. Inverting Frobenius on tensor powers,
including a tensor product that is the zero ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct
variable {p : ℕ} {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]

/-- Each p-power acts by a ring equivalence. This formulation includes
the zero ring, where a characteristic-p instance need not be available. -/
@[expose] public def Powers (p : ℕ) (A : Type u) [CommRing A] : Prop :=
  ∀ k : ℕ, ∃ e : A ≃+* A, ∀ x, e x = x ^ p^k

/-- Perfect rings provide the required Frobenius equivalences. -/
public theorem of_perfect (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]
    [CharP A p] [PerfectRing A p] : Powers p A :=
  fun k ↦ ⟨iterateFrobeniusEquiv A p k, fun _ ↦ iterateFrobeniusEquiv_def ..⟩

private theorem inverse {k : ℕ} (e : R ≃+* R) (g : A ≃+* A)
    (he : ∀ x, e x = x ^ p^k) (hg : ∀ x, g x = x ^ p^k) (f : R →+* A) :
    g.symm.toRingHom.comp f = f.comp e.symm.toRingHom := by
  refine RingHom.ext fun x ↦ g.injective ?_
  change g (g.symm (f x)) = g (f (e.symm x))
  rw [RingEquiv.apply_symm_apply, hg, ← map_pow, ← he, RingEquiv.apply_symm_apply]

variable [Algebra R A] [Algebra R S]

/-- The inverse on pure tensors takes roots in both factors. The
coefficient relation follows from uniqueness of roots in the factors. -/
public theorem Powers.tensor [hp : Fact p.Prime] (h : (p : R) = 0)
    (hR : Powers p R) (hA : Powers p A) (hS : Powers p S) : Powers p (A ⊗[R] S) := by
  intro k
  rcases subsingleton_or_nontrivial (A ⊗[R] S) with ht | ht
  · exact ⟨RingEquiv.refl _, fun _ ↦ Subsingleton.elim _ _⟩
  let : CharP (A ⊗[R] S) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap R (A ⊗[R] S)), h, map_zero])
  obtain ⟨e, he⟩ := hR k
  obtain ⟨g, hg⟩ := hA k
  obtain ⟨j, hj⟩ := hS k
  let a := mapRingHom e.symm.toRingHom g.symm.toRingHom j.symm.toRingHom
    (inverse e g he hg (algebraMap R A)) (inverse e j he hj (algebraMap R S))
  have ha (x : A ⊗[R] S) : a x ^ p^k = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, add_pow_char_pow, hx, hy]
    | tmul x y =>
      unfold a
      rw [mapRingHom_tmul, tmul_pow, ← hg, ← hj]
      exact congrArg₂ (fun u v ↦ u ⊗ₜ[R] v) (g.apply_symm_apply x) (j.apply_symm_apply y)
  let f := iterateFrobenius (A ⊗[R] S) p k
  have hf (x : A ⊗[R] S) : a (f x) = x := by
    rw [show f x = x ^ p^k from iterateFrobenius_def .., map_pow, ha]
  exact ⟨RingEquiv.ofBijective f ⟨Function.LeftInverse.injective hf,
    Function.RightInverse.surjective (g := a) (fun x ↦ ha x)⟩, fun _ ↦ iterateFrobenius_def ..⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
