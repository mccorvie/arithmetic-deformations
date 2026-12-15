module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Algebra.Defs

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Pass from the boundary test to linear independence in the quotient
of cycles by boundaries, over the closed Adams coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

universe u

section Linear

variable {Z A B C L : Type u} [CommRing Z] [CommRing A] [CommRing B] [CommRing C]
    (a : Z →+* A) (b : Z →+* B) (c : Z →+* C) {m n : ℕ}
    (f : Fin m → A →+* B) (g : Fin n → B →+* C)

/-- The signed sum as a linear differential for the specified compatible
scalar actions on the two degrees. -/
def signed (hf : ∀ i z, f i (a z) = b z) :
    letI := a.toAlgebra
    letI := b.toAlgebra
    A →ₗ[Z] B :=
  letI := a.toAlgebra
  letI := b.toAlgebra
  { toFun := fun x => ∑ i, (-1 : ℤ)^i.val • f i x
    map_add' := fun x y => by simp only [map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := fun z x => by
      change ∑ i, (-1 : ℤ)^i.val • f i (a z * x) = b z * ∑ i, (-1 : ℤ)^i.val • f i x
      simp only [map_mul, hf, Finset.mul_sum, mul_smul_comm] }

theorem signed_apply (hf : ∀ i z, f i (a z) = b z) (x : A) :
    signed a b f hf x = ∑ i, (-1 : ℤ)^i.val • f i x := by
  unfold signed
  rfl

/-- A boundary test gives linearly independent classes in the
quotient of the kernel by the incoming image. -/
theorem independent_classes [Fintype L] (hf : ∀ i z, f i (a z) = b z)
    (hg : ∀ i z, g i (b z) = c z) (x : L → B)
    (closed : ∀ j, ∑ i, (-1 : ℤ)^i.val • g i (x j) = 0)
    (test : ∀ (z : L → Z) (w : A), ∑ j, b (z j) * x j =
      ∑ i, (-1 : ℤ)^i.val • f i w → ∀ j, z j = 0) :
    letI := a.toAlgebra
    letI := b.toAlgebra
    letI := c.toAlgebra
    let K := LinearMap.ker (signed b c g hg)
    let J := (LinearMap.range (signed a b f hf)).comap K.subtype
    ∃ u : L → K, (∀ j, (u j).val = x j) ∧
      LinearIndependent Z (fun j => (Submodule.Quotient.mk (u j) : K ⧸ J)) := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := c.toAlgebra
  let K := LinearMap.ker (signed b c g hg)
  let J := (LinearMap.range (signed a b f hf)).comap K.subtype
  let u : L → K := fun j => ⟨x j, LinearMap.mem_ker.mpr
    ((signed_apply b c g hg _).trans (closed j))⟩
  refine ⟨u,fun _ => rfl,Fintype.linearIndependent_iff.mpr ?_⟩
  intro z hz
  have H : J.mkQ (∑ j, z j • u j) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hz
  have H' : ∑ j, z j • u j ∈ J := Submodule.Quotient.mk_eq_zero _ |>.mp H
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp
    (show K.subtype (∑ j, z j • u j) ∈ LinearMap.range (signed a b f hf) from H')
  rw [signed_apply, map_sum] at hw
  simp only [map_smul] at hw
  exact test z w hw.symm

end Linear

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
