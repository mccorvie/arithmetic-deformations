module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSectionMap

/-! Complete II.3.8.4.1. Alternating Laurent maps with compatible
integral models. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open scoped TensorProduct
variable {R S A L V : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [CommRing L] [CommRing V] {n : ℕ} {d : R} {x : L} {y : V}

local notation "B" => A ⊗[R] S

/-- Reindexing the cofaces from the right makes the signs in the
Amitsur differential the usual cosimplicial signs. -/
public theorem represents_sum (a : AdicCompletion (Ideal.span {d}) A →+ L)
    (b : AdicCompletion (Ideal.span {d}) B →+ V)
    (H : Fin n → A →ₐ[R] B) (F : Fin n → L →+ V)
    (h : ∀ i, Represents x y a b (completed d (H i).toLinearMap) (F i)) :
    Represents x y a b (completed d (faceSum H))
      (∑ i, (-1 : ℤ) ^ i.val • F i) := by
  constructor
  · intro m
    change _ = b (AdicCompletion.map (Ideal.span {d}) (faceSum H) m)
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, faceSum, map_sum,
      map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((_ : ℤ) • ·) ((h i).1 m)
  · intro k l
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(h i).2, smul_mul_assoc]

/-- Exactness on sections from consecutive integral models of their
differentials. The models are required to handle the kernel as well
as surjectivity after clearing denominators. -/
public theorem Liftable.sections {U W : Type u} [CommRing U] [CommRing W] [Algebra R U]
    {C : Type u} [CommRing C] [Algebra R C] {z : W}
    {f : A →ₗ[R] U} {g : U →ₗ[R] C} {F : L →+ V} {G : V →+ W}
    {a : AdicCompletion (Ideal.span {d}) A →+ L}
    {b : AdicCompletion (Ideal.span {d}) U →+ V}
    {c : AdicCompletion (Ideal.span {d}) C →+ W}
    (h : Liftable d f g)
    (ha : Numerators d x a) (hb : Numerators d y b) (hc : Numerators d z c)
    (hF : Represents x y a b (completed d f) F)
    (hG : Represents y z b c (completed d g) G) : Function.Exact F G :=
  ha.exact hb hc hF hG (completed_comp d h.complex) h.complete

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
