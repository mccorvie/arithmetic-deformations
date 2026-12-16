module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Diagram
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Cochains

/-! Complete II.3.8.4.1. The natural quasi-isomorphism from the mod-p
Artin–Schreier complex to that of the pointwise perfection. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory PrimeComparison.ArtinSchreier
universe u

variable (p : Nat.Primes) (A : CommRingCat.{u})

/-- Frobenius on the perfection, with no nontriviality hypothesis. -/
@[expose] def powerEnd : (ring p).obj A →+* (ring p).obj A :=
  Stacks.ArtinSchreier.frobeniusRingHom _ p.property (prime_zero_ring p A)

theorem powerEnd_apply (y : (ring p).obj A) : powerEnd p A y = y ^ p.val := rfl

theorem iterate_image (y : (ring p).obj A) :
    ∃ n : ℕ, ∃ x, (powerEnd p A)^[n] y = ((stage p 0).app A).hom x :=
  Sequence.image (frob p A) (powerEnd p A) (fun i x =>
    (map_pow (Sequence.insert (frob p A) i) x p.val).symm) y

theorem iterate_kernel (x : (modPrime p).obj A) (h : ((stage p 0).app A).hom x = 0) :
    ∃ n : ℕ, (frob p A)^[n] x = 0 :=
  Sequence.kernel (frob p A) x h

theorem stage_row :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) ((stage p 0).app A).hom :=
  row_of_iterates (frob p A).toAddMonoidHom (powerEnd p A).toAddMonoidHom
    ((stage p 0).app A).hom.toAddMonoidHom (fun x => map_pow ((stage p 0).app A).hom x p.val)
    (iterate_image p A) (iterate_kernel p A)

private def q : (ring p).obj A →+* (modPrime p).obj ((ring p).obj A) :=
  Ideal.Quotient.mk (Ideal.span {(p.val : (ring p).obj A)})

private theorem q_zero (x : (ring p).obj A) (h : q p A x = 0) : x = 0 := by
  have hm : x ∈ Ideal.span {(p.val : (ring p).obj A)} := Ideal.Quotient.eq_zero_iff_mem.mp h
  rwa [prime_zero_ring,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.mem_bot] at hm

private theorem q_row :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val)
      ((q p A).comp ((stage p 0).app A).hom) := by
  refine row_of_iterates (frob p A).toAddMonoidHom (frob p ((ring p).obj A)).toAddMonoidHom
    ((q p A).comp ((stage p 0).app A).hom).toAddMonoidHom
    (fun x => map_pow ((q p A).comp ((stage p 0).app A).hom) x p.val) ?_ ?_
  · intro y
    have hs : Function.Surjective (q p A) := Ideal.Quotient.mk_surjective
    obtain ⟨y,rfl⟩ := hs y
    obtain ⟨n,x,hx⟩ := iterate_image p A y
    have hc : Function.Semiconj (q p A) (powerEnd p A) (frob p ((ring p).obj A)) :=
      fun a => map_pow _ _ _
    exact ⟨n,x,(hc.iterate_right n y).symm.trans (congrArg (q p A) hx)⟩
  · exact fun x h => iterate_kernel p A x (q_zero p A _ h)

variable (X : CosimplicialObject CommRingCat.{u})

private theorem reduced_comparison (a : SimplexCategory) :
    (((reduced p).map ((comparison p).app X)).app a).hom =
      (q p (X.obj a)).comp ((stage p 0).app (X.obj a)).hom := by
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p.val : X.obj a)}) x
  rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. At the mod-p Artin–Schreier
step, passing to the termwise colimit along absolute Frobenius induces
a quasi-isomorphism on the actual shifted alternating fibre. -/
theorem quasiIso_comparison : QuasiIso ((alternatingFibre p).map ((comparison p).app X)) := by
  apply quasiIso_alternatingFibre
  intro a
  rw [reduced_comparison]
  exact q_row p (X.obj a)

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
