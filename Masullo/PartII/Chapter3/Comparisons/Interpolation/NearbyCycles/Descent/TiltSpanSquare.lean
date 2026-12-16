module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltModel

/-! Complete II.3.8.4.1. Change of coefficients in a polynomial
ratio chart with no flatness assumption. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TiltSpread
open scoped Polynomial
open Polynomial (X toLaurent)
open LaurentPolynomial

variable {R A B D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    {i : R →+* A} {j : R →+* B} {l : A →+* D} {r : B →+* D}
    {a b : R} {x : A} {y : B}

open scoped TensorProduct

variable {S T : Type u} [CommRing S] [CommRing T]
    {f : R →+* S} {g : A →+* T} {m : S →+* T}

/-- A base change with the extension property and generation by sums
of products from the two factors. -/
public structure SpanSquare (f : R →+* S) (i : R →+* A) (g : A →+* T)
    (m : S →+* T) : Prop extends Square f i g m where
  span : ∀ P : T → Prop, (∀ s t, P (m s * g t)) →
    (∀ u v, P u → P v → P (u+v)) → ∀ w, P w

/-- Ring generators remain generators after scalar extension. -/
public theorem Generator.base (h : Generator i a b x) (s : SpanSquare f i g m) :
    Generator m (f a) (f b) (g x) := by
  have e (c) : m (f c) = g (i c) := RingHom.congr_fun s.comm c
  refine ⟨by rw [e, e, h.eq, map_mul], ?_⟩
  apply s.span (fun z ↦ ∃ u, Polynomial.eval₂RingHom m (g x) u = z)
  · intro u t
    obtain ⟨v, rfl⟩ := h.surj t
    refine ⟨Polynomial.C u * v.map f, ?_⟩
    rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_map,
      s.comm, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  · rintro u v ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, map_add _ _ _⟩

/-- Generation is enough to check equality on the factors. -/
public theorem SpanSquare.ext (h : SpanSquare f i g m)
    {V : Type u} [CommRing V] {e d : T →+* V}
    (h₁ : e.comp m = d.comp m) (h₂ : e.comp g = d.comp g) : e = d := by
  refine RingHom.ext (h.span (fun w ↦ e w = d w) ?_ ?_)
  · intro u v
    rw [map_mul, map_mul, show e (m u) = d (m u) from RingHom.congr_fun h₁ u,
      show e (g v) = d (g v) from RingHom.congr_fun h₂ v]
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]

/-- Existence of a generated square using the ordinary tensor product. -/
public theorem spanSquare (f : R →+* S) (i : R →+* A) :
    ∃ (T : Type u) (_ : CommRing T) (g : A →+* T) (m : S →+* T),
      SpanSquare f i g m := by
  let := i.toAlgebra
  let := f.toAlgebra
  let g : A →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeLeft
  let m : S →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, g.toRingHom, m.toRingHom,
    ⟨RingHom.ext fun x ↦ (m.commutes x).trans (g.commutes x).symm, ?_⟩, ?_⟩
  · intro D _ a b h
    let := (a.comp i).toAlgebra
    let left : A →ₐ[R] D := { a with commutes' := fun _ ↦ rfl }
    let right : S →ₐ[R] D := { b with commutes' := fun x ↦ RingHom.congr_fun h x }
    let j := Algebra.TensorProduct.productMap left right
    refine ⟨j.toRingHom, ?_, ?_⟩
    · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_left left right)
    · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_right left right)
  · intro P hm ha w
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
    | tmul t s =>
      have h := hm s t
      change P ((1 ⊗ₜ[R] s) * (t ⊗ₜ[R] 1)) at h
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
