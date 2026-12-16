module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPrecisionRoot

/-! Complete II.3.8.4.1. Making compatible changes of base for
punctured covers, including the two projections of a chart cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

open ArcUntilt
open scoped TensorProduct

variable {R S A T : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    {d : R} {f : R →+* S} {i : R →+* A} {g : A →+* T} {l : S →+* T}

/-- A commuting square into which compatible pairs of maps extend.
Only existence of the induced map is needed. -/
public structure Square (f : R →+* S) (i : R →+* A)
    (g : A →+* T) (l : S →+* T) : Prop where
  comm : l.comp f = g.comp i
  extend : ∀ (D : Type u) [CommRing D] (a : A →+* D) (b : S →+* D),
    b.comp f = a.comp i → ∃ h : T →+* D, h.comp g = a ∧ h.comp l = b

/-- Such a square exists without adjoining any roots or completing. -/
public theorem square (f : R →+* S) (i : R →+* A) :
    ∃ (T : Type u) (_ : CommRing T) (g : A →+* T) (l : S →+* T), Square f i g l := by
  let := i.toAlgebra
  let := f.toAlgebra
  let g : A →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeLeft
  let l : S →ₐ[R] A ⊗[R] S := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, g.toRingHom, l.toRingHom,
    RingHom.ext fun x ↦ (l.commutes x).trans (g.commutes x).symm, ?_⟩
  intro D _ a b h
  let := (a.comp i).toAlgebra
  let left : A →ₐ[R] D := { a with commutes' := fun _ ↦ rfl }
  let right : S →ₐ[R] D := { b with commutes' := fun x ↦ RingHom.congr_fun h x }
  let j := Algebra.TensorProduct.productMap left right
  refine ⟨j.toRingHom, ?_, ?_⟩
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_left left right)
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_right left right)

/-- The valuative condition passes to the new vertical map. -/
public theorem Square.cover (sq : Square f i g l) (hf : Covers d f) : Covers (i d) g := by
  intro V _ _ _ _ ρ hn hu
  obtain ⟨W, cw, dw, vw, kw, j, b, hj, hl, hb⟩ := hf V (ρ.comp i) hn hu
  obtain ⟨a, ha, _⟩ := sq.extend W (j.comp ρ) b hb
  exact ⟨W, cw, dw, vw, kw, j, a, hj, hl, ha⟩

variable {B U : Type u} [CommRing B] [CommRing U]
  {j : R →+* B} {h : B →+* U} {r : S →+* U}

/-- A binary cover by charts which together receive every valuation. -/
@[expose] public def Joint (i : R →+* A) (j : R →+* B) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (ρ : R →+* V), (∃ a : A →+* V, a.comp i = ρ) ∨ (∃ b : B →+* V, b.comp j = ρ)

/-- Joint coverage persists on a pair of compatible changes of base. -/
public theorem Joint.cover (hij : Joint i j) (s : Square f i g l) (t : Square f j h r)
    (b : S) : Covers b (l.prod r) := by
  intro V _ _ _ _ ρ _ _
  rcases hij V (ρ.comp f) with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨k, _, hk⟩ := s.extend V a ρ ha.symm
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      k.comp (RingHom.fst T U), Function.injective_id, inferInstance, hk⟩
  · obtain ⟨k, _, hk⟩ := t.extend V a ρ ha.symm
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      k.comp (RingHom.snd T U), Function.injective_id, inferInstance, hk⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
