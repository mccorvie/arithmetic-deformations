module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCoordinates
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.4.1. Naturality of the module-to-ring comparison
for a prescribed map on dense tensors. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open AdicCompletion

variable {R A B D E : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R B] {I : Ideal R}

local notation "C(" X ")" => AdicCompletion (Ideal.map (algebraMap R X) I) X
local notation "j(" X ")" => algebraMap X C(X)

private theorem complete_ext (fg : I.FG) (f : A →ₐ[R] B)
    (hf : I.map (algebraMap R A) ≤ (I.map (algebraMap R B)).comap f)
    (w : C(A) →+* C(B)) (h : ∀ x, w (j(A) x) = j(B) (f x)) :
    w = (mapₐ f hf).toRingHom := by
  let J := I.map (algebraMap R B)
  have := Reflection.complete (Ideal.FG.map fg (algebraMap R B))
  have h₁ : w.comp j(A) = (j(B)).comp f.toRingHom := RingHom.ext h
  have h₂ : (mapₐ f hf).toRingHom.comp j(A) = (j(B)).comp f.toRingHom :=
    RingHom.ext (mapₐ_of f hf)
  have aux (u : C(A) →+* C(B)) (hu : u.comp j(A) = (j(B)).comp f.toRingHom) :
      (I.map (algebraMap R A)).map j(A) ≤ (J.map j(B)).comap u := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hu, ← Ideal.map_map]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hf)
  exact AdicCompletion.ringHom_ext (J := J.map j(B)) (Ideal.FG.map fg _)
    (aux _ h₁) (aux _ h₂) (h₁.trans h₂.symm)

/-- A ring map which gives the specified insertion on ordinary
tensors acts by the completed linear map on all coordinates. -/
public theorem coordinates_map (fg : I.FG) (f : A →ₐ[R] B)
    (i : D ≃+* C(A)) (k : E ≃+* C(B)) (g : D →+* E)
    (h : ∀ x, k (g (i.symm (j(A) x))) = j(B) (f x)) (m : AdicCompletion I A) :
    g (coordinates i m) = coordinates k (AdicCompletion.map I f.toLinearMap m) := by
  have hf : I.map (algebraMap R A) ≤ (I.map (algebraMap R B)).comap f :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Ideal.mem_comap.mpr
      (Ideal.mem_comap.mpr ((f.commutes r).symm ▸ Ideal.mem_map_of_mem (algebraMap R B) hr))
  let w := k.toRingHom.comp (g.comp i.symm.toRingHom)
  have hw : w = (mapₐ f hf).toRingHom := complete_ext fg f hf w h
  apply k.injective
  change w (mapAlgebraMapLinearEquiv I A A m) =
    k (k.symm (mapAlgebraMapLinearEquiv I B B (AdicCompletion.map I f.toLinearMap m)))
  rw [RingEquiv.apply_symm_apply, hw, mapAlgebraMapLinearEquiv_map_algHom I f hf]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
