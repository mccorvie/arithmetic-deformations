module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCoordinateMap

/-! Complete II.3.8.4.1. Determination on slots for arbitrary maps of
the completed powers. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open AdicCompletion

variable {R A B D E : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R B] {I : Ideal R}

local notation "C(" X ")" => AdicCompletion (Ideal.map (algebraMap R X) I) X
local notation "j(" X ")" => algebraMap X C(X)

variable {S : Type u} [CommRing S] [Algebra R S] {n : ℕ}

/-- A map out of a nonempty tensor power is determined by the legs. -/
public theorem RawPower.determine {l : Fin (n+1) → S →+* A} (hl : RawPower R l)
    {v w : A →+* D} (h : ∀ j, v.comp (l j) = w.comp (l j)) : v = w := by
  have hb (j) : (v.comp (l j)).comp (algebraMap R S) = v.comp (algebraMap R A) := by
    rw [RingHom.comp_assoc, hl.1]
  apply (hl.2 D _ _ hb).unique
  · exact ⟨rfl, fun _ ↦ rfl⟩
  · refine ⟨?_, fun j ↦ (h j).symm⟩
    rw [← hl.1 0, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]

/-- To identify the induced map on modules it suffices to know the
images of the individual slots of the dense ring. -/
public theorem coordinates_slots (fg : I.FG) (f : A →ₐ[R] B)
    (i : D ≃+* C(A)) (k : E ≃+* C(B)) (g : D →+* E)
    {l : Fin (n+1) → S →+* A} (hl : RawPower R l)
    (h : ∀ t x, k (g (i.symm (j(A) (l t x)))) = j(B) (f (l t x)))
    (m : AdicCompletion I A) :
    g (coordinates i m) = coordinates k (AdicCompletion.map I f.toLinearMap m) := by
  let u := k.toRingHom.comp (g.comp (i.symm.toRingHom.comp j(A)))
  let v := (j(B)).comp f.toRingHom
  have he : u = v := hl.determine fun t ↦ RingHom.ext (h t)
  exact coordinates_map fg f i k g (RingHom.congr_fun he) m

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
