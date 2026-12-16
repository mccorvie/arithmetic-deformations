module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import TauCeti.RingTheory.RingHom.ArcCover
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Complete II.3.8.4.1. Adjoining the closed and inverted boundary pieces to a
cover at p gives an ordinary arc cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
universe u

variable (p : ℕ) {R S : Type u} [CommRing R] [CommRing S]

/-- The two boundary pieces parameterize maps on which p vanishes or
is invertible. -/
@[expose] public def enlarge (f : R →+* S) :
    R →+* S × (R ⧸ Ideal.span {(p : R)}) × Localization.Away (p : R) :=
  f.prod ((Ideal.Quotient.mk _).prod (algebraMap R (Localization.Away (p : R))))

/-- Bhatt–Mathew, §6, at the level of single covering ring maps. -/
public theorem cover (f : R →+* S) (h : IsArcAt p f) : (enlarge p f).IsArcCover := by
  rw [RingHom.isArcCover_iff]
  intro V _ _ _ _ φ
  let π := RingHom.snd S ((R ⧸ Ideal.span {(p : R)}) × Localization.Away (p : R))
  by_cases hp : (p : V) = 0
  · let g := Ideal.Quotient.lift (Ideal.span {(p : R)}) φ
      (by
        have hv : Ideal.span {(p : R)} ≤ RingHom.ker φ := by
          rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hp]
        exact fun _ hx ↦ hv hx)
    exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      g.comp ((RingHom.fst _ _).comp π), Function.injective_id, isLocalHom_id _, rfl⟩
  by_cases hu : IsUnit (p : V)
  · have hu' : IsUnit (φ (p : R)) := by rw [map_natCast]; exact hu
    let g : Localization.Away (p : R) →+* V := IsLocalization.Away.lift (p : R) hu'
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      g.comp ((RingHom.snd _ _).comp π), Function.injective_id, isLocalHom_id _, ?_⟩
    exact RingHom.ext fun x ↦ IsLocalization.Away.lift_eq (p : R) hu' x
  obtain ⟨W, c, d, v, k, j, ψ, hj, hl, he⟩ := h V hp hu φ
  exact ⟨W, c, d, v, k, j, ψ.comp (RingHom.fst _ _), hj, hl, he⟩

/-- An ordinary arc cover is a cover at every p. -/
public theorem restrict (f : R →+* S) (h : f.IsArcCover) : IsArcAt p f :=
  fun V _ _ _ _ _ _ φ ↦ (RingHom.isArcCover_iff f).mp h V φ

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
