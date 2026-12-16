module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTiltLift
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResidue

/-! Complete II.3.8.4.1. A p-adic arc cover on residues of perfect
marked tests induces an arc cover at the prism equation in characteristic p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
universe u

open TauCeti CategoryTheory Coherent Reflection

/-- Arc lifting relative to the puncture at an arbitrary element.
The parameter is required to remain nonzero and noninvertible. -/
@[expose] public def Covers {R S : Type u} [CommRing R] [CommRing S] (d : R)
    (f : R →+* S) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (ρ : R →+* V), ρ d ≠ 0 → ¬ IsUnit (ρ d) →
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (j : V →+* W) (ψ : S →+* W),
      Function.Injective j ∧ IsLocalHom j ∧ ψ.comp f = j.comp ρ

section

variable {p : ℕ} [hp : Fact p.Prime] {T S C : Type u} [CommRing T] [CommRing S] [CommRing C]
    [DeltaRing p T] [DeltaRing p S] (P : Prism p T) (D : P.Orientation)

/-- Mod-p reduction of a square over a p-adic arc cover of the residue
gives a cover relative to the reduced equation. -/
public theorem reduction (ht : Function.Bijective (DeltaRing.frobenius p T))
    (hs : Function.Bijective (DeltaRing.frobenius p S))
    (f : T →+* S) (q : S →+* C) {I : Ideal T} (hi : P.ideal = I)
    (g : (T ⧸ I) →+* C) (he : q.comp f = g.comp (Ideal.Quotient.mk I))
    (hg : IsArcAt p g) :
    Covers (Ideal.Quotient.mk (Ideal.span {(p : T)}) D.gen) (ModP.map p f) := by
  subst I
  intro V _ _ _ _ ρ hn hu
  let r := ρ.comp (Ideal.Quotient.mk (Ideal.span {(p : T)}))
  have hv : CharP V p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast r, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : T)), map_zero]
  obtain ⟨W, c, d, v, u, j, ψ, hj, hl, hψ⟩ := lift P D ht hs f q g he hg r hn hu
  have hw : Ideal.span {(p : S)} ≤ RingHom.ker ψ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ← map_natCast j,
      CharP.cast_eq_zero, map_zero]
  refine ⟨W, c, d, v, u, j, Ideal.Quotient.lift _ ψ (fun _ hx ↦ RingHom.mem_ker.mp (hw hx)), hj, hl, Ideal.Quotient.ringHom_ext ?_⟩
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, ModP.map_mk, Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun hψ x

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- Every covering map of perfect marked tests has the valuation lifting
property at the reduced image of the chosen base equation. -/
public theorem marked (he : H = Ideal.span {e}) {X Y : 𝒫} (f : X ⟶ Y)
    (hf : IsArcAt p.val ((Generic.perfectResidue p R).map f).hom) :
    Covers (Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)}) (algebraMap T X.obj.ring e))
      (ModP.map p.val f.hom.val.hom.toRingHom) := by
  let := X.obj.point.delta
  let := Y.obj.point.delta
  exact reduction X.obj.point.prism ⟨_, equation X.obj he⟩
    (DeltaRing.isPerfect_iff.mp X.property) (DeltaRing.isPerfect_iff.mp Y.property)
    f.hom.val.hom.toRingHom (Ideal.Quotient.mk (H.map (algebraMap T Y.obj.ring)))
    X.obj.point.ideal_eq _ rfl hf


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
