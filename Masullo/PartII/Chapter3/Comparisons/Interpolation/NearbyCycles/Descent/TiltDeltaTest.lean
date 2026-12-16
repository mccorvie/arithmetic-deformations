module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowerBridge
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-! Complete II.3.8.4.1. A perfect, jointly complete algebra over a
marked test inherits its bounded prism and marking. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

open DeltaRing

/-- Realization with a specified underlying delta ring map, tracking
the identification of the resulting reduction with the given one. -/
public theorem realize_delta (he : P.ideal = Ideal.span {e}) (X : 𝒯)
    {S : Type u} [CommRing S] [δ : DeltaRing p.val S] (v : X.obj.ring →+* S)
    (hv : letI := X.obj.point.delta; IsDeltaMap p.val v)
    (hf : IsPerfect p.val S)
    [hc : IsAdicComplete (joint p.val (v (algebraMap T X.obj.ring e))) S] :
    ∃ (Z : 𝒯) (a : X ⟶ Z) (i : ModP Z.obj.ring p.val ≃+* ModP S p.val),
      i.toRingHom.comp (TiltPair.restrict P a) = ModP.map p.val v := by
  let := X.obj.point.delta
  let d := algebraMap T X.obj.ring e
  have hd : IsDistinguished p.val d :=
    (⟨d, equation X.obj he⟩ : X.obj.point.prism.Orientation).isDistinguished
  have hd' := hd.map hv
  have : IsHausdorff (Ideal.span {(p.val : S)}) S :=
    IsHausdorff.of_le (I := joint p.val (v d)) le_sup_left
  let Q := Prism.ofIsDistinguished (regular hf hd') hd'
    (IsDerivedComplete.of_isAdicComplete (I := joint p.val (v d)))
  have hi : Q.ideal = Ideal.span {v d} := Prism.ofIsDistinguished_ideal _ _ _
  let := (v.comp (algebraMap T X.obj.ring)).toAlgebra
  let C := CommAlgCat.of T S
  have ht : Q.ideal = P.ideal.map (algebraMap T S) := by
    rw [he, Ideal.map_span, Set.image_singleton]
    exact hi
  have hj : P.ideal.map (algebraMap T X.obj.ring) ≤
      (P.ideal.map (algebraMap T S)).comap v := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact le_rfl
  let m := Ideal.quotientMap _ v hj
  let Z : Test p B := ⟨C,
    { delta := δ
      prism := Q
      bounded := bounded hf Q hd' hi
      ideal_eq := ht
      delta_base := fun t ↦ (hv.map_delta _).symm.trans (congrArg v (X.obj.point.delta_base t))
      mark := m.comp X.obj.point.mark
      over_base := fun t ↦ by
        rw [RingHom.comp_apply, X.obj.point.over_base]
        exact Ideal.quotientMap_mk }⟩
  let w : X.obj.ring ⟶ C := CommAlgCat.ofHom { v with commutes' := fun _ ↦ rfl }
  have hw : ∀ r x, X.obj.point.mark r = Ideal.Quotient.mk _ x →
      Z.point.mark r = Ideal.Quotient.mk _ (v x) :=
    fun _ _ hx ↦ (congrArg m hx).trans Ideal.quotientMap_mk
  let a : X.obj ⟶ Z := ⟨w, hv.map_delta, hw⟩
  refine ⟨⟨Z, hf⟩, ⟨a⟩, RingEquiv.refl _, ?_⟩
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
