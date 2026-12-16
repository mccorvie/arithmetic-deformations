module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectEnvelope
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentTests
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-! Complete II.3.8.4.1. The completed perfection carries a bounded
prism structure and the induced residue marking over the base prism. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing CategoryTheory PrimeComparison Coherent
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- A marked test whose Frobenius lift is an automorphism. -/
@[expose] public def Perfect (X : Test p R) : Prop :=
  letI := X.point.delta
  IsPerfect p.val X.ring

/-- The chosen equation remains an equation for each marked prism. -/
public theorem equation (X : Test p R) {e : T} (he : H = Ideal.span {e}) :
    letI := X.point.delta
    X.point.prism.ideal = Ideal.span {algebraMap T X.ring e} := by
  let := X.point.delta
  refine X.point.ideal_eq.trans ((congrArg (Ideal.map (algebraMap T X.ring)) he).trans ?_)
  rw [Ideal.map_span, Set.image_singleton]

/-- All marked tests are jointly complete for the base equation. -/
public theorem test_complete (X : Test p R) {e : T} (he : H = Ideal.span {e}) :
    IsAdicComplete (joint p.val (algebraMap T X.ring e)) X.ring := by
  let := X.point.delta
  rw [joint, ← equation X he]
  exact boundedPrism_complete X.point.prism X.point.bounded ⟨_, equation X he⟩

/-- The ring-level universal property for the given map of marked prisms. -/
@[expose] public def UniversalRing {X Z : Test p R} (e : T) (v : X ⟶ Z) : Prop :=
  letI := X.point.delta
  letI := Z.point.delta
  Universal p.val (algebraMap T X.ring e) v.val.hom.toRingHom

private theorem mark_target (X : Test p R) {e : T} (he : H = Ideal.span {e})
    {S : Type u} [CommRing S] [δ : DeltaRing p.val S] (v : X.ring →+* S)
    (hv : letI := X.point.delta; IsDeltaMap p.val v)
    (hf : IsPerfect p.val S) (P : Prism p.val S) (hb : P.IsBounded)
    (hi : P.ideal = Ideal.span {v (algebraMap T X.ring e)})
    (hu : letI := X.point.delta; Universal p.val (algebraMap T X.ring e) v) :
    ∃ (Z : Test p R) (w : X ⟶ Z), Perfect Z ∧ UniversalRing e w := by
  let := X.point.delta
  let := (v.comp (algebraMap T X.ring)).toAlgebra
  let C := CommAlgCat.of T S
  have ht : P.ideal = H.map (algebraMap T S) := by
    rw [he, Ideal.map_span, Set.image_singleton]
    exact hi
  have hj : H.map (algebraMap T X.ring) ≤ (H.map (algebraMap T S)).comap v := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact le_rfl
  let m := Ideal.quotientMap _ v hj
  let Z : Test p R := ⟨C,
    { delta := δ
      prism := P
      bounded := hb
      ideal_eq := ht
      delta_base := fun t ↦ (hv.map_delta _).symm.trans (congrArg v (X.point.delta_base t))
      mark := m.comp X.point.mark
      over_base := fun t ↦ by
        rw [RingHom.comp_apply, X.point.over_base]
        exact Ideal.quotientMap_mk }⟩
  let w : X.ring ⟶ C := CommAlgCat.ofHom { v with commutes' := fun _ ↦ rfl }
  refine ⟨Z, ⟨w, hv.map_delta, ?_⟩, hf, hu⟩
  intro r x hx
  exact (congrArg m hx).trans Ideal.quotientMap_mk

/-- The completed perfection defines a perfect bounded test and a
morphism to it, with the universal property on underlying δ-rings. -/
public theorem exists_target (X : Test p R) {e : T} (he : H = Ideal.span {e}) :
    ∃ (Z : Test p R) (w : X ⟶ Z), Perfect Z ∧ UniversalRing e w := by
  let := X.point.delta
  let d := algebraMap T X.ring e
  have hd : IsDistinguished p.val d :=
    (⟨d, equation X he⟩ : X.point.prism.Orientation).isDistinguished
  obtain ⟨S, _, _, v, hv, hf, hc, hu⟩ := exists_complete p.val d
  have hd' := hd.map hv
  have : IsHausdorff (Ideal.span {(p.val : S)}) S :=
    IsHausdorff.of_le (I := joint p.val (v d)) le_sup_left
  let P := Prism.ofIsDistinguished (regular hf hd') hd'
    (IsDerivedComplete.of_isAdicComplete (I := joint p.val (v d)))
  have hi : P.ideal = Ideal.span {v d} := Prism.ofIsDistinguished_ideal _ _ _
  exact mark_target X he v hv hf P (bounded hf P hd' hi) hi hu

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
