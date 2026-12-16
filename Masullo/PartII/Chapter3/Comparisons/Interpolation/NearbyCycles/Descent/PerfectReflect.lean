module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectMarked

/-! Complete II.3.8.4.1. The perfect marked prisms form a reflective
full subcategory. Factorization is unique with all markings in place. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing CategoryTheory Coherent CrystallinePullback
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {X Z Y : Test p R}

private theorem descends (v : X ⟶ Z) (f : X ⟶ Y) (g : Z.ring ⟶ Y.ring)
    (hg : ∀ z, g.hom (Z.point.delta.delta z) = Y.point.delta.delta (g.hom z))
    (hk : ∀ x, g.hom (v.val.hom x) = f.val.hom x) :
    Respects Z.point Y.point g := by
  have h : H.map (algebraMap T Z.ring) ≤
      (H.map (algebraMap T Y.ring)).comap g.hom.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
      show g.hom.toRingHom.comp (algebraMap T Z.ring) = algebraMap T Y.ring from
        RingHom.ext g.hom.commutes]
  let m := Ideal.quotientMap _ g.hom.toRingHom h
  refine ⟨hg, fun r z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.point.mark r)
  have e := (v.property.2 r x hx.symm).symm.trans hz
  have e' : Ideal.Quotient.mk _ (g.hom (v.val.hom x)) = Ideal.Quotient.mk _ (g.hom z) :=
    Ideal.quotientMap_mk.symm.trans ((congrArg m e).trans Ideal.quotientMap_mk)
  rw [hk] at e'
  exact (f.property.2 r x hx.symm).trans e'

private theorem ext_map (a b : X ⟶ Y) (h : ∀ x, a.val.hom x = b.val.hom x) : a = b :=
  Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext h))

/-- Every arrow to a perfect test factors uniquely through the
completed perfection, as a morphism of marked prisms over the base. -/
public theorem unique_factor {e : T} (he : H = Ideal.span {e})
    {v : X ⟶ Z} (hu : UniversalRing e v) (hy : Perfect Y) (f : X ⟶ Y) :
    ∃! g : Z ⟶ Y, v ≫ g = f := by
  let := X.point.delta
  let := Z.point.delta
  let := Y.point.delta
  have hc : IsAdicComplete (joint p.val (f.val.hom.toRingHom (algebraMap T X.ring e))) Y.ring := by
    change IsAdicComplete (joint p.val (f.val.hom (algebraMap T X.ring e))) Y.ring
    rw [f.val.hom.commutes]
    exact test_complete Y he
  obtain ⟨g, ⟨hg, heq⟩, huniq⟩ := hu Y.ring hy f.val.hom.toRingHom ⟨f.property.1⟩ hc
  have hT (t : T) : g (algebraMap T Z.ring t) = algebraMap T Y.ring t := by
    rw [← v.val.hom.commutes t, ← f.val.hom.commutes t]
    exact RingHom.congr_fun heq _
  let j : Z.ring ⟶ Y.ring := CommAlgCat.ofHom { g with commutes' := hT }
  have hk (x) : j.hom (v.val.hom x) = f.val.hom x := RingHom.congr_fun heq x
  refine ⟨⟨j, descends v f j hg.map_delta hk⟩, ext_map _ _ hk, ?_⟩
  intro k h
  have hm : k.val.hom.toRingHom.comp v.val.hom.toRingHom = f.val.hom.toRingHom :=
    congrArg (fun a : X ⟶ Y ↦ a.val.hom.toRingHom) h
  exact ext_map _ _ (RingHom.congr_fun (huniq k.val.hom.toRingHom ⟨⟨k.property.1⟩, hm⟩))

/-- The universal arrow for any bounded marked prism. -/
public theorem reflective (X : Test p R) {e : T} (he : H = Ideal.span {e}) :
    ∃ (Z : Test p R) (v : X ⟶ Z), Perfect Z ∧
      ∀ Y : Test p R, Perfect Y → ∀ f : X ⟶ Y, ∃! g : Z ⟶ Y, v ≫ g = f := by
  obtain ⟨Z, v, hz, hu⟩ := exists_target X he
  exact ⟨Z, v, hz, fun _ hy f ↦ unique_factor he hu hy f⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
