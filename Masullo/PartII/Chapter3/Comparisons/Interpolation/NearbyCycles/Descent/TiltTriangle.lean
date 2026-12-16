module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltWittLift

/-! Complete II.3.8.4.1. Recovering the marking under a fixed
test. A commuting triangle on rings is enough to recover the affine
marking on the lifted arrow. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

private theorem preserve {X Y Z : 𝒯} (i : X ⟶ Y) (j : X ⟶ Z)
    (t : Y.obj.ring ⟶ Z.obj.ring)
    (h : ∀ x : X.obj.ring, t.hom (i.hom.val.hom x) = j.hom.val.hom x)
    (r : B) (y : Y.obj.ring) (hy : Y.obj.point.mark r = Ideal.Quotient.mk (P.ideal.map (algebraMap T Y.obj.ring)) y) :
    Z.obj.point.mark r = Ideal.Quotient.mk (P.ideal.map (algebraMap T Z.obj.ring)) (t.hom y) := by
  have ht : P.ideal.map (algebraMap T Y.obj.ring) ≤
      (P.ideal.map (algebraMap T Z.obj.ring)).comap t.hom.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
      show t.hom.toRingHom.comp (algebraMap T Y.obj.ring) = algebraMap T Z.obj.ring from
        RingHom.ext t.hom.commutes]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.obj.point.mark r)
  rw [j.hom.property.2 r x hx.symm, ← h]
  exact congrArg (Ideal.quotientMap _ t.hom.toRingHom ht)
    ((i.hom.property.2 r x hx.symm).symm.trans hy)

/-- A ring map under a fixed test between perfect marked prisms is a
morphism of marked prisms. The over-base condition comes from the
triangle and the delta condition from p-adic rigidity. -/
public theorem marked_triangle (he : P.ideal = Ideal.span {e})
    {X Y Z : 𝒯} (i : X ⟶ Y) (j : X ⟶ Z)
    (t : Y.obj.ring →+* Z.obj.ring)
    (h : ∀ x : X.obj.ring, t (i.hom.val.hom x) = j.hom.val.hom x) :
    ∃ f : Y ⟶ Z, i ≫ f = j ∧ f.hom.val.hom.toRingHom = t := by
  let := Y.obj.point.delta
  let := Z.obj.point.delta
  have := marked_complete P he Z
  have ht := delta_of_perfect (DeltaRing.isPerfect_iff.mp Z.property)
    (DeltaRing.isPerfect_iff.mp Y.property) t
  have hb (x : T) : t (algebraMap T Y.obj.ring x) = algebraMap T Z.obj.ring x := by
    rw [← i.hom.val.hom.commutes, h, j.hom.val.hom.commutes]
  let u : Y.obj.ring ⟶ Z.obj.ring := CommAlgCat.ofHom {t with commutes' := hb}
  let f : Y ⟶ Z := ObjectProperty.homMk ⟨u, ht.map_delta, preserve P i j u h⟩
  exact ⟨f, ObjectProperty.hom_ext (tests p B)
    (Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext h))), rfl⟩

/-- Reduction detects equality of arrows of marked tests. -/
public theorem restrict_injective (he : P.ideal = Ideal.span {e})
    {Y Z : 𝒯} {f g : Y ⟶ Z} (h : TiltPair.restrict P f = TiltPair.restrict P g) : f = g := by
  let := Y.obj.point.delta
  have := marked_complete P he Z
  have eq : f.hom.val.hom.toRingHom = g.hom.val.hom.toRingHom :=
    hom_ext_mod_p (DeltaRing.isPerfect_iff.mp Y.property).2
      (fun x ↦ by
        have hh := RingHom.congr_fun h (Ideal.Quotient.mk (Ideal.span {(p.val : Y.obj.ring)}) x)
        rw [TiltPair.restrict, TiltPair.restrict, ModP.map_mk, ModP.map_mk] at hh
        exact hh)
  exact ObjectProperty.hom_ext (tests p B)
    (Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun eq))))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
