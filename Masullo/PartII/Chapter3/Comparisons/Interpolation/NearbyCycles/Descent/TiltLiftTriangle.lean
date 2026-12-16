module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTriangle

/-! Complete II.3.8.4.1. Full faithfulness of reduction on
perfect marked prisms under a fixed perfect test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

/-- Commutativity after reduction is enough to lift the entire
triangle of marked prisms. In particular the unmarked algebraic
universal property can be used to test a relative coproduct. -/
public theorem lift_triangle (he : P.ideal = Ideal.span {e}) {X Y Z : 𝒯} (i : X ⟶ Y) (j : X ⟶ Z)
    (u : ModP Y.obj.ring p.val →+* ModP Z.obj.ring p.val)
    (h : u.comp (TiltPair.restrict P i) = TiltPair.restrict P j) :
    ∃! f : Y ⟶ Z, i ≫ f = j ∧ TiltPair.restrict P f = u := by
  let := X.obj.point.delta
  let := Y.obj.point.delta
  let := Z.obj.point.delta
  have := marked_complete P he Z
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : Y.obj.ring)})
  obtain ⟨t, ht, _⟩ := unique_mod_lift (DeltaRing.isPerfect_iff.mp Z.property)
    (DeltaRing.isPerfect_iff.mp Y.property) (u.comp q)
  have e₁ : t.comp i.hom.val.hom.toRingHom = j.hom.val.hom.toRingHom := by
    apply hom_ext_mod_p (DeltaRing.isPerfect_iff.mp X.property).2
    intro x
    have hh := RingHom.congr_fun h (Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)}) x)
    rw [RingHom.comp_apply, TiltPair.restrict, TiltPair.restrict, ModP.map_mk, ModP.map_mk] at hh
    exact (RingHom.congr_fun ht (i.hom.val.hom x)).trans hh
  obtain ⟨f, hf, he'⟩ := marked_triangle P he i j t (RingHom.congr_fun e₁)
  have ef : TiltPair.restrict P f = u := by
    refine RingHom.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [TiltPair.restrict, ModP.map_mk, he']
    exact RingHom.congr_fun ht y
  exact ⟨f, ⟨hf, ef⟩, fun _ hg ↦ restrict_injective P he (hg.2.trans ef.symm)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
