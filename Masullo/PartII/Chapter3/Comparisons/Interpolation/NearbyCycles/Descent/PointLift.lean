module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointPrism

/-! Complete II.3.8.4.1. Maps on residues over R lift uniquely
to maps over the original prism, with the markings respected. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable {A : Type u} [CommRing A] {ρ : R →+* A} {Y : (tests p R).FullSubcategory}
  {w : (perfectResidue p R).obj Y ≃+* A}

/-- The specialization of a morphism over the affine R. -/
public theorem Realizes.over (h : Realizes ρ Y w) {X : 𝒫} (f : X ⟶ Y) :
    (w.toRingHom.comp ((perfectResidue p R).map f).hom).comp
      ((perfectMarking p R).app X).hom = ρ := by
  have hh := (perfectMarking p R).naturality f
  change 𝟙 _ ≫ _ = _ at hh
  rw [Category.id_comp] at hh
  rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← hh]
  exact RingHom.ext h.mark

private theorem base (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : Realizes ρ Y w) {X : 𝒫} (g : (perfectResidue p R).obj X →+* A)
    (hg : g.comp ((perfectMarking p R).app X).hom = ρ) (f : X.obj.ring →+* Y.obj.ring)
    (hf : (evaluate Y w).comp f = g.comp (Ideal.Quotient.mk (H.map (algebraMap T X.obj.ring)))) :
    f.comp (algebraMap T X.obj.ring) = algebraMap T Y.obj.ring := by
  apply (h.lift hp ((evaluate Y w).comp (algebraMap T Y.obj.ring))).unique _ rfl
  rw [← RingHom.comp_assoc, hf]
  apply RingHom.ext
  intro t
  let r := algebraMap (T ⧸ H) R (Ideal.Quotient.mk H t)
  refine (congrArg g (X.obj.point.over_base t).symm).trans ?_
  exact (RingHom.congr_fun hg r).trans ((h.mark r).symm.trans
    (congrArg w (Y.obj.point.over_base t)))

/-- Every map of the marked residue rings into the chosen point lifts
to a unique arrow to its representing perfect test. -/
public theorem Realizes.unique (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X : 𝒫} (g : (perfectResidue p R).obj X →+* A)
    (hg : g.comp ((perfectMarking p R).app X).hom = ρ) :
    ∃! f : X ⟶ Y, w.toRingHom.comp ((perfectResidue p R).map f).hom = g := by
  let := X.obj.point.delta
  have hx : Function.Bijective (DeltaRing.frobenius p.val X.obj.ring) :=
    DeltaRing.isPerfect_iff.mp X.property
  let j := Ideal.Quotient.mk (H.map (algebraMap T X.obj.ring))
  obtain ⟨f, hf, hu⟩ := h.lift hx (g.comp j)
  let u : X.obj.ring ⟶ Y.obj.ring := CommAlgCat.ofHom
    { f with commutes' := RingHom.congr_fun (base hp h g hg f hf) }
  have hm (r : R) (x : X.obj.ring) (hr : X.obj.point.mark r = j x) :
      Y.obj.point.mark r = Ideal.Quotient.mk _ (u.hom x) := by
    apply w.injective
    rw [h.mark, ← RingHom.congr_fun hg r]
    exact (congrArg g hr).trans (RingHom.congr_fun hf x).symm
  let v : X ⟶ Y := ObjectProperty.homMk ⟨u, h.delta hx f, hm⟩
  refine ⟨v, RingHom.ext fun a ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun hf x
  · have eq := hu b.hom.val.hom.toRingHom (RingHom.ext fun x ↦ RingHom.congr_fun hb (j x))
    exact ObjectProperty.hom_ext (tests p R)
      (Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun eq))))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
