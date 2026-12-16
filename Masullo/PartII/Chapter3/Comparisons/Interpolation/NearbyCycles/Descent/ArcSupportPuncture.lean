module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportAway

/-! Complete II.3.8.4.1. The natural isomorphism relating the two descriptions of
the punctured completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory LiftConstants Completed
variable (p : ℕ)
local notation:max "W(" R ")" => AdicCompletion (Ideal.span {(p : R)}) R
local notation:max "c(" R ")" => algebraMap R W(R) (p : R)
local notation:max "ι(" R ")" => algebraMap W(R) (Localization.Away (c(R)))
local notation:max "k(" R ")" => algebraMap W(R) (Localization.Away (p : W(R)))

private theorem congr_away {R : Type u} [CommRing R] {r s : R} (h : r = s) :
    ∃ e : Localization.Away r ≃+* Localization.Away s,
      ∀ x, e (algebraMap R (Localization.Away r) x) = algebraMap R (Localization.Away s) x := by
  subst s
  exact ⟨RingEquiv.refl _, fun _ ↦ rfl⟩

private theorem nat {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (i : puncture (p : R) ≃+* Localization.Away (p : W(R)))
    (j : puncture (p : S) ≃+* Localization.Away (p : W(S)))
    (hi : ∀ x, i (ι(R) x) = k(R) x)
    (hj : ∀ x, j (ι(S) x) = k(S) x) :
    j.toRingHom.comp (punctureMap f (map_natCast f p)) =
      (loc p (adicHom f (map_natCast f p))).comp i.toRingHom := by
  refine IsLocalization.ringHom_ext (S := Localization.Away (c(R)))
    (Submonoid.powers (c(R))) (RingHom.ext fun x ↦ ?_)
  change j (punctureMap f _ (ι(R) x)) = loc p _ (i (ι(R) x))
  rw [punctureMap_apply, hj, hi, loc_eq]

/-- On all affine maps, the generic ring functor is completion followed
by inverting the image of p. -/
public theorem natural :
    Nonempty (Big.punctured.{u} p ≅ completion p ⋙ away p) := by
  obtain ⟨e, he⟩ := Big.punctured_natural.{u} p
  choose i hi using fun R : CommRingCat.{u} ↦ congr_away (map_natCast (algebraMap R W(R)) p)
  refine ⟨NatIso.ofComponents (fun R ↦ ((e R).trans (i R)).toCommRingCatIso) ?_⟩
  intro R S f
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  change i S (e S (((Big.punctured p).map f).hom x)) =
    loc p (adicHom f.hom (map_natCast _ p)) (i R (e R x))
  rw [he]
  exact RingHom.congr_fun (nat p f.hom (i R) (i S) (hi R) (hi S)) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
