module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpLift

/-! Complete II.3.8.4.1. Functoriality of the multiplicative comparison
on the entire localized reduction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti

/-- Sharp before and after localization, with the idempotent comparison
on the generic fibres. The two commuting equations characterize the maps. -/
public structure Model (p : ℕ) {A B W : Type*} [CommRing A] [CommRing B]
    [CommRing W] (q : A →+* B) (j : B →+* W) (E : Type*) [CommRing E]
    [Algebra A E] where
  complete : IsAdicComplete (Ideal.span {(p : B)}) B
  perfect : PerfectRing (ModP A p) p
  integral : ModP A p →* B
  reduce (x : A) : Ideal.Quotient.mk (Ideal.span {(p : B)}) (integral (Ideal.Quotient.mk _ x)) =
    Ideal.Quotient.mk _ (q x)
  generic : ModP E p →* W
  extend (x : A) : generic (Ideal.Quotient.mk _ (algebraMap A E x)) =
    j (integral (Ideal.Quotient.mk _ x))
  idem : {x : ModP E p // IsIdempotentElem x} ≃ {x : W // IsIdempotentElem x}
  idem_apply (x) : (idem x).val = generic x.val

variable {p : ℕ} [Fact p.Prime]
    {A B E W A' B' E' W' : Type*} [CommRing A] [CommRing B] [CommRing E] [CommRing W]
    [CommRing A'] [CommRing B'] [CommRing E'] [CommRing W'] [Algebra A E] [Algebra A' E']
    {q : A →+* B} {j : B →+* W} {q' : A' →+* B'} {j' : B' →+* W'}
    (X : Model p q j E) (Y : Model p q' j' E')

/-- Functoriality under all ring maps. -/
@[expose] public def modMap (p : ℕ) (f : A →+* A') : ModP A p →+* ModP A' p :=
  Ideal.quotientMap _ f (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_span,
    Set.image_singleton, map_natCast])

/-- Naturality of sharp holds before localization. -/
public theorem integral_natural (a : A →+* A') (b : B →+* B')
    (h : ∀ x, b (q x) = q' (a x)) (x : A) :
    b (X.integral (Ideal.Quotient.mk _ x)) =
      Y.integral (Ideal.Quotient.mk _ (a x)) := by
  have := X.perfect
  have := Y.complete
  refine DFunLike.congr_fun (unique_lift p (b.toMonoidHom.comp X.integral)
    (Y.integral.comp (modMap p a).toMonoidHom) ?_) (Ideal.Quotient.mk _ x)
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  change modMap p b (Ideal.Quotient.mk _ (X.integral (Ideal.Quotient.mk _ y))) =
    Ideal.Quotient.mk _ (Y.integral (Ideal.Quotient.mk _ (a y)))
  rw [X.reduce, Y.reduce, modMap, Ideal.quotientMap_mk, h]

/-- On the Laurent side it is enough to compare the restriction from A. -/
public theorem generic_natural (S : Submonoid A) [IsLocalization S E]
    (a : A →+* A') (b : B →+* B') (c : E →+* E') (d : W →+* W')
    (h : ∀ x, b (q x) = q' (a x))
    (hc : ∀ x, c (algebraMap A E x) = algebraMap A' E' (a x))
    (hd : ∀ x, d (j x) = j' (b x)) (z : ModP E p) :
    d (X.generic z) = Y.generic (modMap p c z) := by
  refine DFunLike.congr_fun (localized_ext S p (d.toMonoidHom.comp X.generic)
    (Y.generic.comp (modMap p c).toMonoidHom) ?_) z
  intro x
  change d (X.generic (Ideal.Quotient.mk _ (algebraMap A E x))) =
    Y.generic (Ideal.Quotient.mk _ (c (algebraMap A E x)))
  rw [X.extend, hd, hc, Y.extend, integral_natural X Y a b h]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
