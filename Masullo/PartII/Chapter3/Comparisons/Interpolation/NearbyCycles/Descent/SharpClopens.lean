module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericConstants

/-! Complete II.3.8.4.1. Naturality of locally constant functions for a
multiplicative correspondence, with no choice of points in the spectra. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TopologicalSpace PrimeSpectrum PrismTilt

variable {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

/-- The continuous map underlying affine pullback. -/
@[expose] public def pull (a : A →+* A') : C(PrimeSpectrum A', PrimeSpectrum A) :=
  ⟨comap a, continuous_comap a⟩

private def inverseImage (a : A →+* A') (s : Clopens (PrimeSpectrum A)) :
    Clopens (PrimeSpectrum A') :=
  ⟨comap a ⁻¹' (s : Set _), s.isClopen'.preimage (continuous_comap a)⟩

private def image (a : A →+* A') (x : {x : A // IsIdempotentElem x}) :
    {x : A' // IsIdempotentElem x} :=
  ⟨a x.val, x.property.map a⟩

private theorem inverseImage_basic (a : A →+* A') (x : {x : A // IsIdempotentElem x}) :
    inverseImage a (isIdempotentElemEquivClopens x) =
      isIdempotentElemEquivClopens (image a x) :=
  SetLike.ext fun _ ↦ Iff.rfl

variable (e : {x : A // IsIdempotentElem x} ≃ {x : B // IsIdempotentElem x})
    (e' : {x : A' // IsIdempotentElem x} ≃ {x : B' // IsIdempotentElem x})
    (f : A →* B) (f' : A' →* B')

private theorem preimage (hf : ∀ x, (e x).val = f x.val) (hf' : ∀ x, (e' x).val = f' x.val)
    (a : A →+* A') (b : B →+* B') (h : ∀ x, b (f x) = f' (a x))
    (s : Clopens (PrimeSpectrum A)) :
    inverseImage b (clopensOfMultiplicativeEquiv e f hf s) =
      clopensOfMultiplicativeEquiv e' f' hf' (inverseImage a s) := by
  obtain ⟨x, rfl⟩ := isIdempotentElemEquivClopens.surjective s
  rw [clopensOfMultiplicativeEquiv_apply, inverseImage_basic, inverseImage_basic,
    clopensOfMultiplicativeEquiv_apply]
  apply congrArg isIdempotentElemEquivClopens
  apply Subtype.ext
  change b (e x).val = _
  rw [hf, hf']
  exact h x.val

/-- A square of multiplicative maps inducing equivalences on idempotents
gives a square of ring equivalences on locally constant functions. -/
public theorem constants_natural (hf : ∀ x, (e x).val = f x.val)
    (hf' : ∀ x, (e' x).val = f' x.val)
    (a : A →+* A') (b : B →+* B') (h : ∀ x, b (f x) = f' (a x))
    {R : Type*} [CommRing R] (u : LocallyConstant (PrimeSpectrum A) R) :
    LocallyConstant.comap (pull b) (constantsEquiv (clopensOfMultiplicativeEquiv e f hf) R u) =
      constantsEquiv (clopensOfMultiplicativeEquiv e' f' hf') R
        (LocallyConstant.comap (pull a) u) := by
  ext y
  rw [LocallyConstant.coe_comap_apply, constantsEquiv_apply_iff]
  let r := constantsEquiv (clopensOfMultiplicativeEquiv e' f' hf') R
    (LocallyConstant.comap (pull a) u) y
  let s : Clopens (PrimeSpectrum A) := ⟨_, u.isLocallyConstant.isClopen_fiber r⟩
  change y ∈ inverseImage b (clopensOfMultiplicativeEquiv e f hf s)
  rw [preimage e e' f f' hf hf' a b h]
  exact (constantsEquiv_apply_iff _ (LocallyConstant.comap (pull a) u) y r).mp rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
