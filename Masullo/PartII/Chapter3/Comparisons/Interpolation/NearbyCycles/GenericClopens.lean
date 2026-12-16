module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericSharp
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Complete II.3.8.4.1. Comparison of clopens in the no-generator case. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti TopologicalSpace PrimeSpectrum

private def clopensOfIdempotents {U V : Type*} [CommRing U] [CommRing V]
    (e : {x : U // IsIdempotentElem x} ≃ {x : V // IsIdempotentElem x})
    (f : U →* V) (hf : ∀ x, (e x).val = f x.val) :
    Clopens (PrimeSpectrum U) ≃o Clopens (PrimeSpectrum V) := by
  have h (a b) : e (a ⊓ b) = e a ⊓ e b := by
    apply Subtype.ext
    change (e (a ⊓ b)).val = (e a).val * (e b).val
    rw [hf, hf, hf, ← map_mul]
    rfl
  let i : {x : U // IsIdempotentElem x} ≃o {x : V // IsIdempotentElem x} :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        change e a ≤ e b ↔ a ≤ b
        rw [← inf_eq_left, ← h, e.injective.eq_iff, inf_eq_left] }
  exact isIdempotentElemEquivClopens.symm.trans (i.trans isIdempotentElemEquivClopens)

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation) [Fact (¬IsUnit (p : T ⧸ P.ideal))]

/-- The clopens on the generic affine and on the characteristic-p Laurent
open agree, compatibly with products of idempotents. This includes every
model of the localization at the forward Frobenius orbit. -/
public def genericClopens (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : T ⧸ P.ideal))
    (E : Type*) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E] :
    Clopens (PrimeSpectrum (ModP E p)) ≃o
      Clopens (PrimeSpectrum (Localization.Away (p : T ⧸ P.ideal))) := by
  let i := laurent P D perf E
  let e := i.toEquiv.subtypeEquiv (p := IsIdempotentElem) (q := IsIdempotentElem) (fun x => by
    change x * x = x ↔ i x * i x = i x
    rw [← map_mul, i.injective.eq_iff])
  exact (clopensOfIdempotents e i.toMonoidHom (fun _ => rfl)).trans
    (clopensOfIdempotents (genericIdempotents P D hb perf hr)
      ((Perfection.coeffMonoidHom _ p 0).comp (genericRoots P D hb perf hr).toMonoidHom)
      (genericIdempotents_apply P D hb perf hr))

/-- A multiplicative comparison on idempotents gives an order isomorphism of clopens. -/
public def clopensOfMultiplicativeEquiv {U V : Type*} [CommRing U] [CommRing V]
    (e : {x : U // IsIdempotentElem x} ≃ {x : V // IsIdempotentElem x})
    (f : U →* V) (hf : ∀ x, (e x).val = f x.val) :
    Clopens (PrimeSpectrum U) ≃o Clopens (PrimeSpectrum V) :=
  clopensOfIdempotents e f hf

/-- The order isomorphism on clopens sends the basic open of an
idempotent to that of the corresponding idempotent. -/
public theorem clopensOfMultiplicativeEquiv_apply {U V : Type*} [CommRing U] [CommRing V]
    (e : {x : U // IsIdempotentElem x} ≃ {x : V // IsIdempotentElem x})
    (f : U →* V) (hf : ∀ x, (e x).val = f x.val) (x : {x : U // IsIdempotentElem x}) :
    clopensOfMultiplicativeEquiv e f hf (isIdempotentElemEquivClopens x) =
      isIdempotentElemEquivClopens (e x) := by
  change isIdempotentElemEquivClopens
    (e (isIdempotentElemEquivClopens.symm (isIdempotentElemEquivClopens x))) = _
  rw [OrderIso.symm_apply_apply]

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
