module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericConstants
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ClearRootKernel

/-! Complete II.3.8.4.1. Multiplicative tilting of the generic ring
and the comparison of finite constants without transversality. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
open TauCeti Perfection TopologicalSpace

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation) [Fact (¬IsUnit (p : T ⧸ P.ideal))]

local notation "B" => T ⧸ P.ideal
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "W" => Localization.Away (p : B)

/-- Multiplicative comparison on the generic opens, with p-torsion allowed. -/
public def genericRootsWithTorsion (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) :
    Localization.Away (equiv P D perf (π D.gen)) ≃* Perfection (W) p := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  let t := equiv P D perf (π D.gen)
  let q : PreTilt B p ≃* Perfection B p := (quotientMulEquiv p (Ideal.span {(p : B)})).symm
  have h : Associated (coeffMonoidHom B p 0 (q t)) (p : B) :=
    (roots_zero t).symm ▸ sharp P D hb perf
  have : IsLocalization.Away (coeffMonoidHom B p 0 (q t)) (W) :=
    IsLocalization.Away.of_associated h.symm
  exact scaledEquiv q t (clear_root_kernel P D perf (W) _ h) (root_closed_image P D perf (W))

/-- The zeroth coefficient of the extension is the image of sharp. -/
public theorem genericRootsWithTorsion_zero (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (x : PreTilt B p) :
    letI := PrimeComparison.boundedPrism_residue_complete P hb D
    coeffMonoidHom (W) p 0 (genericRootsWithTorsion P D hb perf
      (algebraMap _ (Localization.Away (equiv P D perf (π D.gen))) x)) =
      algebraMap B (W) x.untilt := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  let t := equiv P D perf (π D.gen)
  let q : PreTilt B p ≃* Perfection B p := (quotientMulEquiv p (Ideal.span {(p : B)})).symm
  have h : Associated (coeffMonoidHom B p 0 (q t)) (p : B) :=
    (roots_zero t).symm ▸ sharp P D hb perf
  have : IsLocalization.Away (coeffMonoidHom B p 0 (q t)) (W) :=
    IsLocalization.Away.of_associated h.symm
  refine (congrArg (coeffMonoidHom (W) p 0) (scaledEquiv_apply q t
    (clear_root_kernel P D perf (W) _ h) (root_closed_image P D perf (W)) x)).trans ?_
  exact congrArg (algebraMap B (W)) (roots_zero x)

variable (E : Type*) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E]

/-- Clopens of the actual Laurent reduction and of the generic fibre. -/
public def genericClopensWithTorsion (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) :
    Clopens (PrimeSpectrum (ModP E p)) ≃o Clopens (PrimeSpectrum (W)) := by
  let i := (laurent P D perf E).toMulEquiv.trans (genericRootsWithTorsion P D hb perf)
  let e := i.toEquiv.subtypeEquiv (p := IsIdempotentElem) (q := IsIdempotentElem) (fun x => by
    change x * x = x ↔ i x * i x = i x
    rw [← map_mul,i.injective.eq_iff])
  exact clopensOfMultiplicativeEquiv (e.trans (constantIdempotents (W) p))
    ((coeffMonoidHom _ p 0).comp i.toMonoidHom) (fun x => constantIdempotents_apply (W) p (e x))

/-- Comparison of the locally constant functions on the two spectra. -/
public def genericConstantsWithTorsion (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (R : Type*) [CommRing R] :
    LocallyConstant (PrimeSpectrum (ModP E p)) R ≃+* LocallyConstant (PrimeSpectrum (W)) R :=
  constantsEquiv (genericClopensWithTorsion P D E hb perf) R

/-- In particular the comparisons commute with reduction of finite coefficients. -/
public theorem genericConstantsWithTorsion_map (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (f : LocallyConstant (PrimeSpectrum (ModP E p)) R) :
    genericConstantsWithTorsion P D E hb perf S (f.map g) =
      (genericConstantsWithTorsion P D E hb perf R f).map g :=
  constantsEquiv_map _ g f

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
