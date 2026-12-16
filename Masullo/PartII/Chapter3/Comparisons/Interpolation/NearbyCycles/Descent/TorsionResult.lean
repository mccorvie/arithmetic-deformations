module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionSections

/-! Complete II.3.8.4.1. Derived generic descent from the
individual affine recovery maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open TauCeti PrimeComparison FiniteFixed Generic Points ArcResolution
attribute [local instance] AffineCris.cochainSigns

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
  {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- When the affine recovery maps are equivalences modulo p on all the
perfected terms, descent is equivalent to recovery at the original ring. -/
public theorem edge_iff_base (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    [∀ n, Injective (I.X n)] (t : sheaves p.val ⟶ I)
    (h : ∀ a, QuasiIso ((modCoefficients p.val).map
      ((recovery t).app ((rings he D).obj a)))) :
    QuasiIso ((reduction p.val).map (edge he D)) ↔
      QuasiIso ((modCoefficients p.val).map ((recovery t).app (CommRingCat.of R))) := by
  apply ArcResolution.edge_iff P he D hp t
  exact total_reduction p.val (Functor.whiskerLeft (rings he D) (recovery t))
    (fun a ↦ generic_divisible p.val p.val p.property.ne_zero ((rings he D).obj a))
    (fun a ↦ arc_divisible (I := I) p.val p.property.ne_zero ((rings he D).obj a)) h

/-- Uniform recovery at affine rings in characteristic-p coefficients
suffices at every p-power, using any injective resolution on the arc site. -/
public theorem edge_of_recovery (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : ∀ (J : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ)
      [∀ n, Injective (J.X n)] (t : sheaves p.val ⟶ J), QuasiIso t →
        ∀ B, QuasiIso ((modCoefficients p.val).map ((recovery t).app B))) (r : ℕ) :
    QuasiIso ((reduction (p.val ^ r)).map (edge he D)) := by
  obtain ⟨J, hJ, t, ht⟩ := ArcResolution.exists_injective.{u} p.val
  have hr := h J t ht
  exact edge_pow he D ((edge_iff_base P he D hp t (fun a ↦ hr _)).mpr (hr _)) r


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
