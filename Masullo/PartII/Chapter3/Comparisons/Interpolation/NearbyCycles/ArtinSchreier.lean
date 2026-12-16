module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Reduction
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Total
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete II.3.8.4.1. Absolute Frobenius and Artin–Schreier on the relative Laurent diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open AlgebraicGeometry CategoryTheory PrimeComparison ArtinSchreier FiniteFixed TauCeti
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R}
    {e : T} (E : RelativeLaurent D e)

local notation:max "M" a:arg => Submonoid.closure (Set.range (fun n : ℕ =>
  algebraMap T (D.rings.obj a) ((DeltaRing.frobenius p.val T)^[n] e)))

/-- Torsion-freeness passes to the localization of the Frobenius orbit. -/
public theorem regular_laurent (a : SimplexCategory)
    (h : IsLeftRegular (p.val : D.rings.obj a)) : IsLeftRegular (p.val : E.rings.obj a) := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (M a) (E.rings.obj a) := E.localizes a
  have := IsLocalization.flat (E.rings.obj a) (M a)
  have hr : IsSMulRegular (D.rings.obj a) (p.val : D.rings.obj a) := h
  have hf : IsSMulRegular (E.rings.obj a) (algebraMap _ _ (p.val : D.rings.obj a)) := hr.of_flat
  rw [map_natCast] at hf
  exact hf

/-- Relative Laurent Frobenius reduces to the p-th power on the entire
localized ring, even at fractions with iterated denominators. -/
public theorem relative_frob_mod (a : SimplexCategory) (x : E.rings.obj a) :
    let q := Ideal.Quotient.mk (Ideal.span {(p.val : E.rings.obj a)})
    q ((E.frob.app a).hom x) = q x ^ p.val := by
  intro π
  let ψ := (E.frob.app a).hom
  have hp : (p.val : E.rings.obj a ⧸ Ideal.span {(p.val : E.rings.obj a)}) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let := (D.point a).delta
  have h (y : D.rings.obj a) : π (ψ (E.loc a y)) = π (E.loc a y) ^ p.val := by
    rw [E.frob_loc, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]
  let := (E.loc a).toAlgebra
  have : IsLocalization (M a) (E.rings.obj a) := E.localizes a
  obtain ⟨⟨y, s⟩, he⟩ := IsLocalization.surj (M a) x
  change x * E.loc a s = E.loc a y at he
  have hs : IsUnit (π (E.loc a s)) := (IsLocalization.map_units (E.rings.obj a) s).map π
  apply (hs.pow p.val).mul_right_cancel
  change π (ψ x) * π (E.loc a s) ^ p.val = π x ^ p.val * π (E.loc a s) ^ p.val
  rw [← h s, ← map_mul, ← map_mul, he, h y, h s, ← mul_pow, ← map_mul, he]

/-- The reduction equality on the cosimplicial rings. -/
public theorem relative_reduced_frob : (reduced p).map E.frob = power p E.rings := by
  refine NatTrans.ext (funext fun a => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {(p.val : E.rings.obj a)}) x
  exact relative_frob_mod E a z


section Perfect

variable (P : Prism p.val T)
    {Y : CommAlgCat.{u} (T ⧸ P.ideal)} [Algebra.Smooth (T ⧸ P.ideal) Y]
    {A : RelativeCech p Y} (L : RelativeLaurent A e)


/-- Modulo p the integral scalar cone and Frobenius fibre over a
perfect base compute the two-row étale object on the characteristic-p
Laurent diagram. This statement makes no identification of the generic
fibre with those characteristic-p schemes. -/
public def modPFibreEtaleIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    FiniteFixed.lift.{u}.obj
      (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) p.val) ≅
        Q.obj ((etaleTotal p).obj L.rings) := by
  have hr (a) := regular_laurent L a (CrystallinePullback.relative_prime_regular p (P := P) ⟨e, he⟩ hb perf A a)
  have hs := quasiIso_fixedToFibre p L.frob (relative_reduced_frob L) hr
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)
  let f := fixedToFibre p L.frob (relative_reduced_frob L)
  have h : QuasiIso (U.map f) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).mpr hs
  have : IsIso (Q.map (U.map f)) := (isIso_Q_map_iff_quasiIso _ _).mpr h
  exact asIso (Q.map (U.map f)) ≪≫ Q.mapIso (U.mapIso ((alternatingFibreIso p).app L.rings)) ≪≫
    Q.mapIso ((liftedTotalIso p).app L.rings)

open EtaleCoefficients CochainComplex

local notation "Yhat" => AdicCompletion (Ideal.span {(p.val : Y)}) Y
local notation "η" => Spec (CommRingCat.of (Localization.Away (p.val : Yhat)))

/-- The mod-p test for the integral arrow compares the small étale
sections on the generic fibre with the Artin–Schreier totalization of
the reduced Laurent diagram. -/
public def genericComparison (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (c : integralSections (η) ⟶ FiniteFixed.lift.{u}.obj
      (mappingCocone (𝟙 _ - cochains.map L.frob))) :
    value (η) p.val ⟶ Q.obj ((etaleTotal p).obj L.rings) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  exact (integralReductionIso (η) p.val).inv ≫
    (FiniteFixed.derivedReduction p.val).map c ≫ ((liftedReductionIso _ p.val) ≪≫
      (modPFibreEtaleIso P L he hb perf)).hom

/-- The Artin–Schreier test detects exactly the integral comparison
condition used by the coefficient tower. -/
public theorem integral_iff_genericComparison (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    L.HasIntegralComparison ↔
      ∃ c, IsIso (genericComparison P L he hb perf c) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have test (c : integralSections (η) ⟶ FiniteFixed.lift.{u}.obj
      (mappingCocone (𝟙 _ - cochains.map L.frob))) :
      IsIso (genericComparison P L he hb perf c) ↔
        IsIso ((FiniteFixed.derivedReduction p.val).map c) := by
    rw [genericComparison, isIso_comp_left_iff, isIso_comp_right_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, (test c).mpr hc⟩, fun ⟨c, hc⟩ => ⟨c, (test c).mp hc⟩⟩

end Perfect
end Masullo.ADIV.Interpolation.NearbyCycles
