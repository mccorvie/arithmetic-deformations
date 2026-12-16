module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Comparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ArtinSchreier
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth

/-! Complete II.3.8.4.1. Fixed cohomology modulo p at the base algebra
is the Artin–Schreier complex of a single characteristic-p ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory CochainComplex PrimeComparison ArtinSchreier FiniteFixed TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

/-- Realize a chain quasi-isomorphism in the coefficient universe of
the small étale site. -/
public def realize {K L : CochainComplex AddCommGrpCat.{u} ℤ} (f : K ⟶ L) (h : QuasiIso f) :
    FiniteFixed.lift.{u}.obj K ≅ FiniteFixed.lift.{u}.obj L := by
  have : IsIso (FiniteFixed.lift.{u}.map f) := by
    simp only [FiniteFixed.lift, Functor.comp_map, DerivedCategory.isIso_Q_map_iff_quasiIso,
      HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
    exact h
  exact asIso (FiniteFixed.lift.{u}.map f)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "R" => CommRingCat.of E
local notation "F" => CommRingCat.ofHom (frobenius p e E)

/-- Integral fibre identification for any presentation of the base ring. -/
public def integralIso (hb : P.IsBounded) :
    FiniteFixed.lift.{u}.obj (singleFibre R (F)) ≅
      FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - cochains.map L.frob)) :=
  realize (toFibre P E L hb) (quasiIso_toFibre P E L hb)

/-- Identification for all moduli, with the finite fixed-point model
of the statement on the right. -/
public def finiteIso (hb : P.IsBounded) (m : ℕ) :
    FiniteFixed.lift.{u}.obj (finiteFixedPoints (singleGroup.obj R) (singleGroup.map (F)) m) ≅
      FiniteFixed.lift.{u}.obj (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) m) :=
  realize (toFixed P E L hb m) (quasiIso_toFixed P E L hb m)

/-- The finite isomorphism is induced by the specified comparison of fibres. -/
public theorem finiteIso_hom (hb : P.IsBounded) (m : ℕ) :
    (finiteIso P E L hb m).hom = FiniteFixed.lift.{u}.map (toFixed P E L hb m) := by rfl

/-- The scalar cone projects onto the alternating quotient complex for
the chosen constant presentation, by regularity on the prism and its
localization. This needs no torsion-freeness of the quotient T/(e). -/
public theorem quasiIso_baseProjection (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    let D := laurent p P hb e E
    QuasiIso (fixedToFibre p D.frob (relative_reduced_frob D)) := by
  intro D
  apply quasiIso_fixedToFibre
  intro a
  exact regular_laurent D a
    (CrystallinePullback.relative_prime_regular p (P := P) ⟨e, he⟩ hb perf (cech p P hb) a)

/-- The fixed complex of Frobenius on the single localized ring modulo
p is computed by the ordinary Artin–Schreier complex. Both inclusions
into alternating cochains here are the degree-zero augmentations. -/
public def singleModPIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    FiniteFixed.lift.{u}.obj
      (finiteFixedPoints (singleGroup.obj R) (singleGroup.map (F)) p.val) ≅
      FiniteFixed.lift.{u}.obj (artinSchreier p R) := by
  let D := laurent p P hb e E
  exact realize _ (quasiIso_finiteMap R (F) p.val) ≪≫
    realize (fixedToFibre p D.frob (relative_reduced_frob D))
      (quasiIso_baseProjection P E he hb perf) ≪≫
    (realize (reducedMap R p) (quasiIso_reducedMap R p)).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. At the coefficient
algebra, for every choice of relative Laurent presentation the actual
mod-p fixed complex is computed by the single two-term complex
E/p → E/p with differential x ↦ x − xᵖ. -/
public def modPIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    FiniteFixed.lift.{u}.obj
      (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) p.val) ≅
      FiniteFixed.lift.{u}.obj (artinSchreier p R) :=
  (finiteIso P E L hb p.val).symm ≪≫ singleModPIso P E he hb perf

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
