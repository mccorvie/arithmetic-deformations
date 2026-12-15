module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Sections
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed

/-!
# The affine étale comparison from a single integral morphism

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1816–1838).
Complete, Theorem II.3.8.4.1 and (II.3.8.4.4), p. 211
(`2:thm:p-etale`, `2:eq:p-etale-affine`, lines 17494–17523).

Both editions invoke Bhatt–Scholze, Theorem 9.1. The reduction below
leaves the construction of an integral morphism and the verification of
its mod-p comparison as inputs. No higher comparison maps are required.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open AlgebraicGeometry CategoryTheory Limits CochainComplex TauCeti
open EtaleCoefficients FiniteFixed

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {p : Nat.Primes} {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
  {T : PerfectTarget p N B'} {R : Type u} [rRing : CommRing R]
  [rAlgebra : Algebra (A ⧸ G.I) R] {V : Chart G R} {D : MarkedDiagram N V p}
  (L : LaurentChart T D)

local instance integralEtalePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance integralEtaleNeZero (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Given an integral comparison invertible
after derived reduction modulo p, the actual étale sections with finite
coefficients are isomorphic to the lifted Laurent fixed points. -/
def etaleIsoOfModP {η : Scheme.{u}}
    (c : integralSections η ⟶ FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - L.laurentFrobenius)))
    (one : IsIso ((FiniteFixed.derivedReduction p.val).map c)) (r : ℕ) :
    value η (p.val ^ r) ≅ FiniteFixed.lift.{u}.obj (L.fixedPoints r) :=
  (integralReductionIso η (p.val ^ r)).symm ≪≫
    L.fixedPointsIsoOfModP c (by rw [FiniteFixed.compare, isIso_comp_right_iff]; exact one) r

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The conclusion of `affine_etale` from
one morphism in the large derived category and invertibility of its
derived reduction modulo p. The Čech condition would enter the construction
of that morphism, and is unnecessary for this implication. -/
theorem affine_etale_of_integral
    (c : integralSections (genericFibre T R) ⟶
      FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - L.laurentFrobenius)))
    (one : IsIso ((FiniteFixed.derivedReduction p.val).map c)) (r : ℕ+) :
    let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
    let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
    let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R rRing rAlgebra p
    letI : Algebra C₀ C₁ := T.residue.toAlgebra
    let base := TensorProduct C₀ C₁ Y
    let T₁ := AdicCompletion (Ideal.span {(p.val : base)}) base
    let η := Spec (CommRingCat.of (Localization.Away (p.val : T₁)))
    let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p.val ^ r.val))))
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
    let K := (total.obj (L.laurent ⋙ U)).extend ComplexShape.embeddingUpNat
    let φ := HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U))
      ComplexShape.embeddingUpNat
    let fixed := finiteFixedPoints K φ (p.val ^ r.val)
    ∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (IsTerminal O) ∧
      let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (Opposite.op O)
      Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
          ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed)) :=
  (affine_model_iff T R r _).mpr ⟨L.etaleIsoOfModP c one r.val⟩

end Masullo.ADIV.PrimeComparison.LaurentChart
