module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonReduction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfect
public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale

/-! Complete II.3.8.4.1. Comparison of the perfect base change of a marked
diagram with the relative model before completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory TauCeti PrimeComparison CrystallinePullback
open scoped Simplicial TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local instance primeCommonPerfect (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "H" => @Prism.ideal p.val _ B' _ T.delta T.prism
local notation "C₁" => B' ⧸ H
local notation "Y" => adamsPullback G R p

open AlgebraicGeometry CochainComplex EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard

/-- Transfer the common target from a single presentation
of a dense smooth algebra to the actual perfect-prism Laurent chart. -/
public theorem affine_common [Fact p.val.Prime] (hD : D.IsCechAlexander)
    (S : CommAlgCat.{u} C₁) :
    letI := T.delta
    letI : Algebra C C₁ := T.residue.toAlgebra
    let Z := CommAlgCat.of C₁ (C₁ ⊗[C] Y)
    ∀ (j : S ⟶ Z), CompleteTests p.val j.hom.toRingHom →
    ∀ (F : RelativeCech p S) (E : RelativeLaurent F T.e), E.HasCommonTarget →
      let W := AdicCompletion (Ideal.span {(p.val : S)}) S
      let η := Spec (CommRingCat.of (Localization.Away (p.val : W)))
      Nonempty (CommonTarget p.val (integralSections η) (FiniteFixed.lift.{u}.obj
        (mappingCocone (𝟙 _ - L.laurentFrobenius)))) := by
  let := T.delta
  let : Algebra C C₁ := T.residue.toAlgebra
  intro Z j hj F E h W η
  obtain ⟨v, P, b, hb⟩ := laurent_family L hD
  obtain ⟨f, hf, hq⟩ := indexed_comparison E L.charts L.laurent L.loc j T.generated hj P b
    L.localizes (fun θ x => L.loc_natural θ x) L.frob (by
      intro a x
      let := (L.stage a).delta
      let := (P.atDeg a).point.delta
      exact (L.frob_loc a _).trans
        (congrArg (L.loc a) (DeltaRing.map_frobenius (b.hom.app a).hom (hb a) x).symm))
  exact common_of_diagram E h L.frob f hf hq

end Masullo.ADIV.Interpolation.NearbyCycles
