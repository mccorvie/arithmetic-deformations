module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Transport
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseChange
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

local instance primeForPerfect (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "H" => @Prism.ideal p.val _ B' _ T.delta T.prism
local notation "C₁" => B' ⧸ H
local notation "Y" => adamsPullback G R p

open AlgebraicGeometry CochainComplex EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard

/-- Transfer the integral fixed-point morphism from a single presentation
of a dense smooth algebra to the actual perfect-prism Laurent chart. -/
public theorem affine_integral [Fact p.val.Prime] (hD : D.IsCechAlexander)
    (S : CommAlgCat.{u} C₁) :
    letI := T.delta
    letI : Algebra C C₁ := T.residue.toAlgebra
    let Z := CommAlgCat.of C₁ (C₁ ⊗[C] Y)
    ∀ (j : S ⟶ Z), CompleteTests p.val j.hom.toRingHom →
    ∀ (F : RelativeCech p S) (E : RelativeLaurent F T.e), E.HasIntegralComparison →
      let W := AdicCompletion (Ideal.span {(p.val : S)}) S
      let η := Spec (CommRingCat.of (Localization.Away (p.val : W)))
      ∃ c : integralSections η ⟶ FiniteFixed.lift.{u}.obj
        (mappingCocone (𝟙 _ - L.laurentFrobenius)),
        IsIso ((FiniteFixed.derivedReduction p.val).map c) := by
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
  exact integral_of_diagram E h L.frob f hf hq

/-- A morphism inducing bijections on complete tests identifies the two
generic fibres, including the case where the localization vanishes. -/
public theorem generic_iso {X Z : Type u} [CommRing X] [CommRing Z] {q : ℕ}
    {j : X →+* Z} (hj : CompleteTests q j) :
    let X' := AdicCompletion (Ideal.span {(q : X)}) X
    let Z' := AdicCompletion (Ideal.span {(q : Z)}) Z
    Nonempty (Spec (CommRingCat.of (Localization.Away (q : Z'))) ≅
      Spec (CommRingCat.of (Localization.Away (q : X')))) := by
  intro X' Z'
  obtain ⟨e, _⟩ := hj.equiv
  let b := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (q : X'))
    (Localization.Away (q : X')) (T := Submonoid.powers (q : Z'))
    (Localization.Away (q : Z')) e (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (map_natCast e q))
  exact ⟨asIso (Spec.map b.toCommRingCatIso.hom)⟩

private theorem tensor_precompletion (k L₀ U : Type u) [CommRing k] [CommRing L₀] [CommRing U]
    [Algebra k L₀] [Algebra k U] [Algebra.Smooth k U] (q : ℕ) :
    let Y' := AdicCompletion (Ideal.span {(q : U)}) U
    ∃ (S : CommAlgCat.{u} L₀) (_ : Algebra.Smooth L₀ S)
        (j : S ⟶ CommAlgCat.of L₀ (L₀ ⊗[k] Y')), CompleteTests q j.hom.toRingHom := by
  intro Y'
  let f := IsScalarTower.toAlgHom k U Y'
  let g := Algebra.TensorProduct.map (R := k) (AlgHom.id L₀ L₀) f
  exact ⟨CommAlgCat.of L₀ (L₀ ⊗[k] U), inferInstanceAs (Algebra.Smooth L₀ (L₀ ⊗[k] U)),
    CommAlgCat.ofHom g, tensor_tests q f (completion_tests q)⟩

/-- The base change of the completed Adams pullback has a smooth
precompletion over the residue ring of the perfect target. -/
public theorem smooth_precompletion [Fact p.val.Prime] (V : Chart G R) :
    letI : Algebra C C₁ := T.residue.toAlgebra
    ∃ (S : CommAlgCat.{u} C₁) (_ : Algebra.Smooth C₁ S)
        (j : S ⟶ CommAlgCat.of C₁ (C₁ ⊗[C] Y)), CompleteTests p.val j.hom.toRingHom := by
  let : Algebra (A ⧸ G.I) C := (completedResidue G p).toAlgebra
  let : Algebra C C₁ := T.residue.toAlgebra
  let := V.smooth
  let : Algebra.Smooth C (C ⊗[A ⧸ G.I] R) := inferInstance
  exact tensor_precompletion C C₁ (C ⊗[A ⧸ G.I] R) p.val

end Masullo.ADIV.Interpolation.NearbyCycles
