module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfect
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Site

/-! Complete II.3.8.4.1. One smooth affine input gives the fixed-point
formula on every Laurent chart obtained by perfect base change. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory TauCeti PrimeComparison CrystallinePullback
open scoped Simplicial TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

-- Reuse the instance in the target to avoid reducing the entire derived expression.
attribute [local instance] LaurentChart.integralEtalePrime

open AlgebraicGeometry CochainComplex EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard

private theorem reduction_precomp {A B C : DerivedCategory AddCommGrpCat.{u+1}}
    (m : ℕ) (e : A ≅ B) {c : B ⟶ C}
    (hc : IsIso ((FiniteFixed.derivedReduction m).map c)) :
    IsIso ((FiniteFixed.derivedReduction m).map (e.hom ≫ c)) := by
  rw [Functor.map_comp]
  infer_instance

/-- The single integral comparison after perfect base change. -/
public theorem integral_smooth (hD : D.IsCechAlexander)
    (hc : letI := T.delta
          ∀ (S : CommAlgCat.{u} (B' ⧸ T.prism.ideal)), Algebra.Smooth (B' ⧸ T.prism.ideal) S →
            let W := AdicCompletion (Ideal.span {(p.val : S)}) S
            Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ (F : RelativeCech p S) (E : RelativeLaurent F T.e), E.HasIntegralComparison) :
    ∃ c : integralSections (genericFibre T R) ⟶ FiniteFixed.lift.{u}.obj
        (mappingCocone (𝟙 _ - L.laurentFrobenius)),
        IsIso ((FiniteFixed.derivedReduction p.val).map c) := by
  let := T.delta
  let : Algebra (CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p))
      (B' ⧸ T.prism.ideal) := T.residue.toAlgebra
  obtain ⟨S, hs, j, hj⟩ := smooth_precompletion (T := T) V
  obtain ⟨F, ⟨E⟩⟩ := nearbyCycles_affineBasis_exists p T.prism T.bounded T.e T.generated S hs
  have := hs
  have h := integral_one_presentation p T.prism T.perfect T.e T.generated S (hc S hs) F E
  obtain ⟨c, h₁⟩ := affine_integral L hD S j hj F E h
  let C₁ := B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)
  let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
  let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R rRing rAlgebra p
  let base := TensorProduct C₀ C₁ Y
  let W := AdicCompletion (Ideal.span {(p.val : S)}) S
  let η := Spec (CommRingCat.of (Localization.Away (p.val : W)))
  have hi : Nonempty (genericFibre T R ≅ η) := generic_iso (X := S) (Z := base) (j := j.hom.toRingHom) hj
  obtain ⟨i⟩ := hi
  obtain ⟨b⟩ := sections_iso i
  exact ⟨b.hom ≫ c, reduction_precomp p.val b h₁⟩

/-- The same integral comparison on smooth affines used in
`nearbyCycles_affineBasis_of_integral` implies the original affine formula.
It suffices to supply one presentation per nonempty generic fibre.
The scalar-extended completion is allowed to be nonsmooth as an ordinary algebra. -/
public theorem affine_etale_of_smooth (hD : D.IsCechAlexander) (r : ℕ+)
    (hc : letI := T.delta
          ∀ (S : CommAlgCat.{u} (B' ⧸ T.prism.ideal)), Algebra.Smooth (B' ⧸ T.prism.ideal) S →
            let W := AdicCompletion (Ideal.span {(p.val : S)}) S
            Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ (F : RelativeCech p S) (E : RelativeLaurent F T.e), E.HasIntegralComparison) :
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
    let φ := HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U)) ComplexShape.embeddingUpNat
    let fixed := finiteFixedPoints K φ (p.val ^ r.val)
    ∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (CategoryTheory.Limits.IsTerminal O) ∧
      let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (Opposite.op O)
      Nonempty (DerivedCategory.Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ DerivedCategory.Q.obj
          ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _).obj fixed)) := by
  obtain ⟨c, h₁⟩ := integral_smooth L hD hc
  exact L.affine_etale_of_integral c h₁ r

end Masullo.ADIV.Interpolation.NearbyCycles
