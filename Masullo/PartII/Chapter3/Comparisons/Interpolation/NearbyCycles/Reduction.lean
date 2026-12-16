module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Existence
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Assembly
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed

/-! Complete II.3.8.4.1. Reduction of the affine formula to the integral comparison modulo p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

/-- Existence of an integral morphism to the Frobenius fibre inducing an
isomorphism on derived reduction modulo p. No assertion about higher
reductions or their compatible lifts is included here. -/
@[expose] public def RelativeLaurent.HasIntegralComparison
    {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    {D : RelativeCech p R} {e : T} (E : RelativeLaurent D e) : Prop :=
  let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
  let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let alt := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  let K := (alt.obj (E.rings ⋙ U)).extend ComplexShape.embeddingUpNat
  let φ := HomologicalComplex.extendMap (alt.map (Functor.whiskerRight E.frob U)) ComplexShape.embeddingUpNat
  let fibre := (CochainComplex.mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧
  ∃ c : EtaleCoefficients.integralSections Y ⟶ FiniteFixed.lift.{u}.obj fibre,
    IsIso ((FiniteFixed.derivedReduction p.val).map c)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine-basis conclusion,
including existence, resolutions and all adjacent coefficient squares,
follows from the integral comparison modulo p for each Laurent diagram. -/
public theorem nearbyCycles_affineBasis_of_integral {T : Type u} [CommRing T] (p : Nat.Primes) [Fact p.val.Prime]
    [δ : DeltaRing p.val T] (P : Prism p.val T) (_hb : P.IsBounded)
    (e : T)
    (_he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (smooth : Algebra.Smooth (T ⧸ P.ideal) R)
    (hc : ∀ (D : RelativeCech p R) (E : RelativeLaurent D e), E.HasIntegralComparison) :
    (∃ D : RelativeCech p R, Nonempty (RelativeLaurent D e)) ∧
    ∀ (D : RelativeCech p R) (E : RelativeLaurent D e),
      let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
      let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
      let m := fun r : ℕ => p.val ^ (r+1)
      let Z := fun r => AddCommGrpCat.of (ULift.{u+1} (ZMod (m r)))
      let constant := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}
      let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
      let alt := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
      let K := (alt.obj (E.rings ⋙ U)).extend ComplexShape.embeddingUpNat
      let φ := HomologicalComplex.extendMap (alt.map (Functor.whiskerRight E.frob U)) ComplexShape.embeddingUpNat
      let fibre := (CochainComplex.mappingCone (𝟙 _ - φ))⟦(-1 : ℤ)⟧
      let mult := fun r => m r • 𝟙 fibre
      let lift := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
      ∃ (I : ∀ r, InjectiveResolution (constant.obj (Z r))) (O : Y.Etale), Nonempty (IsTerminal O) ∧
        let sections := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op O)
        let glob := sections.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
        let ext := ComplexShape.embeddingUpNat
        ∃ cmp : ∀ r, glob.obj ((I r).cocomplex.extend ext) ≅ lift.obj (CochainComplex.mappingCone (mult r)),
          (∀ r, Nonempty (lift.obj (CochainComplex.mappingCone (mult r)) ≅
            lift.obj (finiteFixedPoints K φ (m r)))) ∧
          ∀ r, ∃ (π : Z (r+1) ⟶ Z r) (α : (I (r+1)).cocomplex ⟶ (I r).cocomplex)
            (sq : mult (r+1) ≫ 𝟙 fibre = (p.val • 𝟙 fibre) ≫ mult r),
            (∀ x : ZMod (m (r+1)), (π (ULift.up x)).down =
              ZMod.castHom (show m r ∣ m (r+1) from pow_dvd_pow _ (Nat.le_succ _)) _ x) ∧
            (I (r+1)).ι ≫ α = (CochainComplex.single₀ _).map (constant.map π) ≫ (I r).ι ∧
            glob.map (HomologicalComplex.extendMap α ext) ≫ (cmp r).hom =
              (cmp (r+1)).hom ≫ lift.map (CochainComplex.mappingCone.map _ _ _ _ sq) := by
  refine ⟨nearbyCycles_affineBasis_exists p P _hb e _he R smooth, ?_⟩
  intro D E Rhat Y m Z constant U alt K φ fibre mult lift
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  obtain ⟨c, one⟩ := hc D E
  obtain ⟨I, O, terminal, cmp, compat⟩ :=
    NearbyCycles.compatible_resolutions Y p.val (X := fibre) c one
  exact ⟨I, O, terminal, cmp, fun r => ⟨FiniteFixed.liftedConeIso φ (m r)⟩, compat⟩

end Masullo.ADIV.Interpolation
