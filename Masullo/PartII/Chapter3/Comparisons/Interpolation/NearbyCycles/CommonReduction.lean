module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonTransport
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Empty
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed

/-! Complete II.3.8.4.1. One common target for a smooth affine gives the compatible finite comparisons. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

/-- It suffices to compare a single presentation by a cospan of maps
invertible modulo p. Affines with empty generic fibre need no input. -/
public theorem NearbyCycles.common_one_presentation {T : Type u} [CommRing T]
    (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T] (P : Prism p.val T)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) (e : T)
    (he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R]
    (hc : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
          Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
            ∃ (A : RelativeCech p R) (L : RelativeLaurent A e), L.HasCommonTarget)
    (D : RelativeCech p R) (E : RelativeLaurent D e) : E.HasCommonTarget := by
  let W := AdicCompletion (Ideal.span {(p.val : R)}) R
  let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
  rcases isEmpty_or_nonempty Y with h | h
  · exact common_of_integral E (integral_of_empty P perf he E h)
  · obtain ⟨A, L, hL⟩ := hc h
    exact common_transport L E hL

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine-basis conclusion,
including existence, resolutions and all adjacent coefficient squares,
follows from one common target for the nonempty generic fibre. -/
public theorem nearbyCycles_affineBasis_of_common {T : Type u} [CommRing T] (p : Nat.Primes) [Fact p.val.Prime]
    [δ : DeltaRing p.val T] (P : Prism p.val T) (_hb : P.IsBounded)
    (e : T)
    (_he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (smooth : Algebra.Smooth (T ⧸ P.ideal) R)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (hc : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
          Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
            ∃ (A : RelativeCech p R) (L : RelativeLaurent A e), L.HasCommonTarget) :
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
  have := smooth
  obtain ⟨w⟩ := NearbyCycles.common_one_presentation p P perf e _he R hc D E
  obtain ⟨I, O, terminal, cmp, compat⟩ :=
    NearbyCycles.common_resolutions Y p.val (X := fibre) w
  exact ⟨I, O, terminal, cmp, fun r => ⟨FiniteFixed.liftedConeIso φ (m r)⟩, compat⟩

end Masullo.ADIV.Interpolation
