module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Comparison
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonReduction

/-! Complete II.3.8.4.1. Specialization of the affine-basis assertion to
the base of the prism when its quotient is absolutely integrally closed. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Over an absolutely integrally
closed base, the comparison for the identity algebra has the full family
of compatible coefficient maps for every presentation. -/
public theorem nearbyCycles_affineBasis_of_absolute {T : Type u} [CommRing T]
    (p : Nat.Primes) [Fact p.val.Prime] [δ : DeltaRing p.val T]
    (P : Prism p.val T) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) (e : T)
    (he : P.ideal = Ideal.span {e}) (hB : IsAbsolutelyIntegrallyClosed (T ⧸ P.ideal)) :
    let R := CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal)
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
      let fibre := (CochainComplex.mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧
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
  intro R
  have hs : Algebra.Smooth (T ⧸ P.ideal) R :=
    inferInstanceAs (Algebra.Smooth (T ⧸ P.ideal) (T ⧸ P.ideal))
  refine nearbyCycles_affineBasis_of_common p P hb e he R hs perf (fun _ => ?_)
  obtain ⟨D, ⟨L⟩⟩ := nearbyCycles_affineBasis_exists p P hb e he R hs
  exact ⟨D, L, NearbyCycles.Absolute.common P L he hb perf hB⟩

end Masullo.ADIV.Interpolation
