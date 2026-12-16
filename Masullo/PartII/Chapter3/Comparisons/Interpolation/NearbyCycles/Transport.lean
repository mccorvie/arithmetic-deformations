module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Orbit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Reduction
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Empty
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed

/-! Complete II.3.8.4.1. Transport of the integral comparison between affine models. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory
open TauCeti PrimeComparison AlgebraicTopology FiniteFixed HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
universe u

private theorem lifted_fibre {K L : CochainComplex AddCommGrpCat.{u} ℤ}
    (φ : K ⟶ K) (ψ : L ⟶ L) (f : K ⟶ L) (he : φ ≫ f = f ≫ ψ) (hf : QuasiIso f) :
    IsIso (FiniteFixed.lift.{u}.map (fibreMap φ ψ f he)) := by
  simp only [FiniteFixed.lift, Functor.comp_map, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
  have e := (isIso_Q_map_iff_quasiIso _ _).mpr hf
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  exact isIso₁_of_isIso₂₃ (Q.mapTriangle.map (fibreTriangleMap φ ψ f he))
    (mappingCocone_triangle_distinguished _) (mappingCocone_triangle_distinguished _) e e

private theorem reduction_comp {A B C : DerivedCategory AddCommGrpCat.{u+1}}
    (m : ℕ) {c : A ⟶ B} {g : B ⟶ C}
    (hc : IsIso ((FiniteFixed.derivedReduction m).map c)) (hg : IsIso g) :
    IsIso ((FiniteFixed.derivedReduction m).map (c ≫ g)) := by
  rw [Functor.map_comp]
  infer_instance

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D D' : RelativeCech p R}
    {e : T} (E : RelativeLaurent D e) (F : RelativeLaurent D' e)

private theorem cochain_square {S S' : CosimplicialObject CommRingCat.{u}}
    (φ : S ⟶ S) (ψ : S' ⟶ S') (f : S ⟶ S') (he : φ ≫ f = f ≫ ψ) :
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let alt := alternatingCofaceMapComplex AddCommGrpCat.{u}
    let ext := ComplexShape.embeddingUpNat
    extendMap (alt.map (Functor.whiskerRight φ U)) ext ≫
      extendMap (alt.map (Functor.whiskerRight f U)) ext =
    extendMap (alt.map (Functor.whiskerRight f U)) ext ≫
      extendMap (alt.map (Functor.whiskerRight ψ U)) ext := by
  intro U alt ext
  rw [← extendMap_comp, ← extendMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, he]

/-- It suffices to construct the integral comparison using any choice
of generators, marked prisms and Laurent localizations. -/
public theorem integral_transport (h : E.HasIntegralComparison) : F.HasIntegralComparison := by
  obtain ⟨f, hf, hq⟩ := equivariant_comparison E F
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let alt := alternatingCofaceMapComplex AddCommGrpCat.{u}
  let g := extendMap (alt.map (Functor.whiskerRight f U)) ComplexShape.embeddingUpNat
  have hg : QuasiIso g := (quasiIso_extendMap_iff _ _).mpr hq
  have he := cochain_square E.frob F.frob f hf
  have hi := lifted_fibre _ _ g he hg
  obtain ⟨c, hc⟩ := h
  refine ⟨c ≫ FiniteFixed.lift.{u}.map (fibreMap _ _ g he), ?_⟩
  exact reduction_comp p.val hc hi

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. To apply
`nearbyCycles_affineBasis_of_integral`, one may work on just one chosen
presentation of each affine with nonempty generic fibre. -/
public theorem integral_one_presentation {T : Type u} [CommRing T]
    (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T] (P : Prism p.val T)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) (e : T)
    (he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    [Algebra.Smooth (T ⧸ P.ideal) R]
    (hc : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
          Nonempty (AlgebraicGeometry.Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
            ∃ (A : RelativeCech p R) (L : RelativeLaurent A e), L.HasIntegralComparison)
    (D : RelativeCech p R) (E : RelativeLaurent D e) : E.HasIntegralComparison := by
  refine integral_of_nonempty_case P perf he E fun h => ?_
  obtain ⟨A, L, hL⟩ := hc h
  exact integral_transport L E hL


/-- Transfer integral comparison to a Frobenius-equivariant diagram known
to give quasi-isomorphic alternating cochains. -/
public theorem integral_of_diagram (h : E.HasIntegralComparison)
    {S : CosimplicialObject CommRingCat.{u}} (ψ : S ⟶ S)
    (f : E.rings ⟶ S) (hf : E.frob ≫ f = f ≫ ψ)
    (hq : let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
          QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f U))) :
    let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := AlgebraicGeometry.Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let alt := alternatingCofaceMapComplex AddCommGrpCat.{u}
    let φ := extendMap (alt.map (Functor.whiskerRight ψ U)) ComplexShape.embeddingUpNat
    ∃ c : EtaleCoefficients.integralSections Y ⟶
        FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - φ)),
      IsIso ((FiniteFixed.derivedReduction p.val).map c) := by
  intro Rhat Y U alt φ
  let g := extendMap (alt.map (Functor.whiskerRight f U)) ComplexShape.embeddingUpNat
  have hg : QuasiIso g := (quasiIso_extendMap_iff _ _).mpr hq
  have he := cochain_square E.frob ψ f hf
  have hi := lifted_fibre _ _ g he hg
  obtain ⟨c, hc⟩ := h
  exact ⟨c ≫ FiniteFixed.lift.{u}.map (fibreMap _ _ g he), reduction_comp p.val hc hi⟩

end Masullo.ADIV.Interpolation.NearbyCycles
