module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Transport
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonAssembly
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. Common-target comparisons for relative Laurent diagrams. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard

universe u

/-- Existence of maps to a common target from the étale complex and the
Frobenius fibre, each invertible after reduction modulo p. No integral
lift from the étale side to the uncompleted Laurent complex is required. -/
@[expose] public def RelativeLaurent.HasCommonTarget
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
  Nonempty (NearbyCycles.CommonTarget p.val (EtaleCoefficients.integralSections Y)
    (FiniteFixed.lift.{u}.obj fibre))

namespace NearbyCycles
open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory
open TauCeti PrimeComparison AlgebraicTopology FiniteFixed HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

private theorem lifted_fibre {K L : CochainComplex AddCommGrpCat.{u} ℤ}
    (φ : K ⟶ K) (ψ : L ⟶ L) (f : K ⟶ L) (he : φ ≫ f = f ≫ ψ) (hf : QuasiIso f) :
    IsIso (FiniteFixed.lift.{u}.map (fibreMap φ ψ f he)) := by
  simp only [FiniteFixed.lift, Functor.comp_map, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
  have e := (isIso_Q_map_iff_quasiIso _ _).mpr hf
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  exact isIso₁_of_isIso₂₃ (Q.mapTriangle.map (fibreTriangleMap φ ψ f he))
    (mappingCocone_triangle_distinguished _) (mappingCocone_triangle_distinguished _) e e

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

/-- The original integral comparison gives a common target. -/
public theorem common_of_integral (h : E.HasIntegralComparison) : E.HasCommonTarget := by
  obtain ⟨c, hc⟩ := h
  exact ⟨CommonTarget.ofMap c hc⟩

/-- A change of presentation preserves the common-target comparison. -/
public theorem common_transport (h : E.HasCommonTarget) : F.HasCommonTarget := by
  obtain ⟨f, hf, hq⟩ := equivariant_comparison E F
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let alt := alternatingCofaceMapComplex AddCommGrpCat.{u}
  let g := extendMap (alt.map (Functor.whiskerRight f U)) ComplexShape.embeddingUpNat
  have hg : QuasiIso g := (quasiIso_extendMap_iff _ _).mpr hq
  have he := cochain_square E.frob F.frob f hf
  have hi := lifted_fibre _ _ g he hg
  obtain ⟨w⟩ := h
  exact ⟨w.post (@asIso _ _ _ _ _ hi)⟩

/-- Transfer the common target to a Frobenius-equivariant diagram known
to give quasi-isomorphic alternating cochains. -/
public theorem common_of_diagram (h : E.HasCommonTarget)
    {S : CosimplicialObject CommRingCat.{u}} (ψ : S ⟶ S)
    (f : E.rings ⟶ S) (hf : E.frob ≫ f = f ≫ ψ)
    (hq : let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
          QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f U))) :
    let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := AlgebraicGeometry.Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let alt := alternatingCofaceMapComplex AddCommGrpCat.{u}
    let φ := extendMap (alt.map (Functor.whiskerRight ψ U)) ComplexShape.embeddingUpNat
    Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y)
        (FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - φ)))) := by
  intro Rhat Y U alt φ
  let g := extendMap (alt.map (Functor.whiskerRight f U)) ComplexShape.embeddingUpNat
  have hg : QuasiIso g := (quasiIso_extendMap_iff _ _).mpr hq
  have he := cochain_square E.frob ψ f hf
  have hi := lifted_fibre _ _ g he hg
  obtain ⟨w⟩ := h
  exact ⟨w.post (@asIso _ _ _ _ _ hi)⟩

end NearbyCycles
end Masullo.ADIV.Interpolation
