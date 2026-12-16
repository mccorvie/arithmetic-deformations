module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Common
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Fields.Point
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Fields.Simple
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Fields.Unit
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Site

/-! Complete II.3.8.4.1. The base algebra with two geometric generic points. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Fields

open AlgebraicGeometry CategoryTheory PrimeComparison EtaleCoefficients TauCeti BaseOpen
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "B" => T ⧸ P.ideal
local notation "η" => Spec (CommRingCat.of (Localization.Away (p.val : B)))
local notation "σ" => Spec (CommRingCat.of (E ⧸ Ideal.span {(p.val : E)}))

/-- The base comparison holds for point-like integral sections in mixed
characteristic and point-like mod-p sections in characteristic p. -/
public theorem common_of_sections (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (hp : ¬ IsUnit (p.val : E))
    (i : integralSections (η) ≅
      (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} ℤ)))
    (j : value (η) p.val ≅
      (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p.val))))
    (k : value (σ) p.val ≅
      (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod p.val)))) :
    L.HasCommonTarget := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [common_iff_single P E L he hb]
  obtain ⟨c, hc⟩ := survives_fibre E (BaseOpen.frobenius p e E) p.val hp
  refine ⟨CommonTarget.ofMap (i.hom ≫ c) ?_⟩
  apply isIso_of_ne_zero p.val (integralReductionIso (η) p.val ≪≫ j)
    (singleReductionIso P E he hb perf ≪≫ k)
  rw [Functor.map_comp]
  intro h
  apply hc
  rw [← cancel_epi ((FiniteFixed.derivedReduction p.val).map i.hom), h, Limits.comp_zero]

private theorem value_point (X : Scheme.{u}) {K : Type u} [Field K] [IsSepClosed K]
    (m : ℕ) [NeZero m] (h : X ≅ Spec (CommRingCat.of K)) :
    Nonempty (value X m ≅
      (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) := by
  obtain ⟨i⟩ := sections_iso h
  exact ⟨(integralReductionIso X m).symm ≪≫ (FiniteFixed.derivedReduction m).mapIso i ≪≫
    integralReductionIso _ m ≪≫ constantIso K (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))⟩

/-- For the base algebra itself, arbitrary relative Čech data admit the
comparison when both open rings are separably closed fields. -/
public theorem common_of_fields (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    {K H : Type u} [Field K] [IsSepClosed K] [Field H] [IsSepClosed H]
    (i : Localization.Away (p.val : B) ≃+* K)
    (j : (E ⧸ Ideal.span {(p.val : E)}) ≃+* H) : L.HasCommonTarget := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let a := asIso (Spec.map i.symm.toCommRingCatIso.hom)
  let b := asIso (Spec.map j.symm.toCommRingCatIso.hom)
  obtain ⟨i₀⟩ := sections_iso a
  obtain ⟨i₁⟩ := value_point (η) p.val a
  obtain ⟨j₁⟩ := value_point (σ) p.val b
  refine common_of_sections P E L he hb perf ?_
    (i₀ ≪≫ constantIso K (AddCommGrpCat.of (ULift.{u+1} ℤ))) i₁ j₁
  intro h
  have hu := h.map (j.toRingHom.comp (Ideal.Quotient.mk _))
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
    map_zero] at hu
  exact not_isUnit_zero hu

end Masullo.ADIV.Interpolation.NearbyCycles.Fields
