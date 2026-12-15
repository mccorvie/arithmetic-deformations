module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.PD
public import Masullo.PartII.Chapter3.Completed.SiteSections
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Reduction of the map between
cosimplicial completed envelopes on one affine. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Pointwise TensorProduct
attribute [local instance] HasDerivedCategory.standard
universe u

namespace Substitution
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Z : Scheme.{u}}
    {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
    (N : Normalization G) {C D : DiagonalChart f}
local notation "Δ" => SimplexCategory

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Hold the affine and its generating set
fixed in the completed diagram of §3. -/
@[expose] public def completed (C : DiagonalChart f) : Δ ⥤ ModuleCat.{u} A :=
  (Functor.curry.obj (PrismaticOpen.completedDiagram f N)).obj C

/-- Paper: ADIV Definition 3.1.3, p. 15. The actual change of generators
in the completed diagram, before applying derived reduction. -/
@[expose] public def changeMap (h : C.Refines D) : completed N C ⟶ completed N D :=
  (Functor.curry.obj (PrismaticOpen.completedDiagram f N)).map (homOfLE h)

private def red (C : DiagonalChart f) : completed N C ⟶ pdDiagram C where
  app j := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv _ _
    (C.tensorMap_exists j.len N).exists.choose
  naturality {i j} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hi := (C.tensorMap_exists i.len N).exists.choose_spec
    have hj := (C.tensorMap_exists j.len N).exists.choose_spec
    refine (hj (DiagonalChart.completedMap N C.refines_refl θ z)).trans ?_
    refine (RingHom.congr_fun (DiagonalChart.completedReduction_natural N C.refines_refl θ)
      z).symm.trans ?_
    exact congrArg (DiagonalChart.completedPDMap C.refines_refl θ) (hi z).symm

private theorem red_apply (j : Δ) (z : C.completedEnvelope j.len N) :
    (red N C).app j z = C.completedReduction j.len N z :=
  (C.tensorMap_exists j.len N).exists.choose_spec z

private theorem quotient_test {M : Type u} [CommRing M] [Algebra A M]
    {T : Type u} [CommRing T] [Algebra (A ⧸ G.I) T]
    (e : (TensorProduct A (A ⧸ G.I) M) ≃ₐ[A ⧸ G.I] T) (r : M →+* T)
    (he : ∀ z, e (1 ⊗ₜ[A] z) = r z) (x : A) (hx : G.I = Ideal.span {x}) :
    Function.Surjective r ∧ (∀ z, r z = 0 ↔ ∃ y : M, x • y = z) := by
  let t := TensorProduct.quotTensorEquivQuotSMul M G.I
  have ht (z : M) : t (1 ⊗ₜ[A] z) = Submodule.Quotient.mk z :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul G.I z
  constructor
  · intro y
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (t (e.symm y))
    refine ⟨z, ?_⟩
    rw [← he, t.injective ((ht z).trans hz), e.apply_symm_apply]
  · intro z
    rw [← he, ← map_zero e, e.injective.eq_iff,
      ← t.injective.eq_iff, map_zero t, ht, Submodule.Quotient.mk_eq_zero,
      hx, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]

private theorem red_quotient (hc : G.IsICrystalline) (C : DiagonalChart f)
    (x : A) (hx : G.I = Ideal.span {x}) (j : Δ) :
    Function.Surjective ((red N C).app j) ∧
      (∀ z, (red N C).app j z = 0 ↔ ∃ y : (completed N C).obj j, x • y = z) := by
  obtain ⟨e, he⟩ := C.completed_fibre j.len N hc
  obtain ⟨hs, hk⟩ := quotient_test e (C.completedReduction j.len N) he x hx
  refine ⟨fun y => ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := hs y
    exact ⟨z, (red_apply N j z).trans hz⟩
  · exact (eq_iff_eq_cancel_right.mpr (red_apply N (C := C) j z)).trans (hk z)

private theorem red_iso (hc : G.IsICrystalline) (C : DiagonalChart f) (h : G.I = ⊥) :
    IsIso (red N C) := by
  have (j : Δ) : IsIso ((red N C).app j) := by
    obtain ⟨hs, hk⟩ := red_quotient N hc C 0 (h.trans Ideal.span_singleton_zero.symm) j
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((red N C).app j).hom).mpr ?_, hs⟩
    intro z hz
    obtain ⟨y, rfl⟩ := (hk z).mp hz
    exact zero_smul _ _
  exact NatIso.isIso_of_isIso_app _

private theorem red_exact (hc : G.IsICrystalline) (C : DiagonalChart f) (x : A)
    (hr : IsLeftRegular x) (hx : G.I = Ideal.span {x}) :
    ∃ h : (x • 𝟙 (completed N C)) ≫ red N C = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have h : (x • 𝟙 (completed N C)) ≫ red N C = 0 := by
    ext j z
    exact ((red_quotient N hc C x hx j).2 _).mpr ⟨z, rfl⟩
  refine ⟨h, ShortComplex.shortExact_of_app _ fun j => ?_⟩
  obtain ⟨hs, hk⟩ := red_quotient N hc C x hx j
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr ?_)
    ((ModuleCat.epi_iff_surjective _).mpr hs)
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun z => (hk z).mp
  · intro a b hab
    apply C.completed_regular j.len N hc x hr hx
    change x • (a : C.completedEnvelope j.len N) = x • (b : C.completedEnvelope j.len N) at hab
    exact (Algebra.smul_def x (show C.completedEnvelope j.len N from a)).symm.trans
      (hab.trans (Algebra.smul_def x (show C.completedEnvelope j.len N from b)))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Any map of injective resolutions over
the prescribed cosimplicial change of generators on a fixed affine gives
an isomorphism of the reduced totals. -/
public theorem completed_change (hc : G.IsICrystalline) (h : C.Refines D) (hu : C.U ≤ D.U)
    {I : InjectiveResolution (completed N C)} {J : InjectiveResolution (completed N D)}
    (φ : I.Hom J (changeMap N h)) :
    IsIso ((derivedReduction G).map (DerivedCategory.Q.map (HomologicalComplex.extendMap
      ((lim.mapHomologicalComplex _).map φ.hom) ComplexShape.embeddingUpNat))) := by
  obtain ⟨a, b, ha, hab, hba⟩ := pd_change h hu
  refine reduced_limit_of_blocks φ (red N C) (red N D) a b ?_ ?_ hab hba
  · apply NatTrans.ext
    funext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine (red_apply N (C := D) j (DiagonalChart.completedMap N h (𝟙 j) z)).trans ?_
    refine (RingHom.congr_fun (DiagonalChart.completedReduction_natural N h (𝟙 j))
      z).symm.trans ?_
    exact (congrArg (DiagonalChart.completedPDMap h (𝟙 j)) (red_apply N (C := C) j z).symm).trans
      (ha j _).symm
  · rcases N.principal with hI | ⟨x, hr, hx⟩
    · exact Or.inl ⟨red_iso N hc C hI, red_iso N hc D hI⟩
    · obtain ⟨h₁, h₁'⟩ := red_exact N hc C x hr hx
      obtain ⟨h₂, h₂'⟩ := red_exact N hc D x hr hx
      exact Or.inr ⟨x, hx ▸ Ideal.subset_span (Set.mem_singleton x), h₁, h₂, h₁', h₂'⟩

end Substitution
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
