module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Limits
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The regular generator sequence
for the whole diagram, including changes of the underlying affine test.
The tensor-product calculation is the one in Sec4c_GeneratorChange_Reduction. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
open scoped Pointwise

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

variable (T : SmoothSite g N)

private theorem quotient (hc : G.IsICrystalline) (X : SmoothChart g) (i : Δ)
    (r : A) (hr : G.I = Ideal.span {r}) :
    Function.Surjective (((comparison T).app X).app i) ∧
      (∀ z, ((comparison T).app X).app i z = 0 ↔ ∃ y : ((levels T).obj X).obj i, r • y = z) := by
  obtain ⟨e, he⟩ := X.chart.completed_fibre i.len N hc
  obtain ⟨hs, hk⟩ := quotient_test e (X.chart.completedReduction i.len N) he r hr
  let t := (completedIso T X i).hom
  have ht := ConcreteCategory.bijective_of_isIso t
  constructor
  · intro y
    obtain ⟨v, hv⟩ := hs y
    obtain ⟨z, hz⟩ := ht.surjective v
    exact ⟨z, (comparison_apply T X i z).trans
      ((congrArg (X.chart.completedReduction i.len N) hz).trans hv)⟩
  · intro z
    refine (eq_iff_eq_cancel_right.mpr (comparison_apply T X i z)).trans ((hk (t z)).trans ?_)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := ht.surjective y
      exact ⟨x, ht.injective ((map_smul t.hom r x).trans ((congrArg (r • ·) hx).trans hy))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨t y, (map_smul t.hom r y).symm⟩

/-- When the base ideal is zero the diagram map is an isomorphism before
taking the simplex limit. -/
public theorem comparison_iso (hc : G.IsICrystalline) (hI : G.I = ⊥) :
    IsIso (comparison T) := by
  have (X : SmoothChart g) (i : Δ) : IsIso (((comparison T).app X).app i) := by
    obtain ⟨hs, hk⟩ := quotient T hc X i 0 (hI.trans Ideal.span_singleton_zero.symm)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero (((comparison T).app X).app i).hom).mpr ?_, hs⟩
    intro z hz
    obtain ⟨y, rfl⟩ := (hk z).mp hz
    exact zero_smul _ _
  have (X : SmoothChart g) : IsIso ((comparison T).app X) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- For a regular principal base ideal the completed PD diagram is the
cokernel of multiplication by its generator, which acts injectively. -/
public theorem comparison_exact (hc : G.IsICrystalline)
    (r : A) (hr : IsLeftRegular r) (hI : G.I = Ideal.span {r}) :
    ∃ h : (r • 𝟙 (levels T)) ≫ comparison T = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have h : (r • 𝟙 (levels T)) ≫ comparison T = 0 := by
    ext X i z
    exact ((quotient T hc X i r hI).2 _).mpr ⟨z, rfl⟩
  refine ⟨h, ShortComplex.shortExact_of_app _ fun X =>
    ShortComplex.shortExact_of_app _ fun i => ?_⟩
  obtain ⟨hs, hk⟩ := quotient T hc X i r hI
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr ?_)
    ((ModuleCat.epi_iff_surjective _).mpr hs)
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun z => (hk z).mp
  · let t := (completedIso T X i).hom
    intro x y e
    apply (ConcreteCategory.bijective_of_isIso t).injective
    apply X.chart.completed_regular i.len N hc r hr hI
    have he : r • t x = r • t y := (map_smul t.hom r x).symm.trans
      ((congrArg t (show r • x = r • y from e)).trans (map_smul t.hom r y))
    exact (Algebra.smul_def r (show X.chart.completedEnvelope i.len N from t x)).symm.trans
      (he.trans (Algebra.smul_def r (show X.chart.completedEnvelope i.len N from t y)))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
