module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDerivedDivision
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCriterion

/-! Complete II.3.8.4.1. Recovering finite degree-zero classes from the
coefficient triangle and reflection of integral divisibility. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits CochainComplex DerivedCategory HomologySequence
open PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

private theorem chase {A B C D : AddCommGrpCat.{u}} {m : ℕ}
    {f : A ⟶ B} {g : C ⟶ D} {i : A ⟶ C} {j : B ⟶ D} (sq : i ≫ g = f ≫ j)
    (hi : Function.Exact (fun x : A ↦ m • x) i)
    (hj : Function.Exact (fun x : B ↦ m • x) j)
    (epi : Epi i) (h : ReflectsDivision m f) : Mono g := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero g.hom).mpr
  intro c hc
  obtain ⟨x, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp epi c
  have hf : j (f x) = 0 := (ConcreteCategory.congr_hom sq.symm x).trans hc
  exact (hi x).mpr (h x ((hj _).mp hf))

private theorem exact_mod (m : ℕ) (K : CochainComplex AddCommGrpCat.{u} ℤ) :
    Function.Exact (fun x : (H 0).obj (Q.obj K) ↦ m • x)
      ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 K)))) := by
  have h : Function.Exact ((H 0).map (Q.map (m • 𝟙 K)))
      ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 K)))) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (exact₂ _ (mappingCone_triangle_distinguished (m • 𝟙 K)) 0)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact h

private theorem epi (m : ℕ)
    (h : Mono ((H 1).map (m • 𝟙 (Q.obj K)))) :
    Epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 K)))) := by
  have ht := mappingCone_triangle_distinguished (m • 𝟙 K)
  have hm : Mono ((H 1).map (Q.map (m • 𝟙 K))) := by
    rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact (epi_homologyMap_mor₂_iff _ ht 0 1).mpr
    ((mono_homologyMap_mor₁_iff _ ht 0 1).mp hm)

/-- Reflection of division in H⁰ and torsion-freeness in H¹ at the source
imply injectivity after derived reduction, with no assumptions on H¹
at the target. -/
public theorem cone (m : ℕ) (f : K ⟶ L)
    (h : ReflectsDivision m ((H 0).map (Q.map f)))
    (hr : Mono ((H 1).map (m • 𝟙 (Q.obj K)))) :
    Mono ((H 0).map (Q.map ((reduction m).map f))) := by
  have e : mappingCone.inr (m • 𝟙 K) ≫ (reduction m).map f =
      f ≫ mappingCone.inr (m • 𝟙 L) :=
    (mappingCone.triangleMap (m • 𝟙 K) (m • 𝟙 L) f f (by simp)).comm₂
  refine chase ?_ (exact_mod m K) (exact_mod m L) (epi m hr) h
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, e]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
