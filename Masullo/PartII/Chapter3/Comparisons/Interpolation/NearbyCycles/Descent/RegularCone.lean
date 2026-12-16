module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSum
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-! Complete II.3.8.4.1. Scalar presentations on cones of commuting squares,
with no hypothesis on the differentials. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}
open CochainComplex.mappingCone
variable {K L M N : CochainComplex C ℤ}

private theorem present_complex (π : K ⟶ L) (h : ∀ i, Presents m (π.f i)) :
    Presents m π := by
  have hzero : (m • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [comp_f, nsmul_f_apply, id_f, zero_f]
    exact (h i).zero
  refine ⟨hzero, shortExact_of_degreewise_shortExact _ (fun i ↦ ?_)⟩
  have eq : (ShortComplex.mk _ _ hzero).map (eval C (.up ℤ) i) =
      ShortComplex.mk _ _ (h i).zero := by
    change ShortComplex.mk ((m • 𝟙 K).f i) (π.f i) _ = _
    simp only [nsmul_f_apply, id_f]
  rw [eq]
  exact (h i).exact

variable (f : K ⟶ L) (g : M ⟶ N) (a : K ⟶ M) (b : L ⟶ N)

/-- If the vertical maps of a square are reduction by a regular
scalar then so is the induced map between the two mapping cones. -/
public theorem present_cone (h : f ≫ b = a ≫ g)
    (ha : Presents m a) (hb : Presents m b) :
    Presents m (mappingCone.map f g a b h) := by
  apply present_complex
  intro i
  refine sum _ (ha.map (eval C (.up ℤ) (i+1))) (hb.map (eval C (.up ℤ) i))
    _ _ _ _ _ _ _ _ (mappingCone.id_X f i (i+1) rfl) (mappingCone.id_X g i (i+1) rfl)
    ?_ ?_ ?_ ?_
  all_goals simp [mappingCone.ext_from_iff f (i+1) i rfl, mappingCone.map]

/-- In particular the same property holds on the fibres. -/
public theorem present_fibre (h : f ≫ b = a ≫ g)
    (ha : Presents m a) (hb : Presents m b) :
    Presents m ((mappingCone.map f g a b h)⟦(-1 : ℤ)⟧') :=
  (present_cone f g a b h ha hb).map (CategoryTheory.shiftFunctor _ (-1 : ℤ))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
