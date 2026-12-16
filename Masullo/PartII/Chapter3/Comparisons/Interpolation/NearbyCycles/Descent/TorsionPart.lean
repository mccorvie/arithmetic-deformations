module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact

/-! Complete II.3.8.4.1. The additive torsion functor and
its degreewise short exact sequence on divisible complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u


open Preadditive
variable {C : Type*} [Category* C] [Abelian C] (m : ℕ)

/-- Kernel of multiplication by m as an additive functor. -/
@[expose] public def torsion (C : Type*) [Category* C] [Abelian C] : C ⥤ C where
  obj X := kernel (m • 𝟙 X)
  map {X Y} f := kernel.map (m • 𝟙 X) (m • 𝟙 Y) f f (by
    rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id])
  map_id X := kernel.map_id _ _ _
  map_comp {X Y Z} f g := by
    apply (cancel_mono (kernel.ι (m • 𝟙 Z))).mp
    simp only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc]

/-- The torsion construction preserves addition. -/
public instance additive (C : Type*) [Category* C] [Abelian C] : (torsion m C).Additive where
  map_add {X Y} f g := by
    apply (cancel_mono (kernel.ι (m • 𝟙 Y))).mp
    erw [Preadditive.add_comp]
    simp only [torsion, comp_add, kernel.map, kernel.lift_ι]
    rfl

/-- Naturality of the torsion subgroup. -/
public theorem part_natural {X Y : C} (f : X ⟶ Y) :
    (torsion m C).map f ≫ kernel.ι (m • 𝟙 Y) = kernel.ι (m • 𝟙 X) ≫ f := by
  simp only [torsion, kernel.map, kernel.lift_ι]

/-- Complex of degreewise m-torsion. -/
@[expose] public def part (C : Type*) [Category* C] [Abelian C] :
    CochainComplex C ℕ ⥤ CochainComplex C ℕ :=
  (torsion m C).mapHomologicalComplex _

/-- The natural inclusion of torsion. -/
@[expose] public def inclusion (C : Type*) [Category* C] [Abelian C] :
    part m C ⟶ 𝟭 (CochainComplex C ℕ) where
  app K :=
    { f := fun i ↦ kernel.ι (m • 𝟙 (K.X i))
      comm' := fun i j _ ↦ (part_natural m (K.d i j)).symm }
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun i ↦ part_natural m (f.f i)

/-- Degreewise surjectivity of multiplication by m. -/
@[expose] public def Divisible (K : CochainComplex C ℕ) : Prop :=
  ∀ i, Epi (m • 𝟙 (K.X i))

/-- The sequence given by the torsion inclusion and multiplication by m. -/
@[expose] public def sequence (K : CochainComplex C ℕ) :
    ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk ((inclusion m C).app K) (m • 𝟙 K) (by
    apply HomologicalComplex.hom_ext
    intro i
    rw [comp_f, nsmul_f_apply, id_f, zero_f]
    exact kernel.condition (m • 𝟙 (K.X i)))

/-- This sequence is short exact on every divisible complex. -/
public theorem sequence_exact (K : CochainComplex C ℕ) (h : Divisible m K) :
    (sequence m K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have : Epi (m • 𝟙 (K.X i)) := h i
  have eq : (sequence m K).map (eval _ _ i) =
      ShortComplex.mk _ _ (kernel.condition (m • 𝟙 (K.X i))) := by
    change ShortComplex.mk (kernel.ι (m • 𝟙 (K.X i))) ((m • 𝟙 K).f i) _ = _
    simp only [nsmul_f_apply, id_f]
  rw [eq]
  exact { exact := ShortComplex.exact_kernel _ }

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
