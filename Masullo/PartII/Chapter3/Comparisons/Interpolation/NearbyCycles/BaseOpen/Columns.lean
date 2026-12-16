module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Augmentation

/-! Complete II.3.8.4.1. The constant-column comparison, with both
coefficients and the arrow in the two-term complex kept explicit. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory CochainComplex PrimeComparison PrimeComparison.ArtinSchreier

variable {A C : Type*} [Category* A] [Category* C] [Abelian C]
    (F : A ⥤ C) (R : A)
local notation:max "cst" X:arg => Functor.obj (Functor.const SimplexCategory) X
local notation "row" => Functor.obj (alternate C) ((cst R) ⋙ F)

/-- The augmentation for a constant ring followed by a functor on rings.
The functor need not preserve identities definitionally. -/
public def includeColumn :
    (singleFunctor C 0).obj (F.obj R) ⟶ row :=
  augmentation.app (F.obj R) ≫ (alternate C).map (Functor.constComp _ R F).inv

/-- Equivariance for a map that acts in every degree by the same formula. -/
public theorem includeColumn_comm (f : F.obj R ⟶ F.obj R)
    (g : (cst R) ⋙ F ⟶ (cst R) ⋙ F) (h : ∀ a, g.app a = f) :
    (singleFunctor C 0).map f ≫ includeColumn F R =
      includeColumn F R ≫ (alternate C).map g := by
  have e : (Functor.const SimplexCategory).map f ≫ (Functor.constComp _ R F).inv =
      (Functor.constComp _ R F).inv ≫ g := by
    ext a
    change f ≫ 𝟙 (F.obj R) = 𝟙 (F.obj R) ≫ g.app a
    rw [h, Category.id_comp, Category.comp_id]
  unfold includeColumn
  rw [← Category.assoc]
  have hn := augmentation.naturality f
  change (singleFunctor C 0).map f ≫ augmentation.app (F.obj R) =
    augmentation.app (F.obj R) ≫ (alternate C).map ((Functor.const _).map f) at hn
  rw [hn, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e]

/-- The inclusion of a single column is a quasi-isomorphism. -/
public theorem quasiIso_includeColumn : QuasiIso (includeColumn F R) := by
  have := quasiIso_augmentation (F.obj R)
  unfold includeColumn
  infer_instance

/-- A quasi-isomorphism of both terms of a strictly commuting square
induces a quasi-isomorphism of the shifted mapping cones. -/
public theorem quasiIso_cocone {K L : CochainComplex C ℤ} (f : K ⟶ K) (g : L ⟶ L)
    (i : K ⟶ L) (h : f ≫ i = i ≫ g) (hi : QuasiIso i) :
    QuasiIso ((mappingCone.map f g i i h)⟦(-1 : ℤ)⟧') := by
  open DerivedCategory CategoryTheory.Pretriangulated in
    let := HasDerivedCategory.standard C
    have e := (isIso_Q_map_iff_quasiIso C i).mpr hi
    apply (quasiIso_shift_iff _ _).mpr
    apply (isIso_Q_map_iff_quasiIso C _).mp
    exact isIso₃_of_isIso₁₂
      (Q.mapTriangle.map (mappingCone.triangleMap f g i i h))
      (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _) e e

universe u

/-- Inclusion of the ordinary Artin–Schreier column in the two-row
cosimplicial totalization for a constant affine. -/
public def columnMap (p : Nat.Primes) (S : CommRingCat.{u}) :
    (etaleColumn p).obj S ⟶ (etaleTotal p).obj (cst S) :=
  (mappingCone.map _ _ (includeColumn (etaleRow p) S) (includeColumn (etaleRow p) S)
    (includeColumn_comm _ _ ((etaleArrow p).app S)
      (Functor.whiskerLeft (cst S) (etaleArrow p)) (fun _ => rfl)))⟦(-1 : ℤ)⟧'

/-- The constant affine totalization is computed by one column. -/
public theorem quasiIso_columnMap (p : Nat.Primes) (S : CommRingCat.{u}) :
    QuasiIso (columnMap p S) :=
  quasiIso_cocone _ _ _ (includeColumn_comm _ _ ((etaleArrow p).app S)
    (Functor.whiskerLeft (cst S) (etaleArrow p)) (fun _ => rfl))
    (quasiIso_includeColumn (etaleRow p) S)

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
