module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionSections

/-! Complete II.3.8.4.1. Torsion and the augmentation into a total complex.
The comparison must preserve the actual simplicial edge. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
universe u

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂ Generic TorsionTotal
open scoped Simplicial
open Stacks.CechPushforward
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]
    (m : ℕ) (D : SimplexCategory ⥤ CochainComplex C ℕ)

private def rows :
    doubleComplex (D ⋙ part m C) ≅ TotalMap.mapBicomplex (torsion m C) (doubleComplex D) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (congrArg (part m C).map (alternatingCofaceMapComplex_obj_d D i)).trans
      ((map_objD (part m C) D i).trans
        (alternatingCofaceMapComplex_obj_d (D ⋙ part m C) i).symm))

private def diagonal :
    (TotalMap.mapBicomplex (torsion m C) (doubleComplex D)).total upN ≅
      (part m C).obj ((totalCochains C).obj D) := by
  have h (n : ℕ) : Finite ↥(ComplexShape.π upN upN upN ⁻¹' {n}) := by
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_Iic (n, n)).subset
    rintro ⟨i, j⟩ (he : i + j = n)
    exact show i ≤ n ∧ j ≤ n from by omega
  exact TotalMap.totalIso (c₁₂ := upN) (torsion m C) (doubleComplex D)

private def compare :
    (totalCochains C).obj (D ⋙ part m C) ≅ (part m C).obj ((totalCochains C).obj D) :=
  total.mapIso (rows m D) upN ≪≫ diagonal m D

private theorem compare_ι (i : ℕ) :
    (doubleComplex (D ⋙ part m C)).ιTotal upN 0 i i (Nat.zero_add i) ≫
      (compare m D).hom.f i =
    (torsion m C).map ((doubleComplex D).ιTotal upN 0 i i (Nat.zero_add i)) := by
  change _ ≫ ((total.map (rows m D).hom upN).f i ≫ (diagonal m D).hom.f i) = _
  rw [ιTotal_map_assoc]
  change 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp]
  exact TotalMap.ι_totalMapf (c₁₂ := upN) (torsion m C) (doubleComplex D) i 0 i (Nat.zero_add i)

variable {K : CochainComplex C ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (b : (Functor.const SimplexCategory).obj ((part m C).obj K) ⟶ D ⋙ part m C)

private theorem edge_eq (h : b.app ⦋0⦌ = (part m C).map (a.app ⦋0⦌)) :
    totalAugmentation b ≫ (compare m D).hom = (part m C).map (totalAugmentation a) := by
  apply HomologicalComplex.hom_ext
  intro i
  erw [comp_f, totalAugmentation_f, h, Category.assoc, compare_ι m D i]
  change (torsion m C).map ((a.app ⦋0⦌).f i) ≫ _ = (torsion m C).map ((totalAugmentation a).f i)
  rw [totalAugmentation_f]
  exact ((torsion m C).map_comp _ _).symm

/-- The actual edge for the torsion diagram tests the torsion of the
integral edge. This uses only finite coproducts in each total degree. -/
public theorem part_edge (h : b.app ⦋0⦌ = (part m C).map (a.app ⦋0⦌)) :
    QuasiIso (totalAugmentation b) ↔ QuasiIso ((part m C).map (totalAugmentation a)) := by
  rw [← edge_eq m D a b h]
  exact (quasiIso_iff_comp_right (totalAugmentation b) (compare m D).hom).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
