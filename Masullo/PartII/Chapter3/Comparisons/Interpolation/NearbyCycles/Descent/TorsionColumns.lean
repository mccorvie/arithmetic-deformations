module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionCoproduct
import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement

/-! Complete II.3.8.4.1. Columnwise quasi-isomorphisms induce a quasi-isomorphism
on the total complex. Exchange the axes with the Koszul sign. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open HomologicalComplex₂ Preadditive Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]


private local instance cochainSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change _ * 1 = (-1 : ℤˣ)^q * (-1)^((p+1)*q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change _ = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]
    rfl

private theorem columns {B D : HomologicalComplex₂ C upN upN} (f : B ⟶ D)
    (h : ∀ q, QuasiIso (f.f q)) : QuasiIso (total.map f upN) := by
  let g : B.flip ⟶ D.flip := (flipFunctor C upN upN).map f
  have hu : QuasiIso (total.map g upN) :=
    Masullo.ADII.Descent.quasiIso_totalMap_of_rows g (fun q ↦ h q)
  apply quasiIso_of_arrow_mk_iso (total.map g upN) _
    (Arrow.isoMk (B.totalFlipIso upN) (D.totalFlipIso upN) ?_)
  change (B.totalFlipIso upN).hom ≫ total.map f upN = total.map g upN ≫ (D.totalFlipIso upN).hom
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro q p h
  simp only [HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    ιTotal_map, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
  rfl


/-- An objectwise quasi-isomorphism of cosimplicial nonnegative cochains
induces a quasi-isomorphism on total cochains. -/
public theorem total_map {D E : SimplexCategory ⥤ CochainComplex C ℕ}
    (f : D ⟶ E) (h : ∀ a, QuasiIso (f.app a)) :
    QuasiIso ((totalCochains C).map f) :=
  columns ((AlgebraicTopology.alternatingCofaceMapComplex _).map f) (fun n ↦ h ⦋n⦌)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
