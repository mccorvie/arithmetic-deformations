module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal

/-! Complete II.3.8.4.1. Divisibility is stable under the simple
complex of any cosimplicial diagram of divisible complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open HomologicalComplex₂ Preadditive Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

/-- Multiplication is epi on a total degree whenever it is epi on each
summand. The argument only uses the coproduct injections. -/
public theorem total_divisible (m : ℕ) (D : SimplexCategory ⥤ CochainComplex C ℕ)
    (h : ∀ a, Divisible m (D.obj a)) :
    Divisible m ((totalCochains C).obj D) := by
  intro n
  let B := doubleComplex D
  change Epi (m • 𝟙 ((B.total upN).X n))
  constructor
  intro Z f g he
  apply total.hom_ext
  intro i j hij
  have : Epi (m • 𝟙 ((B.X i).X j)) := h ⦋i⦌ j
  apply (cancel_epi (m • 𝟙 ((B.X i).X j))).mp
  rw [nsmul_comp, nsmul_comp, Category.id_comp, Category.id_comp] at he
  rw [nsmul_comp, nsmul_comp, Category.id_comp, Category.id_comp,
    ← comp_nsmul, ← comp_nsmul, he]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
