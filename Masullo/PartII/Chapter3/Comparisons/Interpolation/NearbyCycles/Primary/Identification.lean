module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.Grp.Abelian
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cohomology
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Groups
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! Complete II.3.8.4.1. Identifying the two primary fibres. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
open CategoryTheory Limits DerivedCategory
open PrimeComparison.FiniteFixed
universe v

private theorem single {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : DerivedCategory C) (hz : ∀ i : ℤ, i ≠ 1 → IsZero ((homologyFunctor C i).obj P)) :
    Nonempty (P ≅ (singleFunctor C 1).obj ((homologyFunctor C 1).obj P)) := by
  have : P.IsGE 1 := (isGE_iff P 1).mpr (fun i hi => hz i (by omega))
  have : P.IsLE 1 := (isLE_iff P 1).mpr (fun i hi => hz i (by omega))
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE P 1
  let a := (homologyFunctor C 1).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C 1).app A
  exact ⟨e ≪≫ (singleFunctor C 1).mapIso a.symm⟩

attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

/-- Two primary complexes with degree-zero reduction are isomorphic
if the degree-zero groups after reduction are isomorphic. -/
public theorem iso_primary {p : ℕ} (hp : p.Prime)
    (X Y : DerivedCategory AddCommGrpCat.{v})
    (tx : ∀ (i : ℤ) (x : (H i).obj X), ∃ n : ℕ, p ^ n • x = 0)
    (ty : ∀ (i : ℤ) (y : (H i).obj Y), ∃ n : ℕ, p ^ n • y = 0)
    (hx : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj ((derivedReduction p).obj X)))
    (hy : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj ((derivedReduction p).obj Y)))
    (e : (H 0).obj ((derivedReduction p).obj X) ≅ (H 0).obj ((derivedReduction p).obj Y)) :
    Nonempty (X ≅ Y) := by
  obtain ⟨zx, dx, a, ha, ra⟩ := primary_sequence p X tx hx
  obtain ⟨zy, dy, b, hb, rb⟩ := primary_sequence p Y ty hy
  have he := (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  have hr (y : (H 1).obj Y) : p • y = 0 ↔ ∃ v, b (e.hom v) = y := by
    rw [rb]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := he.surjective w
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨e.hom v, rfl⟩
  obtain ⟨g, _⟩ := equiv hp (tx 1) (ty 1) dx dy a.hom (b.hom.comp e.hom.hom)
    ha (hb.comp he.injective) ra hr
  obtain ⟨i⟩ := single X zx
  obtain ⟨j⟩ := single Y zy
  exact ⟨i ≪≫ (singleFunctor _ 1).mapIso g.toAddCommGrpIso ≪≫ j.symm⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
