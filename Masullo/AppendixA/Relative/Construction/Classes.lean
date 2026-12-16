module

public import Masullo.AppendixA.Relative.ProjectivityCore
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Representatives of integer-graded cohomology classes. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
variable {B : Type} [CommRing B]
variable {K T : CochainComplex (ModuleCat.{0} B) ℤ} {n : ℤ}
variable {x y : K.X n} {a b : K.homology n}

theorem exists_class (hx : K.d n (n+1) x = 0) : ∃ a, IsClassOf a x := by
  have h : x ∈ (K.sc n).g.hom.ker := by
    change K.d n ((ComplexShape.up ℤ).next n) x = 0
    rwa [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)]
  let z := (K.sc n).moduleCatCyclesIso.inv ⟨x,h⟩
  exact ⟨_, z, ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles ⟨x,h⟩, rfl⟩

theorem class_closed (h : IsClassOf a x) (j : ℤ) : K.d n j x = 0 := by
  obtain ⟨z,rfl,-⟩ := h
  exact ConcreteCategory.congr_hom (K.iCycles_d n j) z

theorem class_map (f : K ⟶ T) (h : IsClassOf a x) :
    IsClassOf (homologyMap f n a) (f.f n x) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨cyclesMap f n z, ConcreteCategory.congr_hom (cyclesMap_i f n) z,
    (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).symm⟩

theorem class_sub (h : IsClassOf a x) (k : IsClassOf b y) : IsClassOf (a-b) (x-y) := by
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact ⟨z-w,map_sub (K.iCycles n).hom z w,map_sub (K.homologyπ n).hom z w⟩

theorem class_eq (h : IsClassOf a x) (k : IsClassOf b y) :
    a = b ↔ ∃ t, K.d (n-1) n t = x-y := by
  rw [← sub_eq_zero]
  have e := class_sub h k
  generalize a-b = c, x-y = z at e ⊢
  obtain ⟨u,rfl,rfl⟩ := e
  rw [← ((ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance).eq_iff,
    map_zero, ← ModuleCat.comp_apply, K.homology_π_ι, ModuleCat.comp_apply]
  have hp : (ComplexShape.up ℤ).prev n = n-1 :=
    (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n-1) n by
      change n-1+1=n
      omega)
  rw [← hp]
  exact (K.sc n).moduleCat_pOpcycles_eq_zero_iff _

end Masullo.ADI.Scholze.Construction
