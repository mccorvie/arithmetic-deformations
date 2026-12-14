module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Staircase
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.LimCobar
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! Roos-acyclic diagrams: injective diagrams and products of co-representables. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

/-- The limit functor on diagrams of modules is additive. -/
instance limAdditive : (lim : (J ⥤ ModuleCat.{u} B) ⥤ ModuleCat.{u} B).Additive where
  map_add {F G f g} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

section Closure

theorem natₗ_add {G G' : J ⥤ ModuleCat.{u} B} (f g : G ⟶ G') (p : ℕ) (x : Cochains G p) :
    natₗ (f + g) p x = natₗ f p x + natₗ g p x := rfl

theorem natₗ_id (G : J ⥤ ModuleCat.{u} B) (p : ℕ) (x : Cochains G p) :
    natₗ (𝟙 G) p x = x := rfl

theorem roAcyclic_of_decomp {X A A' : J ⥤ ModuleCat.{u} B} (p₁ : X ⟶ A) (i₁ : A ⟶ X)
    (p₂ : X ⟶ A') (i₂ : A' ⟶ X) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) (hA : RoAcyclic A)
    (hA' : RoAcyclic A') : RoAcyclic X := by
  intro p y hy
  obtain ⟨c₁, hc₁⟩ := hA p (natₗ p₁ (p + 1) y) (by rw [d_natₗ, hy, map_zero])
  obtain ⟨c₂, hc₂⟩ := hA' p (natₗ p₂ (p + 1) y) (by rw [d_natₗ, hy, map_zero])
  refine ⟨natₗ i₁ p c₁ + natₗ i₂ p c₂, ?_⟩
  rw [map_add, d_natₗ, d_natₗ, hc₁, hc₂, natₗ_comp_apply, natₗ_comp_apply, ← natₗ_add, h]
  rfl

theorem roAcyclic_of_isZero {X : J ⥤ ModuleCat.{u} B} (hX : IsZero X) : RoAcyclic X :=
  fun p y _ => ⟨0, by rw [map_zero, cochains_eq_zero_of_isZero hX y]⟩

theorem roAcyclic_of_retract {X A : J ⥤ ModuleCat.{u} B} (i : X ⟶ A) (r : A ⟶ X)
    (h : i ≫ r = 𝟙 X) (hA : RoAcyclic A) : RoAcyclic X :=
  roAcyclic_of_decomp i r (0 : X ⟶ A) (0 : A ⟶ X) (by rw [h, zero_comp, add_zero]) hA hA

theorem roAcyclic_of_iso {X A : J ⥤ ModuleCat.{u} B} (e : X ≅ A) (hA : RoAcyclic A) :
    RoAcyclic X :=
  roAcyclic_of_retract e.hom e.inv e.hom_inv_id hA

end Closure

section Injective

theorem roAcyclic_of_exactAt (G : J ⥤ ModuleCat.{u} B)
    (h : ∀ p : ℕ, ((lim.mapHomologicalComplex _).obj (cobar G)).ExactAt (p + 1)) :
    RoAcyclic G := by
  intro p y hy
  have h' := (h p).of_iso (limCobarIso G)
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h'
  exact h' y hy

instance injective_cobar_X (I : J ⥤ ModuleCat.{u} B) [Injective I] (n : ℕ) :
    Injective ((cobar I).X n) := by
  have : ∀ σ : Fin (n + 1) ⥤ J, Injective (I.obj (σ.obj (Fin.last n))) :=
    fun σ => injective_obj_of_injective I _
  exact injective_coRep

instance injective_single₀_X (I : J ⥤ ModuleCat.{u} B) [Injective I] (n : ℕ) :
    Injective (((CochainComplex.single₀ (J ⥤ ModuleCat.{u} B)).obj I).X n) := by
  cases n with
  | zero => exact Injective.of_iso (HomologicalComplex.singleObjXSelf _ _ I).symm inferInstance
  | succ n => exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 I (n + 1)
      (by simp)).injective

/-- Injective diagrams are Roos-acyclic. -/
theorem roAcyclic_of_injective (I : J ⥤ ModuleCat.{u} B) [Injective I] : RoAcyclic I := by
  have hq : QuasiIso (cobarι I) := inferInstance
  rw [CochainComplex.quasiIso_iff_of_injective] at hq
  have he := Functor.homotopyEquivalences_mapHomologicalComplex_map lim _ hq
  have hq' := homotopyEquivalences_le_quasiIso _ _ _ he
  refine roAcyclic_of_exactAt I fun p => ?_
  have hz : ((lim.mapHomologicalComplex _).obj
      ((CochainComplex.single₀ (J ⥤ ModuleCat.{u} B)).obj I)).ExactAt (p + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp)]
    exact ShortComplex.exact_of_isZero_X₂ _ (Functor.map_isZero (lim : (J ⥤ ModuleCat.{u} B) ⥤ _)
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 I (p + 1) (by simp)))
  have : QuasiIso ((lim.mapHomologicalComplex _).map (cobarι I)) := hq'
  exact (quasiIsoAt_iff_exactAt ((lim.mapHomologicalComplex _).map (cobarι I)) (p + 1) hz).mp
    inferInstance

end Injective

end Masullo.Roos
