module

public import Masullo.AppendixA.Relative.Construction.FormClass

/-! The external product on integer-graded cohomology. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)
local notation "il" => (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 1)

theorem derived_class_map {P Q : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ Q)
    (j : ℤ) :
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j).inv.app P ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} R) j).map (DerivedCategory.Q.map f) ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j).hom.app Q =
      homologyMap f j := by
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) j
  exact (congrArg (e.inv.app P ≫ ·) (e.hom.naturality f)).trans (e.inv_hom_id_app_assoc _ _)

variable (A : ChainAlgebra (CommRingCat.of R))

theorem class_unit : ∃ z, IsClassOf z (((A.rename e₀).f 0) A.unit) := by
  obtain ⟨t,ht⟩ := exists_class A.laws.unit_closed
  exact ⟨_, class_map _ ht⟩

private theorem exists_class_cast {K : CochainComplex (ModuleCat.{0} R) ℤ} {i j : ℤ}
    (h : i=j) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    ∃ z, IsClassOf z ((K.XIsoOfEq h).hom x) := by
  subst j
  exact exists_class hx

/-- The target of the external product represents a unique cohomology
class at the singleton, by positive fibrancy. -/
theorem class_product {p q : ℕ} {x : (A.level oneI).X p} {y : (A.level oneI).X q}
    {cx : (A.level oneI).homology p} {cy : (A.level oneI).homology q}
    (hx : IsClassOf cx x) (hy : IsClassOf cy y) :
    ∃ (z : (A.level oneI).homology (↑(p+q : ℕ))),
      IsClassOf (homologyMap (A.rename (I := oneI) (J := twoI) il) (↑(p+q : ℕ)) z)
        (((A.level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom (A.mul oneI oneI p q x y)) := by
  have h : (A.level twoI).d (p+q : ℤ) (p+q+1 : ℤ) (A.mul oneI oneI p q x y) = 0 := by
    erw [A.laws.leibniz oneI oneI p q x y, class_closed hx, class_closed hy, map_zero, LinearMap.zero_apply,
      map_zero, map_zero, map_zero, smul_zero, zero_add]
  obtain ⟨z,hz⟩ := exists_class_cast (K := A.level twoI) (Nat.cast_add p q).symm _ h
  let j := A.rename (I := oneI) (J := twoI) il
  have hj : QuasiIso j := A.positive _ ⟨0⟩
  have hi : IsIso (homologyMap j (↑(p+q : ℕ))) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp hj _)
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap j (↑(p+q : ℕ)))).mp
    inferInstance z
  exact ⟨w,hz⟩

end Masullo.ADI.Scholze.Construction
