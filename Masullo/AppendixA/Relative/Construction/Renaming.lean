module

public import Masullo.AppendixA.Relative.Construction.Evaluation

/-! Evaluation of the chosen relative chain algebra before normalization. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory AlgebraicTopology Masullo.ADII.Higher Masullo.ADII.Higher.Weighted
open Masullo.ADII.Scholze.RelativeAlgebra
open scoped Simplicial

variable {B : Type} [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "coeff" => SimplexWeights.coefficients
local notation "DX" => X ⋙ DiscreteAlgebras.embed (discrete B)

local notation "AltX" => HomologicalComplex.extend
  (CategoryTheory.Functor.obj (Alt) (CategoryTheory.Functor.obj (modules B) X)) emb
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)
local notation "il" => (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 1)

/-- Renaming along the first inclusion is multiplication by the renamed
unit. This holds in the actual algebra, prior to taking homology. -/
theorem times_unit (A : ChainAlgebra (CommRingCat.of B)) (p : ℕ)
    (x : (A.level oneI).X p) :
    ((A.level twoI).XIsoOfEq (Nat.cast_add p 0).symm).hom
      (A.mul oneI oneI p (0 : ℕ) x ((A.rename e₀).f (0 : ℕ) A.unit)) =
      (A.rename il).f p x := by
  let j := (Equiv.sumEmpty (Fin 1) (Fin 0)).toEmbedding
  have h : (Function.Embedding.refl (Fin 1)).sumMap e₀ = j.trans il := by
    ext z
    cases z with
    | inl => rfl
    | inr b => exact Fin.elim0 b
  have he := A.laws.natural (I := oneI) (J := emptyI) (K := oneI) (L := oneI)
    (Function.Embedding.refl _) e₀ (p : ℤ) (0 : ℕ) x A.unit
  rw [h, A.rename_comp (I := FintypeCat.of (Fin 1 ⊕ Fin 0)) (J := oneI) (K := twoI),
    A.rename_id, HomologicalComplex.comp_f, ModuleCat.comp_apply] at he
  erw [← he]
  exact congrArg ((A.rename (I := oneI) (J := twoI) il).f p) (eq_of_heq (A.laws.right_unit oneI p x))

theorem front_zero (p : ℕ) : front (show p+0=p from rfl) = 𝟙 ⦋p⦌ := by
  ext k : 3
  rfl

private theorem read_injective (n : ℕ) : Function.Injective (readAlt X n) :=
  (((Alt).obj ((modules B).obj X)).extendXIso emb (ComplexShape.embeddingUpNat_f n)).toLinearEquiv.injective

/-- Lift the singleton evaluation coherently to the binary level,
retaining the signed product identity and the original singleton map. -/
theorem cup_comparison (A : ChainAlgebra (CommRingCat.of B)) (f : A.level oneI ⟶ AltX)
    (hf : IsCup X A f) :
    ∃ g : A.level twoI ⟶ AltX, A.rename il ≫ g = f ∧
    ∀ (p q : ℕ) (x : (A.level oneI).X p) (y : (A.level oneI).X q),
      readAlt X (p+q) (g.f (p+q : ℕ)
        (((A.level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom (A.mul oneI oneI p q x y))) =
        (X.map (front (show p+q=p+q from rfl))).hom (readAlt X p (f.f p x)) *
        (X.map (back (show p+q=p+q from rfl))).hom (readAlt X q (f.f q y)) := by
  obtain ⟨hu, g, hg⟩ := hf
  refine ⟨g, ?_, hg⟩
  apply HomologicalComplex.Hom.ext
  funext t
  by_cases ht : ∃ n : ℕ, (n : ℤ) = t
  · obtain ⟨n,rfl⟩ := ht
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => read_injective X n ?_
    have h := hg n 0 x ((A.rename e₀).f 0 A.unit)
    erw [times_unit A n x, front_zero, X.map_id] at h
    erw [hu, map_one, mul_one] at h
    exact h
  · exact (((Alt).obj ((modules B).obj X)).isZero_extend_X emb t
      (fun i hi => ht ⟨i, hi⟩)).eq_of_tgt _ _

end Masullo.ADI.Scholze.Construction.AW
