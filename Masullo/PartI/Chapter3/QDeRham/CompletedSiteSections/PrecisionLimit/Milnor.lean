module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonHomotopy
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Countable inverse limits in the singleton total of §7.2.
The Milnor comparison below takes place in unbounded complexes of modules. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Limits Opposite Weighted
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Δ" => SimplexCategory
local notation "Tot" => total (simplexChains R)

section

open CountableMilnorTower

/-- A morphism of surjective towers of complexes which is a quasi-isomorphism
at every stage gives a quasi-isomorphism of the indicated strict limits. -/
theorem milnor {D E : ℕᵒᵖ ⥤ Cx} (s : Cone D) (t : Cone E)
    (hs : IsLimit s) (ht : IsLimit t)
    (es : ∀ n, Epi (D.map (homOfLE (Nat.le_succ n)).op))
    (et : ∀ n, Epi (E.map (homOfLE (Nat.le_succ n)).op))
    (f : D ⟶ E) (hf : ∀ n, QuasiIso (f.app (op n))) (g : s.pt ⟶ t.pt)
    (hg : ∀ n, g ≫ t.π.app (op n) = s.π.app (op n) ≫ f.app (op n)) :
    QuasiIso g := by
  have hs' := quasiIso_augmentationMap_ofCone s hs
  have ht' := quasiIso_augmentationMap_ofCone t ht
  have hf' := map_quasiIso_and_milnor_triangle.1 f hf
  apply (quasiIso_iff_comp_right g (TowerAugmentation.ofCone t).augmentationMap (hφ' := ht')).mp
  erw [TowerAugmentation.augmentationMap_naturality (TowerAugmentation.ofCone s)
      (TowerAugmentation.ofCone t) g f hg]
  exact quasiIso_comp _ _ (hφ := hs') (hφ' := hf')

end

/-- Singleton totalization preserves degreewise epimorphisms. -/
theorem epi_total {X Y : Δ ⥤ Cx} (f : X ⟶ Y) (h : ∀ a, Epi (f.app a)) :
    Epi ((Tot).map f) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro y
  have hy (p : ℕ) := (ModuleCat.epi_iff_surjective ((f.app ⦋p⦌).f (n-p))).mp
    (by infer_instance) (singletonFamilyEquiv Y n y p)
  choose z hz using hy
  refine ⟨(singletonFamilyEquiv X n).symm z, singleton_ext Y ?_⟩
  intro p
  rw [singletonComponent_map, singletonComponent_family_symm]
  exact (hz p).trans (singletonFamilyEquiv_apply Y n y p)

section

variable {J : Type} [SmallCategory J]
variable {D : J ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (s : Cone D)

private def coord (p : ℕ) (q : ℤ) : (Δ ⥤ Cx) ⥤ Type :=
  (evaluation Δ _).obj ⦋p⦌ ⋙ HomologicalComplex.eval _ _ q ⋙ forget (ModuleCat R)

private theorem coord_limit (hs : ∀ a, IsLimit (((evaluation Δ _).obj a).mapCone s)) (n : ℤ) :
    Nonempty (IsLimit (((Tot) ⋙ HomologicalComplex.eval _ _ n ⋙
      forget (ModuleCat R)).mapCone s)) := by
  apply (Types.isLimit_iff _).mpr
  intro y hy
  have ht (p : ℕ) : IsLimit ((coord (R := R) p (n-p)).mapCone s) :=
    isLimitOfPreserves (HomologicalComplex.eval _ _ (n-p) ⋙ forget (ModuleCat R)) (hs ⦋p⦌)
  have lift (p : ℕ) := (Types.isLimit_iff _).mp ⟨ht p⟩
    (fun j => singletonComponent (D.obj j) n p (n-p) (by omega) (y j)) (by
      intro i j f
      exact (singletonComponent_map (D.map f) n p (n-p) (by omega) (y i)).symm.trans
        (congrArg (singletonComponent (D.obj j) n p (n-p) (by omega)) (hy f)))
  choose z hz hu using lift
  refine ⟨(singletonFamilyEquiv s.pt n).symm z, fun j => ?_, fun w hw => ?_⟩
  · apply singleton_ext (D.obj j)
    intro p
    change singletonComponent (D.obj j) n p (n-p) _ (((Tot).map (s.π.app j)).f n _) = _
    erw [singletonComponent_map, singletonComponent_family_symm s.pt n z p]
    exact hz p j
  · apply singleton_ext s.pt
    intro p
    erw [singletonComponent_family_symm s.pt n z p]
    apply hu p
    intro j
    exact (singletonComponent_map (s.π.app j) n p (n-p) (by omega) w).symm.trans
      (congrArg (singletonComponent (D.obj j) n p (n-p) (by omega)) (hw j))

/-- The singleton total is a product over all simplex degrees in each
total degree, so it takes pointwise limits to limits. -/
def totalLimit (hs : ∀ a, IsLimit (((evaluation Δ _).obj a).mapCone s)) :
    IsLimit ((Tot).mapCone s) :=
  HomologicalComplex.isLimitOfEval _ _ fun n =>
    isLimitOfReflects (forget (ModuleCat R)) (coord_limit s hs n).some

end
end Masullo.ADII.Higher.IAlgebra.Precision
