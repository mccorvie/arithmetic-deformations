module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Fibre

/-! Independence of the presentations on the special fibre of II.3.8.3.1. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v w

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {N : Normalization G} {p : Nat.Primes}

section Change

variable {S : Type v} [Category.{w} S] (R : Sᵒᵖ ⥤ CommAlgCat.{u} (A ⧸ G.I))
  (M M' M'' : ∀ U, Presentation N p (R.obj U))

/-- Changing presentations commutes with cup products. -/
public theorem changePresentation_product (U : Sᵒᵖ) (i j : ℕ)
    (x : (M U).classes i) (y : (M U).classes j) :
    (changePresentation R M M' (i+j)).hom.app U ((M U).product i j x y) =
      (M' U).product i j ((changePresentation R M M' i).hom.app U x)
        ((changePresentation R M M' j).hom.app U y) := by
  rw [changePresentation_app, changePresentation_app, changePresentation_app]
  exact (M U).map_product (M' U) _ i j x y

public theorem changePresentation_trans (j : ℕ) :
    changePresentation R M M' j ≪≫ changePresentation R M' M'' j =
      changePresentation R M M'' j := by
  apply Iso.ext
  simp only [changePresentation, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

end Change

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G) (p : Nat.Primes)
  (M : ∀ U, Presentation N p ((etaleRings f).obj U))

local notation "B" => CompletedBase G p
local notation "C" => B ⧸ Ideal.map (algebraMap A B) (G.J p)

/-- The comparison on the Adams special fibre is independent of the arbitrary
chart choices after the isomorphism given by change of presentations. -/
public theorem fibreComparison_change (j : ℕ) :
    fibreComparison f N p j ≪≫
        (chartModules (fibreToScheme p f) C).mapIso
          (changePresentation (etaleRings f) (etalePresentation f N p) M j) =
      (chartModules (fibreToScheme p f) C).mapIso (comparisonIso (etaleRings f) M j) := by
  apply Iso.ext
  simp only [fibreComparison, changePresentation, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, ← Functor.map_comp, Iso.hom_inv_id_assoc]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
