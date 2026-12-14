module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.CechFrobenius
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! The Čech coefficient formula and the specified Čech endomorphism
of Proposition I.3.5.2.2, p. 101, in the derived category. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "T(" p ")" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "σC(" p ")" => Functor.mapHomologicalComplex (T(p)) (ComplexShape.up ℕ)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)

local notation "E" => completedFiniteIdentification p U
local notation "act" => Iso.hom (E) ≫ ToricCochains.normalizedMap p U ≫
  CategoryTheory.Functor.map (σC(p)) (Iso.inv (E))

local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

private theorem formula_of_factor {C : Type*} [Category* C] (σ : C ⥤ C)
    {X Y Z : C} (e : X ≅ Y) (g : Y ⟶ σ.obj Y) (v : X ⟶ σ.obj X)
    (w : Z ⟶ σ.obj Z) (c : X ⟶ Z) (f : Y ⟶ Z)
    (hc : c = e.hom ≫ f) (hg : f ≫ w = g ≫ σ.map f) (hv : c ≫ w = v ≫ σ.map c) :
    (e.hom ≫ g ≫ σ.map e.inv) ≫ σ.map c = v ≫ σ.map c := by
  rw [← hv, hc, Category.assoc, Category.assoc, ← σ.map_comp, Iso.inv_hom_id_assoc,
    Category.assoc, hg]

/-- Agreement of the coefficient formula with the specified Čech action
after the comparison to the completed common cochains. -/
public theorem cech_formula_lastArrow (A : smoothRings.FullSubcategory)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj) :
    (act) ≫ (σC(p)).map (lastArrowToCompletedCommon p U A φ) =
      cechFrobenius p U ≫ (σC(p)).map (lastArrowToCompletedCommon p U A φ) :=
  formula_of_factor (σC(p)) (E) (ToricCochains.normalizedMap p U) (cechFrobenius p U)
    ((envelopeFrobenius p).normalizedMap A) (lastArrowToCompletedCommon p U A φ)
    (normalizeMap (Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)))
    (completedLastArrow_factor p U A φ) (ToricCochains.lift_square p U A φ)
    (cechFrobenius_lastArrow p U A φ)

private theorem derived_iso {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : X ⟶ Y)
    (hf : QuasiIso f) : IsIso ((Qh).map ((σC(p)).map f)) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
  exact HomologicalComplex.quasiIso_map_of_preservesHomology f (T(p))

/-- Paper: Proposition I.3.5.2.2, p. 101. The explicit coefficient
formula represents the specified Čech Frobenius in the derived category. -/
public theorem cech_formula_derived :
    (Qh).map (act) = (Qh).map (cechFrobenius p U) := by
  let A := specialFiber.obj ⟨CommAlgCat.of S R, U.smooth⟩
  let φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj := RingEquiv.refl _
  let c := lastArrowToCompletedCommon p U A φ
  have := derived_iso p c (quasiIso_lastArrowToCompletedCommon p U A φ)
  apply (cancel_mono ((Qh).map ((σC(p)).map c))).mp
  rw [← (Qh).map_comp, ← (Qh).map_comp]
  exact congrArg (fun f => (Qh).map f) (cech_formula_lastArrow p U A φ)

end Masullo.ADII.Scholze.FrobeniusTotal
