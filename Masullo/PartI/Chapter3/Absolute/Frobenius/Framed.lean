module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedAugmentations
import Masullo.PartI.Chapter3.Absolute.Frobenius.Augmented

/-! Complete I.3.5.2.2. Framed Frobenius comparison at a prime.

The constructions use the Taylor completion at q = 1. Compatibility
of the maps with the framed complexes concerns this model. Relating
these maps to the functorial operations on the full Habiro construction
requires a separate comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Proposition I.3.5.2.2 (Conjecture 6.1), p. 101. Existence of a `Frobenius p`
whose induced action on `normalize (completedCommon p A)` intertwines, via the
`p`-completed framed comparison induced by `framedEquiv`, with a `q ↦ q^p`
semilinear cochain map on the `p`-completed Aomoto–Jackson complex acting in
degree zero as `framedFrobenius p P.toEtaleFrame`. -/
theorem exists_frobenius_framed (p : Nat.Primes) :
    ∃ F : Frobenius p,
      ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
        (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
        let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
        let Cp := normalize (completedCommon p A)
        let extLp := Lp.extend ComplexShape.embeddingUpNat
        let extCp := Cp.extend ComplexShape.embeddingUpNat
        let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
          (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
        let uC : (Qh).obj (cochains.obj A) ⟶ (Qh).obj Cp :=
          (Qh).map (normalizeMap (toCompletedCommon p A))
        ∃ (eP : (Qh).obj Lp ≅ (Qh).obj Cp)
          (frobCoh : extCp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extCp)
          (ψ : extLp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extLp),
          uL ≫ eP.hom = (framedEquiv P A φ).hom ≫ uC ∧
          (∀ (n : ℕ) (x : Cp.X n),
            ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (frobCoh.f (n : ℤ)
                ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.phi A ⦋n⦌ x.val) ∧
          (∀ x : AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R),
            (Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (framedDeg0ToCompleted p P.toEtaleFrame x))) =
              framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x)) ∧
          DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extLp ≫ Rσ.mapDerivedCategory.map eP.hom =
            eP.hom ≫ DerivedCategory.Q.map frobCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extCp := by
  apply exists_frobenius_framed_of_augmentations
  intro l R _ _ U
  exact ⟨FrobeniusTotal.totalFrobenius p U, FrobeniusTotal.eta_frobenius p U,
    FrobeniusTotal.iota_cechFrobenius p U⟩

end Masullo.ADII.Scholze
