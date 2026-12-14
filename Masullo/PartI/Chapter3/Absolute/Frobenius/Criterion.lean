module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Unit
public import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius

/-! Assembly of the Frobenius clause of Proposition I.3.5.2.2. -/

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

/-- Paper: Proposition I.3.5.2.2, p. 101. For a Frobenius of the common algebra,
a single square on the h-completed framed complex suffices. The vertical
arrows are the explicit Jackson action and coefficientwise Frobenius. -/
theorem exists_frobenius_framed_of_unit (p : Nat.Primes) (F : Frobenius p)
    (hunit :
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
        let eP := completedFramedEquiv p P A φ
        uL ≫ DerivedCategory.Q.map (framedJacksonFrobenius p P) ≫
            Rσ.mapDerivedCategoryFactors.inv.app extLp ≫ Rσ.mapDerivedCategory.map eP.hom =
          (framedEquiv P A φ).hom ≫ uC ≫ DerivedCategory.Q.map (F.cochainMap A) ≫
            Rσ.mapDerivedCategoryFactors.inv.app extCp) :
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
  refine ⟨F, ?_⟩
  intro d k R _ _ P A φ Rσ Lp Cp extLp extCp uL uC
  let eP := completedFramedEquiv p P A φ
  have he := completedFramedEquiv_unit p P A φ
  refine ⟨eP, F.cochainMap A, framedJacksonFrobenius p P, he,
    F.cochainMap_apply A, framedJacksonFrobenius_deg0 p P, ?_⟩
  exact (frobenius_intertwining_iff_unit F P A φ eP (framedJacksonFrobenius p P) he).mpr
    (hunit P A φ)

end Masullo.ADII.Scholze
