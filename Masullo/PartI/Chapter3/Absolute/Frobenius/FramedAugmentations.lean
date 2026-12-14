module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.CochainSquares
public import Masullo.PartI.Chapter3.Absolute.Frobenius.K.Comparison
import Masullo.PartI.Chapter3.Absolute.Frobenius.Section

/-! Complete I.3.5.2.2. Frobenius on the comparison from a framed chart. -/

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

local notation "Pp(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "Rp(" p ")" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (qPow (p : ℕ))) (ComplexShape.up ℕ)

private theorem FrobeniusK.section_compatible (p : Nat.Primes)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R) :
    ∀ a, PrimeAction.toricPadicOperation F.presentation p (FrobeniusK.padicSection p F a) =
      FrobeniusK.padicSection p F (framedFrobenius p F.toEtaleFrame a) := by
  have he := F.sectionPadic_unique p (FrobeniusK.padicSection p F)
    (FrobeniusK.padicSection_of p F)
  rw [he]
  exact F.sectionPadic_frobenius p

/-- Paper: Proposition I.3.5.2.2, p. 101. The first square of the completed
zigzag commutes on cochains in every degree. -/
theorem FrobeniusK.comparison_frobenius (p : Nat.Primes)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R) :
    let j := FrobeniusK.completedComparison p F
    j ≫ FrobeniusK.cochain p F.presentation =
      JacksonFrobenius.cochain p F ≫ (Rp(p)).map j := by
  exact FrobeniusK.comparison p F (FrobeniusK.section_compatible p F)

private theorem cmp_def (p : Nat.Primes)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R) :
    (Pp(p)).map ((Hh).map F.comparison) = FrobeniusK.completedComparison p F := by
  rfl

private theorem transport_square (p : Nat.Primes)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R)
    (j : (Pp(p)).obj ((Hh).obj F.L) ⟶ (Pp(p)).obj ((Hh).obj F.presentation.K))
    (v : (Pp(p)).obj ((Hh).obj F.presentation.K) ⟶
      (Rp(p)).obj ((Pp(p)).obj ((Hh).obj F.presentation.K)))
    (hj : j = FrobeniusK.completedComparison p F)
    (hv : v = FrobeniusK.cochain p F.presentation) :
    j ≫ v = JacksonFrobenius.cochain p F ≫ (Rp(p)).map j := by
  subst j v
  exact FrobeniusK.comparison_frobenius p F

private def toricAction (p : Nat.Primes)
    {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R) :
    (Pp(p)).obj ((Hh).obj U.K) ⟶ (Rp(p)).obj ((Pp(p)).obj ((Hh).obj U.K)) :=
  FrobeniusK.cochain p U

private theorem toricAction_eq (p : Nat.Primes)
    {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R) :
    toricAction p U = FrobeniusK.cochain p U := by
  rfl

private theorem first_square (p : Nat.Primes)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R) :
    let j := (Pp(p)).map ((Hh).map F.comparison)
    j ≫ toricAction p F.presentation =
      JacksonFrobenius.cochain p F ≫ (Rp(p)).map j :=
  transport_square p F _ _ (cmp_def p F) (toricAction_eq p F.presentation)

private theorem all_squares (p : Nat.Primes)
    (hT : ∀ {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R),
      let T := (Pp(p)).obj ((Hh).obj U.affineTotal)
      let a := (Pp(p)).map ((Hh).map U.eta)
      let b := (Pp(p)).map ((Hh).map U.iota)
      ∃ t : T ⟶ (Rp(p)).obj T,
        a ≫ t = FrobeniusK.cochain p U ≫ (Rp(p)).map a ∧
        b ≫ t = cechFrobenius p U ≫ (Rp(p)).map b) :
    ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R),
      let K := (Pp(p)).obj ((Hh).obj F.presentation.K)
      let T := (Pp(p)).obj ((Hh).obj F.presentation.affineTotal)
      let j := (Pp(p)).map ((Hh).map F.comparison)
      let a := (Pp(p)).map ((Hh).map F.presentation.eta)
      let b := (Pp(p)).map ((Hh).map F.presentation.iota)
      ∃ (u : K ⟶ (Rp(p)).obj K) (t : T ⟶ (Rp(p)).obj T),
        j ≫ u = JacksonFrobenius.cochain p F ≫ (Rp(p)).map j ∧
        a ≫ t = u ≫ (Rp(p)).map a ∧
        b ≫ t = cechFrobenius p F.presentation ≫ (Rp(p)).map b := by
  intro d k R _ _ F
  obtain ⟨t, ha, hb⟩ := hT F.presentation
  exact ⟨toricAction p F.presentation, t, first_square p F, ha, hb⟩

/-- Paper: Proposition I.3.5.2.2, p. 101. Only the two augmentations of
the affine total remain. It suffices to treat toric presentations without
a choice of framing, target object or identification of special fibres. -/
theorem exists_frobenius_framed_of_augmentations (p : Nat.Primes)
    (hT : ∀ {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R),
      let T := (Pp(p)).obj ((Hh).obj U.affineTotal)
      let a := (Pp(p)).map ((Hh).map U.eta)
      let b := (Pp(p)).map ((Hh).map U.iota)
      ∃ t : T ⟶ (Rp(p)).obj T,
        a ≫ t = FrobeniusK.cochain p U ≫ (Rp(p)).map a ∧
        b ≫ t = cechFrobenius p U ≫ (Rp(p)).map b) :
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
  exact exists_frobenius_framed_of_cochain_squares p (all_squares p hT)

end Masullo.ADII.Scholze
