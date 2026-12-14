module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Unit
public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Normalization
import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Regular

/-! Proposition I.3.5.2.2, p. 101. The termwise p-adic completion
of the affine zigzag (I.3.2.4.1) over the h-completed base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Masullo.ADII.Affine AffineCompletion
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "unitP(" p ")" =>
  NatTrans.mapHomologicalComplex (modulePrimeCompletionUnit p) (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable (p : Nat.Primes) {d k e : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Proposition I.3.5.2.2, p. 101. The framed comparison in (I.3.2.4.1)
remains a quasi-isomorphism after termwise p-adic completion. -/
theorem quasiIso_completed_comparison (F : FramedPresentation d k R) :
    QuasiIso ((P(p)).map ((Hh).map F.comparison)) :=
  AffineCompletion.quasiIso p _ (fun n => (FramedCompletion.framed_terms_regular p F n).1)
    (jackson_regular p F.presentation) F.quasiIso_comparison_completedBase

/-- Paper: Proposition I.3.5.2.2, p. 101. The augmentation from the full Jackson
complex to the total remains a quasi-isomorphism after p-adic completion. -/
theorem quasiIso_completed_eta (U : ToricPresentation e R) :
    QuasiIso ((P(p)).map ((Hh).map U.eta)) :=
  AffineCompletion.quasiIso p _ (jackson_regular p U) (total_regular p U)
    U.quasiIso_eta_completedBase

/-- Paper: Proposition I.3.5.2.2, p. 101. The incoming normalized Čech arrow
to the total remains a quasi-isomorphism after p-adic completion. -/
theorem quasiIso_completed_iota (U : ToricPresentation e R) :
    QuasiIso ((P(p)).map ((Hh).map U.iota)) :=
  AffineCompletion.quasiIso p _ (cech_regular p U) (total_regular p U)
    U.quasiIso_iota_completedBase

/-- Paper: Proposition I.3.5.2.2, p. 101. Completing the last arrow termwise
gives a quasi-isomorphism to the p-completed common cochains. -/
theorem quasiIso_completed_lastArrow (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) : QuasiIso ((P(p)).map (lastArrow U A φ)) :=
  AffineCompletion.quasiIso p _ (cech_regular p U) (cochains_regular p A)
    (quasiIso_lastArrow U A φ)

/-- Paper: Proposition I.3.5.2.2, p. 101, using Theorem I.3.2.4.1, p. 88. All four
actual maps of (I.3.2.4.1) survive termwise p-adic completion over Ŝ. -/
theorem affine_zigzag_completed (F : FramedPresentation d k R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    QuasiIso ((P(p)).map ((Hh).map F.comparison)) ∧
    QuasiIso ((P(p)).map ((Hh).map F.presentation.eta)) ∧
    QuasiIso ((P(p)).map ((Hh).map F.presentation.iota)) ∧
    QuasiIso ((P(p)).map (lastArrow F.presentation A φ)) :=
  ⟨quasiIso_completed_comparison p F, quasiIso_completed_eta p F.presentation,
    quasiIso_completed_iota p F.presentation, quasiIso_completed_lastArrow p F.presentation A φ⟩

section LastArrow

/-- Paper: Proposition I.3.5.2.2, p. 101. The last cochain map with target
the normalization of the actual jointly completed common algebra. -/
def lastArrowToCompletedCommon (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    (P(p)).obj ((Hh).obj (normalizedCochains U.cech)) ⟶ normalize (completedCommon p A) :=
  (P(p)).map (lastArrow U A φ) ≫ normalizationComparison p (common A)

/-- The square for the last arrow commutes already on cochains. -/
theorem lastArrowToCompletedCommon_unit (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    (unitP(p)).app ((Hh).obj (normalizedCochains U.cech)) ≫ lastArrowToCompletedCommon p U A φ =
      lastArrow U A φ ≫ normalizeMap (toCompletedCommon p A) := by
  exact comparison_unit p A (lastArrow U A φ)

/-- Paper: Proposition I.3.5.2.2, p. 101. The last arrow to the complex on
which coefficientwise Frobenius acts is a quasi-isomorphism. -/
theorem quasiIso_lastArrowToCompletedCommon (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) : QuasiIso (lastArrowToCompletedCommon p U A φ) := by
  have h₁ := quasiIso_completed_lastArrow p U A φ
  have h₂ := quasiIso_normalizationComparison_common p A
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- Paper: Proposition I.3.5.2.2, p. 101. The finite identification of Theorem
I.3.2.4.1 after completing the terms on the left and the coefficients on the right. -/
def completedFiniteIdentification (U : ToricPresentation e R) :
    (P(p)).obj ((Hh).obj (normalizedCochains U.cech)) ≅
      normalize (finiteCech U ⋙ primeCompletionFunctor p) :=
  have := normalizationComparison_finite_isIso p U
  (P(p)).mapIso (exists_finiteIdentification U).exists.choose ≪≫
    asIso (normalizationComparison p (finiteCech U))

/-- The completed finite identification agrees on every original normalized
coefficient with the identification fixing coefficients in §I.3.2.4. -/
theorem completedFiniteIdentification_unit (U : ToricPresentation e R) :
    (unitP(p)).app ((Hh).obj (normalizedCochains U.cech)) ≫ (completedFiniteIdentification p U).hom =
      (exists_finiteIdentification U).exists.choose.hom ≫ jointUnit p (finiteCech U) := by
  rw [completedFiniteIdentification, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    ← Category.assoc, ← NatTrans.naturality, Category.assoc, normalizationComparison_unit]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. After the finite identification,
completing the normalized lift map gives the normalized map of completed
cosimplicial algebras. This equality is on cochains. -/
theorem completed_liftMap_square (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    (P(p)).map ((exists_finiteIdentification U).exists.choose.hom ≫ normalizeMap (liftMap U A φ)) ≫
        normalizationComparison p (common A) =
      (completedFiniteIdentification p U).hom ≫
        normalizeMap (Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p)) := by
  rw [completedFiniteIdentification, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Category.assoc, normalizationComparison_natural]

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized lift on the jointly
completed coefficient diagrams is itself a quasi-isomorphism. -/
theorem quasiIso_completed_liftMap (U : ToricPresentation e R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    QuasiIso (normalizeMap (Functor.whiskerRight (liftMap U A φ) (primeCompletionFunctor p))) := by
  let f := (exists_finiteIdentification U).exists.choose.hom ≫ normalizeMap (liftMap U A φ)
  have h₁ : QuasiIso ((P(p)).map f) := by
    apply AffineCompletion.quasiIso p _ (cech_regular p U) (cochains_regular p A)
    have he : QuasiIso (exists_finiteIdentification U).exists.choose.hom := quasiIso_of_isIso _
    exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ he (quasiIso_lift U A φ)
  have h₂ := quasiIso_normalizationComparison_common p A
  apply (quasiIso_iff_comp_left (completedFiniteIdentification p U).hom _).mp
  rw [← completed_liftMap_square]
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

end LastArrow

end Masullo.ADII.Scholze
