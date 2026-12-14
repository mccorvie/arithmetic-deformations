module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.TotalCriterion

/-! Complete I.3.5.2.2. Frobenius from three squares of nonnegative complexes. -/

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

private theorem paste_actions {C : Type*} [Category* C] (σ : C ⥤ C)
    {L K T : C} (j : L ⟶ K) (a : K ⟶ T) (l : L ⟶ σ.obj L)
    (u : K ⟶ σ.obj K) (t : T ⟶ σ.obj T)
    (hj : j ≫ u = l ≫ σ.map j) (ha : a ≫ t = u ≫ σ.map a) :
    (j ≫ a) ≫ t = l ≫ σ.map (j ≫ a) := by
  rw [Category.assoc, ha, ← Category.assoc, hj, Category.assoc, σ.map_comp]

/-- Paper: Proposition I.3.5.2.2, p. 101. It suffices to construct the
actions on the presentation complex and the affine total, commuting with
comparison and both augmentations. These are equalities of cochain maps,
prior to passage to the derived category. -/
theorem exists_frobenius_framed_of_cochain_squares (p : Nat.Primes)
    (hsq : ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R),
      let K := (Pp(p)).obj ((Hh).obj F.presentation.K)
      let T := (Pp(p)).obj ((Hh).obj F.presentation.affineTotal)
      let j := (Pp(p)).map ((Hh).map F.comparison)
      let a := (Pp(p)).map ((Hh).map F.presentation.eta)
      let b := (Pp(p)).map ((Hh).map F.presentation.iota)
      ∃ (u : K ⟶ (Rp(p)).obj K) (t : T ⟶ (Rp(p)).obj T),
        j ≫ u = JacksonFrobenius.cochain p F ≫ (Rp(p)).map j ∧
        a ≫ t = u ≫ (Rp(p)).map a ∧
        b ≫ t = cechFrobenius p F.presentation ≫ (Rp(p)).map b) :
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
  refine ⟨envelopeFrobenius p, ?_⟩
  intro d k R _ _ P A φ Rσ Lp Cp extLp extCp uL uC
  let eP := completedFramedEquiv p P A φ
  refine ⟨eP, (envelopeFrobenius p).cochainMap A, framedJacksonFrobenius p P,
    completedFramedEquiv_unit p P A φ, (envelopeFrobenius p).cochainMap_apply A,
    framedJacksonFrobenius_deg0 p P, ?_⟩
  obtain ⟨u, t, hj, ha, hb⟩ := hsq P
  have hj' := PrimeSquare.derivedAction_square p ((Pp(p)).map ((Hh).map P.comparison))
    (JacksonFrobenius.cochain p P) u hj
  have ha' := PrimeSquare.derivedAction_square p ((Pp(p)).map ((Hh).map P.presentation.eta))
    u t ha
  have hb' := PrimeSquare.derivedAction_square p ((Pp(p)).map ((Hh).map P.presentation.iota))
    (cechFrobenius p P.presentation) t hb
  exact PrimeSquare.intertwining_of_total p P A φ (PrimeSquare.derivedAction p t)
    (paste_actions Rσ.mapDerivedCategory _ _ _ _ _ hj' ha') hb'

end Masullo.ADII.Scholze
