module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Cochains
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars

/-! Proposition I.3.5.2.2. Testing intertwining at the derived completion unit. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" A ")" => A ⧸ (Ideal.span {algebraMap S A h})
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Proposition I.3.5.2.2, p. 101. Restriction along the parameter change
preserves derived p-completeness of the normalized common complex. -/
theorem frobenius_target_complete (p : Nat.Primes) (A : SmoothZ) :
    let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    IsDerivedComplete (Ideal.span {((p : ℕ) : Sh)})
      (Rσ.mapDerivedCategory.obj ((Qh).obj (normalize (completedCommon p A)))) := by
  intro Rσ
  apply (isDerivedComplete_restrictScalars_iff Sh Sh (qPow (p : ℕ)) _ _).mpr
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact (completedCommon_derivedCompletion p A).1

/-- Paper: Proposition I.3.5.2.2, p. 101. The framed and cosimplicial actions
intertwine on the completed complexes exactly when the two maps agree on
the original h-completed framed complex. The right side uses the original
comparison, followed by the unit into the completed common algebra. -/
theorem frobenius_intertwining_iff_unit {p : Nat.Primes} (F : Frobenius p)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
    let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
    let Cp := normalize (completedCommon p A)
    let extLp := Lp.extend ComplexShape.embeddingUpNat
    let extCp := Cp.extend ComplexShape.embeddingUpNat
    let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
      (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
    let uC : (Qh).obj (cochains.obj A) ⟶ (Qh).obj Cp :=
      (Qh).map (normalizeMap (toCompletedCommon p A))
    ∀ (eP : (Qh).obj Lp ≅ (Qh).obj Cp)
      (ψ : extLp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extLp),
      uL ≫ eP.hom = (framedEquiv P A φ).hom ≫ uC →
      (DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extLp ≫
          Rσ.mapDerivedCategory.map eP.hom =
        eP.hom ≫ DerivedCategory.Q.map (F.cochainMap A) ≫ Rσ.mapDerivedCategoryFactors.inv.app extCp ↔
      uL ≫ DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extLp ≫
          Rσ.mapDerivedCategory.map eP.hom =
        (framedEquiv P A φ).hom ≫ uC ≫ DerivedCategory.Q.map (F.cochainMap A) ≫
          Rσ.mapDerivedCategoryFactors.inv.app extCp) := by
  intro Rσ Lp Cp extLp extCp uL uC eP ψ he
  have inj := (framed_derivedCompletion p P).2 _ (frobenius_target_complete p A) |>.injective
  rw [inj.eq_iff.symm]
  rw [← Category.assoc uL eP.hom, he, Category.assoc]

section AuxiliaryPresentation

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Proposition I.3.5.2.2, p. 101. The comparison specified by the two
completion units. -/
def completedFramedEquiv (p : Nat.Primes) (P : FramedPresentation d k R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :=
  (existsUnique_framedEquiv_completed p P A φ).exists.choose

/-- Paper: Proposition I.3.5.2.2, p. 101. The completed comparison extends the
original framed comparison. -/
theorem completedFramedEquiv_unit (p : Nat.Primes) (P : FramedPresentation d k R)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L)) ≫
        (completedFramedEquiv p P A φ).hom =
      (framedEquiv P A φ).hom ≫ (Qh).map (normalizeMap (toCompletedCommon p A)) :=
  (existsUnique_framedEquiv_completed p P A φ).exists.choose_spec

private theorem transport_unit {C : Type*} [Category* C] {ι : Type*}
    (X Y : ι → C) (u : ∀ i, X i ⟶ Y i) {Z W : C} (v : Z ⟶ W)
    {i j : ι} (h : i = j) (a : X i ⟶ Z) (b : X j ⟶ Z)
    (a' : Y i ⟶ W) (b' : Y j ⟶ W)
    (inj : Function.Injective (fun g : Y i ⟶ W => u i ≫ g))
    (he : a = eqToHom (congrArg X h) ≫ b)
    (ha : u i ≫ a' = a ≫ v) (hb : u j ≫ b' = b ≫ v) :
    a' = eqToHom (congrArg Y h) ≫ b' := by
  subst j
  rw [eqToHom_refl, Category.id_comp] at he ⊢
  exact inj (ha.trans ((congrArg (fun x => x ≫ v) he).trans hb.symm))

/-- Paper: Proposition I.3.5.2.2, p. 101. The completed arrow is independent of
the auxiliary generators used to present a fixed étale frame. -/
theorem completedFramedEquiv_independent (p : Nat.Primes) {l : ℕ}
    (P : FramedPresentation d k R) (P' : FramedPresentation d l R)
    (he : P.toEtaleFrame = P'.toEtaleFrame) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (completedFramedEquiv p P A φ).hom =
      eqToHom (congrArg (fun E : EtaleFrame d R => (Qh).obj
        (((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj E.L))) he) ≫
        (completedFramedEquiv p P' A φ).hom := by
  exact transport_unit
    (fun E : EtaleFrame d R => (Qh).obj ((Hh).obj E.L))
    (fun E : EtaleFrame d R => (Qh).obj
      (((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj E.L)))
    (fun E => (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app
      ((Hh).obj E.L)))
    ((Qh).map (normalizeMap (toCompletedCommon p A))) he
    (framedEquiv P A φ).hom (framedEquiv P' A φ).hom
    (completedFramedEquiv p P A φ).hom (completedFramedEquiv p P' A φ).hom
    ((framed_derivedCompletion p P).2 _ (completedCommon_derivedCompletion p A).1).injective
    (framedEquiv_independent P P' he A φ)
    (completedFramedEquiv_unit p P A φ) (completedFramedEquiv_unit p P' A φ)

end AuxiliaryPresentation

end Masullo.ADII.Scholze
