module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Injective

/-!
A test for the remaining coefficient square on the actual restricted
injective resolution. It allows any representative acting by the stated
formula on compatible families.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

private theorem resolution_iff {C : Type*} [Category* C] {X Y U V W Z E F : C}
    (i : X ≅ U) (j : Y ≅ V) (k : X ≅ W) (l : Y ≅ Z)
    (s : U ⟶ E) (t : V ⟶ F) (m : W ⟶ Z) (n : E ⟶ F) :
    (i.inv ≫ (k.hom ≫ m ≫ l.inv) ≫ j.hom) ≫ t = s ≫ n ↔
      m ≫ (l.inv ≫ j.hom) ≫ t = ((k.inv ≫ i.hom) ≫ s) ≫ n := by
  rw [← cancel_epi (k.inv ≫ i.hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance familyStepFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n

local notation:max "q" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "src" k:arg => Functor.obj
  (Functor.mapDerivedCategory (ModuleCat.restrictScalars (q k))) (quotientLevel p γ fibre k)
local notation "I" => resolution p γ fibre
local notation "H" => restrictions p γ fibre (CochainComplex.InjectiveResolution.cocomplex I)
  (CochainComplex.InjectiveResolution.injective I)
local notation:max "K" k:arg => Functor.obj (Functor.mapHomologicalComplex
  (levelSections p γ fibre k) (ComplexShape.up ℤ)) (CochainComplex.InjectiveResolution.cocomplex I)
/-- A representative on the restricted resolution is determined by
evaluation on sections, before applying the localization functor. -/
theorem step_ext (m : K (n+1) ⟶ K n)
    (hm : ∀ (i : ℤ) (s : ((restrict p γ fibre (n+1)).obj ((I).cocomplex.X i)).sections)
      (V : CrystallineThickening (T n)),
      ((m.f i).hom s).val (op V) =
        ((I).cocomplex.X i).val.presheaf.map (stepComparison p γ fibre n V).op
          (s.val (op ((stepInclusion p γ fibre n).obj V)))) :
    m = (H).step n := by
  refine HomologicalComplex.Hom.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (funext fun V => ?_)))
  exact (hm i s V.unop).trans
    (step_evaluate p γ fibre (I).cocomplex (I).injective n i s V.unop).symm

/-- Identify the localized resolution with the restricted quotient level. -/
@[expose] def resolvedLevel : DerivedCategory.Q.obj (K n) ≅ src n :=
  (finiteIso p γ fibre n).symm ≪≫ levelIso p γ fibre n

/-- Test any proposed coefficient square on the restricted resolution.
Take the two maps to be the images of sourceIso. The chain map in
the test is characterized by step_ext. -/
theorem quotientTransition_iff_resolution
    {E F : DerivedCategory (ModuleCat.{u+1} D)} (s : src (n+1) ⟶ E) (t : src n ⟶ F) (a : E ⟶ F) :
    quotientTransition p γ fibre n ≫ t = s ≫ a ↔
      DerivedCategory.Q.map ((H).step n) ≫ (resolvedLevel p γ ρ f n).hom ≫ t =
        ((resolvedLevel p γ ρ f (n+1)).hom ≫ s) ≫ a :=
  resolution_iff (levelIso p γ fibre (n+1)) (levelIso p γ fibre n)
    (finiteIso p γ fibre (n+1)) (finiteIso p γ fibre n)
    s t (DerivedCategory.Q.map ((H).step n)) a

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
