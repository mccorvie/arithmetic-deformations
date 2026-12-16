module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Associate

/-! Complete II.3.8.3.1. Multiplicativity of the Hodge–Tate comparison after sheafification. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex Opposite
open scoped TensorProduct

universe u v w

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {N : Normalization G} {p : Nat.Primes}
    {S : Type v} [Category.{w} S] (R : Sᵒᵖ ⥤ CommAlgCat.{u} (A ⧸ G.I))
    (M : ∀ U, Presentation N p (R.obj U))

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "W" X:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[X]^n (KaehlerDifferential A₀ X)))

open Limits

private theorem comp_apply (n : ℕ) {U V : Sᵒᵖ} (i : U ⟶ V)
    (x : (twistedForms p R n).obj U) :
    (comparisonIso R M n).hom.app V ((twistedForms p R n).map i x) =
      (classPresheaf R M n).map i ((comparisonIso R M n).hom.app U x) :=
  ConcreteCategory.congr_hom ((comparisonIso R M n).hom.naturality i) x

include M in
private theorem wedge_natural (i j : ℕ) {U V : Sᵒᵖ} (a : U ⟶ V)
    (x : (twistedForms p R i).obj U) (y : (twistedForms p R j).obj U) :
    (twistedForms p R (i+j)).map a (wedgeAt N p R U i j x y) =
      wedgeAt N p R V i j ((twistedForms p R i).map a x) ((twistedForms p R j).map a y) := by
  apply ((comparisonIso R M (i+j)).app V).toLinearEquiv.injective
  change (comparisonIso R M (i+j)).hom.app V _ = (comparisonIso R M (i+j)).hom.app V _
  rw [comp_apply, comparisonIso_mul, comparisonIso_mul, comp_apply, comp_apply]
  exact (M U).map_product (M V) (R.map a).hom i j _ _

local notation "forms" n:arg => twistedForms p R n ⋙ forget _
local notation "coh" n:arg => classPresheaf R M n ⋙ forget _

/-- Wedge on the underlying presheaves of twisted forms. -/
public def wedgePair (i j : ℕ) : (forms i) ⨯ (forms j) ⟶ (forms (i+j)) :=
  pairing (fun U x y => wedgeAt N p R U i j x y)
    (fun a x y => wedge_natural R M i j a x y)

/-- Cup on the underlying presheaves of Cartier cohomology. -/
public def cupPair (i j : ℕ) : (coh i) ⨯ (coh j) ⟶ (coh (i+j)) :=
  pairing (fun U x y => (M U).product i j x y)
    (fun {U V} a x y => (M U).map_product (M V) (R.map a).hom i j x y)

/-- Comparison of presheaves of sets underlying the module isomorphisms. -/
@[expose] public def comparisonSets (n : ℕ) : (forms n) ≅ (coh n) :=
  Functor.isoWhiskerRight (comparisonIso R M n) (forget _)

public theorem comparisonSets_mul (i j : ℕ) :
    wedgePair R M i j ≫ (comparisonSets R M (i+j)).hom =
      prod.map (comparisonSets R M i).hom (comparisonSets R M j).hom ≫ cupPair R M i j := by
  apply NatTrans.ext
  funext U
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  let a := (comparisonSets R M i).hom
  let b := (comparisonSets R M j).hom
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (prod.map_fst a b) U) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (prod.map_snd a b) U) z
  exact (comparisonIso_mul R M U i j ((prod.fst : (forms i) ⨯ (forms j) ⟶ _).app U z)
    ((prod.snd : (forms i) ⨯ (forms j) ⟶ _).app U z)).trans
      (congrArg₂ (fun x y => (M U).product i j x y) h₁.symm h₂.symm)

variable (D : GrothendieckTopology S)

/-- Associated sheaves of modules for any chart topology. -/
public def comparisonModules [HasWeakSheafify D (ModuleCat.{u} C)] (j : ℕ) :
    (presheafToSheaf D _).obj (twistedForms p R j) ≅
    (presheafToSheaf D _).obj (classPresheaf R M j) :=
  (presheafToSheaf D _).mapIso (comparisonIso R M j)

variable [HasSheafify D (Type u)]

/-- The associated comparison of sheaves of sets. -/
public def comparisonSheaves (j : ℕ) :
    (presheafToSheaf D _).obj (forms j) ≅ (presheafToSheaf D _).obj (coh j) :=
  (presheafToSheaf D _).mapIso (comparisonSets R M j)

/-- The associated comparison preserves multiplication of sheaves. -/
public theorem comparisonSheaves_mul (i j : ℕ) :
    associatePair D (wedgePair R M i j) ≫ (comparisonSheaves R M D (i+j)).hom =
      prod.map (comparisonSheaves R M D i).hom (comparisonSheaves R M D j).hom ≫
        associatePair D (cupPair R M i j) :=
  associatePair_natural D _ _ _ _ _ (comparisonSets_mul R M i j)

end Masullo.ADIV.PrimeComparison.HodgeTateCup
