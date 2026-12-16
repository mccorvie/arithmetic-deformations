module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Transition

/-!
The canonical comparison at adjacent precisions and the transition on
finite ordinary PD sections.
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

private theorem inverse_natural {C : Type*} [Category* C] {X Y U V : C}
    (e : X ≅ Y) (d : U ≅ V) {i : X ⟶ U} {j : Y ⟶ V}
    (h : i ≫ d.hom = e.hom ≫ j) :
    j ≫ d.inv = e.inv ≫ i := by
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance canonicalNaturalFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G) (n : ℕ)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "P" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N

local notation:max "res" k:arg => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (Ideal.Quotient.mk (P ^ (k+1))))
local notation:max "cmp" k:arg => canonicalQuotientIso p f N k
local notation "t" => quotientTransition p γ fibre n
local notation "d" => deRhamTransition p γ ρ f n
local notation:max "act" k:arg => actionCompatible (finiteSite p γ fibre k)

/-- Paper: Complete II.3.8.2.1, p. 208. At the canonical base the finite
crystalline comparison intertwines the transition with linear reduction. -/
theorem canonicalQuotientIso_transition :
    letI := crystallineBaseAlgebra p N
    t ≫ (res n).map (cmp n).hom =
      (res (n+1)).map (cmp (n+1)).hom ≫ d (act (n+1)) (act n) := by
  let := crystallineBaseAlgebra p N
  exact quotient_natural p γ ρ f n

/-- Compatibility in the direction from the canonical lifting to the
finite crystalline tower. -/
theorem canonicalQuotientIso_inv_transition :
    letI := crystallineBaseAlgebra p N
    d (act (n+1)) (act n) ≫ (res n).map (cmp n).inv =
      (res (n+1)).map (cmp (n+1)).inv ≫ t := by
  let := crystallineBaseAlgebra p N
  exact inverse_natural ((res (n+1)).mapIso (cmp (n+1))) ((res n).mapIso (cmp n))
    (canonicalQuotientIso_transition p f N n)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
