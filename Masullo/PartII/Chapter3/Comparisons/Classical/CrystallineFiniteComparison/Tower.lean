module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Transition

/-! The inverse system of the canonical de Rham lifts computes crystalline sections. -/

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

private theorem natural {C : Type*} [Category* C] {X Y U V E F : C}
    (a : X ≅ Y) (b : U ≅ V) (c : Y ≅ E) (d : V ≅ F)
    (i : X ⟶ U) (j : E ⟶ F)
    (h : (a.inv ≫ i ≫ b.hom) ≫ d.hom = c.hom ≫ j) :
    i ≫ (b ≪≫ d).hom = (a ≪≫ c).hom ≫ j := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← h, Category.assoc, a.hom_inv_id_assoc, Category.assoc]

private def naturalSequence {C : Type*} [Category* C] {X Y : ℕ → C}
    (f : ∀ n, X (n+1) ⟶ X n) (g : ∀ n, Y (n+1) ⟶ Y n)
    (e : ∀ n, X n ≅ Y n) (he : ∀ n, f n ≫ (e n).hom = (e (n+1)).hom ≫ g n) :
    Functor.ofOpSequence f ≅ Functor.ofOpSequence g := by
  let a : Functor.ofOpSequence f ⟶ Functor.ofOpSequence g :=
    NatTrans.ofOpSequence (fun n => (e n).hom) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact he n)
  exact NatIso.ofComponents (fun n => e n.unop) (fun k => a.naturality k)

open CategoryTheory.Pretriangulated
attribute [local instance] products HasExt.standard
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance sequenceNaturalFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

local notation:max "Z" k:arg => Functor.obj (res k) (quotientDeRham p γ ρ f k)
local notation:max "step" k:arg => deRhamTransition p γ ρ f k (act (k+1)) (act k)

/-- The de Rham complexes of the lifts form an inverse system under reduction. -/
@[expose] def deRhamTower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  letI := crystallineBaseAlgebra p N
  Functor.ofOpSequence (X := fun k => Z k) (fun k => step k)

/-- Paper: Complete II.3.8.2.1, p. 208. The linear comparisons on the smooth
lifts identify the two inverse systems, including all transition maps. -/
def canonicalTowerIso :
    letI := crystallineBaseAlgebra p N
    tower p γ fibre ≅ deRhamTower p f N := by
  let := crystallineBaseAlgebra p N
  exact naturalSequence (X := level p γ fibre) (Y := fun k => Z k)
    (transition p γ fibre) (fun k => step k)
    (fun k => levelIso p γ fibre k ≪≫ (res k).mapIso (cmp k))
    (fun k => natural _ _ _ _ _ _ (canonicalQuotientIso_transition p f N k))

/-- The actual components of the comparison of inverse systems. -/
theorem canonicalTowerIso_app :
    letI := crystallineBaseAlgebra p N
    (canonicalTowerIso p f N).hom.app (op n) =
      (levelIso p γ fibre n).hom ≫ (res n).map (cmp n).hom := by
  let := crystallineBaseAlgebra p N
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. Crystalline sections on the special
fibre are a derived inverse limit of these de Rham complexes. -/
theorem crystallineSections_deRhamTower :
    letI := crystallineBaseAlgebra p N
    IsDerivedLimit (deRhamTower p f N) (crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  let := crystallineBaseAlgebra p N
  obtain ⟨δ, hδ⟩ := milnor_of_towerIso (transition p γ fibre) (leg p γ fibre)
    (canonicalTowerIso p f N) (milnor p γ fibre)
  exact ⟨_, δ, hδ⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
