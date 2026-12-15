module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Ambient
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Scalars
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLiftSite

/-!
ADIV v1 §5.3, pp. 30–31 and Complete II.3.8.2, pp. 207–208.
Linear smooth lifting comparison at finite precision. The ambient object
is constructed from the module-valued resolution on the crystalline site.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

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

section SmoothLifting

variable {U : GlobalCrystallineSituation.{u}} (L : Situation07MW U)
local notation "O" => SheafOfModules.unit (structureSheaf U)
local notation "B" => Situation07MW.crystallineThickening L

/-- In the smooth lifting situation the linear map is an isomorphism.
We detect this only after identifying its underlying arrow by 07LP. -/
theorem comparison_isIso : IsIso (comparison B) := by
  apply reflectIso
  have : IsIso ((ab Γ(U.S.scheme, ⊤)).mapDerivedCategoryPlus.map (comparison B) ≫
      (targetForget B).hom) := by
    rw [comparison_forget]
    have := L.isIso_crystallineToAmbientDeRham
      (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf U))
    infer_instance
  exact IsIso.of_isIso_comp_right _ (targetForget B).hom

/-- Stacks 07MW over the ring of the base, for the structure crystal. -/
@[expose] def smoothIso :
    moduleULiftDerivedGlobalSections U O ≅ ambientSections B :=
  @asIso _ _ _ _ (comparison B) (comparison_isIso L)

/-- The bottom arrow in the comparison square is the smooth-lifting
comparison used for the original abelian calculation. -/
theorem smoothIso_forget :
    (ab Γ(U.S.scheme, ⊤)).mapDerivedCategoryPlus.map (smoothIso L).hom ≫
        (targetForget B).hom =
      (inputForget U).hom ≫ (structureIso L).hom :=
  comparison_forget B

end SmoothLifting

section Finite

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance linearLiftFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "T" => finiteSite p γ fibre n
local notation "L" => smoothLifting p γ ρ f n
local notation "B" => Situation07MW.crystallineThickening L
local notation "Qₙ" => D ⧸ P ^ (n+1)
local notation "r" => CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of Qₙ)))
local notation "W" => Functor.mapDerivedCategory (ab Qₙ)

/-- The de Rham object over the quotient ring. We derive sections of the
ambient linear complex on the smooth lift, and transport scalars along Γ-Spec. -/
@[expose] def quotientDeRham : DerivedCategory (ModuleCat.{u+1} Qₙ) :=
  (ModuleCat.restrictScalars r).mapDerivedCategory.obj (Plus.ι.obj (ambientSections B))

/-- Paper: Complete §II.3.8.2 and §6.1, p. 33. The linear comparison for
the finite crystalline term of the ordinary fibre, at precision n+1. -/
@[expose] def quotientIso : quotientLevel p γ fibre n ≅ quotientDeRham p γ ρ f n :=
  (ModuleCat.restrictScalars r).mapDerivedCategory.mapIso
    (Plus.ι.mapIso (smoothIso L))

/-- Forget on the source via the action on compatible families. -/
def quotientInputForget :
    (W).obj (quotientLevel p γ fibre n) ≅
      Plus.ι.obj ((derivedGlobalSections T).obj
        (abelianSheaf (SheafOfModules.unit (structureSheaf T)))) :=
  (forgetScalars r).app _ ≪≫ Plus.ι.mapIso (inputForget T)

/-- Forget on the target via restriction of the de Rham resolution and 07IZ. -/
def quotientTargetForget :
    (W).obj (quotientDeRham p γ ρ f n) ≅ Plus.ι.obj (structureDeRham L) :=
  (forgetScalars r).app _ ≪≫ Plus.ι.mapIso (targetForget B)

/-- The underlying comparison agrees with the 07LP arrow used in 07MW. -/
theorem quotientIso_forget :
    (W).map (quotientIso p γ ρ f n).hom ≫ (quotientTargetForget p γ ρ f n).hom =
      (quotientInputForget p γ ρ f n).hom ≫ Plus.ι.map (structureIso L).hom :=
  transport r (smoothIso L).hom (structureIso L).hom (inputForget T)
    (targetForget B) (smoothIso_forget L)

/-- Restricting along the quotient map gives the term in the Milnor triangle. -/
def levelIsoDeRham :
    level p γ fibre n ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (P ^ (n+1)))).mapDerivedCategory.obj
        (quotientDeRham p γ ρ f n) :=
  levelIso p γ fibre n ≪≫
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (P ^ (n+1)))).mapDerivedCategory.mapIso
      (quotientIso p γ ρ f n)

end Finite

section Canonical

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance canonicalLinearFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G) (n : ℕ)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "P" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N

/-- Paper: Complete §II.3.8.2 and §6.1, p. 33. The finite comparison for
the canonical base S = B/IB, with its action by S/pⁿ⁺¹. -/
@[expose] def canonicalQuotientIso :
    letI := crystallineBaseAlgebra p N
    quotientLevel p γ fibre n ≅ quotientDeRham p γ ρ f n :=
  letI := crystallineBaseAlgebra p N
  quotientIso p γ ρ f n

/-- On forgetting scalars the bottom comparison on the canonical lifting is
the actual crystalline-to-ambient de Rham map. -/
theorem canonicalQuotientIso_forget :
    letI := crystallineBaseAlgebra p N
    (forget₂ (ModuleCat.{u+1} (S ⧸ P ^ (n+1))) AddCommGrpCat).mapDerivedCategory.map
        (canonicalQuotientIso p f N n).hom ≫ (quotientTargetForget p γ ρ f n).hom =
      (quotientInputForget p γ ρ f n).hom ≫
        Plus.ι.map (structureIso (canonicalLifting p f N n)).hom :=
  letI := crystallineBaseAlgebra p N
  quotientIso_forget p γ ρ f n

end Canonical

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
