module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Level
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Transport

/-!
Pass a square on the linear resolutions to a square on the quotient levels.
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

private theorem quotient_cancel {C : Type*} [Category* C] {A B U V E F W X Y Z : C}
    (a : A ⟶ B) (k : U ≅ A) (l : V ≅ B) (x : U ≅ E) (y : V ≅ F) (u : E ⟶ W) (v : F ⟶ X)
    (d : W ⟶ Y) (e : X ≅ Z) (i : W ⟶ X) (j : Y ⟶ Z)
    (hi : i ≫ e.hom = d ≫ j)
    (h : a ≫ l.inv ≫ y.hom ≫ v ≫ e.hom = (k.inv ≫ x.hom ≫ u ≫ d) ≫ j) :
    (x.inv ≫ (k.hom ≫ a ≫ l.inv) ≫ y.hom) ≫ v = u ≫ i := by
  apply (cancel_mono e.hom).mp
  apply (cancel_epi (k.inv ≫ x.hom)).mp
  simp only [Category.assoc, hi, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] at h ⊢
  exact h

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance adjacentFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))) (n : ℕ)

local notation:max "T" n:arg => finiteSite p γ g n
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))
local notation:max "J" k:arg => restrictedResolution p γ g k
local notation:max "U" k:arg => baseModuleGlobalSections (T k)
local notation:max "F" k:arg => Functor.rightDerivedFunctorPlus (crystallineΓ (T k))
local notation:max "src" k:arg => sourceIso (T k) (O k)
local notation:max "d" k:arg => Functor.mapIso (F k) (singleResolved (T k) (O k) (J k))
local notation:max "w" k:arg => familiesUnit (T k) (O k) (J k)
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation:max "K" k:arg => Functor.obj (on (U k))
  (CochainComplex.InjectiveResolution.cocomplex (J k))
local notation:max "s" k:arg => finiteScalars p γ g k
local notation:max "rs" c:arg => ModuleCat.restrictScalars c
local notation "l" => DerivedCategory.Q

/-- The linear coefficient sections computed on the restricted resolution. -/
@[expose] def resolvedSections : DerivedCategory.Plus (ModuleCat.{u+1} Γ((T n).S.scheme, ⊤)) :=
  (F n).obj (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj
    ((coefficients (T n)).mapCochainComplexPlus.obj
      ⟨(J n).cocomplex, (J n).boundedBelow⟩)))

local notation:max "Z" k:arg => resolvedSections p γ g k

/-- Identification with derived sections of the coefficient resolution over D. -/
@[expose] def resolvedComparison :
    (l).obj ((on (rs (s n))).obj (K n)) ≅ (stage n).obj (Z n) :=
  (finiteIso p γ g n).symm ≪≫ levelIso p γ g n ≪≫
    (stage n).mapIso (src n) ≪≫ (stage n).mapIso (d n)

/-- Scalar descent of a square on the actual resolutions of the lifted units. -/
theorem resolvedComparison_natural
    (r : Γ((T (n+1)).S.scheme, ⊤) →+* Γ((T n).S.scheme, ⊤))
    (η : (spec n).comp (red n) = r.comp ((spec (n+1)).comp (red (n+1))))
    (he : (s n) = (r).comp (s (n+1)))
    (m : K (n+1) ⟶ (on (rs r)).obj (K n))
    (i : Z (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (Z n))
    (eq : w (n+1) ≫ Plus.ι.map i =
      (l).map m ≫ (rs r).mapDerivedCategoryFactors.inv.app (K n) ≫
        (rs r).mapDerivedCategory.map (w n)) :
    (l).map ((on (rs (s (n+1)))).map m ≫
        (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' (s (n+1)) r (s n) he)
          (ComplexShape.up ℤ)).inv.app (K n)) ≫
      (resolvedComparison p γ g n).hom =
        (resolvedComparison p γ g (n+1)).hom ≫
          overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η i := by
  have t := overBase_resolution (red (n+1)) (spec (n+1)) (red n) (spec n) r (s (n+1)) (s n)
    (finiteScalars_eq p γ g (n+1)) (finiteScalars_eq p γ g n) he η
    m (w (n+1)) (w n) i eq
  erw [← resolvedSource p γ g n, ← resolvedSource p γ g (n+1)] at t
  exact t

local notation:max "ss" k:arg => Functor.obj (F k) (Functor.obj Plus.Qh (Functor.obj (HomotopyCategory.Plus.quotient _) (single (O k))))
local notation "I" => resolution p γ g
local notation "H" => restrictions p γ g (CochainComplex.InjectiveResolution.cocomplex I)
  (CochainComplex.InjectiveResolution.injective I)

/-- Naturality of the source comparison from the square of compatible
families and a commuting square on the lifted units. -/
theorem quotientTransition_resolved
    (r : Γ((T (n+1)).S.scheme, ⊤) →+* Γ((T n).S.scheme, ⊤))
    (η : (spec n).comp (red n) = r.comp ((spec (n+1)).comp (red (n+1))))
    (he : (s n) = (r).comp (s (n+1)))
    (m : K (n+1) ⟶ (on (rs r)).obj (K n))
    (hm : (on (rs (s (n+1)))).map m ≫
        (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' (s (n+1)) r (s n) he)
          (ComplexShape.up ℤ)).inv.app (K n) = (H).step n)
    (i : Z (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (Z n))
    (φ : ss (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (ss n))
    (hi : φ ≫ (rs r).mapDerivedCategoryPlus.map (d n).hom = (d (n+1)).hom ≫ i)
    (eq : w (n+1) ≫ Plus.ι.map i =
      (l).map m ≫ (rs r).mapDerivedCategoryFactors.inv.app (K n) ≫
        (rs r).mapDerivedCategory.map (w n)) :
    quotientTransition p γ g n ≫ (stage n).map (src n).hom =
      (stage (n+1)).map (src (n+1)).hom ≫
        overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η φ := by
  have h := resolvedComparison_natural p γ g n r η he m i eq
  rw [hm] at h
  have ht := overBaseMap_comp (red (n+1)) (spec (n+1)) (red n) (spec n) r η φ (d n).hom
  erw [hi, overBaseMap, Functor.map_comp, Category.assoc] at ht
  exact quotient_cancel ((l).map ((H).step n)) (finiteIso p γ g (n+1)) (finiteIso p γ g n)
    (levelIso p γ g (n+1)) (levelIso p γ g n)
    ((stage (n+1)).map (src (n+1)).hom) ((stage n).map (src n).hom)
    ((stage (n+1)).map (d (n+1)).hom) ((stage n).mapIso (d n))
    _ (overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η i) ht.symm h

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
