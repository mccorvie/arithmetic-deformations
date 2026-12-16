module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartBaseNaturality

/-! Postcomposition of the scalar square with a comparison on derived sections. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory Linear.Transition
attribute [local instance] HasDerivedCategory.standard openLimits chartEnough chartAdd chartConst
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u
variable {C : Type u} [SmallCategory C] {R S A B D : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing D]
  (q : R →+* S) (a : R →+* A) (b : S →+* B) (r : A →+* B) (m : D →+* R)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "res" f:arg => Functor.mapDerivedCategory (rs f)
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "rc" f:arg => mc (rs f)
local notation:max "fac" f:arg => Functor.mapDerivedCategoryFactors (rs f)
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (rs f)
local notation:max "wc" f:arg => Functor.mapCochainComplexPlus (W f)
local notation "Q₀" => HomotopyCategory.Plus.quotient _

variable {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
  {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} B)}
local notation "m'" => RingHom.comp q m
local notation "p" => RingHom.comp a m
local notation "p'" => RingHom.comp b m'
variable {U : Plus (ModuleCat.{u+1} A)} {V : Plus (ModuleCat.{u+1} B)}

/-- Descent to another complex respects the scalar restriction square. -/
theorem chartBaseStep_post (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y)
    (t : U ⟶ (rs r).mapDerivedCategoryPlus.obj V)
    (i : chartLimit X ⟶ Plus.ι.obj U) (j : chartLimit Y ⟶ Plus.ι.obj V)
    (e : chartLimitStep r f ≫ (res r).map j = i ≫ Plus.ι.map t) :
    chartOverBase m q (chartLimitStep q (diagramScalarsMap q a b r h f)) ≫
        (res m').map ((chartLimitScalars b Y).hom ≫ (res b).map j) =
      (res m).map ((chartLimitScalars a X).hom ≫ (res a).map i) ≫
        overBaseMap m a m' b r (scalar_base_comm q a b r m h) t := by
  let k : chartPlus Y ⟶ V := Plus.ι.preimage j
  have hk : Plus.ι.map k = j := Plus.ι.map_preimage _
  have hn := (overBaseIso m a m' b r (scalar_base_comm q a b r m h)).hom.naturality k
  change (res m).map ((res a).map ((res r).map (Plus.ι.map k))) ≫ _ =
    _ ≫ (res m').map ((res b).map (Plus.ι.map k)) at hn
  rw [hk] at hn
  have hg : chartBaseStep q a b r m h f ≫ (res m').map ((res b).map j) =
      (res m).map ((res a).map i) ≫ overBaseMap m a m' b r (scalar_base_comm q a b r m h) t := by
    erw [chartBaseStep, overBaseMap, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, e, (res a).map_comp, (res m).map_comp, Category.assoc]
    rfl
  erw [(res m').map_comp, ← Category.assoc, chartBaseStep_square, Category.assoc, hg,
    (res m).map_comp (chartLimitScalars a X).hom ((res a).map i), Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
