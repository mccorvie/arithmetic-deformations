module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartBaseStep

/-! Naturality and compatibility of the two scalar restrictions at all bounded below complexes. -/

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
variable {X' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
  {Y' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} B)}

/-- Transported chart transitions are natural in compatible diagram maps. -/
theorem chartBaseStep_natural (h : b.comp q = r.comp a)
    (f : X ⟶ (wc r).obj Y) (g : X' ⟶ (wc r).obj Y')
    (i : X ⟶ X') (j : Y ⟶ Y') (e : f ≫ (wc r).map j = i ≫ g) :
    chartBaseStep q a b r m h f ≫ (res m').map ((res b).map (chartLimitMap j)) =
      (res m).map ((res a).map (chartLimitMap i)) ≫ chartBaseStep q a b r m h g := by
  let k : chartPlus Y ⟶ chartPlus Y' := Plus.ι.preimage (chartLimitMap j)
  have hk : Plus.ι.map k = chartLimitMap j := Plus.ι.map_preimage _
  have hn := (overBaseIso m a m' b r (scalar_base_comm q a b r m h)).hom.naturality k
  change (res m).map ((res a).map ((res r).map (Plus.ι.map k))) ≫ _ =
    _ ≫ (res m').map ((res b).map (Plus.ι.map k)) at hn
  rw [hk] at hn
  erw [chartBaseStep, chartBaseStep, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, chartLimitStep_square r f g i j e, (res a).map_comp, (res m).map_comp,
    Category.assoc]
  rfl

private theorem compareAfterReplacement {E : Type*} [Category* E]
    {I J K L I' J' K' L' : E}
    {s : I ⟶ J} {t : K ⟶ L} {u : I ⟶ K} {v : J ⟶ L}
    {s' : I' ⟶ J'} {t' : K' ⟶ L'} {u' : I' ⟶ K'} {v' : J' ⟶ L'}
    {x : I ⟶ I'} {y : J ⟶ J'} {z : K ⟶ K'} {w : L ⟶ L'} [Mono w]
    (hs : s ≫ y = x ≫ s') (ht : t ≫ w = z ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ w = y ≫ v') (h : s' ≫ v' = u' ≫ t') :
    s ≫ v = u ≫ t := by
  rw [← cancel_mono w, Category.assoc, hv, ← Category.assoc, hs, Category.assoc,
    h, Category.assoc, ht, ← Category.assoc u, hu, Category.assoc]

/-- Simultaneous restriction of scalars commutes with taking the semilinear
map of derived chart limits, without a flatness hypothesis. -/
theorem chartBaseStep_square (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y) :
    chartOverBase m q (chartLimitStep q (diagramScalarsMap q a b r h f)) ≫
        (res m').map (chartLimitScalars b Y).hom =
      (res m).map (chartLimitScalars a X).hom ≫ chartBaseStep q a b r m h f := by
  obtain ⟨I, j, hj, hI⟩ := exists_chartReplacement Y
  let i := f ≫ (wc r).map j
  let g := 𝟙 ((wc r).obj I)
  have e : f ≫ (wc r).map j = i ≫ g := (Category.comp_id _).symm
  have hs := chartOverBase_square m q _ _ _ _
    (chartLimitStep_square q _ _ _ _ (diagramScalarsMap_naturality q a b r h f g i j e))
  have ht := chartBaseStep_natural q a b r m h f g i j e
  have hu := congrArg (res m).map (chartLimitScalars_natural a i).symm
  have hv := congrArg (res m').map (chartLimitScalars_natural b j).symm
  rw [Functor.map_comp, Functor.map_comp] at hu hv
  have := chartUnit_restrict r I
  exact compareAfterReplacement hs ht hu hv (chartBaseStep_of_unit q a b r m h g)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
