module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartOrdinary
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartReplacement

/-! Comparing successive scalar restrictions on the chart diagrams and on the derived limit. -/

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

/-- Keep the bound on the derived chart complex for use in scalar restriction. -/
@[expose] def chartPlus (X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)) :
    Plus (ModuleCat.{u+1} A) :=
  (lim (J := C) (C := ModuleCat.{u+1} A)).rightDerivedFunctorPlus.obj
    (Plus.Qh.obj ((Q₀).obj X))

variable {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
  {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} B)}
local notation "m'" => RingHom.comp q m
local notation "p" => RingHom.comp a m
local notation "p'" => RingHom.comp b m'

/-- The two-stage restriction on the side of the linear ambient model. -/
@[expose] def chartBaseStep (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y) :
    (res m).obj ((res a).obj (chartLimit X)) ⟶
      (res m').obj ((res b).obj (chartLimit Y)) :=
  (res m).map ((res a).map (chartLimitStep r f)) ≫
    (overBaseIso m a m' b r (scalar_base_comm q a b r m h)).hom.app (chartPlus Y)

/-- The unit computation for the chart transition transported over the common base. -/
theorem chartBaseStep_unit (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y) :
    Q.map ((rc p).map (familyStep r f) ≫
          (NatIso.mapHomologicalComplex
            (ModuleCat.restrictScalarsComp' p r p' (scalar_base_comm q a b r m h))
              (.up ℤ)).inv.app ((mc lim).obj Y.obj)) ≫
        (fac p').inv.app ((mc lim).obj Y.obj) ≫ (res p').map (chartUnit Y) ≫
          (scalarRestrictionIso m' b p' rfl).hom.app (chartLimit Y) =
      ((fac p).inv.app ((mc lim).obj X.obj) ≫ (res p).map (chartUnit X) ≫
        (scalarRestrictionIso m a p rfl).hom.app (chartLimit X)) ≫ chartBaseStep q a b r m h f := by
  let i : chartPlus X ⟶ (rs r).mapDerivedCategoryPlus.obj (chartPlus Y) :=
    Plus.ι.preimage (chartLimitStep r f)
  have hi : Plus.ι.map i = chartLimitStep r f := Plus.ι.map_preimage _
  have e := overBase_resolution m a m' b r p p' rfl rfl (scalar_base_comm q a b r m h)
    (scalar_base_comm q a b r m h) (familyStep r f) (chartUnit X) (chartUnit Y) i
    (by erw [hi]; exact chartUnit_step r f)
  have k : overBaseMap m a m' b r (scalar_base_comm q a b r m h) i =
      chartBaseStep q a b r m h f := by
    unfold overBaseMap overBase chartBaseStep
    erw [Functor.comp_map, Functor.comp_map, hi]
    rfl
  erw [k] at e
  exact e


private theorem compareViaUnits {E : Type*} [Category* E] {U U' V V' Z Z' Y₀ Y₁ : E}
    {k : U ⟶ V} {k' : U' ⟶ V'} {l : Z ⟶ Y₀} {l' : Z' ⟶ Y₁}
    {s : V ⟶ Y₀} {s' : V' ⟶ Y₁} {a₀ : U ⟶ U'} {b₀ : U' ⟶ Z'}
    {c₀ : U ⟶ Z} {d₀ : Z ⟶ Z'} {f : V ⟶ V'} {g : Y₀ ⟶ Y₁}
    [Epi k] (h₁ : k ≫ f = a₀ ≫ k') (h₂ : k' ≫ s' = b₀ ≫ l')
    (h₃ : k ≫ s = c₀ ≫ l) (h₄ : d₀ ≫ l' = l ≫ g) (h₅ : a₀ ≫ b₀ = c₀ ≫ d₀) :
    f ≫ s' = s ≫ g := by
  rw [← cancel_epi k, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₅,
    Category.assoc, h₄, ← Category.assoc, ← h₃, Category.assoc]

/-- Transport of semilinear maps when the higher diagram is acyclic. -/
theorem chartBaseStep_of_unit (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y)
    [IsIso (chartUnit X)] :
    chartOverBase m q (chartLimitStep q (diagramScalarsMap q a b r h f)) ≫
        (res m').map (chartLimitScalars b Y).hom =
      (res m).map (chartLimitScalars a X).hom ≫ chartBaseStep q a b r m h f := by
  have := chartUnit_restrict a X
  have h₁ := chartUnit_overBase m q (diagramScalarsMap q a b r h f)
  have h₂ := chartUnit_split m' b Y
  have h₃ := chartUnit_split m a X
  have h₄ := chartBaseStep_unit q a b r m h f
  have h₅ := congrArg Q.map (familyStep_square q a b r m h f)
  erw [Q.map_comp, Q.map_comp] at h₅
  erw [← Category.assoc] at h₁ h₂ h₃
  exact compareViaUnits h₁ h₂ h₃ h₄ h₅
end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
