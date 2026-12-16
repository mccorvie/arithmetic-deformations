module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartCommon
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.DiagramScalars
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! The map on ordinary compatible families commutes with the scalar identifications. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {C : Type u} [SmallCategory C] {R S A B D : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing D]
  (q : R →+* S)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "rc" f:arg => mc (rs f)
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (rs f)
local notation:max "wc" f:arg => Functor.mapCochainComplexPlus (W f)

/-- Evaluate ordinary restriction of scalars on one projection of a compatible family. -/
theorem chartLimitRestriction_π (Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S))
    (n : ℤ) (x : (limit (((wc q).obj Y).obj.X n) : ModuleCat.{u+1} R)) (c : C) :
    limit.π (Y.obj.X n) c ((chartLimitRestriction q Y).f n x) =
      limit.π (((wc q).obj Y).obj.X n) c x := by
  have : (ModuleCat.restrictScalars.{u+1} q).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint
  exact ConcreteCategory.congr_hom
    (preservesLimitIso_inv_π (ModuleCat.restrictScalars q) (Y.obj.X n) c) x

/-- Evaluate a semilinear map on the projections of a compatible family. -/
theorem familyStep_π {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)}
    {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)} (a : X ⟶ (wc q).obj Y)
    (n : ℤ) (x : (limit (X.obj.X n) : ModuleCat.{u+1} R)) (c : C) :
    limit.π (Y.obj.X n) c ((familyStep q a).f n x) =
      (a.hom.f n).app c (limit.π (X.obj.X n) c x) := by
  exact (chartLimitRestriction_π q Y n (lim.map (a.hom.f n) x) c).trans
    (ConcreteCategory.congr_hom (limMap_π (a.hom.f n) c) x)

variable (a : R →+* A) (b : S →+* B) (r : A →+* B)
  {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
  {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} B)}

/-- Both routes induce the same map to every chart. -/
theorem diagramScalars_family (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y)
    (n : ℤ) (x : (limit (((wc a).obj X).obj.X n) : ModuleCat.{u+1} R)) :
    (chartLimitRestriction b Y).f n ((familyStep q (diagramScalarsMap q a b r h f)).f n x) =
      (familyStep r f).f n ((chartLimitRestriction a X).f n x) := by
  apply Concrete.limit_ext (Y.obj.X n)
  intro c
  erw [chartLimitRestriction_π, familyStep_π, diagramScalarsMap_apply,
    familyStep_π, chartLimitRestriction_π]


variable (m : D →+* R)

theorem scalar_base_comm (h : b.comp q = r.comp a) :
    b.comp (q.comp m) = r.comp (a.comp m) := by
  rw [← RingHom.comp_assoc, h, RingHom.comp_assoc]

/-- The ordinary restriction maps as a square over the original base. -/
theorem familyStep_square (h : b.comp q = r.comp a) (f : X ⟶ (wc r).obj Y) :
    (rc m).map (familyStep q (diagramScalarsMap q a b r h f)) ≫
        (rc (q.comp m)).map (chartLimitRestriction b Y) =
      (rc m).map (chartLimitRestriction a X) ≫
        (rc (a.comp m)).map (familyStep r f) ≫
          (NatIso.mapHomologicalComplex
            (ModuleCat.restrictScalarsComp' (a.comp m) r (b.comp (q.comp m))
              (scalar_base_comm q a b r m h)) (.up ℤ)).inv.app ((mc lim).obj Y.obj) := by
  exact HomologicalComplex.hom_ext _ _ (fun n =>
    ModuleCat.hom_ext (LinearMap.ext (fun x => diagramScalars_family q a b r h f n x)))

theorem diagramScalarsMap_naturality (h : b.comp q = r.comp a)
    {X' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
    {Y' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} B)}
    (f : X ⟶ (wc r).obj Y) (g : X' ⟶ (wc r).obj Y')
    (i : X ⟶ X') (j : Y ⟶ Y') (e : f ≫ (wc r).map j = i ≫ g) :
    diagramScalarsMap q a b r h f ≫ (wc q).map ((wc b).map j) =
      (wc a).map i ≫ diagramScalarsMap q a b r h g := by
  apply ObjectProperty.hom_ext
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  refine NatTrans.ext (funext fun c => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have he := congrArg (fun z => z.hom.f n) e
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app he c)
  exact hx x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
