module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartOrdinary
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartReplacement
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! Composition of two semilinear maps on derived chart limits. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {C : Type u} [SmallCategory C] {R S D : Type u}
  [CommRing R] [CommRing S] [CommRing D] (m : D →+* R) (q : R →+* S)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "res" f:arg => Functor.mapDerivedCategory (rs f)
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "rc" f:arg => mc (rs f)
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (rs f)
local notation:max "wc" f:arg => Functor.mapCochainComplexPlus (W f)
variable {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} D)}
    {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)}
    {Z : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)}

private theorem family_comp
    (a : X ⟶ (wc m).obj Y) (b : Y ⟶ (wc q).obj Z)
    (c : X ⟶ (wc (q.comp m)).obj Z)
    (h : c = a ≫ (wc m).map b) :
    familyStep (q.comp m) c = familyStep m a ≫ (rc m).map (familyStep q b) := by
  ext n x : 3
  apply Concrete.limit_ext (Z.obj.X n)
  intro i
  exact (familyStep_π (q.comp m) c n x i).trans (by
    rw [h]
    exact (congrArg ((b.hom.f n).app i) (familyStep_π m a n x i).symm).trans
      (familyStep_π q b n ((familyStep m a).f n x) i).symm)

private theorem chartLimitStep_comp_inj [IsIso (chartUnit X)]
    (a : X ⟶ (wc m).obj Y) (b : Y ⟶ (wc q).obj Z)
    (c : X ⟶ (wc (q.comp m)).obj Z)
    (h : c = a ≫ (wc m).map b) :
    chartLimitStep m a ≫ chartOverBase m q (chartLimitStep q b) = chartLimitStep (q.comp m) c := by
  apply (cancel_epi (chartUnit X)).mp
  rw [← Category.assoc, chartUnit_step, Category.assoc, Category.assoc,
    ← Category.assoc _ ((res m).map (chartUnit Y))]
  erw [Category.assoc _ ((res m).map (chartUnit Y)), chartUnit_overBase,
    chartUnit_step (q.comp m) c]
  change Q.map (familyStep m a) ≫ Q.map ((rc m).map (familyStep q b)) ≫ _ =
    Q.map (familyStep (q.comp m) c) ≫ _
  erw [← Category.assoc, ← Q.map_comp, family_comp m q a b c h]
  rfl

/-- Composition of semilinear maps on derived sections can be computed
by composing the underlying maps of diagrams. -/
theorem chartLimitStep_comp
    (a : X ⟶ (wc m).obj Y) (b : Y ⟶ (wc q).obj Z)
    (c : X ⟶ (wc (q.comp m)).obj Z)
    (h : c = a ≫ (wc m).map b) :
    chartLimitStep m a ≫ chartOverBase m q (chartLimitStep q b) = chartLimitStep (q.comp m) c := by
  obtain ⟨I, j, hj, hI⟩ := exists_chartReplacement Z
  let u := b ≫ (wc q).map j
  let v := c ≫ (wc (q.comp m)).map j
  let d := 𝟙 ((wc q).obj I)
  let e := 𝟙 ((wc (q.comp m)).obj I)
  have : v = a ≫ (wc m).map u := by
    unfold v u
    erw [h, Category.assoc]
  have h₁ := chartLimitStep_square m a e v u (by erw [Category.comp_id, this])
  have h₂ := chartOverBase_square m q _ _ _ _
    (chartLimitStep_square q b d u j (Category.comp_id _).symm)
  have h₃ := chartLimitStep_square (q.comp m) c e v j (Category.comp_id _).symm
  have := chartUnit_restrict (q.comp m) I
  have h₄ := chartLimitStep_comp_inj m q e d e (by
    unfold e d
    erw [Category.id_comp]
    rfl)
  apply (cancel_mono ((res (q.comp m)).map (chartLimitMap j))).mp
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, h₄, h₃]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
