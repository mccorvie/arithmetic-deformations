module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Horizontal
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Identified
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorIso
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6, p. 21. Compare the two Taylor fibres by
restriction of their associated crystals to the factorial quotients,
then transport the identified first level along the adic equivalence. -/

noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section Restriction
variable {C K : Type*} [Category* C] [Category* K]

/-- Changing the test objects by a natural isomorphism changes coefficients
by restriction of scalars along the induced map of rings. -/
private theorem change_coefficients {R : Cᵒᵖ ⥤ RingCat.{u}} {V W : K ⥤ C}
    (e : V.op ≅ W.op) (M : PresheafOfModules.{u} R) :
    Nonempty ((PresheafOfModules.pushforward₀ V R).obj M ≅
      (PresheafOfModules.restrictScalars (Functor.whiskerRight e.hom R)).obj
        ((PresheafOfModules.pushforward₀ W R).obj M)) := by
  have hi (i : Kᵒᵖ) : IsIso (M.map (e.hom.app i)) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso (M.presheaf.map (e.hom.app i))
  let a (i : Kᵒᵖ) := asIso (M.map (e.hom.app i))
  refine ⟨PresheafOfModules.isoMk a ?_⟩
  intro i j t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (M.map_comp_apply (V.op.map t) (e.hom.app j) x).symm.trans
    ((M.congr_map_apply (e.hom.naturality t) x).trans
      (M.map_comp_apply (e.hom.app i) (W.op.map t) x))

variable (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u}) [V.op.Initial]
local notation "res" => PresheafOfModules.pushforward₀OfCommRingCat V R

/-- A cartesian presheaf is finite projective everywhere if its restriction
is isomorphic to a finite cartesian system. Each test object receives a
scalar map from a chart, along which we extend the given finite projective. -/
private theorem finite_of_restriction (M : PresheafOfModulesOfCommRing.{u} R)
    (hc : ∀ {i j : Cᵒᵖ} (t : i ⟶ j), IsIso (chartPullback R M t))
    {L : PresheafOfModulesOfCommRing.{u} (V.op ⋙ R)}
    (hL : FiniteCartesian (V.op ⋙ R) L) (e : L ≅ (res).obj M) :
    FiniteCartesian R M := by
  refine ⟨fun i => ?_, hc⟩
  let a := Classical.arbitrary (CostructuredArrow V.op i)
  let b := (PresheafOfModules.evaluation _ a.left).mapIso e
  have h := hc a.hom
  let c := asIso (chartPullback R M a.hom)
  exact ChartDescent.extend_finite (R.map a.hom).hom
    ((ModuleCat.extendScalars (R.map a.hom).hom).mapIso b ≪≫ c)
    (hL.1 a.left)

/-- The restriction bijection on morphisms also identifies isomorphisms. -/
private theorem restriction_isos {M N : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) (hN : FiniteCartesian R N) :
    Nonempty ((M ≅ N) ≃ ((res).obj M ≅ (res).obj N)) := by
  let P : ObjectProperty _ := FiniteCartesian R
  let F := P.ι ⋙ res
  have : F.Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ := (restriction_bijective V R (M' := Y.obj) X.property).surjective f
    exact ⟨ObjectProperty.homMk g, hg⟩
  have : F.Faithful := by
    constructor
    intro X Y f g h
    exact ObjectProperty.hom_ext _ ((restriction_bijective V R (M' := Y.obj) X.property).injective h)
  let X : P.FullSubcategory := ⟨M, hM⟩
  let Y : P.FullSubcategory := ⟨N, hN⟩
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful P.ι).isoEquiv (X := X) (Y := Y)).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful F).isoEquiv⟩

end Restriction

section Coefficients
variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Sp" => specialFibreSituation B
local notation "R₁" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "O" => crystallineRings (specialFibreSituation B)

private theorem finite_coefficients (V : FactorialCharts B) (hV : V.Compatible)
    {T : PresheafOfModulesOfCommRing.{u} R₁} (hT : FiniteCartesian R₁ T)
    {E : GlobalCris.Crystal Sp}
    (e : (factorialTower D V hV).reduced T ≅ factorialCoefficients V E) :
    FiniteCartesian O ((GlobalCris.coefficients Sp).obj E) := by
  have := V.initial hV
  let L : PresheafOfModulesOfCommRing.{u} O := (GlobalCris.coefficients Sp).obj E
  refine finite_of_restriction V.chart O L ?_ ((factorialTower D V hV).finiteCartesian hT) e
  intro i j t
  rw [chartPullback_eq]
  exact (GlobalCris.coefficients_isCrystal E).2 t.unop

/-- The isomorphism of the crystalline diagrams induces exactly the change
of scalars used to compare the two Taylor towers. -/
private theorem change_factorial (V W : FactorialCharts B)
    (hV : V.Compatible) (hW : W.Compatible) (E : GlobalCris.Crystal Sp) :
    Nonempty (factorialCoefficients V E ≅
      (PresheafOfModules.restrictScalars (factorialChange D V W hV hW)).obj
        (factorialCoefficients W E)) := by
  obtain ⟨a, ha⟩ := V.comparison_iso W hV hW
  have he : factorialChange D V W hV hW =
      Functor.whiskerRight (NatIso.op a).hom (GlobalCris.rings Sp) := by
    apply NatTrans.ext
    funext i
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (ha i.unop.unop ((V.identify i.unop.unop).symm x)).symm.trans
      (congrArg (a.hom.app i.unop).ring ((V.identify i.unop.unop).apply_symm_apply x))
  rw [he]
  exact change_coefficients (NatIso.op a) ((GlobalCris.coefficients Sp).obj E)

/-- Over any pair of Taylor fibres, the crystalline and the horizontal
identifications correspond to the same gluing isomorphisms. -/
private theorem horizontal_taylor {M N : (Sp).X.Modules}
    {d : GlobalCris.ZariskiConnection (H := Sp) M}
    {d' : GlobalCris.ZariskiConnection (H := Sp) N}
    {T T' : PresheafOfModulesOfCommRing.{u} R₁}
    (h : IsTaylorFibre D M d T) (h' : IsTaylorFibre D N d' T') :
    Nonempty ({ b : M ≅ N // ∀ (c : GlobalCris.Chart Sp) (z : c.sections M),
      let bU : c.sections M ⟶ c.sections N := b.hom.val.app (op c.U.1)
      TensorProduct.map bU.hom (LinearMap.id (R := c.base.R) (M := KaehlerDifferential c.A c.base.R))
        (d.nabla c z) = d'.nabla c (bU z) } ≃ (T ≅ T')) := by
  obtain ⟨hT, E, a, V, hV, ⟨e⟩⟩ := (isTaylorFibre_iff_factorialIso D M d T).mp h
  obtain ⟨hT', E', a', W, hW, ⟨e'⟩⟩ := (isTaylorFibre_iff_factorialIso D N d' T').mp h'
  have := V.initial hV
  have := GlobalCris.coefficients_full Sp
  have := GlobalCris.coefficients_faithful Sp
  let c := (Functor.FullyFaithful.ofFullyFaithful (GlobalCris.coefficients Sp)).isoEquiv
    (X := E) (Y := E')
  obtain ⟨r⟩ := restriction_isos V.chart O (finite_coefficients D V hV hT e)
    (finite_coefficients D W hW hT' e')
  obtain ⟨b⟩ := change_factorial D V W hV hW E'
  let g := factorialCoefficientsIsoEquivOfChange D V W hV hW hT hT' e e'
  exact ⟨(horizontalIsoEquiv a a').trans (c.trans (r.trans
    ((Iso.isoCongr (Iso.refl (factorialCoefficients V E)) b).trans g.symm)))⟩

end Coefficients

section Lifting
variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Sys" => ObjectProperty.FullSubcategory (FiniteCartesian D.rings)
local notation "Sp" => specialFibreSituation B
local notation "firstRings" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings ⋙ forget₂ _ RingCat)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Given the Taylor property for each
assigned special-fibre connection and for the specified target, horizontal
identifications correspond to first-level identifications. A lift exists
exactly when a compatible adic system exists, and the identified categories
are equivalent over the given adic equivalence. -/
public theorem lift_criterion_of_taylor (e : Sys ≌ Bundle)
    (MF : Bundle → (Sp).X.Modules)
    (connF : ∀ F, GlobalCris.ZariskiConnection (H := Sp) (MF F))
    (taylorF : ∀ F, IsTaylorFibre D (MF F) (connF F) ((e.inverse ⋙ firstLevel D).obj F))
    (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModules.{u} firstRings) (taylor : IsTaylorFibre D M conn T) :
    let r := firstLevel D
    let fibre := e.inverse ⋙ r
    let horizontal := fun F : Bundle =>
      { b : MF F ≅ M // ∀ (c : GlobalCris.Chart Sp) (z : c.sections (MF F)),
        let bU : c.sections (MF F) ⟶ c.sections M := b.hom.val.app (op c.U.1)
        TensorProduct.map bU.hom (LinearMap.id (R := c.base.R) (M := KaehlerDifferential c.A c.base.R))
          ((connF F).nabla c z) = conn.nabla c (bU z) }
    (∀ F, Nonempty (horizontal F ≃ (fibre.obj F ≅ T))) ∧
    ((∃ F : Bundle, Nonempty (horizontal F)) ↔ (∃ S : Sys, Nonempty (r.obj S ≅ T))) ∧
    ∃ a : (Identified r T).FullSubcategory ≌ (Identified fibre T).FullSubcategory,
      ∃ u : a.functor ⋙ (Identified fibre T).ι ⋙ CostructuredArrow.proj fibre T ≅
          (Identified r T).ι ⋙ CostructuredArrow.proj r T ⋙ e.functor,
        ∀ S, (a.functor.obj S).obj.hom =
          fibre.map (u.hom.app S) ≫ r.map (e.unitIso.inv.app S.obj.left) ≫ S.obj.hom := by
  intro r fibre horizontal
  have h (F : Bundle) : Nonempty (horizontal F ≃ (fibre.obj F ≅ T)) :=
    horizontal_taylor D (taylorF F) taylor
  exact ⟨h, lift_criterion_exists_iff_of_horizontal e r T horizontal h,
    identified_equivalence e r T⟩

end Lifting
end Masullo.ADIV
