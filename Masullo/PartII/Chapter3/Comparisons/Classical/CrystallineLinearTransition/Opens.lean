module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Ambient
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
Restriction of the base-linear complex along a morphism of thickenings
which is a homeomorphism on ambient spaces. On opens the pullback is
precomposition using the inverse homeomorphism.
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

section

private theorem covers {X Y : TopCat.{u}} (h : X ≃ₜ Y) :
    CoverPreserving (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) h.opensCongr.equivalence.functor := by
  constructor
  intro U s hs y hy
  obtain ⟨V, i, hi, hx⟩ := hs (h.symm y) hy
  exact ⟨_, h.opensCongr.equivalence.functor.map i, ⟨_, i, 𝟙 _, hi, rfl⟩, hx⟩

/-- A homeomorphism induces a dense subsite in either direction. -/
theorem dense {X Y : TopCat.{u}} (h : X ≃ₜ Y) :
    h.opensCongr.equivalence.inverse.IsDenseSubsite
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) := by
  let e := h.opensCongr.equivalence
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology Y
  have : e.functor.IsCocontinuous J K :=
    (e.toAdjunction.isCocontinuous_iff_coverPreserving J K).mpr (covers h.symm)
  have : e.inverse.IsCocontinuous K J :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving K J).mpr (covers h)
  exact e.isDenseSubsite_inverse_of_isCocontinuous J K

end

/-- A morphism of crystalline thickenings inducing a homeomorphism
of the ambient spaces. -/
structure Reduction {S : GlobalCrystallineSituation.{u}} (A B : CrystallineThickening S) where
  hom : A ⟶ B
  homeomorph : IsHomeomorph hom.hom.targetHom.hom.base

variable {S : GlobalCrystallineSituation.{u}} {A B : CrystallineThickening S}
  (g : Reduction A B)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "J" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "K" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "Z" => smallTopology S
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
local notation "F" => Equivalence.functor (OrderIso.equivalence H)

open CrystallineThickening

/-- Pullback of sheaves of base modules under the ambient homeomorphism. -/
@[expose] def pull : Sheaf K (ModuleCat.{u+1} R) ⥤ Sheaf J (ModuleCat.{u+1} R) :=
  have := dense (X := A.obj.thickening.target.scheme) (Y := B.obj.thickening.target.scheme)
    (IsHomeomorph.homeomorph g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
  ((H).equivalence.sheafCongr J K (ModuleCat.{u+1} R)).inverse

instance additivePull : (pull g).Additive where
  map_add := by intros; rfl

instance equivalencePull : (pull g).IsEquivalence := by
  unfold pull
  infer_instance

private theorem preimage (U : A.obj.thickening.target.scheme.Opens) :
    U ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ ((H) U) := by
  intro x hx
  let e := IsHomeomorph.homeomorph g.hom.hom.targetHom.hom.base (Reduction.homeomorph g)
  change e.symm (e x) ∈ U
  rwa [e.symm_apply_apply]

/-- On each lower open restrict the PD morphism to the corresponding
higher open. -/
def openMap (U : A.obj.thickening.target.scheme.Opens) :
    A.restrictOpen U ⟶ B.restrictOpen ((H) U) :=
  restrictOpenLE A (preimage g U) ≫ restrictOpenMap g.hom ((H) U)

/-- This openwise prescription lies over the original reduction. -/
theorem openMap_comp (U : A.obj.thickening.target.scheme.Opens) :
    openMap g U ≫ B.restrictOpenHom ((H) U) = A.restrictOpenHom U ≫ g.hom := by
  rw [openMap, Category.assoc, restrictOpenMap_restrictOpenHom,
    restrictOpenLE_restrictOpenHom_assoc]

private theorem openMap_le {U V : A.obj.thickening.target.scheme.Opens} (h : U ≤ V) :
    restrictOpenLE A h ≫ openMap g V =
      openMap g U ≫ restrictOpenLE B ((H).monotone h) := by
  apply (cancel_mono (B.restrictOpenHom ((H) V))).mp
  rw [Category.assoc, openMap_comp, restrictOpenLE_restrictOpenHom_assoc,
    Category.assoc, restrictOpenLE_restrictOpenHom, openMap_comp]

/-- The comparison of the two functors into the crystalline site. -/
def openComparison :
    restrictOpenFunctor A ⟶ F ⋙ restrictOpenFunctor B where
  app := openMap g
  naturality {_U _V} i := openMap_le g i.le

private def evaluateAt (E : Sheaf Z (ModuleCat.{u+1} R)) :
    (pull g).obj ((restrictAmbient B).obj E) ⟶ (restrictAmbient A).obj E :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (openComparison g)) E.obj)

/-- Evaluation on the restricted morphisms of thickenings. -/
def evaluate : restrictAmbient B ⋙ pull g ⟶ restrictAmbient A where
  app E := evaluateAt g E
  naturality _ _ f := Sheaf.hom_ext (NatTrans.ext (funext fun U =>
    (f.hom.naturality (openMap g U.unop).op).symm))

/-- Openwise formula for the reduction of each sheaf. -/
theorem evaluate_app (E : Sheaf Z (ModuleCat.{u+1} R)) (U : A.obj.thickening.target.scheme.Opens) :
    ((evaluate g).app E).hom.app (op U) = E.obj.map (openMap g U).op := by rfl

local notation "GA" => CrystallineThickening.ambientGlobalSections A
local notation "GB" => CrystallineThickening.ambientGlobalSections B
local notation "LA" => ambientΓ A
local notation "LB" => ambientΓ B
local notation "PA" => restrictAmbient A
local notation "PB" => restrictAmbient B
local notation "U" => pull g
local notation "VA" => underlying R J
local notation "VB" => underlying R K
local notation "VZ" => underlying R Z

private def pullAb : Sheaf K AddCommGrpCat.{u+1} ⥤ Sheaf J AddCommGrpCat.{u+1} :=
  have := dense (X := A.obj.thickening.target.scheme) (Y := B.obj.thickening.target.scheme)
    (IsHomeomorph.homeomorph g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
  ((H).equivalence.sheafCongr J K AddCommGrpCat.{u+1}).inverse

private def presheafSections :
    sheafToPresheaf K AddCommGrpCat.{u+1} ⋙ lim ⟶
      pullAb g ⋙ sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ lim where
  app L := limit.pre L.obj (F).op
  naturality _ _ φ := limit.map_pre φ.hom (F).op

private def abSections : GB ⟶ pullAb g ⋙ GA :=
  (Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom ≫ presheafSections g ≫
    Functor.whiskerLeft (pullAb g) (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).inv

/-- Restrict global sections along the inverse homeomorphism on opens.
The map respects the base action by naturality in scalar endomorphisms. -/
def onSections : LB ⟶ U ⋙ LA where
  app L := ModuleCat.homMk ((abSections g).app ((VB).obj L))
    (fun r => ((abSections g).naturality (action L r).asHom).symm)
  naturality _ _ i := (ab R).map_injective ((abSections g).naturality ((VB).map i))

section
universe v w r s t b

private theorem lim_pre {C : Type t} {D : Type s} {E : Type r}
    [Category.{v} C] [Category.{w} D] [Category.{b} E] {V : Type*} [Category* V]
    [HasLimitsOfShape C V] [HasLimitsOfShape D V] [HasLimitsOfShape E V]
    (i : C ⥤ D) (j : D ⥤ E) (k : C ⥤ E) (a : i ⋙ j ⟶ k) (T : E ⥤ V) :
    limit.pre T j ≫ limit.pre (j ⋙ T) i ≫ limMap (Functor.whiskerRight a T) =
      limit.pre T k := by
  apply limit.hom_ext
  intro X
  simp only [Category.assoc, limMap_π, Functor.whiskerRight_app, limit.pre_π_assoc,
    limit.pre_π, limit.w]

private theorem comp_iso {C V : Type*} [Category* C] [Category* V] {D G : C ⥤ V}
    (e : D ≅ G) {X Y : C} (m : X ⟶ Y) {L M N : V} (c : L ⟶ M)
    {N' : V} (d : N' ≅ N) (f : M ⟶ N) (i : N ⟶ G.obj X) (k : M ⟶ G.obj Y)
    (h : f ≫ i ≫ G.map m = k) :
    (c ≫ f ≫ d.inv) ≫ (d.hom ≫ i ≫ e.inv.app X) ≫ D.map m =
      c ≫ k ≫ e.inv.app Y := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← e.inv.naturality, ← Category.assoc i, ← Category.assoc f, h]

end

private theorem evaluate_ab (E : Sheaf Z (ModuleCat.{u+1} R)) :
    (CrystallineThickening.globalSectionsToAmbient B).app ((VZ).obj E) ≫
      (abSections g).app ((VB).obj ((PB).obj E)) ≫
      (GA).map ((VA).map ((evaluate g).app E)) =
    (CrystallineThickening.globalSectionsToAmbient A).app ((VZ).obj E) := by
  let T := (VZ).obj E
  let m := (VA).map ((evaluate g).app E)
  exact comp_iso (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}) m
    ((Sheaf.ΓNatIsoLim Z AddCommGrpCat.{u+1}).hom.app T)
    ((Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).app ((VB).obj ((PB).obj E)))
    (limit.pre T.obj (restrictOpenFunctor B).op)
    (limit.pre ((restrictOpenFunctor B).op ⋙ T.obj) (F).op)
    (limit.pre T.obj (restrictOpenFunctor A).op)
    (lim_pre (F).op (restrictOpenFunctor B).op (restrictOpenFunctor A).op
      (NatTrans.op (openComparison g)) T.obj)

/-- Restricting compatible families first to the larger ambient and then
over the reduction gives the original family on the smaller ambient. -/
theorem sections_comm :
    (restrictSections B : crystallineΓ S ⟶ PB ⋙ LB) ≫
        Functor.whiskerLeft (PB) (onSections g) ≫
          Functor.whiskerRight (evaluate g) (LA) =
      (restrictSections A : crystallineΓ S ⟶ PA ⋙ LA) := by
  refine NatTrans.ext (funext fun E => (ab R).map_injective ?_)
  exact evaluate_ab g E

private theorem projection_comp {C : Type*} [Category* C] {X Y P W T : C}
    (a : X ⟶ Y) (b : Y ⟶ P) (e : W ≅ P) (d : P ⟶ T) (c : Y ⟶ T)
    (h : b ≫ d = c) : (a ≫ b ≫ e.inv) ≫ e.hom ≫ d = a ≫ c := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, h]

/-- The map on an ambient compatible family, projected to an open of
the smaller ambient space, is the original section over its image. -/
theorem onSections_projection (E : Sheaf K (ModuleCat.{u+1} R))
    (Y : A.obj.thickening.target.scheme.Opensᵒᵖ) :
    (ab R).map ((onSections g).app E) ≫
        (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).hom.app ((VA).obj ((U).obj E)) ≫
          limit.π ((VA).obj ((U).obj E)).obj Y =
      (Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom.app ((VB).obj E) ≫
        limit.π ((VB).obj E).obj ((F).op.obj Y) := by
  exact projection_comp ((Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom.app ((VB).obj E))
    (limit.pre ((VB).obj E).obj (F).op)
    ((Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).app ((VA).obj ((U).obj E)))
    (limit.π ((VA).obj ((U).obj E)).obj Y)
    (limit.π ((VB).obj E).obj ((F).op.obj Y))
    (limit.pre_π ((VB).obj E).obj (F).op Y)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
