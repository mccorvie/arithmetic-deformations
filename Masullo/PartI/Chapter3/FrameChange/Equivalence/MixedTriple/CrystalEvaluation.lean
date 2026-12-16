module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules

/-! Complete I.3.5.7.1. Compare two evaluations on the last completed
lift by using cartesianness only along the last restriction. -/

noncomputable section
namespace Masullo.ADII.Scholze.CrystalEvaluation
open CategoryTheory ModuleCat MixedTest

variable {K : Type*} [Category* K] {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {Ω : K ⥤ ModuleCat.{0} C} {Γ : K ⥤ ModuleCat.{0} B}
  {j : A →+* C} {f : C →+* B} {c : A →+* B}

/-- The comparison between the evaluation on the test and the extension
of a lattice with given identification on the last completed lift. -/
@[expose] public def atTest (ρ : Ω ⋙ extendScalars f ≅ Γ) (hc : f.comp j = c)
    {W : K} {M : ModuleCat.{0} A} (iw : (extendScalars j).obj M ≅ Ω.obj W) :
    (extendScalars c).obj M ≅ Γ.obj W := by
  subst c
  exact (extendScalarsComp j f).app M ≪≫ (extendScalars f).mapIso iw ≪≫ ρ.app W

/-- Compatibility on arbitrary vectors of the completion. -/
public theorem atTest_change (ρ : Ω ⋙ extendScalars f ≅ Γ) (hc : f.comp j = c)
    {W : K} {M : ModuleCat.{0} A} (iw : (extendScalars j).obj M ≅ Ω.obj W)
    (v : (extendScalars j).obj M) :
    (atTest ρ hc iw).hom (changeScalars f hc M v) =
      (ρ.hom.app W) (gen f _ (iw.hom v)) := by
  subst c
  have h : push f (show f.comp j = _ from rfl) M ≫
      (restrictScalars f).map ((extendScalarsComp j f).hom.app M) =
      (extendRestrictScalarsAdj f).unit.app ((extendScalars j).obj M) := by
    apply ExtendScalars.hom_ext
    intro x
    change (extendScalarsComp j f).hom.app M (push f rfl M (gen j M x)) = _
    rw [push_gen]
    exact extendScalarsComp_hom_app_one_tmul j f M x
  have hv : (extendScalarsComp j f).hom.app M (changeScalars f rfl M v) =
      gen f _ v := congrArg (fun u => u v) h
  change ρ.hom.app W ((extendScalars f).map iw.hom
    ((extendScalarsComp j f).hom.app M (changeScalars f rfl M v))) = _
  rw [hv]
  rfl

/-- Restriction of a morphism between two crystals expressed in the
lattices on the last chart. -/
public theorem restrict (ρ : Ω ⋙ extendScalars f ≅ Γ) (hc : f.comp j = c)
    {W Z : K} {M N : ModuleCat.{0} A} (iw : (extendScalars j).obj M ≅ Ω.obj W)
    (iz : (extendScalars j).obj N ≅ Ω.obj Z) (u : W ⟶ Z) (v : (extendScalars j).obj M) :
    Γ.map u ((atTest ρ hc iw).hom (changeScalars f hc M v)) =
      (atTest ρ hc iz).hom
        (changeScalars f hc N ((iw.hom ≫ Ω.map u ≫ iz.inv) v)) := by
  rw [atTest_change, atTest_change, ← ModuleCat.comp_apply, ← ρ.hom.naturality]
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- Triangle of three pairwise comparisons obtained from the three
crystal identifications. The completed comparison at the last vertex
is calculated before passing to the test ring. -/
public theorem triangle (ρ : Ω ⋙ extendScalars f ≅ Γ) (hc : f.comp j = c)
    {U V W Z : K} {M N : ModuleCat.{0} A} {L₁ L₂ : ModuleCat.{0} B}
    (ia : L₁ ≅ Γ.obj U) (ib : L₂ ≅ Γ.obj V)
    (iw : (extendScalars j).obj M ≅ Ω.obj W) (iz : (extendScalars j).obj N ≅ Ω.obj Z)
    (ab : V ≅ U) (bc : W ≅ V) (ac : Z ≅ U)
    (p : L₂ ≅ L₁) (q : (extendScalars c).obj M ≅ L₂) (t : (extendScalars c).obj N ≅ L₁)
    (hp : p.hom ≫ ia.hom = ib.hom ≫ Γ.map ab.hom)
    (hq : q.hom ≫ ib.hom = (atTest ρ hc iw).hom ≫ Γ.map bc.hom)
    (ht : t.hom ≫ ia.hom = (atTest ρ hc iz).hom ≫ Γ.map ac.hom)
    (v : (extendScalars j).obj M) :
    p.hom (q.hom (changeScalars f hc M v)) =
      t.hom (changeScalars f hc N ((iw.hom ≫ Ω.map (bc.hom ≫ ab.hom ≫ ac.inv) ≫ iz.inv) v)) := by
  have hinj : Function.Injective ia.hom := Function.LeftInverse.injective (g := ia.inv)
    (fun x => by rw [← ModuleCat.comp_apply, ia.hom_inv_id]; rfl)
  apply hinj
  rw [← ModuleCat.comp_apply, hp, ModuleCat.comp_apply, ← ModuleCat.comp_apply q.hom,
    hq, ← ModuleCat.comp_apply t.hom, ht, ModuleCat.comp_apply, ModuleCat.comp_apply, ← restrict]
  simp only [Functor.map_comp, ModuleCat.comp_apply]
  rw [← ModuleCat.comp_apply (Γ.map ac.inv),
    ← Γ.map_comp, ac.inv_hom_id, Γ.map_id, ModuleCat.id_apply]

section Cartesian
variable {I : Type*} [Category* I] (D : Iᵒᵖ ⥤ CommRingCat.{0})

/-- Evaluation of a finite cartesian module on an affine chart. -/
@[expose] public def eval (X : Iᵒᵖ) :
    (Site.finiteCartesian D).FullSubcategory ⥤ ModuleCat.{0} (D.obj X) :=
  (Site.finiteCartesian D).ι ⋙ PresheafOfModules.evaluation (D ⋙ forget₂ _ RingCat) X

/-- The restriction isomorphism on the category of cartesian modules.
Naturality follows from the presheaf morphism square by adjunction. -/
@[expose] public def baseChange {X Y : Iᵒᵖ} (s : X ⟶ Y) :
    eval D X ⋙ extendScalars (D.map s).hom ≅ eval D Y :=
  NatIso.ofComponents (fun M => by
    exact @asIso _ _ _ _ (((extendRestrictScalarsAdj (D.map s).hom).homEquiv _ _).symm
      (M.obj.map s)) (M.property.1 s))
    (fun {M N} u => (extendRestrictScalarsAdj (D.map s).hom).homEquiv_naturality_right_square
      (u.hom.app X) (N.obj.map s) (M.obj.map s) (u.hom.app Y) (u.hom.naturality s).symm)

end Cartesian

end Masullo.ADII.Scholze.CrystalEvaluation
