module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LegIso

/-! Complete I.3.5.7, p. 112. Integral comparison on actual framed tests
by joining the two extension isomorphisms at the common evaluation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e k l : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {J : ZFrame l R} (S : System F p)
  {X Y : (framed F p).FullSubcategory}
  (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p) (u : C.obj ⟶ X.obj)
  (D : Chart H p) (B : MixedTest H H p) (W : MixedTriple F H H p) (v : D.obj ⟶ X.obj)
  (K : Chart J p) (N : MixedTest J J p) (L : MixedTriple F J J p) (w : K.obj ⟶ X.obj)

local notation "atU" => S.legIso C A E (X := X) u
local notation "atV" => S.legIso D B W (X := X) v
local notation "atW" => S.legIso K N L (X := X) w

theorem leg_change (g : X ⟶ Y) (u' : C.obj ⟶ Y.obj) (h : u ≫ g.hom = u')
    (x : (extendScalars (C.coeffMap u)).obj (S.single C A E)) :
    S.go g ((atU).hom x) = (S.legIso C A E (X := Y) u').hom
      (changeScalars g.hom.map (a := C.coeffMap u) (b := C.coeffMap u')
        (congrArg PDChart.Hom.map h) (S.single C A E) x) := by
  have he : g.hom.map.comp (C.coeffMap u) = C.coeffMap u' := congrArg PDChart.Hom.map h
  let p := push g.hom.map he (S.single C A E)
  let t := (S.legIso C A E (X := Y) u').hom
  have hw : (atU).hom ≫ S.move g = p ≫ (restrictScalars g.hom.map).map t := by
    apply ExtendScalars.hom_ext
    intro z
    change S.go g ((atU).hom (gen (C.coeffMap u) _ z)) =
      t (push g.hom.map he _ (gen (C.coeffMap u) _ z))
    rw [push_gen]
    exact (S.legGen_post C A E u g u' h z).symm
  exact congrArg (fun a => a x) hw

/-- Integral comparison, directed from the second lift to the first lift. -/
@[expose] def legComparison :
    (extendScalars (D.coeffMap v)).obj (S.single D B W) ≅
      (extendScalars (C.coeffMap u)).obj (S.single C A E) :=
  atV ≪≫ (atU).symm

local notation "eps" => S.legComparison (X := X) C A E u D B W v

theorem leg_triangle :
    (S.legComparison (X := X) D B W v K N L w).hom ≫ (eps).hom =
      (S.legComparison (X := X) C A E u K N L w).hom := by
  change ((atW).hom ≫ (atV).inv) ≫ ((atV).hom ≫ (atU).inv) = (atW).hom ≫ (atU).inv
  rw [Category.assoc,← Category.assoc (atV).inv,Iso.inv_hom_id,Category.id_comp]

theorem leg_inverse : (eps).symm = S.legComparison (X := X) D B W v C A E u := rfl

theorem leg_right (j : Fin k) (y : S.single D B W) :
    (S.legComparison (X := X) C A E u D B W (D.dilate B j ≫ v)).hom
      (gen (D.coeffMap (D.dilate B j ≫ v)) _ y) =
      (eps).hom (gen (D.coeffMap v) _ (S.shiftSingle D B W j y)) :=
  congrArg (atU).inv (S.legGen_shift D B W (X := X) v j y)

theorem leg_left (i : Fin e) (x : S.single C A E) :
    (S.legComparison (X := X) C A E (C.dilate A i ≫ u) D B W v).inv
      (gen (C.coeffMap (C.dilate A i ≫ u)) _ x) =
      (eps).inv (gen (C.coeffMap u) _ (S.shiftSingle C A E i x)) :=
  congrArg (atV).inv (S.legGen_shift C A E (X := X) u i x)

theorem leg_natural (g : X ⟶ Y) (u' : C.obj ⟶ Y.obj) (v' : D.obj ⟶ Y.obj)
    (hu : u ≫ g.hom = u') (hv : v ≫ g.hom = v')
    (x : (extendScalars (D.coeffMap v)).obj (S.single D B W)) :
    changeScalars g.hom.map (a := C.coeffMap u) (b := C.coeffMap u')
      (congrArg PDChart.Hom.map hu) _ ((eps).hom x) =
    (S.legComparison (X := Y) C A E u' D B W v').hom
      (changeScalars g.hom.map (a := D.coeffMap v) (b := D.coeffMap v')
        (congrArg PDChart.Hom.map hv) _ x) := by
  let t := S.legIso C A E (X := Y) u'
  apply (ConcreteCategory.isIso_iff_bijective t.hom).mp (by infer_instance) |>.1
  have he (y) : (atU).hom ((eps).hom y) = (atV).hom y := by
    change (atU).hom ((atU).inv _) = _
    rw [← ModuleCat.comp_apply,Iso.inv_hom_id]
    rfl
  have he' (y) : t.hom ((S.legComparison (X := Y) C A E u' D B W v').hom y) =
      (S.legIso D B W (X := Y) v').hom y := by
    change t.hom (t.inv _) = _
    rw [← ModuleCat.comp_apply,Iso.inv_hom_id]
    rfl
  rw [he',← S.leg_change C A E u g u' hu,he,S.leg_change D B W v g v' hv]

end Masullo.ADII.Scholze.TaylorCrystal.System
