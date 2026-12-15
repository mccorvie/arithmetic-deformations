module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Change

/-! Restriction to complete sets of charts and comparison with scalar extension. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open CategoryTheory Opposite ModuleCat ChartDescent
universe u
section
variable {C K L : Type*} [Category* C] [Category* K] [Category* L]
  (V : K ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u})
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "Tgt" => ObjectProperty.FullSubcategory (FiniteCartesian (V.op ⋙ R))

/-- Literal restriction to a subdiagram of rings. -/
@[expose] def res : Src ⥤ Tgt :=
  ObjectProperty.lift _ ((ObjectProperty.ι (FiniteCartesian R)) ⋙
    PresheafOfModules.pushforward₀OfCommRingCat V R)
    (fun E => ⟨fun i => E.property.1 (V.op.obj i), fun {_ _} t => by
      exact (chartPullback_pushforward₀ R V E.obj t).symm ▸ E.property.2 (V.op.map t)⟩)

/-- Recognize the canonical restriction from the evaluation isomorphism
in a restriction equivalence. -/
theorem res_equiv (h : ∃ e : Src ≌ Tgt,
    Nonempty (e.functor ⋙ ObjectProperty.ι (FiniteCartesian (V.op ⋙ R)) ≅
      ObjectProperty.ι (FiniteCartesian R) ⋙ PresheafOfModules.pushforward₀OfCommRingCat V R)) :
    (res V R).IsEquivalence := by
  obtain ⟨e, ⟨i⟩⟩ := h
  have a : e.functor ≅ res V R :=
    NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (i.app X))
      (fun {_ _} g => ObjectProperty.hom_ext _ (i.hom.naturality g))
  exact Functor.isEquivalence_of_iso a

/-- A terminal factorization at each chart permits extension by scalar change. -/
theorem res_terminal (h : ∀ Y : Cᵒᵖ, ∃ a : CostructuredArrow V.op Y,
    ∀ t, Nonempty (t ⟶ a) ∧ Subsingleton (t ⟶ a)) :
    (res V R).IsEquivalence := by
  have : V.op.Initial := by
    constructor
    intro Y
    obtain ⟨a,ha⟩ := h Y
    have : Nonempty (CostructuredArrow V.op Y) := ⟨a⟩
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α F hf s t
    exact (hf (ha s).1.some).trans (hf (ha t).1.some).symm
  apply res_equiv
  apply restriction_equiv V R (ObjectProperty.ι (FiniteCartesian R)) (fun M => M.property)
  intro M
  obtain ⟨E,hE,he⟩ := extend_of_trivial V R M.property (by
    intro Y F _
    obtain ⟨a,ha⟩ := h Y
    refine ⟨F.obj a, fun i => asIso (F.map (ha i).1.some), fun {i j} t => ?_⟩
    exact (F.map_comp t (ha j).1.some).symm.trans (congrArg F.map ((ha i).2.elim _ _)))
  exact ⟨⟨E,hE⟩, he⟩

/-- Restriction commutes with a pointwise extension of scalars. -/
theorem change_res {S : Lᵒᵖ ⥤ CommRingCat.{u}} (U : Cᵒᵖ ⥤ Lᵒᵖ) (p : U ⋙ S ⟶ R) :
    Nonempty (changeSystem U p ⋙ res V R ≅
      changeSystem (V.op ⋙ U) (R := S) (W := V.op ⋙ R) (Functor.whiskerLeft V.op p)) := by
  let F := changeSystem U p ⋙ res V R
  let q : (V.op ⋙ U) ⋙ S ⟶ V.op ⋙ R := Functor.whiskerLeft V.op p
  let G := changeSystem (V.op ⋙ U) q
  have nat (M : ObjectProperty.FullSubcategory (FiniteCartesian S)) {i j : Kᵒᵖ} (t : i ⟶ j) :
      (F.obj M).obj.map t = (G.obj M).obj.map t := by
    apply ext_gen (q.app i).hom (M := M.obj.obj (U.obj (V.op.obj i)))
    intro x
    exact (changeSystem_gen U p M (V.op.map t) x).trans
      (changeSystem_gen (V.op ⋙ U) q M t x).symm
  refine ⟨NatIso.ofComponents (F := F) (G := G) (fun M =>
    ObjectProperty.isoMk _ (PresheafOfModules.isoMk (M₁ := (F.obj M).obj)
      (M₂ := (G.obj M).obj) (fun _ => Iso.refl _) ?_)) ?_⟩
  · intro i j t
    exact (Category.comp_id _).trans ((nat M t).trans (Category.id_comp _).symm)
  · intro X Y g
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro i
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Reindexing along an equivalence preserves cartesian systems. -/
theorem res_of_equivalence [V.IsEquivalence] : (res V R).IsEquivalence := by
  apply res_terminal
  intro Y
  let e := V.op.objObjPreimageIso Y
  let a : CostructuredArrow V.op Y := CostructuredArrow.mk e.hom
  refine ⟨a, fun t => ?_⟩
  constructor
  · refine ⟨CostructuredArrow.homMk (V.op.preimage (t.hom ≫ e.inv)) ?_⟩
    change V.op.map _ ≫ e.hom = _
    rw [V.op.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]
  · constructor
    intro l r
    apply CostructuredArrow.hom_ext
    apply V.op.map_injective
    exact (cancel_mono e.hom).mp ((CostructuredArrow.w l).trans (CostructuredArrow.w r).symm)


/-- It suffices to factor every arrow out of the subdiagram uniquely through
the chosen comparison at the target. -/
theorem res_factor (h : ∀ Y : Cᵒᵖ, ∃ i : Kᵒᵖ, ∃ f : V.op.obj i ⟶ Y,
    ∀ (j : Kᵒᵖ) (g : V.op.obj j ⟶ Y), ∃! t : j ⟶ i, V.op.map t ≫ f = g) :
    (res V R).IsEquivalence := by
  apply res_terminal
  intro Y
  obtain ⟨i,f,hf⟩ := h Y
  let a : CostructuredArrow V.op Y := CostructuredArrow.mk f
  refine ⟨a, fun t => ?_⟩
  obtain ⟨u,hu,uniq⟩ := hf t.left t.hom
  exact ⟨⟨CostructuredArrow.homMk u hu⟩, ⟨fun l r => CostructuredArrow.hom_ext l r
    ((uniq _ (CostructuredArrow.w l)).trans (uniq _ (CostructuredArrow.w r)).symm)⟩⟩

theorem change_equiv_iff {S : Lᵒᵖ ⥤ CommRingCat.{u}} (U : Cᵒᵖ ⥤ Lᵒᵖ) (p : U ⋙ S ⟶ R)
    (h : (res V R).IsEquivalence) :
    (changeSystem U p).IsEquivalence ↔
      (changeSystem (V.op ⋙ U) (R := S) (W := V.op ⋙ R) (Functor.whiskerLeft V.op p)).IsEquivalence := by
  rw [← Functor.isEquivalence_iff_of_iso (change_res V R U p).some]
  exact ⟨fun _ => inferInstance, fun _ => Functor.isEquivalence_of_comp_right _ (res V R)⟩

end
end Masullo.ADIV.AdicComparison
