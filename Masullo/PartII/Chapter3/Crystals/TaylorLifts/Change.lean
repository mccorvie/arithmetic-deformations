module

public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Scalar extension of finite cartesian systems, with its evaluations on generators. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open CategoryTheory Opposite ModuleCat ChartDescent
universe u

section
variable {A B D E : Type u} [CommRing A] [CommRing B] [CommRing D] [CommRing E]

/-- Base change in a commutative square, normalized on pure generators. -/
theorem square (p : A →+* B) (q : D →+* E) (f : A →+* D) (g : B →+* E)
    (h : g.comp p = q.comp f) {M : ModuleCat.{u} A} {N : ModuleCat.{u} D}
    {L : ModuleCat.{u} B} (a : (extendScalars p).obj M ≅ L) (b : (extendScalars f).obj M ≅ N) :
    ∃ e : (extendScalars g).obj L ≅ (extendScalars q).obj N,
      ∀ x : M, e.hom (gen g (a.hom (gen p x))) = gen q (b.hom (gen f x)) := by
  obtain ⟨c,hc⟩ := comp_iso p g _ h a
  obtain ⟨d,hd⟩ := comp_iso f q _ rfl b
  refine ⟨c.symm ≪≫ d, fun x => ?_⟩
  exact (congrArg (c.inv ≫ d.hom) (hc x).symm).trans
    ((congrArg (fun k => k (gen (q.comp f) x)) (c.hom_inv_id_assoc d.hom)).trans (hd x))

theorem map_gen (f : A →+* B) {M N : ModuleCat.{u} A} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (gen f x) = gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

theorem ext_gen (f : A →+* B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (gen f x) = h (gen f x)) : g = h :=
  gen_ext_iso (f := f) (M := M) (Iso.refl _) w

end

section
variable {C K : Type*} [Category* C] [Category* K]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {W : Kᵒᵖ ⥤ CommRingCat.{u}}
  (V : Kᵒᵖ ⥤ Cᵒᵖ) (p : V ⋙ R ⟶ W)
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "Tgt" => ObjectProperty.FullSubcategory (FiniteCartesian W)

theorem change_step (M : Src) {i j : Kᵒᵖ} (t : i ⟶ j) :
    ∃ e : (extendScalars (W.map t).hom).obj ((extendScalars (p.app i).hom).obj
        (M.obj.obj (V.obj i))) ≅ (extendScalars (p.app j).hom).obj (M.obj.obj (V.obj j)),
      ∀ x : M.obj.obj (V.obj i), e.hom (gen (W.map t).hom (gen (p.app i).hom x)) =
        gen (p.app j).hom (M.obj.map (V.map t) x) := by
  have := M.property.2 (V.map t)
  obtain ⟨e,he⟩ := square (p.app i).hom (p.app j).hom (R.map (V.map t)).hom (W.map t).hom
    (congrArg CommRingCat.Hom.hom (p.naturality t).symm)
    (Iso.refl _) (asIso (chartPullback R M.obj (V.map t)))
  exact ⟨e, fun x => (he x).trans (congrArg (fun y => gen (p.app j).hom y)
    (chartPullback_one_tmul R M.obj (V.map t) x))⟩

@[expose] def changeObj (M : Src) : Tgt := by
  let L (i : Kᵒᵖ) := (extendScalars (p.app i).hom).obj (M.obj.obj (V.obj i))
  let r {i j : Kᵒᵖ} (t : i ⟶ j) := ((extendRestrictScalarsAdj (W.map t).hom).homEquiv
    (L i) (L j)) (change_step V p M t).choose.hom
  have hr {i j : Kᵒᵖ} (t : i ⟶ j) (x : M.obj.obj (V.obj i)) :
      r t (gen (p.app i).hom x) = gen (p.app j).hom (M.obj.map (V.map t) x) := (change_step V p M t).choose_spec x
  let E : PresheafOfModulesOfCommRing.{u} W := {
    obj := L
    map := fun t => r t
    map_id := fun i => by
      apply ext_gen (p.app i).hom (M := M.obj.obj (V.obj i))
      intro x
      exact (hr (𝟙 i) x).trans (congrArg (fun y => gen (p.app i).hom y)
        ((M.obj.congr_map_apply (V.map_id i) x).trans (M.obj.map_id_apply _ _)))
    map_comp := fun {i j k} t u => by
      apply ext_gen (p.app i).hom (M := M.obj.obj (V.obj i))
      intro x
      exact (hr (t ≫ u) x).trans ((congrArg (fun y => gen (p.app k).hom y)
        ((M.obj.congr_map_apply (V.map_comp t u) x).trans (M.obj.map_comp_apply _ _ x))).trans
          ((hr u (M.obj.map (V.map t) x)).symm.trans (congrArg (r u) (hr t x).symm))) }
  refine ⟨E, fun i => extend_finite (p.app i).hom (Iso.refl _) (M.property.1 (V.obj i)), fun {i j} t => ?_⟩
  have h : chartPullback W E t = (change_step V p M t).choose.hom := by
    rw [chartPullback_eq]
    exact ((extendRestrictScalarsAdj (W.map t).hom).homEquiv _ _).symm_apply_apply _
  rw [h]
  infer_instance

theorem changeObj_gen (M : Src) {i j : Kᵒᵖ} (t : i ⟶ j) (x : M.obj.obj (V.obj i)) :
    (changeObj V p M).obj.map t (gen (p.app i).hom x) = gen (p.app j).hom (M.obj.map (V.map t) x) :=
  (change_step V p M t).choose_spec x

@[expose] def changeMap {M L : Src} (g : M ⟶ L) : changeObj V p M ⟶ changeObj V p L :=
  ObjectProperty.homMk {
    app := fun i => (extendScalars (p.app i).hom).map (g.hom.app (V.obj i))
    naturality := by
      intro i j t
      apply ext_gen (p.app i).hom (M := M.obj.obj (V.obj i))
      intro x
      exact (congrArg ((extendScalars (p.app j).hom).map (g.hom.app (V.obj j))) (changeObj_gen V p M t x)).trans
        ((map_gen (p.app j).hom (g.hom.app _) _).trans ((congrArg (fun y => gen (p.app j).hom y)
          (PresheafOfModules.naturality_apply g.hom (V.map t) x)).trans
            ((changeObj_gen V p L t (g.hom.app _ x)).symm.trans
              (congrArg ((changeObj V p L).obj.map t) (map_gen (p.app i).hom (g.hom.app _) x).symm)))) }

/-- Extension of scalars along a reindexing and a natural transformation of rings. -/
@[expose] def changeSystem : Src ⥤ Tgt where
  obj := changeObj V p
  map := changeMap V p
  map_id _ := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext
    (fun i => (extendScalars (p.app i).hom).map_id _))
  map_comp _ _ := ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext
    (fun i => (extendScalars (p.app i).hom).map_comp _ _))

/-- Restrictions of a scalar extension on the canonical generators. -/
theorem changeSystem_gen (M : Src) {i j : Kᵒᵖ} (t : i ⟶ j) (x : M.obj.obj (V.obj i)) :
    ((changeSystem V p).obj M).obj.map t (gen (p.app i).hom x) = gen (p.app j).hom (M.obj.map (V.map t) x) :=
  changeObj_gen V p M t x

end

section Composition
variable {C K L : Type*} [Category* C] [Category* K] [Category* L]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {W : Kᵒᵖ ⥤ CommRingCat.{u}} {T : Lᵒᵖ ⥤ CommRingCat.{u}}
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)

/-- The identity scalar change is canonically the identity on cartesian systems. -/
theorem change_id (R : Cᵒᵖ ⥤ CommRingCat.{u}) :
    Nonempty (changeSystem (𝟭 _) (R := R) (W := R) (𝟙 R) ≅ 𝟭 _) := by
  let V := 𝟭 Cᵒᵖ
  let p : V ⋙ R ⟶ R := 𝟙 R
  let F := changeSystem V p
  have e (M : ObjectProperty.FullSubcategory (FiniteCartesian R)) :
      ∃ a : F.obj M ≅ M, ∀ i (x : M.obj.obj i), a.hom.hom.app i (gen (p.app i).hom x) = x := by
    let d i := (extendScalarsId (R.obj i)).app (M.obj.obj i)
    have hd (i) (x : M.obj.obj i) : (d i).hom (gen (p.app i).hom x) = x :=
      extendScalarsId_hom_app_one_tmul _ _
    refine ⟨ObjectProperty.isoMk _ (PresheafOfModules.isoMk (M₁ := (F.obj M).obj)
      (M₂ := M.obj) d ?_), hd⟩
    intro i j t
    apply ext_gen (p.app i).hom (M := M.obj.obj i)
    intro x
    exact (congrArg (d j).hom (changeSystem_gen V p M t x)).trans
      ((hd j _).trans (congrArg (M.obj.map t) (hd i x).symm))
  refine ⟨NatIso.ofComponents (fun M => (e M).choose) ?_⟩
  intro M N g
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro i
  apply ext_gen (p.app i).hom (M := M.obj.obj i)
  intro x
  exact (congrArg ((e N).choose.hom.hom.app i) (map_gen (p.app i).hom (g.hom.app i) x)).trans
    (((e N).choose_spec i _).trans (congrArg (g.hom.app i) ((e M).choose_spec i x).symm))

/-- Successive scalar changes are naturally isomorphic to the single change
along the composite. The indexing functor of the composite is given explicitly. -/
theorem change_comp (V : Kᵒᵖ ⥤ Cᵒᵖ) (p : V ⋙ R ⟶ W)
    (U : Lᵒᵖ ⥤ Kᵒᵖ) (q : U ⋙ W ⟶ T) (r : (U ⋙ V) ⋙ R ⟶ T)
    (h : ∀ i, (q.app i).hom.comp (p.app (U.obj i)).hom = (r.app i).hom) :
    Nonempty (changeSystem (U ⋙ V) r ≅ changeSystem V p ⋙ changeSystem U q) := by
  let F := changeSystem (U ⋙ V) r
  let G := changeSystem V p
  let H := changeSystem U q
  let z (M : Src) i (x : M.obj.obj (V.obj (U.obj i))) :=
    gen (q.app i).hom (gen (p.app (U.obj i)).hom x)
  have e (M : Src) : ∃ a : F.obj M ≅ H.obj (G.obj M), ∀ i (x : M.obj.obj (V.obj (U.obj i))),
      a.hom.hom.app i (gen (r.app i).hom x) = z M i x := by
    choose d hd using fun i => comp_iso _ _ _ (h i)
      (M := M.obj.obj (V.obj (U.obj i))) (Iso.refl _)
    refine ⟨ObjectProperty.isoMk _ (PresheafOfModules.isoMk (M₁ := (F.obj M).obj)
      (M₂ := (H.obj (G.obj M)).obj) d ?_), hd⟩
    intro i j t
    apply ext_gen (r.app i).hom (M := M.obj.obj (V.obj (U.obj i)))
    intro x
    refine (congrArg (d j).hom (changeSystem_gen (U ⋙ V) r M t x)).trans ((hd j _).trans ?_)
    exact (congrArg ((H.obj (G.obj M)).obj.map t) (hd i x)).trans
      ((changeSystem_gen U q (G.obj M) t _).trans (congrArg (fun y => gen (q.app j).hom y)
        (changeSystem_gen V p M (U.map t) x))) |>.symm
  refine ⟨NatIso.ofComponents (fun M => (e M).choose) ?_⟩
  intro M N g
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro i
  apply ext_gen (r.app i).hom (M := M.obj.obj (V.obj (U.obj i)))
  intro x
  let a := g.hom.app (V.obj (U.obj i))
  refine (congrArg ((e N).choose.hom.hom.app i) (map_gen (r.app i).hom a x)).trans
    (((e N).choose_spec i _).trans ?_)
  exact ((congrArg ((H.map (G.map g)).hom.app i) ((e M).choose_spec i x)).trans
    ((map_gen (q.app i).hom ((G.map g).hom.app (U.obj i)) _).trans
      (congrArg (fun y => gen (q.app i).hom y) (map_gen (p.app (U.obj i)).hom a x)))).symm

/-- Replacing rings by naturally isomorphic rings gives an equivalence. -/
theorem change_iso {S : Cᵒᵖ ⥤ CommRingCat.{u}} (e : R ≅ S) :
    (changeSystem (𝟭 _) (R := R) (W := S) e.hom).IsEquivalence := by
  let V := 𝟭 Cᵒᵖ
  let p : V ⋙ R ⟶ S := e.hom
  let q : V ⋙ S ⟶ R := e.inv
  obtain ⟨u⟩ := change_comp V p V q (𝟙 R) (fun i =>
    congrArg CommRingCat.Hom.hom (e.hom_inv_id_app i))
  obtain ⟨v⟩ := change_comp V q V p (𝟙 S) (fun i =>
    congrArg CommRingCat.Hom.hom (e.inv_hom_id_app i))
  exact (CategoryTheory.Equivalence.mk (changeSystem V p) (changeSystem V q)
    ((change_id R).some.symm ≪≫ u) (v.symm ≪≫ (change_id S).some)).isEquivalence_functor

end Composition

end Masullo.ADIV.AdicComparison
