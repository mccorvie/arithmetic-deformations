module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Limit

/-! Complete, Part II, Chapter 3.

ADIV v1, Lemma 4.1.3. Simultaneous effectivity over a diagram of towers. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison.Tower
open CategoryTheory Opposite ModuleCat ChartDescent
universe u
variable {C : Type*} [Category* C]
local notation "V" => Functor.op (Functor.op (CategoryTheory.Prod.fst C ℕᵒᵈ))
variable {R : Cᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {W : (C × ℕᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
  (p : (CategoryTheory.Prod.fst C ℕᵒᵈ).op.op ⋙ R ⟶ W)
local notation "Src" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "Tgt" => ObjectProperty.FullSubcategory (FiniteCartesian W)

/-- One stage over a fixed chart. -/
@[expose] def idx (a : C) (n : ℕ) : (C × ℕᵒᵈ)ᵒᵖᵒᵖ := op (op (a, OrderDual.toDual n))

/-- Consecutive transition in the tower. -/
@[expose] def vert (a : C) (n : ℕ) : idx a (n+1) ⟶ idx a n :=
  (show (a, OrderDual.toDual (n+1)) ⟶ (a, OrderDual.toDual n)
    from (𝟙 a, homOfLE (Nat.le_succ n))).op.op

private def hor {a b : C} (f : a ⟶ b) (n : ℕ) : idx a n ⟶ idx b n :=
  (show (a, OrderDual.toDual n) ⟶ (b, OrderDual.toDual n) from (f, 𝟙 _)).op.op

/-- The scalar projections over one chart. -/
@[expose] def π (a : C) (n : ℕ) : R.obj (op (op a)) →+* W.obj (idx a n) :=
  (p.app (idx a n)).hom

/-- Lift a fixed chart of the given system. -/
@[expose] def Values (F : Tgt) (a : C) :=
  Lift (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a)
    (fun n => F.obj.obj (idx a n)) (fun n => F.obj.map (vert a n))

private theorem hor_vert {a b : C} (f : a ⟶ b) (n : ℕ) :
    hor f (n+1) ≫ vert b n = vert a n ≫ hor f n := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) (Subsingleton.elim _ _)

private theorem pull_iso (F : Tgt) {a b : C} (f : a ⟶ b) (L : Values p F a) (n : ℕ) :
    ∃ e : (extendScalars (π p b n)).obj ((extendScalars (R.map f.op.op).hom).obj L.M) ≅
        F.obj.obj (idx b n),
      ∀ x : L.M, e.hom (gen (π p b n) (gen (R.map f.op.op).hom x)) =
        F.obj.map (hor f n) (L.ev n x) := by
  have := F.property.2 (hor f n)
  obtain ⟨e,he⟩ := square (R.map f.op.op).hom (W.map (hor f n)).hom (π p a n) (π p b n)
    (congrArg CommRingCat.Hom.hom (p.naturality (hor f n))) (Iso.refl _) (L.e n)
  refine ⟨e ≪≫ asIso (chartPullback W F.obj (hor f n)), fun x => ?_⟩
  exact (congrArg (chartPullback W F.obj (hor f n)) (he x)).trans
    (chartPullback_one_tmul W F.obj (hor f n) _)

private theorem pull (F : Tgt) {a b : C} (f : a ⟶ b) (L : Values p F a) :
    ∃ K : Values p F b, ∃ e : (extendScalars (R.map f.op.op).hom).obj L.M ≅ K.M,
      ∀ n (x : L.M), K.ev n (e.hom (gen (R.map f.op.op).hom x)) =
        F.obj.map (hor f n) (L.ev n x) := by
  choose e he using pull_iso p F f L
  let M := (extendScalars (R.map f.op.op).hom).obj L.M
  let r n := ((extendRestrictScalarsAdj (π p b n)).homEquiv M _) (e n).hom
  refine ⟨⟨M, extend_finite _ (Iso.refl M) L.fin, e, ?_⟩, Iso.refl M, he⟩
  intro n z
  let t := vert b n
  refine gen_induction (R.map f.op.op).hom L.M
    (fun y => F.obj.map t (r (n+1) y) = r n y) ?_ ?_ z
  · intro x y hx hy
    exact ((congrArg (F.obj.map t) ((r (n+1)).hom.map_add x y)).trans
      (map_add (F.obj.restrictₛₗ t) _ _)).trans ((congrArg₂ (· + ·) hx hy).trans
        ((r n).hom.map_add _ _).symm)
  · intro c x
    let y := gen (R.map f.op.op).hom x
    have hx : F.obj.map t (r (n+1) y) = r n y :=
      (congrArg (F.obj.map t) (he (n+1) x)).trans
        ((F.obj.map_comp_apply (hor f (n+1)) t _).symm.trans
          ((F.obj.congr_map_apply (hor_vert f n) _).trans
            ((F.obj.map_comp_apply (vert a n) (hor f n) _).trans
              ((congrArg (F.obj.map (hor f n)) (L.comm n x)).trans (he n x).symm))))
    have hw : W.map t (π p b (n+1) c) = π p b n c := by
      have h := ConcreteCategory.congr_hom (p.naturality t).symm c
      exact h.trans (congrArg (π p b n) (ConcreteCategory.congr_hom (R.map_id (op (op b))) c))
    exact ((congrArg (F.obj.map t) ((r (n+1)).hom.map_smul c y)).trans (F.obj.map_smul t _ _)).trans
      ((congrArg₂ (fun (s : W.obj (idx b n)) (v : F.obj.obj (idx b n)) => s • v) hw hx).trans
        ((r n).hom.map_smul c y).symm)

private theorem transition
    (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a))
    (F : Tgt) (L : ∀ a, Values p F a) {a b : C} (f : a ⟶ b) :
    ∃ e : (extendScalars (R.map f.op.op).hom).obj (L a).M ≅ (L b).M,
      ∀ n (x : (L a).M), (L b).ev n (e.hom (gen (R.map f.op.op).hom x)) =
        F.obj.map (hor f n) ((L a).ev n x) := by
  obtain ⟨K,e,he⟩ := pull p F f (L a)
  obtain ⟨d,hd⟩ := Lift.iso K (L b) (lim b)
  exact ⟨e ≪≫ d, fun n x => (hd n _).trans (he n x)⟩


private theorem walk (F : Tgt) (a : C) (L : Values p F a)
    (i j : ℕ) (h : j ≤ i) (x : L.M) :
    F.obj.map (show (a, OrderDual.toDual i) ⟶ (a, OrderDual.toDual j)
      from (𝟙 a, homOfLE h)).op.op (L.ev i x) = L.ev j x := by
  induction h with
  | refl => exact F.obj.map_id_apply (idx a j) _
  | @step i hi ih =>
    let v : idx a i ⟶ idx a j :=
      (show (a, OrderDual.toDual i) ⟶ (a, OrderDual.toDual j) from (𝟙 a, homOfLE hi)).op.op
    refine (F.obj.congr_map_apply (f := (show (a, OrderDual.toDual (i+1)) ⟶
        (a, OrderDual.toDual j) from (𝟙 a, homOfLE (Nat.le.step hi))).op.op)
        (g := vert a i ≫ v) ?_ _).trans
      ((F.obj.map_comp_apply (vert a i) v _).trans ((congrArg (F.obj.map v) (L.comm i x)).trans ih))
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _)

private theorem realize (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a))
    (F : Tgt) (L : ∀ a, Values p F a) :
    ∃ M : Src, Nonempty ((changeSystem V p).obj M ≅ F) := by
  let r {a b : C} (f : a ⟶ b) := ((extendRestrictScalarsAdj (R.map f.op.op).hom).homEquiv
    (L a).M (L b).M) (transition p lim F L f).choose.hom
  have hr {a b : C} (f : a ⟶ b) (n : ℕ) (x : (L a).M) :
      (L b).ev n (r f x) = F.obj.map (hor f n) ((L a).ev n x) :=
    (transition p lim F L f).choose_spec n x
  let E : PresheafOfModulesOfCommRing.{u} R := {
    obj := fun i => (L i.unop.unop).M
    map := fun t => r t.unop.unop
    map_id := fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Lift.ext (L i.unop.unop) (lim _) fun n => ?_
      exact (hr (𝟙 i.unop.unop) n x).trans (F.obj.map_id_apply (idx i.unop.unop n) _)
    map_comp := fun {i j k} t u => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let f := t.unop.unop
      let g := u.unop.unop
      refine Lift.ext (L k.unop.unop) (lim _) fun n => ?_
      have hw : hor (f ≫ g) n = hor f n ≫ hor g n := by
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact Prod.ext rfl (Subsingleton.elim _ _)
      exact (hr (f ≫ g) n x).trans ((F.obj.congr_map_apply hw _).trans
        ((F.obj.map_comp_apply (hor f n) (hor g n) _).trans
          ((congrArg (F.obj.map (hor g n)) (hr f n x).symm).trans (hr g n (r f x)).symm))) }
  have hE : FiniteCartesian R E := by
    refine ⟨fun i => (L i.unop.unop).fin, fun {i j} t => ?_⟩
    have he : chartPullback R E t = (transition p lim F L t.unop.unop).choose.hom := by
      rw [chartPullback_eq]
      exact ((extendRestrictScalarsAdj (R.map t).hom).homEquiv _ _).symm_apply_apply _
    rw [he]
    infer_instance
  let M : Src := ⟨E,hE⟩
  refine ⟨M, ⟨ObjectProperty.isoMk _ (PresheafOfModules.isoMk
    (M₁ := ((changeSystem V p).obj M).obj) (M₂ := F.obj)
    (fun i => (L i.unop.unop.1).e (OrderDual.ofDual i.unop.unop.2)) ?_)⟩⟩
  intro i j t
  let a := i.unop.unop.1
  let b := j.unop.unop.1
  let n := OrderDual.ofDual i.unop.unop.2
  let m := OrderDual.ofDual j.unop.unop.2
  let f := t.unop.unop.1
  let v : idx a n ⟶ idx a m :=
    (show (a, OrderDual.toDual n) ⟶ (a, OrderDual.toDual m) from (𝟙 a, t.unop.unop.2)).op.op
  have hw : v ≫ hor f m = t := by
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
  apply ext_gen (π p a n) (M := (L a).M)
  intro x
  exact (congrArg ((L b).e m).hom (changeSystem_gen V p M t x)).trans
    ((hr f m x).trans ((congrArg (F.obj.map (hor f m))
      (walk p F a (L a) n m (leOfHom t.unop.unop.2) x).symm).trans
        ((F.obj.map_comp_apply v (hor f m) _).symm.trans (F.obj.congr_map_apply hw _))))


private def taut (M : Src) (a : C) : Values p ((changeSystem V p).obj M) a where
  M := M.obj.obj (op (op a))
  fin := M.property.1 _
  e := fun _ => Iso.refl _
  comm := fun n x => (changeSystem_gen V p M (vert a n) x).trans
    (congrArg (fun y => gen (π p a n) y) (M.obj.map_id_apply (op (op a)) x))

private theorem injective (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a)) (M N : Src) :
    Function.Injective ((changeSystem V p).map (X := M) (Y := N)) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a := i.unop.unop
  refine Lift.ext (taut p N a) (lim a) (x := f.hom.app i x) (y := g.hom.app i x) fun n => ?_
  exact (map_gen (π p a n) (f.hom.app i) x).symm.trans
    ((congrArg (fun k => k.hom.app (idx a n) (gen (π p a n) x)) h).trans
      (map_gen (π p a n) (g.hom.app i) x))

private theorem lift_component (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a))
    (M N : Src) (g : (changeSystem V p).obj M ⟶ (changeSystem V p).obj N) (a : C) :
    ∃ k : M.obj.obj (op (op a)) ⟶ N.obj.obj (op (op a)), ∀ n (x : M.obj.obj (op (op a))),
      gen (π p a n) (k x) = g.hom.app (idx a n) (gen (π p a n) x) := by
  let L := taut p M a
  let K := taut p N a
  have hg (x : L.M) := Lift.glue K (lim a) (fun n => g.hom.app (idx a n) (L.ev n x))
    (fun n => (PresheafOfModules.naturality_apply g.hom (vert a n) _).symm.trans
      (congrArg (g.hom.app (idx a n)) (L.comm n x)))
  let k (x : L.M) := (hg x).choose
  have hk (n) (x : L.M) : K.ev n (k x) = g.hom.app (idx a n) (L.ev n x) :=
    (hg x).choose_spec.1 n
  let u n := L.ev n ≫ (restrictScalars (π p a n)).map (g.hom.app (idx a n))
  refine ⟨ofHom (X := L.M) (Y := K.M) { toFun := k, map_add' := ?_, map_smul' := ?_ }, hk⟩
  · intro x y
    refine Lift.ext K (lim a) fun n => ?_
    exact (hk n _).trans (((u n).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (hk n x).symm (hk n y).symm).trans ((K.ev n).hom.map_add _ _).symm))
  · intro r x
    refine Lift.ext K (lim a) fun n => ?_
    exact (hk n _).trans (((u n).hom.map_smul _ _).trans
      ((congrArg (fun w => r • w) (hk n x).symm).trans ((K.ev n).hom.map_smul _ _).symm))

private theorem surjective (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a)) (M N : Src) :
    Function.Surjective ((changeSystem V p).map (X := M) (Y := N)) := by
  intro g
  choose k hk using lift_component p lim M N g
  have hn {a b : C} (f : a ⟶ b) (x : M.obj.obj (op (op a))) :
      k b (M.obj.map f.op.op x) = N.obj.map f.op.op (k a x) := by
    refine Lift.ext (taut p N b) (lim b) fun n => ?_
    exact (hk b n _).trans
      ((congrArg (g.hom.app (idx b n)) (changeSystem_gen V p M (hor f n) x).symm).trans
        ((PresheafOfModules.naturality_apply g.hom (hor f n) _).trans
          ((congrArg (((changeSystem V p).obj N).obj.map (hor f n)) (hk a n x).symm).trans
            (changeSystem_gen V p N (hor f n) (k a x)))))
  let l : M.obj ⟶ N.obj := {
    app := fun i => k i.unop.unop
    naturality := fun {_ _} f => ModuleCat.hom_ext (LinearMap.ext (hn f.unop.unop)) }
  refine ⟨ObjectProperty.homMk l, ?_⟩
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro i
  let a := i.unop.unop.1
  let n := OrderDual.ofDual i.unop.unop.2
  apply ext_gen (π p a n) (M := M.obj.obj (op (op a)))
  intro x
  exact (map_gen (π p a n) (k a) x).trans (hk a n x)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Pointwise finite projective effectivity
over the scalar limits gives an equivalence for the entire diagram. -/
theorem effective (lim : ∀ a, ScalarLimit (A := R.obj (op (op a))) (B := fun n => W.obj (idx a n)) (π p a))
    (eff : ∀ F : Tgt, ∀ a, Nonempty (Values p F a)) : (changeSystem V p).IsEquivalence := by
  have : (changeSystem V p).Faithful := ⟨fun {M N} => injective p lim M N⟩
  have : (changeSystem V p).Full := ⟨fun {M N} => surjective p lim M N⟩
  have : (changeSystem V p).EssSurj :=
    ⟨fun F => realize p lim F (fun a => (eff F a).some)⟩
  exact {}

end Masullo.ADIV.AdicComparison.Tower
