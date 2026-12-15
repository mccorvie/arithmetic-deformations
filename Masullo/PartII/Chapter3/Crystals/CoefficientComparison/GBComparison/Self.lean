module

public import Masullo.GeneralBases.Sec6
import Masullo.GeneralBases.Sec6_Imports

/-! # Linear comparison at the self embedding

ADIV v1, Corollary 4.1.5, p. 21. Adapt the self-embedding argument
of GB Sec6, Corollary 6.2.4, before applying the opaque functor
to the derived category. The output is an isomorphism of complexes.
-/

noncomputable section
namespace Masullo.GlobalCris.ADIVComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u
variable {H : Situation.{u}}
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology H.X.carrier
attribute [local instance] ModuleCat.hasLimitsOfSize HasDerivedCategory.standard hasModuleSheafify hasZariskiModuleSheafify
  enoughModuleInjectives enoughZariskiModuleInjectives
section

private def selfChart [Smooth H.f] (c : Chart H) : EmbeddedChart (selfEmbedding H) := by
  let hsm : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  let P : CrystalPresentation c.base := {
    P := c.base.R, π := AlgHom.id _ _, surjective := Function.surjective_id }
  refine {
    toChart := c, P := P, ambient := c.U.2.fromSpec,
    ambientOpen := IsAffineOpen.isOpenImmersion_fromSpec _,
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 c.U.2 c.over).symm,
    finiteType := inferInstance, square := ?_ }
  have hfst : Spec.map (CommRingCat.ofHom P.π.toRingHom) = 𝟙 _ :=
    Spec.map_id (CommRingCat.of c.base.R)
  have : IsIso (Spec.map (CommRingCat.ofHom P.π.toRingHom)) := by rw [hfst]; infer_instance
  have : IsIso (selfEmbedding H).j := inferInstanceAs (IsIso (𝟙 H.X))
  exact IsPullback.of_horiz_isIso ⟨by rw [hfst]; exact (Category.id_comp c.U.2.fromSpec).trans (Category.comp_id _).symm⟩

open TopologicalSpace

private local instance chartPreorder (H : Situation.{u}) : Preorder (Chart H) where
  le a b := a.U.1 ≤ b.U.1 ∧ a.V.1 ≤ b.V.1
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩

private def smoothBasis (H : Situation.{u}) : Chart H ⥤ H.X.Opens where
  obj c := c.U.1
  map f := homOfLE (leOfHom f).1

private theorem chartAround (x : H.X) (U : H.X.Opens) (V : H.S.scheme.Opens)
    (hx : x ∈ U) (hf : H.f x ∈ V) :
    ∃ c : Chart H, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 ≤ V := by
  obtain ⟨W, hW, hw, he⟩ := exists_isAffineOpen_mem_and_subset hf
  obtain ⟨T, hT, ht, hd⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ H.f ⁻¹ᵁ W) (x := x) ⟨hx, hw⟩
  exact ⟨⟨⟨W, hW⟩, ⟨T, hT⟩, hd.trans inf_le_right⟩, ht, hd.trans inf_le_left, he⟩

private local instance smoothDense (H : Situation.{u}) :
    (smoothBasis H).IsCoverDense (Opens.grothendieckTopology H.X.carrier) where
  is_cover U x hx := by
    obtain ⟨c, hc, h, _⟩ := chartAround (H := H) x U ⊤ hx trivial
    exact ⟨_, homOfLE h, ⟨⟨c, 𝟙 _, homOfLE h, Category.id_comp _⟩⟩, hc⟩

private local instance smoothFull (H : Situation.{u}) :
    (smoothBasis H).IsLocallyFull (Opens.grothendieckTopology H.X.carrier) where
  functorPushforward_imageSieve_mem {a b} f x hx := by
    obtain ⟨c, hc, h, hv⟩ := chartAround (H := H) x a.U.1 (a.V.1 ⊓ b.V.1)
      hx ⟨a.over hx, b.over (leOfHom f hx)⟩
    let g : c ⟶ a := homOfLE ⟨h, hv.trans inf_le_left⟩
    let i : c ⟶ b := homOfLE ⟨h.trans (leOfHom f), hv.trans inf_le_right⟩
    exact ⟨_, (smoothBasis H).map g, ⟨c, g, 𝟙 _, ⟨i, rfl⟩, (Category.id_comp _).symm⟩, hc⟩

private theorem smooth_ext {V : Type*} [Category* V] {P Q : TopCat.Sheaf V H.X.carrier}
    {f g : P ⟶ Q} (h : ∀ c : Chart H, f.hom.app (op c.U.1) = g.hom.app (op c.U.1)) : f = g := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := smoothBasis H) (ℱ' := Q)).symm.injective
  exact NatTrans.ext (funext fun c ↦ h c.unop)

/-- Glue a degreewise comparison and the commutation squares for the differentials
on the basis of affine pairs. -/
private theorem glueComparison {V : Type*} [Category* V] [HasZeroMorphisms V]
    (P Q : CochainComplex (TopCat.Sheaf V H.X.carrier) ℕ)
    (e : ∀ (c : Chart H) (k : ℕ), (P.X k).obj.obj (op c.U.1) ≅ (Q.X k).obj.obj (op c.U.1))
    (hn : ∀ {a b : Chart H} (f : a ⟶ b) (k : ℕ),
      (P.X k).obj.map ((smoothBasis H).map f).op ≫ (e a k).hom =
        (e b k).hom ≫ (Q.X k).obj.map ((smoothBasis H).map f).op)
    (hd : ∀ (c : Chart H) i j, (e c i).hom ≫ (Q.d i j).hom.app (op c.U.1) =
      (P.d i j).hom.app (op c.U.1) ≫ (e c j).hom) :
    ∃ t : P ≅ Q, ∀ c : Chart H, ∀ k, (t.hom.f k).hom.app (op c.U.1) = (e c k).hom := by
  let r (k : ℕ) : (smoothBasis H).op ⋙ (P.X k).obj ≅ (smoothBasis H).op ⋙ (Q.X k).obj :=
    NatIso.ofComponents (fun a ↦ e a.unop k) (fun f ↦ hn f.unop k)
  let v (k : ℕ) : P.X k ≅ Q.X k :=
    Functor.IsCoverDense.sheafIso (G := smoothBasis H) (r k)
  have h (c : Chart H) (k : ℕ) : (v k).hom.hom.app (op c.U.1) = (e c k).hom :=
    NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := smoothBasis H)
      (ℱ' := Q.X k) (r k).hom) (op c)
  refine ⟨HomologicalComplex.Hom.isoOfComponents v ?_, h⟩
  intro i j _
  apply smooth_ext (H := H)
  intro c
  change (v i).hom.hom.app _ ≫ (Q.d i j).hom.app _ =
    (P.d i j).hom.app _ ≫ (v j).hom.hom.app _
  rw [h, h]
  exact hd c i j

private def constTowerIso {V : Type*} [Category* V] (T : ℕᵒᵖ ⥤ V)
    (h : ∀ n : ℕ, IsIso (T.map (homOfLE (Nat.zero_le n)).op)) :
    T ≅ (Functor.const _).obj (T.obj (op 0)) :=
  NatIso.ofComponents (fun i ↦ asIso (T.map (homOfLE (Nat.zero_le i.unop)).op)) (by
    intro i j f
    dsimp only [asIso_hom, Functor.const_obj_map]
    exact (T.map_comp f (homOfLE (Nat.zero_le j.unop)).op).symm.trans
      (Category.comp_id (T.map (homOfLE (Nat.zero_le i.unop)).op)).symm)

private def stableLimit {V : Type*} [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
    (T : ℕᵒᵖ ⥤ V) (h : ∀ n : ℕ, IsIso (T.map (homOfLE (Nat.zero_le n)).op)) :
    limit T ≅ T.obj (op 0) :=
  lim.mapIso (constTowerIso T h) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso (isLimitConstCone ℕᵒᵖ (T.obj (op 0)))

variable [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
  {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
  (K : TwistedDeRham conn)

private def atZero (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (K : TwistedDeRham conn) (c : Chart H) :=
  D.chartIso F (selfChart c) 0 ≪≫ (e.localIso (selfChart c) K).choose

private theorem atZero_read (c : Chart H) (k : ℕ) (m) (z : Fin k → ((selfChart c).P.fiber 0).B) :
    let a := selfChart c
    let x := (D.chartIso F a 0).inv.f k (localForm F a 0 k m z)
    (atZero e D K c).hom.f k x = (K.sections c k).symm
      (c.monomial M (e.value a m) ((a.P.fiber 0).augmentation ∘ z)) := by
  intro a x
  have h := (e.localIso a K).choose_spec k m z
  have hh := (K.sections c k).toEquiv.eq_symm_apply.mpr h
  let v := HomologicalComplex.Hom.isoApp (D.chartIso F a 0) k
  exact (congrArg ((e.localIso a K).choose.hom.f k)
    (ConcreteCategory.congr_hom v.inv_hom_id (localForm F a 0 k m z))).trans hh

private theorem atZero_natural {a b : Chart H} (f : a ⟶ b) (k : ℕ) :
    let P := ((D.diagram.obj F).obj (op 0)).X k
    P.obj.map ((smoothBasis H).map f).op ≫ (atZero e D K a).hom.f k =
      (atZero e D K b).hom.f k ≫ (K.complex.X k).obj.map ((smoothBasis H).map f).op := by
  intro P
  let x := selfChart a
  let y := selfChart b
  have hu : a.U.1 ≤ b.U.1 := (leOfHom f).1
  have hy : x.ambient.opensRange ≤ y.ambient.opensRange := by
    have : IsOpenImmersion a.U.2.fromSpec := a.U.2.isOpenImmersion_fromSpec
    have : IsOpenImmersion b.U.2.fromSpec := b.U.2.isOpenImmersion_fromSpec
    change a.U.2.fromSpec.opensRange ≤ b.U.2.fromSpec.opensRange
    rw [a.U.2.opensRange_fromSpec, b.U.2.opensRange_fromSpec]
    exact hu
  obtain ⟨g, hg⟩ := (existsUnique_levelRestriction x y (leOfHom f).2 hy 0 0 le_rfl).exists
  let v := HomologicalComplex.Hom.isoApp (D.chartIso F y 0) k
  apply (cancel_epi v.inv).mp
  apply AddCommGrpCat.hom_ext
  apply localComplex_addHom_ext
  intro m z
  let n := ((coefficients H).obj F).map g.op m
  let w := (D.chartIso F y 0).inv.f k (localForm F y 0 k m z)
  let w' := (D.chartIso F x 0).inv.f k (localForm F x 0 k n (g.ring ∘ z))
  have h : P.obj.map (homOfLE hu).op w = w' := by
    have ht := D.laws.restrict_form F x y (le_refl 0) g hg k m z
    let i := HomologicalComplex.Hom.isoApp (D.chartIso F x 0) k
    have hid := congrArg (fun q ↦ ((HomologicalComplex.Hom.f q k).hom.app (op y.U.1)) w)
      ((D.diagram.obj F).map_id (op 0))
    have hv : i.hom (P.obj.map (homOfLE hu).op w) = localForm F x 0 k n (g.ring ∘ z) :=
      (congrArg i.hom (congrArg (P.obj.map (homOfLE hu).op) hid.symm)).trans ht
    exact (ConcreteCategory.congr_hom i.hom_inv_id _).symm.trans (congrArg i.inv hv)
  change (atZero e D K a).hom.f k (P.obj.map (homOfLE hu).op w) =
    (K.complex.X k).obj.map (homOfLE hu).op ((atZero e D K b).hom.f k w)
  rw [h]
  refine (atZero_read e D K a k n (g.ring ∘ z)).trans ?_
  refine Eq.trans ?_ (congrArg ((K.complex.X k).obj.map (homOfLE hu).op)
    (atZero_read e D K b k m z)).symm
  apply (K.sections a k).injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrArg₂ (a.monomial M (k := k)) (e.laws.restrict g m)
    (funext fun i ↦ g.aug_comm (z i))).trans
      (K.laws.restrict (a := a) (b := b) hu (leOfHom f).2 k (e.value y m)
        ((y.P.fiber 0).augmentation ∘ z)).symm

private theorem atZero_iso :
    ∃ t : (D.diagram.obj F).obj (op 0) ≅ K.complex,
      ∀ c : Chart H, ∀ k, (t.hom.f k).hom.app (op c.U.1) = (atZero e D K c).hom.f k :=
  glueComparison (H := H) _ _ (fun c k ↦ HomologicalComplex.Hom.isoApp (atZero e D K c) k)
    (fun f k ↦ atZero_natural e D K f k) (fun c i j ↦ (atZero e D K c).hom.comm i j)

end
section

attribute [local instance] chartPreorder

private theorem linearChartIso
    {P Q : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ}
    (t : (forgetLinearComplex H).obj P ≅ (forgetLinearComplex H).obj Q)
    (h : ∀ (c : Chart H) (k : ℕ) (r : Γ(H.S.scheme, ⊤))
        (m : (P.X k).obj.obj (op c.U.1)),
      (t.hom.f k).hom.app (op c.U.1) (r • m) =
        r • (show (Q.X k).obj.obj (op c.U.1) from (t.hom.f k).hom.app (op c.U.1) m)) :
    Nonempty (P ≅ Q) := by
  let v (c : Chart H) (k : ℕ) : (P.X k).obj.obj (op c.U.1) ≅ (Q.X k).obj.obj (op c.U.1) :=
    let i := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op c.U.1)).mapIso
      (HomologicalComplex.Hom.isoApp t k))
    LinearEquiv.toModuleIso (R := Γ(H.S.scheme, ⊤)) {
      toFun := i.hom
      invFun := i.inv
      left_inv := fun m ↦ ConcreteCategory.congr_hom i.hom_inv_id m
      right_inv := fun m ↦ ConcreteCategory.congr_hom i.inv_hom_id m
      map_add' := fun x y ↦ i.hom.hom.map_add x y
      map_smul' := h c k }
  refine ⟨(glueComparison (H := H) P Q v ?_ ?_).choose⟩
  · intro a b f k
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun m ↦ ConcreteCategory.congr_hom
      ((t.hom.f k).hom.naturality ((smoothBasis H).map f).op) m
  · intro c i j
    apply ModuleCat.hom_ext
    have he := NatTrans.congr_app (congrArg (sheafToPresheaf _ _).map (t.hom.comm i j)) (op c.U.1)
    exact LinearMap.ext fun m ↦ ConcreteCategory.congr_hom he m

private theorem linearStable [Smooth H.f] {F : Crystal H} {D : TensorTower (selfEmbedding H)}
    (L : LinearRealization D F) : Nonempty (limit L.levels ≅ L.levels.obj (op 0)) := by
  obtain ⟨i, _⟩ := L.laws.tensor
  refine ⟨stableLimit _ (fun r ↦ ?_)⟩
  let f := (homOfLE (Nat.zero_le r)).op
  have : IsIso ((D.diagram.obj F).map f) := D.self_reduction F r
  have : (forgetLinearComplex H).ReflectsIsomorphisms := by
    unfold forgetLinearComplex
    infer_instance
  have : IsIso ((L.levels ⋙ forgetLinearComplex H).map f ≫ i.hom.app (op 0)) := by
    rw [i.hom.naturality]
    dsimp only [Functor.comp_map]
    infer_instance
  have hf : IsIso ((L.levels ⋙ forgetLinearComplex H).map f) :=
    IsIso.of_isIso_comp_right _ (i.hom.app (op 0))
  have : IsIso ((forgetLinearComplex H).map (L.levels.map f)) := hf
  exact isIso_of_reflects_iso (L.levels.map f) (forgetLinearComplex H)

private theorem linearOfForms {R : Type*} [CommRing R] {P Q : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (k : ℕ)
    (v : (localComplex F c 0).X k ≃+ P) (t : P →+ Q) (r : R)
    (h : ∀ m z, t (r • v (localForm F c 0 k m z)) = r • t (v (localForm F c 0 k m z))) :
    ∀ m, t (r • m) = r • t m := by
  have he : (t.comp (DistribSMul.toAddMonoidHom P r)).comp v.toAddMonoidHom =
      ((DistribSMul.toAddMonoidHom Q r).comp t).comp v.toAddMonoidHom :=
    localComplex_addHom_ext F c 0 k _ _ h
  intro m
  obtain ⟨x, rfl⟩ := v.surjective m
  exact DFunLike.congr_fun he x

private def linearReader {P : Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))}
    {Q : TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier}
    (i : (sheafCompose JX (forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat)).obj P ≅
      (sheafCompose JX AddCommGrpCat.uliftFunctor.{u+1,u}).obj Q)
    (U : H.X.Opens) : Q.obj.obj (op U) ≃+ P.obj.obj (op U) :=
  let a := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).mapIso i)
  AddEquiv.ulift.symm.trans a.symm.addCommGroupIsoToAddEquiv

private theorem linearAtZero [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (L : LinearRealization D F) (K : TwistedDeRham conn)
    (C : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
    (hC : IsLinearDeRham K C) :
    Nonempty (L.levels.obj (op 0) ≅ C) := by
  obtain ⟨i, hi⟩ := L.laws.tensor
  obtain ⟨j, hj⟩ := hC
  obtain ⟨t, ht⟩ := atZero_iso e D K
  let P := L.levels.obj (op 0)
  let Q := (D.diagram.obj F).obj (op 0)
  let u : (forgetLinearComplex H).obj P ≅ (liftAbelianComplex H).obj Q := i.app (op 0)
  let b := u ≪≫ (liftAbelianComplex H).mapIso t ≪≫ j.symm
  apply linearChartIso b
  intro c k r
  let d := selfChart c
  let v := linearReader (H := H) (P := P.X k) (Q := Q.X k)
    (HomologicalComplex.Hom.isoApp u k) c.U.1
  let w := linearReader (H := H) (P := C.X k) (Q := K.complex.X k)
    (HomologicalComplex.Hom.isoApp j k) c.U.1
  let x := (HomologicalComplex.Hom.isoApp (D.chartIso F d 0) k).symm.addCommGroupIsoToAddEquiv
  let g : (P.X k).obj.obj (op c.U.1) →+ (C.X k).obj.obj (op c.U.1) :=
    ((b.hom.f k).hom.app (op c.U.1)).hom
  have hg (m) (z : Fin k → (d.P.fiber 0).B) :
      g (v (x (localForm F d 0 k m z))) = w ((K.sections c k).symm
        (c.monomial M (e.value d m) ((d.P.fiber 0).augmentation ∘ z))) := by
    let y : (Q.X k).obj.obj (op c.U.1) := x (localForm F d 0 k m z)
    change w ((t.hom.f k).hom.app (op c.U.1) (v.symm (v y))) = _
    exact congrArg w (((congrArg ((t.hom.f k).hom.app (op c.U.1)) (v.symm_apply_apply y)).trans
      (ConcreteCategory.congr_hom (ht c k) y)).trans (atZero_read e D K c k m z))
  apply linearOfForms F d k (x.trans v) g r
  intro m z
  let a := H.S.scheme.presheaf.map (homOfLE (show c.V.1 ≤ ⊤ from le_top)).op r
  let s : (rings H).obj (op (d.level 0)) := algebraMap d.A (d.P.fiber 0).B a
  have hs : e.value d (s • m) = algebraMap c.A c.base.R a • (show c.sections M from e.value d m) :=
    (e.laws.scalar d _ m).trans (congrArg (fun q : c.base.R ↦ q • (show c.sections M from e.value d m))
      ((d.P.fiber 0).augmentation.commutes a))
  refine (congrArg g (hi d 0 k r m z).symm).trans ((hg (s • m) z).trans ?_)
  rw [hs]
  exact (hj c k r (e.value d m) ((d.P.fiber 0).augmentation ∘ z)).trans
    (congrArg (fun y : (C.X k).obj.obj (op c.U.1) ↦ r • y) (hg m z).symm)

end

/-- The linear tower at the self-embedding is constant up to isomorphism.
At zero the comparison respects the specified scalar action on forms. -/
public theorem selfForms [Smooth H.f] {M : H.X.Modules} {conn : ZariskiConnection M}
    {F : Crystal H} (e : Association F M conn) (D : TensorTower (selfEmbedding H))
    (L : LinearRealization D F) (K : TwistedDeRham conn)
    (C : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
    (hC : IsLinearDeRham K C) :
    Nonempty (limit L.levels ≅ C) :=
  ⟨(linearStable L).some ≪≫ (linearAtZero e D L K C hC).some⟩

end Masullo.GlobalCris.ADIVComparison
