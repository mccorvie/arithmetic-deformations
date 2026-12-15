module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Projection
import Masullo.GeneralBases.Sec6_Imports

/-! # Evaluation of linear crystalline forms on a self-embedding

The proof adapts the envelope and slice comparison of GB Sec6 to
the explicit sheaf pushforward. In particular it uses the two edges
of the augmented Čech complex on each framed open. These arguments
are private in GB Sec6, whose exported comparison ends in a functor
with no public computation rule. Here we compute the image after
inclusion in the unbounded derived category.
-/

noncomputable section
namespace Masullo.GlobalCris.ADIVComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u
variable {H : Situation.{u}}
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology H.X.carrier
open TopologicalSpace
open Masullo.ADIV.CoefficientReduction
attribute [local instance] closedPush_right closedPush_inj
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance] HasDerivedCategory.standard hasModuleSheafify hasZariskiModuleSheafify
  enoughModuleInjectives enoughZariskiModuleInjectives

section

open TopologicalSpace

variable {X : TopCat.{u}} {V : Type*} [Category* V] [Abelian V]
local notation "J" => Opens.grothendieckTopology X

private theorem localW {P Q : (Opens X)ᵒᵖ ⥤ V} (f : P ⟶ Q)
    (h : ∀ U : Opens X, ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧ IsIso (f.app (op W))) :
    (J).W f := by
  let B : ObjectProperty (Opens X) := fun W ↦ IsIso (f.app (op W))
  have : B.ι.IsCoverDense J := by
    constructor
    intro U x hx
    obtain ⟨W, hxW, hW, hi⟩ := h U x hx
    exact ⟨W, homOfLE hW, ⟨⟨⟨W, hi⟩, 𝟙 _, homOfLE hW, Category.id_comp _⟩⟩, hxW⟩
  let r := Functor.whiskerLeft B.ι.op f
  have : IsIso r := (NatTrans.isIso_iff_isIso_app r).2 (fun W ↦ W.unop.property)
  intro Z hZ
  let T : Sheaf J V := ⟨Z, hZ⟩
  let e (A : (Opens X)ᵒᵖ ⥤ V) :=
    Functor.IsCoverDense.restrictHomEquivHom (G := B.ι) (ℱ := A) (ℱ' := T)
  constructor
  · intro i j hij
    exact (e Q).symm.injective ((cancel_epi r).1 (congrArg (e P).symm hij))
  · intro i
    refine ⟨e Q (inv r ≫ (e P).symm i), (e P).symm.injective ?_⟩
    change r ≫ (e Q).symm (e Q _) = _
    rw [Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]

variable [HasSheafify (Opens.grothendieckTopology X) V]

private def LocallyQuasiIso {P Q : CochainComplex (Sheaf J V) ℕ} (f : P ⟶ Q) : Prop :=
  ∀ U : Opens X, ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ W ≤ U ∧
    QuasiIso (((sheafToPresheaf J V ⋙ (evaluation _ _).obj (op W)).mapHomologicalComplex upN).map f)

private theorem localQuasiIso {P Q : CochainComplex (Sheaf J V) ℕ} (f : P ⟶ Q)
    (h : LocallyQuasiIso f) : QuasiIso f := by
  let F := sheafToPresheaf J V
  let G := presheafToSheaf J V
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J V).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  let g := (F.mapHomologicalComplex upN).map f
  have hi (i : ℕ) : (J).W (HomologicalComplex.homologyMap g i) := by
    apply localW
    intro U x hx
    obtain ⟨W, hxW, hW, he⟩ := h U x hx
    refine ⟨W, hxW, hW, ?_⟩
    let E := (evaluation _ V).obj (op W)
    let s := (HomologicalComplex.shortComplexFunctor _ upN i).map g
    exact ((MorphismProperty.isomorphisms V).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso E)).app (Arrow.mk s))).1
          ((ShortComplex.quasiIso_iff _).1 ((quasiIsoAt_iff _ i).1 (he.quasiIsoAt i)))
  have hg : QuasiIso ((G.mapHomologicalComplex upN).map g) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff, ShortComplex.quasiIso_iff]
    let s := (HomologicalComplex.shortComplexFunctor _ upN i).map g
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso G)).app (Arrow.mk s))).2
          ((GrothendieckTopology.W_iff _ _).1 (hi i))
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (u.app P) (u.app Q)
    (u.hom.naturality f).symm)).1 hg

end

section

open Stacks.DerivedIndexing HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns

variable {A V : Type*} [Category* A] [Abelian A] [Category* V] [Abelian V]

private theorem derived_map_iso {G K : CochainComplex V ℕ} (f : G ⟶ K) [QuasiIso f] :
    IsIso ((extendPlus V).map f) := by
  have h : IsIso (DerivedCategory.Plus.ι.map ((extendPlus V).map f)) := by
    change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat))
    have := (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).2 inferInstance
    infer_instance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

end

/-- Generators of the crystalline de Rham complex on a basis object. -/
private def basisForm (F : Crystal H) (T : Object H)
    [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ)
    (m : ((coefficients H).obj F).obj (op T)) (b : Fin k → T.D.B) :
    ((fixedCrystal F T.chart).deRhamComplex T.D).X k :=
  m ⊗ₜ[T.D.B] T.D.wedge (fun i ↦ T.D.d (b i))

/-- A realization of the crystalline de Rham complex. The section
identifications commute with the covariant differential and with restriction
of exact exterior monomials, including changes of the base chart. -/
private structure FormsRead {W : Type*} [Category* W] [Abelian W] [HasSheafify (zariski H) W]
    (U : W ⥤ AddCommGrpCat.{u+1}) (F : Crystal H)
    (K : CochainComplex (Sheaf (zariski H) W) ℕ) where
  read (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) :
    ((fixedCrystal F T.chart).deRhamComplex T.D).X k ≃+ U.obj ((K.X k).obj.obj (op T))
  differential (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) (x) :
    read T (k+1) (((fixedCrystal F T.chart).deRhamComplex T.D).d k (k+1) x) =
      U.map ((K.d k (k+1)).hom.app (op T)) (read T k x)
  restrict {T T' : Object H} [Algebra.FiniteType T.chart.A T.chart.base.R]
      [Algebra.FiniteType T'.chart.A T'.chart.base.R] (f : T ⟶ T') (k : ℕ) (m) (b) :
    U.map ((K.X k).obj.map f.op) (read T' k (basisForm F T' k m b)) =
      read T k (basisForm F T k (((coefficients H).obj F).map f.op m) (f.ring ∘ b))

section
open HomologicalComplex Stacks.DerivedIndexing
variable (V : Type*) [Category* V] [Abelian V]

/-- Put a tower of complexes in the diagram category before deriving its limit. -/
private def towerDegrees : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ CochainComplex (ℕᵒᵖ ⥤ V) ℕ where
  obj D := {
    X i := D ⋙ eval _ upN i
    d i j := { app n := (D.obj n).d i j
               naturality := fun _ _ f ↦ (D.map f).comm i j }
    shape i j h := NatTrans.ext (funext fun n ↦ (D.obj n).shape i j h)
    d_comp_d' i j k _ _ := NatTrans.ext (funext fun n ↦ (D.obj n).d_comp_d i j k) }
  map f := {
    f i := Functor.whiskerRight f (eval _ upN i)
    comm' i j _ := NatTrans.ext (funext fun n ↦ (f.app n).comm i j) }
  map_id _ := HomologicalComplex.hom_ext _ _ (fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))
  map_comp _ _ := HomologicalComplex.hom_ext _ _ (fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))

variable [HasLimitsOfShape ℕᵒᵖ V]

private def towerLimitIso : (lim : (ℕᵒᵖ ⥤ CochainComplex V ℕ) ⥤ _) ≅
    towerDegrees V ⋙ lim.mapHomologicalComplex upN := by
  let e (D : ℕᵒᵖ ⥤ CochainComplex V ℕ) (i : ℕ) := preservesLimitIso (eval V upN i) D
  refine NatIso.ofComponents (fun D ↦ Hom.isoOfComponents (e D) ?_) ?_
  · intro i j _
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc (eval V upN i) D, Category.assoc,
      preservesLimitIso_hom_π (eval V upN j) D]
    exact (limit.π D n).comm i j
  · intro D D' f
    apply HomologicalComplex.hom_ext
    intro i
    exact (preservesLimitNatIso (J := ℕᵒᵖ) (eval V upN i)).hom.naturality f


end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- For coefficients in A-modules, the section identification also
transports the base scalar action on exact exterior monomials. -/
private def ReadsLinearly (F : Crystal H)
    (K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ) : Prop :=
  ∃ e : FormsRead (forget₂ _ AddCommGrpCat.{u+1}) F K,
    ∀ (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R] (k : ℕ) (a : Γ(H.S.scheme, ⊤)) m b,
      let r : (rings H).obj (op T) := algebraMap T.chart.A T.D.B
        (H.S.scheme.presheaf.map (homOfLE le_top).op a)
      e.read T k (basisForm F T k (r • m) b) =
        a • (show (K.X k).obj.obj (op T) from e.read T k (basisForm F T k m b))

private def OnFrames (E : Embedding H)
    {K L : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ} (f : K ⟶ L) : Prop :=
  ∀ c : EmbeddedChart E, c.V.1 = ⊤ → Nonempty c.P.Frame →
    QuasiIso (((sheafToPresheaf JX _ ⋙ (evaluation _ _).obj (op c.U.1)).mapHomologicalComplex upN).map f)

private theorem OnFrames.quasiIso [IsAffine H.S.scheme] {E : Embedding H}
    {K L : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ} {f : K ⟶ L}
    (h : OnFrames E f) : QuasiIso f := by
  apply localQuasiIso
  intro U x hx
  obtain ⟨c, hx', hu, hc, hf⟩ := framed_chart_within E ⟨⊤, isAffineOpen_top _⟩ U x hx trivial
  exact ⟨c.U.1, hx', hu, h c hc hf⟩

section
open BasisComplex
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]

private theorem reads_linear (F : Crystal H) : ReadsLinearly F (linear F) := by
  refine ⟨{ read := fun T _ k ↦ linearRead F T k
            differential := fun T _ k x ↦ linearRead_d F T k x
            restrict := fun {_ _} _ _ f k m b ↦ linearRead_restrict F f k m b }, ?_⟩
  intro T _ k a m b
  exact linearRead_scalar F T k a m b


end

section
open TopologicalSpace
attribute [local instance] sheafCompose_preservesZero
section
variable {W : Type*} [Category* W] [Abelian W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  {U : W ⥤ AddCommGrpCat.{u+1}} [U.Additive] [GrothendieckTopology.HasSheafCompose (Opens.grothendieckTopology H.X.carrier) U]
  {E : Embedding H} {F : Crystal H} {D : TensorTower E}
  {C : ℕᵒᵖ ⥤ CochainComplex (Sheaf (Opens.grothendieckTopology H.X.carrier) W) ℕ}
  {K : CochainComplex (Sheaf (zariski H) W) ℕ}
variable (t : C ⋙ (sheafCompose (Opens.grothendieckTopology H.X.carrier) U).mapHomologicalComplex upN ≅ D.diagram.obj F ⋙ liftAbelianComplex H)


private def towerRead (a : EmbeddedChart E) (n k : ℕ) :
    (localComplex F a n).X k ≃+ U.obj (((C.obj (op n)).X k).obj.obj (op a.U.1)) :=
  let i := (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op a.U.1)).mapIso
    (HomologicalComplex.Hom.isoApp (t.app (op n)) k)
  let j := (HomologicalComplex.eval _ upN k).mapIso (D.chartIso F a n)
  (j.symm.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift.symm).trans i.symm.addCommGroupIsoToAddEquiv

private theorem towerRead_d (a : EmbeddedChart E) (n k : ℕ) (x : (localComplex F a n).X k) :
    towerRead t a n (k+1) ((localComplex F a n).d k (k+1) x) =
      U.map (((C.obj (op n)).d k (k+1)).hom.app (op a.U.1)) (towerRead t a n k x) := by
  let j := (D.chartIso F a n).inv
  let f := t.inv.app (op n)
  have hj := ConcreteCategory.congr_hom (j.comm k (k+1)) x
  have hf := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (sheafToPresheaf _ _).map (f.comm k (k+1))) (op a.U.1)) (ULift.up (j.f k x))
  exact (congrArg (fun y ↦ (f.f (k+1)).hom.app (op a.U.1) (ULift.up y)) hj.symm).trans hf.symm

private theorem towerRead_restrict (a b : EmbeddedChart E) {r s : ℕ} (h : r ≤ s)
    (f : a.level r ⟶ b.level s)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r)
    (k : ℕ) (m) (z) :
    U.map (((C.obj (op r)).X k).obj.map (homOfLE f.openLE).op)
      (U.map (((C.map (homOfLE h).op).f k).hom.app (op b.U.1))
        (towerRead t b s k (localForm F b s k m z))) =
      towerRead t a r k (localForm F a r k (((coefficients H).obj F).map f.op m) (f.ring ∘ z)) := by
  let x := (D.chartIso F b s).inv.f k (localForm F b s k m z)
  let g := (homOfLE h).op
  let l := (homOfLE f.openLE).op
  let j := (D.diagram.obj F).map g
  let u := ((t.inv.app (op r)).f k).hom
  have ht := NatTrans.congr_app (congrArg (fun v ↦ (v.f k).hom) (t.inv.naturality g)) (op b.U.1)
  have hx := ConcreteCategory.congr_hom ht (ULift.up x)
  have hu := ConcreteCategory.congr_hom (u.naturality l) (ULift.up ((j.f k).hom.app (op b.U.1) x))
  let q := ((HomologicalComplex.eval _ upN k).mapIso (D.chartIso F a r)).addCommGroupIsoToAddEquiv
  have he := q.eq_symm_apply.mpr (D.laws.restrict_form F a b h f hf k m z)
  exact (congrArg (U.map (((C.obj (op r)).X k).obj.map l)) hx.symm).trans
    (hu.symm.trans (congrArg (fun y ↦ u.app (op a.U.1) (ULift.up y)) he))

private theorem towerRead_ext [U.Faithful] (a : EmbeddedChart E) (n k : ℕ) {B : W}
    {f g : ((C.obj (op n)).X k).obj.obj (op a.U.1) ⟶ B}
    (h : ∀ m z, U.map f (towerRead t a n k (localForm F a n k m z)) =
      U.map g (towerRead t a n k (localForm F a n k m z))) : f = g := by
  let w := towerRead t a n k
  have he := localComplex_addHom_ext F a n k ((U.map f).hom.comp w.toAddMonoidHom)
    ((U.map g).hom.comp w.toAddMonoidHom) h
  apply U.map_injective
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨y, rfl⟩ := w.surjective x
  exact DFunLike.congr_fun he y

variable (P : Sheaf (zariski H) W ⥤ ℕᵒᵖ ⥤ Sheaf (Opens.grothendieckTopology H.X.carrier) W) [P.Additive]
private def valueIso (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) W ⋙ (evaluation _ _).obj (op a.U.1)) ≅
    sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a))
    (a : EmbeddedChart E) (n k : ℕ) :
    ((P.obj (K.X k)).obj (op n)).obj.obj (op a.U.1) ≅ (K.X k).obj.obj (op (a.level n)) :=
  ((b a).app (K.X k)).app (op n)

private local instance levelFinite (a : EmbeddedChart E) (n : ℕ) :
    Algebra.FiniteType (a.level n).chart.A (a.level n).chart.base.R := a.finiteType

private theorem towerComparison [U.Faithful] (e : FormsRead U F K)
    (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) W ⋙ (evaluation _ _).obj (op a.U.1)) ≅
    sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a))
    (hb : ∀ (Y : Sheaf (zariski H) W) (a d : EmbeddedChart E) (hv : a.V.1 ≤ d.V.1)
        (hu : a.U.1 ≤ d.U.1) (n : ℕ),
        ((P.obj Y).obj (op n)).obj.map (homOfLE hu).op ≫ ((b a).hom.app Y).app (op n) =
          ((b d).hom.app Y).app (op n) ≫ Y.obj.map
            (envelope_restriction a d hv hu (le_refl n)).choose.op)
    (v : ∀ (a : EmbeddedChart E) (n k : ℕ),
      (((C.obj (op n)).X k).obj.obj (op a.U.1)) ≅ ((K.X k).obj.obj (op (a.level n))))
    (hv : ∀ (a : EmbeddedChart E) n k x,
      U.map (v a n k).hom (towerRead t a n k x) = e.read (a.level n) k x) :
    ∃ i : (towerDegrees (Sheaf (Opens.grothendieckTopology H.X.carrier) W)).obj C ≅ (P.mapHomologicalComplex upN).obj K,
      ∀ (a : EmbeddedChart E) n k x,
        U.map (((i.hom.f k).app (op n)).hom.app (op a.U.1) ≫ ((b a).hom.app (K.X k)).app (op n))
          (towerRead t a n k x) = e.read (a.level n) k x := by
  let w (a : EmbeddedChart E) (n : ℕᵒᵖ) k :=
    v a n.unop k ≪≫ (valueIso (K := K) P b a n.unop k).symm
  have hw (a : EmbeddedChart E) (n : ℕᵒᵖ) k :
      (w a n k).hom ≫ ((b a).hom.app (K.X k)).app n = (v a n.unop k).hom :=
    (Category.assoc _ _ _).trans ((congrArg ((v a n.unop k).hom ≫ ·)
      (valueIso (K := K) P b a n.unop k).inv_hom_id).trans (Category.comp_id _))
  have hr (a d : EmbeddedChart E) {r s : ℕ} (h : r ≤ s) (f : a.level r ⟶ d.level s)
      (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ d.toAmbient s = a.toAmbient r) (k : ℕ) :
      ((C.map (homOfLE h).op).f k).hom.app (op d.U.1) ≫
        ((C.obj (op r)).X k).obj.map (homOfLE f.openLE).op ≫ (v a r k).hom =
      (v d s k).hom ≫ (K.X k).obj.map f.op := by
    apply towerRead_ext t d s k
    intro m z
    erw [U.map_comp, U.map_comp, U.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, towerRead_restrict t a d h f hf, hv, hv]
    exact (e.restrict f k m z).symm
  obtain ⟨i, hi⟩ := Envelope.glue E ((towerDegrees _).obj C) ((P.mapHomologicalComplex upN).obj K) w
    (by
      intro a d hv hu n k
      apply (cancel_mono (((b a).hom.app (K.X k)).app n)).mp
      erw [Category.assoc, hw, Category.assoc, hb (K.X k) a d hv hu n.unop, ← Category.assoc, hw]
      have h := hr a d le_rfl (envelope_restriction a d hv hu (le_refl n.unop)).choose
        (envelope_restriction a d hv hu (le_refl n.unop)).choose_spec.1 k
      have hi : (homOfLE (le_refl n.unop)).op = 𝟙 n := rfl
      erw [hi, C.map_id, HomologicalComplex.id_f, Category.id_comp] at h
      exact h)
    (by
      intro a n m g k
      apply (cancel_mono (((b a).hom.app (K.X k)).app m)).mp
      erw [Category.assoc, hw, Category.assoc, ((b a).hom.app (K.X k)).naturality g,
        ← Category.assoc, hw]
      have h := hr a a (leOfHom g.unop) (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose
        (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose_spec.1 k
      have hi : (homOfLE (le_refl a.U.1)).op = 𝟙 (op a.U.1) := rfl
      erw [hi, CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)
    (by
      intro a n k
      apply (cancel_mono (((b a).hom.app (K.X (k+1))).app n)).mp
      have h := NatTrans.congr_app ((b a).hom.naturality (K.d k (k+1))) n
      simp only [NatTrans.comp_app] at h
      erw [Category.assoc, h, ← Category.assoc, hw, Category.assoc, hw]
      apply towerRead_ext t a n.unop k
      intro m z
      erw [U.map_comp, U.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hv]
      exact (e.differential (a.level n.unop) k _).symm.trans
        ((hv _ _ _ _).symm.trans (congrArg (U.map (v a n.unop (k+1)).hom)
          (towerRead_d t a n.unop k _))))
  refine ⟨i, fun a n k x ↦ ?_⟩
  erw [hi, hw]
  exact hv a n k x

end
end
section
attribute [local instance] BasisComplex.finiteType ModuleCat.hasLimitsOfShape
variable {A : Type u} [CommRing A] {E : Embedding H}

private theorem tensor_step (c : EmbeddedChart E) (n : ℕ) :
    ∃ f : c.level n ⟶ c.level (n + 1), Function.Surjective f.ring ∧
      Spec.map (CommRingCat.ofHom f.ring) ≫ c.toAmbient (n + 1) = c.toAmbient n := by
  let f : c.level n ⟶ c.level (n+1) := c.toChart.fixed.map (c.P.exists_fiberArrow n).choose.op
  have he : f.ring = c.P.ringStep n := (c.P.exists_fiberArrow n).choose_spec
  refine ⟨f, ?_, ?_⟩
  · rw [he]
    exact Ideal.Quotient.factor_surjective (c.P.filtration.anti (Nat.le_succ (n+1)))
  · have h : f.ring.comp (c.P.parameterMap (n+1)) = c.P.parameterMap n := by
      rw [he]
      exact RingHom.ext fun _ ↦ rfl
    unfold EmbeddedChart.toAmbient
    erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    rfl

private theorem step_surjective (a : EmbeddedChart E) (n : ℕ) :
    Function.Surjective (((Envelope.tower a).map (homOfLE (Nat.le_succ n)).op).unop.ring) := by
  obtain ⟨f, hf, he⟩ := tensor_step a n
  have eq : ((Envelope.tower a).map (homOfLE (Nat.le_succ n)).op).unop = f :=
    (envelope_restriction a a le_rfl le_rfl (Nat.le_succ n)).unique
      (envelope_restriction a a le_rfl le_rfl (Nat.le_succ n)).choose_spec.1 he
  rw [eq]
  exact hf

private theorem step_epi (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring)) (n : ℕ) :
    Epi (T.map (homOfLE (Nat.le_succ n)).op) := by
  let f := (T.map (homOfLE (Nat.le_succ n)).op).unop
  have : Mono f := by
    constructor
    intro Z b c h
    apply Hom.ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hT n x
    exact congrArg (fun g ↦ g.ring y) h
  exact inferInstanceAs (Epi f.op)

variable [LocallyOfFiniteType H.f]
private theorem form_surjective (F : Crystal H) (k : ℕ) {T Y : Object H}
    (f : Y ⟶ T) (hf : Function.Surjective f.ring) :
    Function.Surjective ((BasisComplex.restrict F f).f k) := by
  let g := (BasisComplex.restrict F f).f k
  let q := QuotientAddGroup.mk' g.hom.range
  have hq : q = 0 := by
    apply BasisComplex.addHom_ext F Y k
    intro m z
    obtain ⟨x, rfl⟩ := coefficients_surjective F f hf m
    choose t ht using fun i ↦ hf (z i)
    have he : f.ring ∘ t = z := funext ht
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨BasisComplex.form F T k x t, (BasisComplex.restrict_form F f k x t).trans (by rw [he])⟩
  intro y
  exact (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun hq y)

variable [HasSheafify (zariski H) (ModuleCat.{u+1} A)]

private theorem precision_term (F : Crystal H) (k : ℕ) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring))
    (S : Sheaf (zariski H) (ModuleCat.{u+1} A))
    (e : ∀ T, (BasisComplex.value F T).X k ≃+ S.obj.obj (op T))
    (he : ∀ {W T : Object H} (f : W ⟶ T) x,
      S.obj.map f.op (e T x) = e W ((BasisComplex.restrict F f).f k x))
    (I : InjectiveResolution S) :
    let B := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙
      (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map I.ι) := by
  let R := DividedPowerRing.of A ⊥ (dividedPowersBot _)
  apply precision_resolution (A := R) T (step_epi T hT) S I
  · intro n y
    obtain ⟨z, rfl⟩ := (e _).surjective y
    obtain ⟨w, rfl⟩ := form_surjective F k _ (hT n) z
    exact ⟨e _ w, he _ _⟩
  · intro X
    obtain ⟨M, hM, hloc⟩ := BasisComplex.principal_sections F k
    exact principal_resolution_sections ((BasisComplex.diagram H).obj F ⋙ HomologicalComplex.eval _ upN k)
      hM hloc S e he I X.unop

private theorem precision_complex (F : Crystal H) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring))
    {K I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)) ℕ}
    (j : K ⟶ I) (hj : QuasiIso j) (hI : ∀ k, Injective (I.X k))
    (e : ∀ k T, (BasisComplex.value F T).X k ≃+ (K.X k).obj.obj (op T))
    (he : ∀ k {W T : Object H} (f : W ⟶ T) x,
      (K.X k).obj.map f.op (e k T x) = e k W ((BasisComplex.restrict F f).f k x)) :
    let B := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A) ⋙
      (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  intro B
  let Q := B ⋙ lim
  have : AB5 (ModuleCat.{u+1} A) := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} A) := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (zariski H) (ModuleCat.{u+1} A)) := {}
  apply Functor.RightAcyclicCriterion.map_quasiIso_nat Q Q.rightAcyclic
  · exact fun X ↦ ⟨Injective.under X, Q.rightAcyclic_of_injective _, Injective.ι X, inferInstance⟩
  · intro L hL
    exact (Q.rightAcyclic_and_shortExact_map_of_shortExact L hL).2.1
  · intro k
    apply (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat Q _).2
    intro n hn
    let J := injectiveResolution (K.X k)
    let f := (Q.mapHomologicalComplex upN).map J.ι
    have : QuasiIso f := precision_term F k T hT (K.X k) (e k) (he k) J
    apply (J.isoRightDerivedObj Q n).isZero_iff.2
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    apply (exactAt_iff_of_quasiIsoAt f n).1
    exact HomologicalComplex.ExactAt.of_isZero
      (Q.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 (K.X k) n (Nat.ne_of_gt hn)))
  · exact fun k ↦ Q.rightAcyclic_of_injective _

end

section
local notation "emb" => ComplexShape.embeddingUpNat
private theorem resolveForms {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] (K : CochainComplex A ℕ) :
    ∃ (I : CochainComplex A ℕ) (j : K ⟶ I), QuasiIso j ∧
      ∀ i, Injective ((I.extend emb).X i) := by
  obtain ⟨L, u, hu, hL, h⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (K.extend emb) 0
  let I := L.restriction emb
  let e : I.extend emb ≅ L := asIso (L.ιStupidTrunc emb)
  let j : K ⟶ I := ((emb).extendFunctor A).preimage (u ≫ e.inv)
  refine ⟨I, j, (HomologicalComplex.quasiIso_extendMap_iff j emb).1 ?_, fun i ↦
    Injective.of_iso (HomologicalComplex.Hom.isoApp e i).symm (hL i)⟩
  change QuasiIso (((emb).extendFunctor A).map j)
  dsimp only [j]
  rw [Functor.map_preimage]
  infer_instance

attribute [local instance] BasisComplex.finiteType sheafCompose_preservesZero

/-- Work with modules, including abelian groups via the equivalence with
modules over the integers. The equivalence also identifies the underlying groups. -/
private def FormCoefficients (W : Type (u+2)) [Category.{u+1} W]
    (U : W ⥤ AddCommGrpCat.{u+1}) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (V : W ⥤ ModuleCat.{u+1} A),
    V.IsEquivalence ∧ Nonempty (U ≅ V ⋙ forget₂ _ AddCommGrpCat.{u+1})

private theorem FormCoefficients.modules (A : Type u) [CommRing A] :
    FormCoefficients (ModuleCat.{u+1} A) (forget₂ _ AddCommGrpCat.{u+1}) :=
  ⟨A, inferInstance, 𝟭 _, inferInstance, ⟨Iso.refl _⟩⟩

private theorem valuesEquivalence {A B : Type*} [Category* A] [Category* B]
    (V : A ⥤ B) [V.IsEquivalence] [(zariski H).HasSheafCompose V] [(zariski H).HasSheafCompose V.inv] :
    (sheafCompose (zariski H) V).IsEquivalence := by
  have : (sheafCompose (zariski H) V).EssSurj := by
    constructor
    intro G
    refine ⟨(sheafCompose (zariski H) V.inv).obj G, ⟨(sheafToPresheaf _ _).preimageIso ?_⟩⟩
    exact Functor.isoWhiskerLeft G.obj V.asEquivalence.counitIso
  exact {}

variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  [(closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier)]
  [∀ Y : (Object H)ᵒᵖ ⥤ W, (closedOpen H).op.HasPointwiseRightKanExtension Y]
  {E : Embedding H}

private local instance sliceLimits (W : Type (u+2)) [Category.{u+1} W] [HasLimitsOfSize.{u+1,u+1} W] :
    HasLimitsOfSize.{u,u+1} W := hasLimitsOfSizeOfUnivLE.{u+1,u+1} W

/-- The finite envelopes as objects over the fixed closed open. -/
private def overEnvelope (a : EmbeddedChart E) :
    ℕᵒᵖ ⥤ StructuredArrow (op a.U.1) (closedOpen H).op where
  obj n := StructuredArrow.mk (Y := (Envelope.tower a).obj n) (𝟙 _)
  map f := StructuredArrow.homMk ((Envelope.tower a).map f) (Subsingleton.elim _ _)
  map_id n := StructuredArrow.hom_ext _ _ ((Envelope.tower a).map_id n)
  map_comp f g := StructuredArrow.hom_ext _ _ ((Envelope.tower a).map_comp f g)

/-- Restrict a compatible family of sections on all thickenings over the
open to the tower of truncated envelopes. -/
private def sliceRestriction (a : EmbeddedChart E) (W : Type (u+2)) [Category.{u+1} W]
    [HasLimitsOfSize.{u+1,u+1} W] [HasLimitsOfShape ℕᵒᵖ W] :
    let D := StructuredArrow.proj (op a.U.1) (closedOpen H).op
    (sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj D) ⋙ lim ⟶
      (sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)) ⋙ lim :=
  { app Y := limit.pre (StructuredArrow.proj (op a.U.1) (closedOpen H).op ⋙ Y.obj) (overEnvelope a)
    naturality := fun {_ _} f ↦ limit.map_pre (Functor.whiskerLeft _ f.hom) (overEnvelope a) }

/-- Paper: GB Lemma 6.3.2, p. 39. For each form degree the affine
sections are acyclic and the precision transitions are surjective.
Consequently evaluating a resolution on this one tower and taking its
ordinary limit computes the complex of tower sections. -/
private theorem resolution_on_tower [LocallyOfFiniteType H.f] (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i)) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ)
    (hT : ∀ n : ℕ, Function.Surjective ((T.map (homOfLE (Nat.le_succ n)).op).unop.ring)) :
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj T
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  intro B
  obtain ⟨A, hA, V, hV, ⟨v⟩⟩ := hU
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  have : HasSheafify (zariski H) M := by
    have : ∀ T : Object H, PreservesColimitsOfShape ((zariski H).Cover T)ᵒᵖ (forget M) :=
      fun _ ↦ comp_preservesColimitsOfShape (forget₂ M AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
    exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  let S := sheafCompose (zariski H) V
  have : S.IsEquivalence := valuesEquivalence V
  have : V.Additive := by infer_instance
  have : S.Additive := by
    constructor
    intro X Y f g
    ext T x
    exact ConcreteCategory.congr_hom (V.map_add (f := f.hom.app T) (g := g.hom.app T)) x
  let B' := sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj T
  let t : (B ⋙ lim) ⋙ V ≅ S ⋙ B' ⋙ lim := Functor.isoWhiskerLeft B (preservesLimitNatIso V)
  let i := NatIso.mapHomologicalComplex t upN
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ V).1
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app I)
    (i.hom.naturality j).symm)).2
  let w (k : ℕ) (T : Object H) : (BasisComplex.value F T).X k ≃+
      (S.obj (K.X k)).obj.obj (op T) :=
    (e.read T k).trans (v.app _).addCommGroupIsoToAddEquiv
  have inj (k : ℕ) : Injective (I.X k) :=
    Injective.of_iso (I.extendXIso emb (i := k) (i' := (k : ℤ)) rfl) (hI _)
  refine precision_complex F T hT ((S.mapHomologicalComplex upN).map j)
    (HomologicalComplex.quasiIso_map_of_preservesHomology j S)
    (fun k ↦ S.injective_obj_of_injective (inj k)) w ?_
  intro k Y T f x
  let g := ((forget₂ M AddCommGrpCat.{u+1}).map ((S.obj (K.X k)).obj.map f.op)).hom
  have eq : g.comp (w k T).toAddMonoidHom =
      (w k Y).toAddMonoidHom.comp ((BasisComplex.restrict F f).f k).hom := by
    apply BasisComplex.addHom_ext F T k
    intro m z
    have h := ConcreteCategory.congr_hom (v.hom.naturality ((K.X k).obj.map f.op))
      (e.read T k (basisForm F T k m z))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e.restrict] at h
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change _ = w k Y ((BasisComplex.restrict F f).f k (BasisComplex.form F T k m z))
    rw [BasisComplex.restrict_form]
    exact h.symm
  exact DFunLike.congr_fun eq x

private theorem affine_precision_edge (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i)) (a : EmbeddedChart E) :
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    QuasiIso (((B ⋙ lim).mapHomologicalComplex upN).map j) := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  exact resolution_on_tower U hU F e j hj hI (Envelope.tower a) (step_surjective a)

end

section

variable {B D W : Type*} [Category* B] [Category.{u} D] [Category* W]
  [HasCoproducts.{u} W] [Abelian W] [Quiver.IsThin D] (G : B ⥤ D) (U : D)

private theorem extension_leg (P : StructuredArrow U G ⥤ W) {X Y : B}
    (f : U ⟶ G.obj X) (g : X ⟶ Y) (q : U ⟶ G.obj Y)
    (k : StructuredArrow.mk f ⟶ StructuredArrow.mk q) (h : k.right = g) :
    P.map (StructuredArrow.homMk' (StructuredArrow.mk f) g) ≫
      Sigma.ι (fun d : U ⟶ G.obj Y ↦ P.obj (StructuredArrow.mk d)) (f ≫ G.map g) =
    P.map k ≫ Sigma.ι (fun d : U ⟶ G.obj Y ↦ P.obj (StructuredArrow.mk d)) q := by
  obtain rfl := Subsingleton.elim (f ≫ G.map g) q
  rw [StructuredArrow.hom_ext (StructuredArrow.homMk' (StructuredArrow.mk f) g) k h.symm]

private def sumExtension (P : StructuredArrow U G ⥤ W) : B ⥤ W where
  obj X := ∐ fun f : U ⟶ G.obj X ↦ P.obj (StructuredArrow.mk f)
  map g := Sigma.map' (fun f ↦ f ≫ G.map g)
    (fun f ↦ P.map (StructuredArrow.homMk' (StructuredArrow.mk f) g))
  map_id X := by
    apply Sigma.hom_ext
    intro f
    rw [Sigma.ι_comp_map', Category.comp_id]
    rw [extension_leg G U P f (𝟙 X) f (𝟙 _) rfl, P.map_id, Category.id_comp]
  map_comp g h := by
    apply Sigma.hom_ext
    intro f
    rw [Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map', ← Category.assoc,
      ← P.map_comp]
    exact extension_leg G U P f (g ≫ h) _ _ rfl

/-- Restricting an injective diagram to a structured arrow category
preserves injectivity. Its left adjoint is a pointwise coproduct. -/
private theorem slice_injective (Y : B ⥤ W) [Injective Y] :
    Injective (StructuredArrow.proj U G ⋙ Y) := by
  constructor
  intro P Q g f hf
  let a : sumExtension G U P ⟶ Y :=
    { app X := Sigma.desc (fun h ↦ g.app (StructuredArrow.mk h))
      naturality X Z k := by
        apply Sigma.hom_ext
        intro p
        dsimp only [sumExtension]
        rw [Sigma.ι_comp_map'_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact g.naturality (StructuredArrow.homMk' (StructuredArrow.mk p) k) }
  let i : sumExtension G U P ⟶ sumExtension G U Q :=
    { app X := Limits.Sigma.map (fun h ↦ f.app (StructuredArrow.mk h))
      naturality X Z k := by
        apply Sigma.hom_ext
        intro p
        dsimp only [sumExtension]
        rw [Sigma.ι_comp_map'_assoc, Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_comp_map',
          ← Category.assoc, f.naturality, Category.assoc] }
  have : ∀ X, Mono (i.app X) := by
    intro X
    change Mono (Limits.Sigma.map (fun h : U ⟶ G.obj X ↦ f.app (StructuredArrow.mk h)))
    have : Subsingleton (U ⟶ G.obj X) := inferInstance
    have : Finite (U ⟶ G.obj X) := inferInstance
    have : ∀ h : U ⟶ G.obj X, Mono (f.app (StructuredArrow.mk h)) := fun h ↦ inferInstance
    have : HasBiproductsOfShape (U ⟶ G.obj X) W :=
      ⟨fun _ ↦ HasBiproduct.of_hasCoproduct _⟩
    exact Limits.Sigma.map_mono _
  have : Mono i := NatTrans.mono_of_mono_app i
  obtain ⟨r, hr⟩ := Injective.factors a i
  refine ⟨{ app X := Sigma.ι (fun h : U ⟶ G.obj X.right ↦ Q.obj (StructuredArrow.mk h)) X.hom ≫ r.app _
            naturality := ?_ }, ?_⟩
  · intro X Z k
    erw [Category.assoc]
    change _ = _ ≫ r.app X.right ≫ Y.map k.right
    erw [← r.naturality]
    dsimp only [sumExtension]
    erw [Sigma.ι_comp_map'_assoc, ← Category.assoc _ (Sigma.ι _ _) (r.app Z.right), ← Category.assoc, extension_leg G U Q X.hom k.right Z.hom k rfl, Category.assoc]
  · ext X
    have h := NatTrans.congr_app hr X.right
    replace h := congrArg (Sigma.ι (fun d : U ⟶ G.obj X.right ↦ P.obj (StructuredArrow.mk d)) X.hom ≫ ·) h
    erw [NatTrans.comp_app] at h
    dsimp only [a, i, sumExtension] at h
    erw [Sigma.ι_map_assoc, Sigma.ι_comp_desc] at h
    exact h

end

section
open scoped Simplicial
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {E : Embedding H}
private local instance openPairThin (X Y : TopCat.{u}) : Quiver.IsThin (Opens X × Opens Y) :=
  fun _ _ ↦ ⟨fun _ _ ↦ Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private def pairOpen (H : Situation.{u}) : Object H ⥤ H.X.Opens × H.S.scheme.Opens where
  obj T := (T.chart.U.1, T.chart.V.1)
  map f := Prod.mkHom (homOfLE f.openLE) (homOfLE f.baseLE)

private def overPair (a : EmbeddedChart E) {X : Object H} (u : X.chart.U.1 ≤ a.U.1)
    (v : X.chart.V.1 ≤ a.V.1) : StructuredArrow (op (a.U.1, a.V.1)) (pairOpen H).op :=
  StructuredArrow.mk (Y := op X) (Prod.mkHom (homOfLE u) (homOfLE v)).op

private def baseCover (a : EmbeddedChart E) (X : Object H) (h : X.chart.U.1 ≤ a.U.1) :
    (zariski H).Cover X := by
  let S : Sieve X := {
    arrows := fun {T} _ ↦ T.chart.V.1 ≤ a.V.1
    downward_closed := fun hv f ↦ f.baseLE.trans hv }
  refine ⟨S, (GrothendieckTopology.mem_sInf _ _).2 ?_⟩
  intro J hJ
  apply hJ
  intro p
  obtain ⟨x, hx, g⟩ := Object.restrict_pair (𝟙 X) p
  obtain ⟨Y, f, hf, _, hv, hp, _⟩ := g _ _ (h hx) (a.over (h hx))
  exact ⟨Y, f, hv, hf, hp⟩

private def forgetBase (a : EmbeddedChart E) :
    StructuredArrow (op (a.U.1, a.V.1)) (pairOpen H).op ⥤
      StructuredArrow (op a.U.1) (closedOpen H).op where
  obj X := StructuredArrow.mk (Y := X.right) X.hom.unop.1.op
  map f := StructuredArrow.homMk f.right (Subsingleton.elim _ _)

variable {W : Type (u+2)} [Category.{u+1} W] [HasLimitsOfSize.{u,u+1} W]

/-- A family on thickenings whose base lies in V extends uniquely to all
objects over U, by gluing on the cover of restrictions lying over V. -/
private theorem forgetBase_iso (a : EmbeddedChart E) (Y : Sheaf (zariski H) W) :
    let Q := StructuredArrow.proj (op a.U.1) (closedOpen H).op ⋙ Y.obj
    IsIso (limit.pre Q (forgetBase a)) := by
  intro Q
  let D := forgetBase a ⋙ Q
  let p (X : Object H) (u : X.chart.U.1 ≤ a.U.1) (v : X.chart.V.1 ≤ a.V.1) :
      limit D ⟶ Y.obj.obj (op X) := limit.π D (overPair a u v)
  have res {X T : Object H} (f : T ⟶ X) (u : X.chart.U.1 ≤ a.U.1) (v : X.chart.V.1 ≤ a.V.1) :
      p X u v ≫ Y.obj.map f.op = p T (f.openLE.trans u) (f.baseLE.trans v) :=
    limit.w D (StructuredArrow.homMk (f := overPair a u v)
      (f' := overPair a (f.openLE.trans u) (f.baseLE.trans v)) f.op (Subsingleton.elim _ _))
  have extend (X : Object H) (u : X.chart.U.1 ≤ a.U.1) :
      ∃ l : limit D ⟶ Y.obj.obj (op X), ∀ {T : Object H} (f : T ⟶ X) (v : T.chart.V.1 ≤ a.V.1),
        l ≫ Y.obj.map f.op = p T (f.openLE.trans u) v := by
    let S := baseCover a X u
    let t (i : S.Arrow) := p i.Y (i.f.openLE.trans u) i.hf
    have hc : ∀ ⦃i j : S.Arrow⦄ (r : i.Relation j), t i ≫ Y.obj.map r.g₁.op =
        t j ≫ Y.obj.map r.g₂.op := fun i j r ↦
      (res r.g₁ _ i.hf).trans (res r.g₂ _ j.hf).symm
    exact ⟨Y.property.amalgamate S t hc, fun {T} f v ↦ Y.property.amalgamate_map S t hc ⟨T, f, v⟩⟩
  let m : (Functor.const _).obj (limit D) ⟶ Q := {
    app X := (extend X.right.unop (leOfHom X.hom.unop)).choose
    naturality := by
      intro X T f
      dsimp only [Functor.const_obj_map]
      erw [Category.id_comp]
      let u : T.right.unop.chart.U.1 ≤ a.U.1 := leOfHom T.hom.unop
      let v : X.right.unop.chart.U.1 ≤ a.U.1 := leOfHom X.hom.unop
      apply Y.property.hom_ext (baseCover a T.right.unop u)
      intro i
      change _ ≫ _ = (_ ≫ Y.obj.map f.right.unop.op) ≫ _
      erw [Category.assoc, ← Y.obj.map_comp]
      exact ((extend T.right.unop u).choose_spec i.f i.hf).trans
        ((extend X.right.unop v).choose_spec (i.f ≫ f.right.unop) i.hf).symm }
  refine ⟨limit.lift Q ⟨_, m⟩, ?_, ?_⟩
  · apply limit.hom_ext
    intro X
    erw [Category.assoc, limit.lift_π, Category.id_comp]
    let u : X.right.unop.chart.U.1 ≤ a.U.1 := leOfHom X.hom.unop
    apply Y.property.hom_ext (baseCover a X.right.unop u)
    intro i
    erw [Category.assoc, (extend X.right.unop u).choose_spec i.f i.hf, limit.pre_π]
    let R := (forgetBase a).obj (overPair a (i.f.openLE.trans u) i.hf)
    exact (limit.w Q (StructuredArrow.homMk (f := X) (f' := R) i.f.op (Subsingleton.elim _ _))).symm
  · apply limit.hom_ext
    intro X
    erw [Category.assoc, limit.pre_π, limit.lift_π, Category.id_comp]
    have h := (extend X.right.unop (leOfHom X.hom.unop.1)).choose_spec
      (𝟙 _) (leOfHom X.hom.unop.2)
    rw [op_id, Y.obj.map_id, Category.comp_id] at h
    exact h

end

section
open scoped Simplicial
attribute [local instance] openPairThin sliceLimits
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {E : Embedding H}
private local instance largeModuleLimits (A : Type u) [CommRing A] :
    HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits

private def pairNerve (c : EmbeddedChart E) :
    Idx ⥤ StructuredArrow (op (c.U.1,c.V.1)) (pairOpen H).op where
  obj i := StructuredArrow.mk (Y := (fixedNerve c).obj i) (𝟙 _)
  map g := StructuredArrow.homMk ((fixedNerve c).map g) (Subsingleton.elim _ _)
  map_id i := StructuredArrow.hom_ext _ _ ((fixedNerve c).map_id i)
  map_comp g h := StructuredArrow.hom_ext _ _ ((fixedNerve c).map_comp g h)

variable {A : Type u} [CommRing A] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
attribute [local instance] ModuleCat.hasLimitsOfShape
private theorem envelope_row (c : EmbeddedChart E) (Y : Sheaf (zariski H) (ModuleCat.{u+1} A))
    [Injective Y] :
    let Q := StructuredArrow.proj (op c.U.1) (closedOpen H).op ⋙ Y.obj
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶
        (AffineCris.cechAlexander _).obj (fixedNerve c ⋙ Y.obj),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (fixedNerve c ⋙ Y.obj)).obj ⦋0⦌) n =
        limit.π Q ((forgetBase c).obj ((pairNerve c).obj (⦋0⦌, n))) := by
  intro Q
  let R := sheafToPresheaf (zariski H) (ModuleCat.{u+1} A)
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective Y.obj := R.injective_obj_of_injective inferInstance
  let Q' := StructuredArrow.proj (op (c.U.1, c.V.1)) (pairOpen H).op ⋙ Y.obj
  have hiQ : Injective Q' := slice_injective _ _ Y.obj
  let B := DividedPowerRing.of A ⊥ (dividedPowersBot _)
  have : Injective (show _ ⥤ ModuleCat.{u+1} B from Q') := hiQ
  obtain ⟨s, hs, he⟩ := fixed_cech_injective (A := B)
    c (pairNerve c) (fun X ↦ X.right.unop)
    (fun X ↦ leOfHom X.hom.unop.2) (fun X ↦ leOfHom X.hom.unop.1)
    (fun _ _ ↦ ⟨fun f ↦ f.right.unop, fun f ↦ StructuredArrow.homMk f.op (Subsingleton.elim _ _),
      fun _ ↦ StructuredArrow.hom_ext _ _ rfl, fun _ ↦ rfl⟩) (by intros; rfl) Q'
  have : HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits
  have : IsIso (limit.pre Q (forgetBase c)) := forgetBase_iso (W := ModuleCat.{u+1} A) c Y
  let t := (CochainComplex.single₀ _).map (limit.pre Q (forgetBase c))
  refine ⟨t ≫ s, quasiIso_comp t s (hφ' := hs), fun n ↦ ?_⟩
  erw [HomologicalComplex.comp_f, Category.assoc, he, CochainComplex.single₀_map_f_zero, limit.pre_π]

end

section
open scoped Simplicial
open HomologicalComplex₂ AlgebraicTopology
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] ModuleCat.hasLimitsOfShape AffineCris.cochainSigns
variable {E : Embedding H} {a : EmbeddedChart E}
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfShape ℕᵒᵖ W]
  [HasSheafify (zariski H) W]

private def fixedTower (a : EmbeddedChart E) (q : SimplexCategory) :=
  Prod.sectR q ℕᵒᵖ ⋙ fixedNerve a

@[reducible] private def towerOn (W : Type (u+2)) [Category.{u+1} W] (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) :=
  sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj T

private def collapse (W : Type (u+2)) [Category.{u+1} W] [HasLimitsOfShape ℕᵒᵖ W]
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (q : SimplexCategory) :
    towerOn W (fixedTower a q) ⋙ lim ⟶ towerOn W (Envelope.tower a) ⋙ lim where
  app Y := lim.map (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (Functor.whiskerRight d Y.obj))
  naturality {Y Y'} f := by
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.map_π, limit.map_π_assoc, Category.assoc, limit.map_π, limit.map_π_assoc]
    exact _ ≫= (f.hom.naturality (d.app (q,n))).symm

private def atConstant (W : Type*) [Category* W] [Abelian W] :=
  Functor.const SimplexCategory ⋙ alternatingCofaceMapComplex W

private local instance constantZero (W : Type*) [Category* W] [Abelian W] :
    (atConstant W).PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply HomologicalComplex.hom_ext
  intro n
  rfl

private def collapseCech
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (Y : Sheaf (zariski H) W) :
    (AffineCris.cechAlexander _).obj (fixedNerve a ⋙ Y.obj) ⟶
      (atConstant W).obj (limit (Envelope.tower a ⋙ Y.obj)) := by
  let t : Functor.curry.obj (fixedNerve a ⋙ Y.obj) ⋙ lim ⟶
      (Functor.const SimplexCategory).obj (limit (Envelope.tower a ⋙ Y.obj)) := {
    app q := (collapse W d q).app Y
    naturality := by
      intro q r f
      apply limit.hom_ext
      intro n
      erw [Category.comp_id, Category.assoc, limit.map_π, limit.map_π_assoc, limit.map_π]
      have h := d.naturality (Prod.mkHom f (𝟙 n))
      change _ ≫ d.app (r,n) = d.app (q,n) ≫ (Envelope.tower a).map (𝟙 n) at h
      erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact _ ≫= ((Y.obj.map_comp _ _).symm.trans (congrArg Y.obj.map h)) }
  exact (alternatingCofaceMapComplex W).map t

private def collapseDouble
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) W) ℕ) :
    ((sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (fixedNerve a) ⋙
      AffineCris.cechAlexander W).mapHomologicalComplex upN).obj I ⟶
    ((towerOn W (Envelope.tower a) ⋙ lim ⋙ atConstant W).mapHomologicalComplex upN).obj I where
  f p := collapseCech d (I.X p)
  comm' p r _ := by
    apply HomologicalComplex.hom_ext
    intro q
    exact ((collapse W d ⦋q⦌).naturality (I.d p r)).symm

end

section
open HomologicalComplex₂
open scoped Simplicial
attribute [local instance] sliceLimits largeModuleLimits constantZero
attribute [local instance] ModuleCat.hasLimitsOfShape AffineCris.cochainSigns
variable {A : Type u} [CommRing A] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
  {E : Embedding H}

private theorem constant_aug (L : CochainComplex (ModuleCat.{u+1} A) ℕ) :
    ∃ g : ((CochainComplex.single₀ _).mapHomologicalComplex upN).obj L ⟶
      ((atConstant _).mapHomologicalComplex upN).obj L,
      (∀ p, QuasiIso (g.f p)) ∧ ∀ p, (g.f p).f 0 = 𝟙 (L.X p) := by
  choose t ht hu using fun p ↦ CechComparison.constant_row (L.X p)
  refine ⟨{ f := t, comm' := ?_ }, ht, hu⟩
  intro p r _
  apply HomologicalComplex.from_single_hom_ext
  change (t p).f 0 ≫ (L.d p r) = ((CochainComplex.single₀ _).map (L.d p r)).f 0 ≫ (t r).f 0
  erw [CochainComplex.single₀_map_f_zero, hu, hu, Category.id_comp]

/-- Paper: GB Lemma 6.3.2, pp. 39–40. Compare the Čech complex with
the constant cosimplicial complex by pulling back along the diagonal.
The equality of the augmentations identifies the resulting map on the
resolution with restriction of compatible families. -/
private theorem row_edge_modules (a : EmbeddedChart E)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} A)) ℕ)
    (hI : ∀ p, Injective (I.X p))
    (hd : ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex
      (collapse (ModuleCat.{u+1} A) d ⦋q⦌) upN).app I)) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a (ModuleCat.{u+1} A)) upN).app I) := by
  let M := ModuleCat.{u+1} A
  let Q := StructuredArrow.proj (op a.U.1) (closedOpen H).op
  let L := sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj Q
  let R := (L ⋙ lim).mapHomologicalComplex upN
  let S := (towerOn M (Envelope.tower a) ⋙ lim).mapHomologicalComplex upN
  let v := (NatTrans.mapHomologicalComplex (sliceRestriction a M) upN).app I
  let b := collapseDouble d I
  let U := (CochainComplex.single₀ M).mapHomologicalComplex upN
  choose s hs he using fun p ↦ envelope_row a (I.X p)
  obtain ⟨g, ht, hu⟩ := constant_aug (S.obj I)
  let B := ((sheafToPresheaf (zariski H) M ⋙ (Functor.whiskeringLeft _ _ _).obj (fixedNerve a) ⋙
    AffineCris.cechAlexander M).mapHomologicalComplex upN).obj I
  let f : U.obj (R.obj I) ⟶ B := {
    f := s
    comm' := by
      intro p r _
      apply HomologicalComplex.from_single_hom_ext
      change (s p).f 0 ≫ _ = ((CochainComplex.single₀ M).map _).f 0 ≫ (s r).f 0
      rw [CochainComplex.single₀_map_f_zero]
      apply limit.hom_ext
      intro n
      erw [Category.assoc, limit.map_π, ← Category.assoc, he p n, Category.assoc, he r n, limit.map_π]
      rfl }
  apply CechComparison.quasiIso_of_augmented_rows (R.obj I) v f g b hs ht hd
  intro p
  change (s p).f 0 ≫ (collapse M d ⦋0⦌).app (I.X p) = v.f p ≫ (g.f p).f 0
  erw [hu, Category.comp_id]
  apply limit.hom_ext
  intro n
  erw [Category.assoc, limit.map_π, ← Category.assoc, he p n, limit.pre_π]
  exact limit.w (Q ⋙ (I.X p).obj)
    (StructuredArrow.homMk (f := (forgetBase a).obj ((pairNerve a).obj (⦋0⦌, n)))
      (f' := (overEnvelope a).obj n) (d.app (⦋0⦌, n)) (Subsingleton.elim _ _))

end

section
open scoped Simplicial
attribute [local instance] BasisComplex.finiteType
variable [LocallyOfFiniteType H.f]
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfShape ℕᵒᵖ W]
  [HasSheafify (zariski H) W]
  {U : W ⥤ AddCommGrpCat.{u+1}} {F : Crystal H}
  {K : CochainComplex (Sheaf (zariski H) W) ℕ}

private theorem read_all (e : FormsRead U F K) (k : ℕ) {X Y : Object H} (f : X ⟶ Y) x :
    U.map ((K.X k).obj.map f.op) (e.read Y k x) =
      e.read X k ((BasisComplex.restrict F f).f k x) := by
  have h : (U.map ((K.X k).obj.map f.op)).hom.comp (e.read Y k).toAddMonoidHom =
      (e.read X k).toAddMonoidHom.comp ((BasisComplex.restrict F f).f k).hom := by
    apply BasisComplex.addHom_ext F Y k
    intro m z
    erw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change _ = e.read X k ((BasisComplex.restrict F f).f k (BasisComplex.form F Y k m z))
    rw [BasisComplex.restrict_form]
    exact e.restrict f k m z
  exact DFunLike.congr_fun h x

private def read_model (e : FormsRead U F K) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) (k : ℕ) :
    (T ⋙ (BasisComplex.diagram H).obj F ⋙ HomologicalComplex.eval _ upN k) ⋙
      AddCommGrpCat.uliftFunctor.{u+1,u} ≅ (towerOn W T).obj (K.X k) ⋙ U :=
  NatIso.ofComponents (fun n ↦ (AddEquiv.ulift.trans (e.read (T.obj n).unop k)).toAddCommGrpIso)
    (by
      intro n m f
      apply AddCommGrpCat.ext
      intro x
      exact (read_all e k (T.map f).unop x.down).symm)

variable [U.Additive] [PreservesLimitsOfShape ℕᵒᵖ U]

private def read_modelComplex (e : FormsRead U F K) (T : ℕᵒᵖ ⥤ (Object H)ᵒᵖ) :
    (((Functor.whiskeringRight ℕᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}).mapHomologicalComplex upN).obj
      ((towerDegrees _).obj (T ⋙ (BasisComplex.diagram H).obj F)) ≅
    (((Functor.whiskeringRight ℕᵒᵖ _ _).obj U).mapHomologicalComplex upN).obj
      (((towerOn W T).mapHomologicalComplex upN).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (read_model e T) ?_
  intro k l h
  obtain rfl : k + 1 = l := h
  apply NatTrans.ext
  funext n
  apply AddCommGrpCat.ext
  intro x
  exact (e.differential (T.obj n).unop k x.down).symm

private theorem map_limit_compare {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
    (G : A ⥤ B) [G.Additive] [PreservesLimitsOfShape ℕᵒᵖ G]
    {K I : CochainComplex (ℕᵒᵖ ⥤ A) ℕ} (f : K ⟶ I) :
    QuasiIso ((G.mapHomologicalComplex upN).map ((lim.mapHomologicalComplex upN).map f)) ↔
      QuasiIso ((lim.mapHomologicalComplex upN).map
        ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj G).mapHomologicalComplex upN).map f)) := by
  let t := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := ℕᵒᵖ) G) upN
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app K) (t.app I) (t.hom.naturality f).symm)

variable {E : Embedding H} {a : EmbeddedChart E}

private theorem read_collapse (e : FormsRead U F K)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (q : SimplexCategory) [U.ReflectsIsomorphisms] [U.PreservesHomology]
    (h : QuasiIso (lim.map (Functor.whiskerRight (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) d)
      ((BasisComplex.diagram H).obj F)))) :
    QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d q) upN).app K) := by
  let f := Functor.whiskerRight (Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) d) ((BasisComplex.diagram H).obj F)
  let J := towerDegrees AddCommGrpCat.{u}
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  let t := towerLimitIso AddCommGrpCat.{u}
  let g := (NatTrans.mapHomologicalComplex (show towerOn W (fixedTower a q) ⟶
      towerOn W (Envelope.tower a) from {
        app Y := Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (Functor.whiskerRight d Y.obj)
        naturality := fun {_ _} r ↦ NatTrans.ext (funext fun n ↦ (r.hom.naturality (d.app (q,n))).symm) })
      upN).app K
  have h₁ : QuasiIso ((lim.mapHomologicalComplex upN).map (J.map f)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app _) (t.app _) (t.hom.naturality f).symm)).1 h
  have h₂ := (map_limit_compare L (J.map f)).1
    (HomologicalComplex.quasiIso_map_of_preservesHomology _ L)
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).1
  apply (map_limit_compare U g).2
  let P := (lim (C := AddCommGrpCat.{u+1}) (J := ℕᵒᵖ)).mapHomologicalComplex upN
  have hc : (read_modelComplex e (fixedTower a q)).hom ≫
      (((Functor.whiskeringRight ℕᵒᵖ _ _).obj U).mapHomologicalComplex upN).map g =
      (((Functor.whiskeringRight ℕᵒᵖ _ _).obj L).mapHomologicalComplex upN).map (J.map f) ≫
        (read_modelComplex e (Envelope.tower a)).hom := by
    apply HomologicalComplex.hom_ext
    intro k
    apply NatTrans.ext
    funext n
    apply AddCommGrpCat.ext
    intro x
    exact read_all e k (d.app (q,n)).unop x.down
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (P.mapIso (read_modelComplex e (fixedTower a q))) (P.mapIso (read_modelComplex e (Envelope.tower a)))
    (by erw [← P.map_comp, ← P.map_comp, hc]; rfl))).1 h₂

end

section
open scoped Simplicial
attribute [local instance] sliceLimits
attribute [local instance] ModuleCat.hasLimitsOfShape
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W]
  {E : Embedding H}

/-- The change of coefficient category commutes with both projections
of limits by their defining evaluation formulas. -/
private theorem restriction_modules {A : Type u} [CommRing A] (V : W ⥤ ModuleCat.{u+1} A)
    [V.IsEquivalence] [V.Additive] [HasSheafify (zariski H) (ModuleCat.{u+1} A)]
    (a : EmbeddedChart E)
    (d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a)
    (I : CochainComplex (Sheaf (zariski H) W) ℕ)
    (hI : ∀ p, Injective (I.X p))
    (hd : ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I)) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I) := by
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  let S := sheafCompose (zariski H) V
  have : S.IsEquivalence := valuesEquivalence V
  have : S.PreservesZeroMorphisms := sheafCompose_preservesZero _ V
  let B := towerOn W (Envelope.tower a)
  let Z := (S.mapHomologicalComplex upN).obj I
  let e := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft B (preservesLimitNatIso V)) upN).app I
  have cols (q : ℕ) : QuasiIso ((NatTrans.mapHomologicalComplex (collapse M d ⦋q⦌) upN).app Z) := by
    let D := towerOn W (fixedTower a ⦋q⦌)
    let i := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft D (preservesLimitNatIso V)) upN).app I
    let t := (NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I
    have : QuasiIso ((V.mapHomologicalComplex upN).map t) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology t V
    apply (quasiIso_iff_of_arrow_mk_iso ((V.mapHomologicalComplex upN).map t) _
      (Arrow.isoMk i e ?_)).1 inferInstance
    apply HomologicalComplex.hom_ext
    intro p
    apply limit.hom_ext
    intro n
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, limit.map_π,
      preservesLimitIso_hom_π_assoc, Category.assoc, preservesLimitIso_hom_π,
      ← V.map_comp, ← V.map_comp, limit.map_π]
    rfl
  have hh := row_edge_modules a d Z (fun p ↦ S.injective_obj_of_injective (hI p)) cols
  let D := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj
    (StructuredArrow.proj (op a.U.1) (closedOpen H).op)
  let i := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft D (preservesLimitNatIso V)) upN).app I
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ V).1
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk i e ?_)).2 hh
  apply HomologicalComplex.hom_ext
  intro p
  apply limit.hom_ext
  intro n
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, limit.pre_π,
    preservesLimitIso_hom_π, Category.assoc, preservesLimitIso_hom_π, ← V.map_comp, limit.pre_π]
  rfl

end

section
open scoped Simplicial
variable {E : Embedding H}

private theorem over_comp {X Y Z : Object H} (f : X ⟶ Y) (g : Y ⟶ Z)
    {u : Spec (CommRingCat.of X.D.B) ⟶ E.Y} {v : Spec (CommRingCat.of Y.D.B) ⟶ E.Y}
    {w : Spec (CommRingCat.of Z.D.B) ⟶ E.Y}
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ v = u)
    (hg : Spec.map (CommRingCat.ofHom g.ring) ≫ w = v) :
    Spec.map (CommRingCat.ofHom (f ≫ g).ring) ≫ w = u :=
  (congrArg (· ≫ w) (Spec.map_comp (CommRingCat.ofHom g.ring) (CommRingCat.ofHom f.ring))).trans
    ((Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) hg).trans hf))

private theorem tower_over (a : EmbeddedChart E) {r s : ℕᵒᵖ} (g : r ⟶ s) :
    Spec.map (CommRingCat.ofHom ((Envelope.tower a).map g).unop.ring) ≫ a.toAmbient r.unop =
      a.toAmbient s.unop :=
  (envelope_restriction a a le_rfl le_rfl (leOfHom g.unop)).choose_spec.1

/-- Pull back along the diagonal, simultaneously in the simplex and the precision. -/
private def diagonalMap (a : EmbeddedChart E) :
    fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a where
  app i := (envelope_diagonal a i i.2.unop le_rfl).choose.op
  naturality {i j} g := by
    apply Quiver.Hom.unop_inj
    apply (envelope_diagonal a i j.2.unop (leOfHom g.2.unop)).unique
    · intro t
      exact over_comp (E := E) _ _ ((envelope_diagonal a j _ le_rfl).choose_spec.1 _) (fixedNerve_slot a g t)
    · intro t
      exact over_comp (E := E) _ _ (tower_over a g.2) ((envelope_diagonal a i _ le_rfl).choose_spec.1 t)

/-- Pull back along slot zero in the tensor presentation. -/
private def firstSlot (a : EmbeddedChart E) (q : SimplexCategory) :
    Envelope.tower a ⟶ fixedTower a q where
  app n := (envelope_slot a (q,n) 0 n.unop le_rfl).choose.op
  naturality {i j} g := by
    apply Quiver.Hom.unop_inj
    apply (envelope_slot a (q,j) 0 i.unop (leOfHom g.unop)).unique
    · exact over_comp (E := E) _ _ ((envelope_slot a (q,j) 0 _ le_rfl).choose_spec.1) (tower_over a g)
    · exact over_comp (E := E) _ _ (fixedNerve_slot a (Prod.mkHom (𝟙 q) g) 0)
        ((envelope_slot a (q,i) 0 _ le_rfl).choose_spec.1)

private theorem slot_diagonal_id (a : EmbeddedChart E) (q : SimplexCategory) :
    firstSlot a q ≫ Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (diagonalMap a) = 𝟙 (Envelope.tower a) := by
  apply NatTrans.ext
  funext n
  apply Quiver.Hom.unop_inj
  apply (envelope_restriction a a le_rfl le_rfl (le_refl n.unop)).unique
  · exact over_comp (E := E) _ _ ((envelope_diagonal a (q,n) _ le_rfl).choose_spec.1 0)
      ((envelope_slot a (q,n) 0 _ le_rfl).choose_spec.1)
  · exact (congrArg (· ≫ a.toAmbient n.unop) (Spec.map_id _)).trans (Category.id_comp _)

/-- Paper: GB §4.3 and §6.3, p. 40. Adjoining the extra factors of a
framed smooth presentation induces a quasi-isomorphism of completed de Rham
complexes with crystal coefficients. The map uses the first slot. -/
private theorem completed_slot_pullback [LocallyOfFiniteType H.f]
    (F : Crystal H) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) (q : ℕ) :
    QuasiIso (lim.map (Functor.whiskerRight (firstSlot a ⦋q⦌) ((BasisComplex.diagram H).obj F))) := by
  exact SlotPullback.quasiIso F a ha ⦋q⦌ (firstSlot a ⦋q⦌) _ (slot_diagonal_id a ⦋q⦌)

/-- The diagonal retracts the slot pullback. It is natural in the simplex,
so it compares the entire Čech complex with the constant one. -/
private theorem completed_diagonal_forms [LocallyOfFiniteType H.f]
    (F : Crystal H) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    ∃ d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a,
      ∀ q : ℕ, QuasiIso (lim.map (Functor.whiskerRight
        (Functor.whiskerLeft (Prod.sectR ⦋q⦌ ℕᵒᵖ) d) ((BasisComplex.diagram H).obj F))) := by
  refine ⟨diagonalMap a, fun q ↦ ?_⟩
  let L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((BasisComplex.diagram H).obj F) ⋙ lim
  have : QuasiIso (L.map (firstSlot a ⦋q⦌)) := completed_slot_pullback F a ha q
  let d : fixedTower a ⦋q⦌ ⟶ Envelope.tower a :=
    Functor.whiskerLeft (Prod.sectR ⦋q⦌ ℕᵒᵖ) (diagonalMap a)
  have : QuasiIso (L.map (firstSlot a ⦋q⦌) ≫ L.map d) := by
    have hd : firstSlot a ⦋q⦌ ≫ d = 𝟙 _ := slot_diagonal_id a ⦋q⦌
    rw [← L.map_comp, hd, L.map_id]
    infer_instance
  exact quasiIso_of_comp_left (L.map (firstSlot a ⦋q⦌)) (L.map d)

end

section
local notation "emb" => ComplexShape.embeddingUpNat
variable {W : Type (u+2)} [Category.{u+1} W] [Abelian W] [HasLimitsOfSize.{u+1,u+1} W]
  [HasLimitsOfShape ℕᵒᵖ W] [HasSheafify (zariski H) W] [HasSheafify (Opens.grothendieckTopology H.X.carrier) W]
  [(closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier)]
  [∀ Y : (Object H)ᵒᵖ ⥤ W, (closedOpen H).op.HasPointwiseRightKanExtension Y]
  {E : Embedding H}

open scoped Simplicial
attribute [local instance] sliceLimits

private theorem forms_column [LocallyOfFiniteType H.f] (U : W ⥤ AddCommGrpCat.{u+1})
    (hU : FormCoefficients W U) (F : Crystal H) {K : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    ∃ d : fixedNerve a ⟶ CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Envelope.tower a,
      ∀ q : ℕ, QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app K) := by
  obtain ⟨A, hA, V, hV, ⟨v⟩⟩ := hU
  have : V.Additive := by infer_instance
  have : U.Additive := Functor.additive_of_iso v.symm
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_of_iso v.symm
  have : PreservesFiniteLimits U := preservesFiniteLimits_of_natIso v.symm
  have : PreservesFiniteColimits U := preservesFiniteColimits_of_natIso v.symm
  have : PreservesLimitsOfShape ℕᵒᵖ U := preservesLimitsOfShape_of_natIso v.symm
  obtain ⟨d, hd⟩ := completed_diagonal_forms F a ha
  exact ⟨d, fun q ↦ read_collapse e d ⦋q⦌ (hd q)⟩

/-- Paper: GB Lemma 6.3.2 and (6.3.6), pp. 39–41. For a single framed
chart, the projection from sections of an injective resolution over the
whole crystalline slice to its completed envelope is a quasi-isomorphism. -/
private theorem affine_slice_restriction (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i))
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    QuasiIso ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I) := by
  have : LocallyOfFiniteType H.f := by rw [← E.over]; infer_instance
  obtain ⟨d, hd⟩ := forms_column U hU F e a ha
  have cols (q : ℕ) : QuasiIso ((NatTrans.mapHomologicalComplex (collapse W d ⦋q⦌) upN).app I) := by
    let C := (collapse W d ⦋q⦌).mapHomologicalComplex upN
    let p := ((towerOn W (fixedTower a ⦋q⦌) ⋙ lim).mapHomologicalComplex upN).map j
    let r := ((towerOn W (Envelope.tower a) ⋙ lim).mapHomologicalComplex upN).map j
    have : QuasiIso (C.app K) := hd q
    have : QuasiIso p := resolution_on_tower U hU F e j hj hI (fixedTower a ⦋q⦌)
      (fixedNerve_surjective a ⦋q⦌)
    have : QuasiIso r := affine_precision_edge U hU F e j hj hI a
    have : QuasiIso (p ≫ C.app I) := by rw [show p ≫ C.app I = C.app K ≫ r from C.naturality j]; infer_instance
    exact quasiIso_of_comp_left p (C.app I)
  obtain ⟨A, hA, V, hV, _⟩ := hU
  let M := ModuleCat.{u+1} A
  have : HasLimits M := ModuleCat.hasLimits
  have : HasSheafify (zariski H) M := by
    have : ∀ T : Object H, PreservesColimitsOfShape ((zariski H).Cover T)ᵒᵖ (forget M) :=
      fun _ ↦ comp_preservesColimitsOfShape (forget₂ M AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
    exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
  exact restriction_modules V a d I (fun k ↦
    Injective.of_iso (I.extendXIso emb (i := k) (i' := (k : ℤ)) rfl) (hI _)) cols

/-- Paper: GB Lemma 6.3.2 and (6.3.6), pp. 39–41. On a single framed
chart, restriction from the right Kan extension of an injective replacement
to the limit of evaluations is a quasi-isomorphism. The map is specified
by its components at every precision. -/
private theorem affine_restriction_edge (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j)
    (hI : ∀ i, Injective ((I.extend emb).X i))
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame)
    [((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX).PreservesZeroMorphisms] :
    let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op a.U.1)
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    ∀ r : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Z ⟶ B ⋙ lim,
      (∀ Y n, r.app Y ≫ limit.π (B.obj Y) n = ((closedOpen H).op.ranCounit.app Y.obj).app
        (op (a.level n.unop))) →
      QuasiIso ((NatTrans.mapHomologicalComplex r upN).app I) := by
  intro Z B r hr
  let G := (closedOpen H).op
  let D := StructuredArrow.proj (op a.U.1) G
  let Q := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj D
  let R := (closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX ⋙ Z
  let t : R ≅ Q ⋙ lim := NatIso.ofComponents (fun Y ↦ G.ranObjObjIsoLimit Y.obj (op a.U.1)) (by
    intro Y Y' f
    apply limit.hom_ext
    intro X
    erw [Category.assoc, G.ranObjObjIsoLimit_hom_π, Category.assoc, limit.map_π,
      G.ranObjObjIsoLimit_hom_π_assoc]
    change (G.ran.map f.hom).app _ ≫ _ ≫ _ = _ ≫ _ ≫ f.hom.app X.right
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
    exact _ ≫= NatTrans.congr_app (G.ranCounit.naturality f.hom) X.right)
  have h : r = t.hom ≫ sliceRestriction a W := by
    ext Y
    apply limit.hom_ext
    intro n
    erw [hr, NatTrans.comp_app, Category.assoc, limit.pre_π]
    have w := G.ranObjObjIsoLimit_hom_π Y.obj (op a.U.1) ((overEnvelope a).obj n)
    have hw : ((overEnvelope a).obj n).hom = 𝟙 (op a.U.1) := rfl
    erw [hw, (G.ran.obj Y.obj).map_id, Category.id_comp] at w
    exact w.symm
  rw [h]
  have := affine_slice_restriction U hU F e j hj hI a ha
  exact quasiIso_comp ((NatIso.mapHomologicalComplex t upN).app I).hom
    ((NatTrans.mapHomologicalComplex (sliceRestriction a W) upN).app I)

private def envelopeCone {A V : Type*} [Category* A] [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
    {R : A ⥤ V} {P : A ⥤ ℕᵒᵖ ⥤ V} (ρ : R ⋙ Functor.const ℕᵒᵖ ⟶ P) :
    R ⟶ P ⋙ lim where
  app Y := limit.lift _ ⟨R.obj Y, ρ.app Y⟩
  naturality {Y Y'} v := by
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.lift_π, Category.assoc, limit.map_π, limit.lift_π_assoc]
    exact NatTrans.congr_app (ρ.naturality v) n

private theorem envelope_edges (U : W ⥤ AddCommGrpCat.{u+1}) (hU : FormCoefficients W U)
    (F : Crystal H) {K I : CochainComplex (Sheaf (zariski H) W) ℕ}
    (e : FormsRead U F K) (j : K ⟶ I) (hj : QuasiIso j) (hI : ∀ i, Injective ((I.extend emb).X i))
    [((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX).PreservesZeroMorphisms]
    {P : Sheaf (zariski H) W ⥤ ℕᵒᵖ ⥤ Sheaf JX W} [P.Additive]
    (ρ : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Functor.const ℕᵒᵖ ⟶ P)
    (a : EmbeddedChart E) (ha : Nonempty a.P.Frame) :
    let Z := sheafToPresheaf JX W ⋙ (evaluation _ _).obj (op a.U.1)
    let B := sheafToPresheaf (zariski H) W ⋙ (Functor.whiskeringLeft _ _ _).obj (Envelope.tower a)
    ∀ b : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅ B,
      (∀ Y n, ((ρ.app Y).app n).hom.app (op a.U.1) ≫ (b.hom.app Y).app n =
        ((closedOpen H).op.ranCounit.app Y.obj).app (op (a.level n.unop))) →
      QuasiIso ((Z.mapHomologicalComplex upN).map
        ((NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I)) ∧
      QuasiIso ((Z.mapHomologicalComplex upN).map (((P ⋙ lim).mapHomologicalComplex upN).map j)) := by
  intro Z B b hb
  let c : (P ⋙ lim) ⋙ Z ≅ B ⋙ lim :=
    Functor.isoWhiskerLeft P (preservesLimitNatIso Z) ≪≫ Functor.isoWhiskerRight b lim
  let r : ((closedOpen H).sheafPushforwardCocontinuous W (zariski H) JX) ⋙ Z ⟶ B ⋙ lim := Functor.whiskerRight (envelopeCone ρ) Z ≫ c.hom
  have hr (Y : Sheaf (zariski H) W) (n : ℕᵒᵖ) :
      r.app Y ≫ limit.π (B.obj Y) n = ((closedOpen H).op.ranCounit.app Y.obj).app
        (op (a.level n.unop)) := by
    change (Z.map (limit.lift _ ⟨_, ρ.app Y⟩) ≫
      (preservesLimitIso Z (P.obj Y)).hom ≫ lim.map (b.hom.app Y)) ≫ _ = _
    erw [Category.assoc, Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc,
      ← Category.assoc, ← Z.map_comp, limit.lift_π]
    exact hb Y n
  let i := NatIso.mapHomologicalComplex c upN
  constructor
  · let g := (Z.mapHomologicalComplex upN).map
      ((NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I)
    have : QuasiIso (g ≫ (i.app I).hom) := affine_restriction_edge U hU F e j hj hI a ha r hr
    exact quasiIso_of_comp_right g (i.app I).hom
  · exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app K) (i.app I)
      (i.hom.naturality j).symm)).2 (affine_precision_edge U hU F e j hj hI a)

end
section
attribute [local instance] sheafCompose_preservesZero levelFinite

private theorem linearReaders {E : Embedding H} (D : TensorTower E) (F : Crystal H)
    (L : LinearRealization D F)
    {K : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ}
    (hK : ReadsLinearly F K) :
    ∃ (e : FormsRead (forget₂ _ AddCommGrpCat.{u+1}) F K)
      (t : L.levels ⋙ forgetLinearComplex H ≅ D.diagram.obj F ⋙ liftAbelianComplex H)
      (v : ∀ (a : EmbeddedChart E) n k,
        ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) ≅ (K.X k).obj.obj (op (a.level n))),
      ∀ a n k x, (v a n k).hom (towerRead (U := forget₂ _ AddCommGrpCat.{u+1}) (D := D) (F := F) (C := L.levels) t a n k x) =
        e.read (a.level n) k x := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨t, ht⟩ := L.laws.tensor
  let w := towerRead (U := forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat.{u+1})
    (D := D) (C := L.levels) (F := F) t
  let v (a : EmbeddedChart E) (n k : ℕ) :
      ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) ≃+ (K.X k).obj.obj (op (a.level n)) :=
    (w a n k).symm.trans (e.read (a.level n) k)
  have h (a : EmbeddedChart E) n k x :
      v a n k (w a n k x) = e.read (a.level n) k x :=
    congrArg (e.read (a.level n) k) ((w a n k).symm_apply_apply x)
  have hv (a : EmbeddedChart E) (n k : ℕ) (r : Γ(H.S.scheme, ⊤)) (x) :
      v a n k (r • x) = r • (v a n k x) := by
    let s := DistribSMul.toAddMonoidHom (((L.levels.obj (op n)).X k).obj.obj (op a.U.1)) r
    let s' := DistribSMul.toAddMonoidHom ((K.X k).obj.obj (op (a.level n))) r
    have hh : (v a n k).toAddMonoidHom.comp (s.comp (w a n k).toAddMonoidHom) =
        s'.comp ((v a n k).toAddMonoidHom.comp (w a n k).toAddMonoidHom) := by
      apply localComplex_addHom_ext
      intro m z
      let b : (rings H).obj (op (a.level n)) := algebraMap a.A (a.P.fiber n).B
        (H.S.scheme.presheaf.map (homOfLE le_top).op r)
      have hu : w a n k (localForm F a n k (b • m) z) =
          r • (show ((L.levels.obj (op n)).X k).obj.obj (op a.U.1) from
            w a n k (localForm F a n k m z)) := ht a n k r m z
      exact (congrArg (v a n k) hu.symm).trans ((h _ _ _ _).trans
        ((he (a.level n) k r m z).trans (congrArg s' (h a n k _).symm)))
    obtain ⟨y, rfl⟩ := (w a n k).surjective x
    exact DFunLike.congr_fun hh y
  exact ⟨e, t, fun a n k ↦ LinearEquiv.toModuleIso (R := Γ(H.S.scheme, ⊤))
    { toAddEquiv := v a n k, map_smul' := hv a n k }, h⟩

end

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- Paper: GB Proposition 6.3.3, p. 41. For the self-embedding, both
edges are quasi-isomorphisms on the framing basis. -/
private theorem evaluateSelf [IsAffine H.S.scheme] [Smooth H.f]
    (D : TensorTower (selfEmbedding H)) (F : Crystal H) (L : LinearRealization D F) :
    let K := BasisComplex.linear F
    let R := closedPush H
    ∃ (I : CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
      (j : K ⟶ I) (Z : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ)
      (a : (R.mapHomologicalComplex upN).obj I ⟶ Z) (b : limit L.levels ⟶ Z),
      QuasiIso j ∧ (∀ n, Injective ((I.extend ComplexShape.embeddingUpNat).X n)) ∧
        QuasiIso a ∧ QuasiIso b := by
  intro K R
  let E := selfEmbedding H
  let W := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
  have : HasLimits W := ModuleCat.hasLimits
  let G := closedOpen H
  have : G.IsCocontinuous (zariski H) JX := closedOpen_cocontinuous H
  have : ∀ Y : (Object H)ᵒᵖ ⥤ W, G.op.HasPointwiseRightKanExtension Y := fun _ _ ↦ inferInstance
  have : (G.sheafPushforwardCocontinuous W (zariski H) JX).IsRightAdjoint := closedPush_right H
  let q (Y : Sheaf (zariski H) W) (X : Object H) := (G.op.ranCounit.app Y.obj).app (op X)
  obtain ⟨P, hP, ρ, b, hr, hb⟩ := Envelope.evaluate W E R q
    (fun Y _ _ f ↦ (G.op.ranCounit.app Y.obj).naturality f.op)
    (fun v X ↦ NatTrans.congr_app (G.op.ranCounit.naturality v.hom) (op X))
  obtain ⟨e, t, v, hv⟩ := linearReaders D F L (reads_linear F)
  obtain ⟨w, _⟩ := towerComparison (D := D) (C := L.levels) (U := forget₂ W AddCommGrpCat.{u+1})
    t P e b hb v hv
  let Q := P ⋙ lim
  let s : limit L.levels ≅ (Q.mapHomologicalComplex upN).obj K :=
    (towerLimitIso _).app L.levels ≪≫ (lim.mapHomologicalComplex upN).mapIso w
  obtain ⟨I, j, hj, hI⟩ := resolveForms K
  let a := (NatTrans.mapHomologicalComplex (envelopeCone ρ) upN).app I
  let d := (Q.mapHomologicalComplex upN).map j

  refine ⟨I, j, _, a, s.hom ≫ d, hj, hI, OnFrames.quasiIso (E := E) ?_,
    OnFrames.quasiIso (E := E) ?_⟩
  · intro c _ hc
    exact (envelope_edges _ (.modules _) F e j hj hI ρ c hc (b c) (fun Y n ↦ hr Y n c)).1
  · intro c _ hc
    have h := (envelope_edges _ (.modules _) F e j hj hI ρ c hc (b c) (fun Y n ↦ hr Y n c)).2
    rw [CategoryTheory.Functor.map_comp]
    exact quasiIso_comp _ _

private theorem derive_acyclic_complex {V W : Type*} [Category* V] [Category* W]
    [Abelian V] [Abelian W] [EnoughInjectives V] (P : V ⥤ W) [P.Additive]
    (I : CochainComplex V ℕ) (h : ∀ n, P.rightAcyclic ((I.extend ComplexShape.embeddingUpNat).X n)) :
    Nonempty (P.rightDerivedFunctorPlus.obj ((extendPlus V).obj I) ≅
      (extendPlus W).obj ((P.mapHomologicalComplex upN).obj I)) := by
  let B : CochainComplex.Plus V := ⟨I.extend ComplexShape.embeddingUpNat, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE (I.extend ComplexShape.embeddingUpNat) 0)⟩⟩
  have := derivedUnit_of_acyclic P B h
  refine ⟨(asIso (P.rightDerivedFunctorPlusUnit.app B)).symm ≪≫
    DerivedCategory.Plus.ι.preimageIso ?_⟩
  exact DerivedCategory.Q.mapIso (Stacks.DerivedIndexing.mapExtendIsoSymm P ComplexShape.embeddingUpNat I)

/-- Paper: GB Proposition 6.3.3, p. 41. Derived direct image of the
linear realization, expressed with explicit restriction and extension
by zero so both sides can be evaluated on a chosen resolution. -/
public theorem selfDirect [IsAffine H.S.scheme] [Smooth H.f]
    (D : TensorTower (selfEmbedding H)) (F : Crystal H) (L : LinearRealization D F) :
    Nonempty (DerivedCategory.Plus.ι.obj ((closedPush H).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf)) ≅
      DerivedCategory.Q.obj ((limit L.levels).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨I,j,Z,a,b,hj,hI,ha,hb⟩ := evaluateSelf D F L
  let P := closedPush H
  have := derived_map_iso j
  have := derived_map_iso a
  have := derived_map_iso b
  obtain ⟨v⟩ := derive_acyclic_complex P I (fun n => P.rightAcyclic_of_injective _)
  let u := (projected L).some ≪≫ P.rightDerivedFunctorPlus.mapIso (asIso ((extendPlus _).map j)) ≪≫
    v ≪≫ asIso ((extendPlus _).map a) ≪≫ (asIso ((extendPlus _).map b)).symm
  exact ⟨DerivedCategory.Plus.ι.mapIso u⟩

end
end Masullo.GlobalCris.ADIVComparison
