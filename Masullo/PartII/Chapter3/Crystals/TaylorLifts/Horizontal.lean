module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6, p. 21 (`cor:crystal-lift`, lines 1205–1210).
The special fibre identification on the crystalline side uses GB v1,
Proposition 6.1.6, pp. 31–32 (`globalmic`, lines 2499–2519).

We refine the argument of `GlobalCris.associatedCrystal_unique` by specifying
the map on sections. For the identity embedding every projection to level
zero is invertible. On framed charts this transports a horizontal map to
a morphism of the systems in `GlobalCris.globalmic`. Conversely the two
associations turn any crystal map into compatible maps on the affine basis.
We descend these and check horizontality on arbitrary charts using the
first-order faces. The two uniqueness results then identify inverses.
-/

noncomputable section
namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris
open scoped AlgebraicGeometry TensorProduct
universe u
variable {H : Situation.{u}} [Smooth H.f]

local notation "Emb" => EmbeddedChart (selfEmbedding H)

section SelfEmbedding

/-- For the identity embedding the projection in the chart square is an isomorphism. -/
private theorem chartSpecIso (c : Emb) :
    IsIso (Spec.map (CommRingCat.ofHom c.P.π.toRingHom)) :=
  c.square.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 H.X)))

private theorem chartRange (c : Emb) : c.ambient.opensRange = c.U.1 := by
  have hi := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
  have h := @IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    _ _ _ _ (selfEmbedding H).j _ c.U.2.fromSpec c.ambient c.ambientOpen hi c.square ⊤
  rw [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, c.U.2.opensRange_fromSpec] at h
  exact h.symm

private theorem chartRestriction (a b : Emb) (hU : a.U.1 ≤ b.U.1)
    (hV : a.V.1 ≤ b.V.1) (r : ℕ) :
    ∃ f : a.level r ⟶ b.level r,
      Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r :=
  (existsUnique_levelRestriction a b hV (by rw [chartRange, chartRange]; exact hU)
    r r le_rfl).exists

/-- The presentation has zero kernel, hence the generated PD ideal vanishes
and the augmentation is an isomorphism at each precision. -/
private theorem augBijective (c : Emb) (r : ℕ) :
    Function.Bijective (c.P.fiber r).augmentation := by
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom c.P.π.toRingHom).op) := chartSpecIso c
  have : IsIso (CommRingCat.ofHom c.P.π.toRingHom).op :=
    isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso (CommRingCat.ofHom c.P.π.toRingHom) := isIso_of_op _
  have hker : RingHom.ker c.P.π.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp
      ((ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom c.P.π.toRingHom)).mp inferInstance).1
  have hI : c.P.envelope.object.ideal = ⊥ := by
    change (compatibleEnvelopeIdeal c.A (algebraMap c.A c.P.P)
      (RingHom.ker c.P.π.toRingHom)).carrier = ⊥
    rw [compatibleEnvelopeIdeal_eq_span, hker, eq_bot_iff, Ideal.span_le]
    rintro y ⟨k, x, hk, hx, rfl⟩
    rw [Ideal.mem_bot.mp hx, map_zero, DividedPowers.dpow_eval_zero _ hk.ne']
    exact Submodule.zero_mem ⊥
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, (c.P.fiber r).surjective⟩
  exact (c.P.fiber r).ker_eq.trans ((congrArg (Ideal.map _) hI).trans Ideal.map_bot)

private theorem augStep (c : Emb) (r : ℕ) (b : (c.P.fiber (r + 1)).B) :
    (c.P.fiber r).augmentation (c.P.ringStep r b) = (c.P.fiber (r + 1)).augmentation b := by
  obtain ⟨f, hf⟩ := c.P.exists_fiberArrow r
  rw [← hf]
  exact DFunLike.congr_fun f.over b

private theorem stepBijective (c : Emb) (L : c.P.ModuleSystem) (r : ℕ) :
    Function.Bijective (L.step r) := by
  have inj : Function.Injective (c.P.ringStep r) := by
    intro x y h
    apply (augBijective c (r + 1)).1
    rw [← augStep c r x, ← augStep c r y, h]
  constructor
  · intro x y h
    have hz : L.step r (x - y) = 0 := by rw [map_sub, h, sub_self]
    rw [L.kernel, (RingHom.injective_iff_ker_eq_bot _).mp inj, Submodule.bot_smul] at hz
    exact sub_eq_zero.mp ((Submodule.mem_bot _).mp hz)
  · intro y
    obtain ⟨m, rfl⟩ := L.proj_surjective r y
    exact ⟨_, L.compat r m⟩

private theorem projZeroInj (c : Emb) (L : c.P.ModuleSystem) :
    Function.Injective (L.proj 0) := by
  intro x y h
  apply L.separated
  intro r
  induction r with
  | zero => exact h
  | succ r ih =>
    apply (stepBijective c L r).1
    rw [L.compat, L.compat, ih]

end SelfEmbedding

section Forms

/-- The differentials generate even before using the identity embedding. -/
private theorem forms_ext {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (T : Cris S) {V W : Type u}
    [AddCommGroup V] [Module T.B V] [AddCommGroup W]
    {f g : V ⊗[T.B] T.Omega →+ W}
    (h : ∀ m b, f (m ⊗ₜ[T.B] T.d b) = g (m ⊗ₜ[T.B] T.d b)) : f = g := by
  let D := Submodule.span T.B (Set.range T.d)
  have mem (ω : T.Omega) : ω ∈ D := by
    have hz : D.mkQ = (0 : T.Omega →ₗ[T.B] T.Omega ⧸ D) :=
      (T.d_universal (0 : DividedPowerDerivation A T.B (algebraMap A T.B) (T.Omega ⧸ D))).unique
        (fun b ↦ (Submodule.Quotient.mk_eq_zero D).mpr (Submodule.subset_span (Set.mem_range_self b)))
        (fun _ ↦ rfl)
    exact (Submodule.Quotient.mk_eq_zero D).mp (DFunLike.congr_fun hz ω)
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m ω =>
    induction mem ω using Submodule.span_induction generalizing m with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h m b
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul r x _ ih => rw [← TensorProduct.smul_tmul, ih]

/-- The comparison on one-forms has a left inverse. Pull the universal
PD derivation back through the inverse augmentation and use the ordinary
Kähler universal property. -/
private theorem forms_injective {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (T : Cris S) (ha : Function.Bijective T.augmentation)
    {V W : Type u} [AddCommGroup V] [Module T.B V] [AddCommGroup W] [Module S.R W]
    (v : V ≃+ W) (hv : ∀ b m, v (b • m) = T.augmentation b • v m)
    (e : V ⊗[T.B] T.Omega →+ W ⊗[S.R] KaehlerDifferential A S.R)
    (he : ∀ m b, e (m ⊗ₜ[T.B] T.d b) =
      v m ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation b)) :
    Function.Injective e := by
  let a := AlgEquiv.ofBijective T.augmentation ha
  let f := a.symm.toRingHom
  let u : W →ₛₗ[f] V :=
    { toFun := v.symm
      map_add' := v.symm.map_add
      map_smul' := fun b m ↦ by
        apply v.injective
        rw [v.apply_symm_apply, hv, v.apply_symm_apply]
        exact congrArg (· • m) (a.apply_symm_apply b).symm }
  let : Module S.R T.Omega := Module.compHom T.Omega f
  let : Module A T.Omega := Module.compHom T.Omega (f.comp (algebraMap A S.R))
  have : IsScalarTower A S.R T.Omega := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let d : Derivation A S.R T.Omega :=
    { toFun := fun x ↦ T.d (a.symm x)
      map_add' := fun x y ↦ by rw [map_add, DividedPowerDerivation.map_add]
      map_smul' := fun b x ↦ by
        show T.d (a.symm (b • x)) = a.symm (algebraMap A S.R b) • T.d (a.symm x)
        rw [Algebra.smul_def, map_mul, DividedPowerDerivation.leibniz, a.symm.commutes,
          T.d.map_ringHom, smul_zero, add_zero]
      map_one_eq_zero' := by
        show T.d (a.symm 1) = 0
        rw [map_one]
        exact T.d.toDerivation.map_one_eq_zero
      leibniz' := fun x y ↦ by
        show T.d (a.symm (x * y)) =
          a.symm x • T.d (a.symm y) + a.symm y • T.d (a.symm x)
        rw [map_mul, DividedPowerDerivation.leibniz] }
  let w : KaehlerDifferential A S.R →ₛₗ[f] T.Omega :=
    { toFun := d.liftKaehlerDifferential
      map_add' := d.liftKaehlerDifferential.map_add
      map_smul' := d.liftKaehlerDifferential.map_smul }
  have hid : (TensorProduct.map u w).toAddMonoidHom.comp e = AddMonoidHom.id _ := by
    apply forms_ext T
    intro m b
    rw [AddMonoidHom.comp_apply, he, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul]
    have hw : w (KaehlerDifferential.D A S.R (T.augmentation b)) = T.d b :=
      (Derivation.liftKaehlerDifferential_comp_D d _).trans
        (congrArg T.d (a.symm_apply_apply b))
    exact congrArg₂ (TensorProduct.tmul _) (v.symm_apply_apply m) hw
  exact Function.LeftInverse.injective (g := TensorProduct.map u w)
    (fun z ↦ DFunLike.congr_fun hid z)

end Forms

section Horizontal

variable {M N : H.X.Modules}

private def Horizontal (d : ZariskiConnection M) (d' : ZariskiConnection N) (b : M ⟶ N) : Prop :=
  ∀ (c : Chart H) (z : c.sections M),
    let bU : c.sections M ⟶ c.sections N := b.val.app (op c.U.1)
    bU.hom.rTensor (KaehlerDifferential c.A c.base.R) (d.nabla c z) = d'.nabla c (bU z)

private theorem forms_natural {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (T : Cris S)
    {V V' W W' : Type u} [AddCommGroup V] [Module T.B V] [AddCommGroup V'] [Module T.B V']
    [AddCommGroup W] [Module S.R W] [AddCommGroup W'] [Module S.R W']
    (v : V ≃+ W) (v' : V' ≃+ W') (f : V →ₗ[T.B] V') (b : W →ₗ[S.R] W')
    (e : V ⊗[T.B] T.Omega →+ W ⊗[S.R] KaehlerDifferential A S.R)
    (e' : V' ⊗[T.B] T.Omega →+ W' ⊗[S.R] KaehlerDifferential A S.R)
    (he : ∀ m x, e (m ⊗ₜ[T.B] T.d x) =
      v m ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation x))
    (he' : ∀ m x, e' (m ⊗ₜ[T.B] T.d x) =
      v' m ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation x))
    (h : ∀ m, v' (f m) = b (v m)) (z) :
    e' (f.rTensor T.Omega z) = b.rTensor (KaehlerDifferential A S.R) (e z) := by
  have eq : e'.comp (f.rTensor T.Omega).toAddMonoidHom =
      (b.rTensor (KaehlerDifferential A S.R)).toAddMonoidHom.comp e := by
    apply forms_ext T
    intro m x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul, he', he, LinearMap.rTensor_tmul, h]
  exact DFunLike.congr_fun eq z

end Horizontal

section Framed

variable {M N : H.X.Modules} {d : ZariskiConnection M} {d' : ZariskiConnection N}
  {L K : GlobalMIC (selfEmbedding H)}

/-- The part of a GB association seen on framed charts, after applying
the evaluation functor of Proposition 6.1.6. -/
private structure Evaluation (L : GlobalMIC (selfEmbedding H)) {M : H.X.Modules}
    (d : ZariskiConnection M) where
  val (c : Emb) (q : c.P.Frame) : (L.mic c q).system.level 0 ≃+ c.sections M
  scalar (c : Emb) (q : c.P.Frame) (b : (c.P.fiber 0).B) (m) :
    val c q (b • m) = (c.P.fiber 0).augmentation b • val c q m
  restrict {a b : Emb} (qa : a.P.Frame) (qb : b.P.Frame)
      (f : a.level 0 ⟶ b.level 0) (hf) (m) :
    val a qa (L.res qa qb 0 f hf m) = M.val.map (homOfLE f.openLE).op (val b qb m)
  forms (c : Emb) (q : c.P.Frame) :
    let T := c.P.fiber 0
    ∃ e : (L.mic c q).system.level 0 ⊗[T.B] T.Omega →+
        c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R,
      (∀ m b, e (m ⊗ₜ[T.B] T.d b) = val c q m ⊗ₜ[c.base.R]
        KaehlerDifferential.D c.A c.base.R (T.augmentation b)) ∧
      ∀ m, e ((L.mic c q).connection.eval 0 m) =
        d.nabla c.toChart (val c q ((L.mic c q).system.proj 0 m))

namespace Evaluation

variable (A : Evaluation L d) (B : Evaluation K d')

/-- All levels for the identity embedding evaluate to sections on the same open. -/
private def level (A : Evaluation L d) (c : Emb) (q : c.P.Frame) :
    ∀ r, (L.mic c q).system.level r ≃+ c.sections M
  | 0 => A.val c q
  | r + 1 => (AddEquiv.ofBijective ((L.mic c q).system.step r)
      (stepBijective c (L.mic c q).system r)).trans (level A c q r)

private theorem level_step (c : Emb) (q : c.P.Frame) (r : ℕ) (m) :
    A.level c q (r + 1) m = A.level c q r ((L.mic c q).system.step r m) := rfl

private theorem level_scalar (c : Emb) (q : c.P.Frame) (r : ℕ)
    (b : (c.P.fiber r).B) (m) :
    A.level c q r (b • m) = (c.P.fiber r).augmentation b • A.level c q r m := by
  induction r with
  | zero => exact A.scalar c q b m
  | succ r ih =>
    rw [A.level_step, map_smulₛₗ, ih, augStep, A.level_step]

private theorem level_proj (c : Emb) (q : c.P.Frame) (r : ℕ) (m) :
    A.level c q r ((L.mic c q).system.proj r m) =
      A.val c q ((L.mic c q).system.proj 0 m) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [A.level_step, (L.mic c q).system.compat, ih]

private theorem level_res {a b : Emb} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
    (f : a.level r ⟶ b.level r) (hf) (m) :
    A.level a qa r (L.res qa qb r f hf m) =
      M.val.map (homOfLE f.openLE).op (A.level b qb r m) := by
  induction r with
  | zero => exact A.restrict qa qb f hf m
  | succ r ih =>
    obtain ⟨g, hg⟩ := chartRestriction a b f.openLE f.baseLE r
    rw [A.level_step, ← L.reduction qa qb r g f hg hf, ih, A.level_step]
    rfl

private theorem level_forms (c : Emb) (q : c.P.Frame) (r : ℕ) :
    let T := c.P.fiber r
    ∃ e : (L.mic c q).system.level r ⊗[T.B] T.Omega →+
        c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R,
      (∀ m b, e (m ⊗ₜ[T.B] T.d b) = A.level c q r m ⊗ₜ[c.base.R]
        KaehlerDifferential.D c.A c.base.R (T.augmentation b)) ∧
      ∀ m, e ((L.mic c q).connection.eval r m) =
        d.nabla c.toChart (A.val c q ((L.mic c q).system.proj 0 m)) := by
  induction r with
  | zero => exact A.forms c q
  | succ r ih =>
    obtain ⟨e, he, hconn⟩ := ih
    refine ⟨e.comp ((L.mic c q).system.formStep r), fun m b ↦ ?_, fun m ↦ ?_⟩
    · rw [AddMonoidHom.comp_apply, CrystalPresentation.ModuleSystem.formStep_tmul_d,
        he, augStep, A.level_step]
    · rw [AddMonoidHom.comp_apply, Connection.compat, hconn]

/-- Conjugate the map on sections by the chosen evaluations. -/
private def liftLevel (b : M ⟶ N) (c : Emb) (q : c.P.Frame) (r : ℕ) :
    (L.mic c q).system.level r →ₗ[(c.P.fiber r).B] (K.mic c q).system.level r :=
  let t : c.sections M ⟶ c.sections N := b.val.app (op c.U.1)
  { toFun := fun m ↦ (B.level c q r).symm (t (A.level c q r m))
    map_add' := fun m n ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun s m ↦ by
      apply (B.level c q r).injective
      rw [RingHom.id_apply, AddEquiv.apply_symm_apply, A.level_scalar, B.level_scalar,
        AddEquiv.apply_symm_apply, map_smul] }

private theorem liftLevel_apply (b : M ⟶ N) (c : Emb) (q : c.P.Frame) (r : ℕ) (m) :
    B.level c q r (A.liftLevel B b c q r m) = b.val.app (op c.U.1) (A.level c q r m) :=
  (B.level c q r).apply_symm_apply _

private def liftLimit (b : M ⟶ N) (c : Emb) (q : c.P.Frame) :
    (L.mic c q).system.limit →ₗ[c.P.CompletedRing] (K.mic c q).system.limit :=
  let p := AddEquiv.ofBijective ((K.mic c q).system.proj 0)
    ⟨projZeroInj c _, (K.mic c q).system.proj_surjective 0⟩
  { toFun := fun m ↦ p.symm (A.liftLevel B b c q 0 ((L.mic c q).system.proj 0 m))
    map_add' := fun m n ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun s m ↦ by
      have hp (x) : p (s • x) = c.P.scalarProjection 0 s • p x :=
        ((K.mic c q).system.proj 0).map_smulₛₗ _ _
      apply p.injective
      rw [RingHom.id_apply, p.apply_symm_apply, hp, p.apply_symm_apply, map_smulₛₗ, map_smul] }

private theorem liftLimit_zero (b : M ⟶ N) (c : Emb) (q : c.P.Frame) (m) :
    B.val c q ((K.mic c q).system.proj 0 (A.liftLimit B b c q m)) =
      b.val.app (op c.U.1) (A.val c q ((L.mic c q).system.proj 0 m)) := by
  let p := AddEquiv.ofBijective ((K.mic c q).system.proj 0)
    ⟨projZeroInj c _, (K.mic c q).system.proj_surjective 0⟩
  exact (congrArg (B.val c q) (p.apply_symm_apply
    (A.liftLevel B b c q 0 ((L.mic c q).system.proj 0 m)))).trans (A.liftLevel_apply B b c q 0 _)

private theorem lift_commutes (b : M ⟶ N) (c : Emb) (q : c.P.Frame) (r : ℕ) (m) :
    A.liftLevel B b c q r ((L.mic c q).system.proj r m) =
      (K.mic c q).system.proj r (A.liftLimit B b c q m) := by
  apply (B.level c q r).injective
  rw [A.liftLevel_apply, A.level_proj, B.level_proj, A.liftLimit_zero]

private theorem lift_natural (b : M ⟶ N) {i j : Emb} (qi : i.P.Frame) (qj : j.P.Frame)
    (r : ℕ) (f : i.level r ⟶ j.level r) (hf) (m) :
    A.liftLevel B b i qi r (L.res qi qj r f hf m) =
      K.res qi qj r f hf (A.liftLevel B b j qj r m) := by
  apply (B.level i qi r).injective
  rw [A.liftLevel_apply, B.level_res, A.liftLevel_apply, A.level_res]
  exact ConcreteCategory.congr_hom (b.val.naturality (homOfLE f.openLE).op) _

private theorem lift_horizontal (b : M ⟶ N) (hb : Horizontal d d' b)
    (c : Emb) (q : c.P.Frame) (r : ℕ) (m) :
    (A.liftLevel B b c q r).rTensor (c.P.fiber r).Omega ((L.mic c q).connection.eval r m) =
      (K.mic c q).connection.eval r (A.liftLimit B b c q m) := by
  obtain ⟨e, he, hconn⟩ := A.level_forms c q r
  obtain ⟨e', he', hconn'⟩ := B.level_forms c q r
  let t : c.sections M ⟶ c.sections N := b.val.app (op c.U.1)
  apply forms_injective (c.P.fiber r) (augBijective c r) (B.level c q r)
    (B.level_scalar c q r) e' he'
  rw [forms_natural (c.P.fiber r) (A.level c q r) (B.level c q r)
    (A.liftLevel B b c q r) t.hom e e' he he' (A.liftLevel_apply B b c q r),
    hconn, hconn', A.liftLimit_zero]
  exact hb c.toChart _

private def lift (b : M ⟶ N) (hb : Horizontal d d' b) : L ⟶ K where
  app c q :=
    { hom := A.liftLimit B b c q
      app := A.liftLevel B b c q
      commutes := A.lift_commutes B b c q
      horizontal := A.lift_horizontal B b hb c q }
  natural qi qj r f hf m := A.lift_natural B b qi qj r f hf m

end Evaluation

variable {F G : GlobalCris.Crystal H}

/-- The evaluation of a crystal on a self-embedded chart as a module on the
closed open. The explicit types keep the rings of scalars visible. -/
private def onChart (a : Association F M d) (c : Emb) :
    (fixedCrystal F c.toChart).value (c.P.fiber 0) ≃+ c.sections M :=
  a.value c

private def evalOfAssociation (a : Association F M d)
    (v : ∀ (c : Emb) (q : c.P.Frame), (L.mic c q).system.level 0 ≃ₗ[(c.P.fiber 0).B]
      (fixedCrystal F c.toChart).value (c.P.fiber 0))
    (hv : ∀ c q m, ((v c q).toLinearMap.rTensor (c.P.fiber 0).Omega)
        ((L.mic c q).connection.eval 0 m) =
      (fixedCrystal F c.toChart).connection (c.P.fiber 0)
        (v c q ((L.mic c q).system.proj 0 m)))
    (hr : ∀ (i j : Emb) qi qj (f : i.level 0 ⟶ j.level 0) h m,
      v i qi (L.res qi qj 0 f h m) =
        ((coefficients H).obj F).map f.op (v j qj m)) :
    Evaluation L d where
  val c q := (v c q).toAddEquiv.trans (onChart a c)
  scalar c q s m := by
    show onChart a c (v c q (s • m)) = _
    rw [map_smul]
    exact a.laws.scalar c s _
  restrict {i j} qi qj f h m := by
    show onChart a i (v i qi (L.res qi qj 0 f h m)) = _
    rw [hr]
    exact a.laws.restrict f _
  forms c q := by
    obtain ⟨e, he, hd⟩ := a.laws.connection c
    refine ⟨e.comp ((v c q).toLinearMap.rTensor (c.P.fiber 0).Omega).toAddMonoidHom,
      fun m s ↦ ?_, fun m ↦ ?_⟩
    · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul]
      exact he _ s
    · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hv]
      exact hd _

private theorem lift_framed (a : Association F M d) (a' : Association G N d')
    (b : M ⟶ N) (hb : Horizontal d d' b) :
    ∃ g : F ⟶ G, ∀ (c : Emb) (_ : c.P.Frame) (x),
      a'.value c (((coefficients H).map g).app (op (c.level 0)) x) =
        b.val.app (op c.U.1) (a.value c x) := by
  obtain ⟨E, v, hv, hr, _, hm⟩ := globalmic (selfEmbedding H)
  let A := evalOfAssociation (L := E.functor.obj F) a (fun c q ↦ v F c q 0)
    (fun c q ↦ hv F c q 0) (fun i j qi qj ↦ hr F i j qi qj 0)
  let B := evalOfAssociation (L := E.functor.obj G) a' (fun c q ↦ v G c q 0)
    (fun c q ↦ hv G c q 0) (fun i j qi qj ↦ hr G i j qi qj 0)
  obtain ⟨g, hg⟩ := E.functor.map_surjective (A.lift B b hb)
  refine ⟨g, fun c q x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := (v F c q 0).surjective x
  rw [← hm, hg]
  exact A.liftLevel_apply B b c q 0 m

private theorem hom_ext_framed (g g' : F ⟶ G)
    (h : ∀ (c : Emb) (_ : c.P.Frame) (x),
      ((coefficients H).map g).app (op (c.level 0)) x =
        ((coefficients H).map g').app (op (c.level 0)) x) : g = g' := by
  obtain ⟨E, v, _, _, _, hm⟩ := globalmic (selfEmbedding H)
  apply E.functor.map_injective
  apply GlobalMIC.Hom.ext
  funext c q
  apply CrystalMIC.hom_ext_limit
  apply LinearMap.ext
  intro m
  apply projZeroInj c ((E.functor.obj G).mic c q).system
  rw [← ((E.functor.map g).app c q).commutes, ← ((E.functor.map g').app c q).commutes]
  apply (v G c q 0).injective
  rw [hm, hm]
  exact h c q _

end Framed

section Descent

open TopologicalSpace

variable {F G : GlobalCris.Crystal H} {M N : H.X.Modules}
  {d : ZariskiConnection M} {d' : ZariskiConnection N}
  (a : Association F M d) (a' : Association G N d')

private def Matches (b : M ⟶ N) (g : F ⟶ G) : Prop :=
  ∀ (c : Emb) (x), a'.value c (((coefficients H).map g).app (op (c.level 0)) x) =
    b.val.app (op c.U.1) (a.value c x)

private theorem matches_of_framed (b : M ⟶ N) (g : F ⟶ G)
    (h : ∀ (c : Emb) (_ : c.P.Frame) (x),
      a'.value c (((coefficients H).map g).app (op (c.level 0)) x) =
        b.val.app (op c.U.1) (a.value c x)) : Matches a a' b g := by
  intro c m
  apply TopCat.Presheaf.IsSheaf.section_ext (F := N.val.presheaf) N.isSheaf
  intro x hx
  obtain ⟨i, hi, hU, hV, ⟨q⟩⟩ := framed_chart_within (selfEmbedding H) c.V c.U.1 x hx (c.over hx)
  obtain ⟨f, _⟩ := chartRestriction i c hU hV.le 0
  refine ⟨i.U.1, hU, hi, ?_⟩
  exact (a'.laws.restrict f _).symm.trans
    ((congrArg (a'.value i) (PresheafOfModules.naturality_apply
      ((coefficients H).map g) f.op m).symm).trans
    ((h i q _).trans ((congrArg (b.val.app (op i.U.1)) (a.laws.restrict f m)).trans
      (PresheafOfModules.naturality_apply b.val (homOfLE hU).op _))))

private theorem matches_crystal_ext {b : M ⟶ N} {g g' : F ⟶ G}
    (h : Matches a a' b g) (h' : Matches a a' b g') : g = g' :=
  hom_ext_framed g g' fun c _ x ↦ (a'.value c).injective ((h c x).trans (h' c x).symm)

/-- Sections on the chart obtained by conjugating a crystal morphism by the
two associations. Surjectivity of the augmentation suffices for linearity. -/
private def chartMap (g : F ⟶ G) (c : Emb) :
    M.val.obj (op c.U.1) ⟶ N.val.obj (op c.U.1) :=
  let t := ((coefficients H).map g).app (op (c.level 0))
  ModuleCat.ofHom
    { toFun := fun m ↦ (a'.value c) (t ((a.value c).symm m))
      map_add' := fun m n ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply]
        obtain ⟨s, hs⟩ := (c.P.fiber 0).surjective r
        have hs' : (show H.X.ringCatSheaf.obj.obj (op c.U.1) from
          (c.P.fiber 0).augmentation s) = r := hs
        obtain ⟨x, rfl⟩ := (a.value c).surjective m
        rw [← hs', ← a.laws.scalar, AddEquiv.symm_apply_apply,
          AddEquiv.symm_apply_apply, map_smul, a'.laws.scalar] }

private theorem chartMap_apply (g : F ⟶ G) (c : Emb) (x) :
    chartMap a a' g c (a.value c x) =
      a'.value c (((coefficients H).map g).app (op (c.level 0)) x) :=
  congrArg (fun m ↦ a'.value c (((coefficients H).map g).app (op (c.level 0)) m))
    ((a.value c).symm_apply_apply x)

private theorem chartMap_res (g : F ⟶ G) {i j : Emb} (hU : i.U.1 ≤ j.U.1)
    (hV : i.V.1 ≤ j.V.1) (x) :
    chartMap a a' g i (M.val.map (homOfLE hU).op x) =
      N.val.map (homOfLE hU).op (chartMap a a' g j x) := by
  obtain ⟨f, _⟩ := chartRestriction i j hU hV 0
  obtain ⟨m, rfl⟩ := (a.value j).surjective x
  exact (congrArg (chartMap a a' g i) (a.laws.restrict f m).symm).trans
    ((chartMap_apply a a' g i _).trans
    ((congrArg (a'.value i) (PresheafOfModules.naturality_apply
      ((coefficients H).map g) f.op m)).trans
    ((a'.laws.restrict f _).trans
      (congrArg (N.val.map (homOfLE hU).op) (chartMap_apply a a' g j m).symm))))

/-- The basis keeps both opens so that every refinement induces a crystalline
restriction. Its projection to opens of X is locally full. -/
private local instance embOrder : Preorder (EmbeddedChart (selfEmbedding H)) where
  le i j := i.U.1 ≤ j.U.1 ∧ i.V.1 ≤ j.V.1
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

private def chartOpens (H : Situation.{u}) [Smooth H.f] :
    EmbeddedChart (selfEmbedding H) ⥤ H.X.Opens where
  obj c := c.U.1
  map f := homOfLE (leOfHom f).1

private theorem chartAround (x : H.X) (U : H.X.Opens) (V : H.S.scheme.Opens)
    (hx : x ∈ U) (hf : H.f x ∈ V) :
    ∃ c : Emb, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 ≤ V := by
  obtain ⟨W, hW, hw, he⟩ := exists_isAffineOpen_mem_and_subset hf
  obtain ⟨c, hc, hu, hv, _⟩ := framed_chart_within (selfEmbedding H) ⟨W, hW⟩ U x hx hw
  exact ⟨c, hc, hu, hv.le.trans he⟩

private local instance chartDense : (chartOpens H).IsCoverDense
    (Opens.grothendieckTopology H.X.carrier) where
  is_cover U x hx := by
    obtain ⟨c, hc, h, _⟩ := chartAround (H := H) x U ⊤ hx trivial
    exact ⟨_, homOfLE h, ⟨⟨c, 𝟙 _, homOfLE h, Category.id_comp _⟩⟩, hc⟩

private local instance chartFull : (chartOpens H).IsLocallyFull
    (Opens.grothendieckTopology H.X.carrier) where
  functorPushforward_imageSieve_mem {i j} f x hx := by
    obtain ⟨c, hc, h, hv⟩ := chartAround (H := H) x i.U.1 (i.V.1 ⊓ j.V.1)
      hx ⟨i.over hx, j.over (leOfHom f hx)⟩
    let l : c ⟶ i := homOfLE ⟨h, hv.trans inf_le_left⟩
    let r : c ⟶ j := homOfLE ⟨h.trans (leOfHom f), hv.trans inf_le_right⟩
    exact ⟨_, (chartOpens H).map l, ⟨c, l, 𝟙 _, ⟨r, rfl⟩, (Category.id_comp _).symm⟩, hc⟩

private theorem matches_module_ext {b b' : M ⟶ N} {g : F ⟶ G}
    (h : Matches a a' b g) (h' : Matches a a' b' g) : b = b' := by
  apply (SheafOfModules.toSheaf H.X.ringCatSheaf).map_injective
  apply Sheaf.hom_ext
  let Q := (SheafOfModules.toSheaf H.X.ringCatSheaf).obj N
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := chartOpens H) (ℱ' := Q)).symm.injective
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨m, rfl⟩ := (a.value i.unop).surjective x
  exact (h i.unop m).symm.trans (h' i.unop m)

/-- Descend the additive maps using the basis of pairs, then check
linearity of the resulting map locally. -/
private theorem descend (g : F ⟶ G) : ∃ b : M ⟶ N, Matches a a' b g := by
  let Q := (SheafOfModules.toSheaf H.X.ringCatSheaf).obj N
  let α : (chartOpens H).op ⋙ M.val.presheaf ⟶ (chartOpens H).op ⋙ Q.obj :=
    { app := fun i ↦ AddCommGrpCat.ofHom (chartMap a a' g i.unop).hom.toAddMonoidHom
      naturality := fun i j f ↦ ConcreteCategory.hom_ext _ _ fun m ↦
        chartMap_res a a' g (i := j.unop) (j := i.unop)
          (leOfHom f.unop).1 (leOfHom f.unop).2 m }
  let β : M.val.presheaf ⟶ N.val.presheaf :=
    Functor.IsCoverDense.sheafHom (G := chartOpens H) (ℱ' := Q) α
  have hβ (c : Emb) (m : M.val.obj (op c.U.1)) :
      β.app (op c.U.1) m = chartMap a a' g c m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.IsCoverDense.sheafHom_restrict_eq (G := chartOpens H) (ℱ' := Q) α) (op c)) m
  have hlin : ∀ U (r : H.X.ringCatSheaf.obj.obj U) (m : M.val.obj U),
      β.app U (r • m) = r • β.app U m := by
    intro U r m
    apply TopCat.Presheaf.IsSheaf.section_ext (F := N.val.presheaf) N.isSheaf
    intro x hx
    obtain ⟨c, hc, h, _⟩ := chartAround (H := H) x U.unop ⊤ hx trivial
    refine ⟨c.U.1, h, hc, ?_⟩
    let f := (homOfLE h).op
    have hn (y : M.val.obj U) : N.val.map f (β.app U y) = β.app (op c.U.1) (M.val.map f y) :=
      (ConcreteCategory.congr_hom (β.naturality f) y).symm
    show N.val.map f (β.app U (r • m)) = N.val.map f (r • β.app U m)
    have hres (y : M.val.obj U) : N.val.map f (β.app U y) = chartMap a a' g c (M.val.map f y) :=
      (hn y).trans (hβ c _)
    let s := H.X.ringCatSheaf.obj.map f r
    exact (hres _).trans ((congrArg (chartMap a a' g c) (M.val.map_smul f r m)).trans
      (((chartMap a a' g c).hom.map_smul s (M.val.map f m)).trans
        ((congrArg (s • ·) (hres m).symm).trans (N.val.map_smul f r (β.app U m)).symm)))
  exact ⟨⟨PresheafOfModules.homMk β hlin⟩, fun c x ↦
    (chartMap_apply a a' g c x).symm.trans (hβ c _).symm⟩

end Descent

section FirstOrder

/-- Use the identity presentation on an arbitrary chart, as in GB §6.2. -/
private def selfChart (c : Chart H) : EmbeddedChart (selfEmbedding H) := by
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
  exact IsPullback.of_horiz_isIso ⟨by
    rw [hfst]
    exact (Category.id_comp c.U.2.fromSpec).trans (Category.comp_id _).symm⟩

/-- Naturality on the two first-order faces, as in the coefficient map
of GB §6.2. This argument works without a frame. -/
private theorem connection_natural {F G : GlobalCris.Crystal H}
    (v : F ⟶ G) (c : GlobalCris.Object H) [Algebra.FiniteType c.chart.A c.chart.base.R]
    (m : (fixedCrystal F c.chart).value c.D) :
    let X := c.D
    let vX : (fixedCrystal F c.chart).value X →ₗ[X.B] (fixedCrystal G c.chart).value X :=
      (((coefficients H).map v).app (op c)).hom
    vX.rTensor X.Omega ((fixedCrystal F c.chart).connection X m) =
      (fixedCrystal G c.chart).connection X (vX m) := by
  intro X vX
  obtain ⟨_, _, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r₀, hr₀, _⟩ := hsec .right
  obtain ⟨ιF, _, hιF, hιFc⟩ :=
    ((fixedCrystal F c.chart).existsUnique_connection X).exists.choose_spec l r₀ hl hr₀
  obtain ⟨ιG, hιGinj, hιG, hιGc⟩ :=
    ((fixedCrystal G c.chart).existsUnique_connection X).exists.choose_spec l r₀ hl hr₀
  let fl : (⟨c.chart, X.firstOrder⟩ : GlobalCris.Object H) ⟶ c := c.chart.fixed.map l.op
  let fr : (⟨c.chart, X.firstOrder⟩ : GlobalCris.Object H) ⟶ c := c.chart.fixed.map r₀.op
  let v1 : (fixedCrystal F c.chart).value X.firstOrder →ₗ[X.firstOrder.B]
      (fixedCrystal G c.chart).value X.firstOrder :=
    (((coefficients H).map v).app (op ⟨c.chart, X.firstOrder⟩)).hom
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let resF (u : (⟨c.chart, X.firstOrder⟩ : GlobalCris.Object H) ⟶ c)
      (n : (fixedCrystal F c.chart).value X) :
      (fixedCrystal F c.chart).value X.firstOrder :=
    ((coefficients H).obj F).map u.op n
  let resG (u : (⟨c.chart, X.firstOrder⟩ : GlobalCris.Object H) ⟶ c)
      (n : (fixedCrystal G c.chart).value X) :
      (fixedCrystal G c.chart).value X.firstOrder :=
    ((coefficients H).obj G).map u.op n
  have hnat : ∀ (u : (⟨c.chart, X.firstOrder⟩ : GlobalCris.Object H) ⟶ c)
      (n : (fixedCrystal F c.chart).value X),
      v1 (resF u n) = resG u (vX n) := fun u n ↦
    PresheafOfModules.naturality_apply ((coefficients H).map v) u.op n
  have hmap : ∀ t : (fixedCrystal F c.chart).value X ⊗[X.B] X.Omega,
      v1 (ιF t) = ιG (vX.rTensor X.Omega t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, map_add, map_add, map_add, ht₁, ht₂]
    | tmul n w =>
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      let wz : X.Omega := Submodule.Quotient.mk z
      show v1 (ιF (n ⊗ₜ[X.B] wz)) = ιG (vX.rTensor X.Omega (n ⊗ₜ[X.B] wz))
      have hF : ιF (n ⊗ₜ[X.B] wz) = q z • resF fr n := hιF n z
      have hG : ιG (vX n ⊗ₜ[X.B] wz) = q z • resG fr (vX n) := hιG (vX n) z
      rw [LinearMap.rTensor_tmul, hF, hG, v1.map_smul]
      exact congrArg (q z • ·) (hnat fr n)
  apply hιGinj
  have h1 : ιF ((fixedCrystal F c.chart).connection X m) =
      resF fl m - resF fr m := hιFc m
  have h2 : ιG ((fixedCrystal G c.chart).connection X (vX m)) =
      resG fl (vX m) - resG fr (vX m) := hιGc (vX m)
  rw [← hmap, h1, map_sub, h2, hnat fl m, hnat fr m]

variable {F G : GlobalCris.Crystal H} {M N : H.X.Modules}
  {d : ZariskiConnection M} {d' : ZariskiConnection N}
  (a : Association F M d) (a' : Association G N d')

private theorem matches_horizontal {b : M ⟶ N} {g : F ⟶ G} (h : Matches a a' b g) :
    Horizontal d d' b := by
  intro i z
  let c := selfChart i
  let T := c.P.fiber 0
  let u : (fixedCrystal F c.toChart).value T →ₗ[T.B] (fixedCrystal G c.toChart).value T :=
    (((coefficients H).map g).app (op (c.level 0))).hom
  let t : c.sections M ⟶ c.sections N := b.val.app (op c.U.1)
  obtain ⟨x, rfl⟩ := (onChart a c).surjective z
  obtain ⟨e, he, hconn⟩ := a.laws.connection c
  obtain ⟨e', he', hconn'⟩ := a'.laws.connection c
  have hnat : u.rTensor T.Omega ((fixedCrystal F c.toChart).connection T x) =
      (fixedCrystal G c.toChart).connection T (u x) :=
    @connection_natural H _ F G g (c.level 0) c.finiteType x
  have hc (y) : onChart a' c (u y) = t (onChart a c y) := h c y
  exact (congrArg (t.hom.rTensor (KaehlerDifferential c.A c.base.R)) (hconn x).symm).trans
    ((forms_natural T (onChart a c) (onChart a' c) u t.hom e e' he he' hc _).symm.trans
    ((congrArg e' hnat).trans ((hconn' (u x)).trans
      (congrArg (d'.nabla c.toChart) (hc x)))))

end FirstOrder

section Correspondence

variable {F G K : GlobalCris.Crystal H} {M N P : H.X.Modules}
  {d : ZariskiConnection M} {d' : ZariskiConnection N} {d'' : ZariskiConnection P}
  (a : Association F M d) (a' : Association G N d') (a'' : Association K P d'')

private theorem matches_id : Matches a a (𝟙 M) (𝟙 F) := by
  intro c x
  rw [(coefficients H).map_id]
  rfl

private theorem matches_comp {b : M ⟶ N} {b' : N ⟶ P} {g : F ⟶ G} {g' : G ⟶ K}
    (h : Matches a a' b g) (h' : Matches a' a'' b' g') :
    Matches a a'' (b ≫ b') (g ≫ g') := by
  intro c x
  rw [Functor.map_comp]
  exact (h' c _).trans (congrArg (b'.val.app (op c.U.1)) (h c x))

private theorem homCorrespondence :
    ∃ e : { b : M ⟶ N // Horizontal d d' b } ≃ (F ⟶ G),
      ∀ b, Matches a a' b.val (e b) := by
  have lift (b : { b : M ⟶ N // Horizontal d d' b }) : ∃ g, Matches a a' b.val g := by
    obtain ⟨g, hg⟩ := lift_framed a a' b.val b.property
    exact ⟨g, matches_of_framed a a' b.val g hg⟩
  choose f hf using lift
  have bij : Function.Bijective f := by
    constructor
    · intro b b' h
      exact Subtype.ext (matches_module_ext a a' (h ▸ hf b : Matches a a' b.val (f b')) (hf b'))
    · intro g
      obtain ⟨b, hb⟩ := descend a a' g
      let t := (⟨b, matches_horizontal a a' hb⟩ : { b : M ⟶ N // Horizontal d d' b })
      exact ⟨t, matches_crystal_ext a a' (hf t) hb⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

private theorem horizontal_inv (b : M ≅ N) (h : Horizontal d d' b.hom) :
    Horizontal d' d b.inv := by
  intro c z
  let t : c.sections M ⟶ c.sections N := b.hom.val.app (op c.U.1)
  let u : c.sections N ⟶ c.sections M := b.inv.val.app (op c.U.1)
  have ht : u.hom.comp t.hom = LinearMap.id :=
    congrArg (fun f : M ⟶ M ↦ (f.val.app (op c.U.1)).hom) b.hom_inv_id
  have hu : t (u z) = z :=
    congrArg (fun f : N ⟶ N ↦ f.val.app (op c.U.1) z) b.inv_hom_id
  have eq : t.hom.rTensor (KaehlerDifferential c.A c.base.R) (d.nabla c (u z)) =
      d'.nabla c (t (u z)) := h c _
  rw [hu] at eq
  show u.hom.rTensor (KaehlerDifferential c.A c.base.R) (d'.nabla c z) = d.nabla c (u z)
  rw [← eq, ← LinearMap.rTensor_comp_apply, ht, LinearMap.rTensor_id_apply]

/-- Inverses are preserved in both directions by uniqueness on sections. -/
private theorem isoCorrespondence :
    ∃ e : { b : M ≅ N // Horizontal d d' b.hom } ≃ (F ≅ G),
      ∀ b, Matches a a' b.val.hom (e b).hom := by
  obtain ⟨p, hp⟩ := homCorrespondence a a'
  obtain ⟨q, hq⟩ := homCorrespondence a' a
  have lift (b : { b : M ≅ N // Horizontal d d' b.hom }) :
      ∃ g : F ≅ G, Matches a a' b.val.hom g.hom := by
    let t := (⟨b.val.hom, b.property⟩ : { b : M ⟶ N // Horizontal d d' b })
    let u := (⟨b.val.inv, horizontal_inv b.val b.property⟩ : { b : N ⟶ M // Horizontal d' d b })
    have ht : Matches a a' b.val.hom (p t) := hp t
    have hu : Matches a' a b.val.inv (q u) := hq u
    have ht' := matches_comp a a' a ht hu
    have hu' := matches_comp a' a a' hu ht
    rw [b.val.hom_inv_id] at ht'
    rw [b.val.inv_hom_id] at hu'
    exact ⟨⟨p t, q u, matches_crystal_ext a a ht' (matches_id a),
      matches_crystal_ext a' a' hu' (matches_id a')⟩, ht⟩
  choose f hf using lift
  have bij : Function.Bijective f := by
    constructor
    · intro b b' h
      have hb := hf b
      rw [h] at hb
      exact Subtype.ext (Iso.ext (matches_module_ext a a' hb (hf b')))
    · intro g
      obtain ⟨t, ht⟩ := descend a a' g.hom
      obtain ⟨u, hu⟩ := descend a' a g.inv
      have ht' := matches_comp a a' a ht hu
      have hu' := matches_comp a' a a' hu ht
      rw [g.hom_inv_id] at ht'
      rw [g.inv_hom_id] at hu'
      let b : M ≅ N := ⟨t, u, matches_module_ext a a ht' (matches_id a),
        matches_module_ext a' a' hu' (matches_id a')⟩
      let s := (⟨b, matches_horizontal a a' ht⟩ : { b : M ≅ N // Horizontal d d' b.hom })
      exact ⟨s, Iso.ext (matches_crystal_ext a a' (hf s) ht)⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

end Correspondence

public section

variable {F G K : GlobalCris.Crystal H} {M N P : H.X.Modules}
  {d : ZariskiConnection M} {d' : ZariskiConnection N} {d'' : ZariskiConnection P}
  (a : Association F M d) (a' : Association G N d') (a'' : Association K P d'')

/-- Paper: GB Proposition 6.1.6, p. 32. For two given associations, horizontal
module maps correspond to maps of crystals. The hypotheses for constructing
the associations are unnecessary once both are given. -/
def horizontalHomEquiv :
    { b : M ⟶ N // ∀ (c : Chart H) (z : c.sections M),
      let bU : c.sections M ⟶ c.sections N := b.val.app (op c.U.1)
      TensorProduct.map bU.hom (LinearMap.id (R := c.base.R) (M := KaehlerDifferential c.A c.base.R))
        (d.nabla c z) = d'.nabla c (bU z) } ≃ (F ⟶ G) :=
  (homCorrespondence a a').choose

/-- Paper: GB Proposition 6.1.6, p. 32. A horizontal morphism has a unique
lift inducing the prescribed map on every self-embedded chart. -/
theorem horizontalHomEquiv_eq_iff (b) (g : F ⟶ G) :
    horizontalHomEquiv a a' b = g ↔
      ∀ (c : Emb) (x), a'.value c (((coefficients H).map g).app (op (c.level 0)) x) =
        b.val.val.app (op c.U.1) (a.value c x) := by
  have h : Matches a a' b.val (horizontalHomEquiv a a' b) := (homCorrespondence a a').choose_spec b
  exact ⟨fun e ↦ e ▸ h, matches_crystal_ext a a' h⟩

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. A horizontal identification of
the source connection with the target connection is equivalently an
identification of their associated crystals, in the same direction. -/
def horizontalIsoEquiv :
    { b : M ≅ N // ∀ (c : Chart H) (z : c.sections M),
      let bU : c.sections M ⟶ c.sections N := b.hom.val.app (op c.U.1)
      TensorProduct.map bU.hom (LinearMap.id (R := c.base.R) (M := KaehlerDifferential c.A c.base.R))
        (d.nabla c z) = d'.nabla c (bU z) } ≃ (F ≅ G) :=
  (isoCorrespondence a a').choose

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The two identifications correspond
exactly when the square with the specified associations commutes on sections. -/
theorem horizontalIsoEquiv_eq_iff (b) (g : F ≅ G) :
    horizontalIsoEquiv a a' b = g ↔
      ∀ (c : Emb) (x), a'.value c (((coefficients H).map g.hom).app (op (c.level 0)) x) =
        b.val.hom.val.app (op c.U.1) (a.value c x) := by
  have h : Matches a a' b.val.hom (horizontalIsoEquiv a a' b).hom :=
    (isoCorrespondence a a').choose_spec b
  constructor
  · rintro rfl
    exact h
  · exact fun hg ↦ Iso.ext (matches_crystal_ext a a' h hg)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Forgetting the inverse recovers
the lift of the underlying horizontal morphism. -/
theorem horizontalIsoEquiv_hom (b) :
    (horizontalIsoEquiv a a' b).hom = horizontalHomEquiv a a' ⟨b.val.hom, b.property⟩ :=
  ((horizontalHomEquiv_eq_iff a a' _ _).mpr
    ((horizontalIsoEquiv_eq_iff a a' b _).mp rfl)).symm

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The identity identification lifts
to the identity of the associated crystal. -/
theorem horizontalIsoEquiv_refl :
    horizontalIsoEquiv a a ⟨Iso.refl M, fun _ _ ↦ LinearMap.rTensor_id_apply ..⟩ = Iso.refl F :=
  (horizontalIsoEquiv_eq_iff a a _ _).mpr (matches_id a)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Successive horizontal identifications
compose compatibly with the chosen associations, even when the three
connections are given independently. -/
theorem horizontalIsoEquiv_trans (b b' b'') (h : b''.val = b.val ≪≫ b'.val) :
    horizontalIsoEquiv a a'' b'' = horizontalIsoEquiv a a' b ≪≫ horizontalIsoEquiv a' a'' b' := by
  apply (horizontalIsoEquiv_eq_iff a a'' b'' _).mpr
  rw [h]
  exact matches_comp a a' a'' ((horizontalIsoEquiv_eq_iff a a' b _).mp rfl)
    ((horizontalIsoEquiv_eq_iff a' a'' b' _).mp rfl)

end

end Masullo.ADIV
