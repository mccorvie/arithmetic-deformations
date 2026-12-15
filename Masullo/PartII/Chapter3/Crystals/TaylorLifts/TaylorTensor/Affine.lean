module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Connection
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Coordinates

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Transfer the product formula through the three given associations. The first
factorial quotient has bijective augmentation. Passing through this ring
isomorphism is needed even on a self-embedded chart.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris FibreConnection
open scoped MonoidalCategory TensorProduct
universe u

section Scalars

private theorem transfer {R S : Type u} [CommRing R] [CommRing S] (q : R ≃+* S)
    {L M N : ModuleCat.{u} R} {L' M' N' : ModuleCat.{u} S}
    (l : L ≃+ L') (m : M ≃+ M') (n : N ≃+ N')
    (hl : ∀ r x, l (r • x) = q r • l x) (hm : ∀ r x, m (r • x) = q r • m x)
    (hn : ∀ r x, n (r • x) = q r • n x)
    (e : L ⊗[R] M ≃ₗ[R] N) :
    ∃ b : L' ⊗[S] M' ≃ₗ[S] N', ∀ x y, b (l x ⊗ₜ[S] m y) = n (e (x ⊗ₜ[R] y)) := by
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  let u : L ≃ₛₗ[q.toRingHom] L' := { l with map_smul' := hl }
  let v : M ≃ₛₗ[q.toRingHom] M' := { m with map_smul' := hm }
  let w : N ≃ₛₗ[q.toRingHom] N' := { n with map_smul' := hn }
  let t := TensorProduct.congr u v
  let b : L' ⊗[S] M' ≃ₗ[S] N' := t.symm.trans (e.trans w)
  exact ⟨b, fun x y => congrArg (fun z => w (e z)) (t.symm_apply_apply (x ⊗ₜ[R] y))⟩

-- As in the forms comparison of Sec4Lifts_Horizontal.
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
        (fun b ↦ (Submodule.Quotient.mk_eq_zero D).mpr
          (Submodule.subset_span (Set.mem_range_self b)))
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

private theorem compare_forms {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (T : Cris S) {L M : ModuleCat.{u} T.B}
    {L' M' : ModuleCat.{u} S.R} (l : L ≃+ L') (m : M ≃+ M')
    (e : L ⊗[T.B] T.Omega →+ L' ⊗[S.R] KaehlerDifferential A S.R)
    (d : M ⊗[T.B] T.Omega →+ M' ⊗[S.R] KaehlerDifferential A S.R)
    (he : ∀ x b, e (x ⊗ₜ[T.B] T.d b) =
      l x ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation b))
    (hd : ∀ y b, d (y ⊗ₜ[T.B] T.d b) =
      m y ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation b))
    (f : L →ₗ[T.B] M) (g : L' →ₗ[S.R] M') (h : ∀ x, g (l x) = m (f x))
    (t : L ⊗[T.B] T.Omega) :
    d (f.rTensor T.Omega t) = g.rTensor (KaehlerDifferential A S.R) (e t) := by
  have eq : d.comp (f.rTensor T.Omega).toAddMonoidHom =
      (g.rTensor (KaehlerDifferential A S.R)).toAddMonoidHom.comp e := by
    apply forms_ext T
    intro x b
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
      LinearMap.rTensor_tmul, hd, he, LinearMap.rTensor_tmul, h]
  exact DFunLike.congr_fun eq t

end Scalars

variable {H : Situation.{u}} [Smooth H.f]
local notation "Emb" => EmbeddedChart (selfEmbedding H)
variable {F G E : GlobalCris.Crystal H} {M N L : H.X.Modules}
  {d : ZariskiConnection M} {d' : ZariskiConnection N} {d'' : ZariskiConnection L}
  (a : Association F M d) (b : Association G N d') (c : Association E L d'')
  (φ : coeff F ⊗ coeff G ≅ coeff E)

/-- Evaluation of the association with the chart rings made explicit. -/
@[expose] def read (U : Emb) : moduleAt F (U.level 0) ≃+ U.sections M := a.value U

private theorem sectionTensor_exists (U : Emb) :
    ∃ e : U.sections M ⊗[U.base.R] U.sections N ≃ₗ[U.base.R] U.sections L,
      ∀ x y, e (read a U x ⊗ₜ[U.base.R] read b U y) =
        read c U (crystalPair φ.hom (U.level 0) x y) := by
  let Y := U.level 0
  let q : Y.D.B ≃+* U.base.R :=
    RingEquiv.ofBijective Y.D.augmentation.toRingHom (level_zero U.P)
  let h : moduleAt F Y ⊗[Y.D.B] moduleAt G Y ≃ₗ[Y.D.B] moduleAt E Y :=
    ((PresheafOfModules.evaluation _ (op Y)).mapIso φ).toLinearEquiv
  exact transfer q (read a U) (read b U) (read c U) (a.laws.scalar U)
    (b.laws.scalar U) (c.laws.scalar U) h

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The actual tensor comparison on the affine
open, for any specified identification of the crystalline product. -/
def sectionTensor (U : Emb) :
    U.sections M ⊗[U.base.R] U.sections N ≃ₗ[U.base.R] U.sections L :=
  (sectionTensor_exists a b c φ U).choose

/-- A pair of crystalline sections maps to the tensor of their values. -/
theorem sectionTensor_apply (U : Emb) (x : moduleAt F (U.level 0)) (y : moduleAt G (U.level 0)) :
    sectionTensor a b c φ U (read a U x ⊗ₜ[U.base.R] read b U y) =
      read c U (crystalPair φ.hom (U.level 0) x y) :=
  (sectionTensor_exists a b c φ U).choose_spec x y

/-- The affine comparison commutes with restriction, including changes
of the self-embedded presentation of the same affine. -/
theorem sectionTensor_restrict {U V : Emb} (f : U.level 0 ⟶ V.level 0)
    (x : V.sections M) (y : V.sections N) :
    sectionTensor a b c φ U
      ((show U.sections M from M.val.map (homOfLE f.openLE).op x) ⊗ₜ[U.base.R]
       (show U.sections N from N.val.map (homOfLE f.openLE).op y)) =
    L.val.map (homOfLE f.openLE).op (sectionTensor a b c φ V (x ⊗ₜ[V.base.R] y)) := by
  obtain ⟨x, rfl⟩ := (read a V).surjective x
  obtain ⟨y, rfl⟩ := (read b V).surjective y
  exact (congrArg (sectionTensor a b c φ U) (congrArg₂ (TensorProduct.tmul U.base.R)
    (a.laws.restrict f x).symm (b.laws.restrict f y).symm)).trans
    ((sectionTensor_apply a b c φ U _ _).trans
      ((congrArg (read c U) (crystalPair_map φ.hom f x y)).trans
        ((c.laws.restrict f _).trans (congrArg (L.val.map (homOfLE f.openLE).op)
          (sectionTensor_apply a b c φ V _ _).symm))))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On affine sections the product transport
induces the tensor connection. Each term applies the given connection to
one factor, leaving the other fixed, with differentials on the right. -/
theorem sectionTensor_nabla (U : Emb) (x : U.sections M) (y : U.sections N) :
    let t := TensorProduct.curry (sectionTensor a b c φ U).toLinearMap
    let Ω := KaehlerDifferential U.A U.base.R
    d''.nabla U.toChart (t x y) =
      (t.flip y).rTensor Ω (d.nabla U.toChart x) +
      (t x).rTensor Ω (d'.nabla U.toChart y) := by
  intro t Ω
  obtain ⟨x, rfl⟩ := (read a U).surjective x
  obtain ⟨y, rfl⟩ := (read b U).surjective y
  let T := U.P.fiber 0
  let z := crystalPair φ.hom (U.level 0)
  have he (m n) : t (read a U m) (read b U n) = read c U (z m n) :=
    sectionTensor_apply a b c φ U m n
  obtain ⟨i, hi, hx⟩ := a.laws.connection U
  obtain ⟨j, hj, hy⟩ := b.laws.connection U
  obtain ⟨k, hk, hz⟩ := c.laws.connection U
  have h₁ := compare_forms T (read a U) (read c U) i k hi hk (z.flip y)
    (t.flip (read b U y)) (fun v => he v y) ((fixedCrystal F U.toChart).connection T x)
  have h₂ := compare_forms T (read b U) (read c U) j k hj hk (z x)
    (t (read a U x)) (he x) ((fixedCrystal G U.toChart).connection T y)
  rw [he]
  exact (hz _).symm.trans ((congrArg k
    (@connection_crystalPair H F G E φ.hom (U.level 0) U.finiteType x y)).trans
    ((k.map_add _ _).trans (congrArg₂ (· + ·)
      (h₁.trans (congrArg ((t.flip (read b U y)).rTensor Ω) (hx x)))
      (h₂.trans (congrArg ((t (read a U x)).rTensor Ω) (hy y))))))

section Restrictions
-- As in Sec4Lifts_Horizontal, the identity embedding allows us to use
-- every chart and to compare any two presentations over a refinement.
/-- Use the identity presentation on an arbitrary chart, as in GB §6.2. -/
@[expose] def selfChart (c : Chart H) : EmbeddedChart (selfEmbedding H) := by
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

/-- On the affine basis the comparison is natural for all refinements.
The chart `selfChart U` realizes this formula for every ordinary chart U. -/
theorem sectionTensor_restrict_of_le {U V : Emb} (h : U.U.1 ≤ V.U.1) (hv : U.V.1 ≤ V.V.1)
    (x : V.sections M) (y : V.sections N) :
    sectionTensor a b c φ U
      ((show U.sections M from M.val.map (homOfLE h).op x) ⊗ₜ[U.base.R]
       (show U.sections N from N.val.map (homOfLE h).op y)) =
    L.val.map (homOfLE h).op (sectionTensor a b c φ V (x ⊗ₜ[V.base.R] y)) := by
  obtain ⟨f, _⟩ := chartRestriction U V h hv 0
  exact sectionTensor_restrict a b c φ f x y

end Restrictions

section Unit
local notation "OS" => SheafOfModules.unit H.X.ringCatSheaf
variable (ψ : PresheafOfModulesOfCommRing.unit (crystallineRings H) ≅ coeff E)

private def unitClosed : ClosedSections E (OS) where
  value Y hY :=
    let v : moduleAt E Y ≃ₗ[Y.D.B] Y.D.B :=
      ((PresheafOfModules.evaluation _ (op Y)).mapIso ψ.symm).toLinearEquiv
    v.toAddEquiv.trans (RingEquiv.ofBijective Y.D.augmentation.toRingHom hY).toAddEquiv
  scalar Y _ r x :=
    (congrArg Y.D.augmentation ((ψ.inv.app (op Y)).hom.map_smul r x)).trans
      (map_mul Y.D.augmentation _ _)
  natural {_ _} _ _ f x :=
    (congrArg _ (PresheafOfModules.naturality_apply ψ.inv f.op x)).trans (f.aug_comm _)

private theorem unitClosed_apply (Y : GlobalCris.Object H)
    (hY : Function.Bijective Y.D.augmentation) (x : Y.D.B) :
    (unitClosed ψ).value Y hY (ψ.hom.app (op Y) x) = Y.D.augmentation x :=
  congrArg Y.D.augmentation (congrArg (fun f => f.app (op Y) x) ψ.hom_inv_id)

private theorem unit_nabla (u : Glued (unitClosed ψ)) (U : Chart H) (x : U.base.R) :
    u.conn.nabla U x = (1 : U.base.R) ⊗ₜ[U.base.R] KaehlerDifferential.D U.A U.base.R x := by
  let Y := closed U
  obtain ⟨k, _, hk⟩ := u.compare Y Function.bijective_id
  have h1 : u.conn.nabla U (1 : U.base.R) = 0 :=
    (congrArg (u.conn.nabla U) (unitClosed_apply ψ Y Function.bijective_id 1).symm).trans
      ((hk _).symm.trans ((congrArg k
        (@connection_unit_one H E ψ.hom Y (chart_finiteType U))).trans k.map_zero))
  have h : x • (show U.sections (OS) from (1 : U.base.R)) = (x : U.base.R) := mul_one x
  exact (congrArg (u.conn.nabla U) h.symm).trans
    (by rw [TauCeti.ModuleConnection.leibniz, h1, smul_zero, zero_add]; rfl)

/-- Paper: Complete Example II.3.4.2.2, p. 185. The crystalline structure module gives
the actual structure sheaf, the universal differential and augmentation
as its specified association on every self-embedded chart. -/
theorem unitAssociation :
    ∃ (δ : ZariskiConnection (H := H) (OS)) (s : Association E (OS) δ),
      Integrable δ ∧ QuasiNilpotent (OS) δ ∧
      (∀ (U : Chart H) (x : U.base.R), δ.nabla U x =
        (1 : U.base.R) ⊗ₜ[U.base.R] KaehlerDifferential.D U.A U.base.R x) ∧
      ∀ (U : Emb) (x : (U.P.fiber 0).B),
        read s U (ψ.hom.app (op (U.level 0)) x) = (U.P.fiber 0).augmentation x := by
  let s := unitClosed ψ
  obtain ⟨u⟩ := s.glue
  let a : Association E (OS) u.conn :=
    { value := fun U => s.value (U.level 0) (level_zero U.P)
      laws := {
        scalar := fun U => s.scalar (U.level 0) (level_zero U.P)
        restrict := fun {U V} => s.natural (X := U.level 0) (Y := V.level 0)
          (level_zero U.P) (level_zero V.P)
        connection := fun U => u.compare (U.level 0) (level_zero U.P) } }
  exact ⟨u.conn, a, u.properties.1, u.properties.2, unit_nabla ψ u,
    fun U => unitClosed_apply ψ (U.level 0) (level_zero U.P)⟩

end Unit
end Masullo.ADIV.TaylorIdentification
