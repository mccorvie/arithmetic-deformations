module

public import Masullo.PartII.Chapter3.Crystals.SpecialFibre
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4. Restrict the prismatic coefficient to precision
(1,n), then extend scalars to the factorial PD quotients. The resulting
crystal is independent of the choice of an adic realization. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u v w

section BaseChange

variable {C : Type v} [Category.{w} C] {K : Type*} [Category* K]
  {R : Cᵒᵖ ⥤ CommRingCat.{u}} {W : Kᵒᵖ ⥤ CommRingCat.{u}}
  {F : PresheafOfModulesOfCommRing.{u} R}

private theorem transition (hF : FiniteCartesian R F)
    {i j : Cᵒᵖ} (t : i ⟶ j) {A D : CommRingCat.{u}}
    (a : R.obj i →+* A) (b : R.obj j →+* D) (r : A →+* D)
    (hr : b.comp (R.map t).hom = r.comp a) :
    ∃ g : (extendScalars a).obj (F.obj i) ⟶
        (restrictScalars r).obj ((extendScalars b).obj (F.obj j)),
      IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm g) ∧
      ∀ x : F.obj i, g (gen a x) = gen b (F.map t x) := by
  have := hF.2 t
  obtain ⟨e, he⟩ := comp_iso _ _ _ hr (asIso (chartPullback R F t))
  let l := (extendScalarsComp a r).app (F.obj i)
  let f := l.symm ≪≫ e
  refine ⟨((extendRestrictScalarsAdj r).homEquiv _ _) f.hom, ?_, fun x => ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact f.isIso_hom
  · have hl : l.hom (gen (r.comp a) x) = gen r (gen a x) :=
      extendScalarsComp_hom_app_one_tmul _ _ _ _
    exact (congrArg f.hom hl.symm).trans
      ((congrArg (fun k => k (gen (r.comp a) x)) (l.hom_inv_id_assoc e.hom)).trans
        ((he x).trans (congrArg (fun y : F.obj j => gen b y) (chartPullback_one_tmul R F t x))))

/-- Scalar extension of a cartesian coefficient along a map of diagrams.
The description on generators is retained after any isomorphism of the result. -/
private theorem baseChange (hF : FiniteCartesian R F) (J : Kᵒᵖ ⥤ Cᵒᵖ)
    (q : ∀ i, R.obj (J.obj i) →+* W.obj i)
    (hq : ∀ {i j} (t : i ⟶ j), (q j).comp (R.map (J.map t)).hom = (W.map t).hom.comp (q i)) :
    ∃ M : PresheafOfModulesOfCommRing.{u} W, FiniteCartesian W M ∧
      ∀ L : PresheafOfModulesOfCommRing.{u} W, (M ≅ L) →
        ∃ e : ∀ i, (extendScalars (q i)).obj (F.obj (J.obj i)) ≅ L.obj i,
          ∀ {i j} (t : i ⟶ j) (x : F.obj (J.obj i)),
            L.map t ((e i).hom (gen (q i) x)) =
              (e j).hom (gen (q j) (F.map (J.map t) x)) := by
  have tr {i j} (t : i ⟶ j) :=
    transition hF (J.map t) (A := W.obj i) (D := W.obj j) (q i) (q j) _ (hq t)
  let M : PresheafOfModulesOfCommRing.{u} W := {
    obj := fun i => (extendScalars (q i)).obj (F.obj (J.obj i))
    map := fun t => (tr t).choose
    map_id := fun i => by
      apply gen_ext_iso (Iso.refl ((extendScalars (q i)).obj (F.obj (J.obj i))))
      intro x
      have he : F.map (J.map (𝟙 i)) x = x :=
        (F.congr_map_apply (J.map_id i) x).trans (congrArg (fun k => k x) (F.map_id _))
      exact ((tr (𝟙 i)).choose_spec.2 x).trans (congrArg (fun y => gen (q i) y) he)
    map_comp := fun {i j k} t s => by
      apply gen_ext_iso (Iso.refl ((extendScalars (q i)).obj (F.obj (J.obj i))))
      intro x
      have he := (F.congr_map_apply (J.map_comp t s) x).trans
        (F.map_comp_apply (J.map t) (J.map s) x)
      exact ((tr (t ≫ s)).choose_spec.2 x).trans
        ((congrArg (fun y => gen (q k) y) he).trans
          (((tr s).choose_spec.2 _).symm.trans
            (congrArg (tr s).choose ((tr t).choose_spec.2 x).symm))) }
  refine ⟨M, ⟨fun i => extend_finite (q i) (Iso.refl _) (hF.1 _), fun {_ _} t => ?_⟩,
    fun L f => ⟨fun i => (PresheafOfModules.evaluation _ i).mapIso f, ?_⟩⟩
  · rw [chartPullback_eq]
    exact (tr t).choose_spec.1
  · intro i j t x
    exact (PresheafOfModules.naturality_apply f.hom t (gen (q i) x)).symm.trans
      (congrArg (f.hom.app j) ((tr t).choose_spec.2 x))

end BaseChange

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i)) (SimplexCategory.len (Prod.snd (Prod.fst i)))

section Presentations

variable (B) in
/-- The presentation supplied by the special fibre equivalence. -/
structure Presentation where
  V : Towerᵒᵖ ⥤ GlobalCris.Object Sp
  π : ∀ i : Tower, (Env i).object ⟶ (V.obj (op i)).D.B
  top : ∀ i, (V.obj (op i)).chart.V.1 = ⊤
  surj : ∀ i, Function.Surjective (π i).toRingHom
  ker : ∀ i, RingHom.ker (π i).toRingHom =
    (pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val
  base : ∀ i (z : A₀), (π i).toRingHom ((Env i).structureMap.toRingHom z) =
    algebraMap (V.obj (op i)).chart.A (V.obj (op i)).D.B
      (openScalars (𝟙 _) (V.obj (op i)).chart.V.1 z)
  closed : ∀ i, (V.obj (op i)).chart.U.1 = i.1.1.U
  coord : ∀ i (x : Fin (i.1.2.len+1) × i.1.1.V),
    (V.obj (op i)).D.augmentation ((π i).toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))) =
      B.scheme.presheaf.map (eqToHom (closed i)).op x.2.val
  subst : ∀ {i j : Tower} (t : i ⟶ j), let h : i.1.1.Refines j.1.1 := leOfHom t.1.1
    ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
      (V.map t.op).ring ((π i).toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))) =
        (π j).toRingHom ((Env j).algebraMap.toRingHom (MvPolynomial.X (t.1.2.toOrderHom x.1,
          ⟨(B.scheme.presheaf.map (homOfLE h.subset).op) x.2.val, h.members _ x.2.property⟩)))

/-- Base sections on smaller opens are restrictions. -/
theorem scalar_res {R : Type u} [CommRing R] {G : GlobalPrism R}
    {U V : (Spec (CommRingCat.of (R ⧸ G.I))).Opens} (h : V ≤ U) (z : R ⧸ G.I) :
    (Spec (CommRingCat.of (R ⧸ G.I))).presheaf.map (homOfLE h).op (openScalars (𝟙 _) U z) =
      openScalars (𝟙 _) V z := by
  unfold openScalars
  simp only [Scheme.Hom.id_appTop, Category.id_comp, ← ConcreteCategory.comp_apply]
  rfl

/-- The specified action on generators determines the entire PD map. -/
theorem Presentation.natural (P : Presentation B) {i j : Tower} (t : i ⟶ j) :
    (P.V.map t.op).ring.comp (P.π i).toRingHom = (P.π j).toRingHom.comp
      (DiagonalChart.pdMap_exists (leOfHom t.1.1) t.1.2).exists.choose := by
  let k := (DiagonalChart.pdMap_exists (leOfHom t.1.1) t.1.2).exists.choose
  have hk := (DiagonalChart.pdMap_exists (leOfHom t.1.1) t.1.2).exists.choose_spec
  let f := P.V.map t.op
  have h : f.ring.comp (P.π i).toRingHom = (P.π j).toRingHom.comp k := by
    have hb : (f.ring.comp (P.π i).toRingHom).comp (Env i).structureMap.toRingHom =
        ((P.π j).toRingHom.comp k).comp (Env i).structureMap.toRingHom := by
      refine RingHom.ext fun z => ?_
      have hz : k ((Env i).structureMap.toRingHom z) = (Env j).structureMap.toRingHom z := by
        rw [← (Env i).algebraMap_comp, ← (Env j).algebraMap_comp]
        exact (RingHom.congr_fun hk.2 (MvPolynomial.C z)).trans
          (congrArg (Env j).algebraMap.toRingHom (MvPolynomial.rename_C _ _))
      simp only [RingHom.comp_apply, hz]
      exact (congrArg f.ring (P.base i z)).trans ((f.base_comm _).trans
        ((congrArg (algebraMap (P.V.obj (op j)).chart.A (P.V.obj (op j)).D.B)
          (scalar_res (G := B.prism) f.baseLE z)).trans (P.base j z).symm))
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (envelopeHom_ext (Env i) (P.V.obj (op j)).D.B
        (.mk' (f.pd.comp _ (P.π i).isDPMorphism))
        (.mk' ((P.π j).isDPMorphism.comp _ hk.1)) ?_ ?_)
    · exact DividedPowers.DPMorphism.ext (funext fun z => RingHom.congr_fun hb z)
    · apply MvPolynomial.ringHom_ext
      · rw [← (Env i).algebraMap_comp] at hb
        exact fun z => RingHom.congr_fun hb z
      · intro x
        exact (P.subst t x).trans (congrArg (P.π j).toRingHom
          ((RingHom.congr_fun hk.2 (MvPolynomial.X x)).trans
            (congrArg (Env j).algebraMap.toRingHom (MvPolynomial.rename_X _ _))).symm)
  exact h

/-- At order n the weighted precision ideal reduces into the factorial ideal. -/
private theorem Presentation.bound (P : Presentation B) (i : Tower) :
    i.1.1.precisionIdeal i.1.2.len B.normalization 1 (OrderDual.ofDual i.2) ≤
      RingHom.ker ((P.π i).toRingHom.comp (i.1.1.reduction i.1.2.len B.normalization)) := by
  rw [← RingHom.comap_ker, P.ker, DiagonalChart.precisionIdeal]
  refine sup_le ?_ (Ideal.map_le_iff_le_comap.mp (i.1.1.reduction_upper _ _ _))
  obtain ⟨e, he⟩ := i.1.1.discrete_fibre i.1.2.len B.normalization
  rw [PNat.one_coe, pow_one]
  intro x hx
  rw [Ideal.mem_comap, ← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  exact Ideal.zero_mem _

/-- Whole charts of first parameter precision, with varying factorial order. -/
@[expose] def index (i : Tower) : PrecisionIndex B.toBase :=
  (i.1, (1, OrderDual.ofDual i.2))

/-- The corresponding object of the finite prismatic site. -/
@[expose] def site (i : Tower) : PrismaticOpen B.normalization B.toBase := ⟨index i, ⊤⟩

/-- The arrow between whole charts associated to a substitution and truncation. -/
@[expose] def siteMap {i j : Tower} (t : i ⟶ j) : site j ⟶ site i :=
  ⟨(t.1, homOfLE (show (index i).2 ≤ (index j).2 from ⟨le_rfl, leOfHom t.2⟩)), le_top⟩

variable (B) in
private def sites : Towerᵒᵖᵒᵖ ⥤ (PrismaticOpen B.normalization B.toBase)ᵒᵖ where
  obj i := op (site i.unop.unop)
  map t := (siteMap t.unop.unop).op
  map_id _ := rfl
  map_comp _ _ := rfl

private def Presentation.quot (P : Presentation B) (i : Tower) :
    i.1.1.coefficient i.1.2.len B.normalization 1 (OrderDual.ofDual i.2) →+* (P.V.obj (op i)).D.B :=
  Ideal.Quotient.lift _ ((P.π i).toRingHom.comp (i.1.1.reduction i.1.2.len B.normalization))
    (fun _ hx => P.bound i hx)

/-- The coefficient homomorphism from the whole affine chart. -/
def Presentation.scalar (P : Presentation B) (i : Tower) : (site i).sections →+* (P.V.obj (op i)).D.B :=
  (P.quot i).comp (Scheme.ΓSpecIso _).hom.hom

private theorem Presentation.square (P : Presentation B) {i j : Tower} (t : i ⟶ j) :
    (P.scalar j).comp ((O).map (siteMap t).op).hom =
      (P.V.map t.op).ring.comp (P.scalar i) := by
  let p := DiagonalChart.coefficientMap B.normalization (leOfHom t.1.1) t.1.2
    (le_rfl : (1 : ℕ+) ≤ 1) (show OrderDual.ofDual j.2 ≤ OrderDual.ofDual i.2 from leOfHom t.2)
  apply (AffineCharts.spec_square (CommRingCat.ofHom p)
    ((P.V.map t.op).ring.comp (P.quot i)) (P.quot j)).mpr
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun x => ?_
  have h := RingHom.congr_fun (P.natural t) (i.1.1.reduction i.1.2.len B.normalization x)
  exact ((congrArg (P.π j).toRingHom (RingHom.congr_fun
    (DiagonalChart.reduction_natural B.normalization (leOfHom t.1.1) t.1.2) x)).symm.trans h.symm)

/-- Evaluation on the residue class of an envelope element. -/
theorem Presentation.scalar_apply (P : Presentation B) (i : Tower)
    (y : i.1.1.envelope i.1.2.len B.normalization) :
    P.scalar i ((Scheme.ΓSpecIso _).inv
      (Ideal.Quotient.mk (i.1.1.precisionIdeal i.1.2.len B.normalization
        1 (OrderDual.ofDual i.2)) y)) =
      (P.π i).toRingHom (i.1.1.reduction i.1.2.len B.normalization y) := by
  let R := CommRingCat.of (i.1.1.coefficient i.1.2.len B.normalization 1 (OrderDual.ofDual i.2))
  exact congrArg (P.quot i) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id
    (Ideal.Quotient.mk _ y))

end Presentations

/-- A finite projective crystal, tested on every object of the crystalline basis. -/
@[expose] def FiniteCrystal (E : GlobalCris.Crystal Sp) : Prop :=
  ∀ T : GlobalCris.Object Sp,
    let M : ModuleCat.{u} T.D.B := ((GlobalCris.coefficients Sp).obj E).obj (op T)
    Module.Finite T.D.B M ∧ Module.Projective T.D.B M

/-- Evaluation of a scalar extension isomorphism on a generator. -/
@[expose] def onGen {R S : Type u} [CommRing R] [CommRing S] {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (q : R →+* S) (e : (extendScalars q).obj M ≅ N) (x : M) : N :=
  ((extendRestrictScalarsAdj q).homEquiv _ _ e.hom) x

/-- The identifications at the quotient charts of the equivalence. -/
structure Evaluation (P : Presentation B) (F : Bundle) (E : GlobalCris.Crystal Sp) where
  e : ∀ i : Tower, (extendScalars (R := (site i).sections) (S := (P.V.obj (op i)).D.B) (P.scalar i)).obj (F.obj.obj (op (site i))) ≅
    ((GlobalCris.coefficients Sp).obj E).obj (op (P.V.obj (op i)))
  natural : ∀ {i j : Tower} (t : i ⟶ j) x,
    ((GlobalCris.coefficients Sp).obj E).map (P.V.map t.op).op
      (onGen (R := (site i).sections) (S := (P.V.obj (op i)).D.B) (P.scalar i) (e i) x) =
      onGen (R := (site j).sections) (S := (P.V.obj (op j)).D.B) (P.scalar j) (e j) (F.obj.map (siteMap t).op x)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The first parameter levels of the given bundle
produce one finite projective crystal on the full GB site. -/
theorem crystal_exists (hc : B.prism.IsICrystalline) (F : Bundle) :
    ∃ (P : Presentation B) (E : GlobalCris.Crystal Sp), FiniteCrystal E ∧
      Nonempty (Evaluation P F E) := by
  obtain ⟨V, π, hπ, ht, e, ⟨he⟩, _⟩ := specialFibre_equivalence B hc
  let P : Presentation B := ⟨V, π, fun i => (hπ i).1, fun i => (hπ i).2.1,
    fun i => (hπ i).2.2.1, fun i => (hπ i).2.2.2.1, fun i => (hπ i).2.2.2.2.choose,
    fun i => (hπ i).2.2.2.2.choose_spec, ht⟩
  let W := V.op ⋙ crystallineRings Sp
  obtain ⟨M, hM, h⟩ := baseChange (R := O) (W := W) (F := F.obj) F.property.2 (sites B)
    (fun i => P.scalar i.unop.unop) (fun {_ _} t => P.square t.unop.unop)
  let Y : ObjectProperty.FullSubcategory (FiniteCartesian W) := ⟨M, hM⟩
  let E := e.inverse.obj Y
  let a := (ObjectProperty.ι (FiniteCartesian W)).mapIso (e.counitIso.app Y).symm ≪≫ he.app E
  obtain ⟨b, hb⟩ := h _ a
  exact ⟨P, E.obj, E.property, ⟨⟨fun i => b (op (op i)), fun {_ _} t => hb t.op.op⟩⟩⟩

end Masullo.ADIV.FibreConnection
