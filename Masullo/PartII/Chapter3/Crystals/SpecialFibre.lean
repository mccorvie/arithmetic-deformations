module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals
public import Masullo.PartII.Chapter3.Crystals.ResiduePDBase
public import Masullo.GeneralBases.Sec6b
import Masullo.PartII.Chapter3.Crystals.SpecialFibre_Imports

/-! The connection on the smooth scheme associated to reduced transport. -/

public section
noncomputable section
namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct MonoidalCategory
attribute [local instance] CrystalSpace.smooth
universe u

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On the special fibre the crystalline base
is Spec(A/I) with the zero ideal and its unique divided powers. -/
@[expose] def specialFibreSituation (B : CrystalSpace.{u}) : GlobalCris.Situation.{u} :=
  residuePDSituation (B := botDPRing (B.ring ⧸ B.prism.I)) B.toBase
    (RingHom.id _) (show (⊥ : Ideal _) ≤ _ from bot_le)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Use the whole affine base and the affine
open of the chosen presentation to evaluate a Zariski connection. -/
@[expose] def specialFibreChart (B : CrystalSpace.{u}) (C : DiagonalChart B.toBase) :
    GlobalCris.Chart (specialFibreSituation B) where
  V := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (B.ring ⧸ B.prism.I)))⟩
  U := ⟨C.U, C.affine⟩
  over := fun _ _ => trivial

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The commutative rings of the GB
crystalline site, with the prescribed restriction on each thickening. -/
@[expose] def crystallineRings (H : GlobalCris.Situation.{u}) :
    (GlobalCris.Object H)ᵒᵖ ⥤ CommRingCat.{u} where
  obj T := CommRingCat.of T.unop.D.B
  map t := CommRingCat.ofHom t.unop.ring

section SpecialFibreDiagrams
universe v w
variable {C : Type v} [Category.{w} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

private theorem sf_chartPullback_tensor (M N : PresheafOfModulesOfCommRing.{u} R) {i j : Cᵒᵖ}
    (g : i ⟶ j) :
    chartPullback R (M ⊗ N) g =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (R.map g).hom) (M.obj i) (N.obj i) ≫
        (chartPullback R M g ⊗ₘ chartPullback R N g) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).injective
  rw [chartPullback_homEquiv]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hM := chartPullback_one_tmul R M g m
  have hN := chartPullback_one_tmul R N g n
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hM hN
  exact (congrArg₂ (fun a b => a ⊗ₜ b) hM hN).symm

private theorem sf_finiteCartesian_unit : FiniteCartesian R (𝟙_ (PresheafOfModulesOfCommRing.{u} R)) := by
  refine ⟨fun i => ⟨inferInstanceAs (Module.Finite (R.obj i) (R.obj i)),
    inferInstanceAs (Module.Projective (R.obj i) (R.obj i))⟩, ?_⟩
  intro i j g
  let φ := (R.map g).hom
  let _ := φ.toAlgebra
  let _ : Module (R.obj i) (R.obj j) := Module.compHom (R.obj j) φ
  let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of (R.obj i) (R.obj i)) ≅
      ModuleCat.of (R.obj j) (R.obj j) :=
    (TensorProduct.AlgebraTensorModule.rid (R.obj i) (R.obj j) (R.obj j)).toModuleIso
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of (R.obj i) (R.obj i)) (ModuleCat.of (R.obj j) (R.obj j))
  have h : adj e.hom = (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).map g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one (φ x)
  have hc : chartPullback R (𝟙_ (PresheafOfModulesOfCommRing.{u} R)) g = e.hom := by
    apply adj.injective
    rw [h]
    exact chartPullback_homEquiv R _ g
  rw [hc]
  exact e.isIso_hom

private theorem sf_finiteCartesian_tensor {M N : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) (hN : FiniteCartesian R N) : FiniteCartesian R (M ⊗ N) := by
  refine ⟨fun i => ?_, fun {i j} g => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hM.1 i
    obtain ⟨h₃, h₄⟩ := hN.1 i
    exact ⟨inferInstanceAs (Module.Finite (R.obj i) (M.obj i ⊗[R.obj i] N.obj i)),
      inferInstanceAs (Module.Projective (R.obj i) (M.obj i ⊗[R.obj i] N.obj i))⟩
  · have h₁ := hM.2 g
    have h₂ := hN.2 g
    have h₃ : IsIso (chartPullback R M g ⊗ₘ chartPullback R N g) := inferInstance
    have hδ : IsIso (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (R.map g).hom)
        (M.obj i) (N.obj i)) := by
      rw [← Functor.Monoidal.μIso_inv]
      infer_instance
    rw [sf_chartPullback_tensor]
    exact IsIso.comp_isIso' hδ h₃

private theorem sf_finiteCartesian_isMonoidal :
    ObjectProperty.IsMonoidal (C := PresheafOfModulesOfCommRing.{u} R) (FiniteCartesian R) where
  prop_unit := sf_finiteCartesian_unit R
  prop_tensor _ _ h₁ h₂ := sf_finiteCartesian_tensor R h₁ h₂

end SpecialFibreDiagrams

section SpecialFibreRestriction
universe v w
variable {H : GlobalCris.Situation.{u}} {K : Type v} [Category.{w} K]

private theorem sf_restrict_finiteCartesian (V : K ⥤ GlobalCris.Object H)
    (E : GlobalCris.Crystal H) (hE : ∀ T : GlobalCris.Object H,
      let M : ModuleCat.{u} T.D.B := ((GlobalCris.coefficients H).obj E).obj (op T)
      Module.Finite T.D.B M ∧ Module.Projective T.D.B M) :
    FiniteCartesian (V.op ⋙ crystallineRings H)
      ((PresheafOfModules.pushforward₀OfCommRingCat V (crystallineRings H)).obj
        ((GlobalCris.coefficients H).obj E)) := by
  refine ⟨fun i => hE (V.obj i.unop), fun {i j} g => ?_⟩
  let M' : PresheafOfModules.{u} (crystallineRings H ⋙ forget₂ _ RingCat) :=
    (GlobalCris.coefficients H).obj E
  have hc := (GlobalCris.coefficients_isCrystal E).2 (V.map g.unop)
  have h2 : chartPullback (crystallineRings H) M' (V.map g.unop).op =
      ((ModuleCat.extendRestrictScalarsAdj ((crystallineRings H).map (V.map g.unop).op).hom).homEquiv
        _ _).symm (M'.map (V.map g.unop).op) :=
    (Equiv.eq_symm_apply _).2 (chartPullback_homEquiv _ M' _)
  have key : IsIso (chartPullback (crystallineRings H) M' (V.op.map g)) := by
    rw [Functor.op_map, h2]
    exact hc
  rw [← chartPullback_pushforward₀] at key
  exact key

/-- The finite projective crystals of the theorem. -/
private def sf_P (H : GlobalCris.Situation.{u}) : ObjectProperty (GlobalCris.Crystal H) :=
  fun E => ∀ T : GlobalCris.Object H,
    let M : ModuleCat.{u} T.D.B := ((GlobalCris.coefficients H).obj E).obj (op T)
    Module.Finite T.D.B M ∧ Module.Projective T.D.B M

/-- The coefficient presheaf of a finite projective crystal over the commutative rings. -/
private def sf_coeff (E : (sf_P H).FullSubcategory) :
    PresheafOfModulesOfCommRing.{u} (crystallineRings H) :=
  (GlobalCris.coefficients H).obj E.obj

/-- Restriction of finite projective crystals along a diagram of basis objects. -/
private def sf_restrict (V : K ⥤ GlobalCris.Object H) :
    (sf_P H).FullSubcategory ⥤
      ObjectProperty.FullSubcategory (FiniteCartesian (V.op ⋙ crystallineRings H)) :=
  ObjectProperty.lift _ ((sf_P H).ι ⋙ GlobalCris.coefficients H ⋙
      PresheafOfModules.pushforward₀OfCommRingCat V (crystallineRings H))
    (fun E => sf_restrict_finiteCartesian V E.obj E.property)

/-- Reduction of the final clause of Theorem 4.1.4 to the equivalence property
of restriction and the tensor closure of finite projective crystals. -/
private theorem sf_conclusion (V : K ⥤ GlobalCris.Object H) [(sf_restrict V).IsEquivalence]
    (htens : ∀ E₁ E₂ : (sf_P H).FullSubcategory, ∃ E : (sf_P H).FullSubcategory,
      Nonempty (sf_coeff E ≅ sf_coeff E₁ ⊗ sf_coeff E₂)) :
    let O := crystallineRings H
    let P : ObjectProperty (GlobalCris.Crystal H) := fun E => ∀ T : GlobalCris.Object H,
      let M : ModuleCat.{u} T.D.B := ((GlobalCris.coefficients H).obj E).obj (op T)
      Module.Finite T.D.B M ∧ Module.Projective T.D.B M
    let Q : ObjectProperty _ := FiniteCartesian (V.op ⋙ O)
    let coeff (E : P.FullSubcategory) : PresheafOfModulesOfCommRing.{u} O :=
      (GlobalCris.coefficients H).obj E.obj
    ∃ e : P.FullSubcategory ≌ ObjectProperty.FullSubcategory Q,
      Nonempty (e.functor ⋙ ObjectProperty.ι Q ≅ P.ι ⋙ GlobalCris.coefficients H ⋙
        PresheafOfModules.pushforward₀OfCommRingCat V O) ∧
      Q.IsMonoidal ∧ ∀ E₁ E₂ : P.FullSubcategory, ∃ E : P.FullSubcategory,
        Nonempty (coeff E ≅ coeff E₁ ⊗ coeff E₂) :=
  ⟨(sf_restrict V).asEquivalence, ⟨ObjectProperty.liftCompιIso _ _ _⟩,
    sf_finiteCartesian_isMonoidal _, htens⟩

end SpecialFibreRestriction

section SpecialFibreDescent
universe v w
variable {H : GlobalCris.Situation.{u}} {K : Type v} [Category.{w} K]

private theorem sf_cartesian (E : (sf_P H).FullSubcategory) :
    FiniteCartesian (crystallineRings H) (sf_coeff E) :=
  sf_restrict_finiteCartesian (𝟭 _) E.obj E.property

/-- Finite projective cartesian coefficients satisfy descent by gluing the coordinates
in a dual frame, since the structure rings themselves satisfy descent. -/
private theorem sf_bundle (M : PresheafOfModulesOfCommRing.{u} (crystallineRings H))
    (hM : FiniteCartesian (crystallineRings H) M) :
    ∃ E : (sf_P H).FullSubcategory, sf_coeff E = M := by
  have hc {T T' : GlobalCris.Object H} (f : T ⟶ T') : GlobalCris.CartesianAt M f := by
    have e := (Equiv.eq_symm_apply _).2 (chartPullback_homEquiv (crystallineRings H) M f.op)
    have hi := hM.2 f.op
    rw [e] at hi
    exact hi
  have hr : Presieve.IsSheaf (GlobalCris.zariski H) (crystallineRings H ⋙ forget CommRingCat) :=
    Presieve.isSheaf_iso (GlobalCris.zariski H)
      (Functor.isoWhiskerLeft (PresheafOfModules.unit (GlobalCris.rings H)).presheaf
        AddCommGrpCat.coyonedaObjIsoForget) ((GlobalCris.structure_crystal H).1.1 _)
  have hs : Presheaf.IsSheaf (GlobalCris.zariski H) M.presheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun _ S hS => projective_sheafFor M hM S (hr S hS)
  obtain ⟨E, he⟩ := GlobalCris.exists_crystal_of_isCrystal (H := H) M
    ⟨⟨hs, fun _ _ f _ => hc f⟩, @hc⟩
  refine ⟨⟨E, ?_⟩, he⟩
  intro T
  rw [he]
  exact hM.1 (op T)

private theorem sf_tensor (E₁ E₂ : (sf_P H).FullSubcategory) :
    ∃ E : (sf_P H).FullSubcategory, Nonempty (sf_coeff E ≅ sf_coeff E₁ ⊗ sf_coeff E₂) := by
  obtain ⟨E, hE⟩ := sf_bundle _ (sf_finiteCartesian_tensor _ (sf_cartesian E₁) (sf_cartesian E₂))
  exact ⟨E, ⟨eqToIso hE⟩⟩

private theorem sf_equivalence (V : K ⥤ GlobalCris.Object H) [V.op.Initial]
    (triv : ∀ (T : GlobalCris.Object H) {L : Type (u+1)} [Category.{u} L]
      (F : CostructuredArrow V.op (op T) ⥤ L)
      [∀ {x y} (p : x ⟶ y), IsIso (F.map p)],
      ∃ (M : L) (e : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom) :
    (sf_restrict V).IsEquivalence := by
  let U := (sf_P H).ι ⋙ GlobalCris.coefficients H
  have := GlobalCris.coefficients_full H
  have := GlobalCris.coefficients_faithful H
  have h (X Y : (sf_P H).FullSubcategory) :=
    restriction_bijective V (crystallineRings H) (M' := sf_coeff Y) (sf_cartesian X)
  have : (sf_restrict V).Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ := (h X Y).2 f.hom
    obtain ⟨t, ht⟩ := U.map_surjective (show U.obj X ⟶ U.obj Y from g)
    exact ⟨t, ObjectProperty.hom_ext _ ((congrArg
      (PresheafOfModules.pushforward₀OfCommRingCat V (crystallineRings H)).map ht).trans hg)⟩
  have : (sf_restrict V).Faithful := by
    constructor
    intro X Y f g e
    apply U.map_injective
    exact (h X Y).1 (congrArg (fun k => k.hom) e)
  have : (sf_restrict V).EssSurj := by
    constructor
    intro Y
    obtain ⟨M, hM, ⟨e⟩⟩ := ChartDescent.extend_of_trivial V (crystallineRings H)
      Y.property (fun T F _ => triv T.unop F)
    obtain ⟨E, rfl⟩ := sf_bundle M hM
    exact ⟨E, ⟨ObjectProperty.isoMk _ e⟩⟩
  exact {}

end SpecialFibreDescent

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Restriction of finite projective GB
crystals to all positive PD quotients of all affine diagonals is a tensor
equivalence. Quotient maps preserve powers, base scalars and named
generators, also under restriction and enlargement of the charts. -/
theorem specialFibre_equivalence (B : CrystalSpace.{u}) (_hc : B.prism.IsICrystalline) :
    let H := specialFibreSituation B
    let J := (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
    let D := fun i : J => i.1.1.pdEnvelope i.1.2.len
    let O := crystallineRings H
    let P : ObjectProperty (GlobalCris.Crystal H) := fun E => ∀ T : GlobalCris.Object H,
      let M : ModuleCat.{u} T.D.B := ((GlobalCris.coefficients H).obj E).obj (op T)
      Module.Finite T.D.B M ∧ Module.Projective T.D.B M
    ∃ (V : Jᵒᵖ ⥤ GlobalCris.Object H) (π : ∀ i : J, (D i).object ⟶ (V.obj (op i)).D.B),
      (∀ i : J, let n := OrderDual.ofDual i.2
        let T := V.obj (op i)
        T.chart.V.1 = ⊤ ∧ Function.Surjective (π i).toRingHom ∧
        RingHom.ker (π i).toRingHom = truncationIdeal (D i).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n ∧
        (∀ z : B.ring ⧸ B.prism.I, (π i).toRingHom ((D i).structureMap.toRingHom z) =
          algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)) ∧
        ∃ hU : T.chart.U.1 = i.1.1.U, ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
          T.D.augmentation ((π i).toRingHom ((D i).algebraMap.toRingHom (MvPolynomial.X x))) =
            B.scheme.presheaf.map (eqToHom hU).op x.2.val) ∧
      (∀ {i j : J} (t : i ⟶ j), let h : i.1.1.Refines j.1.1 := leOfHom t.1.1
        ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
          (V.map t.op).ring ((π i).toRingHom ((D i).algebraMap.toRingHom (MvPolynomial.X x))) =
            (π j).toRingHom ((D j).algebraMap.toRingHom (MvPolynomial.X (t.1.2.toOrderHom x.1,
              ⟨(B.scheme.presheaf.map (homOfLE h.subset).op) x.2.val, h.members _ x.2.property⟩)))) ∧
      let Q : ObjectProperty _ := FiniteCartesian (V.op ⋙ O)
      let coeff (E : P.FullSubcategory) : PresheafOfModulesOfCommRing.{u} O :=
        (GlobalCris.coefficients H).obj E.obj
      ∃ e : P.FullSubcategory ≌ ObjectProperty.FullSubcategory Q,
        Nonempty (e.functor ⋙ ObjectProperty.ι Q ≅ P.ι ⋙ GlobalCris.coefficients H ⋙
          PresheafOfModules.pushforward₀OfCommRingCat V O) ∧
        Q.IsMonoidal ∧ ∀ E₁ E₂ : P.FullSubcategory, ∃ E : P.FullSubcategory,
          Nonempty (coeff E ≅ coeff E₁ ⊗ coeff E₂) := by
  intro H J D O P
  obtain ⟨V, π, hπ, hmap, hi, ht⟩ := SpecialFibre.presentation B
  have := sf_equivalence V ht
  exact ⟨V, π, hπ, hmap, sf_conclusion V sf_tensor⟩

end Masullo.ADIV
