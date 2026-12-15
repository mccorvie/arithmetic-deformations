module

public import Masullo.PartII.Chapter3.Completed.SiteSections
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
public import StacksFrontier.Topology.Sheaves.Modules.DeRhamExistence
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.Homology.Perfect.Defs
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.DirectSum.Module
import Masullo.PartII.Chapter3.Completed.DeRhamComparison_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §3.2. De Rham comparison, proper finiteness, and the multiplicative group. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry DirectSum Classical
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The exterior algebra of relative forms comes
from the structural map from the inverse image of the base sheaf to the structure
sheaf of the source. -/
@[expose] def deRhamAlgebras {S : Scheme.{u}} (g : X ⟶ S) :=
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).homEquiv
    S.sheaf X.sheaf).symm ⟨g.c⟩
  AlgebraicGeometry.SheafOfModules.differentialAlgebras (X := X.toRingedSpace) φ

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The relative de Rham complex of a scheme morphism,
with the exterior differential on sheaves of inverse-image base modules. -/
@[expose] def relativeDeRhamComplex {S : Scheme.{u}} (g : X ⟶ S) :
    CochainComplex (_root_.SheafOfModules.{u} (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf))) ℕ :=
  AlgebraicGeometry.SheafOfModules.relativeDeRhamComplex (deRhamAlgebras g)

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The sheaf of scalars for the relative de Rham
differential is the inverse image of the structure sheaf of the base. -/
@[expose] def deRhamBaseRing : TopCat.Sheaf RingCat.{u} X.carrier :=
  AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj (Spec (CommRingCat.of (A ⧸ G.I))).sheaf)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The underlying presheaf of A₀-modules of a sheaf
of inverse-image base modules. The scalar map comes from the given structure morphism. -/
@[expose] def baseModulePresheaf :
    _root_.SheafOfModules.{u} (deRhamBaseRing f) ⥤ X.Opensᵒᵖ ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  let S := Spec (CommRingCat.of (A ⧸ G.I))
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app S.sheaf
  let h : (⊤ : X.Opens) ≤ (TopologicalSpace.Opens.map f.base).obj ⊤ := fun _ _ => trivial
  let φ := ((B.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp (Scheme.ΓSpecIso _).inv.hom
  SheafOfModules.forget _ ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Taking the underlying presheaf over A₀ preserves zero morphisms. -/
theorem baseModulePresheaf_preservesZero : (baseModulePresheaf f).PreservesZeroMorphisms :=
  by
    constructor
    intro M P
    ext U x
    rfl

section

private theorem natInjectiveResolution {D : Type*} [Category D] [Abelian D]
    [EnoughInjectives D] (K : CochainComplex D ℕ) :
    ∃ L : CochainComplex D ℕ, (∀ n, Injective (L.X n)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let _ := HasDerivedCategory.standard D
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      (K.extend ComplexShape.embeddingUpNat) 0
  let _ : L.IsStrictlyGE 0 := hLge
  let ι := L.ιStupidTrunc ComplexShape.embeddingUpNat
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv ι
  let F := e.extendFunctor D
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, fun n => hL (n : ℤ), k, ?_⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. A bounded-below injective resolution of the
actual relative de Rham complex as sheaves of inverse-image base modules. -/
theorem deRham_resolution_exists :
    ∃ K : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ, (∀ n, Injective (K.X n)) ∧
      ∃ t : relativeDeRhamComplex f ⟶ K, QuasiIso t := by
  let _ : EnoughInjectives (_root_.SheafOfModules.{u} (deRhamBaseRing f)) :=
    IsGrothendieckAbelian.enoughInjectives
  exact natInjectiveResolution (relativeDeRhamComplex f)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. A complex computing Zariski hypercohomology
of relative differential forms over each open. -/
@[expose] def deRhamCochains : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ :=
  letI := baseModulePresheaf_preservesZero f
  let K := (deRham_resolution_exists f).choose.extend ComplexShape.embeddingUpNat
  (((baseModulePresheaf f).mapHomologicalComplex _).obj K).asFunctor

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Zariski de Rham hypercohomology with its
A₀-linear restriction maps. -/
@[expose] def deRhamSections : X.Opensᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  deRhamCochains f ⋙ DerivedCategory.Q

section

private theorem singleMapFromCycle {R : Type*} [CommRing R]
    (K : CochainComplex (ModuleCat R) ℤ) (z : K.X 0) (hz : K.d 0 1 z = 0) :
    ∃! k : (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K,
      k.f 0 ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).inv 1) = z := by
  let φ : ModuleCat.of R R ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) z)
  have hφ : φ 1 = z := LinearMap.toSpanSingleton_apply_one R (K.X 0) z
  have h (i : ℤ) (hi : (ComplexShape.up ℤ).Rel 0 i) : φ ≫ K.d 0 i = 0 := by
    have : i = 1 := hi.symm
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (congrArg (K.d 0 1) hφ).trans hz
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)
  refine ⟨HomologicalComplex.mkHomFromSingle φ h, ?_, ?_⟩
  · change (HomologicalComplex.mkHomFromSingle φ h).f 0 (e.inv 1) = z
    rw [HomologicalComplex.mkHomFromSingle_f, ← ModuleCat.comp_apply]
    exact (congrArg (fun g : ModuleCat.of R R ⟶ K.X 0 => g 1) (e.inv_hom_id_assoc φ)).trans hφ
  · intro k hk
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.mkHomFromSingle_f]
    apply (cancel_epi e.inv).mp
    change e.inv ≫ k.f 0 = e.inv ≫ e.hom ≫ φ
    rw [e.inv_hom_id_assoc]
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring (hk.trans hφ.symm)

private theorem deRham_d_one (U : X.Opensᵒᵖ) :
    ((relativeDeRhamComplex f).d 0 1).val.app U
      ((deRhamAlgebras f).exterior.one.eval U) = 0 := by
  open AlgebraicGeometry.SheafOfModules in
  have h := deRhamComplex_degreeZero (deRhamAlgebras f)
    (deRhamDifferential (deRhamAlgebras f)) U 1
  simp only [one_smul] at h
  refine (eq_of_heq h).trans ?_
  simp only [exactOne, PresheafOfModulesOfCommRing.Derivation'.app_apply,
    PresheafOfModulesOfCommRing.Derivation.d_one, map_zero]
  rfl

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The de Rham unit is the image of the exterior
algebra unit in degree zero under the chosen resolution of differential forms. -/
theorem deRhamUnit_exists :
    let M := ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)
    let K := (deRham_resolution_exists f).choose
    let t := (deRham_resolution_exists f).choose_spec.2.choose
    let α := (((baseModulePresheaf f).map (t.f 0 ≫
      (K.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv)).app (op ⊤))
    ∃! k : (CochainComplex.singleFunctor _ 0).obj M ⟶ (deRhamCochains f).obj (op ⊤),
      (k.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A ⧸ G.I)) =
        α ((deRhamAlgebras f).exterior.one.eval (op ⊤)) := by
  dsimp only
  apply singleMapFromCycle
  let K := (deRham_resolution_exists f).choose
  let C : CochainComplex (_root_.SheafOfModules (deRhamBaseRing f)) ℕ := relativeDeRhamComplex f
  let t : C ⟶ K := (deRham_resolution_exists f).choose_spec.2.choose
  let e := ComplexShape.embeddingUpNat
  let F := baseModulePresheaf f
  let U : X.Opensᵒᵖ := op ⊤
  let z : (F.obj (C.X 0)).obj U := (deRhamAlgebras f).exterior.one.eval U
  have h :
      t.f 0 ≫ (K.extendXIso e (i := 0) rfl).inv ≫ (K.extend e).d 0 1 =
        C.d 0 1 ≫ t.f 1 ≫ (K.extendXIso e (i := 1) rfl).inv := by
    have hd := K.extend_d_eq e (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl
    rw [hd, Iso.inv_hom_id_assoc, ← Category.assoc, t.comm, Category.assoc]
  change ((F.map ((K.extend e).d 0 1)).app U)
    ((F.map (t.f 0 ≫ (K.extendXIso e (i := 0) rfl).inv)).app U z) = 0
  rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, ← F.map_comp, Category.assoc, h,
    F.map_comp, NatTrans.comp_app, ModuleCat.comp_apply]
  have hz : (F.map (C.d 0 1)).app U z = 0 := deRham_d_one f U
  rw [hz, map_zero]

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The class of the constant relative zero-form 1 in D(A₀). -/
@[expose] def deRhamUnit :
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶
      (deRhamSections f).obj (op ⊤) :=
  DerivedCategory.Q.map (deRhamUnit_exists f).exists.choose

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The comparison on scalars in degree zero is
induced by the actual quotient map A → A₀. -/
theorem scalarReduction_exists (G : GlobalPrism A) :
    let q := Ideal.Quotient.mk G.I
    let M := ModuleCat.of A A
    let T := ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)
    ∃! k : (ModuleCat.extendScalars q).obj M ⟶ T, ∀ x : A,
      ((ModuleCat.extendRestrictScalarsAdj q).homEquiv M T k) x = q x := by
  dsimp only
  let q := Ideal.Quotient.mk G.I
  let M := ModuleCat.of A A
  let T := ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)
  let e := (ModuleCat.extendRestrictScalarsAdj q).homEquiv M T
  let g : M ⟶ (ModuleCat.restrictScalars q).obj T := ModuleCat.ofHom
    { toFun := q
      map_add' := q.map_add
      map_smul' := q.map_mul }
  have hg (x : A) : g x = q x := rfl
  refine ⟨e.symm g, fun x => ?_, fun k hk => e.injective ?_⟩
  · change e (e.symm g) x = q x
    rw [e.apply_symm_apply]
    exact hg x
  · rw [e.apply_symm_apply]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (hk x).trans (hg x).symm)

section

private theorem finiteProjective_single (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M] :
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M)) := by
  let P := (CochainComplex.singleFunctor (ModuleCat A) 0).obj M
  have h (i : ℤ) : Module.Finite A (P.X i) ∧ Module.Projective A (P.X i) := by
    by_cases hi : i = 0
    · subst i
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have : Subsingleton (P.X i) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  exact ⟨P, 0, 0, inferInstance, inferInstance, fun i => (h i).1, fun i => (h i).2, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The quotient A/I is perfect over A. A regular
generator gives a resolution by two copies of A. -/
private theorem specialFibre_perfect (N : Normalization G) :
    StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I) := by
  let U := ModuleCat.of A A
  let Q := ModuleCat.of A (A ⧸ G.I)
  let S := CochainComplex.singleFunctor (ModuleCat A) 0
  have hQ : StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj (S.obj Q)) := by
    rcases N.principal with h | ⟨x, hx, h⟩
    · let e := (Submodule.quotEquivOfEqBot G.I h).symm
      have : Module.Finite A Q := Module.Finite.equiv e
      have : Module.Projective A Q := Module.Projective.of_equiv' e
      exact finiteProjective_single Q
    · let m : U ⟶ U := ModuleCat.ofHom (LinearMap.mulLeft A x)
      let q : U ⟶ Q := ModuleCat.ofHom G.I.mkQ
      let C := ShortComplex.mk m q (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ▸ Ideal.mem_span_singleton.mpr (dvd_mul_right x y)))
      have hC : C.ShortExact := by
        apply ModuleCat.shortComplex_shortExact
        · intro y
          change Ideal.Quotient.mk G.I y = 0 ↔ ∃ z, x * z = y
          rw [Ideal.Quotient.eq_zero_iff_mem, h, Ideal.mem_span_singleton]
          exact exists_congr fun _ => eq_comm
        · exact hx
        · exact G.I.mkQ_surjective
      have : PreservesFiniteLimits S := inferInstanceAs (PreservesFiniteLimits (HomologicalComplex.single _ (.up ℤ) 0))
      have : PreservesFiniteColimits S := inferInstanceAs (PreservesFiniteColimits (HomologicalComplex.single _ (.up ℤ) 0))
      have : Mono C.f := hC.mono_f
      have : Epi C.g := hC.epi_g
      exact (StacksDraft.Perfect.isPerfect_of_distinguished _ (DerivedCategory.triangleOfSES_distinguished (hC.map S))).1
        (finiteProjective_single U) (finiteProjective_single U)
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨k⟩⟩ := hQ
  exact ⟨P, a, b, ha, hb, hf, hp, ⟨(DerivedCategory.singleFunctorIsoCompQ _ 0).app Q ≪≫ k⟩⟩
end

section
local notation "Pairs" => DiagonalChart f × SimplexCategory

/-- Forget the simplicial degree and chosen generators, retaining the open of a chart. -/
private def chartProjection : Pairs ⥤ X.Opensᵒᵖ where
  obj i := op i.1.U
  map g := (homOfLE (DiagonalChart.Refines.subset (leOfHom g.1))).op

private def pdSubstitution {i j : Pairs} (g : i ⟶ j) :
    ModuleCat.of (A ⧸ G.I) (i.1.completedPD i.2.len) ⟶
      ModuleCat.of (A ⧸ G.I) (j.1.completedPD j.2.len) :=
  let k : i.1.completedPD i.2.len →ₐ[A ⧸ G.I] j.1.completedPD j.2.len :=
    { DiagonalChart.completedPDMap (leOfHom g.1) g.2 with
      commutes' := DiagonalChart.completedPDMap_commutes (leOfHom g.1) g.2 }
  ModuleCat.ofHom k.toLinearMap

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The module diagram of completed PD envelopes
acts on arrows by chart and position substitution. -/
private def pdDiagram [Smooth f] (hc : G.IsICrystalline) : Pairs ⥤ (ModuleCat.{u} (A ⧸ G.I)) := by
  let D := PrismaticOpen.completedDiagram f N ⋙ DerivedCategory.singleFunctor _ 0 ⋙ derivedReduction G
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0
  let t (i : Pairs) : D.obj i ⟶ S.obj (ModuleCat.of _ (i.1.completedPD i.2.len)) := i.1.derivedFibreMap i.2.len N
  have ht (i : Pairs) : IsIso (t i) := i.1.derivedFibreMap_isIso i.2.len N hc
  have hn {i j : Pairs} (g : i ⟶ j) : D.map g ≫ t j = t i ≫ S.map (pdSubstitution f g) :=
    DiagonalChart.derivedFibreMap_natural N (leOfHom g.1) g.2
  refine { obj := fun i => ModuleCat.of _ (i.1.completedPD i.2.len)
           map := fun g => pdSubstitution f g
           map_id := ?_
           map_comp := ?_ }
  · intro i
    apply S.map_injective
    apply (cancel_epi (t i)).mp
    rw [← hn, D.map_id, S.map_id, Category.id_comp, Category.comp_id]
  · intro i j k g h
    apply S.map_injective
    apply (cancel_epi (t i)).mp
    rw [← hn, D.map_comp, Category.assoc, hn h, ← Category.assoc, hn g, S.map_comp, Category.assoc]

/-- Derived sections of a diagram of chart modules, taken over the charts in each open. -/
private def chartSections {R : Type u} [CommRing R] {P : Pairs ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution P) : X.Opensᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} R) :=
  let π := chartProjection f
  let _ := (π.ranAdjunction (ModuleCat.{u} R)).isRightAdjoint
  ((π.ran.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex).asFunctor ⋙ DerivedCategory.Q

/-- The global class of a compatible family of coefficient maps into a chart diagram. -/
private def chartUnit {R : Type u} [CommRing R] {P : Pairs ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution P)
    (c : chartProjection f ⋙ (Functor.const X.Opensᵒᵖ).obj (ModuleCat.of R R) ⟶ P) :
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ (chartSections f J).obj (op ⊤) := by
  let π := chartProjection f
  let S := ModuleCat.of R R
  let U := (Functor.const X.Opensᵒᵖ).obj S
  let ev := (evaluation X.Opensᵒᵖ (ModuleCat.{u} R)).obj (op ⊤)
  let F := π.ran ⋙ ev
  let _ := (π.ranAdjunction (ModuleCat.{u} R)).isRightAdjoint
  let u : S ⟶ F.obj P := ((π.ranAdjunction (ModuleCat.{u} R)).homEquiv U P c).app (op ⊤)
  exact DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map u ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app P ≫
    (F.mapHomologicalComplex (.up ℤ)).map J.ι')

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Right Kan extension of a resolution computes
the derived limit of the PD envelopes over each open. -/
private def pdSections [Smooth f] {hc : G.IsICrystalline}
    (J : InjectiveResolution (pdDiagram f N hc)) : X.Opensᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  chartSections f J

/-- Compatible coefficient maps in the PD chart diagram. -/
private def pdCoefficients [Smooth f] (hc : G.IsICrystalline) :
    chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ pdDiagram f N hc :=
  { app := fun i => ModuleCat.ofHom (Algebra.linearMap _ (i.1.completedPD i.2.len))
    naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (DiagonalChart.completedPDMap_commutes (leOfHom g.1) g.2 x).symm) }

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The coefficient maps into the PD envelopes
determine a single global unit through the right Kan adjunction. -/
private def pdUnit [Smooth f] {hc : G.IsICrystalline} (J : InjectiveResolution (pdDiagram f N hc)) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I)) 0).obj (ModuleCat.of _ (A ⧸ G.I)) ⟶
      (pdSections f N J).obj (op ⊤) :=
  chartUnit f J (pdCoefficients f N hc)

/-- Compatible coefficient maps in the completed chart diagram. -/
private def completedCoefficients [Smooth f] :
    chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of A A) ⟶ PrismaticOpen.completedDiagram f N :=
  { app := fun i => ModuleCat.ofHom (Algebra.linearMap A (i.1.completedEnvelope i.2.len N))
    naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ((DiagonalChart.completedAlgMap N (leOfHom g.1) g.2).commutes x).symm) }

/-- The global class of the coefficient maps into the completed prismatic charts. -/
private def completedChartUnit [Smooth f] (J : InjectiveResolution (PrismaticOpen.completedDiagram f N)) :
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A) ⟶ (chartSections f J).obj (op ⊤) :=
  chartUnit f J (completedCoefficients f N)

section
attribute [local instance] PrismaticOpen.instSheafZeroSec3d

/-- Uniqueness of a right adjoint identifies the transposes of a fixed map. -/
private theorem adjoint_unit {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R S : D ⥤ C} (a : L ⊣ R) (b : L ⊣ S)
    {X : C} {Y : D} (v : L.obj X ⟶ Y) :
    a.homEquiv X Y v ≫ (a.rightAdjointUniq b).hom.app Y = b.homEquiv X Y v := by
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, Category.assoc,
    (a.rightAdjointUniq b).hom.naturality, Adjunction.unit_rightAdjointUniq_hom_app_assoc]

/-- Evaluate the degree-zero coefficient map after applying a functor to a resolution. -/
private theorem resolution_unit {C : Type*} [Category* C] [Abelian C] {M : C}
    (J : InjectiveResolution M) (F : C ⥤ ModuleCat.{u} A) [F.PreservesZeroMorphisms]
    (v : ModuleCat.of A A ⟶ F.obj M) :
    let V := ModuleCat.of A A
    let k := (CochainComplex.singleFunctor _ 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M ≫
      (F.mapHomologicalComplex (.up ℤ)).map J.ι'
    k.f 0 ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv (1 : A)) =
      F.map (J.ι.f 0 ≫ (J.cochainComplexXIso 0 0 rfl).inv) (v (1 : A)) := by
  intro V k
  have hk : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv ≫ k.f 0 =
      v ≫ F.map (J.ι.f 0 ≫ (J.cochainComplexXIso 0 0 rfl).inv) := by
    simp only [k, V, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero, Category.assoc,
      Iso.inv_hom_id_assoc, ← F.map_comp]
  exact congrArg (fun j => j (1 : A)) hk

open PrismaticOpen in
/-- The transpose of the site coefficient family gives the specified global unit. -/
private theorem site_coeff [Smooth f] :
    let π := (toOpens f N).op
    let O := (structureModules f N).obj
    let U := (Functor.const X.Opensᵒᵖ).obj (ModuleCat.of A A)
    ∃ b : π ⋙ U ⟶ O, (∀ Y : PrismaticOpen N f, b.app (op Y) (1 : A) = (1 : Y.sections)) ∧
      (((π.ranAdjunction _).homEquiv U O b).app (op ⊤)) (1 : A) =
        (unitSection_exists f N).exists.choose := by
  intro π O U
  let b : π ⋙ U ⟶ O :=
    { app := fun Y => ModuleCat.ofHom (Algebra.linearMap A Y.unop.sections)
      naturality := fun {_ _} g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ((sectionsMap g.unop).hom.commutes x).symm) }
  have hb (Y : PrismaticOpen N f) : b.app (op Y) (1 : A) = (1 : Y.sections) :=
    map_one (algebraMap A Y.sections)
  refine ⟨b, hb, (unitSection_exists f N).unique ?_ (unitSection_exists f N).exists.choose_spec⟩
  intro Y
  let adj := π.ranAdjunction (ModuleCat.{u} A)
  let η := adj.homEquiv U O b
  have hn := congrArg (fun j => j (1 : A))
    (η.naturality (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op)
  have he : (π.ran.obj O).map (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op (η.app (op ⊤) (1 : A)) =
      η.app (op Y.index.1.1.U) (1 : A) := hn.symm
  rw [he]
  exact (congrArg (fun j : ModuleCat.of A A ⟶ O.obj (op Y) => j (1 : A))
    (NatTrans.congr_app ((adj.homEquiv U O).symm_apply_apply b) (op Y))).trans (hb Y)

/-- A square of coefficient maps for the inner adjunction yields a square
for the composite right adjoint. -/
private theorem adjoint_map_unit {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {P : D ⥤ E} {S : E ⥤ C} {R : E ⥤ D} {T : D ⥤ C}
    (a : L ⋙ P ⊣ S) (d : L ⊣ T) (r : P ⊣ R)
    {X : C} {Y Y' : E} {Z Z' : D}
    (b : P.obj (L.obj X) ⟶ Y) (c : L.obj X ⟶ Z)
    (i : Y ⟶ Y') (j : Z ⟶ Z') (w : R.obj Y' ⟶ Z')
    (h : r.homEquiv _ _ b ≫ R.map i ≫ w = c ≫ j) :
    a.homEquiv X Y b ≫ S.map i ≫ (a.rightAdjointUniq (d.comp r)).hom.app Y' ≫ T.map w =
      d.homEquiv X Z c ≫ T.map j := by
  rw [← Category.assoc, ← Category.assoc, ← a.homEquiv_naturality_right,
    adjoint_unit, Adjunction.comp_homEquiv, Equiv.trans_apply,
    ← d.homEquiv_naturality_right, ← d.homEquiv_naturality_right, r.homEquiv_naturality_right,
    Category.assoc, h]

open PrismaticOpen in
/-- Paper: Complete Lemma II.3.3.3.1 and Theorem II.3.3.3.2, pp. 179, 180. Compute sections over
each open by the completed charts over A, carrying the site unit to the chart unit. -/
private theorem site_chart_sections [Smooth f] :
    ∃ (J : InjectiveResolution (PrismaticOpen.completedDiagram f N))
      (e : PrismaticOpen.derivedSections f N ≅ chartSections f J),
      PrismaticOpen.unitClass f N ≫ e.hom.app (op ⊤) = completedChartUnit f N J := by
  obtain ⟨b, hb, hu⟩ := site_coeff f N
  let c := completedCoefficients f N
  obtain ⟨R, r, hR, J, w, hw⟩ := completedResolution_exists f N b hb c
    (fun p => map_one (algebraMap A (p.1.completedEnvelope p.2.len N)))
  let π := chartProjection f
  let a := (toOpens f N).op.ranAdjunction (ModuleCat.{u} A)
  let d := π.ranAdjunction (ModuleCat.{u} A)
  let := d.isRightAdjoint
  let := sectionsOnOpens_preservesZero f N
  let U := sheafToPresheaf (topology f N) (ModuleCat.{u} A)
  let I := (resolution_exists f N).some
  let K := I.cocomplex.extend ComplexShape.embeddingUpNat
  let e : (toOpens f N).op.ran ≅ R ⋙ π.ran := a.rightAdjointUniq (d.comp r)
  let m : ((sectionsOnOpens f N).mapHomologicalComplex _).obj K ≅
      (π.ran.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex :=
    (HomologicalComplex.Hom.isoOfComponents (C₂ :=
        (π.ran.mapHomologicalComplex (.up ℤ)).obj (((U ⋙ R).mapHomologicalComplex _).obj K))
      (fun n => e.app (U.obj (K.X n))) (fun _ _ _ => (e.hom.naturality _).symm)) ≪≫
      (π.ran.mapHomologicalComplex _).mapIso w
  let q := HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso m
  refine ⟨J, Functor.isoWhiskerRight q DerivedCategory.Q, ?_⟩
  let V := ModuleCat.of A A
  let B := (Functor.const X.Opensᵒᵖ).obj V
  let ev := (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)
  let F := π.ran ⋙ ev
  let v := (d.homEquiv B _ c).app (op ⊤)
  let k := (CochainComplex.singleFunctor _ 0).map v ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app (completedDiagram f N) ≫
    (F.mapHomologicalComplex (.up ℤ)).map J.ι'
  let z := (unitCocycle_exists f N).exists.choose
  change DerivedCategory.Q.map z ≫ DerivedCategory.Q.map (q.hom.app (op ⊤)) = DerivedCategory.Q.map k
  refine (DerivedCategory.Q.map_comp z (q.hom.app (op ⊤))).symm.trans ?_
  refine congrArg DerivedCategory.Q.map ?_
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv).mp
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (m.hom.f 0).app (op ⊤)
    ((z.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv (1 : A))) =
    (k.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv (1 : A))
  rw [resolution_unit J F v, (unitCocycle_exists f N).exists.choose_spec, ← hu]
  let i := I.ι.f 0 ≫ (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv
  let j := J.ι.f 0 ≫ (J.cochainComplexXIso 0 0 rfl).inv
  have h := adjoint_map_unit a d r (X := B) b c (U.map i) j (w.hom.f 0) hw
  exact congrArg (fun g => g (1 : A)) (NatTrans.congr_app h (op ⊤))

end

section
open CochainComplex.DerivedExtensionScalars

/-- The derived extension-restriction adjunction in the model used by reduction. -/
private def reductionAdj (G : GlobalPrism A) :
    derivedReduction G ⊣ (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk G.I)).mapDerivedCategory :=
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  @derivedExtensionScalarsAdjunction.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

/-- The adjoint of the derived lift of an ordinary map in degree zero. -/
private theorem reductionAdj_single {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ T) :
    let q := Ideal.Quotient.mk G.I
    let U := ModuleCat.restrictScalars.{u} q
    let j := (ModuleCat.extendRestrictScalarsAdj q).homEquiv M T k
    (reductionAdj G).homEquiv _ _ (liftReduction k) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T) ≫
      U.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor _ 0).obj T) := by
  intro q U j
  let E := ModuleCat.extendScalars.{u,u,u} q
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} q
  let : E.Additive := adj.left_adjoint_additive
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let X := (CochainComplex.singleFunctor _ 0).obj M
  let h := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor _ 0).map k
  have he : (adj.mapHomologicalComplex (.up ℤ)).unit.app X ≫ (U.mapHomologicalComplex _).map h =
      (CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T := by
    apply HomologicalComplex.from_single_hom_ext
    change adj.unit.app (X.X 0) ≫ U.map (h.f 0) = _
    simp only [h, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.single_map_f_self,
      Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    dsimp only [j, U, X, E, adj]
    simp only [Adjunction.homEquiv_unit, Iso.inv_hom_id_assoc]
    erw [← Category.assoc, ← (ModuleCat.extendRestrictScalarsAdj q).unit.naturality]
  have hu := @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ q _ _ D.functor D.comparison
    D.isLeftDerived X
  have hl : liftReduction k = D.comparison.app X ≫ DerivedCategory.Q.map h := by
    rw [show h = _ from rfl, DerivedCategory.Q.map_comp]
    rfl
  rw [Adjunction.homEquiv_unit, hl]
  erw [Functor.map_comp, ← Category.assoc]
  change ((reductionAdj G).unit.app _ ≫ U.mapDerivedCategory.map (D.comparison.app X)) ≫ _ = _
  erw [hu, Category.assoc, ← U.mapDerivedCategoryFactors.inv.naturality h]
  change _ ≫ DerivedCategory.Q.map ((U.mapHomologicalComplex _).map h) ≫ _ = _
  rw [← Category.assoc, ← DerivedCategory.Q.map_comp, he]

/-- A lift to a bounded below injective complex can be made strict on the
augmentation of an injective resolution. -/
private theorem extendResolution {C : Type*} [Category* C] [Abelian C]
    {P : C} (J : InjectiveResolution P) {I : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (w : (CochainComplex.singleFunctor _ 0).obj P ⟶ I) :
    ∃ a : J.cochainComplex ⟶ I, J.ι' ≫ a = w := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  have hmono (n : ℤ) : Mono (J.ι'.f n) := by
    by_cases hn : n = 0
    · subst n
      rw [J.ι'_f_zero]
      infer_instance
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P n hn).mono _
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι' w).2

variable {P : DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} A}
  {B : DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} (A ⧸ G.I)}
local notation "res" => ModuleCat.restrictScalars (Ideal.Quotient.mk (GlobalPrism.I G))
local notation "resD" => Functor.obj (Functor.whiskeringRight (Pairs) _ _) res

private def transposedMap (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B) :
    P ⟶ B ⋙ res where
  app i := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv (P.obj i) (B.obj i) (k.app i)
  naturality {i j} g := by
    dsimp only [Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    exact congrArg ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv
      (P.obj i) (B.obj j)) (k.naturality g)

private theorem diagramInjectives (C : Type u) [SmallCategory C] (R : Type u) [CommRing R] :
    EnoughInjectives (C ⥤ ModuleCat.{u} R) := by
  let : AB5OfSize.{u,u} (C ⥤ ModuleCat.{u} R) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (C ⥤ ModuleCat.{u} R) := HasSeparator.of_equivalence
    ((opOpEquivalence C).congrLeft (E := ModuleCat.{u} R))
  let : IsGrothendieckAbelian.{u} (C ⥤ ModuleCat.{u} R) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

/-- Resolve the restricted diagram and lift the transposed comparison
strictly at the two augmentations. -/
private theorem chartResolution (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (J : InjectiveResolution P) (K : InjectiveResolution B) :
    ∃ (I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ) (_ : I.IsStrictlyGE 0)
      (_ : ∀ n, Injective (I.X n)) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
      (_ : QuasiIso b) (a : J.cochainComplex ⟶ I),
      J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap f k) ≫
        (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
        ((resD).mapHomologicalComplex _).map K.ι' ≫ b := by
  let L : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ := ((resD).mapHomologicalComplex _).obj K.cochainComplex
  have : EnoughInjectives (Pairs ⥤ ModuleCat.{u} A) := diagramInjectives _ _
  have : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (resD).map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L 0
  exact ⟨I, hge, hi, b, hb, extendResolution J _⟩

private def onOpens {R : Type u} [CommRing R] :
    CochainComplex (Pairs ⥤ ModuleCat.{u} R) ℤ ⥤ X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  ((chartProjection f).ran.mapHomologicalComplex (.up ℤ)) ⋙
    HomologicalComplex.complexOfFunctorsToFunctorToComplex

private def restrictKan :
    (chartProjection f).ran ⋙ (Functor.whiskeringRight X.Opensᵒᵖ _ _).obj res ≅
      resD ⋙ (chartProjection f).ran :=
  Functor.ranCompIsoOfPreserves _ _

private def restrictOnOpens (L : CochainComplex (Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ) :
    (onOpens f).obj L ⋙ (res).mapHomologicalComplex _ ≅
      (onOpens f).obj (((resD).mapHomologicalComplex _).obj L) :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
    ((NatIso.mapHomologicalComplex (restrictKan f) (.up ℤ)).app L)

private def chartFamily {R : Type u} [CommRing R] {D : Pairs ⥤ ModuleCat.{u} R}
    (v : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of R R) ⟶ D) :
    (Functor.const _).obj (ModuleCat.of R R) ⟶ (chartProjection f).ran.obj D :=
  ((chartProjection f).ranAdjunction _).homEquiv _ _ v

private def chartCocycle {R : Type u} [CommRing R] {D : Pairs ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D)
    (v : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of R R) ⟶ D) :
    (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶
      ((onOpens f).obj J.cochainComplex).obj (op ⊤) :=
  let F := (chartProjection f).ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj (op ⊤)
  (CochainComplex.singleFunctor _ 0).map ((chartFamily f v).app (op ⊤)) ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app D ≫
    (F.mapHomologicalComplex (.up ℤ)).map J.ι'

private def aug {C : Type*} [Category* C] [Abelian C] {M : C} (J : InjectiveResolution M) :
    M ⟶ J.cochainComplex.X 0 :=
  J.ι.f 0 ≫ (J.cochainComplexXIso 0 0 rfl).inv

private theorem cocycle_zero {R : Type u} [CommRing R] {D : Pairs ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D)
    (v : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of R R) ⟶ D) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).inv ≫
      (chartCocycle f J v).f 0 =
      (chartFamily f v).app (op ⊤) ≫ ((chartProjection f).ran.map (aug J)).app (op ⊤) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact resolution_unit J ((chartProjection f).ran ⋙ (evaluation _ _).obj (op ⊤))
    ((chartFamily f v).app (op ⊤))

private def scalarAdj (G : GlobalPrism A) :
    ModuleCat.of A A ⟶ (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) :=
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv _ _
    (scalarReduction_exists G).exists.choose

private theorem chartFamily_naturality
    (uP : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of A A) ⟶ P)
    (uB : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ B)
    (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (hk : ∀ i, (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (uP.app i) ≫ k.app i =
      (scalarReduction_exists G).exists.choose ≫ uB.app i) :
    chartFamily f uP ≫ (chartProjection f).ran.map (transposedMap f k) =
      (Functor.const _).map (scalarAdj G) ≫ Functor.whiskerRight (chartFamily f uB) res ≫
        (restrictKan f).hom.app B := by
  let π := chartProjection f
  let a := π.ranAdjunction (ModuleCat.{u} A)
  let d := π.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  let V := (Functor.const X.Opensᵒᵖ).obj (ModuleCat.of A A)
  let W := (Functor.const X.Opensᵒᵖ).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))
  apply (a.homEquiv V (B ⋙ res)).symm.injective
  change (a.homEquiv _ _).symm (a.homEquiv _ _ uP ≫ _) = _
  rw [← a.homEquiv_naturality_right, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  apply NatTrans.ext
  funext i
  have hb : (chartFamily f uB).app (π.obj i) ≫ (π.ranCounit.app B).app i = uB.app i := by
    have h := (d.homEquiv W B).symm_apply_apply uB
    rw [Adjunction.homEquiv_counit, show d.counit = π.ranCounit from π.ranAdjunction_counit _] at h
    exact NatTrans.congr_app h i
  have he : ((restrictKan f).hom.app B).app (π.obj i) ≫ (a.counit.app (B ⋙ res)).app i =
      (res).map ((π.ranCounit.app B).app i) := by
    rw [show a.counit = π.ranCounit from π.ranAdjunction_counit _]
    exact Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app _ B π i
  change uP.app i ≫ (transposedMap f k).app i =
    (scalarAdj G ≫ (res).map ((chartFamily f uB).app (π.obj i)) ≫
      ((restrictKan f).hom.app B).app (π.obj i)) ≫ _
  rw [Category.assoc, Category.assoc, he, ← Functor.map_comp, hb]
  have h := congrArg ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv
    (ModuleCat.of A A) (B.obj i)) (hk i)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h
  exact h

private theorem aug_lift {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (U : D ⥤ C) [U.PreservesZeroMorphisms] {M : C} {T : D}
    (J : InjectiveResolution M) (K : InjectiveResolution T) (v : M ⟶ U.obj T)
    {I : CochainComplex C ℤ} (a : J.cochainComplex ⟶ I)
    (b : (U.mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T ≫
      (U.mapHomologicalComplex _).map K.ι' ≫ b) :
    aug J ≫ a.f 0 = v ≫ U.map (aug K) ≫ b.f 0 := by
  have h := congrArg (fun t => (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv ≫ t.f 0) ha
  simpa only [aug, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero, Category.assoc,
    Iso.inv_hom_id_assoc, ← U.map_comp, ← Functor.map_comp_assoc] using h

/-- Before localization the comparison carries the coefficient cocycle
to the restriction of the target cocycle, precomposed with the scalar map. -/
private theorem chart_cocycle_lift
    (uP : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of A A) ⟶ P)
    (uB : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ B)
    (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (hk : ∀ i, (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (uP.app i) ≫ k.app i =
      (scalarReduction_exists G).exists.choose ≫ uB.app i)
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ}
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap f k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b) :
    chartCocycle f J uP ≫ ((onOpens f).map a).app (op ⊤) =
      ((CochainComplex.singleFunctor _ 0).map (scalarAdj G) ≫
        (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app
          (ModuleCat.of _ (A ⧸ G.I))) ≫
        ((res).mapHomologicalComplex _).map (chartCocycle f K uB) ≫
        (restrictOnOpens f K.cochainComplex).hom.app (op ⊤) ≫ ((onOpens f).map b).app (op ⊤) := by
  let π := chartProjection f
  have h : chartFamily f uP ≫ π.ran.map (aug J) ≫ π.ran.map (a.f 0) =
      (Functor.const _).map (scalarAdj G) ≫ Functor.whiskerRight (chartFamily f uB) res ≫
        ((Functor.whiskeringRight _ _ _).obj res).map (π.ran.map (aug K)) ≫
          (restrictKan f).hom.app _ ≫ π.ran.map (b.f 0) := by
    rw [← π.ran.map_comp, aug_lift _ J K _ a b ha, π.ran.map_comp, π.ran.map_comp,
      ← Category.assoc, chartFamily_naturality f uP uB k hk, Category.assoc]
    erw [Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((restrictKan f).hom.naturality_assoc (aug K) _).symm)
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)).inv).mp
  simp only [CochainComplex.singleFunctor, HomologicalComplex.comp_f,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, cocycle_zero]
  have hh := NatTrans.congr_app h (op ⊤)
  simp only [NatTrans.comp_app, Functor.whiskeringRight_obj_map] at hh
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (((onOpens f).map a).app (op ⊤)).f 0) (cocycle_zero f J uP)).trans ?_
  refine (Category.assoc _ _ _).trans (hh.trans ?_)
  erw [(res).map_comp, Category.assoc]

/-- Transpose a span with an invertible right leg. Naturality and the unit
square can be checked before taking the inverse. -/
private theorem adjointIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : D ⥤ E} {U : E ⥤ D} (adj : F ⊣ U) {Y Z : C ⥤ D} {T : C ⥤ E}
    (v : Y ⟶ Z) (z : T ⋙ U ⟶ Z) (hz : ∀ W, IsIso (z.app W))
    (he : ∀ W (g : F.obj (Y.obj W) ⟶ T.obj W),
      adj.homEquiv _ _ g ≫ z.app W = v.app W → IsIso g)
    {W : C} {M : D} {N : E} (p : M ⟶ Y.obj W) (s : F.obj M ⟶ N) (t : N ⟶ T.obj W)
    (h : p ≫ v.app W = adj.homEquiv _ _ s ≫ U.map t ≫ z.app W) :
    ∃ e : Y ⋙ F ≅ T, F.map p ≫ e.hom.app W = s ≫ t := by
  let g (i : C) := (adj.homEquiv (Y.obj i) (T.obj i)).symm (v.app i ≫ inv (z.app i))
  have hg (i : C) : adj.homEquiv _ _ (g i) ≫ z.app i = v.app i := by
    rw [show g i = _ from rfl, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hgi (i : C) : IsIso (g i) := he i _ (hg i)
  refine ⟨NatIso.ofComponents (fun i => asIso (g i)) ?_, ?_⟩
  · intro i j m
    change F.map (Y.map m) ≫ g j = g i ≫ T.map m
    apply (adj.homEquiv _ _).injective
    apply (cancel_mono (z.app j)).mp
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Category.assoc,
      hg, Category.assoc, ← Functor.comp_map, z.naturality, ← Category.assoc, hg, v.naturality]
  · change F.map p ≫ g W = s ≫ t
    apply (adj.homEquiv _ _).injective
    apply (cancel_mono (z.app W)).mp
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Category.assoc,
      hg, Category.assoc, h]

private def chartRestriction (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ}
    (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I) :
    chartSections f K ⋙ (res).mapDerivedCategory ⟶ (onOpens f).obj I ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft ((onOpens f).obj K.cochainComplex) (res).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight ((restrictOnOpens f K.cochainComplex).hom ≫ (onOpens f).map b) DerivedCategory.Q

private theorem chart_unit_lift
    (uP : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of A A) ⟶ P)
    (uB : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ B)
    (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (hk : ∀ i, (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (uP.app i) ≫ k.app i =
      (scalarReduction_exists G).exists.choose ≫ uB.app i)
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ}
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap f k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b) :
    chartUnit f J uP ≫ DerivedCategory.Q.map (((onOpens f).map a).app (op ⊤)) =
      (reductionAdj G).homEquiv _ _ (liftReduction (scalarReduction_exists G).exists.choose) ≫
        (res).mapDerivedCategory.map (chartUnit f K uB) ≫ (chartRestriction f K b).app (op ⊤) := by
  rw [reductionAdj_single]
  let U := res
  let c := chartCocycle f K uB
  let s := (CochainComplex.singleFunctor _ 0).map (scalarAdj G) ≫
    (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app (ModuleCat.of _ (A ⧸ G.I))
  let l := (restrictOnOpens f K.cochainComplex).hom.app (op ⊤) ≫ ((onOpens f).map b).app (op ⊤)
  change DerivedCategory.Q.map (chartCocycle f J uP) ≫ _ =
    (DerivedCategory.Q.map s ≫ U.mapDerivedCategoryFactors.inv.app _) ≫
      (DerivedCategory.Q ⋙ U.mapDerivedCategory).map c ≫
        U.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map l
  rw [Category.assoc, U.mapDerivedCategoryFactors.hom.naturality_assoc, Iso.inv_hom_id_app_assoc]
  change _ = _ ≫ DerivedCategory.Q.map ((U.mapHomologicalComplex _).map c) ≫ _
  refine (DerivedCategory.Q.map_comp (chartCocycle f J uP)
    (((onOpens f).map a).app (op ⊤))).symm.trans ?_
  rw [chart_cocycle_lift f uP uB k hk J K a b ha]
  exact (DerivedCategory.Q.map_comp s (((U.mapHomologicalComplex _).map c) ≫ l)).trans
    (congrArg (DerivedCategory.Q.map s ≫ ·) (DerivedCategory.Q.map_comp _ _))

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem discreteProjective {S : Type u} (D : Discrete S ⥤ ModuleCat.{u} A)
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type u} {C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (A : Type u) [CommRing A]
    {R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ (C ⥤ ModuleCat.{u} A)}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (ModuleCat.{u} A) W ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact inferInstanceAs (Projective (∐ fun _ : W ⟶ d.obj i => P))
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (ModuleCat.{u} A) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

/-- A coinduced diagram is acyclic for sections over any object. Both
right Kan extensions together are still coinduction from a discrete category. -/
private theorem coinduced_acyclic {S : Type u} {C D : Type u} [SmallCategory C] [SmallCategory D]
    (d : Discrete S ⥤ C) (π : C ⥤ D) (W : D) (M : Discrete S ⥤ ModuleCat.{u} A) :
    letI := diagramInjectives C A
    let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
    letI := T.additive_of_preserves_binary_products
    T.rightAcyclic (d.ran.obj M) := by
  intro T
  let := diagramInjectives C A
  let := T.additive_of_preserves_binary_products
  let := diagramInjectives (Discrete S) A
  let a := d.ranAdjunction (ModuleCat.{u} A)
  let b := π.ranAdjunction (ModuleCat.{u} A)
  let R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ _ := d.ran
  have : R.Additive := a.right_adjoint_additive
  have : PreservesFiniteColimits R := exactCoinduced d A a
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  have : PreservesFiniteColimits (R ⋙ π.ran) := exactCoinduced (d ⋙ π) A (b.comp a)
  have : PreservesFiniteColimits (R ⋙ T) := inferInstanceAs
    (PreservesFiniteColimits ((R ⋙ π.ran) ⋙ (evaluation _ (ModuleCat.{u} A)).obj W))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (R.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app R T M n
    (fun q hq _ => R.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((R ⋙ T).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge R T n).app M))

/-- Split the unit of coinduction on an injective diagram. A right adjoint
commutes with coinduction, so the image is a retract of an acyclic object. -/
private theorem restriction_acyclic {C D : Type u} [SmallCategory C] [SmallCategory D]
    {S : Type u} [CommRing S] (U : ModuleCat.{u} S ⥤ ModuleCat.{u} A) [U.IsRightAdjoint]
    (π : C ⥤ D) (W : D) (M : C ⥤ ModuleCat.{u} S) [Injective M] :
    letI := diagramInjectives C A
    let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
    letI := T.additive_of_preserves_binary_products
    T.rightAcyclic (M ⋙ U) := by
  intro T
  let := diagramInjectives C A
  let := T.additive_of_preserves_binary_products
  let d : Discrete C ⥤ C := Discrete.functor id
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} S)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{u} S)
  have : Mono (a.unit.app M) := a.unit_mono_of_L_faithful M
  let V := (Functor.whiskeringRight C _ _).obj U
  let e := (Functor.ranCompIsoOfPreserves U d).app (d ⋙ M)
  have ha : T.rightAcyclic (V.obj (d.ran.obj (d ⋙ M))) :=
    T.rightAcyclic.prop_of_iso e.symm (coinduced_acyclic d π W ((d ⋙ M) ⋙ U))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro n hn
  let L := V ⋙ T.rightDerived n
  have hm : Mono (L.map (a.unit.app M)) := mono_of_mono_fac
    (show L.map (a.unit.app M) ≫ L.map (Injective.factorThru (𝟙 M) (a.unit.app M)) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map (a.unit.app M))
    ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp ha n hn)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restricting an injective diagram to A gives
an acyclic diagram for sections over any open. The coinduced diagrams from
the discrete category of objects compute these sections by exact products. -/
private theorem restrict_chart_acyclic (W : X.Opensᵒᵖ) (D : Pairs ⥤ ModuleCat.{u} (A ⧸ G.I))
    (_ : Injective D) :
    letI := diagramInjectives (Pairs) A
    let T := (chartProjection f).ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
    letI := T.additive_of_preserves_binary_products
    T.rightAcyclic (D ⋙ res) := by
  rename_i hD
  let := (ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk G.I)).isRightAdjoint
  exact restriction_acyclic (res) (chartProjection f) W D

private theorem chartRestriction_iso (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I) [QuasiIso b]
    (W : X.Opensᵒᵖ) : IsIso ((chartRestriction f K b).app W) := by
  let := diagramInjectives (Pairs) A
  let T := (chartProjection f).ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let := T.additive_of_preserves_binary_products
  have hb : CochainComplex.plus _ (((resD).mapHomologicalComplex (.up ℤ)).obj K.cochainComplex) :=
    ⟨0, by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun i hi => (resD).map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)⟩
  have h : QuasiIso (((onOpens f).map b).app W) :=
    T.quasiIso_mapHomologicalComplex_of_rightAcyclic b hb ⟨0, inferInstance⟩
      (fun n => restrict_chart_acyclic f W (K.cochainComplex.X n) inferInstance)
      (fun n => T.rightAcyclic_of_injective (I.X n))
  change IsIso ((res).mapDerivedCategoryFactors.hom.app (((onOpens f).obj K.cochainComplex).obj W) ≫
    DerivedCategory.Q.map ((restrictOnOpens f K.cochainComplex).hom.app W ≫ ((onOpens f).map b).app W))
  rw [DerivedCategory.Q.map_comp]
  infer_instance

section
open DerivedCategory

/-- Applying a functor on complexes which preserves quasi-isomorphisms to
an equality with a single denominator in the derived category. -/
private theorem transportFraction {C : Type*} [Category* C] [Abelian C]
    (F : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X Y Z W : CochainComplex C ℤ} (a : X ⟶ Y) (b : Z ⟶ Y) (s : Z ⟶ W) (m : X ⟶ W)
    [QuasiIso b] (h : Q.map a ≫ inv (Q.map b) ≫ Q.map s = Q.map m)
    [QuasiIso (F.map b)] :
    Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map (F.map s) = Q.map (F.map m) := by
  have hF : (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (F ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso C _).mpr (hf g hg)
  let H := Localization.lift _ hF Q
  let e : Q ⋙ H ≅ F ⋙ Q := Localization.fac _ hF Q
  have h' := congrArg H.map h
  rw [H.map_comp, H.map_comp, H.map_inv] at h'
  have : IsIso ((F ⋙ Q).map b) := inferInstanceAs (IsIso (Q.map (F.map b)))
  have : IsIso ((Q ⋙ H).map b) := inferInstanceAs (IsIso (H.map (Q.map b)))
  change (F ⋙ Q).map a ≫ inv ((F ⋙ Q).map b) ≫ (F ⋙ Q).map s = (F ⋙ Q).map m
  apply (cancel_epi (e.hom.app X)).mp
  rw [← e.hom.naturality_assoc, ← e.hom.naturality]
  have hb : e.hom.app Y ≫ inv ((F ⋙ Q).map b) =
      inv ((Q ⋙ H).map b) ≫ e.hom.app Z := by
    apply (cancel_mono ((F ⋙ Q).map b)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      ← e.hom.naturality, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc (e.hom.app Y), hb, Category.assoc, ← e.hom.naturality,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ e.hom.app W) (by rw [Category.assoc]; exact h')

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {E : CochainComplex C ℤ ⥤ CochainComplex D ℤ} {U : CochainComplex D ℤ ⥤ CochainComplex C ℤ}
    (d : E ⊣ U) {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (θ : F ⟶ E ⋙ U)

private def scalarAction : U ⋙ F ⟶ U where
  app Y := θ.app (U.obj Y) ≫ U.map (d.counit.app Y)
  naturality {X Y} g := by
    dsimp only [Functor.comp_map]
    rw [θ.naturality_assoc]
    change _ ≫ U.map (E.map (U.map g)) ≫ _ = _
    rw [Category.assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg (fun l => θ.app _ ≫ U.map l) (d.counit.naturality g)

private theorem scalarAction_mate {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (m : E.obj X ⟶ Y) :
    F.map (d.homEquiv _ _ m) ≫ (scalarAction d θ).app Y = θ.app X ≫ U.map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ U.map (E.map _) ≫ _ = _
  rw [← U.map_comp, ← d.homEquiv_counit]
  exact congrArg (fun g => θ.app X ≫ U.map g) ((d.homEquiv _ _).symm_apply_apply m)

private theorem scalarAction_iso_iff
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {Z X I : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
    (p : Z ⟶ X) (a : X ⟶ I) (b : U.obj Y ⟶ I) (m : E.obj Z ⟶ Y') (s : Y ⟶ Y')
    [QuasiIso p] [QuasiIso b] [QuasiIso (U.map s)] [QuasiIso (θ.app Z)]
    (h : Q.map p ≫ Q.map a ≫ inv (Q.map b) ≫ Q.map (U.map s) = Q.map (d.homEquiv _ _ m))
    [QuasiIso (F.map b)] :
    IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((scalarAction d θ).app Y)) ↔
      QuasiIso (U.map m) := by
  have := hf p inferInstance
  rw [← Category.assoc, ← Q.map_comp] at h
  have h' := transportFraction F hf (p ≫ a) b (U.map s) _ h
  let t := scalarAction d θ
  have hn : Q.map (t.app Y) ≫ Q.map (U.map s) = Q.map (F.map (U.map s)) ≫ Q.map (t.app Y') := by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map (t.naturality s).symm
  rw [← isIso_comp_left_iff (Q.map (F.map p)), ← isIso_comp_right_iff _ (Q.map (U.map s)),
    Category.assoc, Category.assoc, Category.assoc, hn, ← Category.assoc, ← Q.map_comp,
    ← F.map_comp, ← Category.assoc _ _ (Q.map (t.app Y')), ← Category.assoc, h',
    ← Q.map_comp, scalarAction_mate, Q.map_comp, isIso_comp_left_iff, isIso_Q_map_iff_quasiIso]

end

section
open DerivedCategory
local notation "U" => ModuleCat.restrictScalars (Ideal.Quotient.mk (GlobalPrism.I G))
local notation "Uc" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (Ideal.Quotient.mk (GlobalPrism.I G))) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (GlobalPrism.I G))) (ComplexShape.up ℤ)

private theorem reductionAdj_flat
    {Z : CochainComplex (ModuleCat.{u} A) ℤ} {Y : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ}
    (m : (Ec).obj Z ⟶ Y) :
    let δ : (derivedReduction G).obj (Q.obj Z) ⟶ Q.obj ((Ec).obj Z) :=
      (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).comparison.app Z
    (reductionAdj G).homEquiv _ _ (δ ≫ Q.map m) ≫ (U).mapDerivedCategoryFactors.hom.app Y =
      Q.map ((adjC).homEquiv _ _ m) := by
  intro δ
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  have hu : (reductionAdj G).unit.app (Q.obj Z) ≫ (U).mapDerivedCategory.map δ =
      Q.map ((adjC).unit.app Z) ≫ (U).mapDerivedCategoryFactors.inv.app ((Ec).obj Z) :=
    @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived Z
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, hu, Category.assoc,
    Category.assoc, Adjunction.homEquiv_unit, Q.map_comp]
  erw [(U).mapDerivedCategoryFactors.hom.naturality m, Iso.inv_hom_id_app_assoc]
  rfl

/-- Test the derived adjoint after forgetting scalars. The two maps into the
common target need only represent the adjoint in the derived category.
A K-flat replacement computes extension of scalars on the source. -/
private theorem reduction_test
    {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} A) ℤ} {Y : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ}
    (a : X ⟶ I) (b : (Uc).obj Y ⟶ I) [QuasiIso b] [QuasiIso (F.map b)]
    (g : (derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y)
    (hg : (reductionAdj G).homEquiv _ _ g ≫ (U).mapDerivedCategoryFactors.hom.app Y ≫ Q.map b =
      Q.map a) :
    IsIso g ↔ IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((scalarAction (adjC) θ).app Y)) := by
  obtain ⟨Z, p, hZ, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} X
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  let δ : (derivedReduction G).obj (Q.obj Z) ⟶ Q.obj ((Ec).obj Z) := D.comparison.app Z
  have : IsIso δ := D.comparison_isIso_of_kFlat Z hZ
  let L := derivedReduction G
  obtain ⟨Y', m, s, his, h⟩ := DerivedCategory.left_fac
    (inv δ ≫ L.map (Q.map p) ≫ g : Q.obj ((Ec).obj Z) ⟶ Q.obj Y)
  have he : L.map (Q.map p) ≫ g ≫ Q.map s = δ ≫ Q.map m := by
    have h' := congrArg (fun l => δ ≫ l ≫ Q.map s) h
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id,
      IsIso.hom_inv_id_assoc] using h'
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp his
  have h₁ : Q.map p ≫ Q.map a ≫ inv (Q.map b) ≫ Q.map ((Uc).map s) =
      Q.map ((adjC).homEquiv _ _ m) := by
    erw [← reductionAdj_flat m, ← he, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc, ← hg]
    erw [(U).mapDerivedCategoryFactors.hom.naturality s]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  have := hθ Z hZ
  rw [scalarAction_iso_iff (adjC) θ hf p a b m s h₁,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology, ← isIso_Q_map_iff_quasiIso,
    ← isIso_comp_left_iff δ (Q.map m), ← he, isIso_comp_left_iff, isIso_comp_right_iff]

end

section
open MonoidalCategory TotalTensorComplex.SingleTensor
variable {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
local notation "E" => ModuleCat.extendScalars q
local notation "U" => ModuleCat.restrictScalars q
local notation "S₀" => Functor.obj U (ModuleCat.of S S)

private def tensorQuotientIso :
    TleftCochain ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (S₀)) ≅
      (E).mapHomologicalComplex (.up ℤ) ⋙ (U).mapHomologicalComplex (.up ℤ) :=
  let e : (E) ⋙ (U) ≅ tensorLeft (S₀) := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  (NatIso.ofComponents (fun K => (singleTensorIso (S₀) K).symm)
    (fun g => (singleTensorIso_naturality (S₀) g).symm)).symm ≪≫
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).symm

private theorem tensorReductionData (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (p : P ⟶ (CochainComplex.singleFunctor _ 0).obj (S₀)) (hp : QuasiIso p) :
    ∃ θ : TleftCochain P ⟶ (E).mapHomologicalComplex (.up ℤ) ⋙ (U).mapHomologicalComplex (.up ℤ),
      ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z) := by
  let F := curriedTensor (ModuleCat.{u} R)
  refine ⟨F.map₂CochainComplex.map p ≫ (tensorQuotientIso q).hom, fun Z hZ => ?_⟩
  erw [NatTrans.comp_app, quasiIso_iff_comp_right _ ((tensorQuotientIso q).hom.app Z)]
  exact CochainComplex.KFlatBifunctor.quasiIso_of_kFlat F Z hZ p hp

end

section

open MonoidalCategory
/-- Choose a bounded projective model of the quotient, together with a
comparison from tensoring by the model to ordinary extension of scalars. -/
private theorem fibreProjectives {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
    (hp : StacksDraft.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars q).obj (ModuleCat.of S S)))) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (l r : ℤ), P.IsStrictlyGE l ∧ P.IsStrictlyLE r ∧
      (∀ n, Module.Finite R (P.X n)) ∧ (∀ n, Module.Projective R (P.X n)) ∧
      (∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso ((TleftCochain P).map g)) ∧
      ∃ θ : TleftCochain P ⟶ (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ) ⋙
        (ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℤ),
        ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z) := by
  obtain ⟨P, l, r, hl, hr, hfin, hproj, ⟨e⟩⟩ := hp
  have hP (n : ℤ) : Projective (P.X n) := by infer_instance
  have hF (n : ℤ) : Module.Flat R (P.X n) := by infer_instance
  have := CochainComplex.isKProjective_of_projective P r
  obtain ⟨p, hp⟩ := CochainComplex.IsKProjective.Q_map_surjective P
    ((CochainComplex.singleFunctor _ 0).obj ((ModuleCat.restrictScalars q).obj (ModuleCat.of S S))) e.inv
  have hq : QuasiIso p := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hp.symm ▸ inferInstanceAs (IsIso e.inv))
  exact ⟨P, l, r, hl, hr, hfin, hproj, fun g hg =>
    CochainComplex.DerivedTensor.quasiIso_tleftCochain_map_of_kFlat P
      (CochainComplex.KFlat.kFlat_of_flat.{u,u} P r) g hg, tensorReductionData q P p hq⟩

end

section
open HomologicalComplex MonoidalCategory Preadditive

variable {V : Type*} [Category* V] [Abelian V]

private theorem injective_sum {ι : Type*} (s : Finset ι) {X : V} {Y : ι → V}
    (p : ∀ i, X ⟶ Y i) (j : ∀ i, Y i ⟶ X)
    (h : ∑ i ∈ s, p i ≫ j i = 𝟙 X) (hi : ∀ i, Injective (Y i)) : Injective X where
  factors {A B} f g hg := by
    refine ⟨∑ i ∈ s, Injective.factorThru (f ≫ p i) g ≫ j i, ?_⟩
    simp only [comp_sum, Injective.comp_factorThru_assoc, Category.assoc]
    rw [← comp_sum, h, Category.comp_id]

/-- A finite family of natural retractions summing to the identity lets us
construct the limiting lift by summing the lifts for the individual functors. -/
private theorem limit_sum {B J : Type*} [Category* B] [Category* J]
    {F : B ⥤ V} {ι : Type*} (s : Finset ι) {G : ι → B ⥤ V}
    (p : ∀ i, F ⟶ G i) (j : ∀ i, G i ⟶ F)
    (h : ∀ X, ∑ i ∈ s, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X))
    (hi : ∀ i, PreservesLimitsOfShape J (G i)) : PreservesLimitsOfShape J F where
  preservesLimit {D} := by
    constructor
    intro c hc
    let L i := isLimitOfPreserves (G i) hc
    let P i := Cone.postcompose (Functor.whiskerLeft D (p i))
    let t (a : Cone (D ⋙ F)) := ∑ i ∈ s, (L i).lift ((P i).obj a) ≫ (j i).app c.pt
    have ht (a : Cone (D ⋙ F)) (k : J) : t a ≫ F.map (c.π.app k) = a.π.app k := by
      dsimp only [t]
      rw [sum_comp]
      simp only [Category.assoc, ← NatTrans.naturality]
      have he (i : ι) : (L i).lift ((P i).obj a) ≫ (G i).map (c.π.app k) =
          a.π.app k ≫ (p i).app (D.obj k) := (L i).fac _ k
      simp only [← Category.assoc, he]
      simp only [Category.assoc, ← comp_sum, h]
      exact Category.comp_id _
    refine ⟨⟨t, ht, ?_⟩⟩
    intro a m hm
    have he (i : ι) : m ≫ (p i).app c.pt = (L i).lift ((P i).obj a) := by
      apply (L i).hom_ext
      intro k
      rw [IsLimit.fac]
      change (m ≫ _) ≫ (G i).map (c.π.app k) = a.π.app k ≫ (p i).app _
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc]
      exact congrArg (· ≫ (p i).app _) (hm k)
    dsimp only [t]
    simp only [← he, Category.assoc, ← comp_sum, h]
    exact (Category.comp_id _).symm

variable {R : Type u} [CommRing R]

private theorem dual_family (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (p : Fin n → (M ⟶ ModuleCat.of R R)) (j : Fin n → (ModuleCat.of R R ⟶ M)),
      ∑ i, p i ≫ j i = 𝟙 M := by
  obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  let a := e.toLinearMap.comp S.mkQ
  obtain ⟨b, hb⟩ := a.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp S.mkQ_surjective))
  refine ⟨n, fun i => ModuleCat.ofHom ((LinearMap.proj i).comp b),
    fun i => ModuleCat.ofHom (a.comp (LinearMap.single R (fun _ => R) i)), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change ∑ i, a (Pi.single i (b x i)) = x
  rw [← map_sum, Finset.univ_sum_single]
  exact DFunLike.congr_fun hb x

private def tensorChange {M N : ModuleCat.{u} R} (a : M ⟶ N) (b : ℤ) :
    HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft M ⟶ HomologicalComplex.eval _ _ b ⋙ tensorLeft N :=
  Functor.whiskerLeft _ ((curriedTensor (ModuleCat.{u} R)).map a)

private theorem tensor_family (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (b : ℤ) :
    let F := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft M
    ∃ (n : ℕ) (p : Fin n → (F ⟶ HomologicalComplex.eval _ _ b)) (j : Fin n → (HomologicalComplex.eval _ _ b ⟶ F)),
      ∀ X, ∑ i, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X) := by
  intro F
  obtain ⟨n, p, j, h⟩ := dual_family M
  let u : HomologicalComplex.eval (ModuleCat.{u} R) (.up ℤ) b ⋙ tensorLeft (ModuleCat.of R R) ≅
      HomologicalComplex.eval _ _ b :=
    NatIso.ofComponents (fun K => λ_ (K.X b)) (fun g => leftUnitor_naturality (g.f b))
  refine ⟨n, fun i => tensorChange (p i) b ≫ u.hom, fun i => u.inv ≫ tensorChange (j i) b, fun K => ?_⟩
  simp only [NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  change ∑ i, (tensorRight (K.X b)).map (p i) ≫ (tensorRight (K.X b)).map (j i) = 𝟙 _
  simp only [← Functor.map_comp, ← Functor.map_sum, h, CategoryTheory.Functor.map_id]

variable (P : CochainComplex (ModuleCat.{u} R) ℤ)
local notation "ev" => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ)
local notation "T" => curriedTensor (ModuleCat R)

private def summandIn (n i : ℤ) :
    ev (n-i) ⋙ tensorLeft (P.X i) ⟶ TleftCochain P ⋙ ev n where
  app K := ιMapBifunctor P K T _ i (n-i) n (show i + (n-i) = n by omega)
  naturality {K L} g := by
    change _ ≫ _ = _ ≫ (mapBifunctorMap (𝟙 P) g T (.up ℤ)).f n
    erw [ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

private def summandOutApp (n i : ℤ) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((TleftCochain P).obj K).X n ⟶ P.X i ⊗ K.X (n-i) :=
  mapBifunctorDesc (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ) (j := n) fun a b hab =>
    if h : a = i then by
      subst a
      change i + b = n at hab
      obtain rfl : b = n - i := by omega
      exact 𝟙 _
    else 0

private def summandOut (n i : ℤ) :
    TleftCochain P ⋙ ev n ⟶ ev (n-i) ⋙ tensorLeft (P.X i) where
  app K := summandOutApp P n i K
  naturality {K L} g := by
    apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
    intro a b hab
    change _ ≫ (mapBifunctorMap (𝟙 P) g T (.up ℤ)).f n ≫ summandOutApp P n i L =
      _ ≫ summandOutApp P n i K ≫ _
    erw [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    dsimp only [summandOutApp]
    erw [ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc]
    by_cases h : a = i
    · subst a
      change i + b = n at hab
      obtain rfl : b = n - i := by omega
      simp only [↓reduceDIte]
      rfl
    simp only [h, ↓reduceDIte, comp_zero, zero_comp]

/-- The total tensor product in degree n is a finite sum because the left
complex is bounded. Check the identity on every coproduct inclusion. -/
private theorem summand_sum (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r] (n : ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∑ i ∈ Finset.Icc l r, (summandOut P n i).app K ≫ (summandIn P n i).app K =
      𝟙 ((TleftCochain P ⋙ ev n).obj K) := by
  apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
  intro a b hab
  by_cases h : a ∈ Finset.Icc l r
  · erw [Category.comp_id, comp_sum, Finset.sum_eq_single_of_mem a h]
    · change a + b = n at hab
      obtain rfl : b = n - a := by omega
      dsimp only [summandOut, summandOutApp]
      erw [ι_mapBifunctorDesc_assoc]
      simp only [↓reduceDIte]
      rfl
    intro i _ hi
    dsimp only [summandOut, summandOutApp]
    erw [ι_mapBifunctorDesc_assoc]
    simp only [Ne.symm hi, ↓reduceDIte, zero_comp]
  have hz : IsZero (P.X a) := by
    rw [Finset.mem_Icc] at h
    rcases lt_or_ge a l with ha | ha
    · exact P.isZero_of_isStrictlyGE l a ha
    exact P.isZero_of_isStrictlyLE r a (by omega)
  exact ((tensorRight (K.X b)).map_isZero hz).eq_of_src _ _

private theorem tensor_limits (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    (J : Type u) [SmallCategory J] : PreservesLimitsOfShape J (TleftCochain P) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro n
  apply limit_sum (Finset.Icc l r) (summandOut P n) (summandIn P n) (summand_sum P l r n)
  intro i
  obtain ⟨m, p, j, h⟩ := tensor_family (P.X i) (n-i)
  exact limit_sum Finset.univ (G := fun _ => ev (n-i)) p j h (fun _ => inferInstance)

private theorem whisker_injective {B : Type*} [Category* B] {C : Type*} [Category* C]
    (K : C ⥤ B) {F : B ⥤ V} {ι : Type*} (s : Finset ι) {G : ι → B ⥤ V}
    (p : ∀ i, F ⟶ G i) (j : ∀ i, G i ⟶ F)
    (h : ∀ X, ∑ i ∈ s, (p i).app X ≫ (j i).app X = 𝟙 (F.obj X))
    (hi : ∀ i, Injective (K ⋙ G i)) : Injective (K ⋙ F) := by
  refine injective_sum s (fun i => Functor.whiskerLeft K (p i)) (fun i => Functor.whiskerLeft K (j i)) ?_ hi
  refine NatTrans.ext (funext fun x => ?_)
  rw [NatTrans.app_sum]
  exact h (K.obj x)

private theorem tensor_injective (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    {C : Type u} [SmallCategory C] (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ)
    [∀ n, Injective (K.X n)] (n : ℤ) :
    Injective (K.asFunctor ⋙ TleftCochain P ⋙ ev n) := by
  apply whisker_injective K.asFunctor (Finset.Icc l r)
    (summandOut P n) (summandIn P n) (summand_sum P l r n)
  intro i
  obtain ⟨m, p, j, h⟩ := tensor_family (P.X i) (n-i)
  exact whisker_injective K.asFunctor Finset.univ (G := fun _ => ev (n-i)) p j h
    (fun _ => inferInstanceAs (Injective (K.X (n-i))))

private theorem tensor_below (l : ℤ) [P.IsStrictlyGE l]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsStrictlyGE 0] (n : ℤ) (hn : n < l) :
    IsZero (((TleftCochain P).obj K).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply mapBifunctor.hom_ext (K₁ := P) (K₂ := K) (F := T) (c := .up ℤ)
  intro a b hab
  change a + b = n at hab
  rcases lt_or_ge a l with ha | ha
  · exact ((tensorRight (K.X b)).map_isZero (P.isZero_of_isStrictlyGE l a ha)).eq_of_src _ _
  exact ((tensorLeft (P.X a)).map_isZero (K.isZero_of_isStrictlyGE 0 b (by omega))).eq_of_src _ _

end

section

open HomologicalComplex

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {R S : Type u} [CommRing R] [CommRing S]

private def fromDiagram (K : C ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (C ⥤ ModuleCat.{u} R) ℤ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d n m := { app := fun c => (K.obj c).d n m
             naturality := fun _ _ g => (K.map g).comm n m }
  shape := fun n m h => NatTrans.ext (funext fun c => (K.obj c).shape n m h)
  d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun c => (K.obj c).d_comp_d i j k)

private def fromDiagramMap {K L : C ⥤ CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) :
    fromDiagram K ⟶ fromDiagram L where
  f n := Functor.whiskerRight g (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun c => (g.app c).comm i j)

variable (π : C ⥤ D) (W : D)
local notation "Γc" => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ _) W)
local notation "ΓK" => Functor.mapHomologicalComplex Γc (ComplexShape.up ℤ)

private def ranProjection (j : StructuredArrow W π) :
    (π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W) ⟶ (evaluation _ _).obj j.right where
  app M := (π.ran.obj M).map j.hom ≫ (π.ranCounit.app M).app j.right
  naturality {M N} a := by
    change (π.ran.map a).app W ≫ _ ≫ _ = (_ ≫ _) ≫ a.app _
    rw [← NatTrans.naturality_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (NatTrans.congr_app (π.ranCounit.naturality a) j.right)

private def sectionCone (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    Cone (StructuredArrow.proj W π ⋙ K.asFunctor) where
  pt := (ΓK).obj K
  π :=
    { app := fun j => (NatTrans.mapHomologicalComplex (ranProjection π W j) (.up ℤ)).app K
      naturality := by
        intro i j g
        erw [Functor.const_obj_map, Category.id_comp]
        ext n : 1
        exact ((Functor.RightExtension.mk _ (π.ranCounit.app (K.X n))).coneAt W).w g |>.symm }

private def sectionLimit (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    IsLimit (sectionCone π W K) :=
  HomologicalComplex.isLimitOfEval _ _ (fun n =>
    π.isPointwiseRightKanExtensionRanCounit (K.X n) W)

variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)

/-- The comparison with the pointwise right Kan extension, characterized
by the projections to charts lying in the given open. -/
private def sectionComparison (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    F.obj ((ΓK).obj K) ⟶ (ΓK).obj (fromDiagram (K.asFunctor ⋙ F)) :=
  (sectionLimit π W (fromDiagram (K.asFunctor ⋙ F))).lift (F.mapCone (sectionCone π W K))

private theorem sectionComparison_iso
    [PreservesLimitsOfShape (StructuredArrow W π) F]
    (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    IsIso (sectionComparison π W F K) :=
  (show IsIso ((isLimitOfPreserves F (sectionLimit π W K)).conePointUniqueUpToIso
    (sectionLimit π W (fromDiagram (K.asFunctor ⋙ F)))).hom from inferInstance)

local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private theorem sectionProjection_naturality {K L : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (g : K ⟶ L) (j : StructuredArrow W π) :
    (ΓK).map g ≫ (sectionCone π W L).π.app j =
      (sectionCone π W K).π.app j ≫ ((asD).map g).app j.right := by
  ext n : 1
  exact (ranProjection π W j).naturality (g.f n)

private theorem sectionComparison_fac (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ)
    (j : StructuredArrow W π) :
    sectionComparison π W F K ≫ (sectionCone π W (fromDiagram (K.asFunctor ⋙ F))).π.app j =
      F.map ((sectionCone π W K).π.app j) :=
  (sectionLimit π W (fromDiagram (K.asFunctor ⋙ F))).fac (F.mapCone (sectionCone π W K)) j

private theorem sectionComparison_naturality {K L : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (g : K ⟶ L) :
    F.map ((ΓK).map g) ≫ sectionComparison π W F L = sectionComparison π W F K ≫
      (ΓK).map (fromDiagramMap (Functor.whiskerRight ((asD).map g) F)) := by
  apply (sectionLimit π W (fromDiagram (L.asFunctor ⋙ F))).hom_ext
  intro j
  erw [Category.assoc, Category.assoc, sectionComparison_fac, sectionProjection_naturality,
    ← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fac, ← F.map_comp,
    sectionProjection_naturality, F.map_comp]
  rfl

variable (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)
local notation "Bd" => Functor.obj (Functor.whiskeringRight C _ _) B
local notation "Bdc" => Functor.mapHomologicalComplex Bd (ComplexShape.up ℤ)

/-- Restriction of scalars commutes with sections, and the comparison agrees
with restriction at every projection of the limiting cone. -/
private def sectionRestriction [B.IsRightAdjoint] (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) :
    (Bc).obj ((ΓK).obj K) ≅ (ΓK).obj ((Bdc).obj K) :=
  (HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
    ((NatIso.mapHomologicalComplex (Functor.ranCompIsoOfPreserves B π) (.up ℤ)).app K)).app W

private theorem sectionRestriction_fac [B.IsRightAdjoint]
    (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) (j : StructuredArrow W π) :
    (sectionRestriction π W B K).hom ≫ (sectionCone π W ((Bdc).obj K)).π.app j =
      (Bc).map ((sectionCone π W K).π.app j) := by
  ext n : 1
  let e := (Functor.ranCompIsoOfPreserves B π).hom.app (K.X n)
  change e.app W ≫ (π.ran.obj ((Bdc).obj K |>.X n)).map j.hom ≫
      (π.ranCounit.app ((Bdc).obj K |>.X n)).app j.right =
    B.map ((π.ran.obj (K.X n)).map j.hom ≫ (π.ranCounit.app (K.X n)).app j.right)
  erw [← e.naturality_assoc, B.map_comp]
  exact congrArg (B.map ((π.ran.obj (K.X n)).map j.hom) ≫ ·)
    (Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app B (K.X n) π j.right)

private theorem sectionAction [B.IsRightAdjoint]
    (t : Bc ⋙ F ⟶ Bc) (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) :
    let e := (sectionRestriction π W B K).hom
    F.map e ≫ sectionComparison π W F ((Bdc).obj K) ≫
      (ΓK).map (fromDiagramMap (Functor.whiskerLeft K.asFunctor t)) =
        t.app ((ΓK).obj K) ≫ e := by
  intro e
  apply (sectionLimit π W ((Bdc).obj K)).hom_ext
  intro j
  erw [Category.assoc, Category.assoc, Category.assoc, sectionProjection_naturality,
    ← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fac,
    ← Category.assoc, ← F.map_comp, sectionRestriction_fac]
  exact t.naturality ((sectionCone π W K).π.app j)

end

section
open HomologicalComplex DerivedCategory MonoidalCategory
variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {R S : Type u} [CommRing R] [CommRing S]

private theorem tensor_kInjective (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (l r : ℤ) [P.IsStrictlyGE l] [P.IsStrictlyLE r]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    (J : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)] :
    (fromDiagram (J.asFunctor ⋙ TleftCochain P)).IsKInjective := by
  let L := fromDiagram (J.asFunctor ⋙ TleftCochain P)
  have hi (n : ℤ) : Injective (L.X n) := tensor_injective P l r J n
  have hl : L.IsStrictlyGE l := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun c => ?_)
    have : CochainComplex.IsStrictlyGE (J.asFunctor.obj c) 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun m hm => ((evaluation _ _).obj c).map_isZero (J.isZero_of_isStrictlyGE 0 m hm)
    exact (tensor_below P l (J.asFunctor.obj c) n hn).eq_of_src _ _
  exact CochainComplex.isKInjective_of_injective L l

variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
  (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)
local notation "Bd" => Functor.obj (Functor.whiskeringRight C _ _) B
local notation "Bdc" => Functor.mapHomologicalComplex Bd (ComplexShape.up ℤ)
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private theorem pointwise_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X₀ X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y₀ Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X₀ ⟶ X) (v : Y₀ ⟶ Y) (m : X₀ ⟶ (Bc).obj Y₀) (a : X ⟶ I) (b : (Bc).obj Y ⟶ I)
    [QuasiIso u] [QuasiIso ((Bc).map v)] (hb : QuasiIso b)
    (ha : u ≫ a = m ≫ (Bc).map v ≫ b) (hm : QuasiIso (F.map m ≫ t.app Y₀))
    (φ : F.obj I ⟶ I) (hφ : Homotopy (F.map b ≫ φ) (t.app Y ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf u inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff (Q.map (F.map u))]
  have ht : F.map ((Bc).map v) ≫ t.app Y = t.app Y₀ ≫ (Bc).map v := t.naturality v
  rw [← Q.map_comp, ← Category.assoc, ← F.map_comp, ha, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ hφ,
    ← Q.map_comp, ← Q.map_comp, ← Category.assoc _ (t.app Y), ht, Category.assoc,
    ← Category.assoc]
  infer_instance

/-- Transport the action along the quasi-isomorphism to a K-injective
diagram. A single homotopy on diagrams witnesses compatibility on all charts. -/
private theorem diagram_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {J I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [I.IsKInjective] (a : J ⟶ I) (b : (Bdc).obj K ⟶ I) [QuasiIso b]
    (h : ∀ i (φ : F.obj (I.asFunctor.obj i) ⟶ I.asFunctor.obj i),
      Homotopy (F.map (((asD).map b).app i) ≫ φ) (t.app (K.asFunctor.obj i) ≫ ((asD).map b).app i) →
        QuasiIso (F.map (((asD).map a).app i) ≫ φ)) :
    ∃ φ : fromDiagram (I.asFunctor ⋙ F) ⟶ I,
      QuasiIso (fromDiagramMap (Functor.whiskerRight ((asD).map a) F) ≫ φ) ∧
      Nonempty (Homotopy (fromDiagramMap (Functor.whiskerRight ((asD).map b) F) ≫ φ)
        (fromDiagramMap (Functor.whiskerLeft K.asFunctor t) ≫ b)) := by
  let ψ := fromDiagramMap (Functor.whiskerRight ((asD).map b) F)
  have hψ : QuasiIso ψ := (quasiIso_iff_evaluation _).mpr fun i =>
    hf (((asD).map b).app i) ((quasiIso_iff_evaluation b).mp inferInstance i)
  obtain ⟨φ, ⟨hφ⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso ψ
    (fromDiagramMap (Functor.whiskerLeft K.asFunctor t) ≫ b)).1
  refine ⟨φ, (quasiIso_iff_evaluation _).mpr fun i => ?_, ⟨hφ⟩⟩
  exact h i (((asD).map φ).app i) (((evaluation _ _).obj i).mapHomotopy hφ)

variable (π : C ⥤ D) (W : D)
local notation "Γc" => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ _) W)
local notation "ΓK" => Functor.mapHomologicalComplex Γc (ComplexShape.up ℤ)

private def map_comp_homotopy {E V : Type*} [Category* E] [Category* V]
    [Preadditive E] [Preadditive V] (T : E ⥤ V) [T.Additive]
    {L M N O : CochainComplex E ℤ} {a : L ⟶ M} {b : M ⟶ O} {c : L ⟶ N} {d : N ⟶ O}
    (h : Homotopy (a ≫ b) (c ≫ d)) :
    Homotopy ((T.mapHomologicalComplex _).map a ≫ (T.mapHomologicalComplex _).map b)
      ((T.mapHomologicalComplex _).map c ≫ (T.mapHomologicalComplex _).map d) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact T.mapHomotopy h

private theorem section_action_aux {E : Type*} [Category* E] [Abelian E]
    {L M N O P R Z : CochainComplex E ℤ}
    (e : L ⟶ M) (b : M ⟶ N) (c : Z ⟶ P) (d : P ⟶ R)
    (w : N ⟶ O) (v : M ⟶ Z) (k : L ⟶ P) (a : O ⟶ R) (b₀ : Z ⟶ O)
    (h : b ≫ w = v ≫ b₀) (h' : e ≫ v ≫ c = k) (h'' : Homotopy (b₀ ≫ a) (c ≫ d)) :
    Q.map (e ≫ b) ≫ Q.map w ≫ Q.map a = Q.map k ≫ Q.map d := by
  rw [← Q.map_comp, ← Q.map_comp, Category.assoc, ← Category.assoc b, h,
    Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ h'', ← h',
    ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, Category.assoc, Category.assoc]

private theorem section_action_eq [B.IsRightAdjoint] (t : Bc ⋙ F ⟶ Bc)
    {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    (b : (Bdc).obj K ⟶ I) (φ : fromDiagram (I.asFunctor ⋙ F) ⟶ I)
    (hφ : Homotopy (fromDiagramMap (Functor.whiskerRight ((asD).map b) F) ≫ φ)
      (fromDiagramMap (Functor.whiskerLeft K.asFunctor t) ≫ b)) :
    let b' := (sectionRestriction π W B K).hom ≫ (ΓK).map b
    Q.map (F.map b') ≫ Q.map (sectionComparison π W F I) ≫ Q.map ((ΓK).map φ) =
      Q.map (t.app ((ΓK).obj K)) ≫ Q.map b' := by
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W
  let := T.additive_of_preserves_binary_products
  dsimp only
  rw [F.map_comp, ← Q.map_comp (t.app _), ← Category.assoc (t.app _), Q.map_comp (_ ≫ _)]
  exact section_action_aux _ _ ((ΓK).map (fromDiagramMap (Functor.whiskerLeft K.asFunctor t)))
    _ _ _ _ _ _ (sectionComparison_naturality π W F b) (sectionAction π W F B t K)
    (map_comp_homotopy T hφ)

/-- The quasi-isomorphism between the two K-injective diagrams is a
homotopy equivalence. Sections preserve it, and the action square identifies
the resulting isomorphism with the prescribed fraction. -/
private theorem section_action_iso [B.IsRightAdjoint] (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    [PreservesLimitsOfShape (StructuredArrow W π) F]
    {J I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [I.IsKInjective] [(fromDiagram (J.asFunctor ⋙ F)).IsKInjective]
    (a : J ⟶ I) (b : (Bdc).obj K ⟶ I) [QuasiIso b]
    (h : ∀ i (φ : F.obj (I.asFunctor.obj i) ⟶ I.asFunctor.obj i),
      Homotopy (F.map (((asD).map b).app i) ≫ φ) (t.app (K.asFunctor.obj i) ≫ ((asD).map b).app i) →
        QuasiIso (F.map (((asD).map a).app i) ≫ φ))
    [QuasiIso ((sectionRestriction π W B K).hom ≫ (ΓK).map b)]
    [QuasiIso (F.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b))] :
    IsIso (Q.map (F.map ((ΓK).map a)) ≫
      inv (Q.map (F.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b))) ≫
      Q.map (t.app ((ΓK).obj K))) := by
  obtain ⟨φ, hq, ⟨hφ⟩⟩ := diagram_action F B t hf K a b h
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W
  let := T.additive_of_preserves_binary_products
  let ψ : fromDiagram (J.asFunctor ⋙ F) ⟶ fromDiagram (I.asFunctor ⋙ F) :=
    fromDiagramMap (Functor.whiskerRight ((asD).map a) F)
  have hq' : QuasiIso ((ΓK).map (ψ ≫ φ)) := homotopyEquivalences_le_quasiIso _ _ _
    (T.homotopyEquivalences_mapHomologicalComplex_map _ ((CochainComplex.IsKInjective.quasiIso_iff (ψ ≫ φ)).mp hq))
  have := sectionComparison_iso π W F J
  erw [← isIso_comp_right_iff _ (Q.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b)),
    Category.assoc, Category.assoc, ← section_action_eq F B π W t K b φ hφ,
    IsIso.inv_hom_id_assoc, ← Category.assoc, ← Q.map_comp, sectionComparison_naturality,
    Q.map_comp, Category.assoc, ← Q.map_comp, ← (T.mapHomologicalComplex _).map_comp]
  exact inferInstanceAs (IsIso (Q.map (sectionComparison π W F J) ≫ Q.map ((ΓK).map (ψ ≫ φ))))

end

section
open DerivedCategory
local notation "U" => ModuleCat.restrictScalars (Ideal.Quotient.mk (GlobalPrism.I G))
local notation "Uc" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (Ideal.Quotient.mk (GlobalPrism.I G))) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (GlobalPrism.I G))) (ComplexShape.up ℤ)
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private theorem single_action {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ T)
    (hi : IsIso (liftReduction k)) :
    let j := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv M T k
    let m := (CochainComplex.singleFunctor _ 0).map j ≫
      (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T
    QuasiIso (F.map m ≫ (scalarAction (adjC) θ).app ((CochainComplex.singleFunctor _ 0).obj T)) := by
  intro j m
  let Y := (CochainComplex.singleFunctor _ 0).obj T
  let b := 𝟙 ((Uc).obj Y)
  have hb := hf b inferInstance
  have h := (reduction_test θ hf hθ m b (liftReduction k) (by
    erw [reductionAdj_single, Category.assoc, Iso.inv_hom_id_app_assoc]
    unfold b
    erw [Q.map_id, Category.comp_id])).mp hi
  rw [← isIso_Q_map_iff_quasiIso, Q.map_comp]
  have he : inv (Q.map (F.map b)) = 𝟙 _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    unfold b
    erw [F.map_id, Q.map_id, Category.comp_id]
  erw [he, Category.id_comp] at h
  exact h

private def evalResolution {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    (CochainComplex.singleFunctor _ 0).obj (D.obj i) ⟶ J.cochainComplex.asFunctor.obj i :=
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D ≫
    (H.mapHomologicalComplex _).map J.ι'

private theorem evalResolution_quasi {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    QuasiIso (evalResolution J i) := by
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  exact quasiIso_comp
    ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D)
    ((H.mapHomologicalComplex _).map J.ι')

private theorem evalResolution_zero {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    (evalResolution J i).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (D.obj i)).hom ≫ (aug J).app i := by
  unfold evalResolution
  dsimp only
  erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]
  rfl

private theorem evalResolution_lift (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ}
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (i : Pairs) (j : P.obj i ⟶ (res).obj (B.obj i))
    (h : (aug J).app i ≫ (a.f 0).app i = j ≫ (res).map ((aug K).app i) ≫ (b.f 0).app i) :
    evalResolution J i ≫ ((asD).map a).app i =
      ((CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app (B.obj i)) ≫
        (Uc).map (evalResolution K i) ≫ ((asD).map b).app i := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, CochainComplex.singleFunctor,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Iso.inv_hom_id_assoc]
  erw [HomologicalComplex.comp_f, evalResolution_zero J,
    HomologicalComplex.comp_f ((Uc).map (evalResolution K i)), Functor.mapHomologicalComplex_map_f,
    evalResolution_zero K, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc]
  exact congrArg ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (P.obj i)).hom ≫ ·) h

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The projection formula at one open, without
coefficient classes. The map to test is specified by its adjoint on injective
models. A bounded finite projective representative of the perfect quotient
allows tensoring through the limit computing sections over this open. -/
private theorem chart_projection_at (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (_ : ∀ i, IsIso (liftReduction (k.app i)))
    (_ : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I))
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (Pairs ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    [QuasiIso b]
    (_ : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap f k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b)
    (W : X.Opensᵒᵖ) (g : (derivedReduction G).obj ((chartSections f J).obj W) ⟶
      (chartSections f K).obj W)
    (_ : (reductionAdj G).homEquiv _ _ g ≫ (chartRestriction f K b).app W =
      DerivedCategory.Q.map (((onOpens f).map a).app W)) : IsIso g := by
  rename_i hi hp _ _ _ ha hg
  obtain ⟨L, l, r, hl, hr, hfin, hproj, hf, θ, hθ⟩ := fibreProjectives (Ideal.Quotient.mk G.I) hp
  let := (ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk G.I)).isRightAdjoint
  let T := (chartProjection f).ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let b' := (sectionRestriction (chartProjection f) W (res) K.cochainComplex).hom ≫
    (T.mapHomologicalComplex (.up ℤ)).map b
  let Y := (((chartProjection f).ran ⋙ (evaluation _ (ModuleCat.{u} (A ⧸ G.I))).obj W).mapHomologicalComplex
    (.up ℤ)).obj K.cochainComplex
  have hb' : QuasiIso b' := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
      ((res).mapDerivedCategoryFactors.hom.app Y)]
    exact chartRestriction_iso f K b W
  have := hf b' hb'
  apply (reduction_test θ hf hθ (Y := Y) ((T.mapHomologicalComplex _).map a) b' g hg).mpr
  have := CochainComplex.isKInjective_of_injective I 0
  have := tensor_kInjective L l r J.cochainComplex
  have := tensor_limits L l r (StructuredArrow W (chartProjection f))
  refine section_action_iso _ (res) (chartProjection f) W (scalarAction (adjC) θ) hf
    K.cochainComplex a b ?_
  intro i φ hφ
  have hu := evalResolution_quasi J i
  have hv := evalResolution_quasi K i
  have hb : QuasiIso (((asD).map b).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation b).mp inferInstance i
  refine pointwise_action (Y := K.cochainComplex.asFunctor.obj i) _ (res) (scalarAction (adjC) θ) hf
    (evalResolution J i) (evalResolution K i)
    _ (((asD).map a).app i) (((asD).map b).app i) hb ?_
    (single_action θ hf hθ (k.app i) (hi i)) φ hφ
  exact evalResolution_lift f J K a b i ((transposedMap f k).app i)
    (NatTrans.congr_app (aug_lift (resD) J K (transposedMap f k) a b ha) i)

end

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. A perfect change of scalars commutes with
derived chart sections. The ordinary comparison is a map of module diagrams
whose derived lifts are invertible on every chart and preserve the chosen coefficients. -/
private theorem chart_baseChange_sections
    {P : Pairs ⥤ ModuleCat.{u} A} {B : Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)}
    (uP : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of A A) ⟶ P)
    (uB : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ B)
    (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (_ : ∀ i, IsIso (liftReduction (k.app i)))
    (_ : ∀ i, (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (uP.app i) ≫ k.app i =
      (scalarReduction_exists G).exists.choose ≫ uB.app i)
    (_ : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I)) (J : InjectiveResolution P) :
    ∃ (K : InjectiveResolution B) (e : (chartSections f J ⋙ derivedReduction G) ≅ chartSections f K),
      (derivedReduction G).map (chartUnit f J uP) ≫ e.hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ chartUnit f K uB := by
  rename_i hi hk hp
  let := diagramInjectives (Pairs) (A ⧸ G.I)
  let K := injectiveResolution B
  obtain ⟨I, hge, hinj, b, hb, a, ha⟩ := chartResolution f k J K
  let v : chartSections f J ⟶ (onOpens f).obj I ⋙ DerivedCategory.Q :=
    Functor.whiskerRight ((onOpens f).map a) DerivedCategory.Q
  exact ⟨K, adjointIso (reductionAdj G) v (chartRestriction f K b)
    (chartRestriction_iso f K b) (chart_projection_at f k hi hp J K a b ha)
    (chartUnit f J uP) (liftReduction (scalarReduction_exists G).exists.choose)
    (chartUnit f K uB) (chart_unit_lift f uP uB k hk J K a b ha)⟩

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Equation (II.1.5.3.3) as a map of diagrams before deriving. Its adjoint is
reduction of a compatible family in the completed envelope. -/
private def chartTensorMap [Smooth f] (hc : G.IsICrystalline) :
    PrismaticOpen.completedDiagram f N ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ pdDiagram f N hc where
  app i := (i.1.tensorMap_exists i.2.len N).exists.choose
  naturality {i j} g := by
    let q := Ideal.Quotient.mk G.I
    let adj := ModuleCat.extendRestrictScalarsAdj q
    let P := PrismaticOpen.completedDiagram f N
    let B := pdDiagram f N hc
    let k (l : Pairs) : (ModuleCat.extendScalars q).obj (P.obj l) ⟶ B.obj l :=
      (l.1.tensorMap_exists l.2.len N).exists.choose
    change (ModuleCat.extendScalars q).map (P.map g) ≫ k j = k i ≫ B.map g
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    ext x
    change (adj.homEquiv _ _ (k j)) (DiagonalChart.completedMap N (leOfHom g.1) g.2 x) =
      DiagonalChart.completedPDMap (leOfHom g.1) g.2 ((adj.homEquiv _ _ (k i)) x)
    exact ((j.1.tensorMap_exists j.2.len N).exists.choose_spec _).trans
      ((RingHom.congr_fun (DiagonalChart.completedReduction_natural N (leOfHom g.1) g.2) x).symm.trans
        (congrArg (DiagonalChart.completedPDMap (leOfHom g.1) g.2)
          ((i.1.tensorMap_exists i.2.len N).exists.choose_spec x).symm))

/-- The square of ordinary coefficient maps commutes on the generator one. -/
private theorem chartTensorMap_unit [Smooth f] (hc : G.IsICrystalline) (i : Pairs) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map ((completedCoefficients f N).app i) ≫
      (chartTensorMap f N hc).app i = (scalarReduction_exists G).exists.choose ≫ (pdCoefficients f N hc).app i := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (adj.homEquiv _ _ (i.1.tensorMap_exists i.2.len N).exists.choose)
    (algebraMap A (i.1.completedEnvelope i.2.len N) 1) =
    algebraMap (A ⧸ G.I) (i.1.completedPD i.2.len) ((adj.homEquiv _ _ (scalarReduction_exists G).exists.choose) 1)
  rw [(i.1.tensorMap_exists i.2.len N).exists.choose_spec, (scalarReduction_exists G).exists.choose_spec]
  simp only [map_one]
  rfl

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Equation (II.1.5.3.3) after taking the derived
right Kan extension over the chart projection. The input is a resolution of
the chart diagram. Its coefficient class reduces via the quotient on scalars. -/
private theorem chart_reduction_sections [Smooth f] (hc : G.IsICrystalline)
    (_ : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I))
    (J : InjectiveResolution (PrismaticOpen.completedDiagram f N)) :
    ∃ (K : InjectiveResolution (pdDiagram f N hc))
      (e : (chartSections f J ⋙ derivedReduction G) ≅ pdSections f N K),
      (derivedReduction G).map (completedChartUnit f N J) ≫ e.hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ pdUnit f N K := by
  rename_i hp
  exact chart_baseChange_sections f (completedCoefficients f N) (pdCoefficients f N hc)
    (chartTensorMap f N hc) (fun i => i.1.derivedFibreMap_isIso i.2.len N hc) (chartTensorMap_unit f N hc) hp J

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Derived reduction commutes with the chart
limits over each open. Apply (3.2.5) to the completed charts, carrying the
structure-sheaf unit to the family of units in the completed PD envelopes. -/
private theorem reduction_pd_sections [Smooth f] (hc : G.IsICrystalline)
    (_ : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I)) :
    ∃ (J : InjectiveResolution (pdDiagram f N hc))
      (e : (PrismaticOpen.derivedSections f N ⋙ derivedReduction G) ≅ pdSections f N J),
      (derivedReduction G).map (PrismaticOpen.unitClass f N) ≫ e.hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ pdUnit f N J := by
  rename_i hp
  obtain ⟨J, e, he⟩ := site_chart_sections f N
  obtain ⟨K, d, hd⟩ := chart_reduction_sections f N hc hp J
  refine ⟨K, Functor.isoWhiskerRight e (derivedReduction G) ≪≫ d, ?_⟩
  change _ ≫ (derivedReduction G).map (e.hom.app (op ⊤)) ≫ d.hom.app (op ⊤) = _
  let F := derivedReduction G
  have h : F.map (PrismaticOpen.unitClass f N) ≫ F.map (e.hom.app (op ⊤)) =
      F.map (completedChartUnit f N J) := (F.map_comp _ _).symm.trans (congrArg F.map he)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d.hom.app (op ⊤)) h).trans hd)

section

/-- The resolved de Rham complex before evaluation at opens. -/
private def resolvedForms : CochainComplex (X.Opensᵒᵖ ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ :=
  letI := baseModulePresheaf_preservesZero f
  ((baseModulePresheaf f).mapHomologicalComplex _).obj
    ((deRham_resolution_exists f).choose.extend ComplexShape.embeddingUpNat)

/-- The unit of the resolved forms as a compatible family over all opens. -/
private def formsFamily :
    (Functor.const _).obj (ModuleCat.of _ (A ⧸ G.I)) ⟶ (resolvedForms f).X 0 where
  app W := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of _ (A ⧸ G.I))).inv ≫
    (deRhamUnit_exists f).exists.choose.f 0 ≫ ((resolvedForms f).X 0).map (homOfLE le_top).op
  naturality {U V} g := by
    dsimp only [Functor.const_obj_map]
    erw [Category.id_comp, Category.assoc, Category.assoc, ← ((resolvedForms f).X 0).map_comp]
    congr 3

/-- Projection from presentations of affine opens to the opens. -/
private def chartOpen : DiagonalChart f ⥤ X.Opensᵒᵖ where
  obj C := op C.U
  map g := (homOfLE (DiagonalChart.Refines.subset (leOfHom g))).op

private def formsOnCharts :
    CochainComplex (DiagonalChart f ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ :=
  (((Functor.whiskeringLeft _ _ _).obj (chartOpen f)).mapHomologicalComplex _).obj (resolvedForms f)

local notation "πpull" =>
  Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat (A ⧸ GlobalPrism.I G))) (chartProjection f)

/-- Transpose in the simplex direction only. Its value on a chart compares
sections on that affine open with the Čech–Alexander complex for its presentation. -/
private def affineTranspose {L : CochainComplex (Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ}
    (t : ((πpull).mapHomologicalComplex _).obj (resolvedForms f) ⟶ L) :=
  let p := CategoryTheory.Prod.fst (DiagonalChart f) SimplexCategory
  letI := (p.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
  ((p.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).mapHomologicalComplex (.up ℤ)).homEquiv (formsOnCharts f) L t

/-- Transpose along the entire chart projection. -/
private def sectionsTranspose {L : CochainComplex (Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ}
    (t : ((πpull).mapHomologicalComplex _).obj (resolvedForms f) ⟶ L) :
    resolvedForms f ⟶ ((chartProjection f).ran.mapHomologicalComplex _).obj L :=
  letI := ((chartProjection f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
  (((chartProjection f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).mapHomologicalComplex (.up ℤ)).homEquiv _ _ t

section
open AlgebraicTopology SimplexCategory
open scoped Simplicial

/-- Adjoin a new least vertex to a simplex. -/
private def addVertex {a b : SimplexCategory} (g : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun i => (g.toOrderHom i).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge h (Fin.succ_pos i))
        | succ j =>
          exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private def decalage : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len+1⦌
  map g := addVertex g
  map_id a := by
    ext i : 3
    cases i using Fin.cases <;> rfl
  map_comp g h := by
    ext i : 3
    cases i using Fin.cases <;> rfl

private theorem decalage_delta {n : ℕ} (i : Fin (n+2)) :
    decalage.map (δ i) = δ i.succ := by
  ext j : 3
  cases j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

private def skipVertex : 𝟭 SimplexCategory ⟶ decalage where
  app a := δ (0 : Fin (a.len+2))
  naturality {a b} g := by
    ext i : 3
    change (0 : Fin (b.len+2)).succAbove (g.toOrderHom i) =
      (addVertex g).toOrderHom ((0 : Fin (a.len+2)).succAbove i)
    rw [Fin.succAbove_zero, Fin.succAbove_zero]
    rfl

variable {V : Type*} [Category* V] [Abelian V]

/-- Restriction to the old vertices is split in each degree by a codegeneracy.
For an injective cosimplicial object we can choose a natural retraction. -/
private theorem extra_degeneracy (L : SimplexCategory ⥤ V) [Injective L] :
    ∃ s : decalage ⋙ L ⟶ L, Functor.whiskerRight skipVertex L ≫ s = 𝟙 L := by
  let v : L ⟶ decalage ⋙ L := Functor.whiskerRight skipVertex L
  have : Mono v := by
    apply (NatTrans.mono_iff_mono_app' _ _).mpr
    intro a
    apply mono_of_mono_fac (f := L.map (σ (0 : Fin (a.len+1)))) (h := 𝟙 (L.obj a))
    change L.map (δ (Fin.castSucc (0 : Fin (a.len+1)))) ≫ L.map (σ _) = _
    rw [← L.map_comp, δ_comp_σ_self, L.map_id]
  exact ⟨Injective.factorThru (𝟙 L) v, Injective.comp_factorThru _ _⟩

private theorem contraction_quasi {D : Type*} [Category D] [Abelian D]
    (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨⟨q, p, Homotopy.ofEq hinv, H.symm⟩, rfl⟩

private theorem alternating_d (L : SimplexCategory ⥤ V) (n : ℕ) :
    ((alternatingCofaceMapComplex V).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n := by
  exact CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private theorem alternating_zero (L : SimplexCategory ⥤ V) :
    ((alternatingCofaceMapComplex V).obj L).d 0 1 = L.map (δ (0 : Fin 2)) - L.map (δ (1 : Fin 2)) := by
  erw [alternating_d L 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    sub_eq_add_neg]
  rfl

/-- The retraction supplies the contracting homotopy for alternating cofaces.
The component at the new vertex gives the augmentation in degree zero. -/
private theorem cone_quasi (L : SimplexCategory ⥤ V) [Injective L] (M : V)
    (η : M ⟶ L.obj ⦋0⦌) [Mono η]
    (he : η ≫ L.map (δ (0 : Fin 2)) = η ≫ L.map (δ (1 : Fin 2)))
    (h : η ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0)
    (hl : ∀ s : decalage ⋙ L ⟶ L, ∃ ε : L.obj ⦋0⦌ ⟶ M,
      ε ≫ η = L.map (δ (1 : Fin 2)) ≫ s.app ⦋0⦌) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) M).symm ⟨η, h⟩) := by
  obtain ⟨s, hs⟩ := extra_degeneracy L
  obtain ⟨ε, hε⟩ := hl s
  have hz (n : ℕ) : CosimplicialObject.δ L (0 : Fin (n+2)) ≫ s.app ⦋n⦌ = 𝟙 _ :=
    NatTrans.congr_app hs ⦋n⦌
  have hu (n : ℕ) (i : Fin (n+2)) :
      CosimplicialObject.δ L i.succ ≫ s.app ⦋n+1⦌ = s.app ⦋n⦌ ≫ CosimplicialObject.δ L i := by
    have hn := s.naturality (δ i)
    rw [Functor.comp_map, decalage_delta] at hn
    exact hn
  refine contraction_quasi ((alternatingCofaceMapComplex V).obj L) M ε η (fun n => s.app ⦋n⦌) h ?_ ?_ ?_
  · apply (cancel_mono η).mp
    erw [Category.assoc, hε, ← Category.assoc, ← he, Category.assoc, hz, Category.comp_id, Category.id_comp]
  · erw [alternating_zero L, Preadditive.sub_comp, hz, hε, sub_add_cancel]
    rfl
  · intro n
    erw [alternating_d L (n+1), alternating_d L n]
    let r (k : ℕ) : L.obj ⦋k+1⦌ ⟶ L.obj ⦋k⦌ := s.app ⦋k⦌
    change AlternatingCofaceMapComplex.objD L (n+1) ≫ r (n+1) +
      r n ≫ AlternatingCofaceMapComplex.objD L n = 𝟙 (L.obj ⦋n+1⦌)
    simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
      (-1 : ℤ) ^ i.val • (CosimplicialObject.δ L i ≫ r (n+1))]
    have h₀ : CosimplicialObject.δ L (0 : Fin (n+3)) ≫ r (n+1) = 𝟙 _ := hz _
    have h₁ (i : Fin (n+2)) : CosimplicialObject.δ L i.succ ≫ r (n+1) =
        r n ≫ CosimplicialObject.δ L i := hu _ i
    simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
    abel

private def otherVertex (L : SimplexCategory ⥤ V) :
    (Functor.const _).obj (L.obj ⦋0⦌) ⟶ decalage ⋙ L where
  app n := L.map (SimplexCategory.const _ _ 0)
  naturality {i j} g := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← L.map_comp]
    rfl

private theorem cone_killed {L : SimplexCategory ⥤ V} (c : Cone L) :
    c.π.app ⦋0⦌ ≫ ((alternatingCofaceMapComplex V).obj L).d 0 1 = 0 := by
  erw [alternating_zero, Preadditive.comp_sub, c.w, c.w, sub_self]

private theorem cone_edge {L : SimplexCategory ⥤ V} [Injective L] (c : Cone L) (hc : IsLimit c) :
    QuasiIso ((CochainComplex.fromSingle₀Equiv ((alternatingCofaceMapComplex V).obj L) c.pt).symm
      ⟨_, cone_killed c⟩) := by
  have : Mono (c.π.app ⦋0⦌) := by
    constructor
    intro Z a b e
    apply hc.hom_ext
    intro n
    rw [← c.w (SimplexCategory.const ⦋0⦌ n 0), ← Category.assoc, e, Category.assoc]
  apply cone_quasi L _ _ (by rw [c.w, c.w])
  intro s
  let d : Cone L := ⟨L.obj ⦋0⦌, otherVertex L ≫ s⟩
  refine ⟨hc.lift d, (hc.fac d ⦋0⦌).trans ?_⟩
  change L.map (SimplexCategory.const _ _ 0) ≫ _ = _
  erw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) from SimplexCategory.Hom.ext_zero_left _ _]
  rfl

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
local notation "V₀" => ModuleCat R
local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "L₁" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R)) p₁

private def simplexObject (D : C × SimplexCategory ⥤ V₀) :=
  (Functor.curry.obj D).flip

private def simplexCone (D : C × SimplexCategory ⥤ V₀) : Cone (simplexObject D) where
  pt := (p₁).ran.obj D
  π :=
    { app n := Functor.whiskerLeft (CategoryTheory.Prod.sectL C n) ((p₁).ranCounit.app D)
      naturality := by
        intro i j g
        refine NatTrans.ext (funext fun c => ?_)
        have h := ((p₁).ranCounit.app D).naturality (CategoryTheory.Prod.mkHom (𝟙 c) g)
        change ((p₁).ran.obj D).map (𝟙 c) ≫ _ = _ at h
        erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
        erw [Functor.const_obj_map, Category.id_comp]
        exact h }

private def coneMap {D : C × SimplexCategory ⥤ V₀} (s : Cone (simplexObject D)) :
    (L₁).obj s.pt ⟶ D where
  app i := (s.π.app i.2).app i.1
  naturality {i j} g := by
    have h := NatTrans.congr_app (s.w g.2) j.1
    change s.pt.map g.1 ≫ _ = _ ≫ _
    erw [← h, NatTrans.comp_app, ← Category.assoc, (s.π.app i.2).naturality, Category.assoc]
    change _ ≫ D.map (CategoryTheory.Prod.mkHom g.1 (𝟙 i.2)) ≫
      D.map (CategoryTheory.Prod.mkHom (𝟙 j.1) g.2) = _
    rw [← D.map_comp]
    congr 2
    exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- A right Kan extension along the first projection is the limit over
simplices in the category of diagrams on the first factor. -/
private def simplexLimit (D : C × SimplexCategory ⥤ V₀) : IsLimit (simplexCone D) where
  lift s := ((p₁).ranAdjunction V₀).homEquiv _ _ (coneMap s)
  fac s n := by
    let d := (p₁).ranAdjunction V₀
    have h := (d.homEquiv _ _).symm_apply_apply (coneMap s)
    rw [Adjunction.homEquiv_counit, show d.counit = _ from (p₁).ranAdjunction_counit _] at h
    exact NatTrans.ext (funext fun c => NatTrans.congr_app h (c,n))
  uniq s m h := by
    let d := (p₁).ranAdjunction V₀
    apply (d.homEquiv _ _).symm.injective
    erw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, show d.counit = _ from (p₁).ranAdjunction_counit _]
    exact NatTrans.ext (funext fun i => NatTrans.congr_app (h i.2) i.1)

private theorem simplex_injective (D : C × SimplexCategory ⥤ V₀) [Injective D] :
    Injective (simplexObject D) :=
  (Functor.currying.symm.trans Functor.flipping).functor.injective_obj D

open Preadditive HomologicalComplex₂
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

/-- The signs for the total differential are those of the edge criteria
in GB §5, with resolution degree first. -/
private theorem edge_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

private theorem edge_map [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (B : HomologicalComplex₂ V upN upN)
    (f : ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B)
    (hf : ∀ p, QuasiIso (f.f p)) :
    ∃ t : G ⟶ B.total upN, QuasiIso t ∧ t.f 0 = (f.f 0).f 0 ≫ B.ιTotal upN 0 0 0 rfl := by
  let k (p : ℕ) := (f.f p).f 0
  have hh (p : ℕ) : k p ≫ (B.d p (p+1)).f 0 = G.d p (p+1) ≫ k (p+1) := by
    have h := congrArg (fun g => g.f 0) (f.comm p (p+1))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    erw [CochainComplex.single₀_map_f_zero] at h
    exact h
  have hv (p : ℕ) : k p ≫ (B.X p).d 0 1 = 0 := by
    have h := (f.f p).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at h
    exact h
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun p => k p ≫ B.ιTotal upN p 0 p rfl) (fun p => by
      symm
      rw [Category.assoc, edge_d B p 0 p rfl rfl (by omega), comp_add, ← Category.assoc (k p),
        hh, Category.assoc, Linear.comp_units_smul, ← Category.assoc (k p), hv, zero_comp,
        smul_zero, add_zero])
  exact ⟨t, AffineCris.quasiIso_of_rowEdge G f hf t (fun p => rfl), rfl⟩

/-- The ordinary alternating coface complex, retaining the chart variable. -/
private def simplexComplex :
    (C × SimplexCategory ⥤ ModuleCat.{u} R) ⥤ CochainComplex (C ⥤ ModuleCat.{u} R) ℕ :=
  Functor.curry ⋙ Functor.flipping.functor ⋙ alternatingCofaceMapComplex _

private instance simplexComplex_zero : (simplexComplex (C := C) (R := R)).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext n : 1
    rfl

private def simplexAug (D : C × SimplexCategory ⥤ ModuleCat.{u} R) :
    (CochainComplex.single₀ _).obj ((p₁).ran.obj D) ⟶ simplexComplex.obj D :=
  (CochainComplex.fromSingle₀Equiv (simplexComplex.obj D) _).symm ⟨_, cone_killed (simplexCone D)⟩

private theorem simplexAug_zero (D : C × SimplexCategory ⥤ ModuleCat.{u} R) :
    (simplexAug D).f 0 = (simplexCone D).π.app ⦋0⦌ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem simplexAug_quasi (D : C × SimplexCategory ⥤ ModuleCat.{u} R) [Injective D] :
    QuasiIso (simplexAug D) := by
  have := simplex_injective D
  exact cone_edge (simplexCone D) (simplexLimit D)

private def edgeFamily {G : CochainComplex V ℕ} {B : HomologicalComplex₂ V upN upN}
    (l : ∀ n, (CochainComplex.single₀ _).obj (G.X n) ⟶ B.X n)
    (h : ∀ p q, (l p).f 0 ≫ (B.d p q).f 0 = G.d p q ≫ (l q).f 0) :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G ⟶ B where
  f := l
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
    exact h p q

local notation "dB" => Functor.mapHomologicalComplex simplexComplex upN
local notation "ranC" => Functor.mapHomologicalComplex (Functor.ran p₁) upN

/-- The edge from the limit of an injective resolution is a quasi-isomorphism
by the contraction of the augmented coface complexes. -/
private theorem simplex_left (J : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} R) ℕ)
    [∀ n, Injective (J.X n)] :
    let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J
    ∃ t : (ranC).obj J ⟶ B.total upN, QuasiIso t ∧
      t.f 0 = (simplexCone (J.X 0)).π.app ⦋0⦌ ≫ B.ιTotal upN 0 0 0 rfl := by
  intro B
  let l : ∀ n, (CochainComplex.single₀ _).obj (((ranC).obj J).X n) ⟶ B.X n :=
    fun n => simplexAug (J.X n)
  have h (p q : ℕ) : (l p).f 0 ≫ (B.d p q).f 0 = ((ranC).obj J).d p q ≫ (l q).f 0 := by
    dsimp only [l]
    erw [simplexAug_zero, simplexAug_zero]
    apply NatTrans.ext
    funext i
    exact (NatTrans.congr_app ((p₁).ranCounit.naturality (J.d p q)) (i,⦋0⦌)).symm
  obtain ⟨t, ht, h₀⟩ := edge_map _ B (edgeFamily l h) (fun n => simplexAug_quasi (J.X n))
  exact ⟨t, ht, h₀.trans (congrArg (· ≫ _) (simplexAug_zero _))⟩

private def atSimplex (n : ℕ) :
    (C × SimplexCategory ⥤ ModuleCat.{u} R) ⥤ C ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.sectL C ⦋n⦌)

private instance atSimplex_additive (n : ℕ) : (atSimplex (C := C) (R := R) n).Additive := by
  unfold atSimplex
  infer_instance

/-- The other edge is a quasi-isomorphism since evaluation at a simplex
is exact. The two inclusions at degree zero have the same target summand. -/
private theorem simplex_right {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D) :
    let B : HomologicalComplex₂ (C ⥤ ModuleCat.{u} R) upN upN := (dB).obj J.cocomplex
    ∃ t : simplexComplex.obj D ⟶ B.total upN, QuasiIso t ∧
      t.f 0 = (atSimplex 0).map (J.ι.f 0) ≫ B.ιTotal upN 0 0 0 rfl := by
  intro B
  let G := simplexComplex.obj D
  let l (n : ℕ) : (CochainComplex.single₀ _).obj (G.X n) ⟶ B.flip.X n :=
    (HomologicalComplex.singleMapHomologicalComplex (atSimplex n) upN 0).inv.app D ≫
      ((atSimplex n).mapHomologicalComplex _).map J.ι
  have hl (n : ℕ) : (l n).f 0 = (atSimplex n).map (J.ι.f 0) := by
    dsimp only [l]
    erw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Category.assoc, Functor.mapHomologicalComplex_map_f]
    simp
    erw [Category.id_comp, Category.id_comp]
  have h (p q : ℕ) : (l p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (l q).f 0 := by
    erw [hl, hl]
    exact (simplexComplex.map (J.ι.f 0)).comm p q
  have hq (n : ℕ) : QuasiIso (l n) := by
    have : (atSimplex (C := C) (R := R) n).PreservesHomology := by
      unfold atSimplex
      infer_instance
    exact quasiIso_comp
      ((HomologicalComplex.singleMapHomologicalComplex (atSimplex n) upN 0).inv.app D)
      (((atSimplex n).mapHomologicalComplex _).map J.ι)
  let k (q : ℕ) := (l q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (l q).comm 0 1
    erw [HomologicalComplex.single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) l h) hq t
    (fun _ => rfl), congrArg (· ≫ _) (hl 0)⟩

/-- In a target vanishing below degree zero, homotopic maps agree strictly
on degree-zero cycles. This keeps track of the coefficient through a roof. -/
private theorem factor_with_cycle {Z X L : CochainComplex V ℤ} [L.IsKInjective] [L.IsStrictlyGE 0]
    (a : Z ⟶ X) (b : Z ⟶ L) [QuasiIso a] [QuasiIso b] {M : V} (x : M ⟶ Z.X 0)
    (hx : x ≫ Z.d 0 1 = 0) :
    ∃ w : X ⟶ L, QuasiIso w ∧ x ≫ a.f 0 ≫ w.f 0 = x ≫ b.f 0 := by
  obtain ⟨w, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso a b).1
  refine ⟨w, (quasiIso_iff_comp_left a _).mp ?_, ?_⟩
  · rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.Q_map_eq_of_homotopy _ h]
    infer_instance
  · have he := h.comm 0
    rw [HomologicalComplex.comp_f, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
      (L.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_tgt (h.hom 0 (-1)) 0,
      zero_comp, add_zero] at he
    rw [he, comp_add, ← Category.assoc, hx, zero_comp, zero_add]

private theorem aug_cycle {D : Type*} [Category* D] [Abelian D] {M : D}
    (J : InjectiveResolution M) : aug J ≫ J.cochainComplex.d 0 1 = 0 := by
  have h := J.ι'.comm 0 1
  erw [HomologicalComplex.single_obj_d, zero_comp] at h
  have e := congrArg ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv ≫ ·) h
  simpa only [aug, InjectiveResolution.ι'_f_zero, Category.assoc, Iso.inv_hom_id_assoc,
    comp_zero] using e

local notation "emb" => ComplexShape.embeddingUpNat

private theorem edge_extend {D : Type*} [Category* D] [Abelian D] (F : D ⥤ V) [F.Additive]
    {M : D} (J : InjectiveResolution M) {T : CochainComplex V ℕ}
    (t : (F.mapHomologicalComplex upN).obj J.cocomplex ⟶ T) [QuasiIso t] :
    ∃ w : (F.mapHomologicalComplex _).obj J.cochainComplex ⟶ T.extend emb,
      QuasiIso w ∧ (F.map (aug J) ≫ w.f 0) =
        F.map (J.ι.f 0) ≫ t.f 0 ≫ (T.extendXIso emb (i := 0) rfl).inv := by
  let e := F.mapExtendIso J.cocomplex emb
  have := (HomologicalComplex.quasiIso_extendMap_iff t emb).mpr inferInstance
  refine ⟨e.hom ≫ HomologicalComplex.extendMap t emb, quasiIso_comp e.hom (HomologicalComplex.extendMap t emb), ?_⟩
  erw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f t emb (i := 0) rfl,
    ← Category.assoc (e.hom.f _), F.mapExtendIso_hom_f_comp_extendXIso,
    ← Category.assoc, ← F.map_comp, aug, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem left_coeff {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {M : C ⥤ ModuleCat.{u} R} (u : (L₁).obj M ⟶ D) :
    ((p₁).ranAdjunction _).homEquiv _ _ u ≫ (simplexCone D).π.app ⦋0⦌ = (atSimplex 0).map u := by
  let d := (p₁).ranAdjunction (ModuleCat.{u} R)
  have h := (d.homEquiv _ _).symm_apply_apply u
  rw [Adjunction.homEquiv_counit, show d.counit = _ from (p₁).ranAdjunction_counit _] at h
  exact NatTrans.ext (funext fun i => NatTrans.congr_app h (i, ⦋0⦌))

private theorem coefficient_square {D E : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {M : C ⥤ ModuleCat.{u} R} (u : (L₁).obj M ⟶ D) (k : D ⟶ E) :
    (atSimplex 0).map u ≫ (atSimplex 0).map k =
      ((p₁).ranAdjunction _).homEquiv _ _ u ≫ (p₁).ran.map k ≫ (simplexCone E).π.app ⦋0⦌ := by
  have h := left_coeff (M := M) (u ≫ k)
  erw [((p₁).ranAdjunction _).homEquiv_naturality_right, Category.assoc, (atSimplex 0).map_comp] at h
  exact h.symm

private theorem coefficient_paste {M D K P Q T S W : V}
    {u : M ⟶ D} {k : D ⟶ K} {m : M ⟶ P} {n : P ⟶ Q} {π : Q ⟶ K}
    {a : Q ⟶ T} {b : D ⟶ T} {i : K ⟶ T} {e : T ⟶ S} {c : W ⟶ S} {r : S ⟶ W} {g : P ⟶ W}
    (h : u ≫ k = m ≫ n ≫ π) (ha : a = π ≫ i) (hb : b = k ≫ i)
    (hc : g ≫ c = n ≫ a ≫ e) (hr : g ≫ c ≫ r = g) :
    u ≫ (b ≫ e) ≫ r = m ≫ g := by
  rw [← hr, ← Category.assoc g, hc, ha, hb]
  simp only [Category.assoc]
  rw [← Category.assoc, h, Category.assoc, Category.assoc]

/-- Compare the alternating coface complex with the derived limit and
identify the image of a compatible family in degree zero. -/
private theorem simplex_comparison {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {M : C ⥤ ModuleCat.{u} R} (u : (L₁).obj M ⟶ D) (J : InjectiveResolution D) :
    let U := (p₁).ran (H := ModuleCat.{u} R)
    let Y := simplexComplex.obj D
    ∃ w : Y.extend emb ⟶ (U.mapHomologicalComplex _).obj J.cochainComplex, QuasiIso w ∧
      (atSimplex 0).map u ≫ (Y.extendXIso emb (i := 0) rfl).inv ≫ w.f 0 =
        ((p₁).ranAdjunction _).homEquiv _ _ u ≫ U.map (aug J) := by
  intro U Y
  let d := (p₁).ranAdjunction (ModuleCat.{u} R)
  let := d.right_adjoint_additive
  let L := (U.mapHomologicalComplex _).obj J.cochainComplex
  have hL : CochainComplex.IsStrictlyGE L 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => U.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have hi (n : ℤ) : Injective (L.X n) := d.map_injective _ inferInstance
  have := CochainComplex.isKInjective_of_injective L 0
  obtain ⟨a, ha, ha₀⟩ := simplex_left J.cocomplex
  obtain ⟨b, hb, hb₀⟩ := simplex_right J
  obtain ⟨c, hc, hc₀⟩ := edge_extend U J a
  have hz : U.map (aug J) ≫ L.d 0 1 = 0 := by
    erw [← U.map_comp, aug_cycle, U.map_zero]
  obtain ⟨r, hr, he⟩ := factor_with_cycle c (𝟙 L) (U.map (aug J)) hz
  have := (HomologicalComplex.quasiIso_extendMap_iff b emb).mpr hb
  refine ⟨HomologicalComplex.extendMap b emb ≫ r, quasiIso_comp _ _, ?_⟩
  rw [HomologicalComplex.id_f, Category.comp_id] at he
  erw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f b emb (i := 0) rfl,
    Category.assoc _ _ (r.f 0), Iso.inv_hom_id_assoc]
  exact coefficient_paste (coefficient_square u (J.ι.f 0)) ha₀ hb₀ hc₀ he

/-- Realize a comparison with the alternating complex as a map into
the given resolution on pairs by taking the adjoint over simplices. -/
private theorem simplex_roof {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {M : C ⥤ ModuleCat.{u} R} (u : (L₁).obj M ⟶ D) (J : InjectiveResolution D)
    {Z X : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (x : M ⟶ Z.X 0) (hx : x ≫ Z.d 0 1 = 0)
    (a : Z ⟶ X) (b : Z ⟶ (simplexComplex.obj D).extend emb)
    [QuasiIso a] [QuasiIso b] (m : M ⟶ X.X 0)
    (hm : x ≫ a.f 0 = m) (hu : x ≫ b.f 0 =
      (atSimplex 0).map u ≫ ((simplexComplex.obj D).extendXIso emb (i := 0) rfl).inv) :
    let d := (p₁).ranAdjunction (ModuleCat.{u} R)
    letI := d.right_adjoint_additive
    ∃ t : ((L₁).mapHomologicalComplex _).obj X ⟶ J.cochainComplex,
      QuasiIso ((d.mapHomologicalComplex (.up ℤ)).homEquiv _ _ t) ∧
        (L₁).map m ≫ t.f 0 = u ≫ aug J := by
  intro d
  let := d.right_adjoint_additive
  let U := (p₁).ran (H := ModuleCat.{u} R)
  let L : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ := (U.mapHomologicalComplex _).obj J.cochainComplex
  have hL : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => U.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have hi (n : ℤ) : Injective (L.X n) := d.map_injective _ inferInstance
  have := CochainComplex.isKInjective_of_injective L 0
  obtain ⟨w, hw, hw₀⟩ := simplex_comparison u J
  obtain ⟨v, hv, hv₀⟩ := factor_with_cycle (L := L) a (b ≫ w) x hx
  let e := (d.mapHomologicalComplex (.up ℤ)).homEquiv X J.cochainComplex
  refine ⟨e.symm v, ?_, ?_⟩
  · erw [e.apply_symm_apply]
    exact hv
  erw [← Category.assoc, hm, HomologicalComplex.comp_f, ← Category.assoc, hu,
    Category.assoc, hw₀] at hv₀
  change (L₁).map m ≫ (d.homEquiv _ _).symm (v.f 0) = _
  rw [← d.homEquiv_naturality_left_symm]
  erw [hv₀, ← d.homEquiv_naturality_right, Equiv.symm_apply_apply]

section

open HomologicalComplex

/-!
### The affine comparison via an extra polynomial slot

Keep a distinguished slot before the slots of the ordinary alternating
diagram. In form degree `p` and simplicial degree `n` the coefficient ring is
the completed envelope on `n + 2` slots. Only the first slot is differentiated.
The other slots carry the alternating differential. Merging the first two
slots contracts each augmented row, leaving the PD de Rham complex for a
single presentation. The augmentation of each column skips the first slot.
The two edge maps agree on constants already in bidegree `(0, 0)`.
-/

/-- Replace the two maps to the total complex by a common source. A strictly
commuting square of cycles gives a map of the single complex into the pullback. -/
private theorem alternating_roof {K L T : CochainComplex V ℤ}
    (a : K ⟶ T) (b : L ⟶ T) [QuasiIso a] [QuasiIso b]
    {M : V} (x : M ⟶ K.X 0) (y : M ⟶ L.X 0)
    (hx : x ≫ K.d 0 1 = 0) (hy : y ≫ L.d 0 1 = 0)
    (he : x ≫ a.f 0 = y ≫ b.f 0) :
    ∃ (Z : CochainComplex V ℤ) (z : M ⟶ Z.X 0) (g : Z ⟶ K) (k : Z ⟶ L),
      QuasiIso g ∧ QuasiIso k ∧ z ≫ Z.d 0 1 = 0 ∧ z ≫ g.f 0 = x ∧ z ≫ k.f 0 = y := by
  obtain ⟨L', i, p, r, hip, hp, hir, ⟨h⟩, -, -⟩ :=
    CochainComplex.exists_isDegreewiseSplitEpi_factorization b
  let e : HomotopyEquiv L L' := ⟨i, r, Homotopy.ofEq hir, h⟩
  have : QuasiIso i := e.quasiIso_hom
  have : QuasiIso r := e.symm.quasiIso_hom
  have : QuasiIso p := (quasiIso_iff_comp_left i p).mp (hip.symm ▸ (inferInstance : QuasiIso b))
  have : Epi p := epi_of_epi_f p fun n => by have := hp n; infer_instance
  let g := pullback.fst a p
  let k := pullback.snd a p
  have hg : QuasiIso g := Stacks.Homology.pullback_fst_quasiIso_of_epi a p
  have hk : QuasiIso k := (quasiIso_iff_comp_right k p).mp (by
    rw [show k ≫ p = g ≫ a from pullback.condition.symm]
    exact quasiIso_comp _ _)
  let u := mkHomFromSingle x (by rintro _ rfl; exact hx)
  let v := mkHomFromSingle y (by rintro _ rfl; exact hy)
  have eq : u ≫ a = (v ≫ i) ≫ p := by
    rw [Category.assoc, hip]
    apply from_single_hom_ext
    simp only [comp_f, u, v, mkHomFromSingle_f, Category.assoc, he]
  let w := pullback.lift u (v ≫ i) eq
  let j := (singleObjXSelf (.up ℤ) 0 M).inv
  refine ⟨_, j ≫ w.f 0, g, k ≫ r, hg, quasiIso_comp _ _, ?_, ?_, ?_⟩
  · erw [Category.assoc, w.comm, single_obj_d, zero_comp, comp_zero]
  · have hw : w ≫ g = u := pullback.lift_fst _ _ _
    rw [Category.assoc, ← comp_f, hw, show u.f 0 = _ from mkHomFromSingle_f _ _]
    exact Iso.inv_hom_id_assoc _ _
  · have hw : w ≫ k = v ≫ i := pullback.lift_snd _ _ _
    rw [Category.assoc, ← comp_f, ← Category.assoc, hw, Category.assoc v, hir,
      Category.comp_id, show v.f 0 = _ from mkHomFromSingle_f _ _]
    exact Iso.inv_hom_id_assoc _ _

/-- The two edge maps coincide on a common constant, also after extension by zero. -/
private theorem lift_edges {K L T : CochainComplex V ℕ} (a : K ⟶ T) (b : L ⟶ T)
    [QuasiIso a] [QuasiIso b] {M : V} (x : M ⟶ K.X 0) (y : M ⟶ L.X 0)
    (hx : x ≫ K.d 0 1 = 0) (hy : y ≫ L.d 0 1 = 0)
    (he : x ≫ a.f 0 = y ≫ b.f 0) :
    ∃ (Z : CochainComplex V ℤ) (z : M ⟶ Z.X 0) (g : Z ⟶ K.extend emb) (k : Z ⟶ L.extend emb),
      QuasiIso g ∧ QuasiIso k ∧ z ≫ Z.d 0 1 = 0 ∧
      z ≫ g.f 0 = x ≫ (K.extendXIso emb (i := 0) rfl).inv ∧
      z ≫ k.f 0 = y ≫ (L.extendXIso emb (i := 0) rfl).inv := by
  have := (quasiIso_extendMap_iff a emb).mpr inferInstance
  have := (quasiIso_extendMap_iff b emb).mpr inferInstance
  apply alternating_roof (extendMap a emb) (extendMap b emb)
  · erw [extend_d_eq K emb (i := 0) (j := 1) rfl rfl, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hx, zero_comp]
  · erw [extend_d_eq L emb (i := 0) (j := 1) rfl rfl, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hy, zero_comp]
  · erw [extendMap_f a emb (i := 0) rfl, extendMap_f b emb (i := 0) rfl, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, ← Category.assoc, he]

/-- The pullback to the charts of the underlying presheaf of base modules. -/
private def chartEval :
    _root_.SheafOfModules.{u} (deRhamBaseRing f) ⥤ DiagonalChart f ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  baseModulePresheaf f ⋙ (Functor.whiskeringLeft _ _ _).obj (chartOpen f)

private instance chartEval_additive : (chartEval f).Additive := ⟨by intros; rfl⟩

private def chartForms : CochainComplex (DiagonalChart f ⥤ ModuleCat.{u} (A ⧸ G.I)) ℕ :=
  ((chartEval f).mapHomologicalComplex _).obj (relativeDeRhamComplex f)

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
open Stacks.Cohomology.ModuleComparison in
/-- Quasi-coherent forms have no higher cohomology on the affine opens.
Changing the ring acting on the sheaves does not change this vanishing. -/
private theorem chart_resolution_quasi :
    QuasiIso (((chartEval f).mapHomologicalComplex _).map
      (deRham_resolution_exists f).choose_spec.2.choose) := by
  let O := deRhamBaseRing f
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
  let J := (deRham_resolution_exists f).choose
  let t : relativeDeRhamComplex f ⟶ J := (deRham_resolution_exists f).choose_spec.2.choose
  have ht : QuasiIso t := (deRham_resolution_exists f).choose_spec.2.choose_spec
  let : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
  apply (quasiIso_iff_evaluation _).mpr
  intro C
  let T := _root_.SheafOfModules.evaluation.{u} O (op C.U)
  let : T.Additive := ⟨by intros; rfl⟩
  have ha (p : ℕ) : T.rightAcyclic ((relativeDeRhamComplex f).X p) := by
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
    intro n hn
    let F := f.relativeDifferentialForms (p : ℤ)
    have : F.IsQuasicoherent := f.isQuasicoherent_relativeDifferentialForms p
    apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O C.U n _).mpr
    exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen X F C.U C.affine n hn).of_iso
      (hgroupRestrictScalarsIso ψ C.U n F)
  have hq : QuasiIso ((T.mapHomologicalComplex _).map t) := by
    refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    exact @Stacks.AcyclicQuasiIso.isIso_homologyMap_map _ _ _ _ _ _ _ _ _ T _ _ _ _ t ht ha
      (fun p => Stacks.Cohomology.Leray.rightAcyclic_of_injective T _
        ((deRham_resolution_exists f).choose_spec.1 p)) n
  apply (quasiIso_map_iff_of_preservesHomology _ (forget₂ (ModuleCat _) Ab)).mp
  exact quasiIso_map_of_preservesHomology ((T.mapHomologicalComplex _).map t)
    (forget₂ (ModuleCat _) Ab)

private def spanMap {M : ModuleCat.{u} R} (x : M) : ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

private theorem spanMap_one {M : ModuleCat.{u} R} (x : M) : spanMap x (1 : R) = x :=
  one_smul R x

private def formsOne :
    (Functor.const _).obj (ModuleCat.of _ (A ⧸ G.I)) ⟶ (chartForms f).X 0 where
  app C := spanMap (M := ((chartForms f).X 0).obj C)
    ((deRhamAlgebras f).exterior.one.eval (op C.U))
  naturality {C D} g := by
    erw [Functor.const_obj_map, Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    erw [ModuleCat.comp_apply, spanMap_one, spanMap_one]
    exact ((deRhamAlgebras f).exterior.one.property ((chartOpen f).map g)).symm

private theorem formsOne_apply (C : DiagonalChart f) :
    (formsOne f).app C (1 : A ⧸ G.I) = (deRhamAlgebras f).exterior.one.eval (op C.U) :=
  spanMap_one (M := ((chartForms f).X 0).obj C) _

private theorem inv_extend_zero {D : Type*} [Category* D] [Abelian D] (F : D ⥤ V) [F.Additive]
    (J : CochainComplex D ℕ) :
    (((F.mapHomologicalComplex upN).obj J).extendXIso emb (i := 0) (i' := 0) rfl).inv ≫
      (F.mapExtendIso J emb).inv.f 0 = F.map (J.extendXIso emb (i := 0) (i' := 0) rfl).inv := by
  apply (cancel_mono (F.map (J.extendXIso emb (i := 0) (i' := 0) rfl).hom)).mp
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id, ← F.mapExtendIso_hom_f_comp_extendXIso,
    Category.assoc, ← Category.assoc ((F.mapExtendIso J emb).inv.f _), ← comp_f,
    Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id]
  rfl

private theorem chart_resolution :
    ∃ w : (chartForms f).extend emb ⟶ formsOnCharts f, QuasiIso w ∧
      formsOne f ≫ ((chartForms f).extendXIso emb (i := 0) rfl).inv ≫ w.f 0 =
        Functor.whiskerLeft (chartOpen f) (formsFamily f) := by
  let J := (deRham_resolution_exists f).choose
  let t : relativeDeRhamComplex f ⟶ J := (deRham_resolution_exists f).choose_spec.2.choose
  let F := chartEval f
  let s := (F.mapHomologicalComplex upN).map t
  let e := F.mapExtendIso J emb
  have h : QuasiIso (extendMap s emb) := (quasiIso_extendMap_iff _ _).mpr (chart_resolution_quasi f)
  refine ⟨extendMap s emb ≫ e.inv, quasiIso_comp (extendMap s emb) e.inv (hφ := h), ?_⟩
  erw [comp_f, extendMap_f s emb (i := 0) rfl, Category.assoc _ _ (e.inv.f 0), Iso.inv_hom_id_assoc]
  erw [Category.assoc, inv_extend_zero, Functor.mapHomologicalComplex_map_f, ← F.map_comp]
  apply NatTrans.ext
  funext C
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let a := (baseModulePresheaf f).map (t.f 0 ≫ (J.extendXIso emb (i := 0) (i' := 0) rfl).inv)
  let g := (homOfLE (le_top : C.U ≤ ⊤)).op
  let v := (deRhamUnit_exists f).exists.choose
  let i := (singleObjXSelf (.up ℤ) 0 (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))).inv
  change a.app (op C.U) ((formsOne f).app C (1 : A ⧸ G.I)) =
    ((resolvedForms f).X 0).map g (v.f 0 (i (1 : A ⧸ G.I)))
  have he : v.f 0 (i (1 : A ⧸ G.I)) = a.app (op ⊤) ((deRhamAlgebras f).exterior.one.eval (op ⊤)) :=
    (deRhamUnit_exists f).exists.choose_spec
  rw [formsOne_apply, he]
  exact (congrArg (a.app (op C.U)) ((deRhamAlgebras f).exterior.one.property g).symm).trans
    (ConcreteCategory.congr_hom (a.naturality g) _)

section Shifted

private theorem shifted_face (L : SimplexCategory ⥤ V) {n : ℕ} (i : Fin (n+2)) :
    (decalage ⋙ L).map (δ i) = L.map (δ i.succ) :=
  congrArg L.map (decalage_delta i)

/-- The augmented alternating complex with one distinguished vertex contracts
by merging the first two vertices. No injectivity hypothesis is needed. -/
private theorem shifted_quasi (L : SimplexCategory ⥤ V) :
    let K := (alternatingCofaceMapComplex V).obj (decalage ⋙ L)
    let η := L.map (δ (1 : Fin 2))
    ∃ t : (CochainComplex.single₀ V).obj (L.obj ⦋0⦌) ⟶ K, QuasiIso t ∧ t.f 0 = η := by
  intro K η
  let ε := L.map (σ (0 : Fin 1))
  let M := decalage ⋙ L
  let s (n : ℕ) : M.obj ⦋n+1⦌ ⟶ M.obj ⦋n⦌ := L.map (σ (0 : Fin (n+2)))
  have hη : η ≫ K.d 0 1 = 0 := by
    erw [alternating_zero, comp_sub, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_δ_self (i := (1 : Fin 2)), sub_self]
  refine ⟨_, contraction_quasi K _ ε η s hη ?_ ?_ ?_, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩
  · erw [← L.map_comp, δ_comp_σ_succ (i := (0 : Fin 1)), L.map_id]
  · erw [alternating_zero, sub_comp, shifted_face L (0 : Fin 2), shifted_face L (1 : Fin 2),
       ← L.map_comp, ← L.map_comp, δ_comp_σ_succ,
      δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide),
      L.map_comp, L.map_id, sub_add_cancel]
    rfl
  intro n
  have h₀ : CosimplicialObject.δ M (0 : Fin (n+3)) ≫ s (n+1) = 𝟙 _ := by
    erw [CosimplicialObject.δ, shifted_face L (0 : Fin (n+3)), ← L.map_comp, δ_comp_σ_succ, L.map_id]
    rfl
  have h₁ (i : Fin (n+2)) : CosimplicialObject.δ M i.succ ≫ s (n+1) =
      s n ≫ CosimplicialObject.δ M i := by
    erw [CosimplicialObject.δ, CosimplicialObject.δ, shifted_face L i.succ,
      shifted_face L i, ← L.map_comp, ← L.map_comp,
      δ_comp_σ_of_gt (i := i.succ) (j := 0) (show (0 : Fin (n+2)).castSucc < i.succ from Fin.succ_pos i)]
    rfl
  erw [alternating_d M (n+1), alternating_d M n]
  change AlternatingCofaceMapComplex.objD M (n+1) ≫ s (n+1) +
    s n ≫ AlternatingCofaceMapComplex.objD M n = 𝟙 (M.obj ⦋n+1⦌)
  simp only [AlternatingCofaceMapComplex.objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp]
  erw [Fin.sum_univ_succ fun i : Fin (n+3) =>
    (-1 : ℤ) ^ i.val • (CosimplicialObject.δ M i ≫ s (n+1))]
  simp only [Fin.val_zero, pow_zero, one_zsmul, h₀, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, h₁, Finset.sum_neg_distrib]
  abel

/-- A differential in the first slot need only commute with cofaces
inserting a vertex after that slot. The first coface inserts a constant. -/
private structure SlotDifferential (L : ℕ → SimplexCategory ⥤ V) where
  d (p n : ℕ) : (L p).obj ⦋n⦌ ⟶ (L (p+1)).obj ⦋n⦌
  sq (p n : ℕ) : d p n ≫ d (p+1) n = 0
  comm (p n : ℕ) (i : Fin (n+1)) :
    (L p).map (δ i.succ) ≫ d p (n+1) = d p n ≫ (L (p+1)).map (δ i.succ)
  constant (n : ℕ) : (L 0).map (δ (0 : Fin (n+2))) ≫ d 0 (n+1) = 0

namespace SlotDifferential

variable {L : ℕ → SimplexCategory ⥤ V}

private def forms (D : SlotDifferential L) (n : ℕ) : CochainComplex V ℕ :=
  CochainComplex.of (fun p => (L p).obj ⦋n⦌) (fun p => D.d p n) (fun p => D.sq p n)

private def row (p : ℕ) : CochainComplex V ℕ :=
  (alternatingCofaceMapComplex V).obj (decalage ⋙ L p)

private theorem commute_alternating (P Q : SimplexCategory ⥤ V) (n : ℕ)
    (a : P.obj ⦋n⦌ ⟶ Q.obj ⦋n⦌) (b : P.obj ⦋n+1⦌ ⟶ Q.obj ⦋n+1⦌)
    (h : ∀ i : Fin (n+2), P.map (δ i) ≫ b = a ≫ Q.map (δ i)) :
    ((alternatingCofaceMapComplex V).obj P).d n (n+1) ≫ b =
      a ≫ ((alternatingCofaceMapComplex V).obj Q).d n (n+1) := by
  erw [alternating_d, alternating_d]
  change AlternatingCofaceMapComplex.objD P n ≫ b = a ≫ AlternatingCofaceMapComplex.objD Q n
  simp only [AlternatingCofaceMapComplex.objD, sum_comp, comp_sum, zsmul_comp, comp_zsmul,
    CosimplicialObject.δ, h]

private def step (D : SlotDifferential L) (p : ℕ) : row (L := L) p ⟶ row (L := L) (p+1) :=
  CochainComplex.ofHom (fun n => D.d p (n+1)) fun n => by
    apply commute_alternating (decalage ⋙ L p) (decalage ⋙ L (p+1)) n
    intro i
    erw [shifted_face (L p) i, shifted_face (L (p+1)) i]
    exact D.comm p (n+1) i

private def bicomplex (D : SlotDifferential L) : HomologicalComplex₂ V upN upN :=
  CochainComplex.of (row (L := L)) D.step fun p => by
    ext n : 1
    exact D.sq p (n+1)

private theorem bicomplex_d (D : SlotDifferential L) (p : ℕ) :
    D.bicomplex.d p (p+1) = D.step p := CochainComplex.of_d _ _ _

private def unit (D : SlotDifferential L) (n : ℕ) : (CochainComplex.single₀ V).obj ((L 0).obj ⦋n⦌) ⟶ D.bicomplex.flip.X n :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(L 0).map (δ (0 : Fin (n+2))), by
    erw [flip_X_d, D.bicomplex_d 0]
    exact D.constant n⟩

private theorem forms_d (D : SlotDifferential L) (n p : ℕ) :
    (D.forms n).d p (p+1) = D.d p n :=
  CochainComplex.of_d (fun k => (L k).obj ⦋n⦌) (fun k => D.d k n) p

private theorem unit_zero (D : SlotDifferential L) (n : ℕ) :
    (D.unit n).f 0 = (L 0).map (δ (0 : Fin (n+2))) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable [HasCountableCoproducts V]

private theorem forms_edge (D : SlotDifferential L) :
    ∃ a : D.forms 0 ⟶ D.bicomplex.total upN, QuasiIso a ∧
      a.f 0 = (L 0).map (δ (1 : Fin 2)) ≫ D.bicomplex.ιTotal upN 0 0 0 rfl := by
  choose l hl he using fun p => shifted_quasi (L p)
  have hc (p q : ℕ) : (l p).f 0 ≫ (D.bicomplex.d p q).f 0 = (D.forms 0).d p q ≫ (l q).f 0 := by
    by_cases h : (upN).Rel p q
    · change p+1 = q at h
      subst q
      erw [he, he, D.bicomplex_d, D.forms_d]
      exact D.comm p 0 0
    · erw [D.bicomplex.shape p q h, (D.forms 0).shape p q h, zero_f, comp_zero, zero_comp]
      rfl
  obtain ⟨a, ha, ha₀⟩ := edge_map (D.forms 0) D.bicomplex (edgeFamily l hc) hl
  exact ⟨a, ha, ha₀.trans (congrArg (· ≫ _) (he 0))⟩

private theorem coface_edge (D : SlotDifferential L) (hq : ∀ n, QuasiIso (D.unit n)) :
    let G := (alternatingCofaceMapComplex V).obj (L 0)
    ∃ b : G ⟶ D.bicomplex.total upN, QuasiIso b ∧
      b.f 0 = (L 0).map (δ (0 : Fin 2)) ≫ D.bicomplex.ιTotal upN 0 0 0 rfl := by
  intro G
  let B := D.bicomplex
  have h (p q : ℕ) : (D.unit p).f 0 ≫ (B.flip.d p q).f 0 = G.d p q ≫ (D.unit q).f 0 := by
    by_cases hp : (upN).Rel p q
    · change p+1 = q at hp
      subst q
      erw [D.unit_zero, D.unit_zero]
      symm
      apply commute_alternating (L 0) (decalage ⋙ L 0) p
      intro i
      erw [shifted_face (L 0) i, ← (L 0).map_comp, ← (L 0).map_comp, δ_comp_δ (Fin.zero_le i)]
      rfl
    · erw [B.flip.shape p q hp, G.shape p q hp, zero_f, comp_zero, zero_comp]
      rfl
  let k (q : ℕ) : G.X q ⟶ (B.X 0).X q := (D.unit q).f 0
  have hv (q : ℕ) : k q ≫ (B.d 0 1).f q = 0 := by
    have e := (D.unit q).comm 0 1
    erw [single_obj_d, zero_comp] at e
    exact e
  let t : G ⟶ B.total upN :=
    CochainComplex.ofHom (fun q => k q ≫ B.ιTotal upN 0 q q (Nat.zero_add _)) (fun q => by
      symm
      have hs : ComplexShape.ε₂ upN upN upN (0, q) = 1 := pow_zero (-1 : ℤˣ)
      rw [Category.assoc, edge_d B 0 q q (Nat.zero_add _) (by omega) (Nat.zero_add _),
        hs, one_smul, comp_add, ← Category.assoc (k q), hv, zero_comp, zero_add,
        ← Category.assoc (k q)]
      exact (congrArg (· ≫ _) (h q (q+1))).trans (Category.assoc _ _ _))
  exact ⟨t, AffineCris.quasiIso_of_columnEdge G (edgeFamily (B := B.flip) D.unit h) hq t
    (fun _ => rfl), congrArg (· ≫ _) (D.unit_zero 0)⟩

private theorem comparison (D : SlotDifferential L) (hq : ∀ n, QuasiIso (D.unit n))
    {M : V} (u : M ⟶ (L 0).obj ⦋0⦌)
    (hu : u ≫ (L 0).map (δ (0 : Fin 2)) = u ≫ (L 0).map (δ (1 : Fin 2))) :
    let Y := (alternatingCofaceMapComplex V).obj (L 0)
    ∃ (Z : CochainComplex V ℤ) (z : M ⟶ Z.X 0) (g : Z ⟶ (D.forms 0).extend emb) (k : Z ⟶ Y.extend emb),
      QuasiIso g ∧ QuasiIso k ∧ z ≫ Z.d 0 1 = 0 ∧
      z ≫ g.f 0 = u ≫ ((D.forms 0).extendXIso emb (i := 0) rfl).inv ∧
      z ≫ k.f 0 = u ≫ (Y.extendXIso emb (i := 0) rfl).inv := by
  intro Y
  obtain ⟨a, ha, ha₀⟩ := D.forms_edge
  obtain ⟨b, hb, hb₀⟩ := D.coface_edge hq
  apply lift_edges a b
  · have hm : Mono ((L 1).map (δ (1 : Fin 2))) :=
      mono_of_mono_fac (f := (L 1).map (σ (0 : Fin 1))) (h := 𝟙 _) (by
        erw [← Functor.map_comp, δ_comp_σ_succ (i := (0 : Fin 1)), (L 1).map_id])
    erw [D.forms_d 0 0]
    apply (cancel_mono ((L 1).map (δ (1 : Fin 2)))).mp
    erw [Category.assoc, ← D.comm 0 0 0, ← Category.assoc, ← hu, Category.assoc, D.constant,
      comp_zero, zero_comp]
  · erw [alternating_zero, comp_sub, hu, sub_self]
  · erw [ha₀, hb₀, ← Category.assoc, ← Category.assoc, hu]
    rfl

end SlotDifferential
end Shifted

section SlotKoszul
open scoped TensorProduct
open exteriorPower

variable {B : Type u} [CommRing B] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] {ι κ : Type u} [Fintype ι] [Fintype κ]

local notation "Ω" i:arg p:arg => (⋀[B]^(p) (i →₀ B))

private def slotD (D : ι → M →ₗ[B] M) (p : ℕ) :
    M ⊗[B] Ω ι p →ₗ[B] M ⊗[B] Ω ι (p+1) :=
  ∑ i, TensorProduct.map (D i) (wedgeLeft (Finsupp.single i (1 : B)) p)

private theorem slotD_apply (D : ι → M →ₗ[B] M) (p : ℕ) (x : M) (w : Ω ι p) :
    slotD D p (x ⊗ₜ w) =
      ∑ i, D i x ⊗ₜ[B] wedgeLeft (Finsupp.single i (1 : B)) p w := by
  simp only [slotD, LinearMap.sum_apply, TensorProduct.map_tmul]

private theorem slotD_sq (D : ι → M →ₗ[B] M)
    (h : ∀ i j x, D i (D j x) = D j (D i x)) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD D (p+1) (slotD D p z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  | tmul x w =>
    simp only [slotD_apply, map_sum]
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      dsimp only [Prod.swap]
      rw [h i j, ← TensorProduct.tmul_add]
      suffices hz : wedgeLeft (Finsupp.single j 1) (p+1) (wedgeLeft (Finsupp.single i 1) p w) +
          wedgeLeft (Finsupp.single i 1) (p+1) (wedgeLeft (Finsupp.single j 1) p w) = 0 by
        rw [hz, TensorProduct.tmul_zero]
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero, coe_wedgeLeft, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul]
    · rintro ⟨i,j⟩ hn e
      obtain rfl : j = i := congrArg Prod.fst e
      apply hn
      rw [← LinearMap.comp_apply _ _ w, wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply,
        TensorProduct.tmul_zero]
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap

private theorem wedge_rename (b : ι → κ) (i : ι) (p : ℕ) (w : Ω ι p) :
    exteriorPower.map (p+1) (Finsupp.lmapDomain B B b) (wedgeLeft (Finsupp.single i 1) p w) =
      wedgeLeft (Finsupp.single (b i) 1) p (exteriorPower.map p (Finsupp.lmapDomain B B b) w) := by
  apply Subtype.ext
  rw [coe_map, coe_wedgeLeft, coe_wedgeLeft, coe_map, map_mul,
    ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem slotD_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (p : ℕ) (z : M ⊗[B] Ω ι p) :
    slotD E p (TensorProduct.map g (exteriorPower.map p (Finsupp.lmapDomain B B b)) z) =
      TensorProduct.map g (exteriorPower.map (p+1) (Finsupp.lmapDomain B B b)) (slotD D p z) := by
  induction z using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul x w =>
    simp only [TensorProduct.map_tmul, slotD_apply, h, TensorProduct.sum_tmul, map_sum, wedge_rename]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (b i)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), TensorProduct.zero_tmul]
    · simp

private def slotFirst (D : ι → M →ₗ[B] M) :
    M →ₗ[B] M ⊗[B] Ω ι 1 :=
  (slotD D 0).comp ((TensorProduct.mk B M (Ω ι 0)).flip (ιMulti B 0 Fin.elim0))

private theorem slotFirst_natural (D : ι → M →ₗ[B] M) (E : κ → N →ₗ[B] N)
    (b : ι → κ) (g : M →ₗ[B] N)
    (h : ∀ j x, E j (g x) = ∑ i, if b i = j then g (D i x) else 0) (x : M) :
    slotFirst E (g x) =
      TensorProduct.map g (exteriorPower.map 1 (Finsupp.lmapDomain B B b)) (slotFirst D x) := by
  have hw : (Finsupp.lmapDomain B B b) ∘ (Fin.elim0 : Fin 0 → ι →₀ B) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have ht := slotD_natural D E b g h 0 (x ⊗ₜ[B] ιMulti B 0 Fin.elim0)
  rw [TensorProduct.map_tmul, map_apply_ιMulti, hw] at ht
  exact ht

end SlotKoszul

section SlotCharts
open scoped TensorProduct
open Crystalline DividedPowers
attribute [local instance] dpMorphismRingHomClass
local notation "R₀" => A ⧸ G.I

private def restrictVars {C D : DiagonalChart f} (g : C ⟶ D) (v : C.V) : D.V :=
  ⟨X.presheaf.map (homOfLE (DiagonalChart.Refines.subset (leOfHom g))).op v.val,
    DiagonalChart.Refines.members (leOfHom g) _ v.property⟩

private theorem restrictVars_id (C : DiagonalChart f) : restrictVars f (𝟙 C) = id := by
  funext v
  apply Subtype.ext
  change X.presheaf.map (𝟙 (op C.U)) v.val = v.val
  rw [X.presheaf.map_id]
  rfl

private theorem restrictVars_comp {C D E : DiagonalChart f} (g : C ⟶ D) (h : D ⟶ E) :
    restrictVars f (g ≫ h) = restrictVars f h ∘ restrictVars f g := by
  funext v
  apply Subtype.ext
  let i := (homOfLE (DiagonalChart.Refines.subset (leOfHom g))).op
  let j := (homOfLE (DiagonalChart.Refines.subset (leOfHom h))).op
  change X.presheaf.map (i ≫ j) v.val = _
  rw [Functor.map_comp]
  rfl

private def slotCoeffs (p : ℕ) (D : Pairs ⥤ ModuleCat.{u} R₀) : Pairs ⥤ ModuleCat.{u} R₀ where
  obj i := ModuleCat.of R₀ (D.obj i ⊗[R₀] (⋀[R₀]^p (i.1.V →₀ R₀)))
  map g := ModuleCat.ofHom (TensorProduct.map (D.map g).hom
    (exteriorPower.map p (Finsupp.lmapDomain R₀ R₀ (restrictVars f g.1))))
  map_id i := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_id, restrictVars_id, ModuleCat.hom_id, Finsupp.lmapDomain_id,
      exteriorPower.map_id, TensorProduct.map_id]
    rfl
  map_comp g h := by
    apply ModuleCat.hom_ext
    erw [ModuleCat.hom_ofHom, D.map_comp, restrictVars_comp, ModuleCat.hom_comp,
      Finsupp.lmapDomain_comp, exteriorPower.map_comp, TensorProduct.map_comp]
    rfl

private def chartDeriv (C : DiagonalChart f) (n : ℕ) (i : C.V) :
    C.completedPD n →ₗ[R₀] C.completedPD n :=
  { PDCoordinate.deriv (A := botDPRing R₀) (ι := Fin (n+1) × C.V) (C.pdEnvelope n) (0,i) with
    map_smul' := fun r x => PDCoordinate.deriv_scalar (A := botDPRing R₀)
      (ι := Fin (n+1) × C.V) (C.pdEnvelope n) (0,i) r x }

private theorem chartDeriv_comm (C : DiagonalChart f) (n : ℕ) (i j : C.V) (x : C.completedPD n) :
    chartDeriv f C n i (chartDeriv f C n j x) = chartDeriv f C n j (chartDeriv f C n i x) :=
  PDCoordinate.deriv_comm (A := botDPRing R₀) (ι := Fin (n+1) × C.V)
    (C.pdEnvelope n) (0,i) (0,j) x

variable {C D : DiagonalChart f} {a b : SimplexCategory}

private theorem chart_subst (g : C ⟶ D) (θ : a ⟶ b) :
    let P := C.pdEnvelope a.len
    let Q := D.pdEnvelope b.len
    let φ := DPMorphism.mk' (DiagonalChart.pdMap_exists (leOfHom g) θ).exists.choose_spec.1
    φ.comp P.structureMap = Q.structureMap ∧
      ∀ i : Fin (a.len+1) × C.V,
        φ (P.algebraMap.toRingHom (MvPolynomial.X i)) =
          Q.algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1, restrictVars f g i.2)) := by
  intro P Q φ
  have hk := (DiagonalChart.pdMap_exists (leOfHom g) θ).exists.choose_spec.2
  let v := fun i : Fin (a.len+1) × C.V => (θ.toOrderHom i.1, restrictVars f g i.2)
  constructor
  · apply DPMorphism.ext
    funext x
    have h := RingHom.congr_fun hk (MvPolynomial.C x)
    exact (congrArg φ (RingHom.congr_fun P.algebraMap_comp x).symm).trans
      (h.trans ((congrArg Q.algebraMap.toRingHom (MvPolynomial.rename_C v x)).trans
        (RingHom.congr_fun Q.algebraMap_comp x)))
  · intro i
    exact (RingHom.congr_fun hk (MvPolynomial.X i)).trans
      (congrArg Q.algebraMap.toRingHom (MvPolynomial.rename_X v i))

private theorem chartDeriv_natural (g : C ⟶ D) (θ : a ⟶ b)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (j : D.V) (x : C.completedPD a.len) :
    let t := pdSubstitution f (CategoryTheory.Prod.mkHom g θ)
    chartDeriv f D b.len j (t.hom x) =
      ∑ i, @ite _ (restrictVars f g i = j) (Classical.propDecidable _)
        (t.hom (chartDeriv f C a.len i x)) 0 :=
  PDCoordinate.deriv_first (R := botDPRing R₀) (σ := C.V) (τ := D.V)
    (n := a.len) (m := b.len) (C.pdEnvelope a.len) (D.pdEnvelope b.len)
    (DPMorphism.mk' (DiagonalChart.pdMap_exists (leOfHom g) θ).exists.choose_spec.1)
    θ.toOrderHom (restrictVars f g) (chart_subst f g θ).1 (chart_subst f g θ).2 hθ j x

private theorem chartDeriv_constant (n : ℕ) (C : DiagonalChart f) (j : C.V) (x : C.completedPD n) :
    chartDeriv f C (n+1) j
      (pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))) x) = 0 :=
  let θ := δ (0 : Fin (n+2))
  PDCoordinate.deriv_skip (R := botDPRing R₀) (σ := C.V) (τ := C.V)
    (n := n) (m := n+1) (C.pdEnvelope n) (C.pdEnvelope (n+1))
    (DPMorphism.mk' (DiagonalChart.pdMap_exists (leOfHom (𝟙 C)) θ).exists.choose_spec.1)
    θ.toOrderHom (restrictVars f (𝟙 C)) (chart_subst f (𝟙 C) θ).1 (chart_subst f (𝟙 C) θ).2
    (fun i => Fin.succAbove_ne (0 : Fin (n+2)) i) j x

variable [Smooth f]

private def slotPairs (hc : G.IsICrystalline) (k : ℕ) : Pairs ⥤ ModuleCat.{u} R₀ :=
  Nat.casesOn k (pdDiagram f N hc) (fun p => slotCoeffs f (p+1) (pdDiagram f N hc))

private def chartStep (hc : G.IsICrystalline) (i : Pairs) (p : ℕ) :
    (slotPairs f N hc p).obj i ⟶ (slotPairs f N hc (p+1)).obj i := by
  cases p with
  | zero => exact ModuleCat.ofHom (slotFirst (chartDeriv f i.1 i.2.len))
  | succ p => exact ModuleCat.ofHom (slotD (chartDeriv f i.1 i.2.len) (p+1))

private theorem chartStep_natural (hc : G.IsICrystalline) (g : C ⟶ D) (θ : a ⟶ b)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (p : ℕ) :
    (slotPairs f N hc p).map (CategoryTheory.Prod.mkHom g θ) ≫ chartStep f N hc (D,b) p =
      chartStep f N hc (C,a) p ≫ (slotPairs f N hc (p+1)).map (CategoryTheory.Prod.mkHom g θ) := by
  let t := pdSubstitution f (CategoryTheory.Prod.mkHom g θ)
  have h := chartDeriv_natural f g θ hθ
  cases p with
  | zero => exact ModuleCat.hom_ext (LinearMap.ext
      (slotFirst_natural (chartDeriv f C a.len) (chartDeriv f D b.len) (restrictVars f g) t.hom h))
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_natural (chartDeriv f C a.len) (chartDeriv f D b.len) (restrictVars f g) t.hom h (p+1)))

private theorem chartStep_sq (hc : G.IsICrystalline) (i : Pairs) (p : ℕ) :
    chartStep f N hc i p ≫ chartStep f N hc i (p+1) = 0 := by
  cases p with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact slotD_sq _ (chartDeriv_comm f i.1 i.2.len) 0
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0)
  | succ p => exact ModuleCat.hom_ext (LinearMap.ext
      (slotD_sq _ (chartDeriv_comm f i.1 i.2.len) (p+1)))

private theorem chartStep_constant (hc : G.IsICrystalline) (n : ℕ) (C : DiagonalChart f) :
    let t := CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2)))
    (slotPairs f N hc 0).map t ≫ chartStep f N hc (C,⦋n+1⦌) 0 = 0 := by
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change slotD (chartDeriv f C (n+1)) 0
    (pdSubstitution f t x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 Fin.elim0) = 0
  rw [slotD_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [show chartDeriv f C (n+1) j (pdSubstitution f t x) = 0
    from chartDeriv_constant f n C j x, TensorProduct.zero_tmul]

private def chartSlot (hc : G.IsICrystalline) :
    SlotDifferential (fun p => simplexObject (slotPairs f N hc p)) where
  d p n :=
    { app := fun C => chartStep f N hc (C,⦋n⦌) p
      naturality := fun {_ _} g => chartStep_natural f N hc g (𝟙 ⦋n⦌) (fun _ => Iff.rfl) p }
  sq p n := NatTrans.ext (funext fun C => chartStep_sq f N hc (C,⦋n⦌) p)
  comm p _n i := NatTrans.ext (funext fun C => chartStep_natural f N hc (𝟙 C) (δ i.succ)
    (fun _ => Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)) p)
  constant n := NatTrans.ext (funext fun C => chartStep_constant f N hc n C)

end SlotCharts

section ChartEvaluation
open scoped TensorProduct Pointwise
open Crystalline

local notation "R₀" => A ⧸ G.I
local notation "Pol" C:arg => MvPolynomial (Fin (0+1) × DiagonalChart.V C) R₀

/-- A polynomial representative in the first nontrivial factorial quotient. -/
private def chartRep (C : DiagonalChart f) (x : C.completedPD 0) (z : Pol C) : Prop :=
  let P := C.pdEnvelope 0
  let F := pdSystem P.object.dividedPowers
  (show F.limit from x).val 1 = Ideal.Quotient.mk _ (P.algebraMap.toRingHom z)

private theorem residue_polynomial {R : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {r : R →+* B} {J : Ideal B} {hJ : R.ideal.map r ≤ J} (P : DividedPowerEnvelope R r J hJ)
    (x : (pdSystem P.object.dividedPowers).limit) :
    ∃ z, x.val 1 = Ideal.Quotient.mk _ (P.algebraMap.toRingHom z) := by
  let F := pdSystem P.object.dividedPowers
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  obtain ⟨-, π, hπ, -, -, hker, -⟩ := dividedPowerEnvelope_factorization _ _ _ _ P
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π y)
  refine ⟨z, hy.symm.trans (Ideal.Quotient.eq.mpr ?_)⟩
  have h : F.level 1 = P.object.ideal := by
    change (Nat.factorial 1 : P.object) • P.object.dividedPowers.pdFiltration 1 = _
    rw [P.object.dividedPowers.pdFiltration_one, Nat.factorial_one, Nat.cast_one, one_smul]
  rw [h.trans hker.symm, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hz.symm.trans (RingHom.congr_fun hπ z).symm

private theorem chartRep_exists (C : DiagonalChart f) (x : C.completedPD 0) :
    ∃ z, chartRep f C x z := residue_polynomial (C.pdEnvelope 0) x

private def chartPolyEval (C : DiagonalChart f) : Pol C →+* Γ(X, C.U) :=
  MvPolynomial.eval₂Hom (openScalars f C.U) (fun i => i.2.val)

private def chartRename {C D : DiagonalChart f} (g : C ⟶ D) : Pol C →ₐ[R₀] Pol D :=
  MvPolynomial.rename (fun i => (i.1, restrictVars f g i.2))

private theorem chartRep_map {C D : DiagonalChart f} (g : C ⟶ D) {x : C.completedPD 0}
    {z : Pol C} (h : chartRep f C x z) :
    chartRep f D (pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) (chartRename f g z) := by
  let P := C.pdEnvelope 0
  let Q := D.pdEnvelope 0
  let F := pdSystem P.object.dividedPowers
  let H := pdSystem Q.object.dividedPowers
  have hk := (DiagonalChart.pdMap_exists (leOfHom g) (𝟙 ⦋0⦌)).exists.choose_spec
  change Ideal.quotientMap (H.level 1) _ (pd_le hk.1 1) ((show F.limit from x).val 1) =
    Ideal.Quotient.mk _ (Q.algebraMap.toRingHom _)
  unfold chartRep at h
  rw [h, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hk.2 z)

private theorem chartPolyEval_map {C D : DiagonalChart f} (g : C ⟶ D) (z : Pol C) :
    chartPolyEval f D (chartRename f g z) = X.presheaf.map ((chartOpen f).map g) (chartPolyEval f C z) := by
  let r : Γ(X,C.U) →+* Γ(X,D.U) := (X.presheaf.map ((chartOpen f).map g)).hom
  suffices h : (chartPolyEval f D).comp (chartRename f g).toRingHom = r.comp (chartPolyEval f C) from
    RingHom.congr_fun h z
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [chartPolyEval, chartRename, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    change _ = ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE (DiagonalChart.Refines.subset (leOfHom g))).op) x
    rw [← X.presheaf.map_comp]
    rfl
  · intro i
    simp only [chartPolyEval, chartRename, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
    rfl

private theorem word_linear_ext {B M T ι : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup T] [Module B T] (p : ℕ)
    (a b : M ⊗[B] (⋀[B]^p (ι →₀ B)) →ₗ[B] T)
    (h : ∀ (x : M) (v : Fin p → ι),
      a (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1)) =
      b (x ⊗ₜ[B] exteriorPower.ιMulti B p (fun i => Finsupp.single (v i) 1))) : a = b := by
  have hs : Submodule.span B (Set.range fun i : ι => Finsupp.single i (1 : B)) = ⊤ := by
    rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
  apply TensorProduct.ext'
  intro x y
  let t := TensorProduct.mk B M (⋀[B]^p (ι →₀ B)) x
  suffices a.comp t = b.comp t from LinearMap.congr_fun this y
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span_of_span B p _ hs)]
  rintro ⟨_, w, hw, rfl⟩
  choose v hv using fun i => hw (Set.mem_range_self (f := w) i)
  change a (x ⊗ₜ[B] exteriorPower.ιMulti B p w) = b (x ⊗ₜ[B] exteriorPower.ιMulti B p w)
  rw [← funext hv]
  exact h x v

variable [Smooth f]

private def chartWord (hc : G.IsICrystalline) (C : DiagonalChart f) (x : C.completedPD 0)
    (p : ℕ) (v : Fin p → C.V) : (((chartSlot f N hc).forms 0).X p).obj C := by
  cases p with
  | zero => exact x
  | succ p => exact x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))

private theorem chartWord_ext (hc : G.IsICrystalline) (C : DiagonalChart f) (p : ℕ)
    {T : ModuleCat.{u} R₀} (a b : (((chartSlot f N hc).forms 0).X p).obj C ⟶ T)
    (h : ∀ x v, a (chartWord f N hc C x p v) = b (chartWord f N hc C x p v)) : a = b := by
  apply ModuleCat.hom_ext
  cases p with
  | zero => exact LinearMap.ext fun x => h x Fin.elim0
  | succ p =>
    exact word_linear_ext (B := R₀) (M := C.completedPD 0) (ι := C.V) (T := T)
      (p+1) a.hom b.hom h

private theorem chartWord_map (hc : G.IsICrystalline) {C D : DiagonalChart f} (g : C ⟶ D)
    (x : C.completedPD 0) (p : ℕ) (v : Fin p → C.V) :
    (((chartSlot f N hc).forms 0).X p).map g (chartWord f N hc C x p v) =
      chartWord f N hc D (pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x) p
        (restrictVars f g ∘ v) := by
  cases p with
  | zero => rfl
  | succ p =>
    let t := pdSubstitution f (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌))
    change TensorProduct.map t.hom (exteriorPower.map (p+1) (Finsupp.lmapDomain R₀ R₀ (restrictVars f g)))
      (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ (p+1) (fun i => Finsupp.single (v i) (1 : R₀))) = _
    rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
    have hw : (Finsupp.lmapDomain R₀ R₀ (restrictVars f g)) ∘
        (fun i => Finsupp.single (v i) (1 : R₀)) =
        (fun i => Finsupp.single (restrictVars f g (v i)) (1 : R₀)) := by
      funext i
      rw [Function.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hw]
    rfl

private def ordinaryWord (C : DiagonalChart f) (z : Pol C) (p : ℕ) (v : Fin p → C.V) :
    ((chartForms f).X p).obj C :=
  let B := deRhamAlgebras f
  chartPolyEval f C z • (B.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op C.U) p
    fun i => AlgebraicGeometry.SheafOfModules.exactOne B (op C.U) (v i).val)

private theorem ordinaryWord_map {C D : DiagonalChart f} (g : C ⟶ D) (z : Pol C) (p : ℕ)
    (v : Fin p → C.V) :
    ((chartForms f).X p).map g (ordinaryWord f C z p v) =
      ordinaryWord f D (chartRename f g z) p (restrictVars f g ∘ v) := by
  let B := deRhamAlgebras f
  let i := (chartOpen f).map g
  unfold ordinaryWord
  rw [chartPolyEval_map]
  refine ((B.exteriorPower p).val.map_smul i _ _).trans ?_
  refine congrArg (fun y => _ • y) ((B.exterior.toPresheafGradedAlgebra
    |>.homogeneousProdLeft_naturality i p _).trans ?_)
  congr 1
  funext j
  exact AlgebraicGeometry.SheafOfModules.exactOne_map B i (v j).val

section
open Stacks.AlgebraicGeometry.AffineOpenDeRham
local notation "S₀" => Spec (CommRingCat.of R₀)
private theorem chart_le (C : DiagonalChart f) : C.U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
local notation "Ω₁" C:arg => (CommRingCat.KaehlerDifferential (f.appLE ⊤ (DiagonalChart.U C) (chart_le f C)))
local notation "d₀" C:arg => CommRingCat.KaehlerDifferential.d (f := f.appLE ⊤ (DiagonalChart.U C) (chart_le f C))

private theorem chart_residue (C : DiagonalChart f) :
    letI := (openScalars f C.U).toAlgebra
    ∃ ε : C.completedPD 0 →ₐ[R₀] Γ(X,C.U),
      (∀ x z, chartRep f C x z → ε x = chartPolyEval f C z) ∧
      (∀ x, (d₀ C) (ε x) = ∑ i : C.V, ε (chartDeriv f C 0 i x) • (d₀ C) i.val) ∧
      RingHom.ker ε = completedPDIdeal (C.pdEnvelope 0).object.dividedPowers ∧
      ∃ s : Γ(X,C.U) →ₐ[R₀] C.completedPD 0, ∀ b, ε (s b) = b := by
  let := (openScalars f C.U).toAlgebra
  let := (f.appLE ⊤ C.U (chart_le f C)).hom.toAlgebra
  let π : Pol C →ₐ[R₀] Γ(X,C.U) := MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨z,hz⟩ := C.generates b
    exact ⟨MvPolynomial.rename (fun v : C.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  let d := KaehlerDifferential.D Γ(S₀,⊤) Γ(X,C.U)
  have hr (r : R₀) : d (algebraMap R₀ Γ(X,C.U) r) = 0 :=
    d.map_algebraMap ((Scheme.ΓSpecIso (CommRingCat.of R₀)).inv r)
  obtain ⟨ε,ha,he,hk,hd⟩ := PDCoordinate.residue π (C.pdEnvelope 0) hπ (Ω₁ C)
    d.toLinearMap.toAddMonoidHom d.leibniz hr
  let t : C.completedPD 0 →ₐ[R₀] Γ(X,C.U) := { ε with commutes' := ha }
  refine ⟨t,he,?_,hk,?_⟩
  · intro x
    refine (hd x).trans ?_
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (default : Fin (0+1)) = 0 from Subsingleton.elim _ _, MvPolynomial.aeval_X]
    rfl
  · have : Algebra.Smooth R₀ Γ(X,C.U) :=
      show (openScalars f C.U).Smooth from
        (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
          (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
    obtain ⟨s,hs,hs'⟩ := PDCoordinate.smooth_section π (C.pdEnvelope 0) hπ
    refine ⟨{ s with commutes' := hs }, fun b => ?_⟩
    obtain ⟨z,rfl⟩ := hπ b
    exact he _ z (hs' z)

private theorem chart_scalar (C : DiagonalChart f) (p : ℕ)
    (r : R₀) (x : ((chartForms f).X p).obj C) :
    r • x = openScalars f C.U r •
      (show Γ(Scheme.Hom.relativeDifferentialForms f (p : ℤ), C.U) from x) := by
  let S := S₀
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let i := (homOfLE (le_top : C.U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of R₀)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap f).hom
  have h : t ≫ a.app (op ⊤) = f.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf X.sheaf (inverseImageStructureMap f)).symm.trans
        ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply ⟨f.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op C.U) =
      q ≫ f.appTop ≫ X.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact congrArg (fun b : Γ(X,C.U) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms f (p : ℤ), C.U) from x))
    (ConcreteCategory.congr_hom h' r)

private def chartToForms (C : DiagonalChart f) (p : ℕ) :
    (⋀[Γ(X,C.U)]^p (Ω₁ C)) →+ ((chartForms f).X p).obj C :=
  (formsSectionsIso f C.affine (isAffineOpen_top _) (chart_le f C) p).inv.hom.toAddMonoidHom

private def chartOrdinary (C : DiagonalChart f) (b : Γ(X,C.U)) (p : ℕ) (v : Fin p → C.V) :
    ((chartForms f).X p).obj C :=
  chartToForms f C p (b • exteriorPower.ιMulti Γ(X,C.U) p ((fun i : C.V => (d₀ C) i.val) ∘ v))

private theorem chartOrdinary_eq (C : DiagonalChart f) (z : Pol C) (p : ℕ) (v : Fin p → C.V) :
    chartOrdinary f C (chartPolyEval f C z) p v = ordinaryWord f C z p v := by
  let a := formsSectionsIso f C.affine (isAffineOpen_top _) (chart_le f C) p
  have he := formsSectionsIso_inv_ιMulti_d f C.affine (isAffineOpen_top _) (chart_le f C) p
    (fun k => (v k).val)
  exact (map_smul a.inv.hom (chartPolyEval f C z) _).trans (congrArg (fun w =>
    chartPolyEval f C z • w) he)

private theorem chart_eval_linear (hc : G.IsICrystalline) (C : DiagonalChart f)
    (p : ℕ) :
    letI := (openScalars f C.U).toAlgebra
    ∀ t : C.completedPD 0 →ₗ[R₀] Γ(X,C.U),
    ∃ u : (((chartSlot f N hc).forms 0).X p).obj C ⟶ ((chartForms f).X p).obj C,
      ∀ x v, u (chartWord f N hc C x p v) = chartOrdinary f C (t x) p v := by
  let := (openScalars f C.U).toAlgebra
  let a := formsSectionsIso f C.affine (isAffineOpen_top _) (chart_le f C) p
  intro t
  let b := chartToForms f C p
  have hb (r : R₀) (w) : b (algebraMap R₀ Γ(X,C.U) r • w) = r • b w := by
    rw [chart_scalar]
    exact map_smul a.inv.hom _ _
  obtain ⟨u,hu⟩ := SlotKoszul.substitution t (fun i : C.V => (d₀ C) i.val) p b hb
  cases p with
  | zero =>
    refine ⟨ModuleCat.ofHom (Y := ((chartForms f).X 0).obj C) (u.comp ((TensorProduct.mk R₀ (C.completedPD 0)
      (⋀[R₀]^0 (C.V →₀ R₀))).flip (exteriorPower.ιMulti R₀ 0 Fin.elim0))), fun x v => ?_⟩
    have he : Fin.elim0 = (fun k => Finsupp.single (v k) (1 : R₀)) := funext fun k => k.elim0
    exact (congrArg (fun w => u (x ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 w)) he).trans (hu x v)
  | succ p => exact ⟨ModuleCat.ofHom (Y := ((chartForms f).X (p+1)).obj C) u, hu⟩

private theorem chart_word_step (hc : G.IsICrystalline) (C : DiagonalChart f)
    (p : ℕ) (x : C.completedPD 0) (v : Fin p → C.V) :
    (((chartSlot f N hc).forms 0).d p (p+1)).app C (chartWord f N hc C x p v) =
      ∑ i : C.V, chartWord f N hc C (chartDeriv f C 0 i x) (p+1) (Fin.cons i v) := by
  rw [SlotDifferential.forms_d]
  have he (i : C.V) : Fin.cons (Finsupp.single i (1 : R₀))
      (fun k => Finsupp.single (v k) (1 : R₀)) =
      fun k => Finsupp.single (Fin.cons (α := fun _ => ↥C.V) i v k) (1 : R₀) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  have h := slotD_apply (chartDeriv f C 0) p x
    (exteriorPower.ιMulti R₀ p (fun k => Finsupp.single (v k) (1 : R₀)))
  simp only [exteriorPower.wedgeLeft_ιMulti, he] at h
  cases p with
  | zero =>
    have hz : (fun k => Finsupp.single (v k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    rw [hz] at h
    exact h
  | succ p => exact h

private theorem chart_ordinary_step (C : DiagonalChart f) (p : ℕ)
    (b : Γ(X,C.U)) (v : Fin p → C.V) (c : C.V → Γ(X,C.U))
    (h : (d₀ C) b = ∑ i, c i • (d₀ C) i.val) :
    ((chartForms f).d p (p+1)).app C (chartOrdinary f C b p v) =
      ∑ i, chartOrdinary f C (c i) (p+1) (Fin.cons i v) := by
  let t : Fin (p+1) → Γ(X,C.U) := Fin.cons b (fun k => (v k).val)
  have he := deRhamComplex_d_formsSectionsIso f C.affine (isAffineOpen_top _) (chart_le f C) p t
  simp only [t, Fin.cons_zero, Fin.cons_succ] at he
  have hu : ((chartForms f).d p (p+1)).app C (chartOrdinary f C b p v) =
      chartToForms f C (p+1) (exteriorPower.ιMulti Γ(X,C.U) (p+1) (fun k => (d₀ C) (t k))) := by
    exact he
  refine hu.trans ?_
  unfold t
  have he' : (fun k => (d₀ C) (Fin.cons (α := fun _ => ↥Γ(X,C.U)) b (fun j => (v j).val) k)) =
      Fin.cons ((d₀ C) b) (fun k => (d₀ C) (v k).val) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  rw [he', h, SlotKoszul.differential_word (fun i : C.V => (d₀ C) i.val) c, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Fin.cons ((d₀ C) i.val) (fun k => (d₀ C) (v k).val) =
      (fun k => (d₀ C) (Fin.cons (α := fun _ => ↥C.V) i v k).val) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hi]
  rfl

private theorem evaluation_exists (hc : G.IsICrystalline) (C : DiagonalChart f) :
    letI := (openScalars f C.U).toAlgebra
    let F := ((evaluation (DiagonalChart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex upN
    ∀ t : C.completedPD 0 →ₐ[R₀] Γ(X,C.U),
    (∀ x, (d₀ C) (t x) = ∑ i : C.V, t (chartDeriv f C 0 i x) • (d₀ C) i.val) →
    ∃ a : F.obj ((chartSlot f N hc).forms 0) ⟶ F.obj (chartForms f),
      ∀ p x v, a.f p (chartWord f N hc C x p v) = chartOrdinary f C (t x) p v := by
  let := (openScalars f C.U).toAlgebra
  intro F t ht
  choose u hu using fun p => chart_eval_linear f N hc C p t.toLinearMap
  refine ⟨{ f := u, comm' := ?_ }, hu⟩
  intro p q hpq
  obtain rfl : p+1 = q := hpq
  apply chartWord_ext f N hc C p
  intro x v
  symm
  change u (p+1) ((((chartSlot f N hc).forms 0).d p (p+1)).app C
    (chartWord f N hc C x p v)) = ((chartForms f).d p (p+1)).app C (u p (chartWord f N hc C x p v))
  rw [chart_word_step, map_sum, hu, AlgHom.toLinearMap_apply, chart_ordinary_step f C p _ _ _ (ht x)]
  exact Finset.sum_congr rfl fun i _ => hu _ _ _

private def chartY (C : DiagonalChart f) (j : C.V) : C.completedPD 0 :=
  (pdSystem (C.pdEnvelope 0).object.dividedPowers).of (envelopeCoord (A := botDPRing R₀)
    (ι := Fin (0+1) × C.V) (C.pdEnvelope 0) (0,j))

private theorem chartY_delta (C : DiagonalChart f) (i j : C.V) :
    chartDeriv f C 0 i (chartY f C j) = if i = j then 1 else 0 := by
  let E := C.pdEnvelope 0
  let F := pdSystem E.object.dividedPowers
  let y := envelopeCoord (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,j)
  have h : chartDeriv f C 0 i (chartY f C j) =
      F.of (envelopeDelta (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,i) y) :=
    Subtype.ext (funext fun n => PDCoordinate.deriv_val (A := botDPRing R₀)
      (ι := Fin (0+1) × C.V) E (0,i) (F.of y) n y rfl)
  rw [h]
  have he := envelopeDelta_coord (A := botDPRing R₀) (ι := Fin (0+1) × C.V) E (0,i) (0,j)
  unfold y
  rw [he]
  by_cases h : i = j
  · rw [ite_eq_left (by rw [h]), ite_eq_left h, map_one]; rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, map_zero]; rfl

private theorem chart_paths (C : DiagonalChart f)
    (U : C.completedPD 0 →ₐ[R₀] C.completedPD 0)
    (hk : ∀ x ∈ completedPDIdeal (C.pdEnvelope 0).object.dividedPowers, U x = 0)
    (hm : ∀ x, U x - x ∈ completedPDIdeal (C.pdEnvelope 0).object.dividedPowers) :
    letI : DecidableEq C.V := fun _ _ => Classical.propDecidable _
    let D := chartDeriv f C 0
    let Y := chartY f C
    let z := fun (S : Finset C.V) j => if j ∈ S then U (Y j) else Y j
    ∃ T : Finset C.V → C.completedPD 0 → C.completedPD 0, (∀ x, T ∅ x = x) ∧
      (∀ x, T Finset.univ x = U x) ∧
      ∀ S i, i ∉ S → ∃ I : C.completedPD 0 →ₗ[R₀] C.completedPD 0,
        (∀ x, I (D i x) = T (insert i S) x - T S x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z S j)) +
          T (insert i S) x * D k (z (insert i S) i - z S i) := by
  let : DecidableEq C.V := fun _ _ => Classical.propDecidable _
  let : DecidableEq (Fin (0+1) × C.V) := fun _ _ => Classical.propDecidable _
  let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  intro D Y z
  let j (i : C.V) : Fin (0+1) × C.V := (0,i)
  let m (S : Finset C.V) := S.image j
  have hmem (i : C.V) (S : Finset C.V) : j i ∈ m S ↔ i ∈ S := by
    simp [m,j]
  have hu : m Finset.univ = Finset.univ := by
    ext ⟨k,i⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (hmem i _).trans (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
  obtain ⟨T,he,ha,hI⟩ := PDCoordinate.paths (A := botDPRing R₀) (ι := Fin (0+1) × C.V)
    (C.pdEnvelope 0) U.toRingHom (fun a => U.commutes a) hk hm
  refine ⟨fun S => T (m S), fun x => ?_, fun x => ?_, fun S i hi => ?_⟩
  · dsimp only; rw [show m ∅ = ∅ from Finset.image_empty j]; exact he x
  · dsimp only; rw [hu]; exact ha x
  obtain ⟨I,hl,h',hg⟩ := hI (m S) (j i) (mt (hmem _ _).mp hi)
  have hin : m (insert i S) = insert (j i) (m S) := Finset.image_insert _ _ _
  refine ⟨{ I with map_smul' := hl }, fun x => ?_, fun x k => ?_⟩
  · dsimp only; rw [hin]; exact h' x
  have h := hg x (j k)
  rw [Fintype.sum_prod_type, Fintype.sum_unique, show (default : Fin (0+1)) = 0 from
    Subsingleton.elim _ _, ← hin] at h
  have hj (i : C.V) (S) : ((0 : Fin (0+1)),i) ∈ m S ↔ i ∈ S := hmem i S
  simp only [hj, hmem] at h
  exact h

private theorem chart_equiv (hc : G.IsICrystalline) (C : DiagonalChart f) (p : ℕ) :
    ∃ t : (((chartSlot f N hc).forms 0).X p).obj C ≃ₗ[R₀]
        (⋀[C.completedPD 0]^p (C.V →₀ C.completedPD 0)),
      ∀ x w, t (chartWord f N hc C x p w) = x • exteriorPower.ιMulti (C.completedPD 0) p
        (fun k => Finsupp.single (w k) 1) := by
  obtain ⟨t,ht⟩ := SlotKoszul.forms_equiv R₀ (C.completedPD 0) C.V p
  cases p with
  | succ p => exact ⟨t,ht⟩
  | zero =>
    let c := SlotKoszul.emptyEquiv R₀ (C.completedPD 0) C.V
    refine ⟨c.symm.trans t, fun x w => ?_⟩
    refine (congrArg t (c.symm_apply_eq.mpr ?_)).trans (ht x w)
    have he : (fun k => Finsupp.single (w k) (1 : R₀)) = Fin.elim0 := funext fun k => k.elim0
    rw [he]
    exact (SlotKoszul.empty_apply x).symm

private theorem chart_leibniz (C : DiagonalChart f) (i : C.V) (x y : C.completedPD 0) :
    chartDeriv f C 0 i (x*y) = x * chartDeriv f C 0 i y + y * chartDeriv f C 0 i x :=
  PDCoordinate.deriv_mul (A := botDPRing R₀) (ι := Fin (0+1) × C.V) (C.pdEnvelope 0) (0,i) x y

private theorem chart_lift (hc : G.IsICrystalline) (C : DiagonalChart f) (p : ℕ) :
    letI := (openScalars f C.U).toAlgebra
    ∀ (ε : C.completedPD 0 →ₐ[R₀] Γ(X,C.U)) (s : Γ(X,C.U) →ₐ[R₀] C.completedPD 0),
    (∀ b, ε (s b) = b) →
    (∀ x, (d₀ C) (ε x) = ∑ i : C.V, ε (chartDeriv f C 0 i x) • (d₀ C) i.val) →
    ∀ t : (((chartSlot f N hc).forms 0).X p).obj C ≃ₗ[R₀]
        (⋀[C.completedPD 0]^p (C.V →₀ C.completedPD 0)),
    (∀ x w, t (chartWord f N hc C x p w) = x • exteriorPower.ιMulti (C.completedPD 0) p
        (fun k => Finsupp.single (w k) 1)) →
    ∀ a : (((chartSlot f N hc).forms 0).X p).obj C ⟶ ((chartForms f).X p).obj C,
    (∀ x v, a (chartWord f N hc C x p v) = chartOrdinary f C (ε x) p v) →
    ∃ b : ((chartForms f).X p).obj C →ₗ[R₀] (⋀[C.completedPD 0]^p (C.V →₀ C.completedPD 0)),
      (∀ x, a (t.symm (b x)) = x) ∧
      ∀ x w, b (a (chartWord f N hc C x p w)) =
        s (ε x) • exteriorPower.ιMulti (C.completedPD 0) p
          (fun j => SlotKoszul.grad (chartDeriv f C 0) (s (w j).val)) := by
  let := (openScalars f C.U).toAlgebra
  let := (f.appLE ⊤ C.U (chart_le f C)).hom.toAlgebra
  intro ε s hs hd t ht a ha
  let e := formsSectionsIso f C.affine (isAffineOpen_top _) (chart_le f C) p
  have he : Function.Bijective (chartToForms f C p) := ConcreteCategory.bijective_of_isIso e.inv
  have hr (r : R₀) w : chartToForms f C p (algebraMap R₀ Γ(X,C.U) r • w) =
      r • chartToForms f C p w := by
    rw [chart_scalar]
    exact map_smul e.inv.hom _ _
  have hS (a : Γ(S₀,⊤)) : ∃ r : R₀, algebraMap Γ(S₀,⊤) Γ(X,C.U) a =
      algebraMap R₀ Γ(X,C.U) r :=
    ⟨(Scheme.ΓSpecIso _).hom a, congrArg (f.appLE ⊤ C.U (chart_le f C))
      ((Scheme.ΓSpecIso _).hom_inv_id_apply a).symm⟩
  have h (x w) : t.symm (x • exteriorPower.ιMulti (C.completedPD 0) p
      (fun k => Finsupp.single (w k) 1)) = chartWord f N hc C x p w := t.symm_apply_eq.mpr (ht _ _).symm
  have hword (x : C.completedPD 0) (w : Fin p → C.V) :
      (a.hom.comp t.symm.toLinearMap) (x • exteriorPower.ιMulti (C.completedPD 0) p
        (fun k => Finsupp.single (w k) 1)) =
      chartToForms f C p (ε x • exteriorPower.ιMulti Γ(X,C.U) p
        (fun k => KaehlerDifferential.D Γ(S₀,⊤) Γ(X,C.U) (w k).val)) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
    refine (ha x w).trans ?_
    unfold chartOrdinary
    apply congrArg (chartToForms f C p)
    apply congrArg (ε x • ·)
    apply congrArg (exteriorPower.ιMulti Γ(X,C.U) p (M := Ω₁ C))
    funext k
    rfl
  obtain ⟨b,hb,hb'⟩ := SlotKoszul.graded_section (chartDeriv f C 0) ε s hS
    (chart_leibniz f C) (fun i : C.V => i.val) hs hd p (chartToForms f C p) he hr
    (a.hom.comp t.symm.toLinearMap) hword
  exact ⟨b,hb,fun x w => (congrArg (fun y => b (a y)) (h x w).symm).trans (hb' _ _)⟩
end

/-- On one smooth affine chart, evaluation of a PD coefficient modulo the
divided power ideal and substitution of the exact differentials of the chosen
generators induce a quasi-isomorphism onto ordinary differential forms.
There are no chart transitions, cosimplicial maps or resolutions in this assertion. -/
private theorem pd_presentation_quasi (hc : G.IsICrystalline) (C : DiagonalChart f) :
    let F := ((evaluation (DiagonalChart f) (ModuleCat.{u} R₀)).obj C).mapHomologicalComplex upN
    ∃ a : F.obj ((chartSlot f N hc).forms 0) ⟶ F.obj (chartForms f),
      QuasiIso a ∧ ∀ (p : ℕ) (x : C.completedPD 0) (z : Pol C), chartRep f C x z →
        ∀ v : Fin p → C.V, a.f p (chartWord f N hc C x p v) = ordinaryWord f C z p v := by
  let := (openScalars f C.U).toAlgebra
  intro F
  obtain ⟨ε,hε,hd,hk,s,hs⟩ := chart_residue f C
  obtain ⟨a,ha⟩ := evaluation_exists f N hc C ε hd
  refine ⟨a, ?_, fun p x z hx v => ?_⟩
  · choose t ht using chart_equiv f N hc C
    choose b hb hw using fun p => chart_lift f N hc C p ε s hs hd (t p) (ht p) (a.f p) (ha p)
    let U := s.comp ε
    have hy (j : C.V) : ε (chartY f C j) = j.val :=
      (hε (chartY f C j) (MvPolynomial.X (0,j)) rfl).trans
        (MvPolynomial.eval₂Hom_X' (openScalars f C.U) (fun i : Fin (0+1) × C.V => i.2.val) (0,j))
    have h0 (x) (hx : x ∈ completedPDIdeal (C.pdEnvelope 0).object.dividedPowers) :
        U x = 0 := by
      rw [← hk] at hx
      change ε x = 0 at hx
      rw [show U x = s (ε x) from rfl, hx, map_zero]
    have h1 (x) : U x - x ∈ completedPDIdeal (C.pdEnvelope 0).object.dividedPowers := by
      rw [← hk]
      change ε (s (ε x) - x) = 0
      rw [map_sub, hs, sub_self]
    refine SlotKoszul.path_quasi a t b (chartDeriv f C 0) (chart_leibniz f C)
      (fun p x => chartWord f N hc C x p) ht (chart_word_step f N hc C)
      (chartY f C) U (fun i j => by
        rw [chartY_delta]
        by_cases h : i = j <;> simp only [h, ite_true, ite_false]) hb ?_ (chart_paths f C U h0 h1)
    intro p x w
    refine (hw p x w).trans ?_
    have he : U ∘ chartY f C = fun j : C.V => s j.val :=
      funext fun j => congrArg s (hy j)
    rw [← Function.comp_assoc U (chartY f C), he]
    rfl
  · rw [ha, hε x z hx, chartOrdinary_eq]

/-- The evaluation formula on pure wedges makes the chartwise comparison
natural, including for refinements identifying generators. -/
private theorem pd_chart_augmentation (hc : G.IsICrystalline) :
    ∃ a : (chartSlot f N hc).forms 0 ⟶ chartForms f, QuasiIso a ∧
      (atSimplex 0).map (pdCoefficients f N hc) ≫ a.f 0 = formsOne f := by
  choose a ha he using pd_presentation_quasi f N hc
  let K := (chartSlot f N hc).forms 0
  let α (p : ℕ) : K.X p ⟶ (chartForms f).X p :=
    { app := fun C => (a C).f p
      naturality := fun {C D} g => by
        apply chartWord_ext f N hc C p
        intro x v
        obtain ⟨z, hz⟩ := chartRep_exists f C x
        change (a D).f p ((K.X p).map g (chartWord f N hc C x p v)) =
          ((chartForms f).X p).map g ((a C).f p (chartWord f N hc C x p v))
        erw [chartWord_map, he D p _ _ (chartRep_map f g hz), he C p _ _ hz, ordinaryWord_map] }
  let t : K ⟶ chartForms f :=
    { f := α
      comm' := fun p q _ => NatTrans.ext (funext fun C => (a C).comm p q) }
  refine ⟨t, (quasiIso_iff_evaluation _).mpr ha, ?_⟩
  apply NatTrans.ext
  funext C
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h₁ : chartRep f C 1 1 := by
    let P := C.pdEnvelope 0
    let F := pdSystem P.object.dividedPowers
    exact (map_one ((Ideal.Quotient.mk (F.level 1)).comp P.algebraMap.toRingHom)).symm
  have hu : ordinaryWord f C 1 0 Fin.elim0 = (deRhamAlgebras f).exterior.one.eval (op C.U) := by
    unfold ordinaryWord
    rw [map_one, one_smul]
    rfl
  change (a C).f 0 (algebraMap R₀ (C.completedPD 0) 1) = (formsOne f).app C (1 : R₀)
  rw [map_one, formsOne_apply]
  exact (he C 0 _ _ h₁ Fin.elim0).trans hu

end ChartEvaluation

section SlotIntegration
open scoped TensorProduct
open Crystalline DividedPowers
attribute [local instance] dpMorphismRingHomClass
local notation "R₀" => A ⧸ G.I
local notation "coord" C:arg n:arg => envelopeCoord (A := botDPRing R₀)
  (ι := Fin (n+2) × DiagonalChart.V C) (DiagonalChart.pdEnvelope C (n+1))

private theorem chart_diff_mem (C : DiagonalChart f) (n : ℕ) (k l : Fin (n+2)) (i : C.V) :
    (coord C n) (k,i) - (coord C n) (l,i) ∈ (C.pdEnvelope (n+1)).object.ideal := by
  let P := C.pdEnvelope (n+1)
  change P.algebraMap.toRingHom _ - P.algebraMap.toRingHom _ ∈ _
  rw [← map_sub]
  apply P.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  erw [RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', sub_self]

private theorem chart_primitive (C : DiagonalChart f) (n : ℕ) (i : C.V) :
    ∃ H : C.completedPD (n+1) →ₗ[R₀] C.completedPD (n+1),
      (∀ x, chartDeriv f C (n+1) i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, chartDeriv f C (n+1) j (H x) = H (chartDeriv f C (n+1) j x) := by
  let s := (coord C n) (Fin.succ 0,i) - (coord C n) (0,i)
  have hd (j : C.V) : envelopeDelta (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
      (C.pdEnvelope (n+1)) (0,j) s = -(if j = i then 1 else 0) := by
    have he := envelopeDelta_coord (A := botDPRing R₀) (ι := Fin (n+2) × C.V) (C.pdEnvelope (n+1))
    simp only [s, map_sub, he, Prod.mk.injEq,
      Ne.symm (Fin.succ_ne_zero _), false_and, ite_false, true_and, zero_sub]
  obtain ⟨H,hL,hH,hc⟩ := PDCoordinate.primitive (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    (C.pdEnvelope (n+1)) (0,i) s (chart_diff_mem f C n _ _ i) (by rw [hd, ite_eq_left rfl])
  exact ⟨{ H with map_smul' := hL }, hH,
    fun j h => hc (0,j) (by rw [hd, ite_eq_right (Ne.symm h), neg_zero])⟩

private theorem chart_fixed (C : DiagonalChart f) (n : ℕ) (x : C.completedPD (n+1))
    (hx : ∀ i, chartDeriv f C (n+1) i x = 0) :
    pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C)
      (σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2)))) x = x := by
  let θ := σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2))
  let q := DPMorphism.mk' (DiagonalChart.pdMap_exists (leOfHom (𝟙 C)) θ).exists.choose_spec.1
  have hv := (chart_subst f (𝟙 C) θ).2
  rw [restrictVars_id] at hv
  let S := Finset.univ.image (fun i : C.V => ((0 : Fin (n+2)),i))
  have hm (k : Fin (n+2)) (i : C.V) : (k,i) ∈ S ↔ k = 0 := by
    simp [S, eq_comm]
  apply PDCoordinate.fixed (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    (C.pdEnvelope (n+1)) S q (chart_subst f (𝟙 C) θ).1
  · rintro ⟨k,i⟩ hk
    refine (hv (k,i)).trans ?_
    exact congrArg (fun l => (coord C n) (l,i)) (Fin.succ_predAbove_zero (mt (hm k i).mpr hk))
  · rintro ⟨k,i⟩ _
    exact ⟨(_,i), (mt (hm _ i).mp (Fin.succ_ne_zero _)), hv (k,i)⟩
  · rintro ⟨k,i⟩
    exact (congrArg (fun a => a - (coord C n) (k,i)) (hv (k,i))).symm ▸
      chart_diff_mem f C n (θ.toOrderHom k) k i
  · rintro ⟨k,i⟩ hk
    obtain rfl := (hm k i).mp hk
    exact hx i

private theorem quasi_of_exact {B : Type u} [CommRing B]
    {S K : CochainComplex (ModuleCat.{u} B) ℕ} (u : S ⟶ K)
    (hS : ∀ p, IsZero (S.X (p+1))) (hi : Function.Injective (u.f 0))
    (hz : ∀ x, K.d 0 1 x = 0 → ∃ y, u.f 0 y = x)
    (hp : ∀ p x, K.d (p+1) (p+2) x = 0 → ∃ y, K.d p (p+1) y = x) : QuasiIso u := by
  constructor
  intro p
  cases p with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact ⟨(ShortComplex.moduleCat_exact_iff _).mpr hz, (ModuleCat.mono_iff_injective _).mpr hi⟩
    · exact S.shape 0 0 (by simp)
    · exact (hS 0).eq_of_tgt _ _
    · exact K.shape 0 0 (by simp)
  | succ p =>
    rw [quasiIsoAt_iff_exactAt _ _ (ShortComplex.exact_of_isZero_X₂ _ (hS p)),
      K.exactAt_iff' p (p+1) (p+2) (by simp) (by simp)]
    exact (ShortComplex.moduleCat_exact_iff _).mpr (hp p)

private theorem slot_exact [Smooth f] (hc : G.IsICrystalline) (n : ℕ) (C : DiagonalChart f)
    (p : ℕ) (x : (slotPairs f N hc (p+1)).obj (C,⦋n+1⦌))
    (hx : chartStep f N hc (C,⦋n+1⦌) (p+1) x = 0) :
    ∃ y, chartStep f N hc (C,⦋n+1⦌) p y = x := by
  choose H hp hcomm using chart_primitive f C n
  let D := chartDeriv f C (n+1)
  have hz := SlotKoszul.positive D H (slotD D) (slotD_apply D)
    (slotD_sq D (chartDeriv_comm f C (n+1))) hp hcomm p x hx
  obtain ⟨y,hy⟩ := hz
  cases p with
  | succ p => exact ⟨y,hy⟩
  | zero =>
    let e := SlotKoszul.emptyEquiv R₀ (C.completedPD (n+1)) C.V
    refine ⟨e y, ?_⟩
    have he : e y ⊗ₜ[R₀] exteriorPower.ιMulti R₀ 0 (Fin.elim0 : Fin 0 → C.V →₀ R₀) = y :=
      e.injective (SlotKoszul.empty_apply _)
    exact (congrArg (slotD D 0) he).trans hy

private theorem slot_zero [Smooth f] (hc : G.IsICrystalline) (n : ℕ) (C : DiagonalChart f) :
    let g := pdSubstitution f (CategoryTheory.Prod.mkHom (𝟙 C) (δ (0 : Fin (n+2))))
    Function.Injective g ∧ ∀ x, chartStep f N hc (C,⦋n+1⦌) 0 x = 0 → ∃ y, g y = x := by
  intro g
  let L := simplexObject (pdDiagram f N hc)
  let a := δ (0 : Fin (n+2))
  let b := σ (0 : Fin (n+1))
  have h : (L.map a).app C ≫ (L.map b).app C = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← L.map_comp, show a ≫ b = 𝟙 _ from δ_comp_σ_self (i := 0),
      L.map_id, NatTrans.id_app]
  refine ⟨Function.LeftInverse.injective (g := (L.map b).app C) fun x =>
    ConcreteCategory.congr_hom h x, ?_⟩
  intro x hx
  let D := chartDeriv f C (n+1)
  have h0 := SlotKoszul.closed D (slotD D) (slotD_apply D) x hx
  refine ⟨(L.map b).app C x, ?_⟩
  have he : (L.map b).app C ≫ (L.map a).app C = (L.map (b ≫ a)).app C := by
    rw [L.map_comp, NatTrans.comp_app]
  exact (ConcreteCategory.congr_hom he x).trans (chart_fixed f C n x h0)

end SlotIntegration

/-- Relative PD Poincaré lemma on a single chart. The extra slot is freely
generated over the remaining slots by the differences from the next slot.
The map includes the constants in the Koszul complex for their derivatives. -/
private theorem pd_slot_poincare [Smooth f] (hc : G.IsICrystalline) (n : ℕ)
    (C : DiagonalChart f) :
    QuasiIso ((((evaluation _ _).obj C).mapHomologicalComplex upN).map
      ((chartSlot f N hc).unit n)) := by
  let D := chartSlot f N hc
  let E := (evaluation (DiagonalChart f) (ModuleCat.{u} (A ⧸ G.I))).obj C
  have hd (p : ℕ) : (D.bicomplex.flip.X n).d p (p+1) = D.d p (n+1) := by
    rw [flip_X_d, D.bicomplex_d]
    rfl
  apply quasi_of_exact
  · intro p
    exact E.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 _ (p+1) (Nat.succ_ne_zero _))
  · change Function.Injective (((D.unit n).f 0).app C)
    rw [D.unit_zero]
    exact (slot_zero f N hc n C).1
  · change ∀ x, ((D.bicomplex.flip.X n).d 0 1).app C x = 0 → ∃ y, ((D.unit n).f 0).app C y = x
    rw [D.unit_zero, hd 0]
    exact (slot_zero f N hc n C).2
  · intro p
    change ∀ x, ((D.bicomplex.flip.X n).d (p+1) (p+2)).app C x = 0 →
      ∃ y, ((D.bicomplex.flip.X n).d p (p+1)).app C y = x
    rw [hd, hd]
    exact slot_exact f N hc n C p

private theorem pd_faces_one [Smooth f] (hc : G.IsICrystalline) :
    let L := simplexObject (pdDiagram f N hc)
    let u := (atSimplex 0).map (pdCoefficients f N hc)
    u ≫ L.map (δ (0 : Fin 2)) = u ≫ L.map (δ (1 : Fin 2)) := by
  intro L u
  apply NatTrans.ext
  funext C
  let t := pdCoefficients f N hc
  have h (i : Fin 2) : (u ≫ L.map (δ i)).app C = t.app (C,⦋1⦌) := by
    have e := t.naturality (CategoryTheory.Prod.mkHom (𝟙 C) (δ i))
    erw [Functor.const_obj_map, Category.id_comp] at e
    exact e.symm
  exact (h 0).trans (h 1).symm

end

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. GB Proposition 5.2.1 and Corollary 6.2.4
compare the ordinary alternating complex of the completed PD envelopes with
de Rham cohomology on smooth affine opens. The two maps out of a common
complex must be natural under chart refinements and identify the constants. -/
private theorem affine_alternating_comparison [Smooth f] (hc : G.IsICrystalline) :
    let Y := simplexComplex.obj (pdDiagram f N hc)
    let M := (Functor.const (DiagonalChart f)).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))
    ∃ (Z : CochainComplex (DiagonalChart f ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ) (x : M ⟶ Z.X 0)
      (a : Z ⟶ formsOnCharts f) (b : Z ⟶ Y.extend ComplexShape.embeddingUpNat),
      QuasiIso a ∧ QuasiIso b ∧ x ≫ Z.d 0 1 = 0 ∧
        x ≫ a.f 0 = Functor.whiskerLeft (chartOpen f) (formsFamily f) ∧
        x ≫ b.f 0 = (atSimplex 0).map (pdCoefficients f N hc) ≫
          (Y.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv := by
  intro Y M
  let D := chartSlot f N hc
  have hq (n : ℕ) : QuasiIso (D.unit n) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr (pd_slot_poincare f N hc n)
  obtain ⟨Z, z, g, k, hg, hk, hz, hg₀, hk₀⟩ := D.comparison hq
    ((atSimplex 0).map (pdCoefficients f N hc)) (pd_faces_one f N hc)
  obtain ⟨a, ha, ha₀⟩ := pd_chart_augmentation f N hc
  obtain ⟨w, hw, hw₀⟩ := chart_resolution f
  let e := ComplexShape.embeddingUpNat
  have he : QuasiIso (HomologicalComplex.extendMap a e) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr ha
  refine ⟨Z, z, g ≫ HomologicalComplex.extendMap a e ≫ w, k, ?_, hk, hz, ?_, hk₀⟩
  · exact quasiIso_comp _ _ (hφ := hg)
      (hφ' := quasiIso_comp _ _ (hφ := he) (hφ' := hw))
  · erw [HomologicalComplex.comp_f, ← Category.assoc, hg₀, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f a e (i := 0) rfl, Category.assoc, ← Category.assoc _ _ (w.f 0),
      Iso.inv_hom_id_assoc, Category.assoc, ← Category.assoc, ha₀]
    exact hw₀

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. On the affine charts, compare the resolved
forms with the completed PD diagrams by GB Proposition 5.2.1, p. 28, and
Corollary 6.2.4, p. 32. The comparison must be compatible with refinements
and normalized on constants before passing to sections. -/
private theorem affine_pd_comparison [Smooth f] (hc : G.IsICrystalline)
    (J : InjectiveResolution (pdDiagram f N hc)) :
    ∃ t : ((πpull).mapHomologicalComplex _).obj (resolvedForms f) ⟶ J.cochainComplex,
      QuasiIso (affineTranspose f t) ∧
        (πpull).map (formsFamily f) ≫ t.f 0 = pdCoefficients f N hc ≫ aug J := by
  obtain ⟨Z, x, a, b, ha, hb, hx, hm, hu⟩ := affine_alternating_comparison f N hc
  exact simplex_roof (M := (Functor.const (DiagonalChart f)).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)))
    (pdCoefficients f N hc) J x hx a b (Functor.whiskerLeft (chartOpen f) (formsFamily f)) hm hu

private theorem chart_neighborhood [Smooth f] (N : Normalization G) (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ C : DiagonalChart f, x ∈ C.U ∧ C.U ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x) hx V.isOpen
  obtain ⟨C, rfl⟩ := diagonalChart_exists (f := f) N U hU
  exact ⟨C, hxU, hUV⟩

/-- On an affine subopen we can include the restrictions of both sets
of generators in a single finite presentation. -/
private theorem chart_refinement (C D E : DiagonalChart f) (h : E.U ≤ C.U ⊓ D.U) :
    ∃ H : DiagonalChart f, H.U = E.U ∧ C.Refines H ∧ D.Refines H := by
  let a : Γ(X, C.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_left)).op
  let b : Γ(X, D.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_right)).op
  let V := E.V ∪ (C.V.image a ∪ D.V.image b)
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars f E.U) (Subtype.val : V → Γ(X, E.U))) := by
    intro z
    obtain ⟨p, hp⟩ := E.generates z
    refine ⟨MvPolynomial.rename j p, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  refine ⟨⟨E.U, E.affine, V, hv⟩, rfl, ⟨h.trans inf_le_left, ?_⟩, ⟨h.trans inf_le_right, ?_⟩⟩
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a hv))
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hv))

/-- A compatible section on the charts in an open glues uniquely. Check
compatibility on the intersections using charts refining both presentations. -/
private theorem chart_glue [Smooth f] (N : Normalization G)
    (M : TopCat.Sheaf AddCommGrpCat.{u} X.carrier) (W : X.Opensᵒᵖ)
    (s : ∀ i : StructuredArrow W (chartOpen f), M.obj.obj (op i.right.U))
    (hs : ∀ {i j : StructuredArrow W (chartOpen f)} (g : i ⟶ j),
      M.obj.map ((chartOpen f).map g.right) (s i) = s j) :
    ∃! x : M.obj.obj W, ∀ i : StructuredArrow W (chartOpen f), M.obj.map i.hom x = s i := by
  let U : StructuredArrow W (chartOpen f) → X.Opens := fun i => i.right.U
  have hc : W.unop ≤ iSup U := by
    intro x hx
    obtain ⟨C, hC, hW⟩ := chart_neighborhood f N W.unop x hx
    exact (le_iSup U (StructuredArrow.mk (Y := C) (homOfLE hW).op)) hC
  apply M.existsUnique_gluing' U W.unop (fun i => i.hom.unop) hc s
  intro i j
  let V := U i ⊓ U j
  let B := {H : DiagonalChart f // i.right.Refines H ∧ j.right.Refines H}
  let L : B → X.Opens := fun k => k.val.U
  have hl (k : B) : L k ≤ V := le_inf k.property.1.subset k.property.2.subset
  have hcov : V ≤ iSup L := by
    intro x hx
    obtain ⟨C, hC, hv⟩ := chart_neighborhood f N V x hx
    obtain ⟨H, hH, hi, hj⟩ := chart_refinement f i.right j.right C hv
    exact (le_iSup L ⟨H, hi, hj⟩) (show x ∈ H.U by rwa [hH])
  apply M.eq_of_locally_eq' L V (fun k => homOfLE (hl k)) hcov
  intro k
  let l : StructuredArrow W (chartOpen f) :=
    StructuredArrow.mk (Y := k.val) (i.hom ≫ (chartOpen f).map (homOfLE k.property.1))
  let gi : i ⟶ l := StructuredArrow.homMk (homOfLE k.property.1) (Subsingleton.elim _ _)
  let gj : j ⟶ l := StructuredArrow.homMk (homOfLE k.property.2) (Subsingleton.elim _ _)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← M.obj.map_comp]
  exact (hs gi).trans (hs gj).symm

/-- The ordinary right Kan extension recovers a sheaf on all opens. -/
private theorem chart_unit_iso [Smooth f] (N : Normalization G)
    (M : _root_.SheafOfModules.{u} (deRhamBaseRing f)) :
    IsIso (((chartOpen f).ranAdjunction _).unit.app ((baseModulePresheaf f).obj M)) := by
  let F := (baseModulePresheaf f).obj M
  let E := Functor.RightExtension.mk F (𝟙 (chartOpen f ⋙ F))
  rw [Functor.isIso_ranAdjunction_unit_app_iff]
  suffices h : E.IsPointwiseRightKanExtension from h.isRightKanExtension
  intro W
  let V := forget (ModuleCat.{u} (A ⧸ G.I))
  apply isLimitOfReflects V
  apply Nonempty.some
  apply (Types.isLimit_iff _).mpr
  intro s hs
  let H : TopCat.Sheaf AddCommGrpCat.{u} X.carrier := (_root_.SheafOfModules.toSheaf _).obj M
  obtain ⟨x, hx, hu⟩ := chart_glue f N H W s (fun g => hs g)
  exact ⟨x, fun i => hx i, fun y hy => hu y (fun i => hy i)⟩

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

open TopologicalSpace

variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]

section
variable {B : Type u} [SmallCategory B] (p : B ⥤ (Opens Y)ᵒᵖ)

/-- Discontinuous sections of a family of modules, evaluated on the opens of a diagram. -/
private def pointSections (R : Type u) [CommRing R] :
    (Discrete Y ⥤ ModuleCat.{u} R) ⥤ B ⥤ ModuleCat.{u} R where
  obj M :=
    { obj := fun c => ModuleCat.of R ((x : Y) → PLift (x ∈ (p.obj c).unop) → M.obj ⟨x⟩)
      map := fun {_ _} i => ModuleCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom (p.map i).unop h.down⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun s x h => g.app ⟨x⟩ (s x h)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem pointSections_epi (R : Type u) [CommRing R] :
    (pointSections p R).PreservesEpimorphisms where
  preserves {M M'} g hg := by
    rw [NatTrans.epi_iff_epi_app']
    intro c
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    choose t ht using fun (x : Y) (h : PLift (x ∈ (p.obj c).unop)) =>
      (ModuleCat.epi_iff_surjective (g.app ⟨x⟩)).mp inferInstance (s x h)
    exact ⟨t, funext fun x => funext fun h => ht x h⟩

end

private def throughPoint (x : Y) : {c : C // x ∈ (r.obj c).unop} ⥤ C where
  obj c := c.val
  map i := homOfLE (leOfHom i)

/-- The family of colimits over charts containing each point. -/
private def pointGerms : (C ⥤ ModuleCat.{u} R) ⥤ Discrete Y ⥤ ModuleCat.{u} R where
  obj D := Discrete.functor fun x => colimit (throughPoint r x ⋙ D)
  map g := Discrete.natTrans fun x => colim.map (Functor.whiskerLeft (throughPoint r x.as) g)
  map_id D := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft _ (𝟙 D)) = 𝟙 _
    exact colim.map_id _)
  map_comp g h := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft (throughPoint r x.as) (g ≫ h)) = _ ≫ _
    rw [Functor.whiskerLeft_comp, Functor.map_comp]
    rfl)

variable {R}
private def pointLift {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : (pointGerms r R).obj D ⟶ M) : D ⟶ (pointSections r R).obj M where
  app c := ModuleCat.ofHom
    { toFun := fun s x h =>
        (colimit.ι (throughPoint r x ⋙ D) ⟨c, h.down⟩ ≫ g.app ⟨x⟩) s
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
  naturality c d i := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => funext fun x => funext fun h => ?_
    let j : (⟨c, leOfHom (r.map i).unop h.down⟩ : {c : C // x ∈ (r.obj c).unop}) ⟶
        ⟨d, h.down⟩ := homOfLE (leOfHom i)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.w_assoc (throughPoint r x ⋙ D) j (g.app ⟨x⟩))) s

private def pointCocone {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : D ⟶ (pointSections r R).obj M) (x : Y) : Cocone (throughPoint r x ⋙ D) where
  pt := M.obj ⟨x⟩
  ι :=
    { app := fun c => ModuleCat.ofHom
        { toFun := fun s => g.app c.val s x ⟨c.property⟩
          map_add' := fun a b => congrFun (congrFun (map_add (g.app c.val).hom a b) x) _
          map_smul' := fun a b => congrFun (congrFun (map_smul (g.app c.val).hom a b) x) _ }
      naturality := by
        intro c d i
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s => ?_
        exact congrFun (congrFun (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (g.naturality ((throughPoint r x).map i))) s) x) ⟨d.property⟩ }

variable (R)
/-- Taking germs at all points is left adjoint to the product of skyscrapers. -/
private def pointAdj : pointGerms r R ⊣ pointSections r R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D M =>
        { toFun := pointLift r
          invFun := fun g => Discrete.natTrans fun x =>
            colimit.desc _ (pointCocone r g x.as)
          left_inv := by
            intro g
            refine NatTrans.ext (funext fun x => ?_)
            change colimit.desc _ (pointCocone r (pointLift r g) x.as) = g.app x
            apply colimit.hom_ext
            intro c
            rw [colimit.ι_desc]
            rfl
          right_inv := by
            intro g
            refine NatTrans.ext (funext fun c => ModuleCat.hom_ext
              (LinearMap.ext fun s => funext fun x => funext fun h => ?_))
            exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
              (colimit.ι_desc (pointCocone r g x) ⟨c, h.down⟩)) s }
      homEquiv_naturality_left_symm := by
        intro D E M a g
        refine NatTrans.ext (funext fun x => ?_)
        change colimit.desc _ (pointCocone r (a ≫ g) x.as) =
          colim.map (Functor.whiskerLeft (throughPoint r x.as) a) ≫ colimit.desc _ (pointCocone r g x.as)
        apply colimit.hom_ext
        intro c
        erw [colimit.ι_desc, colimit.ι_map_assoc, colimit.ι_desc]
        rfl
      homEquiv_naturality_right := by
        intro D M M' g a
        rfl }

private theorem pointGerms_mono (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop}) :
    (pointGerms r R).PreservesMonomorphisms where
  preserves {D E} g hg := by
    rw [NatTrans.mono_iff_mono_app']
    intro x
    let := hf x.as
    have : Mono (Functor.whiskerLeft (throughPoint r x.as) g) :=
      (NatTrans.mono_iff_mono_app' _ _).mpr fun j => inferInstanceAs (Mono (g.app j.val))
    have : PreservesFiniteLimits (colim (J := {c : C // x.as ∈ (r.obj c).unop})
        (C := ModuleCat.{u} R)) := by infer_instance
    exact inferInstanceAs (Mono (colim.map (Functor.whiskerLeft (throughPoint r x.as) g)))

end

section

open TopologicalSpace AlgebraicGeometry.SheafOfModules
variable {Y : TopCat.{u}}

/-- The product of skyscrapers on a family of abelian groups. -/
private def allSections (M : Y → AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} Y where
  obj :=
    { obj := fun U => AddCommGrpCat.of ((x : Y) → PLift (x ∈ U.unop) → M x)
      map := fun i => AddCommGrpCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom i.unop h.down⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι U s hs
    have h (x : Y) (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) :
        s i x ⟨hi⟩ = s j x ⟨hj⟩ := congrFun (congrFun (hs i j) x) ⟨⟨hi, hj⟩⟩
    refine ⟨fun x hx => s _ x ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩,
      fun i => funext fun x => funext fun hx => h x _ _ _ hx.down, ?_⟩
    exact fun t ht => funext fun x => funext fun hx =>
      congrFun (congrFun (ht _) x) ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩

variable (O : TopCat.Sheaf RingCat.{u} Y) (M : _root_.SheafOfModules.{u} O)

private def germsSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y :=
  allSections (fun x => AddCommGrpCat.of (stalkObj O x M))

@[instance_reducible] private def germsAction (U : (Opens Y)ᵒᵖ) :
    Module (O.obj.obj U) ((germsSheaf O M).obj.obj U) :=
  letI (x : Y) : Module (O.obj.obj U) (PLift (x ∈ U.unop) → stalkObj O x M) :=
    skyscraperModule O x (stalkObj O x M) U
  Pi.module Y (fun x => PLift (x ∈ U.unop) → stalkObj O x M) (O.obj.obj U)

/-- All families of germs, with the scalar action through the individual germ maps. -/
private def germProduct : _root_.SheafOfModules.{u} O :=
  letI := germsAction O M
  { val := PresheafOfModules.ofPresheaf (germsSheaf O M).obj (fun {_ _} i r s =>
      funext fun x => funext fun h => congrArg
        (fun t : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
          t • (s x ⟨leOfHom i.unop h.down⟩ : stalkObj O x M))
        (TopCat.Presheaf.germ_res_apply O.obj i.unop x h.down r).symm)
    isSheaf := (germsSheaf O M).property }

private def allGerms : M ⟶ germProduct O M where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s x h => (TopCat.Presheaf.germ M.val.presheaf U.unop x h.down).hom s
          map_zero' := funext fun _ => funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }
      naturality := by
        intro U V i
        ext s
        exact funext fun x => funext fun h =>
          TopCat.Presheaf.germ_res_apply M.val.presheaf i.unop x h.down s }
    (fun U a s => funext fun x => funext fun h => germ_hom_smul O x M.val U.unop h.down a s)

/-- Sections of a sheaf are determined by their germs. -/
private theorem allGerms_mono : Mono (allGerms O M) where
  right_cancellation {D} g h e := by
    apply _root_.SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    ext U s
    let S : TopCat.Sheaf AddCommGrpCat.{u} Y := (_root_.SheafOfModules.toSheaf _).obj M
    apply TopCat.Presheaf.section_ext S U.unop
    intro x hx
    exact congrFun (congrFun (congrArg (fun t => t.val.app U s) e) x) ⟨hx⟩

end

section

private theorem chart_filtered [Smooth f] (N : Normalization G) (x : X) :
    IsFiltered {c : DiagonalChart f // x ∈ ((chartOpen f).obj c).unop} where
  nonempty := by
    obtain ⟨C, hC, _⟩ := chart_neighborhood f N ⊤ x trivial
    exact ⟨⟨C, hC⟩⟩
  cocone_objs C D := by
    obtain ⟨E, hx, he⟩ :=
      chart_neighborhood f N (C.val.U ⊓ D.val.U) x ⟨C.property, D.property⟩
    obtain ⟨H, hH, hi, hj⟩ := chart_refinement f C.val D.val E he
    exact ⟨⟨H, show x ∈ H.U by rwa [hH]⟩, homOfLE hi, homOfLE hj, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

private theorem pointSections_unit [Smooth f] (N : Normalization G)
    {R : Type u} [CommRing R] (M : Discrete X ⥤ ModuleCat.{u} R) :
    IsIso (((chartOpen f).ranAdjunction _).unit.app
      ((pointSections (𝟭 X.Opensᵒᵖ) R).obj M)) := by
  let F := (pointSections (𝟭 X.Opensᵒᵖ) R).obj M
  let E := Functor.RightExtension.mk F (𝟙 (chartOpen f ⋙ F))
  rw [Functor.isIso_ranAdjunction_unit_app_iff]
  suffices h : E.IsPointwiseRightKanExtension from h.isRightKanExtension
  intro W
  apply isLimitOfReflects (forget (ModuleCat.{u} R))
  apply Nonempty.some
  apply (Types.isLimit_iff _).mpr
  intro s hs
  let H := allSections (Y := X.carrier) fun x => AddCommGrpCat.of (M.obj ⟨x⟩)
  obtain ⟨x, hx, hu⟩ := chart_glue f N H W s (fun g => hs g)
  exact ⟨x, fun i => hx i, fun y hy => hu y (fun i => hy i)⟩

private theorem epi_square {D : Type*} [Category* D] {I J K L : D}
    (a : I ⟶ J) (b : J ⟶ L) (c : I ⟶ K) (d : K ⟶ L)
    (h : a ≫ b = c ≫ d) (hc : Epi c) (hd : IsIso d) : Epi b := epi_of_epi_fac h

private theorem pointSections_ran_epi [Smooth f] (N : Normalization G)
    (R : Type u) [CommRing R] :
    (pointSections (chartOpen f) R ⋙ (chartOpen f).ran).PreservesEpimorphisms where
  preserves {M M'} g hg := by
    let F := pointSections (𝟭 X.Opensᵒᵖ) R
    let a := (chartOpen f).ranAdjunction (ModuleCat.{u} R)
    have : F.PreservesEpimorphisms := pointSections_epi _ _
    have hi : IsIso (a.unit.app (F.obj M')) := pointSections_unit f N M'
    have he : a.unit.app (F.obj M) ≫ (pointSections (chartOpen f) R ⋙ (chartOpen f).ran).map g =
        F.map g ≫ a.unit.app (F.obj M') := (a.unit.naturality (F.map g)).symm
    have hf : Epi (F.map g) := by infer_instance
    exact epi_square _ _ _ _ he hf hi

/-- The point diagrams are acyclic since both formation of the diagram and its
extension to all opens are exact, and the former preserves injectives. -/
private theorem pointSections_acyclic [Smooth f] (N : Normalization G)
    {R : Type u} [CommRing R] (M : Discrete X ⥤ ModuleCat.{u} R) :
    letI := diagramInjectives (DiagonalChart f) R
    let r := chartOpen f
    letI := (r.ranAdjunction (ModuleCat.{u} R)).right_adjoint_additive
    r.ran.rightAcyclic ((pointSections r R).obj M) := by
  intro r
  let := diagramInjectives (DiagonalChart f) R
  let := diagramInjectives (Discrete X) R
  let := (r.ranAdjunction (ModuleCat.{u} R)).right_adjoint_additive
  let P := pointSections r R
  have : P.IsRightAdjoint := (pointAdj r R).isRightAdjoint
  have : P.Additive := P.additive_of_preserves_binary_products
  have : P.PreservesEpimorphisms := pointSections_epi r R
  have : (P ⋙ r.ran).PreservesEpimorphisms := pointSections_ran_epi f N R
  have := P.preservesHomology_of_preservesEpis_and_kernels
  have := (P ⋙ r.ran).preservesHomology_of_preservesEpis_and_kernels
  have := P.preservesFiniteColimits_of_preservesHomology
  have := (P ⋙ r.ran).preservesFiniteColimits_of_preservesHomology
  have := pointGerms_mono r R (chart_filtered f N)
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pointAdj r R)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived r.ran (P.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app P r.ran M n
    (fun q hq _ => P.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((P ⋙ r.ran).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge P r.ran n).app M))

open TopologicalSpace AlgebraicGeometry.SheafOfModules in
private theorem germProduct_restrict {Y : TopCat.{u}} (O : TopCat.Sheaf RingCat.{u} Y)
    (M : _root_.SheafOfModules.{u} O) {R : Type u} [CommRing R] (φ : R →+* O.obj.obj (op ⊤)) :
    ∃ D : Discrete Y ⥤ ModuleCat.{u} R, Nonempty
      (((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ) ≅
          (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D) := by
  let D : Discrete Y ⥤ ModuleCat.{u} R := Discrete.functor fun x =>
    (ModuleCat.restrictScalars ((TopCat.Presheaf.germ O.obj ⊤ x trivial).hom.comp φ)).obj
      (stalkObj O x M)
  let F := (PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ
  let t : F ⟶ (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D :=
    { app := fun U => ModuleCat.ofHom (X := F.obj U)
        (Y := ((pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D).obj U)
        { toFun := fun s => s
          map_add' := fun _ _ => rfl
          map_smul' := fun a s => funext fun x => funext fun h =>
            congrArg (fun z : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
              z • (s x h : stalkObj O x M))
              (TopCat.Presheaf.germ_res_apply O.obj (homOfLE (le_top : U.unop ≤ ⊤)) x h.down (φ a)) }
      naturality := fun _ _ _ => rfl }
  have ht (U) : IsIso (t.app U) := (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  have := NatIso.isIso_of_isIso_app t
  exact ⟨D, ⟨asIso t⟩⟩

private theorem germProduct_acyclic [Smooth f] (N : Normalization G)
    (M : _root_.SheafOfModules.{u} (deRhamBaseRing f)) :
    letI := diagramInjectives (DiagonalChart f) (A ⧸ G.I)
    let r := chartOpen f
    letI := (r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
    r.ran.rightAcyclic (r ⋙ (baseModulePresheaf f).obj (germProduct _ M)) := by
  intro r
  let := diagramInjectives (DiagonalChart f) (A ⧸ G.I)
  let := (r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
  have h : ∃ D : Discrete X ⥤ ModuleCat.{u} (A ⧸ G.I), Nonempty
      ((baseModulePresheaf f).obj (germProduct _ M) ≅
        (pointSections (𝟭 X.Opensᵒᵖ) (A ⧸ G.I)).obj D) := by
    apply germProduct_restrict (deRhamBaseRing f) M
  obtain ⟨D, ⟨e⟩⟩ := h
  exact r.ran.rightAcyclic.prop_of_iso (Functor.isoWhiskerLeft r e.symm) (pointSections_acyclic f N D)

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Acyclicity for passage from affine charts
to opens, only on a single injective sheaf of inverse-image base modules.
The charts containing a point form a filtered system of neighborhoods. Embed
the sheaf into the product of the skyscrapers of its stalks. Injectivity splits
this inclusion, so the higher derived functors vanish on the retract. -/
private theorem chart_injective_acyclic [Smooth f] (_ : Normalization G)
    (M : _root_.SheafOfModules.{u} (deRhamBaseRing f)) (_ : Injective M) :
    letI := diagramInjectives (DiagonalChart f) (A ⧸ G.I)
    let r := chartOpen f
    letI := (r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
    r.ran.rightAcyclic (r ⋙ (baseModulePresheaf f).obj M) := by
  rename_i N hM
  intro r
  let := diagramInjectives (DiagonalChart f) (A ⧸ G.I)
  let := (r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
  let V := baseModulePresheaf f ⋙ (Functor.whiskeringLeft _ _ _).obj r
  let j := allGerms (deRhamBaseRing f) M
  have : Mono j := allGerms_mono _ _
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived r.ran (V.obj M)).mpr
  intro n hn
  let L := V ⋙ r.ran.rightDerived n
  have : Mono (L.map j) := mono_of_mono_fac
    (show L.map j ≫ L.map (Injective.factorThru (𝟙 M) j) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map j) ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived
    r.ran _).mp (germProduct_acyclic f N M) n hn)

/-- Apply the acyclic resolution criterion to the two complexes of chart
modules. The adjunction unit on the resolved forms is invertible termwise. -/
private theorem descend_affine_map [Smooth f] (N : Normalization G)
    {L : CochainComplex (DiagonalChart f ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ} [L.IsStrictlyGE 0]
    [∀ n, Injective (L.X n)] (w : formsOnCharts f ⟶ L) [QuasiIso w] :
    letI := ((chartOpen f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).right_adjoint_additive
    QuasiIso ((((chartOpen f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))).mapHomologicalComplex
      (.up ℤ)).homEquiv (resolvedForms f) L w) := by
  let := diagramInjectives (DiagonalChart f) (A ⧸ G.I)
  let K := (deRham_resolution_exists f).choose
  let Y := K.extend ComplexShape.embeddingUpNat
  have inj (i : ℤ) : Injective (Y.X i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact Injective.of_iso (K.extendXIso _ (i := j) rfl).symm
        ((deRham_resolution_exists f).choose_spec.1 j)
    exact (CochainComplex.isZero_of_isStrictlyGE Y 0 i (lt_of_not_ge h)).injective
  let r := chartOpen f
  let a := r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  let := a.right_adjoint_additive
  let d := a.mapHomologicalComplex (.up ℤ)
  have hunit (n : ℤ) : IsIso ((d.unit.app (resolvedForms f)).f n) := chart_unit_iso f N (Y.X n)
  have hu := HomologicalComplex.Hom.isIso_of_components (d.unit.app (resolvedForms f))
  have hK : CochainComplex.plus _ (formsOnCharts f) := by
    let := baseModulePresheaf_preservesZero f
    refine ⟨0, ?_⟩
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (Functor.obj (Functor.whiskeringLeft _ _ _) r).map_isZero
      ((baseModulePresheaf f).map_isZero (CochainComplex.isZero_of_isStrictlyGE Y 0 i hi))
  have hq := r.ran.quasiIso_mapHomologicalComplex_of_rightAcyclic w hK ⟨0, inferInstance⟩
    (fun n => chart_injective_acyclic f N (Y.X n) (inj n)) (fun n => r.ran.rightAcyclic_of_injective _)
  change QuasiIso (d.unit.app (resolvedForms f) ≫ (r.ran.mapHomologicalComplex _).map w)
  exact (quasiIso_iff_comp_left (d.unit.app (resolvedForms f)) _).mpr hq

private theorem adjoint_transpose_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {P : D ⥤ E} {S : E ⥤ C} {R : E ⥤ D} {T : D ⥤ C}
    (a : L ⋙ P ⊣ S) (d : L ⊣ T) (b : P ⊣ R) {X : C} {Y : E} (v : P.obj (L.obj X) ⟶ Y) :
    a.homEquiv X Y v ≫ (a.rightAdjointUniq (d.comp b)).hom.app Y =
      d.homEquiv X _ (b.homEquiv _ Y v) := by
  rw [adjoint_unit, Adjunction.comp_homEquiv, Equiv.trans_apply]

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Zariski descent from the basis of affine opens.
First take the right Kan extension in the simplex direction, then descend
along the projection forgetting the generators. This step uses no PD structure. -/
private theorem affine_chart_descent [Smooth f] (N : Normalization G)
    {L : CochainComplex (Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ} [L.IsStrictlyGE 0] [∀ n, Injective (L.X n)]
    (t : ((πpull).mapHomologicalComplex _).obj (resolvedForms f) ⟶ L)
    (_ : QuasiIso (affineTranspose f t)) (W : X.Opensᵒᵖ) :
    QuasiIso ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
      (sectionsTranspose f t)).app W) := by
  rename_i hq
  let r := chartOpen f
  let p := CategoryTheory.Prod.fst (DiagonalChart f) SimplexCategory
  let a := (chartProjection f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  let d := r.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  let b := p.ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  let := a.right_adjoint_additive
  let := d.right_adjoint_additive
  let := b.right_adjoint_additive
  let C := (p.ran.mapHomologicalComplex (.up ℤ)).obj L
  have hp : (p.ran (H := ModuleCat.{u} (A ⧸ G.I))).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms b
  have hi (n : ℤ) : Injective (C.X n) := p.ran.injective_obj (L.X n)
  have hge : CochainComplex.IsStrictlyGE C 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => p.ran.map_isZero (L.isZero_of_isStrictlyGE 0 i hi)
  have hc := descend_affine_map f N (L := C) (affineTranspose f t)
  let a' := a.mapHomologicalComplex (.up ℤ)
  let d' := d.mapHomologicalComplex (.up ℤ)
  let b' := b.mapHomologicalComplex (.up ℤ)
  let e := a'.rightAdjointUniq (d'.comp b')
  have hv : QuasiIso (sectionsTranspose f t) := by
    apply (quasiIso_iff_comp_right _ (e.hom.app L)).mp
    have he := adjoint_transpose_comp a' d' b' (X := resolvedForms f) (Y := L) t
    exact (congrArg (fun g => QuasiIso g) he).mpr hc
  let E := (evaluation _ (ModuleCat.{u} (A ⧸ G.I))).obj W
  exact inferInstanceAs (QuasiIso ((E.mapHomologicalComplex _).map (sectionsTranspose f t)))

/-- At the top open the transposed coefficient is the class represented
by the global unit of the chosen resolution. -/
private theorem formsFamily_top :
    (formsFamily f).app (op ⊤) =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of _ (A ⧸ G.I))).inv ≫
      (deRhamUnit_exists f).exists.choose.f 0 := by
  dsimp only [formsFamily]
  erw [show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
    ((resolvedForms f).X 0).map_id]
  exact congrArg ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (ModuleCat.of _ (A ⧸ G.I))).inv ≫ ·) (Category.comp_id _)

private theorem sectionsTranspose_unit {B : Pairs ⥤ ModuleCat.{u} (A ⧸ G.I)}
    (J : InjectiveResolution B)
    (c : chartProjection f ⋙ (Functor.const _).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I)) ⟶ B)
    (t : ((πpull).mapHomologicalComplex _).obj (resolvedForms f) ⟶ J.cochainComplex)
    (ht : (πpull).map (formsFamily f) ≫ t.f 0 = c ≫ aug J) :
    (deRhamUnit_exists f).exists.choose ≫
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
        (sectionsTranspose f t)).app (op ⊤) = chartCocycle f J c := by
  let a := (chartProjection f).ranAdjunction (ModuleCat.{u} (A ⧸ G.I))
  have h : formsFamily f ≫ (sectionsTranspose f t).f 0 =
      chartFamily f c ≫ (chartProjection f).ran.map (aug J) := by
    change formsFamily f ≫ a.homEquiv _ _ (t.f 0) = a.homEquiv _ _ c ≫ _
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right, ht]
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of _ (A ⧸ G.I))).inv).mp
  erw [cocycle_zero f J c, HomologicalComplex.comp_f, ← Category.assoc, ← formsFamily_top]
  exact NatTrans.congr_app h (op ⊤)

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The crystalline Čech–Alexander comparison
followed by smooth crystalline comparison identifies completed PD chart
cochains with Zariski de Rham sections and sends their unit to the zero-form 1. -/
private theorem pd_deRham_sections [Smooth f] (hc : G.IsICrystalline)
    (J : InjectiveResolution (pdDiagram f N hc)) :
    ∃ e : pdSections f N J ≅ deRhamSections f,
      pdUnit f N J ≫ e.hom.app (op ⊤) = deRhamUnit f := by
  obtain ⟨t, hq, ht⟩ := affine_pd_comparison f N hc J
  let w : deRhamCochains f ⟶ (onOpens f).obj J.cochainComplex :=
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (sectionsTranspose f t)
  let v : deRhamSections f ⟶ pdSections f N J := Functor.whiskerRight w DerivedCategory.Q
  have hv (W : X.Opensᵒᵖ) : IsIso (v.app W) := by
    have : QuasiIso (w.app W) := affine_chart_descent f N t hq W
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map (w.app W)))
  have : IsIso v := NatIso.isIso_of_isIso_app v
  refine ⟨(asIso v).symm, ?_⟩
  apply (cancel_mono (v.app (op ⊤))).mp
  rw [Category.assoc]
  change _ ≫ (asIso v).inv.app _ ≫ (asIso v).hom.app _ = _ ≫ _
  rw [Iso.inv_hom_id_app, Category.comp_id]
  exact (congrArg DerivedCategory.Q.map (sectionsTranspose_unit f J (pdCoefficients f N hc) t ht)).symm.trans
    (DerivedCategory.Q.map_comp _ _)

end

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Equation (ADIV 3.2.7) as an isomorphism of diagrams
in D(A₀). Its component at each open is a derived de Rham comparison and its naturality
square gives compatibility with the actual open restriction maps. It sends the
prismatic unit to the constant relative zero-form 1 under the quotient on scalars. -/
theorem deRhamComparison_exists [Smooth f] (_hc : G.IsICrystalline) :
    ∃ e : (PrismaticOpen.derivedSections f N ⋙ derivedReduction G) ≅ deRhamSections f,
      (derivedReduction G).map (PrismaticOpen.unitClass f N) ≫ e.hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ deRhamUnit f := by
  obtain ⟨J, a, ha⟩ := reduction_pd_sections f N _hc (specialFibre_perfect N)
  obtain ⟨b, hb⟩ := pd_deRham_sections f N _hc J
  refine ⟨a ≪≫ b, ?_⟩
  change _ ≫ (a.hom.app _ ≫ b.hom.app _) = _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.hom.app (op ⊤)) ha).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb)))

-- TODO(later): identify the comparison through the section maps of GB §§5.2 and 6.2.
/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The global and restricted comparisons
are components of a single unit-preserving isomorphism. -/
@[expose] def deRhamComparison [Smooth f] (hc : G.IsICrystalline) :
    (PrismaticOpen.derivedSections f N ⋙ derivedReduction G) ≅ deRhamSections f :=
  (deRhamComparison_exists f N hc).choose

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. On global constants the comparison is normalized
by the quotient on coefficients and the unit section of the relative de Rham complex. -/
theorem deRhamComparison_unit [Smooth f] (hc : G.IsICrystalline) :
    (derivedReduction G).map (PrismaticOpen.unitClass f N) ≫
      (deRhamComparison f N hc).hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ deRhamUnit f := by
  exact (deRhamComparison_exists f N hc).choose_spec

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Restriction along V ⊆ U commutes with the
comparison after applying derived base change to the prismatic restriction map. -/
theorem deRhamComparison_restrict [Smooth f] (hc : G.IsICrystalline) {U V : X.Opens} (h : V ≤ U) :
    (derivedReduction G).map ((PrismaticOpen.derivedSections f N).map (homOfLE h).op) ≫
      (deRhamComparison f N hc).hom.app (op V) =
    (deRhamComparison f N hc).hom.app (op U) ≫ (deRhamSections f).map (homOfLE h).op := by
  exact (deRhamComparison f N hc).hom.naturality (homOfLE h).op

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. Global component of the comparison on opens,
from derived reduction of RΓ of the structure sheaf to Zariski de Rham hypercohomology. -/
@[expose] def globalComparison [Smooth f] (hc : G.IsICrystalline) :
    (derivedReduction G).obj (PrismaticOpen.RGamma f N) ≅ (deRhamSections f).obj (op ⊤) :=
  (deRhamComparison f N hc).app (op ⊤)

section
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Each scalar in I acts nilpotently at
base precision m, since the defining ideal contains the image of I^m. -/
private theorem finitePrecision_nilpotent {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    (N : Normalization G) (C : DiagonalChart f) (a : ℕ) (m r : ℕ+) (x : A) (hx : x ∈ G.I) :
    (algebraMap A (C.coefficient a N m r) x) ^ m.val = 0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤ C.precisionIdeal a N m r
    from le_sup_left) (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx m.val))

section

/-- A linear functor intertwines the two telescope maps via its product comparison. -/
private theorem shift_map_iff {A C D : Type*} [CommRing A] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (F : C ⥤ D) [F.Additive] [F.Linear A]
    (M : C) (x : A) [IsIso (piComparison F (fun _ : ℕ => M))] :
    IsIso (F.map (oneSubSmulShift M x)) ↔ IsDerivedCompleteAt (F.obj M) x := by
  let e := piComparison F (fun _ : ℕ => M)
  have he : F.map (oneSubSmulShift M x) ≫ e = e ≫ oneSubSmulShift (F.obj M) x := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, oneSubSmulShift_π,
      F.map_sub, F.map_smul, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ e, he, isIso_comp_left_iff]

private theorem complete_iso {A C : Type*} [CommRing A] [Category* C] [Preadditive C]
    [Linear A C] [HasProductsOfShape ℕ C] {M L : C} (e : M ≅ L) (x : A)
    (h : IsDerivedCompleteAt M x) : IsDerivedCompleteAt L x := by
  let k := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso k := by
    refine ⟨Limits.Pi.map (fun _ : ℕ => e.inv), ?_, ?_⟩
    all_goals
      apply Pi.hom_ext
      intro n
      simp only [k, Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
        Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have : IsIso (oneSubSmulShift M x) := h
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff k, ← oneSubSmulShift_naturality]
  infer_instance

private theorem single_complete {A C : Type*} [CommRing A] [Category* C] [Abelian C] [Linear A C]
    [HasProductsOfShape ℕ C] (M : C) (x : A) (h : IsDerivedCompleteAt M x) :
    IsIso (oneSubSmulShift ((CochainComplex.singleFunctor C 0).obj M) x) := by
  let S := (CochainComplex.singleFunctor C 0).obj M
  have hj (i : ℤ) : IsIso ((oneSubSmulShift S x).f i) := by
    let E := HomologicalComplex.eval C (.up ℤ) i
    have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
    apply (shift_map_iff E S x).2
    by_cases hi : i = 0
    · subst i
      exact complete_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm x h
    · have hz : IsZero (E.obj S) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi
      apply isDerivedCompleteAt_of_isNilpotent
      exact ⟨1, End.ext (hz.eq_of_src _ _)⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Exact products preserve the resolution map. On the product of injective resolutions,
the resulting quasi-isomorphism is a homotopy equivalence. -/
private theorem resolution_shift {A C : Type*} [CommRing A] [Category* C] [Abelian C] [Linear A C]
    [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]
    {M : C} (J : InjectiveResolution M) (x : A) (h : IsDerivedCompleteAt M x) :
    HomologicalComplex.homotopyEquivalences C (.up ℤ) (oneSubSmulShift J.cochainComplex x) := by
  have hprod : (∏ᶜ fun _ : ℕ => J.cochainComplex).IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective _ fun _ =>
      CochainComplex.isKInjective_of_injective J.cochainComplex 0
  apply (CochainComplex.IsKInjective.quasiIso_iff _).mp
  let p := Limits.Pi.map (fun _ : ℕ => J.ι')
  have : QuasiIso p := by
    have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape (A := C) (I := ℕ)
    let g : Discrete.functor (fun _ : ℕ => (CochainComplex.singleFunctor C 0).obj M) ⟶
        Discrete.functor (fun _ : ℕ => J.cochainComplex) := Discrete.natTrans fun _ => J.ι'
    exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso C (.up ℤ)) g
      fun _ => (inferInstance : QuasiIso J.ι')
  have := single_complete M x h
  apply (quasiIso_iff_comp_left p _).mp
  rw [← oneSubSmulShift_naturality]
  infer_instance

private theorem complex_pi_compare {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    (K : ℕ → CochainComplex C ℤ) :
    IsIso (piComparison (F.mapHomologicalComplex (.up ℤ)) K) := by
  let T := F.mapHomologicalComplex (.up ℤ)
  have hj (i : ℤ) : IsIso ((piComparison T K).f i) := by
    let E := HomologicalComplex.eval D (.up ℤ) i
    let E' := HomologicalComplex.eval C (.up ℤ) i
    change IsIso (E.map (piComparison T K))
    rw [← isIso_comp_right_iff _ (piComparison E _), ← Stacks.DerivedProducts.piComparison_comp_eq]
    change IsIso (piComparison (E' ⋙ F) K)
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Applying a product-preserving additive functor to the injective resolution preserves
the homotopy equivalence on its telescope. -/
private theorem derived_lim_complete {A C : Type*} [CommRing A] [Category* C] [Abelian C]
    [Linear A C] [HasProductsOfShape ℕ C] [HasExactLimitsOfShape (Discrete ℕ) C]
    {M : C} (J : InjectiveResolution M) (F : C ⥤ ModuleCat A) [F.Additive] [F.Linear A]
    [PreservesLimitsOfShape (Discrete ℕ) F] (x : A) (h : IsDerivedCompleteAt M x) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj J.cochainComplex)) x := by
  let T := F.mapHomologicalComplex (.up ℤ)
  let Q := DerivedCategory.Q (C := ModuleCat A)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat A) (I := ℕ)
  have := complex_pi_compare F (fun _ : ℕ => J.cochainComplex)
  have : IsIso (piComparison (T ⋙ Q) (fun _ : ℕ => J.cochainComplex)) := by
    rw [Stacks.DerivedProducts.piComparison_comp_eq]
    infer_instance
  apply (shift_map_iff (T ⋙ Q) J.cochainComplex x).mp
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  exact homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map _ (resolution_shift J x h))

private theorem shift_module_iff {A : Type*} [CommRing A] (M : ModuleCat A) (x : A) :
    IsDerivedCompleteAt M x ↔ Function.Bijective (fun z : ℕ → M => fun k => z k - x • z (k + 1)) := by
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d := ModuleCat.ofHom (LinearMap.id - x • LinearMap.funLeft A M Nat.succ)
  have h : e.inv ≫ oneSubSmulShift M x = d ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      ModuleCat.piIsoPi_inv_kernel_ι]
    ext z
    rfl
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff e.inv, h, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

/-- Solve the telescope recurrence at each finite level. Uniqueness makes the solutions
compatible under the transition maps. -/
private theorem telescope_limit {R : Type*} [CommRing R] (F : Masullo.System R) (a : R)
    (h : ∀ i, IsNilpotent (Ideal.Quotient.mk (F.level i) a)) :
    Function.Bijective (fun z : ℕ → F.limit => fun k => z k - F.of a * z (k + 1)) := by
  let B := fun i => R ⧸ F.level i
  let p (i : ℕ) := Ideal.Quotient.mk (F.level i) a
  let d (i : ℕ) := fun z : ℕ → B i => fun k => z k - p i * z (k + 1)
  have hd (i : ℕ) : Function.Bijective (d i) := by
    apply (shift_module_iff (ModuleCat.of (B i) (B i)) (p i)).mp
    apply isDerivedCompleteAt_of_isNilpotent
    obtain ⟨e, he⟩ := h i
    refine ⟨e, End.ext ?_⟩
    rw [smul_id_pow, show p i ^ e = 0 from he, zero_smul, End.zero_asHom]
  constructor
  · intro z w eq
    have hi (i : ℕ) := (hd i).injective
      (show d i (fun k => (z k).val i) = d i (fun k => (w k).val i) from
        funext fun k => congrArg (fun y : F.limit => y.val i) (congrFun eq k))
    exact funext fun k => Subtype.ext (funext fun i => congrFun (hi i) k)
  · intro y
    choose z hz using fun i => (hd i).surjective (fun k => (y k).val i)
    have compat (i : ℕ) : (fun k => F.step i (z (i + 1) k)) = z i := by
      apply (hd i).injective
      funext k
      change F.step i (z (i + 1) k) - p i * F.step i (z (i + 1) (k + 1)) = _
      have hp : F.step i (p (i + 1)) = p i := Ideal.Quotient.factor_mk _ _
      rw [← hp, ← map_mul, ← map_sub]
      exact (congrArg (F.step i) (congrFun (hz (i + 1)) k)).trans
        (((TauCeti.mem_ringTowerLimit.mp (y k).property) i).trans (congrFun (hz i) k).symm)
    refine ⟨fun k => ⟨fun i => z i k, TauCeti.mem_ringTowerLimit.mpr fun i => congrFun (compat i) k⟩, ?_⟩
    exact funext fun k => Subtype.ext (funext fun i => congrFun (hz i) k)

private theorem chart_complete (C : DiagonalChart f) (a : ℕ) (x : A)
    (h : ∀ m : ℕ+, IsNilpotent (algebraMap A (C.coefficient a N m m) x)) :
    IsDerivedCompleteAt (ModuleCat.of A (C.completedEnvelope a N)) x := by
  apply (shift_module_iff _ _).mpr
  exact telescope_limit (C.precisionSystem a N) (algebraMap A (C.envelope a N) x)
    fun i => h i.succPNat

private theorem diagram_complete {C : Type u} [SmallCategory C] (D : C ⥤ ModuleCat.{u} A) (x : A)
    (h : ∀ c, IsDerivedCompleteAt (D.obj c) x) : IsDerivedCompleteAt D x := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro c
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
  exact (shift_map_iff E D x).mpr (h c)

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. The derived global sections computed from
the completed charts are derived complete at the ideal of definition. -/
private theorem site_derivedComplete [Smooth f]
    (_ : ∀ (C : DiagonalChart f) (a : ℕ) (m r : ℕ+) (x : A), x ∈ G.I →
      (algebraMap A (C.coefficient a N m r) x) ^ m.val = 0) :
    _root_.IsDerivedComplete G.I (PrismaticOpen.RGamma f N) := by
  rename_i hn
  obtain ⟨J, ⟨e⟩⟩ := PrismaticOpen.site_sections f N
  let C := DiagonalChart f × SimplexCategory
  let L := lim (J := C) (C := ModuleCat.{u} A)
  have : (Functor.const C (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : L.Additive := constLimAdj.right_adjoint_additive
  have : L.Linear A := by
    constructor
    intro M K g r
    apply limit.hom_ext
    intro j
    change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]
  intro x hx
  apply complete_iso e.symm x
  have : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u} A) :=
    moduleCat_hasExactLimitsOfShape_discrete A ℕ
  apply derived_lim_complete J L x
  apply diagram_complete
  intro i
  exact chart_complete f N i.1 i.2.len x fun m => ⟨m.val, hn i.1 i.2.len m m x hx⟩

section

open StacksDraft.StupidFiltration

/-- A bounded-below termwise injective resolution computes the derived image
used by the filtration by form degree. -/
private theorem derivedObjNat_resolution {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {R : Type*} [CommRing R] (F : C ⥤ ModuleCat R) [F.Additive]
    {K L : CochainComplex C ℕ} (t : K ⟶ L) (_ : QuasiIso t) (hL : ∀ n, Injective (L.X n)) :
    Nonempty (derivedObjNat F K ≅ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (.up ℤ)).obj (L.extend ComplexShape.embeddingUpNat))) := by
  let e := ComplexShape.embeddingUpNat
  let Y := L.extend e
  have inj (i : ℤ) : Injective (Y.X i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact Injective.of_iso (L.extendXIso e (i := j) rfl).symm (hL j)
    · exact (CochainComplex.isZero_of_isStrictlyGE Y 0 i (lt_of_not_ge h)).injective
  let Z : CochainComplex (InjectiveObject C) ℤ := HomologicalComplex.liftObjectProperty _ Y inj
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (CochainComplex.IsStrictlyGE (L.extend ComplexShape.embeddingUpNat) 0)
  let J : CochainComplex.Plus (InjectiveObject C) := ⟨Z, 0, hZ⟩
  let J' := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  let K' : CochainComplex.Plus C := ⟨K.extend e, 0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend e) 0)⟩
  let k : DerivedCategory.Plus.Q.obj K' ≅ DerivedCategory.Plus.Q.obj J' :=
    DerivedCategory.Plus.ι.preimageIso (asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap t e)))
  exact ⟨DerivedCategory.Plus.ι.mapIso
    (F.rightDerivedFunctorPlus.mapIso ((DerivedCategory.Plus.quotientCompQhIso C).app K' ≪≫ k) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app J')).symm) ≪≫
    (DerivedCategory.Plus.QCompιIso _).app (F.mapCochainComplexPlus.obj J')⟩

private def formSections : _root_.SheafOfModules.{u} (deRhamBaseRing f) ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  baseModulePresheaf f ⋙ (evaluation _ _).obj (op ⊤)

private instance formSectionsAdditive : (formSections f).Additive where
  map_add := by intros; rfl

private instance formSheafEnoughInjectives : EnoughInjectives (_root_.SheafOfModules.{u} (deRhamBaseRing f)) :=
  IsGrothendieckAbelian.enoughInjectives

/-- A family of local generators bounds the nonzero exterior powers on every stalk in its open. -/
private theorem local_exterior_bound (F : X.Modules) [F.IsFiniteType]
    (B : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology ↥X) F) (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (r : ℕ), ∀ (y : X) (_ : y ∈ V) (p : ℕ), r < p →
      Subsingleton ↑(TopCat.Presheaf.stalk (B.exteriorPower p).val.presheaf y) := by
  obtain ⟨V, hx, J, hJ, t, ht⟩ :=
    Stacks.SheafOfModules.LocallySurjective.exists_local_generators (X := X.toRingedSpace) (F := F)
      (inferInstanceAs (_root_.SheafOfModules.IsFiniteType.{u, u, u} F)) x
  let := hJ
  refine ⟨V, hx, Nat.card J, fun y hy p hp => ?_⟩
  let : Module (X.presheaf.stalk y) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  let g (j : J) := TopCat.Presheaf.germ (C := Ab.{u}) F.val.presheaf V y hy (t j)
  have hs : Submodule.span (X.presheaf.stalk y) (Set.range g) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨U, hUV, hyU, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq F.val.presheaf z hy
    obtain ⟨W, hWU, hyW, a, ha⟩ := ht U hUV s y hyU
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) y hyW, ha, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    erw [PresheafOfModules.germ_smul (R := X.presheaf) F.val y W hyW (a j)
      (F.val.presheaf.map (homOfLE (hWU.trans hUV)).op (t j)), TopCat.Presheaf.germ_res_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hs p hp
  exact (B.exteriorPowerStalkEquiv (Osharp := X.sheaf) p y).toEquiv.subsingleton

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. In the Hodge filtration proof of Tag 0FM0
the sheaves of relative forms vanish in sufficiently high degree. -/
private theorem forms_bounded [Smooth f] [IsProper f] :
    ∃ n : ℕ, ∀ p : ℕ, n ≤ p → IsZero ((relativeDeRhamComplex f).X p) := by
  classical
  let F := Scheme.Hom.relativeDifferentials f
  let B := deRhamAlgebras f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose V hV r hr using local_exterior_bound F B
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hV x⟩)
  refine ⟨s.sup r + 1, fun p hp => ?_⟩
  have hsub (x : X) : Subsingleton ↑(TopCat.Presheaf.stalk (B.exteriorPower p).val.presheaf x) := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact hr y x hxy p (lt_of_le_of_lt (Finset.le_sup (f := r) hy) hp)
  have hzero : IsZero (B.exteriorPower p) := by
    rw [IsZero.iff_id_eq_zero]
    apply (SheafOfModules.forget _).map_injective
    ext U z
    apply TopCat.Presheaf.section_ext ⟨(B.exteriorPower p).val.presheaf, (B.exteriorPower p).isSheaf⟩
    intro x hx
    exact (hsub x).elim _ _
  exact (_root_.SheafOfModules.restrictScalars
    (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f))).map_isZero hzero

section
open Stacks.Cohomology.ModuleComparison Stacks.AlgebraicGeometry.ProperFlatGlobalSections
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Placing the input in degree k shifts the finite projective representative by −k. -/
private theorem perfectSingleShift {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {R : Type u} [CommRing R] (T : C ⥤ ModuleCat.{u} R) [T.Additive] (M : C) (k : ℤ)
    (h : StacksDraft.Perfect.IsPerfect (derivedSingle T 0 M)) :
    StacksDraft.Perfect.IsPerfect (derivedSingle T k M) := by
  let e : derivedSingle T k M ≅ (derivedSingle T 0 M)⟦-k⟧ :=
    (derivedUnbounded T).mapIso
      (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-k) k 0 (by omega)).symm.app M) ≪≫
    ((derivedUnbounded T).commShiftIso (-k)).app _
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨i⟩⟩ := h
  refine ⟨P⟦-k⟧, a + k, b + k, P.isStrictlyGE_shift a (-k) _ (by omega),
    P.isStrictlyLE_shift b (-k) _ (by omega), fun n => hf (n + -k), fun n => hp (n + -k),
    ⟨e ≪≫ (shiftFunctor _ (-k)).mapIso i ≪≫ (DerivedCategory.Q.commShiftIso (-k)).symm.app P⟩⟩

/-- An exact functor taking injectives to acyclic objects lets us compute the
derived image of a single object using the resolution before applying that functor. -/
private theorem restrictedResolution {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives D] {R : Type u} [CommRing R]
    (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (T : D ⥤ ModuleCat.{u} R) [T.Additive]
    (hac : ∀ I : C, Injective I → T.rightAcyclic (U.obj I)) {M : C} (J : InjectiveResolution M) :
    Nonempty (derivedSingle T 0 (U.obj M) ≅
      DerivedCategory.Q.obj (((U ⋙ T).mapHomologicalComplex _).obj J.cochainComplex)) := by
  let K := (U.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex
  have hb : CochainComplex.plus D K := ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => U.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 i hi)⟩
  let Kp := (HomotopyCategory.Plus.quotient D).obj ⟨K, hb⟩
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Kp
    (fun n => hac (J.cochainComplex.X n) inferInstance)
  let e : DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor D 0).obj (U.obj M)) ≅
      DerivedCategory.Plus.Qh.obj Kp :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso D).app _ ≪≫
      DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app M).symm ≪≫
      asIso (DerivedCategory.Q.map ((U.mapHomologicalComplex _).map J.ι')) ≪≫
      (DerivedCategory.quotientCompQhIso D).symm.app K)
  exact ⟨DerivedCategory.Plus.ι.mapIso
    (T.rightDerivedFunctorPlus.mapIso e ≪≫ (asIso (T.rightDerivedFunctorPlusUnith.app Kp)).symm) ≪≫
    T.mapHomologicalComplexQhIso hb⟩

/-- The two restrictions at the top open in baseModulePresheaf come from the
inverse-image unit and the presheaf of modules over an initial object. -/
private def formScalars : (A ⧸ G.I) →+* (deRhamBaseRing f).obj.obj (op ⊤) :=
  let S := Spec (CommRingCat.of (A ⧸ G.I))
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app S.sheaf
  let t := (⊤ : X.Opens)
  let v := B.presheaf.map (𝟙 (op t))
  v.hom.comp ((v.hom.comp (η.hom.app (op ⊤)).hom).comp (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom)

/-- Composing with the structural map recovers the scalar action used for Γ(X, M). -/
private theorem formScalars_eq :
    ((inverseImageStructureMap f).hom.app (op ⊤)).hom.comp (formScalars f) =
      (Stacks.Cech.globalRingHom f).hom := by
  let S := Spec (CommRingCat.of (A ⧸ G.I))
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  have h : (adj.unit.app S.sheaf).hom.app (op ⊤) ≫ (inverseImageStructureMap f).hom.app (op ⊤) = f.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf X.sheaf (inverseImageStructureMap f)).symm.trans
        ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply ⟨f.c⟩))
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf
  dsimp only [formScalars]
  erw [B.presheaf.map_id]
  exact congrArg (fun g => g.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv.hom) h

/-- A restricted injective still has zero higher cohomology, since restriction
of the sheaf of rings leaves the underlying abelian sheaf unchanged. -/
private theorem form_acyclic (I : _root_.SheafOfModules.{u} X.ringCatSheaf) (hi : Injective I) :
    (formSections f).rightAcyclic ((_root_.SheafOfModules.restrictScalars
      (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f))).obj I) := by
  let O := deRhamBaseRing f
  let T := _root_.SheafOfModules.evaluation.{u} O (op ⊤)
  let V := ModuleCat.restrictScalars.{u} (formScalars f)
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
  let L := (_root_.SheafOfModules.restrictScalars ψ).obj I
  have : EnoughInjectives (_root_.SheafOfModules.{u} X.ringCatSheaf) := IsGrothendieckAbelian.enoughInjectives
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (T ⋙ V) L).mpr
  rintro (_ | n) hn
  · exact False.elim (lt_irrefl _ hn)
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology T V (n + 1) L
  apply IsZero.of_iso _ e.symm
  apply V.map_isZero
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O ⊤ (n + 1) L).mpr
  apply (isZero_hgroup_restrictScalars_iff ψ ⊤ (n + 1) I).mpr
  let : (_root_.SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)).Additive := ⟨by intros; rfl⟩
  exact (isZero_rightDerived_evaluation_iff_isZero_hgroup X.ringCatSheaf ⊤ (n + 1) I).mp
    (Functor.isZero_rightDerived_obj_injective_succ (_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)) n I)

/-- Compute the same derived sections using an injective resolution over 𝒪_X,
then restrict the scalars on global sections along the structure morphism. -/
private theorem form_resolution (M : _root_.SheafOfModules.{u} X.ringCatSheaf) :
    let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap f)
    Nonempty (derivedSingle (formSections f) 0 ((_root_.SheafOfModules.restrictScalars ψ).obj M) ≅
      derivedGlobalSectionsOverBase f M) := by
  intro ψ
  let U : _root_.SheafOfModules.{u} X.ringCatSheaf ⥤ _root_.SheafOfModules.{u} (deRhamBaseRing f) :=
    _root_.SheafOfModules.restrictScalars ψ
  let hU : U.Additive := ⟨by intros; rfl⟩
  have h₁ : PreservesFiniteLimits U :=
    Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteLimits_restrictScalars ψ
  have h₂ : PreservesFiniteColimits U :=
    Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteColimits_restrictScalars ψ
  let V := ModuleCat.restrictScalars.{u} (Stacks.Cech.globalRingHom f).hom
  let T := _root_.SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)
  let : T.Additive := ⟨by intros; rfl⟩
  have : EnoughInjectives (_root_.SheafOfModules.{u} X.ringCatSheaf) := IsGrothendieckAbelian.enoughInjectives
  let J := injectiveResolution M
  obtain ⟨e⟩ := restrictedResolution U (formSections f) (form_acyclic f) J
  let e' : T ⋙ V ≅ U ⋙ formSections f :=
    Functor.isoWhiskerLeft T (eqToIso (congrArg (ModuleCat.restrictScalars.{u}) (formScalars_eq f).symm))
  let d := asIso (Stacks.Cohomology.CechDerived.injectiveResolutionToDerivedGlobalSections
    X.ringCatSheaf ⊤ M J)
  exact ⟨e ≪≫ DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso e' (.up ℤ)).symm.app _) ≪≫
    (V.mapDerivedCategoryFactors.symm.app _) ≪≫ V.mapDerivedCategory.mapIso d⟩

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. The graded piece in form degree p is
the derived global sections of a single locally free sheaf placed in degree p.
Its perfectness is the proper smooth pushforward theorem for relative forms. -/
private theorem forms_perfect [Smooth f] [IsProper f] (_ : IsNoetherianRing (A ⧸ G.I)) (p : ℕ) :
    StacksDraft.Perfect.IsPerfect (derivedSingle (formSections f) (p : ℤ) ((relativeDeRhamComplex f).X p)) := by
  rename_i h
  let M := Scheme.Hom.relativeDifferentialForms f (p : ℤ)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : M.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation M
    (ProperSmoothDeRham.isFinitePresentation_relativeDifferentialForms f p)
  obtain ⟨e⟩ := form_resolution f M
  apply perfectSingleShift
  exact StacksDraft.Perfect.isPerfect_of_iso e
    (Stacks.AlgebraicGeometry.ProperFlatGlobalSections.isPerfect_derivedGlobalSections f M
      (ProperSmoothDeRham.isFlatOver_relativeDifferentialForms f p))

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Smooth proper de Rham hypercohomology
over the Noetherian affine special fibre is perfect (Stacks, Tag 0FM0). -/
private theorem proper_deRham_perfect [Smooth f] [IsProper f] (_ : IsNoetherianRing (A ⧸ G.I)) :
    StacksDraft.Perfect.IsPerfect ((deRhamSections f).obj (op ⊤)) := by
  rename_i h
  obtain ⟨t, ht⟩ := (deRham_resolution_exists f).choose_spec.2
  obtain ⟨e⟩ := derivedObjNat_resolution (F := formSections f) t ht (deRham_resolution_exists f).choose_spec.1
  obtain ⟨n, hn⟩ := forms_bounded f
  exact StacksDraft.Perfect.isPerfect_of_iso e.symm
    (isPerfect_derivedObjNat (formSections f) (relativeDeRhamComplex f) n hn (fun p _ => forms_perfect f h p))

end

section

open scoped Pointwise
open StacksDraft.PseudoCoherence CochainComplex.DerivedExtensionScalars

/-- On a termwise flat complex, reduction modulo a regular generator, or modulo zero,
induces an injection from reduced cohomology into the cohomology of the reduction. -/
private theorem reduction_homology_injection (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hf : ∀ i, Module.Flat A (P.X i)) (i : ℤ) :
    let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
    let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
    ∃ j : (P.homology i ⧸ (s • (⊤ : Submodule A (P.homology i)))) →ₗ[A]
      U.obj (((F.mapHomologicalComplex (.up ℤ)).obj P).homology i), Function.Injective j := by
  intro F U
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} A) : V.obj L ≃ₗ[A] L ⧸ (I • (⊤ : Submodule A L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} A) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} A) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule A L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} A) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let l := HomologicalComplex.homologyMap ρ i
  have hk : s • (⊤ : Submodule A (P.homology i)) = LinearMap.ker l.hom := by
    rcases hr with rfl | hr
    · have (n : ℤ) : IsIso (ρ.f n) := by
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
        intro x hx
        simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
      have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
      have : IsIso l := inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ i).map ρ))
      rw [zero_smul, Submodule.zero_eq_bot, LinearMap.ker_eq_bot_of_injective (ModuleCat.mono_iff_injective l |>.mp inferInstance)]
    · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
        ext n x
        exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
      have hS : S.ShortExact := by
        apply HomologicalComplex.shortExact_of_degreewise_shortExact
        intro n
        have hreg : IsSMulRegular (P.X n) s :=
          Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
        refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
        exact ⟨y, hy⟩
      have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hS.homology_exact₂ i)
      change LinearMap.range (HomologicalComplex.homologyMap (s • 𝟙 P) i).hom = _ at he
      rw [← he, HomologicalComplex.homologyMap,
        show (HomologicalComplex.shortComplexFunctor _ _ i).map (s • 𝟙 P) =
          s • 𝟙 ((HomologicalComplex.shortComplexFunctor _ _ i).obj P) by rfl,
        ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
      ext x
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
    (T.sc i).mapHomologyIso U
  let k := (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivRange l.hom)
  exact ⟨e.toLinearEquiv.toLinearMap.comp (l.hom.range.subtype.comp k.toLinearMap),
    e.toLinearEquiv.injective.comp (Subtype.val_injective.comp k.injective)⟩
/-- Over a Noetherian ring the successive kernels of finite free covers are finite. -/
private theorem finite_module_pseudo [IsNoetherianRing A]
    (L : ModuleCat.{u} A) [Module.Finite A L] : IsModulePseudoCoherent (R := A) L := by
  have h (n : ℕ) (M : ModuleCat.{u} A) [Module.Finite A M] :
      IsModulePseudoCoherentFrom (R := A) M (-(n : ℤ)) := by
    induction n generalizing M with
    | zero => exact (modulePseudoCoherent_iff_finiteness_and_resolutions_of_small (R := A) M).1.mpr inferInstance
    | succ n ih =>
      obtain ⟨F, hfin, hfree, p, hp⟩ := exists_finite_free_epi M
      have : Module.Finite A (↑(kernel p) : Type u) := Module.Finite.of_injective (kernel.ι p).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
      let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
      have hS : S.ShortExact := ⟨ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)⟩
      apply _root_.PseudoCoherence.isPseudoCoherent_of_distinguished_one (-(↑(n + 1)))
        hS.singleTriangle hS.singleTriangle_distinguished
      · rw [show -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) by omega]
        exact ih (kernel p)
      · exact ⟨(CochainComplex.singleFunctor _ 0).obj F, isBoundedFiniteFree_single F 0, 𝟙 _,
          fun _ _ => by dsimp; infer_instance, by dsimp; infer_instance⟩
  apply (pseudoCoherent_iff_all _).mpr
  intro m
  exact IsPseudoCoherentFrom.mono (h (-m).toNat L) (by omega)

/-- Cohomology carries the categorical telescope to the recurrence on sequences of elements. -/
private theorem complete_homology (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A))
    (hc : _root_.IsDerivedComplete I M) (i : ℤ) :
    TauCeti.IsDerivedComplete I ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj M) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) i
  have : Functor.Linear A (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) i) := by
    refine ⟨fun g r => ?_⟩
    change HomologicalComplex.homologyMap (r • g) i = r • HomologicalComplex.homologyMap g i
    rw [HomologicalComplex.homologyMap, HomologicalComplex.homologyMap,
      show (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map (r • g) =
        r • (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map g by rfl]
    exact ShortComplex.homologyMap_smul _ _
  have : H.Linear A :=
    (Localization.functor_linear_iff DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) A
      (DerivedCategory.Q ⋙ H) H).mp (Functor.linear_of_iso A (DerivedCategory.homologyFunctorFactors _ i).symm)
  have : IsIso (piComparison H (fun _ : ℕ => M)) :=
    Stacks.DerivedProducts.isIso_piComparison_homologyFunctor _ i
  apply TauCeti.isDerivedComplete_iff.mpr
  intro x hx
  have : IsIso (oneSubSmulShift M x) := hc x hx
  have h := (shift_module_iff (H.obj M) x).mp ((shift_map_iff H M x).mp (Functor.map_isIso _ _))
  exact (show (fun z : ℕ → H.obj M => fun k => z k - x • z (k+1)) =
    ⇑(TauCeti.telescope (H.obj M) x) from funext fun z => funext fun k =>
      (TauCeti.telescope_apply x z k).symm) ▸ h

/-- Derived Nakayama lifts finite generation and the upper cohomological bound
from the reduction of a termwise flat representative. -/
private theorem pseudo_of_complete_reduction {G : GlobalPrism A} (N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (hc : _root_.IsDerivedComplete G.I M)
    (hp : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    IsPseudoCoherent M := by
  have := N.noetherian
  have := N.complete
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, hr, hs⟩
    · exact ⟨0, h.trans Ideal.span_singleton_zero.symm, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hr⟩
  have hsI : s ∈ G.I := hs ▸ Ideal.subset_span (Set.mem_singleton s)
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage M)
  let e : DerivedCategory.Q.obj P ≅ M := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso M
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
  let T : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  have hi := D.comparison_isIso_of_kFlat P hP
  let d : (derivedReduction G).obj M ≅ DerivedCategory.Q.obj T :=
    D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi
  obtain ⟨Q, a, b, hQa, hQb, hfin, _, ⟨eQ⟩⟩ := hp
  let d' (i : ℤ) : T.homology i ≅ Q.homology i :=
    ((DerivedCategory.homologyFunctorFactors _ i).app T).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso (d.symm ≪≫ eQ) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app Q
  let e' (i : ℤ) : (DerivedCategory.homologyFunctor _ i).obj M ≅ P.homology i :=
    (DerivedCategory.homologyFunctor _ i).mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors _ i).app P
  have hPcomplete (i : ℤ) : TauCeti.IsDerivedComplete G.I (P.homology i) :=
    (complete_homology G.I M hc i).of_linearEquiv (e' i).toLinearEquiv
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)
  apply (pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology M ⟨b, ?_⟩).2
  · intro i
    obtain ⟨j, hj⟩ := reduction_homology_injection G.I s hs hr P hf i
    have := hfin i
    have : IsNoetherian (A ⧸ G.I) (Q.cycles i) :=
      isNoetherian_of_injective (Q.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    have : Module.Finite (A ⧸ G.I) (Q.homology i) :=
      Module.Finite.of_surjective (Q.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    have : Module.Finite (A ⧸ G.I) (T.homology i) := Module.Finite.equiv (d' i).symm.toLinearEquiv
    have : Module.Finite (A ⧸ G.I) (U.obj (T.homology i)) := inferInstanceAs (Module.Finite (A ⧸ G.I) (T.homology i))
    have : IsScalarTower A (A ⧸ G.I) (U.obj (T.homology i)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite A (U.obj (T.homology i)) := Module.Finite.trans (A ⧸ G.I) _
    have := TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul (.of_isAdicComplete (I := G.I))
      (hPcomplete i) hsI (Module.Finite.of_injective j hj)
    have := Module.Finite.equiv (M := P.homology i) (e' i).symm.toLinearEquiv
    exact finite_module_pseudo _
  · intro i hbi
    obtain ⟨j, hj⟩ := reduction_homology_injection G.I s hs hr P hf i
    have hz := (Q.isZero_of_isLE b i hbi).of_iso (d' i)
    have hsub := ModuleCat.isZero_iff_subsingleton.mp hz
    have hbot := (hPcomplete i).eq_bot_of_le_pointwise_smul hsI (K := ⊤) (by
      intro x _
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact hj (hsub.elim _ _))
    apply IsZero.of_iso _ (e' i)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (Submodule.mem_bot A).mp (hbot ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule A _))) |>.trans
      ((Submodule.mem_bot A).mp (hbot ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule A _)))).symm⟩

/-- Over the complete base, every closed point factors through the special fibre,
so its Tor amplitude bounds also apply to the complex over the base. -/
private theorem perfect_of_pseudo_reduction (N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (hM : StacksDraft.PseudoCoherence.IsPseudoCoherent M)
    (hp : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    StacksDraft.Perfect.IsPerfect M := by
  obtain ⟨P, a, b, ha, hb, _, hproj, ⟨e⟩⟩ := hp
  have hc := StacksDraft.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u,0} M hM a b
  apply (hc.1.mpr (hc.2.mpr ?_)).1
  intro m i hi
  have := N.complete
  have hker : G.I ≤ RingHom.ker (algebraMap A m.asIdeal.ResidueField) := by
    rw [Ideal.ker_algebraMap_residueField]
    exact (IsAdicComplete.le_jacobson G.I).trans (Ring.jacobson_le_of_isMaximal m.asIdeal)
  let g := Ideal.Quotient.lift G.I (algebraMap A m.asIdeal.ResidueField) hker
  let F := ModuleCat.extendScalars.{u,u,u} g
  let D := totalDerivedExtensionScalars.{u,u,0} g
  have : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj g).isLeftAdjoint
  have (j : ℤ) : Projective (P.X j) := by
    have := hproj j
    infer_instance
  have hcomparison : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  let E : CochainComplex (ModuleCat.{u} m.asIdeal.ResidueField) ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have he : (totalDerivedExtensionScalars.{u,u,0} (algebraMap A m.asIdeal.ResidueField)).functor.obj M ≅
      DerivedCategory.Q.obj E := by
    rw [← Ideal.Quotient.lift_comp_mk G.I (algebraMap A m.asIdeal.ResidueField) hker]
    exact (totalDerivedExtensionScalarsComp.{u,0} (Ideal.Quotient.mk G.I) g).symm.app M ≪≫
      D.functor.mapIso e ≪≫ @asIso _ _ _ _ (D.comparison.app P) hcomparison
  have hzero : IsZero (E.homology i) := by
    rcases hi with hi | hi
    · have : E.IsStrictlyGE a := inferInstance
      exact E.isZero_of_isGE a i hi
    · have : E.IsStrictlyLE b := inferInstance
      exact E.isZero_of_isLE b i hi
  exact (StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology m.asIdeal M hM i).mpr
    (hzero.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso he ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app E))

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Over the normalized complete base, lift
perfectness of the derived special fibre of a derived complete complex. -/
private theorem perfect_of_complete_reduction (_N : Normalization G)
    (M : DerivedCategory (ModuleCat.{u} A)) (_ : _root_.IsDerivedComplete G.I M)
    (_ : StacksDraft.Perfect.IsPerfect ((derivedReduction G).obj M)) :
    StacksDraft.Perfect.IsPerfect M := by
  rename_i hc hp
  exact perfect_of_pseudo_reduction _N M (pseudo_of_complete_reduction _N M hc hp) hp

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. For smooth proper X the global prismatic
complex admits a bounded representative of finite projective A-modules. -/
theorem proper_perfect [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    StacksDraft.Perfect.IsPerfect (PrismaticOpen.RGamma f N) := by
  let _ := N.noetherian
  apply perfect_of_complete_reduction N _ (site_derivedComplete f N (finitePrecision_nilpotent N))
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨d⟩⟩ := proper_deRham_perfect f inferInstance
  exact ⟨P, a, b, ha, hb, hf, hp, ⟨globalComparison f N _hc ≪≫ d⟩⟩

section

private theorem perfect_homology_finite {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M : DerivedCategory (ModuleCat R)} (hp : StacksDraft.Perfect.IsPerfect M) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj M) := by
  obtain ⟨P, _, _, _, _, hfinite, _, ⟨e⟩⟩ := hp
  have := hfinite i
  have : IsNoetherian R (P.cycles i) :=
    isNoetherian_of_injective (P.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite R (P.homology i) :=
    Module.Finite.of_surjective (P.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let h := (DerivedCategory.homologyFunctor (ModuleCat R) i).mapIso e ≪≫ (DerivedCategory.homologyFunctorFactors _ i).app P
  exact Module.Finite.equiv (M := P.homology i) h.symm.toLinearEquiv

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Each individual cohomology module is finite over A. -/
theorem proper_finite [Smooth f] [IsProper f] (_hc : G.IsICrystalline) (i : ℤ) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (PrismaticOpen.RGamma f N)) := by
  let _ := N.noetherian
  exact perfect_homology_finite (proper_perfect f N _hc) i

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. Only finitely many integral cohomological degrees
of the prismatic global sections are nonzero. -/
theorem proper_finite_support [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    {i : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (PrismaticOpen.RGamma f N))}.Finite :=
  by
    obtain ⟨P, a, b, hGE, hLE, _, _, ⟨e⟩⟩ := proper_perfect f N _hc
    let _ := hGE
    let _ := hLE
    refine (Set.finite_Icc a b).subset ?_
    intro i hi
    have h (hz : IsZero (P.homology i)) : False :=
      hi (hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).app P))
    exact ⟨le_of_not_gt fun hlt => h (P.isZero_of_isGE a i hlt),
      le_of_not_gt fun hlt => h (P.isZero_of_isLE b i hlt)⟩

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. In particular, take the actual base change
of a smooth proper A-scheme to the closed fibre. -/
theorem proper_model {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of A)) [Smooth g] [IsProper g]
    (_hc : G.IsICrystalline) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk G.I))
    StacksDraft.Perfect.IsPerfect (PrismaticOpen.RGamma (pullback.snd g i) N) := by
  dsimp only
  exact proper_perfect _ N _hc

section Torus
open LaurentPolynomial
local notation "LQ" => LaurentPolynomial ℚ
local notation "LZ" => LaurentPolynomial ℤ

/-- Paper: Complete Example II.3.3.3.5, p. 181. The polynomial presentation of the rational
multiplicative group sends the two generators to t and its inverse. -/
@[expose] def torusEvaluation : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] LQ :=
  MvPolynomial.aeval (fun i => if i = 0 then T 1 else T (-1))

/-- Paper: Complete Example II.3.3.3.5, p. 181. The kernel of the rational torus presentation
is generated by xy−1. -/
theorem torus_kernel :
    RingHom.ker torusEvaluation.toRingHom =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1} := by
  let P := MvPolynomial (Fin 2) ℚ
  let x : P := MvPolynomial.X 0
  let y : P := MvPolynomial.X 1
  let I := Ideal.span {x * y - 1}
  let q := Ideal.Quotient.mkₐ ℚ I
  have hx : torusEvaluation x = T 1 := by
    simp only [x, torusEvaluation, MvPolynomial.aeval_X, ite_true]
  have hy : torusEvaluation y = T (-1) := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp only [y, torusEvaluation, MvPolynomial.aeval_X, ite_eq_right h]
  have hxy : q x * q y = 1 := by
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let v : (P ⧸ I)ˣ := ⟨q x, q y, hxy, (mul_comm _ _).trans hxy⟩
  let g : LQ →ₐ[ℚ] P ⧸ I :=
    { eval₂ (algebraMap ℚ (P ⧸ I)) v with commutes' := eval₂_C _ v }
  have hg : g.comp torusEvaluation = q := by
    apply MvPolynomial.algHom_ext
    rw [Fin.forall_fin_two]
    constructor
    · change g (torusEvaluation x) = q x
      rw [hx]
      exact (eval₂_T_n _ v 1).trans (pow_one _)
    · change g (torusEvaluation y) = q y
      rw [hy]
      exact (eval₂_T_neg_n _ v 1).trans (pow_one _)
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    have h := DFunLike.congr_fun hg p
    rw [← h]
    exact (congrArg g (RingHom.mem_ker.mp hp)).trans (map_zero g)
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    apply RingHom.mem_ker.mpr
    change torusEvaluation (x * y - 1) = 0
    rw [map_sub, map_mul, map_one, hx, hy, ← T_add]
    rw [show (1 : ℤ) + (-1) = 0 by decide, T_zero, sub_self]

/-- Paper: Complete Example II.3.3.3.5, p. 181. The polynomial homomorphism on positions in the rational torus example. -/
@[expose] def torusPositionMap {a b : SimplexCategory} (θ : a ⟶ b) :
    ModuleCat.of ℚ (MvPolynomial (Fin (a.len+1) × Fin 2) ℚ) ⟶
      ModuleCat.of ℚ (MvPolynomial (Fin (b.len+1) × Fin 2) ℚ) :=
  ModuleCat.ofHom (MvPolynomial.rename (R := ℚ)
    (fun i => (θ.toOrderHom i.1, i.2))).toLinearMap

/-- Paper: Complete Example II.3.3.3.5, p. 181. Identity on the positions fixes each polynomial. -/
theorem torusPositionMap_id (a : SimplexCategory) :
    torusPositionMap (𝟙 a) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact MvPolynomial.rename_id_apply p

/-- Paper: Complete Example II.3.3.3.5, p. 181. Renaming polynomial coordinates respects composition. -/
theorem torusPositionMap_comp {a b c : SimplexCategory} (g : a ⟶ b) (h : b ⟶ c) :
    torusPositionMap (g ≫ h) = torusPositionMap g ≫ torusPositionMap h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  let r : Fin (a.len + 1) × Fin 2 → Fin (b.len + 1) × Fin 2 :=
    fun i => (g.toOrderHom i.1, i.2)
  let s : Fin (b.len + 1) × Fin 2 → Fin (c.len + 1) × Fin 2 :=
    fun i => (h.toOrderHom i.1, i.2)
  change MvPolynomial.rename (s ∘ r) p =
    MvPolynomial.rename s (MvPolynomial.rename r p)
  exact (MvPolynomial.rename_rename r s p).symm

/-- Paper: Complete Example II.3.3.3.5, p. 181. The uncompleted rational diagram consists of
polynomial rings with two variables at each position. All simplicial operators
act by substitution in the positions. -/
@[expose] def torusAmitsur : SimplexCategory ⥤ ModuleCat.{0} ℚ where
  obj a := ModuleCat.of ℚ (MvPolynomial (Fin (a.len+1) × Fin 2) ℚ)
  map := torusPositionMap
  map_id := torusPositionMap_id
  map_comp := torusPositionMap_comp

/-- Paper: Complete Example II.3.3.3.5, p. 181. The two-variable algebra has the splitting
(x,y) ↦ (1,1) of its coefficient inclusion. -/
theorem torus_splitting :
    (MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ : Fin 2 => (1 : ℚ))).comp MvPolynomial.C =
      RingHom.id ℚ := by
  ext x
  exact MvPolynomial.eval₂Hom_C _ _ x

section
open AlgebraicTopology

private def torusDeleteFirstAlg (n : ℕ) :
    MvPolynomial (Fin (n + 2) × Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1) × Fin 2) ℚ :=
  MvPolynomial.aeval (fun i => Fin.cases 1 (fun j => MvPolynomial.X (j, i.2)) i.1)

private def torusDeleteFirst (n : ℕ) :
    torusAmitsur.obj (.mk (n + 1)) ⟶ torusAmitsur.obj (.mk n) :=
  ModuleCat.ofHom (torusDeleteFirstAlg n).toLinearMap

private theorem torusDeleteFirst_zero (n : ℕ) :
    CosimplicialObject.δ torusAmitsur 0 ≫ torusDeleteFirst n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  have h : (torusDeleteFirstAlg n).comp
      (MvPolynomial.rename (fun i => (i.1.succ, i.2))) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, torusDeleteFirstAlg,
      MvPolynomial.aeval_X, Fin.cases_succ, AlgHom.id_apply]
  exact congrArg AlgHom.toLinearMap h

private theorem torusDeleteFirst_succ (n : ℕ) (i : Fin (n + 2)) :
    CosimplicialObject.δ torusAmitsur i.succ ≫ torusDeleteFirst (n + 1) = torusDeleteFirst n ≫ CosimplicialObject.δ torusAmitsur i := by
  apply ModuleCat.hom_ext
  let f : Fin (n + 2) × Fin 2 → Fin (n + 3) × Fin 2 := fun j => (i.succ.succAbove j.1, j.2)
  let g : Fin (n + 1) × Fin 2 → Fin (n + 2) × Fin 2 := fun j => (i.succAbove j.1, j.2)
  have h : (torusDeleteFirstAlg (n + 1)).comp (MvPolynomial.rename f) =
      (MvPolynomial.rename g).comp (torusDeleteFirstAlg n) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [f, AlgHom.comp_apply, MvPolynomial.rename_X, torusDeleteFirstAlg,
        MvPolynomial.aeval_X, Fin.succ_succAbove_zero, Fin.cases_zero, map_one]
    · simp only [f, g, AlgHom.comp_apply, MvPolynomial.rename_X, torusDeleteFirstAlg,
        MvPolynomial.aeval_X, Fin.succ_succAbove_succ, Fin.cases_succ]
  exact congrArg AlgHom.toLinearMap h

private theorem torusContraction (n : ℕ) :
    torusDeleteFirst n ≫ AlternatingCofaceMapComplex.objD torusAmitsur n +
      AlternatingCofaceMapComplex.objD torusAmitsur (n + 1) ≫ torusDeleteFirst (n + 1) =
        𝟙 _ := by
  simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  rw [Fin.sum_univ_succ fun i : Fin (n + 3) =>
    (-1 : ℤ) ^ i.val • (CosimplicialObject.δ torusAmitsur i ≫ torusDeleteFirst (n + 1))]
  simp only [Fin.val_zero, pow_zero, one_zsmul, torusDeleteFirst_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, torusDeleteFirst_succ, Finset.sum_neg_distrib]
  abel

private theorem homotopyEquivOfContraction {D : Type*} [Category D] [Preadditive D]
    [HasZeroObject D] (K : CochainComplex D ℕ) (M : D)
    (ε : K.X 0 ⟶ M) (η : M ⟶ K.X 0) (s : ∀ n, K.X (n + 1) ⟶ K.X n)
    (hη : η ≫ K.d 0 1 = 0) (hsplit : η ≫ ε = 𝟙 M)
    (hz : K.d 0 1 ≫ s 0 + ε ≫ η = 𝟙 (K.X 0))
    (hs : ∀ n, K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ K.d n (n + 1) = 𝟙 _) :
    Nonempty (HomotopyEquiv K ((CochainComplex.single₀ D).obj M)) := by
  let p := (CochainComplex.toSingle₀Equiv K M).symm ε
  let q := (CochainComplex.fromSingle₀Equiv K M).symm ⟨η, hη⟩
  have hp : p.f 0 = ε := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hq : q.f 0 = η := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hinv : q ≫ p = 𝟙 _ := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hp, hq]
    exact hsplit
  let H : Homotopy (𝟙 K) (p ≫ q) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n + 1 => Pi.single (M := fun j => K.X (n + 1) ⟶ K.X j) n (s n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n =>
          exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hp, hq,
            Pi.single_eq_same, add_zero] using hz.symm
        | succ n =>
          have hpn : p.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, hpn, zero_comp,
            Pi.single_eq_same, add_zero] using (hs n).symm }
  exact ⟨⟨p, q, H.symm, Homotopy.ofEq hinv⟩⟩

private theorem torusAmitsurHomotopy :
    Nonempty (HomotopyEquiv ((alternatingCofaceMapComplex _).obj torusAmitsur)
      ((CochainComplex.single₀ _).obj (ModuleCat.of ℚ ℚ))) := by
  let K := (alternatingCofaceMapComplex _).obj torusAmitsur
  let M := ModuleCat.of ℚ ℚ
  let P := MvPolynomial (Fin 1 × Fin 2) ℚ
  let ev : P →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => 1)
  let inc : ℚ →ₐ[ℚ] P := Algebra.ofId ℚ P
  let ε : torusAmitsur.obj (.mk 0) ⟶ M := ModuleCat.ofHom ev.toLinearMap
  let η : M ⟶ torusAmitsur.obj (.mk 0) := ModuleCat.ofHom inc.toLinearMap
  have hd (n : ℕ) : K.d n (n + 1) = AlternatingCofaceMapComplex.objD torusAmitsur n :=
    CochainComplex.of_d (fun k => torusAmitsur.obj (.mk k)) _ n
  have hd0 : K.d 0 1 = CosimplicialObject.δ torusAmitsur (0 : Fin 2) - CosimplicialObject.δ torusAmitsur (1 : Fin 2) := by
    rw [hd, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      sub_eq_add_neg]
    rfl
  have hη : η ≫ K.d 0 1 = 0 := by
    rw [hd0]
    change η ≫ (CosimplicialObject.δ torusAmitsur (0 : Fin 2) -
      CosimplicialObject.δ torusAmitsur (1 : Fin 2)) = 0
    rw [Preadditive.comp_sub]
    apply sub_eq_zero.mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change MvPolynomial.rename _ (MvPolynomial.C r) = MvPolynomial.rename _ (MvPolynomial.C r)
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
  have hsplit : η ≫ ε = 𝟙 _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun r => MvPolynomial.aeval_C _ r
  have hlast : CosimplicialObject.δ torusAmitsur (1 : Fin 2) ≫ torusDeleteFirst 0 = ε ≫ η := by
    apply ModuleCat.hom_ext
    have h : (torusDeleteFirstAlg 0).comp
        (MvPolynomial.rename (fun i : Fin 1 × Fin 2 => ((0 : Fin 2), i.2))) = inc.comp ev := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [inc, ev, torusDeleteFirstAlg, AlgHom.comp_apply, MvPolynomial.rename_X,
        MvPolynomial.aeval_X, Fin.cases_zero, map_one]
    have ht := congrArg AlgHom.toLinearMap h
    change (torusAmitsur.map (SimplexCategory.δ (1 : Fin 2)) ≫ torusDeleteFirst 0).hom = _
    rw [SimplexCategory.δ_one_eq_const]
    exact ht
  refine homotopyEquivOfContraction K M ε η torusDeleteFirst hη hsplit ?_ ?_
  · rw [hd0]
    change (CosimplicialObject.δ torusAmitsur (0 : Fin 2) -
      CosimplicialObject.δ torusAmitsur (1 : Fin 2)) ≫ torusDeleteFirst 0 + ε ≫ η = 𝟙 _
    rw [Preadditive.sub_comp, torusDeleteFirst_zero, hlast, sub_add_cancel]
  · intro n
    rw [hd, hd]
    exact (add_comm _ _).trans (torusContraction n)

end

/-- Paper: Complete Example II.3.3.3.5, p. 181. Before completion the alternating coface
complex of the split polynomial Amitsur diagram represents ℚ in degree zero. -/
theorem torus_before_completion :
    Nonempty (DerivedCategory.Q.obj
      (((AlgebraicTopology.alternatingCofaceMapComplex _).obj torusAmitsur).extend
        ComplexShape.embeddingUpNat) ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) := by
  obtain ⟨h⟩ := torusAmitsurHomotopy
  let e := ComplexShape.embeddingUpNat
  let F := e.extendHomotopyFunctor (ModuleCat.{0} ℚ) ⋙ DerivedCategory.Qh
  let Q := DerivedCategory.quotientCompQhIso (ModuleCat.{0} ℚ)
  let s := HomologicalComplex.extendSingleIso e (ModuleCat.of ℚ ℚ) 0 0 rfl
  exact ⟨(Q.app _).symm ≪≫ F.mapIso (HomotopyCategory.isoOfHomotopyEquiv h) ≪≫
    Q.app _ ≪≫ DerivedCategory.Q.mapIso s⟩

/-- Paper: Complete Example II.3.3.3.5, p. 181. In the logarithmic basis, differentiation of
a Laurent polynomial multiplies the coefficient of weight j by j. -/
@[expose] def torusLogDifferential (R : Type*) [CommRing R] : LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
  Finsupp.lsum R (fun j : ℤ =>
    (LinearMap.id.smulRight (LaurentPolynomial.T j : LaurentPolynomial R)).comp
      ((j : R) • LinearMap.id)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

section

private theorem torusLogDifferential_T {R : Type*} [CommRing R] (j : ℤ) :
    torusLogDifferential R (T j) = (j : R) • (T j : LaurentPolynomial R) := by
  have h : AddMonoidAlgebra.coeffLinearEquiv R (T j : LaurentPolynomial R) =
      Finsupp.single j 1 := rfl
  simp only [torusLogDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    smul_eq_mul, mul_one]

private theorem torusLogDifferential_coeff {R : Type*} [CommRing R]
    (x : LaurentPolynomial R) (j : ℤ) :
    (torusLogDifferential R x).coeff j = (j : R) * x.coeff j := by
  induction x using AddMonoidAlgebra.induction_on with
  | of i =>
    change (torusLogDifferential R (T i)).coeff j = (j : R) * (T i : LaurentPolynomial R).coeff j
    rw [torusLogDifferential_T, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst i
      rfl
    · simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right h, mul_zero]
  | add x y hx hy =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, hx, hy]
  | smul r x hx =>
    simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx, mul_left_comm]

end

/-- Paper: Complete Example II.3.3.3.5, p. 181. The coefficient of t⁻¹dt in any derivative is
zero. Thus dlog(t), the weight-zero basis element, gives a nonzero rational class. -/
theorem torus_dlog_nonzero :
    (∀ x : LQ, (torusLogDifferential ℚ x).coeff 0 = 0) ∧
    (LinearMap.range (torusLogDifferential ℚ)).mkQ (T 0) ≠ 0 := by
  have h (x : LQ) : (torusLogDifferential ℚ x).coeff 0 = 0 := by
    rw [torusLogDifferential_coeff, Int.cast_zero, zero_mul]
  refine ⟨h, fun hz => ?_⟩
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨x, hx⟩ := hm
  have hf := (congrArg (fun y : LQ => y.coeff 0) hx).symm.trans (h x)
  exact one_ne_zero (α := ℚ) (by simpa only [T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] using hf)

/-- Paper: Complete Example II.3.3.3.5, p. 181. In integral weight two it is the specific
form t² dlog(t) whose class has exact additive order two. -/
theorem torus_weight_two :
    addOrderOf ((LinearMap.range (torusLogDifferential ℤ)).mkQ (T 2)) = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D := torusLogDifferential ℤ
  let Q := LinearMap.range D
  apply addOrderOf_eq_prime
  · change 2 • Q.mkQ (T 2) = 0
    rw [← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨T 2, ?_⟩
    change torusLogDifferential ℤ (T 2) = 2 • (T 2 : LZ)
    rw [torusLogDifferential_T, ← natCast_zsmul]
    rfl
  · intro hz
    have hm : (T 2 : LZ) ∈ Q := (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨x, hx⟩ := hm
    have h : (torusLogDifferential ℤ x).coeff 2 = 1 :=
      (congrArg (fun y : LZ => y.coeff 2) hx).trans (Finsupp.single_eq_same (a := 2) (b := 1))
    rw [torusLogDifferential_coeff] at h
    have h' : (2 : ℤ) * x.coeff 2 = 1 := h
    omega

section
open scoped nonZeroDivisors TensorProduct

private theorem rationalEnvelope_bijective {G : GlobalPrism ℚ} (N : Normalization G)
    (hI : G.I = ⊥) {P : Type*} [CommRing P] [Algebra ℚ P]
    (L : LambdaAlgebra G P) (K : Ideal P) :
    Function.Bijective (algebraMap P (N.envelope L K)) := by
  have hden : N.denoms ≤ IsUnit.submonoid ℚ := by
    apply sup_le
    · rintro _ ⟨z, hz, rfl⟩
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
    · apply Submonoid.closure_le.mpr
      rintro _ ⟨⟨p, j⟩, rfl⟩
      exact isUnit_iff_ne_zero.mpr (N.denom_regular p j).ne_zero
  have hall : N.allDenoms P ≤ IsUnit.submonoid P := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hden hx).map (algebraMap ℚ P)
  let e := IsLocalization.atUnits P (N.allDenoms P) (S := Localization (N.allDenoms P)) hall
  have hloc : Function.Bijective (algebraMap P (Localization (N.allDenoms P))) := e.bijective
  have hfrac : Function.Bijective (algebraMap P (N.fractions L K)) := by
    refine ⟨fun _ _ h => hloc.1 (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨p, hp⟩ := hloc.2 x.val
    exact ⟨p, Subtype.ext hp⟩
  have hzero : N.fractionIdeal L K = ⊥ := by
    rw [Normalization.fractionIdeal, hI, Ideal.map_bot, Ideal.map_bot]
  let _ : IsAdicComplete (N.fractionIdeal L K) (N.fractions L K) := by
    rw [hzero]
    infer_instance
  exact (AdicCompletion.of_bijective _ _).comp hfrac

private theorem rationalTensorIncludeRight_injective {B : Type*} [CommRing B] [Algebra ℚ B] :
    Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B) := by
  let f := IsScalarTower.toAlgHom ℤ ℚ B
  let g := AlgHom.id ℤ B
  let h : ∀ x y, Commute (f x) (g y) := fun _ _ => Commute.all _ _
  have hcomp := Algebra.TensorProduct.lift_comp_includeRight' f g h
  exact (show Function.LeftInverse (Algebra.TensorProduct.lift f g h)
    (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B) from
      fun b => DFunLike.congr_fun hcomp b).injective

private theorem rationalChart_comap_precision {G : GlobalPrism ℚ} (N : Normalization G)
    (hI : G.I = ⊥) {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (ℚ ⧸ G.I))}
    (C : DiagonalChart f) (a : ℕ) (r : ℕ+) :
    (C.precisionIdeal a N r r).comap (C.polynomialMap a N) = C.kernel a ^ r.val := by
  have hfac : IsUnit (N.factorialGenerator r.val) := by
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ (N.denom_regular i.1 i.2).ne_zero
  have hw : C.weightedIdeal a N r = C.orderIdeal a N r := by
    rw [C.weightedIdeal_generator, Ideal.span_singleton_eq_top.mpr (hfac.map (algebraMap ℚ _)),
      Ideal.top_mul]
  have hi : G.I ^ r.val = ⊥ := by rw [hI, Ideal.zero_eq_bot.symm, zero_pow r.ne_zero]
  have hj : (C.rationalJet a N r).comp (C.polynomialMap a N) = C.polynomialJet a r :=
    (C.jet_exists a N r).exists.choose_spec
  rw [DiagonalChart.precisionIdeal, hi, Ideal.map_bot, bot_sup_eq, hw, DiagonalChart.orderIdeal,
    RingHom.comap_ker, hj]
  ext p
  let ι : (MvPolynomial (Fin (a + 1) × C.V) ℚ ⧸ C.kernel a ^ r.val) →ₐ[ℤ] ℚ ⊗[ℤ] _ :=
    Algebra.TensorProduct.includeRight
  change ι (Ideal.Quotient.mk (C.kernel a ^ r.val) p) = 0 ↔ _
  rw [← ι.map_zero]
  exact rationalTensorIncludeRight_injective.eq_iff.trans Ideal.Quotient.eq_zero_iff_mem

private def adicPowerSystem {P : Type*} [CommRing P] (K : Ideal P) : System P where
  level n := K ^ n • ⊤
  anti m n h := by
    simp only [smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right h

private def adicPowerSystemEquiv {P : Type*} [CommRing P] (K : Ideal P) :
    (adicPowerSystem K).limit ≃+* AdicCompletion K P := by
  let F := adicPowerSystem K
  have hstep {m n : ℕ} (h : m ≤ n) (z : P ⧸ F.level n) :
      AdicCompletion.transitionMap K P h z = Ideal.Quotient.factor (F.anti h) z := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  refine
    { toFun := fun x => ⟨x.val, fun h => (hstep h _).trans (F.compat x h)⟩
      invFun := fun x => ⟨x.val, ?_⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => AdicCompletion.ext fun _ => rfl
      map_add' := fun x y => AdicCompletion.ext fun _ => rfl
      map_mul' := fun x y => AdicCompletion.ext fun _ => rfl }
  exact TauCeti.mem_ringTowerLimit.mpr fun n =>
    (hstep (Nat.le_succ n) _).symm.trans (x.property (Nat.le_succ n))

private theorem completion_of_shiftedPowers {P E : Type*} [CommRing P] [CommRing E]
    (K : Ideal P) (F : System E) (e : P ≃+* E)
    (h : ∀ n, (F.level n).comap e = K ^ (n + 1)) :
    ∃ g : F.limit ≃+* AdicCompletion K P,
      ∀ p, g (F.of (e p)) = algebraMap P (AdicCompletion K P) p := by
  let T := adicPowerSystem K
  have hT (n : ℕ) : T.level n = K ^ n := (smul_eq_mul _ _).trans (Ideal.mul_top _)
  have hforward (n : ℕ) : T.level (n + 1) ≤ (F.level n).comap e.toRingHom := by
    rw [hT]
    exact (h n).ge
  have hback (n : ℕ) : F.level n ≤ (T.level n).comap e.symm.toRingHom := by
    intro x hx
    have hmem : e.symm x ∈ (F.level n).comap e := by
      change e (e.symm x) ∈ F.level n
      rwa [e.apply_symm_apply]
    rw [h n] at hmem
    change e.symm x ∈ T.level n
    rw [hT]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) hmem
  let toF := T.map F e.toRingHom Nat.succ (fun _ _ le => Nat.succ_le_succ le) hforward
  let fromF := F.map T e.symm.toRingHom id monotone_id hback
  have hl : fromF.comp toF = RingHom.id T.limit := by
    ext x : 1
    apply Subtype.ext
    funext n
    change Ideal.quotientMap (T.level n) e.symm.toRingHom (hback n)
      (Ideal.quotientMap (F.level n) e.toRingHom (hforward n) (x.val (n + 1))) = x.val n
    rw [← T.compat x (Nat.le_succ n)]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    rw [← hp, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    exact congrArg (Ideal.Quotient.mk (T.level n)) (e.symm_apply_apply p)
  have hr : toF.comp fromF = RingHom.id F.limit := by
    ext x : 1
    apply Subtype.ext
    funext n
    change Ideal.quotientMap (F.level n) e.toRingHom (hforward n)
      (Ideal.quotientMap (T.level (n + 1)) e.symm.toRingHom (hback (n + 1)) (x.val (n + 1))) = x.val n
    rw [← F.compat x (Nat.le_succ n)]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    rw [← hp, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    exact congrArg (Ideal.Quotient.mk (F.level n)) (e.apply_symm_apply p)
  refine ⟨(RingEquiv.ofRingHom fromF toF hl hr).trans (adicPowerSystemEquiv K), fun p => ?_⟩
  apply AdicCompletion.ext
  intro n
  have hleft : ((adicPowerSystemEquiv K) (fromF (F.of (e p)))).val n =
      (fromF (F.of (e p))).val n := rfl
  have hright : (algebraMap P (AdicCompletion K P) p).val n =
      Ideal.Quotient.mk (T.level n) p := rfl
  have hmid : (fromF (F.of (e p))).val n = Ideal.Quotient.mk (T.level n) p :=
    (Ideal.quotientMap_mk).trans (congrArg (Ideal.Quotient.mk (T.level n)) (e.symm_apply_apply p))
  exact hleft.trans (hmid.trans hright.symm)

end

/-- Paper: Complete Example II.3.3.3.5, p. 181. Over the rational zero-ideal base the
uncompleted envelope is the polynomial algebra. Factorial completion is ordinary
formal completion along the full diagonal ideal, with its polynomial map. -/
theorem rational_formal_completion {G : GlobalPrism ℚ} (N : Normalization G)
    (hI : G.I = ⊥) {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (ℚ ⧸ G.I))}
    [Smooth f] (C : DiagonalChart f) (a : ℕ) :
    Function.Bijective (C.polynomialMap a N) ∧
    ∃ e : C.completedEnvelope a N ≃+* AdicCompletion (C.kernel a) (MvPolynomial (Fin (a+1) × C.V) ℚ),
      ∀ p, e ((C.precisionSystem a N).of (C.polynomialMap a N p)) =
        algebraMap _ (AdicCompletion (C.kernel a) (MvPolynomial (Fin (a+1) × C.V) ℚ)) p := by
  have hb : Function.Bijective (C.polynomialMap a N) :=
    rationalEnvelope_bijective N hI (C.polynomialLambda a N) (C.kernel a)
  refine ⟨hb, ?_⟩
  exact completion_of_shiftedPowers (C.kernel a) (C.precisionSystem a N)
    (RingEquiv.ofBijective (C.polynomialMap a N) hb)
    (fun n => rationalChart_comap_precision N hI C a n.succPNat)

section
open TauCeti PreLambdaStructure MvPolynomial
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem binomialIdentities (n m : ℕ) (x y : ℚ) :
    let L := binomial ℚ
    (L.lambda n (x * y) = aeval (Sum.elim (fun i => L.lambda (i+1) x)
      (fun i => L.lambda (i+1) y)) (lambdaProductPoly n)) ∧
    (L.lambda n (L.lambda m x) =
      aeval (fun i => L.lambda (i+1) x) (lambdaIterationPoly n m)) := by
  let P := MvPolynomial (Fin 2) ℚ
  let : Algebra ℤ P := Ring.toIntAlgebra P
  let L := binomial P
  let X₀ := (X 0 : P)
  let X₁ := (X 1 : P)
  let c := Int.castRingHom ℚ
  have hpoly (F H : P) (h : ∀ a b : ℤ, eval ![c a, c b] F = eval ![c a, c b] H) : F = H := by
    apply MvPolynomial.funext_set (fun _ => Set.range c)
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := ℚ)))
    intro z hz
    obtain ⟨a, ha⟩ := hz 0 trivial
    obtain ⟨b, hb⟩ := hz 1 trivial
    have he : z = ![c a, c b] := by
      funext i
      fin_cases i
      · exact ha.symm
      · exact hb.symm
    exact he ▸ h a b
  let ev (a b : ℚ) := binomialHom (eval ![a,b] : P →+* ℚ)
  let inc := binomialHom c
  have hev (a b : ℚ) : ⇑(ev a b) = eval ![a,b] := coe_binomialHom _
  have hX (a b : ℚ) : ev a b X₀ = a ∧ ev a b X₁ = b := by
    rw [hev]
    exact ⟨eval_X (f := ![a,b]) 0, eval_X (f := ![a,b]) 1⟩
  constructor
  · have hp : L.lambda n (X₀ * X₁) = aeval (Sum.elim (fun i => L.lambda (i+1) X₀)
        (fun i => L.lambda (i+1) X₁)) (lambdaProductPoly n) := by
      apply hpoly
      intro a b
      rw [← hev]
      rw [PreLambdaHom.map_lambda, map_mul, (ev (c a) (c b)).map_aeval_lambda_sumElim X₀ X₁ (lambdaProductPoly n),
        (hX _ _).1, (hX _ _).2]
      have h := congrArg inc (isSpecial_binomial_int.lambda_mul n a b)
      rw [PreLambdaHom.map_lambda, map_mul, inc.map_aeval_lambda_sumElim a b (lambdaProductPoly n)] at h
      simpa only [inc, coe_binomialHom] using h
    have h := congrArg (ev x y) hp
    rwa [PreLambdaHom.map_lambda, map_mul, (ev x y).map_aeval_lambda_sumElim X₀ X₁ (lambdaProductPoly n),
      (hX _ _).1, (hX _ _).2] at h
  · have hp : L.lambda n (L.lambda m X₀) =
        aeval (fun i => L.lambda (i+1) X₀) (lambdaIterationPoly n m) := by
      apply hpoly
      intro a b
      rw [← hev]
      rw [PreLambdaHom.map_lambda, PreLambdaHom.map_lambda, (ev (c a) (c b)).map_aeval_lambda X₀ (lambdaIterationPoly n m),
        (hX _ _).1]
      have h := congrArg inc (isSpecial_binomial_int.lambda_lambda n m a)
      rw [PreLambdaHom.map_lambda, PreLambdaHom.map_lambda, inc.map_aeval_lambda a (lambdaIterationPoly n m)] at h
      simpa only [inc, coe_binomialHom] using h
    have h := congrArg (ev x y) hp
    rwa [PreLambdaHom.map_lambda, PreLambdaHom.map_lambda, (ev x y).map_aeval_lambda X₀ (lambdaIterationPoly n m),
      (hX _ _).1] at h


/-- Paper: Complete Example II.3.3.3.5, p. 181. The binomial operations on ℚ give a normalized
zero-ideal prism with Jₚ equal to the unit ideal at every prime. -/
private theorem rationalPrism_exists :
    ∃ (G : GlobalPrism ℚ) (_ : Normalization G), G.I = ⊥ ∧ G.IsICrystalline := by
  have hs : (binomial ℚ).IsSpecial :=
    ⟨isLine_binomial_one, fun n x y => (binomialIdentities n 0 x y).1,
      fun n m x => (binomialIdentities n m x 0).2⟩
  have htop (p : Nat.Primes) : Ideal.span {(p.val : ℚ)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero))
  let G : GlobalPrism ℚ :=
    { lambda := binomial ℚ
      special := hs
      I := ⊥
      J := fun _ => ⊤
      locallyPrincipal := ⟨{1}, by simp, fun x _ => by rw [Ideal.map_bot]; infer_instance⟩
      complete := by
        intro a ha
        obtain rfl : a = 0 := ha
        apply isDerivedCompleteAt_of_isNilpotent
        simp only [zero_smul, IsNilpotent.zero]
      cartier := fun _ => Module.Invertible.congr (Submodule.topEquiv (R := ℚ) (M := ℚ)).symm
      map_I_le := fun _ => le_top
      le_radical := fun p => by
        rw [htop p, top_sup_eq, Ideal.radical_top]
      prime_mem := fun _ => Submodule.mem_sup_left trivial }
  let e := RingEquiv.quotientBot ℚ
  let N : Normalization G :=
    { bounded := fun p => ⟨0, fun _ _ => Subsingleton.elim _ _⟩
      noetherian := inferInstance
      complete := inferInstanceAs (IsAdicComplete (⊥ : Ideal ℚ) ℚ)
      principal := Or.inl rfl
      torsionFree := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
      adams_I := fun _ _ => by rw [show G.I = ⊥ from rfl, Ideal.map_bot]
      d := fun p => p.val
      generates := htop
      residue := fun p => map_natCast (Ideal.Quotient.mk _) _ }
  refine ⟨G, N, rfl, fun r _ => Set.finite_empty.subset ?_⟩
  intro p hp
  exact False.elim (hp (by simp only [htop p, top_sup_eq, le_top]))

end

section

private def torusWeights : LZ ≃ₗ[ℤ] Π₀ (_ : ℤ), ℤ :=
  AddMonoidAlgebra.coeffLinearEquiv ℤ ≪≫ₗ finsuppLequivDFinsupp ℤ

private def weightResidues : LZ →ₗ[ℤ] ⨁ j : ℤ, ZMod j.natAbs :=
  (DFinsupp.mapRange.linearMap fun j : ℤ => (Int.castAddHom (ZMod j.natAbs)).toIntLinearMap)
    ∘ₗ torusWeights.toLinearMap

private theorem weightResidues_surjective : Function.Surjective weightResidues := by
  intro y
  let m := DFinsupp.mapRange.linearMap fun j : ℤ => (Int.castAddHom (ZMod j.natAbs)).toIntLinearMap
  have hy : y ∈ LinearMap.range m := by
    rw [DFinsupp.range_mapRangeLinearMap]
    exact fun j _ => ZMod.intCast_surjective (y j)
  obtain ⟨z, hz⟩ := hy
  exact ⟨torusWeights.symm z, (congrArg m (torusWeights.apply_symm_apply z)).trans hz⟩

private theorem weightResidues_ker : LinearMap.ker weightResidues =
    LinearMap.range (torusLogDifferential ℤ) := by
  ext x
  have hcoord (j : ℤ) : (weightResidues x) j = ((x.coeff j : ℤ) : ZMod j.natAbs) := rfl
  constructor
  · intro hx
    have hdiv (j : ℤ) : j ∣ x.coeff j := by
      have hz := congrArg (fun y : ⨁ k : ℤ, ZMod k.natAbs => y j) (LinearMap.mem_ker.mp hx)
      rw [hcoord, DFinsupp.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      simpa only [Int.natCast_natAbs, abs_dvd] using hz
    let m := DFinsupp.mapRange.linearMap (fun j : ℤ => j • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    have hm : torusWeights x ∈ LinearMap.range m := by
      rw [DFinsupp.range_mapRangeLinearMap]
      intro j _
      obtain ⟨z, hz⟩ := hdiv j
      exact ⟨z, (show j * z = x.coeff j from hz.symm)⟩
    obtain ⟨z, hz⟩ := hm
    refine ⟨torusWeights.symm z, ?_⟩
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [torusLogDifferential_coeff]
    have hz' := DFunLike.congr_fun (torusWeights.apply_symm_apply z) j
    change (torusWeights.symm z).coeff j = z j at hz'
    rw [Int.cast_id, hz']
    exact DFunLike.congr_fun hz j
  · rintro ⟨y, rfl⟩
    apply DFinsupp.ext
    intro j
    rw [hcoord, torusLogDifferential_coeff, DFinsupp.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd, Int.cast_id]
    exact dvd_mul_right _ _

/-- Paper: Complete Example II.3.3.3.5, p. 181. Separate weight zero from the integral
logarithmic derivative and reduce each nonzero weight j modulo |j|. -/
private def torusWeightDecomposition :
    (LZ ⧸ LinearMap.range (torusLogDifferential ℤ)) ≃+
      ℤ × (⨁ j : {i : ℤ // i ≠ 0}, ZMod j.val.natAbs) := by
  let W := fun j : ℤ => ZMod j.natAbs
  let e := Equiv.optionSubtypeNe (0 : ℤ)
  refine (Submodule.quotEquivOfEq _ _ weightResidues_ker.symm).toAddEquiv.trans
    ((weightResidues.quotKerEquivOfSurjective weightResidues_surjective).toAddEquiv.trans
      ((DirectSum.equivCongrLeft (β := W) e.symm).trans (DirectSum.addEquivProdDirectSum.trans ?_)))
  exact AddEquiv.prodCongr (AddEquiv.refl ℤ)
    (DirectSum.congrAddEquiv fun j => AddEquiv.refl (ZMod j.val.natAbs))

private theorem weightResidues_not_finite : ¬ Module.Finite ℤ (⨁ j : ℤ, ZMod j.natAbs) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := h.fg_top
  let t := s.biUnion (fun x => x.support)
  let n := t.sup Int.natAbs + 2
  let j : ℤ := n
  have hj : j ∉ t := by
    intro hj
    have hle := Finset.le_sup (f := Int.natAbs) hj
    change n ≤ t.sup Int.natAbs at hle
    omega
  let proj := DFinsupp.lapply (R := ℤ) (M := fun k : ℤ => ZMod k.natAbs) j
  have hz : Submodule.span ℤ (s : Set (⨁ k : ℤ, ZMod k.natAbs)) ≤ LinearMap.ker proj := by
    apply Submodule.span_le.mpr
    intro x hx
    exact DFinsupp.notMem_support_iff.mp fun h => hj (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  have hsingle := hz (hs ▸ (Submodule.mem_top : DFinsupp.single j (1 : ZMod j.natAbs) ∈ ⊤))
  change (DFinsupp.single (β := fun k : ℤ => ZMod k.natAbs) j (1 : ZMod j.natAbs)) j = 0 at hsingle
  rw [DFinsupp.single_eq_same] at hsingle
  have : Fact (1 < j.natAbs) := ⟨show 1 < t.sup Int.natAbs + 2 by omega⟩
  exact one_ne_zero hsingle

private theorem torus_smooth_of_equiv {S R : Type} [CommRing S] [CommRing R] (e : S ≃+* R) :
    Smooth (Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp
      e.toRingHom))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  apply (RingHom.Smooth.of_bijective e.bijective).comp
  change (algebraMap R (LaurentPolynomial R)).Smooth
  rw [RingHom.smooth_algebraMap]
  let : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  have : Algebra.Smooth R (Polynomial R) :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  have : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  exact Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)

private theorem integral_fibre_not_perfect {R : Type} [CommRing R] (e : R ≃+* ℤ)
    (M : DerivedCategory (ModuleCat.{0} R))
    (k : ((DerivedCategory.homologyFunctor (ModuleCat R) 1).obj M) ≃+
      (LZ ⧸ LinearMap.range (torusLogDifferential ℤ))) : ¬ StacksDraft.Perfect.IsPerfect M := by
  intro hp
  let H := (DerivedCategory.homologyFunctor (ModuleCat R) 1).obj M
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv ℤ e.symm
  have : Module.Finite ℤ R := Module.Finite.equiv e.symm.toAddEquiv.toIntLinearEquiv
  have : Module.Finite R H := perfect_homology_finite hp 1
  have : Module.Finite ℤ H := Module.Finite.trans R H
  let q := Submodule.quotEquivOfEq _ _ weightResidues_ker.symm ≪≫ₗ
    weightResidues.quotKerEquivOfSurjective weightResidues_surjective
  exact weightResidues_not_finite (Module.Finite.equiv (k.toIntLinearEquiv ≪≫ₗ q))

end

section
private theorem zeroReductionHomology {G : GlobalPrism ℚ} (hI : G.I = ⊥)
    (M : DerivedCategory (ModuleCat.{0} ℚ)) (i : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat ℚ) i).obj M) ≃+
      ((DerivedCategory.homologyFunctor (ModuleCat (ℚ ⧸ G.I)) i).obj ((derivedReduction G).obj M))) := by
  let q := Ideal.Quotient.mk G.I
  have hq : Function.Bijective q := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    dsimp only [q]
    rw [hI]
    exact (RingEquiv.quotientBot ℚ).symm.injective
  let eqv := RingEquiv.ofBijective q hq
  let F := ModuleCat.extendScalars q
  let U := ModuleCat.restrictScalars q
  let adj := ModuleCat.extendRestrictScalarsAdj q
  have : U.IsEquivalence := inferInstanceAs ((ModuleCat.restrictScalars eqv.toRingHom).IsEquivalence)
  have : F.IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} q
  obtain ⟨P, hP, ⟨k⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative M
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat _ hP
  let H := DerivedCategory.homologyFunctor (ModuleCat ℚ) i
  let H' := DerivedCategory.homologyFunctor (ModuleCat (ℚ ⧸ G.I)) i
  let b : H'.obj (D.functor.obj M) ≅ F.obj (H.obj M) :=
    H'.mapIso ((D.functor.mapIso k).symm ≪≫ asIso (D.comparison.app P)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫ (P.sc i).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors _ i).symm.app _ ≪≫ H.mapIso k)
  let a := asIso (adj.unit.app (H.obj M))
  exact ⟨a.toLinearEquiv.toAddEquiv.trans b.symm.toLinearEquiv.toAddEquiv⟩
end

section
/-- A difference of two coordinates survives modulo the square of an evaluation
kernel. Its partial derivative is 1, and differentiating the square lands in the kernel. -/
private theorem coordinate_difference {σ R : Type} [CommRing R] [Nontrivial R]
    (φ : MvPolynomial σ ℚ →+* R) {i j : σ} (hne : j ≠ i) :
    MvPolynomial.X i - MvPolynomial.X j ∉ RingHom.ker φ ^ 2 := by
  let d := MvPolynomial.pderiv (R := ℚ) i
  intro h
  rw [pow_two] at h
  have hz : d (MvPolynomial.X i - MvPolynomial.X j) ∈ RingHom.ker φ :=
    Submodule.mul_induction_on h (fun x hx y hy => by
      change d (x*y) ∈ _
      rw [MvPolynomial.pderiv_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hx)) (fun x y hx hy => by
        rw [map_add]; exact add_mem hx hy)
  change φ (MvPolynomial.pderiv i (MvPolynomial.X i - MvPolynomial.X j)) = 0 at hz
  rw [map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne, sub_zero, map_one] at hz
  exact one_ne_zero hz

variable {G : GlobalPrism ℚ} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (ℚ ⧸ G.I))}
    [Smooth f] (C : DiagonalChart f) (N : Normalization G)
private theorem rational_cofaces [Nontrivial Γ(X, C.U)] (v : C.V)
    (hprec : (C.precisionIdeal 1 N 2 2).comap (C.polynomialMap 1 N) = C.kernel 1 ^ 2) :
    DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 0)
        (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ≠
      DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 1)
        (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) := by
  let x : MvPolynomial (Fin 1 × C.V) ℚ := MvPolynomial.X (0,v)
  let z := Ideal.Quotient.mk (C.precisionIdeal 0 N 2 2) (C.polynomialMap 0 N x)
  let w : C.V := ⟨(X.presheaf.map (homOfLE C.refines_refl.subset).op) v.val, C.refines_refl.members _ v.property⟩
  let k := Ideal.Quotient.mk (C.precisionIdeal 1 N 2 2)
  have hmap (i : Fin 2) : DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ i)
        (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) z =
      k (C.polynomialMap 1 N (MvPolynomial.X (i.succAbove 0, w))) := by
    have h := DFunLike.congr_fun (DiagonalChart.envelopeMap_exists N C.refines_refl (SimplexCategory.δ i)).exists.choose_spec x
    refine Ideal.quotientMap_mk.trans (congrArg k (h.trans ?_))
    apply congrArg (C.polynomialMap 1 N)
    exact MvPolynomial.rename_X _ _
  intro heq
  have h := (hmap 0).symm.trans ((DFunLike.congr_fun heq z).trans (hmap 1))
  have hmem := Ideal.Quotient.eq.mp h
  rw [← map_sub] at hmem
  have hk : MvPolynomial.X ((1 : Fin 2), w) - MvPolynomial.X (0,w) ∈ C.kernel 1 ^ 2 := by
    rw [← hprec]
    exact hmem
  exact coordinate_difference (C.evaluation 1) (fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)) hk

private theorem weighted_ne_extremes [Nontrivial Γ(X, C.U)] (hI : G.I = ⊥)
    (hK : C.kernel 0 ≠ ⊥) : C.weightedIdeal 0 N 1 ≠ ⊥ ∧ C.weightedIdeal 0 N 1 ≠ ⊤ := by
  have he : (C.weightedIdeal 0 N 1).comap (C.polynomialMap 0 N) = C.kernel 0 := by
    simpa only [DiagonalChart.precisionIdeal, PNat.val_ofNat, pow_one, hI, Ideal.map_bot, bot_sup_eq]
      using rationalChart_comap_precision N hI C 0 1
  constructor
  · intro h
    rw [h, Ideal.comap_bot_of_injective _ (rational_formal_completion N hI C 0).1.injective] at he
    exact hK he.symm
  · intro h
    rw [h, Ideal.comap_top] at he
    exact RingHom.ker_ne_top (C.evaluation 0) he.symm
end

section
variable {G : GlobalPrism ℚ} (e : (ℚ ⧸ G.I) ≃+* ℚ)
private def rationalTorusMap := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : ℚ →+* LQ).comp e.toRingHom))
private def rationalTorusSections := (Scheme.ΓSpecIso (CommRingCat.of LQ)).commRingCatIsoToRingEquiv

private theorem torusScalars (a : ℚ ⧸ G.I) :
    openScalars (rationalTorusMap e) ⊤ a = rationalTorusSections.symm (LaurentPolynomial.C (e a)) := by
  dsimp only [openScalars, rationalTorusMap]
  have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of LQ)).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) := rfl
  rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private theorem laurent_generates {R B : Type} [CommRing R] [CommRing B]
    (k₀ : R →+* B) (e : R ≃+* ℚ) (b : B ≃+* LQ)
    (hk : ∀ a, k₀ a = b.symm (LaurentPolynomial.C (e a))) :
    let V : Finset B := {b.symm (T 1), b.symm (T (-1))}
    Function.Surjective (MvPolynomial.eval₂Hom k₀ (Subtype.val : V → B)) := by
  intro V
  let k := MvPolynomial.eval₂Hom (k₀) (Subtype.val : V → _)
  have hv (v : V) : v.val ∈ k.range := ⟨MvPolynomial.X (R := R) v, MvPolynomial.eval₂Hom_X' k₀ (Subtype.val : V → B) v⟩
  have hx : b.symm (T 1) ∈ k.range := hv ⟨_, Finset.mem_insert_self _ _⟩
  have hy : b.symm (T (-1)) ∈ k.range := hv ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  intro z
  rw [← b.symm_apply_apply z]
  apply LaurentPolynomial.induction_on (M := fun p => b.symm p ∈ k.range) (b z)
  · intro a
    exact ⟨MvPolynomial.C (e.symm a), (MvPolynomial.eval₂Hom_C k₀ (Subtype.val : V → B) _).trans
      ((hk _).trans (congrArg (fun y => b.symm (LaurentPolynomial.C y)) (e.apply_symm_apply a)))⟩
  · intro p q hp hq
    rw [map_add]
    exact k.range.add_mem hp hq
  · intro n a h
    rw [T_add, ← mul_assoc, map_mul]
    exact k.range.mul_mem h hx
  · intro n a h
    rw [sub_eq_add_neg, T_add, ← mul_assoc, map_mul]
    exact k.range.mul_mem h hy

/-- Paper: Complete Example II.3.3.3.5, p. 181. Use t and t⁻¹ as the generating sections
of the full affine rational torus. -/
private def rationalTorusChart : DiagonalChart (rationalTorusMap e) where
  U := ⊤
  affine := isAffineOpen_top _
  V := {rationalTorusSections.symm (T 1), rationalTorusSections.symm (T (-1))}
  generates := laurent_generates _ e rationalTorusSections (torusScalars e)

private theorem rational_clearsJets {X : Scheme.{0}} {g : X ⟶ Spec (CommRingCat.of (ℚ ⧸ G.I))}
    [Smooth g] (N : Normalization G) (hI : G.I = ⊥) (C : DiagonalChart g) (a : ℕ) (r : ℕ+) :
    C.ClearsJets a N r 1 := by
  intro x
  obtain ⟨p, rfl⟩ := (rational_formal_completion N hI C a).1.surjective x
  refine ⟨p, ?_⟩
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul]
  exact (DFunLike.congr_fun (C.jet_exists a N r).exists.choose_spec p).symm
private theorem torus_variables_distinct :
    rationalTorusSections.symm (T 1) ≠ rationalTorusSections.symm (T (-1)) := by
  intro h
  have hh := congrArg (fun y : LQ => (AddMonoidAlgebra.coeff y) 1)
    (rationalTorusSections.symm.injective h)
  change (Finsupp.single (1 : ℤ) (1 : ℚ)) 1 = (Finsupp.single (-1 : ℤ) (1 : ℚ)) 1 at hh
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ -1)] at hh
  exact one_ne_zero hh

private def twoPositions {B : Type} [DecidableEq B] (x y : B) (hxy : x ≠ y) :
    Fin 2 ≃ Fin 1 × ↥({x, y} : Finset B) := by
  let t : Fin 2 → Fin 1 × ↥({x, y} : Finset B) :=
    ![(0, ⟨x, Finset.mem_insert_self _ _⟩), (0, ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)]
  apply Equiv.ofBijective t
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hxy (congrArg (fun z => z.2.val) h)).elim
    · exact (hxy (congrArg (fun z => z.2.val) h.symm)).elim
    · rfl
  · rintro ⟨i, z, hz⟩
    rcases Finset.mem_insert.mp hz with rfl | hy
    · exact ⟨0, Prod.ext (Subsingleton.elim _ _) (Subtype.ext rfl)⟩
    · obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨1, Prod.ext (Subsingleton.elim _ _) (Subtype.ext rfl)⟩

private theorem torus_kernel_principal :
    ∃ p, (rationalTorusChart e).kernel 0 = Ideal.span {p} ∧ p ≠ 0 := by
  let C := rationalTorusChart e
  let E : Fin 2 ≃ Fin 1 × C.V := twoPositions _ _ torus_variables_distinct
  let F := (MvPolynomial.renameEquiv ℚ E).toRingEquiv
  let ε := C.evaluation 0
  let π := rationalTorusSections.toRingHom.comp (ε.comp F.toRingHom)
  have heval : π = torusEvaluation.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      change rationalTorusSections (ε (MvPolynomial.rename E (MvPolynomial.X i))) = torusEvaluation (MvPolynomial.X i)
      rw [MvPolynomial.rename_X, torusEvaluation, MvPolynomial.aeval_X]
      have hv (j : Fin 1 × C.V) : ε (MvPolynomial.X j) = j.2.val :=
        MvPolynomial.eval₂Hom_X' _ _ _
      exact (congrArg rationalTorusSections (hv (E i))).trans (by
        fin_cases i
        · exact rationalTorusSections.apply_symm_apply _
        · exact rationalTorusSections.apply_symm_apply _)
  have hker : (C.kernel 0).comap F.toRingHom = RingHom.ker torusEvaluation.toRingHom := by
    rw [← heval]
    ext z
    change ε (F z) = 0 ↔ rationalTorusSections (ε (F z)) = 0
    exact (map_eq_zero_iff rationalTorusSections rationalTorusSections.injective).symm
  let p := MvPolynomial.X (R := ℚ) (0 : Fin 2) * MvPolynomial.X 1 - 1
  refine ⟨F p, ?_, ?_⟩
  · rw [← Ideal.map_comap_of_surjective F.toRingHom F.surjective (C.kernel 0), hker,
      torus_kernel, Ideal.map_span, Set.image_singleton]
    rfl
  · intro h
    have h0 := (map_eq_zero_iff F F.injective).mp h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
    simp only [p, map_sub, map_mul, MvPolynomial.eval_X, map_one, map_zero, zero_mul,
      zero_sub, neg_eq_zero] at this
    exact one_ne_zero this

end

section

section

open KaehlerDifferential

/-- The logarithmic differential is a derivation since weights add under multiplication. -/
private def logDerivation (R : Type*) [CommRing R] : Derivation R (LaurentPolynomial R) (LaurentPolynomial R) where
  toLinearMap := torusLogDifferential R
  map_one_eq_zero' := by
    rw [← T_zero, torusLogDifferential_T, Int.cast_zero, zero_smul]
  leibniz' p q := by
    induction p using AddMonoidAlgebra.induction_on with
    | add p r hp hr =>
      simp only [add_mul, map_add, hp, hr, add_smul, smul_add]
      abel
    | smul r p hp =>
      simp only [smul_mul_assoc, map_smul, hp, smul_add, smul_assoc, smul_comm q r]
    | of i =>
      change torusLogDifferential R (T i * q) = T i • torusLogDifferential R q + q • torusLogDifferential R (T i)
      induction q using AddMonoidAlgebra.induction_on with
      | add p r hp hr =>
        simp only [mul_add, map_add, hp, hr, add_smul, smul_add]
        abel
      | smul r p hp =>
        simp only [mul_smul_comm, map_smul, hp, smul_add, smul_assoc, smul_comm (T i : LaurentPolynomial R) r]
      | of j =>
        change torusLogDifferential R (T i * T j) = T i • torusLogDifferential R (T j) + T j • torusLogDifferential R (T i)
        simp only [← T_add, torusLogDifferential_T, Int.cast_add, add_smul,
          smul_comm (T i : LaurentPolynomial R) (j : R), smul_comm (T j : LaurentPolynomial R) (i : R),
          smul_eq_mul]
        rw [add_comm j i, add_comm]

private theorem derivation_ext_T {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module (LaurentPolynomial R) M]
    (d d' : Derivation R (LaurentPolynomial R) M) (h : d (T 1) = d' (T 1)) : d = d' := by
  have hneg : d (T (-1)) = d' (T (-1)) := by
    have hi : (T (-1) : LaurentPolynomial R) * T 1 = 1 := by rw [← T_add]; norm_num
    rw [d.leibniz_of_mul_eq_one hi, d'.leibniz_of_mul_eq_one hi, h]
  ext x
  induction x using LaurentPolynomial.induction_on with
  | h_C a => exact (d.map_algebraMap a).trans (d'.map_algebraMap a).symm
  | h_add hp hq => rw [map_add, map_add, hp, hq]
  | h_C_mul_T n a ih => rw [T_add, ← mul_assoc, d.leibniz, d'.leibniz, h, ih]
  | h_C_mul_T_Z n a ih => rw [T_sub, ← mul_assoc, d.leibniz, d'.leibniz, hneg, ih]

/-- Paper: Complete Example II.3.3.3.5, p. 181. The logarithmic one-form is a basis of the relative
Kähler differentials. Its coefficient on an exact form is the Euler derivation. -/
private theorem dlog_basis (R : Type*) [CommRing R] :
    ∃ e : Ω[LaurentPolynomial R⁄R] ≃ₗ[LaurentPolynomial R] LaurentPolynomial R,
      ∀ x, e (D R (LaurentPolynomial R) x) = torusLogDifferential R x := by
  let B := LaurentPolynomial R
  let d := logDerivation R
  let p := d.liftKaehlerDifferential
  let ω := (T (-1) : B) • D R B (T 1)
  let s := LinearMap.toSpanSingleton B _ ω
  have ht : d (T 1) = T 1 := by
    change torusLogDifferential R (T 1) = _
    rw [torusLogDifferential_T, Int.cast_one, one_smul]
  have hw : p ω = 1 := by
    rw [show p ω = (T (-1) : B) * d (T 1) by
      dsimp only [p, ω]; rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]]
    rw [ht, ← T_add]
    norm_num
  have hs : s.comp p = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply derivation_ext_T
    change s (p (D R B (T 1))) = D R B (T 1)
    rw [show p (D R B (T 1)) = d (T 1) from d.liftKaehlerDifferential_comp_D _, ht]
    change (T 1 : B) • (T (-1) : B) • D R B (T 1) = D R B (T 1)
    rw [smul_smul, ← T_add]
    norm_num
  refine ⟨LinearEquiv.ofLinearMap p s (LinearMap.ext fun b => ?_) hs, fun x => d.liftKaehlerDifferential_comp_D x⟩
  change p (b • ω) = b
  rw [map_smul, hw, smul_eq_mul, mul_one]

/-- Paper: Complete Example II.3.3.3.5, p. 181. For the Laurent polynomial ring the second exterior
power vanishes, so degree-one cohomology is the cokernel of the logarithmic derivative. -/
private theorem ring_torus_H1 (R : Type) [CommRing R] :
    Nonempty (((deRhamComplex R (LaurentPolynomial R)).homology 1) ≃ₗ[R]
      (LaurentPolynomial R ⧸ LinearMap.range (torusLogDifferential R))) := by
  let B := LaurentPolynomial R
  let K := deRhamComplex R B
  obtain ⟨e, he⟩ := dlog_basis R
  have hspan : Submodule.span B (Set.range (fun _ : Unit => e.symm 1)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz := Submodule.smul_mem (Submodule.span B (Set.range (fun _ : Unit => e.symm 1)))
      (e z) (Submodule.subset_span (Set.mem_range_self ()))
    simpa only [← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply] using hz
  have htwo : Subsingleton (⋀[B]^2 (Ω[B⁄R])) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ hspan 2 (by simp)
  have hzero : K.d 1 2 = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim _ htwo _ _)
  let s := K.sc' 0 1 2
  have : IsIso s.homologyι := s.isIso_homologyι hzero
  let h := K.homologyIsoSc' 0 1 2 (ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl)) ≪≫
    asIso s.homologyι ≪≫ s.moduleCatOpcyclesIso
  let e₀ := exteriorPower.zeroEquiv B (Ω[B⁄R])
  let e₁ := ((exteriorPower.oneEquiv B (Ω[B⁄R])).trans e).restrictScalars R
  have hder (z : (⋀[B]^0 (Ω[B⁄R]))) :
      e₁ ((K.d 0 1) z) = torusLogDifferential R (e₀ z) := by
    let x := e₀ z
    let w : Fin 0 → Ω[B⁄R] := fun j => D R B ((fun _ : Fin 1 => x) j.succ)
    have hz : z = x • exteriorPower.ιMulti B 0 w := by
      apply e₀.injective
      rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    change e₁ ((K.d 0 1) z) = torusLogDifferential R x
    rw [hz, show (K.d 0 1) (x • exteriorPower.ιMulti B 0 w) =
      exteriorPower.ιMulti B 1 (fun _ : Fin 1 => D R B x) from
        deRhamComplex_d_smul_ιMulti_D 0 (fun _ : Fin 1 => x)]
    change e (exteriorPower.oneEquiv B _ _) = _
    rw [exteriorPower.oneEquiv_ιMulti, he]
  refine ⟨h.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ e₁ ?_)⟩
  ext y
  change (∃ z, z ∈ (K.d 0 1).hom.range ∧ e₁ z = y) ↔ ∃ z, torusLogDifferential R z = y
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨e₀ w, (hder w).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨e₀.symm z, rfl⟩, (hder _).trans (congrArg _ (e₀.apply_symm_apply z))⟩

end

section AffineForms

open Stacks.AlgebraicGeometry.AffineDifferentialsIso Stacks.Cohomology.ModuleComparison
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
open Stacks.SheafOfModules.FlatShortExact

/-- For a trivial line bundle, exterior powers in degrees above one vanish on every stalk. -/
private theorem exteriorPower_line_zero (F : X.Modules)
    (D : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology ↥X) F)
    (i : F ≅ _root_.SheafOfModules.unit.{u} X.ringCatSheaf) (p : ℕ) (hp : 1 < p) :
    IsZero (D.exteriorPower p) := by
  have hsub (x : X) : Subsingleton ↑(TopCat.Presheaf.stalk (D.exteriorPower p).val.presheaf x) := by
    let R := X.presheaf.stalk x
    let e := (stalkLinearEquivOfIso i x).trans (unitAbStalkLinearEquivScheme X x)
    let _ := stalkModule (X := X.toRingedSpace) F x
    let g := fun _ : Unit => e.symm 1
    have hspan : Submodule.span R (Set.range g) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz := Submodule.smul_mem (Submodule.span R (Set.range g))
        (e z) (Submodule.subset_span (Set.mem_range_self ()))
      simpa only [g, ← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply] using hz
    have ht := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hspan p (by simpa using hp)
    exact @Equiv.subsingleton _ _ (D.exteriorPowerStalkEquiv (Osharp := X.sheaf) p x).toEquiv ht
  rw [IsZero.iff_id_eq_zero]
  apply (SheafOfModules.forget _).map_injective
  ext U z
  apply TopCat.Presheaf.section_ext ⟨(D.exteriorPower p).val.presheaf, (D.exteriorPower p).isSheaf⟩
  intro x hx
  exact (hsub x).elim _ _

/-- A trivialization of the module of differentials induces one on its associated sheaf. -/
private def affineFormsLine {R B : CommRingCat.{u}} (φ : R ⟶ B)
    (e : CommRingCat.KaehlerDifferential φ ≃ₗ[B] B) :
    Scheme.Hom.relativeDifferentials (Spec.map φ) ≅ _root_.SheafOfModules.unit.{u} (Spec B).ringCatSheaf :=
  (tildeKaehlerIso φ).symm ≪≫ (tilde.functor B).mapIso e.toModuleIso ≪≫ tildeSelf

open scoped ZeroObject in
/-- On this affine the first two sheaves of forms are trivial lines. The others vanish.
Their higher cohomology stays zero under restriction to the inverse-image scalars. -/
private theorem affineForms_acyclic {R B : CommRingCat.{u}} (φ : R ⟶ B)
    (e : CommRingCat.KaehlerDifferential φ ≃ₗ[B] B) (p : ℕ) :
    let O := AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((TopCat.Sheaf.pullback CommRingCat.{u} (Spec.map φ).base).obj (Spec R).sheaf)
    letI : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
    ∀ n : ℕ, 0 < n → IsZero (((_root_.SheafOfModules.evaluation O (op ⊤)).rightDerived n).obj
      ((relativeDeRhamComplex (Spec.map φ)).X p)) := by
  intro O n hn
  have : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
  let D := deRhamAlgebras (Spec.map φ)
  let i := affineFormsLine φ e
  let F := D.exteriorPower p
  have : F.IsQuasicoherent := by
    by_cases h : 1 < p
    · have hz := exteriorPower_line_zero _ D i p h
      let E := (tilde.functor B).map_isZero (isZero_zero (ModuleCat.{u} B))
      exact (_root_.SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf).prop_of_iso
        (E.iso hz) (inferInstanceAs (_root_.SheafOfModules.IsQuasicoherent
          ((tilde.functor B).obj (0 : ModuleCat.{u} B))))
    obtain ⟨j⟩ : Nonempty (_root_.SheafOfModules.unit.{u} (Spec B).ringCatSheaf ≅ D.exteriorPower p) := by
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact ⟨D.exteriorPieceZeroIsoUnit.symm⟩
      · exact ⟨i.symm ≪≫ D.exteriorGeneratorIso⟩
    exact (_root_.SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf).prop_of_iso
      (tildeSelf ≪≫ j) (inferInstanceAs (_root_.SheafOfModules.IsQuasicoherent
        ((tilde.functor B).obj (ModuleCat.of B B))))
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O ⊤ n _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffine (Spec B) F n hn).of_iso
    (hgroupRestrictScalarsIso (AlgebraicGeometry.SheafOfModules.underlyingRingHom
      (φ := inverseImageStructureMap (Spec.map φ))) ⊤ n F)

open KaehlerDifferential

/-- Changing the base along a surjection preserves differentials by the transitivity sequence. -/
private theorem base_kaehler {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (h : Function.Surjective (algebraMap R A)) :
    ∃ e : Ω[B⁄R] ≃ₗ[B] Ω[B⁄A], ∀ x, e (D R B x) = D A B x := by
  have : Subsingleton (Ω[A⁄R]) := KaehlerDifferential.subsingleton_of_surjective R A h
  have hi : Function.Injective (KaehlerDifferential.map R A B B) := by
    rw [← LinearMap.ker_eq_bot, ← KaehlerDifferential.range_mapBaseChange, LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  exact ⟨LinearEquiv.ofBijective _ ⟨hi, KaehlerDifferential.map_surjective R A B⟩,
    fun x => KaehlerDifferential.map_D R A B B x⟩

/-- For a complex of acyclic objects one can compute first hypercohomology before
resolving. We compare two scalar actions by forgetting them on the short complex at degree one. -/
private theorem acyclic_h1 {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {A B : Type u} [Ring A] [Ring B] (F : C ⥤ ModuleCat.{u} A) [F.Additive]
    (T : C ⥤ ModuleCat.{u} B) [T.Additive] [PreservesFiniteLimits T]
    {K J : CochainComplex C ℕ} (t : K ⟶ J) (ht : QuasiIso t)
    (hi : ∀ n, Injective (J.X n)) (ha : ∀ n p : ℕ, 0 < p → IsZero ((T.rightDerived p).obj (K.X n)))
    (e : (((F.mapHomologicalComplex (.up ℕ)).obj J).sc 1).map (forget₂ (ModuleCat A) Ab) =
      (((T.mapHomologicalComplex (.up ℕ)).obj J).sc 1).map (forget₂ (ModuleCat B) Ab)) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 1).obj
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj (J.extend ComplexShape.embeddingUpNat)))) ≃+
        (((T.mapHomologicalComplex _).obj K).homology 1)) := by
  let r := (Stacks.DerivedIndexing.mapExtendNatIso F (c' := .up ℤ) ComplexShape.embeddingUpNat).app J
  let m := ((DerivedCategory.homologyFunctorFactors _ 1).app _) ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) 1).mapIso r.symm ≪≫
    ((F.mapHomologicalComplex (.up ℕ)).obj J).extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl
  let u := (((F.mapHomologicalComplex _).obj J).sc 1).mapHomologyIso (forget₂ (ModuleCat A) Ab)
  let v := (((T.mapHomologicalComplex _).obj J).sc 1).mapHomologyIso (forget₂ (ModuleCat B) Ab)
  let a := u.symm ≪≫ (ShortComplex.homologyFunctor _).mapIso (eqToIso e) ≪≫ v
  have := Stacks.AcyclicQuasiIso.isIso_homologyMap_map T t
    (fun n => (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr (ha n))
    (fun n => Stacks.Cohomology.Leray.rightAcyclic_of_injective T _ (hi n)) 1
  let b := asIso (HomologicalComplex.homologyMap ((T.mapHomologicalComplex _).map t) 1)
  let w := AddEquiv.ofBijective a.hom.hom (ConcreteCategory.bijective_of_isIso a.hom)
  exact ⟨m.toLinearEquiv.toAddEquiv.trans (w.trans b.symm.toLinearEquiv.toAddEquiv)⟩

/-- Identify first cohomology with an additive cokernel when the next differential
vanishes. The two coefficient rings need only agree on the action of the integers. -/
private theorem h1_coker {P R B : Type*} [Ring P] [CommRing R] [AddCommGroup B] [Module R B]
    (K : CochainComplex (ModuleCat.{u} P) ℕ) (u : B →ₗ[R] B)
    (e₀ : K.X 0 ≃+ B) (e₁ : K.X 1 ≃+ B)
    (he : ∀ z, e₁ (K.d 0 1 z) = u (e₀ z)) (hzero : K.d 1 2 = 0) :
    Nonempty (K.homology 1 ≃+ (B ⧸ LinearMap.range u)) := by
  let s := K.sc' 0 1 2
  have : IsIso s.homologyι := s.isIso_homologyι hzero
  let h := K.homologyIsoSc' 0 1 2 (ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl)) ≪≫
    asIso s.homologyι ≪≫ s.moduleCatOpcyclesIso
  let a := (Submodule.Quotient.restrictScalarsEquiv ℤ (K.d 0 1).hom.range).symm
  let b := Submodule.Quotient.restrictScalarsEquiv ℤ u.range
  refine ⟨h.toLinearEquiv.toAddEquiv.trans ((a.trans
    ((Submodule.Quotient.equiv _ _ e₁.toIntLinearEquiv ?_).trans b)).toAddEquiv)⟩
  ext y
  change (∃ z, z ∈ (K.d 0 1).hom.range ∧ e₁ z = y) ↔ ∃ z, u z = y
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨e₀ w, (he w).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨e₀.symm z, rfl⟩, (he _).trans (congrArg _ (e₀.apply_symm_apply z))⟩

/-- The complex of ordinary global sections with its inverse-image scalar action. -/
private def affineFormsComplex {R B : CommRingCat.{u}} (φ : R ⟶ B) :=
  let O := AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} (Spec.map φ).base).obj (Spec R).sheaf)
  ((_root_.SheafOfModules.evaluation O (op ⊤)).mapHomologicalComplex (.up ℕ)).obj
    (relativeDeRhamComplex (Spec.map φ))

/-- The degree-zero differential on global sections agrees with the universal ring
derivation under the identifications of functions and one-forms. -/
private theorem affineForms_d {R B : CommRingCat.{u}} (φ : R ⟶ B) :
    let K := affineFormsComplex φ
    ∃ (e₀ : K.X 0 ≃+ B) (e₁ : CommRingCat.KaehlerDifferential φ ≃+ K.X 1),
      ∀ z, K.d 0 1 z = e₁ (CommRingCat.KaehlerDifferential.d (e₀ z)) := by
  intro K
  let D := deRhamAlgebras (Spec.map φ)
  let E := (_root_.SheafOfModules.evaluation (Spec B).ringCatSheaf (op ⊤)).mapIso
    D.exteriorPieceZeroIsoUnit
  let E' := sectionsIso φ ≪≫ moduleSpecΓFunctor.mapIso D.exteriorGeneratorIso
  refine ⟨E.toLinearEquiv.toAddEquiv.trans (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.toAddEquiv,
    E'.toLinearEquiv.toAddEquiv, fun z => ?_⟩
  let b := D.exteriorPieceZeroIsoUnit.hom.val.app (op ⊤) z
  let a := (Scheme.ΓSpecIso B).hom b
  refine (eq_of_heq (AlgebraicGeometry.SheafOfModules.deRhamComplex_degreeZero_apply D
    (AlgebraicGeometry.SheafOfModules.deRhamDifferential D) (op ⊤) z)).trans ?_
  refine Eq.trans (congrArg (AlgebraicGeometry.SheafOfModules.exactOne D (op ⊤))
    ((Scheme.ΓSpecIso B).hom_inv_id_apply b).symm) ?_
  refine Eq.trans (congrArg (D.exteriorGenerator.val.app (op ⊤)) (sectionsIso_d φ a).symm) ?_
  exact congrArg
    (fun g : Scheme.Hom.relativeDifferentials (Spec.map φ) ⟶ D.exterior.piece 1 =>
      g.val.app (op ⊤) ((sectionsIso φ).hom.hom (CommRingCat.KaehlerDifferential.d a)))
    D.exteriorGeneratorIso_hom.symm

/-- If the module of differentials has a basis of one element, its second exterior
power vanishes, so every global one-form is closed. -/
private theorem affineForms_d_zero {R B : CommRingCat.{u}} (φ : R ⟶ B)
    (e : CommRingCat.KaehlerDifferential φ ≃ₗ[B] B) :
    (affineFormsComplex φ).d 1 2 = 0 := by
  have hzero := exteriorPower_line_zero _ (deRhamAlgebras (Spec.map φ)) (affineFormsLine φ e) 2 (by decide)
  have hz : IsZero ((relativeDeRhamComplex (Spec.map φ)).X 2) :=
    (_root_.SheafOfModules.restrictScalars
      (AlgebraicGeometry.SheafOfModules.underlyingRingHom
        (φ := inverseImageStructureMap (Spec.map φ)))).map_isZero hzero
  exact ((_root_.SheafOfModules.evaluation _ (op ⊤)).map_isZero hz).eq_of_tgt _ _

/-- On an affine with trivial cotangent line, the first de Rham hypercohomology
is the first cohomology of the complex of ordinary sections. -/
private theorem affine_derived_h1 {S : Type} [CommRing S] {G : GlobalPrism S}
    {B : CommRingCat.{0}} (φ : CommRingCat.of (S ⧸ G.I) ⟶ B)
    (e : CommRingCat.KaehlerDifferential φ ≃ₗ[B] B) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} (S ⧸ G.I)) 1).obj
      ((deRhamSections (Spec.map φ)).obj (op ⊤))) ≃+ ((affineFormsComplex φ).homology 1)) := by
  let g := Spec.map φ
  let T := _root_.SheafOfModules.evaluation (deRhamBaseRing g) (op ⊤)
  obtain ⟨t, ht⟩ := (deRham_resolution_exists g).choose_spec.2
  exact acyclic_h1 (formSections g) T t ht (deRham_resolution_exists g).choose_spec.1
    (affineForms_acyclic φ e) rfl

/-- Transport the logarithmic basis along the specified identification of the special fibre. -/
private theorem torus_basis_equiv {P R : Type} [CommRing P] [CommRing R] (e : P ≃+* R) :
    let φ := CommRingCat.ofHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp e.toRingHom)
    ∃ b : CommRingCat.KaehlerDifferential φ ≃ₗ[LaurentPolynomial R] LaurentPolynomial R,
      ∀ x, b (CommRingCat.KaehlerDifferential.d x) = torusLogDifferential R x := by
  intro φ
  let _ := e.toRingHom.toAlgebra
  let _ : Algebra P (LaurentPolynomial R) := φ.hom.toAlgebra
  have : IsScalarTower P R (LaurentPolynomial R) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨a, ha⟩ := base_kaehler (R := P) (A := R) (B := LaurentPolynomial R) e.surjective
  obtain ⟨b, hb⟩ := dlog_basis R
  exact ⟨a.trans b, fun x => (congrArg b (ha x)).trans (hb x)⟩

end AffineForms

/-- Paper: Complete Example II.3.3.3.5, p. 181. On the affine torus the degree-one Zariski
hypercohomology of the sheaf de Rham complex is computed by the ring de Rham complex. -/
private theorem affine_torus_deRham_H1 {S R : Type} [CommRing S] [CommRing R] {G : GlobalPrism S}
    (e : (S ⧸ G.I) ≃+* R) :
    let f := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp e.toRingHom))
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} (S ⧸ G.I)) 1).obj
      ((deRhamSections f).obj (op ⊤))) ≃+
        ((KaehlerDifferential.deRhamComplex R (LaurentPolynomial R)).homology 1)) := by
  let φ := CommRingCat.ofHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp e.toRingHom)
  obtain ⟨b, hb⟩ := torus_basis_equiv e
  obtain ⟨a⟩ := affine_derived_h1 (G := G) φ b
  obtain ⟨e₀, e₁, he⟩ := affineForms_d φ
  obtain ⟨c⟩ := h1_coker (affineFormsComplex φ) (torusLogDifferential R) e₀
    (e₁.symm.trans b.toAddEquiv) (fun z => by
      rw [he, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
      exact hb _) (affineForms_d_zero φ b)
  exact ⟨a.trans (c.trans (ring_torus_H1 R).some.toAddEquiv.symm)⟩

/-- Paper: Complete Example II.3.3.3.5, p. 181. Over the coefficient ring of the special
fibre, degree one of affine torus de Rham hypercohomology is the cokernel of
the logarithmic derivative in the basis dlog(t). -/
private theorem torus_deRham_H1 {S R : Type} [CommRing S] [CommRing R] {G : GlobalPrism S}
    (e : (S ⧸ G.I) ≃+* R) :
    let f := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : R →+* LaurentPolynomial R).comp e.toRingHom))
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} (S ⧸ G.I)) 1).obj
      ((deRhamSections f).obj (op ⊤))) ≃+ (LaurentPolynomial R ⧸ LinearMap.range (torusLogDifferential R))) := by
  exact ⟨(affine_torus_deRham_H1 e).some.trans (ring_torus_H1 R).some.toAddEquiv⟩

end

/-- Paper: Complete Example II.3.3.3.5, p. 181. On the rational torus the zero prism, full
two-generator chart, nonconstant evaluation, and order bounds occur together.
Factorial completion retains a nonzero first de Rham cohomology class. -/
theorem rational_torus_witness :
    ∃ (G : GlobalPrism ℚ) (N : Normalization G) (e : (ℚ ⧸ G.I) ≃+* ℚ),
      G.I = ⊥ ∧ G.IsICrystalline ∧ (∀ p, G.I.map (G.phi p) = G.I * G.J p) ∧
      let f := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : ℚ →+* LQ).comp e.toRingHom))
      ∃ hs : Smooth f, letI := hs
        ∃ C : DiagonalChart f, ∃ hU : C.U = ⊤,
          (hU ▸ C.V) = {(Scheme.ΓSpecIso _).inv (T 1 : LQ),
            (Scheme.ΓSpecIso _).inv (T (-1) : LQ)} ∧
          (∀ (a : ℕ) (r : ℕ+), C.ClearsJets a N r 1) ∧
          (letI := ((openScalars f C.U).comp (Ideal.Quotient.mk G.I)).toAlgebra
           ∃ U : AdamsPresentation (C.polynomialLambda 0 N) Γ(Spec (CommRingCat.of LQ), C.U),
             U.ε.toRingHom = C.evaluation 0 ∧ U.equations.length = 1) ∧
          (let i : PrecisionIndex f := ((C, SimplexCategory.mk 1), (2,2))
           let Y : PrismaticOpen N f := ⟨i, ⊤⟩
           Nontrivial Y.sections ∧
             DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 0)
               (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ≠
             DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 1)
               (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+))) ∧
          C.weightedIdeal 0 N 1 ≠ ⊥ ∧ C.weightedIdeal 0 N 1 ≠ ⊤ ∧
          Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 1).obj
            (PrismaticOpen.RGamma f N)) ≃ₗ[ℚ] (LQ ⧸ LinearMap.range (torusLogDifferential ℚ))) := by
  obtain ⟨G, N, hI, hc⟩ := rationalPrism_exists
  let e := (Ideal.quotEquivOfEq hI).trans (RingEquiv.quotientBot ℚ)
  let C := rationalTorusChart e
  have hs : Smooth (rationalTorusMap e) := torus_smooth_of_equiv e
  have hΓ : Nontrivial Γ(Spec (CommRingCat.of LQ), C.U) := rationalTorusSections.toEquiv.nontrivial
  obtain ⟨p, hker, hn⟩ := torus_kernel_principal e
  have hk : C.kernel 0 ≠ ⊥ := by
    intro h
    exact hn (Ideal.span_singleton_eq_bot.mp (hker.symm.trans h))
  obtain ⟨hb, ht⟩ := weighted_ne_extremes C N hI hk
  refine ⟨G, N, e, hI, hc, fun l => ?_, hs, C, rfl, rfl, rational_clearsJets N hI C, ?_, ?_, hb, ht, ?_⟩
  · rw [hI, Ideal.map_bot, Ideal.bot_mul]
  · have hlist : C.kernel 0 = G.I.map (algebraMap ℚ _) ⊔ Ideal.span {x | x ∈ [p]} := by
      simpa only [hI, Ideal.map_bot, bot_sup_eq, List.mem_singleton, Set.ofPred_eq_eq_singleton] using hker
    have hreg : FibreRegular _ G [p] := by
      intro l a hl
      exact (a.asIdeal.notMem_of_isUnit (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr l.property.ne_zero)) hl).elim
    obtain ⟨U, hε, heq⟩ := C.adamsPresentation_of_list 0 N [p] hlist hreg
    exact ⟨U, hε, heq ▸ rfl⟩
  · let v : C.V := ⟨rationalTorusSections.symm (T 1), Finset.mem_insert_self _ _⟩
    have h := rational_cofaces C N v (rationalChart_comap_precision N hI C 1 2)
    refine ⟨?_, h⟩
    let B := C.coefficient 1 N 2 2
    have : Nontrivial B := not_subsingleton_iff_nontrivial.mp fun hB =>
      h (RingHom.ext fun _ => @Subsingleton.elim B hB _ _)
    exact (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  · obtain ⟨k⟩ := torus_deRham_H1 e
    obtain ⟨r⟩ := zeroReductionHomology hI (PrismaticOpen.RGamma (rationalTorusMap e) N) 1
    let m := ((DerivedCategory.homologyFunctor _ 1).mapIso
      (globalComparison (rationalTorusMap e) N hc)).toLinearEquiv.toAddEquiv
    let d := r.trans (m.trans k)
    exact ⟨{ d with map_smul' := map_rat_smul d }⟩

/-- Paper: Complete Example II.3.3.3.5, p. 181. The cyclotomic torus has integral de Rham cohomology
with its free logarithmic summand and the direct sum of torsion weight spaces (3.2.8).
The group on the left is taken after derived reduction. -/
theorem integral_torus_fibre :
    ∃ (G : GlobalPrism (PowerSeries ℤ)) (N : Normalization G)
      (e : (PowerSeries ℤ ⧸ G.I) ≃+* ℤ),
      G.I = Ideal.span {PowerSeries.X} ∧ IsLeftRegular (PowerSeries.X : PowerSeries ℤ) ∧
      G.IsICrystalline ∧
      (∀ p, N.d p = TauCeti.QCrys.qInteger (1 + PowerSeries.X) p.val ∧
        ∀ x, G.phi p x = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) x) ∧
      let f := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : ℤ →+* LZ).comp e.toRingHom))
      ∃ hs : Smooth f, letI := hs
        let M := (derivedReduction G).obj (PrismaticOpen.RGamma f N)
        let H := (DerivedCategory.homologyFunctor _ 1).obj M
        Nonempty (H ≃+ ℤ × (⨁ j : {i : ℤ // i ≠ 0}, ZMod j.val.natAbs)) ∧
          Nonempty (H ≃+ (LZ ⧸ LinearMap.range (torusLogDifferential ℤ))) ∧
          ¬ StacksDraft.Perfect.IsPerfect M := by
  obtain ⟨G, N, _, _, _, hI, hc, hd, _⟩ := cyclotomicPresentation_witness
  have hk : G.I = RingHom.ker (PowerSeries.constantCoeff (R := ℤ)) := by
    rw [hI]
    ext z
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  let e := (Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
  let f := Spec.map (CommRingCat.ofHom ((LaurentPolynomial.C : ℤ →+* LZ).comp e.toRingHom))
  have hs : Smooth f := torus_smooth_of_equiv e
  refine ⟨G, N, e, hI, IsRegular.of_ne_zero PowerSeries.X_ne_zero |>.left, hc, hd, hs, ?_⟩
  obtain ⟨k⟩ := torus_deRham_H1 e
  let m := ((DerivedCategory.homologyFunctor _ 1).mapIso (globalComparison f N hc)).toLinearEquiv.toAddEquiv.trans k
  exact ⟨⟨m.trans torusWeightDecomposition⟩, ⟨m⟩, integral_fibre_not_perfect e _ m⟩

section

private theorem constantSimplexInjective (M : ModuleCat.{0} ℚ) :
    Injective ((Functor.const SimplexCategory).obj M) := by
  constructor
  intro K L t g hg
  let z := SimplexCategory.mk 0
  have hm := (ModuleCat.mono_iff_injective (g.app z)).mp inferInstance
  obtain ⟨s, hs⟩ := (g.app z).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hm)
  let k : L ⟶ (Functor.const SimplexCategory).obj M :=
    { app := fun i => L.map (SimplexCategory.isTerminalZero.from i) ≫ ModuleCat.ofHom s ≫ t.app z
      naturality := by
        intro i j f
        simp only [Functor.const_obj_map, ← Category.assoc, ← L.map_comp]
        congr 2 }
  refine ⟨k, ?_⟩
  apply NatTrans.ext
  funext i
  change g.app i ≫ L.map _ ≫ ModuleCat.ofHom s ≫ t.app z = t.app i
  rw [← Category.assoc, ← g.naturality, Category.assoc, ← Category.assoc (g.app z)]
  have hs' : g.app z ≫ ModuleCat.ofHom s = 𝟙 _ := ModuleCat.hom_ext hs
  rw [hs', Category.id_comp, t.naturality]
  exact Category.comp_id _

/-- Restrict an injective resolution along the inclusion of an initial chart.
If that chart carries a constant rational cosimplicial module, its derived limit
is the module in degree zero. -/
private theorem limitAtInitialChart {C : Type} [SmallCategory C] (c : C) (hc : IsInitial c)
    (D : C × SimplexCategory ⥤ ModuleCat.{0} ℚ) (I : InjectiveResolution D)
    (M : ModuleCat.{0} ℚ) (k : Prod.sectR c SimplexCategory ⋙ D ≅ (Functor.const _).obj M) :
    Nonempty (DerivedCategory.Q.obj
      (((lim (J := C × SimplexCategory) (C := ModuleCat.{0} ℚ)).mapHomologicalComplex _).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) ≅ (DerivedCategory.singleFunctor _ 0).obj M) := by
  let j := Prod.sectR c SimplexCategory
  let p := CategoryTheory.Prod.snd C SimplexCategory
  let adj : j ⊣ p :=
    { unit := 𝟙 _
      counit := { app := fun i => (hc.to i.1, 𝟙 i.2)
                  naturality := by
                    intro i k g
                    exact CategoryTheory.Prod.hom_ext (hc.hom_ext _ _) ((Category.comp_id _).trans (Category.id_comp _).symm) }
      left_triangle_components := fun _ => CategoryTheory.Prod.hom_ext (hc.hom_ext _ _) (Category.id_comp _)
      right_triangle_components := fun _ => Category.id_comp _ }
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{0} ℚ)).obj j
  let A := lim (J := C × SimplexCategory) (C := ModuleCat.{0} ℚ)
  let B := lim (J := SimplexCategory) (C := ModuleCat.{0} ℚ)
  have : j.IsLeftAdjoint := adj.isLeftAdjoint
  let e : F ⋙ B ≅ A := Functor.Initial.limIso j
  let adj' := adj.whiskerLeft (ModuleCat.{0} ℚ)
  let J : InjectiveResolution (F.obj D) :=
    { cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
      injective := fun n => adj'.map_injective _ (I.injective n)
      ι := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app D ≫
        (F.mapHomologicalComplex _).map I.ι }
  have : Injective (F.obj D) := Injective.of_iso k.symm (constantSimplexInjective M)
  have : B.Additive := B.additive_of_preserves_binary_products
  let h := B.mapHomotopyEquiv (J.homotopyEquiv (.self (F.obj D)))
  let emb := ComplexShape.embeddingUpNat
  let H := emb.extendHomotopyFunctor (ModuleCat.{0} ℚ) ⋙ DerivedCategory.Qh
  let Q := DerivedCategory.quotientCompQhIso (ModuleCat.{0} ℚ)
  let b := (HomologicalComplex.mapHomologicalComplexExtendIso A I.cocomplex emb)
  let a := (Functor.mapHomologicalComplexCompIso e (.up ℕ)).app I.cocomplex
  let s := (HomologicalComplex.singleMapHomologicalComplex B (.up ℕ) 0).app (F.obj D)
  have : IsConnected SimplexCategory := isConnected_of_isTerminal _ SimplexCategory.isTerminalZero
  let t := (limit.isoLimitCone ⟨_, isLimitConstCone SimplexCategory M⟩)
  let u := B.mapIso k ≪≫ t
  exact ⟨DerivedCategory.Q.mapIso (b.symm ≪≫ (emb.extendFunctor _).mapIso a.symm) ≪≫
    (Q.app _).symm ≪≫ H.mapIso (HomotopyCategory.isoOfHomotopyEquiv h) ≪≫ Q.app _ ≪≫
    DerivedCategory.Q.mapIso ((emb.extendFunctor _).mapIso s ≪≫
      HomologicalComplex.extendSingleIso emb _ 0 0 rfl) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso u⟩

end

section
variable {G : GlobalPrism ℚ}
local notation "S" => Spec (CommRingCat.of (ℚ ⧸ G.I))

private theorem pointScalars : openScalars (𝟙 S) ⊤ = (Scheme.ΓSpecIso (CommRingCat.of (ℚ ⧸ G.I))).inv.hom := by
  dsimp only [openScalars]
  have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (ℚ ⧸ G.I))).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) := rfl
  rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, Scheme.Hom.id_appTop, Category.comp_id]

/-- The rational point has a full affine chart with an empty set of generators. -/
private def pointChart : DiagonalChart (𝟙 S) where
  U := ⊤
  affine := isAffineOpen_top _
  V := ∅
  generates := by
    intro x
    let e := (Scheme.ΓSpecIso (CommRingCat.of (ℚ ⧸ G.I))).commRingCatIsoToRingEquiv
    refine ⟨MvPolynomial.C (e x), ?_⟩
    rw [MvPolynomial.eval₂Hom_C, pointScalars]
    exact e.symm_apply_apply x

private def pointChartInitial : IsInitial (pointChart (G := G)) :=
  IsInitial.ofUniqueHom (fun _ => homOfLE ⟨le_top, fun v hv => (Finset.notMem_empty v hv).elim⟩) (fun _ _ => Subsingleton.elim _ _)

private theorem pointCompleted_bijective (N : Normalization G) (hI : G.I = ⊥) (a : ℕ) :
    Function.Bijective (algebraMap ℚ ((pointChart (G := G)).completedEnvelope a N)) := by
  let C := pointChart (G := G)
  let P := MvPolynomial (Fin (a+1) × C.V) ℚ
  have : IsEmpty C.V := ⟨fun v => Finset.notMem_empty v.val v.property⟩
  let e := MvPolynomial.isEmptyAlgEquiv ℚ (Fin (a+1) × C.V)
  have hc : Function.Bijective (MvPolynomial.C : ℚ →+* P) := by
    rw [← MvPolynomial.isEmptyAlgEquiv_symm_toRingHom]
    exact e.symm.bijective
  have hq : Function.Injective (Ideal.Quotient.mk G.I) := by
    rw [hI]
    exact (RingEquiv.quotientBot ℚ).symm.injective
  have hε : Function.Injective (C.evaluation a) := by
    intro p q hp
    obtain ⟨b, rfl⟩ := hc.surjective p
    obtain ⟨c, rfl⟩ := hc.surjective q
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C] at hp
    change openScalars (𝟙 S) ⊤ (Ideal.Quotient.mk G.I b) = openScalars (𝟙 S) ⊤ (Ideal.Quotient.mk G.I c) at hp
    rw [pointScalars] at hp
    exact congrArg MvPolynomial.C (hq ((Scheme.ΓSpecIso (CommRingCat.of (ℚ ⧸ G.I))).commRingCatIsoToRingEquiv.symm.injective hp))
  have hK : C.kernel a = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hε
  have : IsAdicComplete (C.kernel a) P := hK ▸ inferInstanceAs (IsAdicComplete (⊥ : Ideal P) P)
  obtain ⟨_, k, hk⟩ := rational_formal_completion N hI C a
  have hb := (AdicCompletion.of_bijective (C.kernel a) P).comp hc
  have heq (b : ℚ) : k (algebraMap ℚ (C.completedEnvelope a N) b) =
      algebraMap P (AdicCompletion (C.kernel a) P) (MvPolynomial.C b) := by
    exact hk (MvPolynomial.C b)
  apply (k.bijective.of_comp_iff' _).mp
  convert hb using 1
  exact funext heq

private def pointDiagramIso (N : Normalization G) (hI : G.I = ⊥) :
    Prod.sectR (pointChart (G := G)) SimplexCategory ⋙ PrismaticOpen.completedDiagram (𝟙 S) N ≅
      (Functor.const _).obj (ModuleCat.of ℚ ℚ) := by
  let C := pointChart (G := G)
  let e (a : SimplexCategory) := (LinearEquiv.ofBijective
    (Algebra.linearMap ℚ (C.completedEnvelope a.len N)) (pointCompleted_bijective N hI a.len)).toModuleIso
  refine (NatIso.ofComponents e ?_).symm
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (DiagonalChart.completedAlgMap N (C.refines_refl) g).commutes x |>.symm

end

/-- Paper: Complete Corollary II.3.3.3.4, p. 181. The identity of the rational special fibre
is smooth and proper; its prismatic complex has a nonzero degree-zero module. -/
theorem proper_point_witness :
    ∃ (G : GlobalPrism ℚ) (N : Normalization G), G.I = ⊥ ∧ G.IsICrystalline ∧
      let f := 𝟙 (Spec (CommRingCat.of (ℚ ⧸ G.I)))
      Smooth f ∧ IsProper f ∧ Nonempty (PrismaticOpen.RGamma f N ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  obtain ⟨G, N, hI, hc⟩ := rationalPrism_exists
  let f := 𝟙 (Spec (CommRingCat.of (ℚ ⧸ G.I)))
  obtain ⟨I, ⟨e⟩⟩ := PrismaticOpen.site_sections f N
  obtain ⟨d⟩ := limitAtInitialChart (pointChart (G := G)) pointChartInitial
    (PrismaticOpen.completedDiagram f N) I (ModuleCat.of ℚ ℚ) (pointDiagramIso N hI)
  exact ⟨G, N, hI, hc, inferInstance, inferInstance, ⟨e ≪≫ d⟩⟩

end Torus
end Masullo.ADIV
