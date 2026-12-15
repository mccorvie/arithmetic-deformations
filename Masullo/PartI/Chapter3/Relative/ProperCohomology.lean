module

public import Masullo.PartI.Chapter3.CompletedCrystals.QConnections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Masullo.PartI.Chapter3.Relative.ProperCohomology_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.3, pp. 26–28 (TeX lines 1735–1925). The global part of Theorem 9.3.1
(Conjecture 7.2: proper smooth `X/R`) and Corollary 9.3.2 (the `q`-connection on relative
cohomology in the base directions).

Derived global sections on a smooth `R`-scheme `X` are taken as in `Sec7h`
(`Masullo.ADII.Descent.etaleSections`), relative to `R`: a functor on smooth
`R`-algebras is evaluated on the affine étale charts of `X` (smooth over `R`), the
resulting complex of presheaves on the affine étale site is sheafified on the small étale
site of `X`, resolved by injectives, and evaluated at `X` (`relEtaleSections`). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Higher
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "upN" => ComplexShape.up ℕ
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
attribute [local instance] HasDerivedCategory.standard

/-! ### Affine étale charts of a scheme over `R` -/

section Charts

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The structure map `R → Γ(U)` of an affine étale chart
`Spec Γ(U) → X` of a scheme `f : X → Spec R`. -/
@[expose] def relStructure (f : X ⟶ Spec (CommRingCat.of R)) (U : X.AffineEtale) :
    CommRingCat.of R ⟶ U.left.unop :=
  (Scheme.Spec.preimage (U.hom ≫ f)).unop

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The coordinate ring of an affine étale chart of `X`, as
an `R`-algebra. -/
@[expose] def relChartRing (f : X ⟶ Spec (CommRingCat.of R)) (U : X.AffineEtale) :
    CommAlgCat.{0} R :=
  letI : Algebra R U.left.unop := (relStructure f U).hom.toAlgebra
  CommAlgCat.of R U.left.unop

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For `X` smooth over `R`, the coordinate ring of every
affine étale chart is a smooth `R`-algebra. -/
theorem relSmooth_chart (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (U : X.AffineEtale) :
    smoothAlgebras R (relChartRing f U) := by
  have hU : Etale U.hom := U.prop
  have h1 : Smooth (U.hom ≫ f) := inferInstance
  have h2 : U.hom ≫ f = Spec.map (relStructure f U) :=
    (Scheme.Spec.map_preimage (U.hom ≫ f)).symm
  rw [h2, HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
  let : Algebra R U.left.unop := (relStructure f U).hom.toAlgebra
  exact RingHom.smooth_algebraMap.mp h1

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Chart maps are compatible with the structure maps from
`R`, since they lie over `X`. -/
theorem relStructure_comp (f : X ⟶ Spec (CommRingCat.of R)) {U V : X.AffineEtale} (g : U ⟶ V) :
    relStructure f V ≫ g.left.unop = relStructure f U := by
  have hw : Scheme.Spec.map g.left ≫ V.hom = U.hom := CategoryTheory.CostructuredArrow.w g.hom
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [relStructure, relStructure, op_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop,
    Quiver.Hom.op_unop, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
    ← Category.assoc, hw]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The `R`-algebra map of coordinate rings induced by a map
of affine étale charts. -/
@[expose] def relChartMap (f : X ⟶ Spec (CommRingCat.of R)) {U V : X.AffineEtale} (g : U ⟶ V) :
    relChartRing f V ⟶ relChartRing f U :=
  letI : Algebra R U.left.unop := (relStructure f U).hom.toAlgebra
  letI : Algebra R V.left.unop := (relStructure f V).hom.toAlgebra
  CommAlgCat.ofHom
    { toRingHom := g.left.unop.hom
      commutes' := fun r => congrArg (fun φ => φ.hom r) (relStructure_comp f g) }

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The coordinate rings of the affine étale charts of a
smooth `R`-scheme, as a diagram of smooth `R`-algebras (the relative analogue of
`Masullo.ADII.Descent.chartRings`). -/
@[expose] def relChartRings (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] :
    X.AffineEtaleᵒᵖ ⥤ (smoothAlgebras R).FullSubcategory where
  obj U := ⟨relChartRing f U.unop, relSmooth_chart f U.unop⟩
  map g := ObjectProperty.homMk (relChartMap f g.unop)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Non-vacuity witness: for `X = Spec R` over itself, the
identity chart has coordinate ring `R`, as an `R`-algebra. -/
theorem relChartRing_witness :
    Nonempty (relChartRing (𝟙 (Spec (CommRingCat.of R)))
        (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))) ≅ CommAlgCat.of R R) := by
  have h1 : relStructure (𝟙 (Spec (CommRingCat.of R)))
      (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))) = 𝟙 (CommRingCat.of R) := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    rw [relStructure, Quiver.Hom.op_unop, Functor.map_preimage]
    exact (Category.comp_id _).trans (Scheme.Spec.map_id _).symm
  let U : (Spec (CommRingCat.of R)).AffineEtale :=
    Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))
  let : Algebra R U.left.unop := (relStructure (𝟙 (Spec (CommRingCat.of R))) U).hom.toAlgebra
  exact ⟨CommAlgCat.isoMk (AlgEquiv.ofCommutes (RingEquiv.refl R : U.left.unop ≃+* R)
    (fun r => congrArg (fun φ => φ.hom r) h1))⟩

end Charts

/-! ### Derived global sections relative to `R` -/

section Sections

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The presheaf complex on the affine étale site of `X`
obtained by evaluating a functor on smooth `R`-algebras at the charts (the relative
analogue of `Masullo.ADII.Descent.chartComplex`). -/
@[expose] def relChartComplex (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type}
    [CommRing B] (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ℕ where
  X n := relChartRings f ⋙ G ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft (relChartRings f)
    (Functor.whiskerLeft G (HomologicalComplex.dNatTrans _ _ i j))
  shape i j hij := by
    apply NatTrans.ext; funext U; exact (G.obj ((relChartRings f).obj U)).shape i j hij
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext; funext U; exact (G.obj ((relChartRings f).obj U)).d_comp_d i j k

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Restriction of étale sheaves on `X` to presheaves on the
affine étale site (as `Masullo.ADII.Descent.restrictCharts`, for an arbitrary scheme). -/
@[expose] def relRestrictCharts (X : Scheme.{0}) (B : Type) [CommRing B] :=
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec X).op

instance instRelRestrictChartsZeroSec9e2 (X : Scheme.{0}) (B : Type) [CommRing B] :
    (relRestrictCharts X B).PreservesZeroMorphisms where
  map_zero _ _ := rfl

section Sec9e2EtaleComplexHelper

/-- An adjunction `F ⊣ G` between categories with zero morphisms gives, for every complex `P`,
a complex `K` with a map `P ⟶ G(K)` through which every map `P ⟶ G(L)` factors uniquely:
take `K = F(P)` and the unit in each degree (as in `Sec7h`). -/
private theorem sec9e2_adj_complex {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] {ι : Type*} {c : ComplexShape ι} (P : HomologicalComplex C c) :
    ∃ (K : HomologicalComplex D c) (u : P ⟶ (G.mapHomologicalComplex c).obj K), ∀ L,
      Function.Bijective (fun f : K ⟶ L => u ≫ (G.mapHomologicalComplex c).map f) := by
  refine ⟨(F.mapHomologicalComplex c).obj P,
    { f := fun n => adj.unit.app (P.X n)
      comm' := fun i j _ => by
        simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d]
        exact (adj.unit.naturality (P.d i j)).symm }, fun L => ⟨fun f g h => ?_, fun h => ?_⟩⟩
  · ext n
    have := congrArg (fun k => k.f n) h
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at this
    apply (adj.homEquiv _ _).injective
    simpa only [Adjunction.homEquiv_unit] using this
  · refine ⟨{ f := fun n => (adj.homEquiv _ _).symm (h.f n), comm' := fun i j _ => ?_ }, ?_⟩
    · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d]
      rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
      congr 1
      exact h.comm i j
    · ext n
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

/-- Restriction of étale sheaves to the affine basis is a right adjoint: it is the
pushforward equivalence `Sheaf(X_ét) ≌ Sheaf(X_affét)` followed by the forgetful functor
from sheaves to presheaves on the affine étale site. -/
private theorem sec9e2_relRestrictCharts_isRightAdjoint (X : Scheme.{0}) (B : Type) [CommRing B] :
    (relRestrictCharts X B).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso
    (Functor.sheafPushforwardContinuousCompSheafToPresheafIso (Scheme.AffineEtale.Spec X)
      (ModuleCat.{0} B) (Scheme.AffineEtale.topology X) X.smallEtaleTopology)

/-- A nonnegative cochain complex in an abelian category with enough injectives admits a
quasi-isomorphism into a nonnegative complex of injectives: extend to `ℤ`, apply Mathlib's
bounded-below injective resolution, and come back through `truncGE'` (as in `Sec7h`). -/
private theorem sec9e2_resolve_nat {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (K : CochainComplex C ℕ) :
    ∃ (I : CochainComplex C ℕ) (i : K ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  let e := ComplexShape.embeddingUpIntGE 0
  obtain ⟨L, i, hi, hL, hL0⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let F := e.extendFunctor C
  let φ : K ⟶ HomologicalComplex.truncGE' L e := F.preimage (i ≫ HomologicalComplex.πTruncGE L e)
  have hφ : HomologicalComplex.extendMap φ e = i ≫ HomologicalComplex.πTruncGE L e :=
    F.map_preimage _
  refine ⟨HomologicalComplex.truncGE' L e, φ, ?_, fun n => ?_⟩
  · rw [← HomologicalComplex.quasiIso_extendMap_iff φ e, hφ]
    infer_instance
  · have e1 : L.X (e.f n) ≅ (HomologicalComplex.truncGE L e).X (e.f n) :=
      HomologicalComplex.Hom.isoApp (asIso (HomologicalComplex.πTruncGE L e)) (e.f n)
    exact Injective.of_iso
      (e1 ≪≫ HomologicalComplex.extendXIso (HomologicalComplex.truncGE' L e) e rfl) (hL _)

end Sec9e2EtaleComplexHelper

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The associated complex of étale sheaves on `X` has the
universal property of sheafification on the affine basis. -/
theorem exists_relEtaleComplex (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type}
    [CommRing B] (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    let res := (relRestrictCharts X B).mapHomologicalComplex upN
    ∃ (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (u : relChartComplex f G ⟶ res.obj K), ∀ L,
      Function.Bijective (fun g : K ⟶ L => u ≫ res.map g) := by
  have := sec9e2_relRestrictCharts_isRightAdjoint X B
  exact sec9e2_adj_complex (Adjunction.ofIsRightAdjoint (relRestrictCharts X B)) _

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The complex of étale sheaves on `X` associated with a
functor on smooth `R`-algebras. -/
def relEtaleComplex (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ :=
  (exists_relEtaleComplex f G).choose

/-- The associated complex is the choice supplied by the universal property on the affine basis. -/
theorem relEtaleComplex_choice (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    relEtaleComplex f G = (exists_relEtaleComplex f G).choose := by
  rw [relEtaleComplex]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A nonnegative injective resolution of the étale complex. -/
theorem exists_relResolution (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type}
    [CommRing B] (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    ∃ (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (i : relEtaleComplex f G ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n) :=
  sec9e2_resolve_nat _

/-- Paper: Complete Theorem I.3.5.5.1, p. 107 ("`𝒦_{X/R}` denotes derived global sections"). Derived
global sections on the small étale site of a smooth `R`-scheme `X` of a functor on smooth
`R`-algebras: the injective resolution evaluated at `X` (generalizing
`Masullo.ADII.Descent.etaleSections` from `ℤ` to the base `R`). -/
def relEtaleSections (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    DerivedCategory (ModuleCat.{0} B) :=
  let Xid : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance
  let Γ := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙ (evaluation _ _).obj (op Xid)
  let K := (Γ.mapHomologicalComplex upN).obj (exists_relResolution f G).choose
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

/-- Compute derived global sections on the chosen nonnegative injective resolution. -/
theorem relEtaleSections_choice (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    relEtaleSections f G =
      let Xid : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance
      let Γ := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙ (evaluation _ _).obj (op Xid)
      let K := (Γ.mapHomologicalComplex upN).obj (exists_relResolution f G).choose
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) := by
  rw [relEtaleSections]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The cohomology `Hⁱ(RΓ(X, G))` of derived global
sections. -/
@[expose] def relCoh (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) (i : ℤ) :
    ModuleCat.{0} B :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} B) i).obj (relEtaleSections f G)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative de Rham cohomology `Pⁱ = Hⁱ_dR(X/R)`. -/
@[expose] def relDeRhamCoh (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (i : ℤ) :
    ModuleCat.{0} R :=
  relCoh f (relDeRham R) i

end Sections

/-! ### Theorem 9.3.1, global part, and Corollary 9.3.2 -/

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

section Rational
open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, (I.3.5.5.2), p. 27, as used before descent in the
proof of the global part. The rational comparison of a model `L` (written `Knat` in
`IsRelativeComplexModel`) holds on diagrams of complexes, not only objectwise in the
derived category:
* for every `m` and `E`, termwise extension of scalars along
  `ratPrecMap : R⟦h⟧ → (R[h]/h^m) ⊗ ℚ` computes the derived one (the comparison map is
  an isomorphism);
* at every precision `m` there is one zigzag of natural cochain maps
  `(R[h]/h^m ⊗ ℚ) ⊗ L → W_m ← (R[h]/h^m ⊗ ℚ) ⊗_R Ω^•_{•/R}`, each a quasi-isomorphism
  at every object;
* the zigzags respect `m`: a natural transition `t : W_{m+1} → W_m` (along
  `ratPrecRed`) is compatible with both legs on generators `1 ⊗ x`. -/
@[expose] def RationalDiagrams {R : Type} [CommRing R]
    (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ) : Prop :=
  let B := fun m : ℕ => Am(R, m) ⊗[ℤ] ℚ
  let f := ratPrecMap R
  let g := fun m => (f m).comp (constIncl R)
  let η := fun {A C : Type} [CommRing A] [CommRing C] (a : A →+* C) =>
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit
  (∀ m E, IsIso ((totalDerivedExtensionScalars.{0,0,0} (f m)).comparison.app
    ((L.obj E).extend ComplexShape.embeddingUpNat))) ∧
  ∃ (W : ∀ m : ℕ, (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} (B m)) ℕ)
    (u : ∀ m, L ⋙ (ModuleCat.extendScalars (f m)).mapHomologicalComplex (.up ℕ) ⟶ W m)
    (v : ∀ m, relDeRham R ⋙ (ModuleCat.extendScalars (g m)).mapHomologicalComplex (.up ℕ) ⟶ W m),
    (∀ m E, QuasiIso ((u m).app E) ∧ QuasiIso ((v m).app E)) ∧
    ∀ m, ∃ t : W (m+1) ⟶ W m ⋙
        (ModuleCat.restrictScalars (ratPrecRed R m)).mapHomologicalComplex (.up ℕ),
      ∀ E n,
        (∀ x : (L.obj E).X n,
          (t.app E).f n (((u (m+1)).app E).f n (((η (f (m+1))).app _) x)) =
            ((u m).app E).f n (((η (f m)).app _) x)) ∧
        (∀ x : ((relDeRham R).obj E).X n,
          (t.app E).f n (((v (m+1)).app E).f n (((η (g (m+1))).app _) x)) =
            ((v m).app E).f n (((η (g m)).app _) x))

end Rational

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A model of the relative complex: `K` has the affine
properties of Theorem 9.3.1 and (9.3.1) (`IsRelativeComplex`), and `Knat` is a
nonnegative complex of `R⟦h⟧`-modules on smooth `R`-algebras, through which derived
global sections on schemes are formed, such that
* each `Knat(E)` is derived `h`-complete;
* degreewise reduction `R ⊗_{R⟦h⟧} Knat(E)` computes derived extension of scalars along
  `R⟦h⟧ → R` (the comparison map is an isomorphism);
* the special-fibre comparison holds on diagrams (Proposition 7.2.2 applied to all maps,
  as the proof uses it before hyperdescent): a single zigzag of natural cochain maps
  `R ⊗ Knat → W ← Ω_{•/R}`, each a quasi-isomorphism at every object (cf.
  `Affine.reduction_as_diagrams`);
* the rational comparison (9.3.1) holds on diagrams of complexes at every precision,
  compatibly with `m` (`RationalDiagrams`), as the Mayer–Vietoris step of the proof
  requires;
* there is a natural quasi-isomorphism `K(E) → Knat(E)`. -/
@[expose] def IsRelativeComplexModel {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
    (Knat : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ) :
    Prop :=
  IsRelativeComplex F K ∧
  RationalDiagrams Knat ∧
  (∀ E, IsDerivedComplete (hIdeal(hat(S ⊗[ℤ] R)))
    (DerivedCategory.Q.obj ((Knat.obj E).extend ComplexShape.embeddingUpNat))) ∧
  (∀ E, IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    (constAug R)).comparison.app ((Knat.obj E).extend ComplexShape.embeddingUpNat))) ∧
  (∃ (W : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
     (u : Knat ⋙ (ModuleCat.extendScalars (constAug R)).mapHomologicalComplex (.up ℕ) ⟶ W)
     (v : relDeRham R ⟶ W), ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E)) ∧
    ∃ κ : K ⋙ ChainAlgebra.evaluation _ ⟶
        Knat ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} hat(S ⊗[ℤ] R)),
      ∀ E, QuasiIso (κ.app E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The global conclusion of Theorem 9.3.1 for a model
`Knat`: for every proper smooth `X/R` all of whose de Rham cohomology modules
`Pⁱ = Hⁱ_dR(X/R)` are finite projective over `R`, each `Hⁱ(𝒦_{X/R})` is finite
projective over `R⟦h⟧`, with reduction `R ⊗_{R⟦h⟧} Hⁱ(𝒦_{X/R}) ≅ Pⁱ`. -/
@[expose] def ProperProjective {R : Type} [CommRing R]
    (Knat : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ) :
    Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f],
    (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧ Module.Projective R (relDeRhamCoh f i)) →
    ∀ i : ℤ, Module.Finite hat(S ⊗[ℤ] R) (relCoh f Knat i) ∧
      Module.Projective hat(S ⊗[ℤ] R) (relCoh f Knat i) ∧
      Nonempty ((ModuleCat.extendScalars (constAug R)).obj (relCoh f Knat i) ≅ relDeRhamCoh f i)

/-- Paper: ADII Theorem 9.3.1 (Conjectures 7.1 and 7.2), p. 26. With an étale framing `F` of
`R` fixed, the relative complex (`exists_relativeComplex`) can be chosen so that, for `X`
proper smooth over `R` with every `Pⁱ = Hⁱ_dR(X/R)` finite projective over `R`, every
`Hⁱ(𝒦_{X/R})` of derived global sections is finite projective over `R⟦h⟧` with reduction
`Pⁱ` (`ProperProjective`). This is also the non-vacuity witness for
`IsRelativeComplexModel` and `ProperProjective`. -/
theorem exists_relativeComplex_proper {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat := by
  sorry

/-- Paper: Complete Corollary I.3.5.5.2 (the connection on relative cohomology), p. 109. With the base
framing `F` of Theorem 9.3.1, for `X` proper smooth over `R` each `Hʲ(𝒦_{X/R})` carries a
`q`-connection in the base directions: commuting operators `Dᵢ`, `i ≤ d`, with
`Dᵢ(rv) = ∂_{q,i}(r)v + γᵢ(r)Dᵢ(v)` for `r ∈ R⟦h⟧`, where `γᵢ` and `∂_{q,i}` are the
dilation and Jackson derivative of the base frame (`QConnection F`). The relative complex
is the one of Theorem 9.3.1, including its global part.
Deviation: the connection is asserted to exist; that it is induced by the base-direction
operators of the cosimplicial model (proof, p. 27; on a relative frame,
`RelFrame.basePartial_commute` and `RelFrame.basePartial_leibniz`) is not recorded. -/
theorem exists_relativeComplex_connection {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat ∧
        ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] (j : ℤ),
          Nonempty (QConnection F (relCoh f Knat j)) := by
  sorry

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109. Joint witness for the relative
model and its connection on the one-variable base (applicable to `ZFrame.polynomial 1`):
for `X = Spec R` and `j = 0` there are a model `(K, L)` of the relative complex with the
global property, proper `f` with finite projective de Rham cohomology, a nonzero
`H⁰(𝒦_{X/R})` (no fibre variables, so `H⁰ = R⟦h⟧`), and a `q`-connection on it whose
operator `D₀` is nonzero (`∂_q(x) = 1`). -/
theorem relative_joint_witness {R : Type} [CommRing R] [Nontrivial R] (F : ZFrame 1 R) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ)
      (C : QConnection F (relCoh (R := R) f L 0)),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      IsProper f ∧ (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧
        Module.Projective R (relDeRhamCoh f i)) ∧ Nontrivial (relCoh (R := R) f L 0) ∧
      C.D 0 ≠ 0 := by sorry

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Joint witness on the polynomial line `R = ℤ[x]`
with a positive-dimensional fibre: there are a model `(K, L)` of the relative complex
with the global property, a smooth `R`-algebra `E` and a relative frame `U` over the base
frame with one fibre variable, such that the relative differential `U.relDifferential 0`
is nonzero (on `R[y]` the `dy` coefficient of `d(y)` is `1`), the relative de Rham
functor is nonzero on `𝟙 E`, and `H⁰(L(E))` is nonzero (constants survive). -/
theorem relative_line_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (E : (smoothAlgebras R).FullSubcategory) (U : RelFrame 1 1 R E.obj),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      U.base = F ∧ U.relDifferential 0 ≠ 0 ∧
      (relDeRham R).map (𝟙 E) ≠ 0 ∧
      ¬ Limits.IsZero ((L.obj E).homology 0) := by sorry

end Masullo.ADII.Scholze
