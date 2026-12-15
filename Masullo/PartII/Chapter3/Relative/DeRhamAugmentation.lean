module

public import Masullo.PartII.Chapter3.Relative.DirectImage
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Masullo.PartII.Chapter3.Relative.DeRhamAugmentation_Imports

/-! The augmentation and the two models of relative de Rham classes in ADIV v1. -/

public section
noncomputable section
namespace Masullo.ADIV.RelativeDiagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry Classical
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) (N : Normalization G)
variable (C : DiagonalChart g)
local notation "Zar" => ObjectProperty.FullSubcategory (above g f C)
local notation "Z₀" => SimplexCategory.mk 0

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. On the affine basis of X_U, take the actual
relative de Rham complex for p, forgetting to abelian groups so that both
absolute and relative forms lie in the same category. -/
@[expose] def formsOnBasis {S : Scheme.{u}} (p : X ⟶ S) : CochainComplex (Zar ⥤ AddCommGrpCat.{u}) ℕ :=
  let j : Zar ⥤ X.Opensᵒᵖ :=
    { obj := fun W => op W.obj.U
      map := fun t => (homOfLE (DiagonalChart.Refines.subset (leOfHom t.hom))).op }
  let F := SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringLeft _ _ _).obj j
  letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  (F.mapHomologicalComplex _).obj (relativeDeRhamComplex p)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The section b dx₁ ∧ ... ∧ dxₙ on a member
of the affine basis for the relative or absolute complex. -/
def simpleForm {S : Scheme.{u}} (p : X ⟶ S) (W : Zar) (n : ℕ)
    (z : Γ(X, W.obj.U)) (x : Fin n → Γ(X, W.obj.U)) :
    ((formsOnBasis f C p).X n).obj W :=
  let B := deRhamAlgebras p
  z • B.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op W.obj.U) n
    (fun j => AlgebraicGeometry.SheafOfModules.exactOne B (op W.obj.U) (x j))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The augmentation of the completed degree-zero
chart to R factors through the first factorial PD quotient. -/
def zeroAugmentation [Smooth g] : C.completedEnvelope 0 N →+* Γ(Y, C.U) :=
  (pdAugmentation_exists C Z₀ 1).exists.choose.comp
    ((pdProjection C Z₀ 1).comp (C.completedReduction 0 N))

/-- Characterizing lemma for `zeroAugmentation` (interface, not a paper item): the
augmentation is the first factorial PD augmentation after completed reduction. -/
theorem zeroAugmentation_def [Smooth g] :
    zeroAugmentation N C = (pdAugmentation_exists C Z₀ 1).exists.choose.comp
      ((pdProjection C Z₀ 1).comp (C.completedReduction 0 N)) := by
  rfl

section Basis
variable {S : CommRingCat.{u}} {Z : Scheme.{u}} (p : Z ⟶ Spec S)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Sections on all opens, with the scalar
action used by affineBaseSections at the whole open. -/
@[expose] def affineOpenModules :=
  let F := (TopCat.Sheaf.pullback CommRingCat.{u} p.base)
  let O := F.obj (Spec S).sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).unit.app (Spec S).sheaf
  let h : (⊤ : Z.Opens) ≤ (TopologicalSpace.Opens.map p.base).obj ⊤ := fun _ _ => trivial
  let φ := ((O.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp (Scheme.ΓSpecIso _).inv.hom
  SheafOfModules.forget (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf O) ⋙
    PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{u} φ)
end Basis

local notation "projU" => morphismRestrict f C.U ≫ C.affine.isoSpec.hom

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The fibre charts as opens of the restricted
source, with restriction induced by refinement. -/
@[expose] def fibreOpens : Zar ⥤ (f ⁻¹ᵁ C.U).toScheme.Opensᵒᵖ where
  obj W := op ((f ⁻¹ᵁ C.U).ι ⁻¹ᵁ W.obj.U)
  map t := (homOfLE ((f ⁻¹ᵁ C.U).ι.preimage_mono (DiagonalChart.Refines.subset (leOfHom t.hom)))).op

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The chosen de Rham resolution restricted
as a single diagram to the affine basis. -/
@[expose] def resolvedBasis : CochainComplex (Zar ⥤ ModuleCat.{u} Γ(Y, C.U)) ℕ :=
  let V := affineOpenModules (projU) ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)
  letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  (V.mapHomologicalComplex _).obj (affineResolution_exists (projU)).choose

section BasisMap

open Stacks.AlgebraicGeometry.AffineOpenDeRham

private theorem ext_on_span {R : Type u} [CommRing R] {T : Type u} {B D : ModuleCat.{u} R}
    {M : AddCommGrpCat.{u}} (v : T → B) (hv : Submodule.span R (Set.range v) = ⊤)
    (e : D ≅ B) (a b : D →+ M)
    (h : ∀ r : R, ∀ x, a (r • e.inv (v x)) = b (r • e.inv (v x))) (y : D) : a y = b y := by
  have hs : e.hom y ∈ Submodule.span R (Set.range v) := hv.symm ▸ Submodule.mem_top
  suffices ∀ r : R, a (r • e.inv (e.hom y)) = b (r • e.inv (e.hom y)) by
    simpa only [one_smul, e.hom_inv_id_apply] using this 1
  generalize e.hom y = z at *
  induction hs using Submodule.span_induction with
  | mem _ hx => obtain ⟨x, rfl⟩ := hx; exact fun r => h r x
  | zero => simp only [map_zero, smul_zero, forall_const]
  | add _ _ _ _ hx hy => intro r; rw [map_add, smul_add, map_add, map_add, hx, hy]
  | smul c _ _ hx => intro r; simp only [map_smul, smul_smul]; exact hx _

private theorem simpleForm_ext (W : Zar) (n : ℕ) {M : AddCommGrpCat.{u}}
    {a b : ((formsOnBasis f C f).X n).obj W ⟶ M}
    (h : ∀ z x, a (simpleForm f C f W n z x) = b (simpleForm f C f W n z x)) : a = b := by
  let := (f.appLE C.U W.obj.U W.property).hom.toAlgebra
  let e := formsSectionsIso f W.obj.affine C.affine W.property n
  let v := fun x : Fin n → Γ(X, W.obj.U) => exteriorPower.ιMulti Γ(X, W.obj.U) n
    fun i => CommRingCat.KaehlerDifferential.d (f := f.appLE C.U W.obj.U W.property) (x i)
  have hs : Submodule.span Γ(X, W.obj.U) (Set.range v) = ⊤ :=
    Crystalline.span_range_ιMulti_eq_top (KaehlerDifferential.D ↑Γ(Y, C.U) ↑Γ(X, W.obj.U))
      (KaehlerDifferential.span_range_derivation _ _) n
  ext y
  refine ext_on_span v hs e a.hom b.hom ?_ y
  intro r x
  have hx : e.inv (v x) = _ := formsSectionsIso_inv_ιMulti_d f W.obj.affine C.affine W.property n x
  rw [hx]
  exact h r x

local notation "baseU" => C.affine.isoSpec.inv ≫ C.U.ι

private theorem fibre_square : (f ⁻¹ᵁ C.U).ι ≫ f = (projU) ≫ (baseU) := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]

private def basisPullback :
    let F := affineOpenModules (projU) ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C) ⋙
      (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
    letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    formsOnBasis f C f ⟶ (F.mapHomologicalComplex _).obj (relativeDeRhamComplex (projU)) := by
  let j : Zar ⥤ X.Opensᵒᵖ :=
    { obj := fun W => op W.obj.U
      map := fun t => (homOfLE (DiagonalChart.Refines.subset (leOfHom t.hom))).op }
  let D := TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
    (Functor.whiskeringLeft _ _ _).obj j
  letI : D.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact (D.mapHomologicalComplex _).map
    (Scheme.Hom.deRhamAbelianPushforwardMap (f ⁻¹ᵁ C.U).ι f (projU) (baseU) (fibre_square f C))

private theorem basisPullback_apply (W : Zar) (n : ℕ) (z : Γ(X, W.obj.U))
    (x : Fin n → Γ(X, W.obj.U)) :
    let U := op ((f ⁻¹ᵁ C.U).ι ⁻¹ᵁ W.obj.U)
    let q := (f ⁻¹ᵁ C.U).ι.app W.obj.U
    let D := deRhamAlgebras (projU)
    ((basisPullback f C).f n).app W (simpleForm f C f W n z x) =
      (q z • D.exterior.toPresheafGradedAlgebra.homogeneousProdLeft U n
        (fun k => AlgebraicGeometry.SheafOfModules.exactOne D U (q (x k)))) := by
  let p := projU
  let i := (f ⁻¹ᵁ C.U).ι
  let k := C.affine.isoSpec.inv ≫ C.U.ι
  let U := op W.obj.U
  let ω := (Scheme.Hom.deRhamAlgebras f).exterior.toPresheafGradedAlgebra.homogeneousProdLeft
    U n fun j => AlgebraicGeometry.SheafOfModules.exactOne (Scheme.Hom.deRhamAlgebras f) U (x j)
  refine (Scheme.Hom.deRhamFormsPushforwardHom_smul i f p k (fibre_square f C) n U z ω).trans ?_
  exact congrArg (fun v : ((deRhamAlgebras p).exterior.piece n).val.obj (op (i ⁻¹ᵁ W.obj.U)) =>
    i.app W.obj.U z • v)
    (Scheme.Hom.deRhamFormsPushforwardHom_homogeneousProdLeft i f p k (fibre_square f C) U n x)

end BasisMap

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Chart restriction into the resolution is
characterized on all exterior monomials by pullback to the corresponding
open of the restricted source followed by the given resolution map. -/
theorem basisResolution_exists :
    let p := projU
    let j := fibreOpens f C
    let I := (affineResolution_exists p).choose
    let ι := (affineResolution_exists p).choose_spec.2.choose
    let V := (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
    ∃! t : formsOnBasis f C f ⟶ (V.mapHomologicalComplex _).obj (resolvedBasis f C),
      ∀ (W : Zar) (n : ℕ) (z : Γ(X, W.obj.U)) (x : Fin n → Γ(X, W.obj.U)),
        let U := op ((f ⁻¹ᵁ C.U).ι ⁻¹ᵁ W.obj.U)
        let q := (f ⁻¹ᵁ C.U).ι.app W.obj.U
        let D := deRhamAlgebras p
        (t.f n).app W (simpleForm f C f W n z x) =
          (ι.f n).val.app U (q z • D.exterior.toPresheafGradedAlgebra.homogeneousProdLeft U n
            (fun k => AlgebraicGeometry.SheafOfModules.exactOne D U (q (x k)))) := by
  intro p j _I ι V
  let F := affineOpenModules p ⋙ (Functor.whiskeringLeft _ _ _).obj j ⋙ V
  let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  refine existsUnique_of_exists_of_unique ⟨basisPullback f C ≫ (F.mapHomologicalComplex _).map ι, ?_⟩ ?_
  · intro W n z x
    exact congrArg ((ι.f n).val.app (j.obj W)) (basisPullback_apply f C W n z x)
  · intro a b ha hb
    apply HomologicalComplex.Hom.ext
    funext n
    apply NatTrans.ext
    funext W
    exact simpleForm_ext f C W n fun z x => (ha W n z x).trans (hb W n z x).symm

section ScalarClasses
variable {R : Type u} [CommRing R]

private theorem singleFreeToDerived_surjective (j : ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    Function.Surjective (fun x : (CochainComplex.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ L =>
      (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app (ModuleCat.of R R) ≫
        DerivedCategory.Q.map x) := by
  let M := ModuleCat.of R R
  let P := (CochainComplex.singleFunctor _ j).obj M
  let F := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let α := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom
  let β := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) j).app M
  have (i : ℤ) : Projective (P.X i) := by
    by_cases h : i = j
    · subst i
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ j M).symm
        (ModuleCat.projective_of_categoryTheory_projective M)
    · exact (HomologicalComplex.isZero_single_obj_X _ j M i h).projective
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P j
  intro z
  obtain ⟨w, hw⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (F.obj L)).surjective
    (α.app P ≫ β.inv ≫ z ≫ (DerivedCategory.quotientCompQhIso _).inv.app L)
  obtain ⟨x, rfl⟩ := F.map_surjective w
  refine ⟨x, ?_⟩
  change β.hom ≫ DerivedCategory.Q.map x = z
  have hn : DerivedCategory.Qh.map (F.map x) ≫ α.app L = α.app P ≫ DerivedCategory.Q.map x :=
    α.naturality x
  apply (cancel_epi (α.app P ≫ β.inv)).mp
  calc
    _ = α.app P ≫ DerivedCategory.Q.map x := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = DerivedCategory.Qh.map (F.map x) ≫ α.app L := hn.symm
    _ = _ := by
      rw [hw]
      have h : (DerivedCategory.quotientCompQhIso _).inv.app L ≫ α.app L = 𝟙 _ :=
        Iso.inv_hom_id_app _ L
      simp only [Category.assoc, h, Category.comp_id]

private theorem uliftInt_hom_ext {M : AddCommGrpCat.{u}}
    {x y : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M} (h : x (ULift.up 1) = y (ULift.up 1)) : x = y := by
  ext ⟨n⟩
  have hn : (ULift.up n : ULift.{u} ℤ) = n • (ULift.up 1 : ULift.{u} ℤ) := by
    apply ULift.ext
    change n = n * 1
    rw [mul_one]
  rw [hn, map_zsmul, map_zsmul, h]

end ScalarClasses

section Restrictions

open HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat

variable {D H B : Type*} [Category* D] [Category* H] [Category* B]
  [HasZeroMorphisms D] [HasZeroObject D] [Preadditive H] [HasZeroObject H]
  [Preadditive B] [HasZeroObject B]
  {V : D ⥤ H} [V.PreservesZeroMorphisms] {F : H ⥤ B} [F.Additive]
  {P : D ⥤ B} [P.PreservesZeroMorphisms]
  {R : H} {Z : B} (σ : V ⋙ F ⟶ P) (v : Z ⟶ F.obj R) (I : CochainComplex D ℕ) (j : ℤ)

/-- Send a cocycle to its compatible family of restrictions, including the
change between extending by zero before and after taking sections. -/
private def restrictCocycle :
    ((CochainComplex.singleFunctor _ j).obj R ⟶ (V.mapHomologicalComplex _).obj (I.extend emb)) →+
      ((CochainComplex.singleFunctor _ j).obj Z ⟶ ((P.mapHomologicalComplex _).obj I).extend emb) :=
  AddMonoidHom.mk' (fun x =>
    (CochainComplex.singleFunctor _ j).map v ≫
    (singleMapHomologicalComplex F (.up ℤ) j).inv.app R ≫
    (F.mapHomologicalComplex _).map x ≫
    (σ.mapHomologicalComplex _).app (I.extend emb) ≫
    (mapHomologicalComplexExtendIso P I emb).inv) (by
      intro x y
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add])

private theorem restrictCocycle_app
    (x : (CochainComplex.singleFunctor _ j).obj R ⟶ (V.mapHomologicalComplex _).obj (I.extend emb))
    (n : ℕ) (hn : (n : ℤ) = j) :
    (singleObjXSelf (.up ℤ) j Z).inv ≫ (restrictCocycle σ v I j x).f j ≫
        (((P.mapHomologicalComplex _).obj I).extendXIso emb (i := n) hn).hom =
      v ≫ F.map ((singleObjXSelf (.up ℤ) j R).inv ≫ x.f j ≫ V.map (I.extendXIso emb hn).hom) ≫
        σ.app (I.X n) := by
  let e := mapHomologicalComplexExtendIso P I emb
  have he : e.inv.f j ≫ (((P.mapHomologicalComplex _).obj I).extendXIso emb (i := n) hn).hom =
      P.map (I.extendXIso emb hn).hom := by
    apply (cancel_epi (e.hom.f j)).mp
    have h : e.hom.f j ≫ e.inv.f j = 𝟙 _ := congrArg (fun t => t.f j) e.hom_inv_id
    rw [← Category.assoc, h, Category.id_comp, mapHomologicalComplexExtendIso_hom_f P I emb hn,
      Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id]
    exact (Category.comp_id _).symm
  dsimp only [e] at he
  have hs : σ.app ((I.extend emb).X j) ≫ P.map (I.extendXIso emb hn).hom =
      F.map (V.map (I.extendXIso emb hn).hom) ≫ σ.app (I.X n) :=
    (σ.naturality _).symm
  simp only [restrictCocycle, AddMonoidHom.mk'_apply, CochainComplex.singleFunctor, comp_f,
    single_map_f_self, singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  erw [he, hs]

end Restrictions

private theorem classEquiv {T U : Type*} [AddCommGroup T] [AddCommGroup U]
    {B : Type*} [Category* B] [Preadditive B] {Z E Ω : B}
    (inc : Ω ⟶ E) [IsIso inc] (a : T →+ U) (b : T →+ (Z ⟶ E))
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hk : ∀ x, b x = 0 ↔ a x = 0) :
    ∃ e : U ≃+ (Z ⟶ Ω), ∀ x, e (a x) ≫ inc = b x := by
  let b' : {g : T →+ (Z ⟶ E) // a.ker ≤ g.ker} := ⟨b, fun x hx => (hk x).mpr hx⟩
  let t := a.liftOfSurjective ha b'
  have ht (x : T) : t (a x) = b x :=
    a.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ha) b' x
  let s : U →+ (Z ⟶ Ω) := AddMonoidHom.mk' (fun x => t x ≫ inv inc)
    (by intro x y; rw [map_add, Preadditive.add_comp])
  have hs (x : T) : s (a x) ≫ inc = b x := by
    change (t (a x) ≫ inv inc) ≫ inc = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ht]
  refine ⟨AddEquiv.ofBijective s ⟨?_, ?_⟩, hs⟩
  · apply (injective_iff_map_eq_zero s).mpr
    intro u hu
    obtain ⟨x, rfl⟩ := ha u
    exact (hk x).mp (by rw [← hs, hu, zero_comp])
  · intro y
    obtain ⟨x, hx⟩ := hb (y ≫ inc)
    exact ⟨a x, (cancel_mono inc).mp ((hs x).trans hx)⟩

section PointDescent

variable {J T : Type u} [Category.{u} J]

private theorem abDiagramInjectives (J : Type u) [Category.{u} J] :
    EnoughInjectives (J ⥤ AddCommGrpCat.{u}) := by
  let : AB5OfSize.{u,u} (J ⥤ AddCommGrpCat.{u}) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (J ⥤ AddCommGrpCat.{u}) := HasSeparator.of_equivalence
    ((opOpEquivalence J).congrLeft (E := AddCommGrpCat.{u}))
  let : IsGrothendieckAbelian.{u} (J ⥤ AddCommGrpCat.{u}) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

attribute [local instance] abDiagramInjectives

private theorem abLimAdditive : (lim : (J ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).Additive where
  map_add {F G f g} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]

attribute [local instance] abLimAdditive

/-- For each point the charts containing it form a nonempty filtered subcategory,
closed under passing to the source of a restriction. -/
private structure Neighbourhoods (J T : Type u) [Category.{u} J] where
  mem : T → ObjectProperty J
  down {i j : J} (g : i ⟶ j) (x : T) : mem x j → mem x i
  filtered (x : T) : IsFiltered (mem x).FullSubcategory

namespace Neighbourhoods

private def sections (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u}) : J ⥤ AddCommGrpCat.{u} where
  obj j := AddCommGrpCat.of (∀ x, PLift (D.mem x j) → M x)
  map g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun a x h => a x ⟨D.down g x h.down⟩) (fun _ _ => rfl))

private def atPoint (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u}) (x : T)
    (j : (D.mem x).FullSubcategory) :
    (D.sections M).obj j.obj ⟶ M x :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a => a x ⟨j.property⟩) (fun _ _ => rfl))

private def stalkCone (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u})
    {F : J ⥤ AddCommGrpCat.{u}} (φ : F ⟶ D.sections M) (x : T) :
    Cocone ((D.mem x).ι ⋙ F) where
  pt := M x
  ι :=
    { app := fun j => φ.app j.obj ≫ D.atPoint M x j
      naturality := by
        intro i j g
        change F.map g.hom ≫ φ.app _ ≫ _ = _ ≫ 𝟙 _
        rw [← Category.assoc, φ.naturality, Category.comp_id]
        rfl }

/-- Taking the filtered colimit over the charts containing a point preserves
monomorphisms. Extend at each point, then combine the resulting maps. -/
private theorem injective_sections (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u})
    [∀ x, Injective (M x)] : Injective (D.sections M) := by
  constructor
  intro F G φ i hi
  let ρ (x : T) := Functor.whiskerLeft (D.mem x).ι i
  have hρ (x : T) : Mono (colim.map (ρ x)) := by
    let := D.filtered x
    have : Mono (ρ x) := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      exact fun j => inferInstanceAs (Mono (i.app j.obj))
    exact Functor.map_mono _ _
  let k (x : T) := Injective.factorThru (J := M x) (colimit.desc _ (D.stalkCone M φ x)) (colim.map (ρ x))
  let a (x : T) (j : (D.mem x).FullSubcategory) := colimit.ι ((D.mem x).ι ⋙ G) j ≫ k x
  let ψ : G ⟶ D.sections M :=
    { app := fun j => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun y x h => a x ⟨j, h.down⟩ y)
        (fun y z => funext fun x => funext fun h => map_add (a x ⟨j, h.down⟩).hom y z))
      naturality := by
        intro j j' g
        ext y
        funext x h
        let g' : (⟨j, D.down g x h.down⟩ : (D.mem x).FullSubcategory) ⟶
            ⟨j', h.down⟩ := ObjectProperty.homMk g
        exact ConcreteCategory.congr_hom (colimit.w_assoc ((D.mem x).ι ⋙ G) g' (k x)) y }
  refine ⟨ψ, ?_⟩
  ext j y
  funext x h
  let j' : (D.mem x).FullSubcategory := ⟨j, h.down⟩
  have he : (ρ x).app j' ≫ a x j' = (D.stalkCone M φ x).ι.app j' := by
    dsimp only [a, k]
    erw [← colimit.ι_map_assoc, Injective.comp_factorThru, colimit.ι_desc]
  exact ConcreteCategory.congr_hom he y

private def mapSections (D : Neighbourhoods J T) {M N : T → AddCommGrpCat.{u}}
    (φ : ∀ x, M x ⟶ N x) : D.sections M ⟶ D.sections N where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a x h => φ x (a x h))
    (fun a b => funext fun x => funext fun h => map_add (φ x).hom (a x h) (b x h)))

private theorem pointGlue (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u})
    (s : ∀ j, (D.sections M).obj j)
    (hs : ∀ {i j} (g : i ⟶ j), (D.sections M).map g (s i) = s j) :
    ∃ b : ∀ x, M x, ∀ j x h, s j x h = b x := by
  let atX (x : T) : (D.mem x).FullSubcategory := (D.filtered x).nonempty.some
  refine ⟨fun x => s (atX x).obj x ⟨(atX x).property⟩, ?_⟩
  intro j x h
  let := D.filtered x
  obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs
    (⟨j, h.down⟩ : (D.mem x).FullSubcategory) (atX x)
  exact (congrArg (fun a : (D.sections M).obj k.obj => a x ⟨k.property⟩) (hs f.hom)).trans
    (congrArg (fun a : (D.sections M).obj k.obj => a x ⟨k.property⟩) (hs g.hom)).symm

private theorem lim_epi (D : Neighbourhoods J T) {M N : T → AddCommGrpCat.{u}}
    (φ : ∀ x, M x ⟶ N x) [∀ x, Epi (φ x)] : Epi (lim.map (D.mapSections φ)) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨b, hb⟩ := D.pointGlue N (fun j => limit.π (D.sections N) j y)
    (fun g => ConcreteCategory.congr_hom (limit.w (D.sections N) g) y)
  choose a ha using fun x => (AddCommGrpCat.epi_iff_surjective (φ x)).mp (by infer_instance) (b x)
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let c : Cone (D.sections M) :=
    { pt := Z
      π := { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.mk'
               (fun z x _ => z.down • a x) (by intro z w; funext x h; exact add_smul _ _ _)) } }
  refine ⟨limit.lift _ c (ULift.up 1), ?_⟩
  apply Concrete.limit_ext
  intro j
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, lim_map,
    limMap_π, limit.lift_π_assoc]
  funext x h
  exact ((congrArg (φ x).hom (one_smul ℤ (a x))).trans (ha x)).trans (hb _ x h).symm

private theorem sections_shortExact (D : Neighbourhoods J T)
    {M N P : T → AddCommGrpCat.{u}} (i : ∀ x, M x ⟶ N x) (p : ∀ x, N x ⟶ P x)
    (w : ∀ x, i x ≫ p x = 0) (h : ∀ x, (ShortComplex.mk _ _ (w x)).ShortExact) :
    ∃ e : D.mapSections i ≫ D.mapSections p = 0, (ShortComplex.mk _ _ e).ShortExact := by
  have hz : D.mapSections i ≫ D.mapSections p = 0 := by
    ext j a
    funext x h
    exact ConcreteCategory.congr_hom (w x) (a x h)
  have hm : Mono (D.mapSections i) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b hab
    funext x u
    exact (AddCommGrpCat.mono_iff_injective (i x)).mp (h x).mono_f
      (congrArg (fun v : (D.sections N).obj j => v x u) hab)
  have he : Epi (D.mapSections p) := by
    apply (NatTrans.epi_iff_epi_app _).mpr
    intro j
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro b
    choose a ha using fun x u => (AddCommGrpCat.epi_iff_surjective (p x)).mp
      (h x).epi_g (b x u)
    exact ⟨a, funext fun x => funext fun u => ha x u⟩
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ hm he⟩
  let S := ShortComplex.mk _ _ hz
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j => ?_
  let E := (evaluation J AddCommGrpCat.{u}).obj j
  refine IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp
    (show (S.map E).Exact from ?_)) (S.mapHomologyIso E).symm
  rw [ShortComplex.ab_exact_iff]
  intro b hb
  choose a ha using fun x u => (ShortComplex.ab_exact_iff _).mp (h x).exact
    (b x u) (congrArg (fun v : (D.sections P).obj j => v x u) hb)
  exact ⟨a, funext fun x => funext fun u => ha x u⟩

/-- Products of point diagrams have no higher limits. Embed the values into
injectives, and lift degree-zero compatible sections point by point. -/
private theorem lim_vanish (D : Neighbourhoods J T) (M : T → AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((lim.rightDerived (n+1)).obj (D.sections M)) := by
  induction n generalizing M with
  | _ =>
    let I (x : T) := Injective.under (M x)
    let i (x : T) : M x ⟶ I x := Injective.ι (M x)
    let p (x : T) := cokernel.π (i x)
    have hs (x : T) : (ShortComplex.mk _ _ (cokernel.condition (i x))).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (i x))
        mono_f := inferInstanceAs (Mono (Injective.ι (M x))) }
    obtain ⟨e, h⟩ := D.sections_shortExact i p _ hs
    have : ∀ x, Injective (I x) := fun x => Injective.injective_under _
    have := D.injective_sections I
    have h₂ (k : ℕ) : IsZero ((lim.rightDerived (k+1)).obj (D.sections I)) :=
      lim.isZero_rightDerived_obj_injective_succ k _
    first
    | exact Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_X₁ h lim _
        (by solve_by_elim) (h₂ _)
    | refine Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_X₁_of_epi h lim 0 ?_ (h₂ 0)
      have : ∀ x, Epi (p x) := fun x => inferInstanceAs (Epi (cokernel.π (i x)))
      have := D.lim_epi p
      exact epi_of_epi_fac (lim.rightDerivedZeroIsoSelf.inv.naturality (D.mapSections p)).symm

end Neighbourhoods
end PointDescent

section SheafDescent

open TopologicalSpace
open AlgebraicGeometry.SheafOfModules
attribute [local instance] abDiagramInjectives abLimAdditive

variable {J : Type u} [Category.{u} J] {Z : TopCat.{u}}
    {O : TopCat.Sheaf RingCat.{u} Z} (M : _root_.SheafOfModules.{u} O)

private def points (x : Z) := skyscraperObj O x (stalkObj O x M)

private def pointUnit : M ⟶ ∏ᶜ points M :=
  Pi.lift (fun x => stalkSkyscraperUp O x M (stalkObj O x M) (𝟙 _))

private theorem pointMono : Mono (pointUnit M) := by
  constructor
  intro F i j he
  apply _root_.SheafOfModules.hom_ext
  apply PresheafOfModules.Hom.ext
  ext U a
  apply TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩
  intro x hx
  have eq := congrArg (· ≫ Pi.π (points M) x) he
  erw [pointUnit, Category.assoc, Category.assoc, Pi.lift_comp_π] at eq
  exact congrArg (fun t => (t.val.app U a) ⟨hx⟩) eq

private def values (x : Z) := AddCommGrpCat.of (stalkObj O x M)

private def pointEvaluation (U : (Opens Z)ᵒᵖ) :
    ((∏ᶜ points M : _root_.SheafOfModules.{u} O).val.presheaf.obj U) ⟶
      AddCommGrpCat.of (∀ x, PLift (x ∈ U.unop) → values M x) :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a x => (Pi.π (points M) x).val.app U a)
    (fun a b => funext fun x => map_add ((Pi.π (points M) x).val.app U).hom a b))

private theorem pointEvaluation_iso (U : (Opens Z)ᵒᵖ) : IsIso (pointEvaluation M U) := by
  let E := _root_.SheafOfModules.evaluation O U ⋙ forget₂ _ AddCommGrpCat
  let e := (PreservesProduct.iso E (points M))
  let F := fun x => E.obj (points M x)
  have h : Function.Bijective ((Concrete.productEquiv F) ∘ e.hom) :=
    (Concrete.productEquiv F).bijective.comp (ConcreteCategory.bijective_of_isIso e.hom)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have eq : ⇑(pointEvaluation M U).hom = (fun a => (Concrete.productEquiv F) (e.hom a) : _ → _) := by
    funext a x
    rw [Concrete.productEquiv_apply_apply]
    exact (ConcreteCategory.congr_hom (piComparison_comp_π E (points M) x) a).symm
  exact (congrArg Function.Bijective eq).mpr h

private def abSections (r : J ⥤ (Opens Z)ᵒᵖ) (O : TopCat.Sheaf RingCat.{u} Z) :=
  _root_.SheafOfModules.forget.{u} O ⋙ PresheafOfModules.toPresheaf O.obj ⋙
    (Functor.whiskeringLeft _ _ _).obj r

private def chartNbhd (r : J ⥤ (Opens Z)ᵒᵖ)
    (hf : ∀ x, IsFiltered (ObjectProperty.FullSubcategory
      (fun j : J => x ∈ (r.obj j).unop))) : Neighbourhoods J Z where
  mem x j := x ∈ (r.obj j).unop
  down g _ h := leOfHom (r.map g).unop h
  filtered := hf

/-- Embed the sheaf into the product of the skyscrapers of its stalks.
Injectivity splits this map before restriction to the chart diagram. -/
private theorem abSections_vanish (r : J ⥤ (Opens Z)ᵒᵖ)
    (hf : ∀ x, IsFiltered (ObjectProperty.FullSubcategory
      (fun j : J => x ∈ (r.obj j).unop))) [Injective M] (n : ℕ) :
    IsZero ((lim.rightDerived (n+1)).obj ((abSections r O).obj M)) := by
  have := pointMono M
  let t : Retract M (∏ᶜ points M) :=
    ⟨pointUnit M, Injective.factorThru (𝟙 M) (pointUnit M), Injective.comp_factorThru _ _⟩
  let φ : (abSections r O).obj (∏ᶜ points M) ⟶ (chartNbhd r hf).sections (values M) :=
    { app := fun j => pointEvaluation M (r.obj j)
      naturality := by
        intro j k f
        ext a
        funext x
        exact (PresheafOfModules.naturality_apply (Pi.π (points M) x).val (r.map f) a) }
  have : IsIso φ := (NatTrans.isIso_iff_isIso_app _).mpr (fun j => pointEvaluation_iso M _)
  exact (((chartNbhd r hf).lim_vanish (values M) n).of_iso
    ((lim.rightDerived (n+1)).mapIso (asIso φ))).of_retract
      ((t.map (abSections r O)).map (lim.rightDerived (n+1)))

end SheafDescent

section Glue

open TopologicalSpace
variable {J : Type u} [Category.{u} J] {Z : TopCat.{u}} (r : J ⥤ (Opens Z)ᵒᵖ)

private theorem glueBasis (hf : ∀ x, IsFiltered (ObjectProperty.FullSubcategory
      (fun j : J => x ∈ (r.obj j).unop))) (H : TopCat.Sheaf AddCommGrpCat.{u} Z)
    (s : ∀ j, H.obj.obj (r.obj j))
    (hs : ∀ {i j} (g : i ⟶ j), H.obj.map (r.map g) (s i) = s j) :
    ∃! a : H.obj.obj (op ⊤), ∀ j, H.obj.map (homOfLE
      (show (r.obj j).unop ≤ ⊤ from le_top)).op a = s j := by
  let U := fun j => (r.obj j).unop
  have hc : ⊤ ≤ iSup U := by
    intro x _
    obtain ⟨j⟩ := (hf x).nonempty
    exact le_iSup U j.obj j.property
  apply H.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc s
  intro i j
  let K := Σ k, (i ⟶ k) × (j ⟶ k)
  let V : K → Opens Z := fun k => U k.1
  let B := U i ⊓ U j
  have sub (k : K) : V k ≤ B :=
    le_inf (leOfHom (r.map k.2.1).unop) (leOfHom (r.map k.2.2).unop)
  have hcov : B ≤ iSup V := by
    intro x hx
    let D : ObjectProperty J := fun j => x ∈ U j
    let : IsFiltered D.FullSubcategory := hf x
    obtain ⟨k, g, g', _⟩ := IsFilteredOrEmpty.cocone_objs
      (⟨i, hx.1⟩ : D.FullSubcategory) ⟨j, hx.2⟩
    exact le_iSup V ⟨k.obj, g.hom, g'.hom⟩ k.property
  apply H.eq_of_locally_eq' V B (fun k => homOfLE (sub k)) hcov
  intro k
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← H.obj.map_comp, ← H.obj.map_comp]
  exact (hs k.2.1).trans (hs k.2.2).symm

end Glue

section CochainClasses

open HomologicalComplex

variable {B H : Type*} [Category* B] [Category* H] [Abelian B] [Abelian H]
    {P : B} {M : H} {K : CochainComplex B ℤ} {L : CochainComplex H ℤ} {j : ℤ}
local notation "S" => CochainComplex.singleFunctor
local notation "Hq" => HomotopyCategory.quotient
local notation "Sh" => ComplexShape.up ℤ

private def component (x : (S _ j).obj P ⟶ K) : P ⟶ K.X j :=
  (singleObjXSelf Sh j P).inv ≫ x.f j

private theorem component_cycle (x : (S _ j).obj P ⟶ K) (i : ℤ) :
    component x ≫ K.d j i = 0 := by
  rw [component, Category.assoc, x.comm, single_obj_d,
    zero_comp, comp_zero]

private theorem eq_component (x y : (S _ j).obj P ⟶ K)
    (h : component x = component y) : x = y :=
  from_single_hom_ext ((cancel_epi (singleObjXSelf Sh j P).inv).mp h)

private theorem homotopic_iff (x y : (S _ j).obj P ⟶ K) :
    Nonempty (Homotopy x y) ↔ ∃ b : P ⟶ K.X (j-1),
      component x = b ≫ K.d (j-1) j + component y := by
  have hj : (Sh).Rel (j-1) j := sub_add_cancel j 1
  have hj' : (Sh).Rel j (j+1) := rfl
  constructor
  · rintro ⟨h⟩
    refine ⟨(singleObjXSelf Sh j P).inv ≫ h.hom j (j-1), ?_⟩
    rw [component, h.comm, dNext_eq _ hj', prevD_eq _ hj,
      single_obj_d, zero_comp, zero_add, Preadditive.comp_add, Category.assoc]
    rfl
  · rintro ⟨b, hb⟩
    let A := (S _ j).obj P
    let h : ∀ i k : ℤ, (Sh).Rel k i → (A.X i ⟶ K.X k) :=
      fun i k _ => if hi : i = j then if hk : k = j-1 then
        (singleObjXIsoOfEq Sh j P i hi).hom ≫ b ≫ (K.XIsoOfEq hk).inv else 0 else 0
    refine ⟨Homotopy.equivSubZero.symm ?_⟩
    have he : x - y = Homotopy.nullHomotopicMap' h := by
      apply eq_component
      rw [component, component, Homotopy.nullHomotopicMap'_f hj hj', sub_f_apply,
        Preadditive.comp_sub, single_obj_d, zero_comp, zero_add]
      refine (sub_eq_iff_eq_add.mpr hb).trans ?_
      simp only [h, dite_true, ← Category.assoc]
      rw [show (singleObjXIsoOfEq Sh j P j rfl).hom = (singleObjXSelf Sh j P).hom from rfl,
        Iso.inv_hom_id, Category.id_comp, show (K.XIsoOfEq (rfl : j-1 = j-1)).inv = 𝟙 _ from rfl, Category.comp_id]
    rw [he]
    exact Homotopy.nullHomotopy' h

/-- Every class has a cocycle representative, and two representatives yield
the same class precisely when they are homotopic. -/
private def Represents {T : Type*} (a : ((S _ j).obj P ⟶ K) → T) : Prop :=
  Function.Surjective a ∧ ∀ x y, a x = a y ↔ Nonempty (Homotopy x y)

private theorem represents_Q (A K : CochainComplex B ℤ)
    (h : Function.Bijective (DerivedCategory.Qh.map :
      ((Hq _ _).obj A ⟶ (Hq _ _).obj K) → _)) :
    Function.Surjective (DerivedCategory.Q.map : (A ⟶ K) → _) ∧ ∀ x y : A ⟶ K,
      DerivedCategory.Q.map x = DerivedCategory.Q.map y ↔ Nonempty (Homotopy x y) := by
  let W := Hq B Sh
  let e := DerivedCategory.quotientCompQhIso B
  constructor
  · intro z
    obtain ⟨v, hv⟩ := h.surjective (e.hom.app A ≫ z ≫ e.inv.app K)
    obtain ⟨x, rfl⟩ := W.map_surjective v
    refine ⟨x, (cancel_epi (e.hom.app A)).mp ?_⟩
    refine (e.hom.naturality x).symm.trans ?_
    change DerivedCategory.Qh.map (W.map x) ≫ e.hom.app K = _
    rw [hv, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro x y
    refine ⟨fun hxy => ⟨HomotopyCategory.homotopyOfEq x y (h.injective ?_)⟩,
      fun ⟨hx⟩ => DerivedCategory.Q_map_eq_of_homotopy B hx⟩
    apply (cancel_mono (e.hom.app K)).mp
    exact (e.hom.naturality x).trans ((congrArg (e.hom.app A ≫ ·) hxy).trans
      (e.hom.naturality y).symm)

private theorem represents_projective (P : B) [Projective P] (j : ℤ) (K : CochainComplex B ℤ) :
    Represents (DerivedCategory.Q.map : ((S _ j).obj P ⟶ K) → _) := by
  let A := (S _ j).obj P
  have (i : ℤ) : Projective (A.X i) := by
    by_cases h : i = j
    · subst i
      exact Projective.of_iso (singleObjXSelf _ j P).symm inferInstance
    · exact (isZero_single_obj_X _ j P i h).projective
  have : A.IsKProjective := CochainComplex.isKProjective_of_projective A j
  exact represents_Q A K (CochainComplex.IsKProjective.Qh_map_bijective A _)

private theorem represents_precomp [Projective P] {K' : CochainComplex B ℤ} {T : Type*}
    (f : K ⟶ K') [QuasiIso f] {a : ((S _ j).obj P ⟶ K') → T} (ha : Represents a) :
    Represents (fun x : (S _ j).obj P ⟶ K => a (x ≫ f)) := by
  have h := represents_projective P j K
  have h' := represents_projective P j K'
  constructor
  · intro z
    obtain ⟨y, rfl⟩ := ha.1 z
    obtain ⟨x, hx⟩ := h.1 (DerivedCategory.Q.map y ≫ inv (DerivedCategory.Q.map f))
    refine ⟨x, (ha.2 _ _).mpr ((h'.2 _ _).mp ?_)⟩
    rw [Functor.map_comp, hx, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro x y
    rw [ha.2, ← h'.2, Functor.map_comp, Functor.map_comp, cancel_mono, h.2]

private theorem transfer_classes {T : Type*} {a : ((S _ j).obj M ⟶ L) → T} (ha : Represents a)
    (e : ∀ i, (P ⟶ K.X i) ≃+ (M ⟶ L.X i))
    (hd : ∀ i k (x : P ⟶ K.X i), e k (x ≫ K.d i k) = e i x ≫ L.d i k) :
    ∃ t : ((S _ j).obj P ⟶ K) → ((S _ j).obj M ⟶ L),
      (∀ x, component (t x) = e j (component x)) ∧ Represents (fun x => a (t x)) := by
  have hc (x : (S _ j).obj P ⟶ K) (k : ℤ) (_ : (Sh).Rel j k) :
      e j (component x) ≫ L.d j k = 0 := by
    rw [← hd, component_cycle, map_zero]
  let t := fun x => mkHomFromSingle _ (hc x)
  have ht (x) : component (t x) = e j (component x) := by
    dsimp only [t]
    rw [component, mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  refine ⟨t, ht, ?_, ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ := ha.1 z
    obtain ⟨p, hp⟩ := (e j).surjective (component y)
    have hp' (k : ℤ) (_ : (Sh).Rel j k) : p ≫ K.d j k = 0 := by
      apply (e k).injective
      rw [hd, hp, component_cycle, map_zero]
    refine ⟨mkHomFromSingle p hp', congrArg a (eq_component _ _ ?_)⟩
    rw [ht, component, mkHomFromSingle_f, Iso.inv_hom_id_assoc, hp]
  · intro x y
    rw [ha.2, homotopic_iff, homotopic_iff, ht, ht]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨p, rfl⟩ := (e (j-1)).surjective b
      exact ⟨p, (e j).injective (by rw [map_add, hd, hb])⟩
    · rintro ⟨b, hb⟩
      exact ⟨e _ b, by rw [hb, map_add, hd]⟩

end CochainClasses

section DiagramClasses

open HomologicalComplex
attribute [local instance] abDiagramInjectives abLimAdditive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
local notation "Sh" => ComplexShape.up ℤ
local notation "S" => CochainComplex.singleFunctor
local notation "emb" => ComplexShape.embeddingUpNat
variable {J : Type u} [Category.{u} J]

private theorem int_projective : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors {E X} f e he := by
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective e).mp he (f (ULift.up 1))
    refine ⟨AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun z : ULift.{u} ℤ => z.down • a)
      (fun x y => add_smul x.down y.down a)), uliftInt_hom_ext ?_⟩
    change e ((1 : ℤ) • a) = _
    rw [one_smul, ha]

private theorem abConstAdditive : (Functor.const J (C := AddCommGrpCat.{u})).Additive :=
  ⟨by intros; rfl⟩

attribute [local instance] abConstAdditive

variable {D H : Type*} [Category* D] [Category* H]
    [HasZeroMorphisms D] [HasZeroObject D] [Abelian H]
    {V : D ⥤ H} [V.PreservesZeroMorphisms]
    {F : H ⥤ (J ⥤ AddCommGrpCat.{u})} [F.Additive]
    {P : D ⥤ (J ⥤ AddCommGrpCat.{u})} [P.PreservesZeroMorphisms]
    {R : H} {Z : AddCommGrpCat.{u}} (σ : V ⋙ F ⟶ P) (v : (Functor.const J).obj Z ⟶ F.obj R)

/-- Resolve the diagram and take its limit. Transfer cocycles first by
the constant diagram adjunction, then by the gluing equivalence on sections.
The final component calculation recovers the original restriction map. -/
private theorem represents_restriction [Projective Z] (I : CochainComplex D ℕ) (j : ℤ)
    (hσ : ∀ A, Function.Bijective (fun x : R ⟶ V.obj A => v ≫ F.map x ≫ σ.app A))
    (hac : ∀ n k, IsZero ((lim.rightDerived (k+1)).obj (P.obj ((I.extend emb).X n)))) :
    Represents (fun x => DerivedCategory.Q.map (restrictCocycle σ v I j x)) := by
  let T := lim (J := J) (C := AddCommGrpCat.{u})
  let E : CochainComplex _ ℤ := (P.mapHomologicalComplex _).obj (I.extend emb)
  have hE : E.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact P.map_isZero (I.isZero_extend_X emb i fun n => by change (n : ℤ) ≠ i; omega)
  obtain ⟨L, w, hw, hi, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective E 0
  have hq : QuasiIso ((T.mapHomologicalComplex _).map w) := by
    apply T.quasiIso_mapHomologicalComplex_of_rightAcyclic w ⟨0, hE⟩ ⟨0, hL⟩
    · intro i
      apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
      rintro (_|k) hk
      · exact (lt_irrefl _ hk).elim
      · exact hac i k
    · exact fun n => T.rightAcyclic_of_injective _
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L 0
  have h : Represents (DerivedCategory.Q.map :
      ((S _ j).obj ((Functor.const J).obj Z) ⟶ L) → _) :=
    represents_Q _ L (CochainComplex.IsKInjective.Qh_map_bijective _ L)
  obtain ⟨a, ha, hr⟩ := transfer_classes (P := Z) (K := (T.mapHomologicalComplex _).obj L)
    h (fun n => (constLimAdj.homAddEquiv Z (L.X n)).symm)
    (fun i k x => constLimAdj.homEquiv_naturality_right_symm x (L.d i k))
  have hr' := represents_precomp ((T.mapHomologicalComplex _).map w) hr
  let b (A : D) : (R ⟶ V.obj A) ≃+ ((Functor.const J).obj Z ⟶ P.obj A) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (fun x => v ≫ F.map x ≫ σ.app A)
      (by intro x y; rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add])) (hσ A)
  have hb {A B : D} (g : A ⟶ B) (x : R ⟶ V.obj A) :
      b B (x ≫ V.map g) = b A x ≫ P.map g := by
    change v ≫ F.map _ ≫ σ.app _ = (v ≫ F.map _ ≫ σ.app _) ≫ _
    rw [F.map_comp, Category.assoc, Category.assoc, Category.assoc, ← σ.naturality]
    rfl
  obtain ⟨t, ht, hs⟩ := transfer_classes (P := R)
    (K := (V.mapHomologicalComplex _).obj (I.extend emb)) hr'
    (fun n => (b _).trans (constLimAdj.homAddEquiv Z (E.X n)))
    (fun i k x => (congrArg (constLimAdj.homEquiv Z (E.X k))
      (hb ((I.extend emb).d i k) x)).trans (constLimAdj.homEquiv_naturality_right _ (E.d i k)))
  let e := mapHomologicalComplexExtendIso P I emb
  let r := restrictCocycle σ v I j
  have he (x) : a (t x ≫ (T.mapHomologicalComplex _).map w) = r x ≫ e.hom ≫ w := by
    apply eq_component
    rw [ha]
    have hc : component (t x ≫ (T.mapHomologicalComplex _).map w) =
        component (t x) ≫ T.map (w.f j) := (Category.assoc _ _ _).symm
    rw [hc, ht]
    change (constLimAdj.homEquiv _ _).symm
      (constLimAdj.homEquiv _ _ (b _ (component x)) ≫ lim.map (w.f j)) = _
    rw [constLimAdj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
    simp only [r, e, restrictCocycle, AddMonoidHom.mk'_apply, Category.assoc,
      Iso.inv_hom_id_assoc]
    change (v ≫ F.map (component x) ≫ σ.app _) ≫ _ = _
    simp only [component, CochainComplex.singleFunctor, comp_f, single_map_f_self,
      singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
      NatTrans.mapHomologicalComplex_app_f, Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]
  have he' (x) := (congrArg DerivedCategory.Q.map (he x)).trans
    (DerivedCategory.Q.map_comp _ _)
  constructor
  · intro z
    obtain ⟨x, hx⟩ := hs.1 (z ≫ DerivedCategory.Q.map (e.hom ≫ w))
    exact ⟨x, (cancel_mono (DerivedCategory.Q.map (e.hom ≫ w))).mp ((he' x).symm.trans hx)⟩
  · intro x y
    rw [← hs.2]
    dsimp only
    rw [he', he', cancel_mono]

private theorem restriction_surjective [Projective Z] [Projective R] (I : CochainComplex D ℕ) (j : ℤ)
    (hσ : ∀ A, Function.Bijective (fun x : R ⟶ V.obj A => v ≫ F.map x ≫ σ.app A))
    (hac : ∀ n k, IsZero ((lim.rightDerived (k+1)).obj (P.obj ((I.extend emb).X n)))) :
    let t := restrictCocycle σ v I j
    let base := fun x : (S _ j).obj R ⟶ (V.mapHomologicalComplex _).obj (I.extend emb) =>
      (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app R ≫ DerivedCategory.Q.map x
    let chart := fun x => (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app
        ((Functor.const J).obj Z) ≫ DerivedCategory.Q.map (t x)
    Function.Surjective chart ∧ ∀ x, chart x = 0 ↔ base x = 0 := by
  let U := (Functor.const J).obj Z
  let e := DerivedCategory.singleFunctorIsoCompQ (J ⥤ AddCommGrpCat.{u}) j
  let t := restrictCocycle σ v I j
  have hr := represents_restriction σ v I j hσ hac
  have hp := represents_projective R j ((V.mapHomologicalComplex _).obj (I.extend emb))
  constructor
  · intro z
    obtain ⟨x, hx⟩ := hr.1 (e.inv.app U ≫ z)
    refine ⟨x, ?_⟩
    change e.hom.app U ≫ DerivedCategory.Q.map (t x) = z
    rw [show DerivedCategory.Q.map (t x) = _ from hx, Iso.hom_inv_id_app_assoc]
  · intro x
    have eq := (hr.2 x 0).trans (hp.2 x 0).symm
    dsimp only at eq
    rw [map_zero, Functor.map_zero, Functor.map_zero] at eq
    dsimp only
    rw [comp_eq_zero_iff_of_epi, comp_eq_zero_iff_of_epi]
    exact eq

end DiagramClasses

section FinerCharts
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

private theorem basis_neighborhood [Smooth f] (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ C : DiagonalChart f, x ∈ C.U ∧ C.U ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x) hx V.isOpen
  have h : (openScalars f U).FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (.of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective)
  let := (openScalars f U).toAlgebra
  let : Algebra.FiniteType (A ⧸ G.I) Γ(X, U) := h
  obtain ⟨W, hW⟩ := (Algebra.FiniteType.out (R := (A ⧸ G.I)) (A := Γ(X, U)))
  refine ⟨⟨U, hU, W, ?_⟩, hxU, hUV⟩
  have htop : (MvPolynomial.aeval (R := (A ⧸ G.I)) (Subtype.val : W → Γ(X, U))).range = ⊤ := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype,
      Finset.setOfPred_mem, hW]
  exact (AlgHom.range_eq_top _).mp htop

/-- On an affine subopen we can include the restrictions of both sets
of generators in a single finite presentation. -/
private theorem basis_refinement (C D E : DiagonalChart f) (h : E.U ≤ C.U ⊓ D.U) :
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

end FinerCharts

private theorem fibreFiltered [Smooth f] [Smooth g] (x : (f ⁻¹ᵁ C.U).toScheme) :
    IsFiltered (ObjectProperty.FullSubcategory (fun j : Zar => x ∈ ((fibreOpens f C).obj j).unop)) where
  nonempty := by
    obtain ⟨B, hx, hB⟩ := basis_neighborhood (f ≫ g) (f ⁻¹ᵁ C.U) x.val x.property
    exact ⟨⟨⟨B, hB⟩, hx⟩⟩
  cocone_objs i j := by
    let U := i.obj.obj.U ⊓ j.obj.obj.U
    obtain ⟨B, hx, hB⟩ := basis_neighborhood (f ≫ g) U x.val ⟨i.property, j.property⟩
    obtain ⟨E, he, hi, hj⟩ := basis_refinement (f ≫ g) i.obj.obj j.obj.obj B hB
    have hs : E.U ≤ f ⁻¹ᵁ C.U := hi.subset.trans i.obj.property
    refine ⟨⟨⟨E, hs⟩, show x.val ∈ E.U from he.symm ▸ hx⟩,
      ObjectProperty.homMk (ObjectProperty.homMk (homOfLE hi)),
      ObjectProperty.homMk (ObjectProperty.homMk (homOfLE hj)), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

section BasisGlue

open TopologicalSpace

private theorem restriction_bijective {J : Type u} [Category.{u} J] {Z : TopCat.{u}}
    (r : J ⥤ (Opens Z)ᵒᵖ)
    (hf : ∀ x, IsFiltered (ObjectProperty.FullSubcategory (fun j : J => x ∈ (r.obj j).unop)))
    (H : TopCat.Sheaf AddCommGrpCat.{u} Z)
    {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (e : M ≃ H.obj.obj (op ⊤))
    (α : (ModuleCat.of R R ⟶ M) →
      ((Functor.const J).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ r ⋙ H.obj))
    (hα : ∀ x j, (α x).app j (ULift.up 1) =
      H.obj.map (homOfLE (show (r.obj j).unop ≤ ⊤ from le_top)).op (e (x 1))) :
    Function.Bijective α := by
  have hg (y : (Functor.const J).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ r ⋙ H.obj) :=
    glueBasis r hf H (fun j => y.app j (ULift.up 1))
      (fun g => ConcreteCategory.congr_hom (y.naturality g).symm (ULift.up 1))
  constructor
  · intro x y h
    have h1 : x 1 = y 1 := e.injective ((hg (α y)).unique
      (fun j => (hα x j).symm.trans (by rw [h])) (fun j => (hα y j).symm))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = (a : R) • (1 : R) := (mul_one _).symm
    rw [ha, map_smul, map_smul, h1]
  · intro y
    obtain ⟨a, ha, _⟩ := hg y
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R M (e.symm a)), NatTrans.ext ?_⟩
    funext j
    apply uliftInt_hom_ext
    rw [hα, ModuleCat.ofHom_apply, LinearMap.toSpanSingleton_apply_one, Equiv.apply_symm_apply]
    exact ha j

end BasisGlue
section BasisDescent

local notation "emb" => ComplexShape.embeddingUpNat

private theorem constForgetAdditive {R : Type u} [CommRing R] {J : Type u} [Category.{u} J] :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat ⋙ Functor.const J).Additive :=
  ⟨by intros; rfl⟩

attribute [local instance] constForgetAdditive

private def integersToBase :
    (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat ⋙ Functor.const Zar).obj
        (ModuleCat.of Γ(Y, C.U) Γ(Y, C.U)) :=
  (Functor.const Zar).map (AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun x : ULift.{u} ℤ => (x.down : Γ(Y, C.U))) (fun _ _ => Int.cast_add _ _)))

private def restrictSections :
    affineBaseSections (projU) ⋙ (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat ⋙ Functor.const Zar) ⟶
    (affineOpenModules (projU) ⋙
      (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C) ⋙
      (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)) where
  app M :=
    { app := fun W => (forget₂ _ AddCommGrpCat).map (((affineOpenModules (projU)).obj M).map
        (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op)
      naturality := by
        intro W W' t
        let H := (affineOpenModules (projU)).obj M ⋙ forget₂ _ AddCommGrpCat
        exact (Category.id_comp _).trans (H.map_comp
          (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op
          ((fibreOpens f C).map t)) }
  naturality := by
    intro M M' t
    apply NatTrans.ext
    funext W
    exact (Functor.whiskerRight ((affineOpenModules (projU)).map t)
      (forget₂ _ AddCommGrpCat)).naturality
        (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op |>.symm

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. On a complex of injective sheaves, global
cocycles compute derived compatible families on the affine charts. Restriction
is onto on classes and detects exactly the global boundaries. -/
private theorem injectiveBasisDescent [Smooth g] [Smooth f]
    (I : CochainComplex (_root_.SheafOfModules.{u} (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((TopCat.Sheaf.pullback CommRingCat.{u} (projU).base).obj (Spec Γ(Y, C.U)).sheaf))) ℕ)
    (hi : ∀ n, Injective (I.X n)) (j : ℤ) :
    let V := affineBaseSections (projU)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let P := affineOpenModules (projU) ⋙
      (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C) ⋙
      (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
    letI : P.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let t := restrictCocycle (P := P) (V := V) (restrictSections f C) (integersToBase f C) I j
    let R := ModuleCat.of Γ(Y, C.U) Γ(Y, C.U)
    let Z := (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    let base := fun x : (CochainComplex.singleFunctor _ j).obj R ⟶
        (V.mapHomologicalComplex _).obj (I.extend emb) =>
      (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app R ≫ DerivedCategory.Q.map x
    let chart := fun x => (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app Z ≫
      DerivedCategory.Q.map (t x)
    Function.Surjective chart ∧ ∀ x, chart x = 0 ↔ base x = 0 := by
  intro V P t R Z base chart
  let : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let : P.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let := int_projective.{u}
  let := ModuleCat.projective_of_categoryTheory_projective R
  refine restriction_surjective (V := V) (P := P) (restrictSections f C)
    (integersToBase f C) I j ?_ ?_
  · intro M
    let H : TopCat.Sheaf AddCommGrpCat.{u} (f ⁻¹ᵁ C.U).toScheme.carrier :=
      ⟨M.val.presheaf, M.isSheaf⟩
    refine restriction_bijective (fibreOpens f C) (fibreFiltered f C) H (V.obj M)
      (Equiv.refl _) _ ?_
    intro x W
    change H.obj.map (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op
      (x ((1 : ℤ) : Γ(Y, C.U))) = _
    rw [Int.cast_one]
    rfl
  · intro n k
    have : Injective ((I.extend emb).X n) := by
      by_cases hn : 0 ≤ n
      · exact Injective.of_iso (I.extendXIso emb (i := n.toNat) (Int.toNat_of_nonneg hn)).symm
          (hi _)
      · exact (I.isZero_extend_X emb n fun i => by change (i : ℤ) ≠ n; omega).injective
    exact abSections_vanish _ (fibreOpens f C) (fibreFiltered f C) k

section AffineBasis

open Stacks.Cohomology.ModuleComparison
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- On an affine open the relative forms remain acyclic after restricting
scalars to the inverse image of the base structure sheaf. -/
private theorem affineSections_quasiIso {Z S : Scheme.{u}} (p : Z ⟶ S) (U : Z.Opens)
    (hU : IsAffineOpen U) {I : CochainComplex _ ℕ}
    (t : relativeDeRhamComplex p ⟶ I) [QuasiIso t] (hi : ∀ n, Injective (I.X n)) :
    let V := _root_.SheafOfModules.evaluation _ (op U) ⋙ forget₂ _ AddCommGrpCat
    QuasiIso ((V.mapHomologicalComplex _).map t) := by
  let O := AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} p.base).obj S.sheaf)
  let T := _root_.SheafOfModules.evaluation O (op U)
  let : EnoughInjectives (_root_.SheafOfModules.{u} O) := IsGrothendieckAbelian.enoughInjectives
  have hq : QuasiIso ((T.mapHomologicalComplex _).map t) := by
    apply Stacks.AcyclicQuasiIso.quasiIso_map
    · intro n
      apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
      intro i hi
      apply (isZero_rightDerived_evaluation_iff_isZero_hgroup O U i _).mpr
      let F := Scheme.Hom.relativeDifferentialForms p (n : ℤ)
      have : F.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentialForms p n
      exact (Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen Z F U hU i hi).of_iso
        (hgroupRestrictScalarsIso (AlgebraicGeometry.SheafOfModules.underlyingRingHom
          (φ := inverseImageStructureMap p)) U i F)
    · exact fun n => Stacks.Cohomology.Leray.rightAcyclic_of_injective T _ (hi n)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology ((T.mapHomologicalComplex _).map t)
    (forget₂ _ AddCommGrpCat)

/-- On an open inside the image, the pullback unit is restriction along an equality. -/
private theorem openUnit_bijective {Z : Scheme.{u}} (i : Z ⟶ X) [IsOpenImmersion i]
    (U : X.Opens) (hU : U ≤ i.opensRange) (M : X.Modules) :
    Function.Bijective (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) U) := by
  have he : Function.Bijective (Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app M) (i ⁻¹ᵁ U)) :=
    ConcreteCategory.bijective_of_isIso _
  apply (Function.Bijective.of_comp_iff' he _).mp
  have heq : i ''ᵁ i ⁻¹ᵁ U = U := by
    rw [i.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]
  have hres : Function.Bijective (M.presheaf.map (homOfLE (i.image_preimage_le U)).op) := by
    rw [show homOfLE (i.image_preimage_le U) = eqToHom heq from Subsingleton.elim _ _, eqToHom_op]
    exact ConcreteCategory.bijective_of_isIso _
  have e : (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app M)
      (i ⁻¹ᵁ U)) ∘ (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) U) =
      (M.presheaf.map (homOfLE (i.image_preimage_le U)).op : _ → _) :=
    funext (Scheme.Modules.restrictFunctorIsoPullback_inv_unit i M U)
  rw [e]
  exact hres

open Scheme.Hom in
/-- Identify pullback on abelian sections with the adjoint of étale base change. -/
private theorem openForms_iso {Z S : Scheme.{u}} (i : Z ⟶ X) [IsOpenImmersion i]
    (p : Z ⟶ S) (k : S ⟶ Y) [Etale k] (h : i ≫ f = p ≫ k)
    (U : X.Opens) (hU : U ≤ i.opensRange) (n : ℕ) :
    IsIso (((deRhamAbelianPushforwardMap i f p k h).f n).hom.app (op U)) := by
  let M := relativeDifferentialForms f (n : ℤ)
  let M' := relativeDifferentialForms p (n : ℤ)
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  let m := relativeDifferentialFormsMap i f p k h (n : ℤ)
  have hm : IsIso m := isIso_relativeDifferentialFormsMap_of_etale i f p k h (n : ℤ)
  have he : a.homEquiv M M' m = (deRhamFormsPushforwardHom i f p k h).app (n : ℤ) :=
    (congrArg (a.homEquiv M M')
      (relativeDifferentialFormsMap_eq_pullbackComparison i f p k h (n : ℤ))).trans
        (Equiv.apply_symm_apply _ _)
  have hb : Function.Bijective (Scheme.Modules.Hom.app (a.homEquiv M M' m) U) := by
    rw [a.homEquiv_unit]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app m (i ⁻¹ᵁ U))).comp
      (openUnit_bijective i U hU M)
  rw [he] at hb
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

end AffineBasis

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Affine acyclicity for the relative
forms makes the basis comparison with the injective resolution a
quasi-isomorphism of diagrams. -/
private theorem basisResolution_quasiIso [Smooth g] [Smooth f] :
    QuasiIso (basisResolution_exists f C).exists.choose := by
  let p := projU
  let ι := (affineResolution_exists p).choose_spec.2.choose
  let F := affineOpenModules p ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C) ⋙
    (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
  let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have he : (basisResolution_exists f C).exists.choose =
      basisPullback f C ≫ (F.mapHomologicalComplex _).map ι := by
    apply (basisResolution_exists f C).unique (basisResolution_exists f C).exists.choose_spec
    intro W n z x
    exact congrArg ((ι.f n).val.app ((fibreOpens f C).obj W)) (basisPullback_apply f C W n z x)
  rw [he]
  have hr (W : Zar) : W.obj.U ≤ (f ⁻¹ᵁ C.U).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact W.property
  have hp : IsIso (basisPullback f C) := by
    have h (n : ℕ) : IsIso ((basisPullback f C).f n) := by
      apply (NatTrans.isIso_iff_isIso_app _).mpr
      intro W
      exact openForms_iso f (f ⁻¹ᵁ C.U).ι p (C.affine.isoSpec.inv ≫ C.U.ι)
        (fibre_square f C) W.obj.U (hr W) n
    exact HomologicalComplex.Hom.isIso_of_components _
  have ht : QuasiIso ι := (affineResolution_exists p).choose_spec.2.choose_spec
  have hι : QuasiIso ((F.mapHomologicalComplex _).map ι) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro W
    exact affineSections_quasiIso p _ (W.obj.affine.preimage_of_isOpenImmersion
      (f ⁻¹ᵁ C.U).ι (hr W)) ι (affineResolution_exists p).choose_spec.1
  exact quasiIso_comp (hφ := quasiIso_of_isIso (basisPullback f C)) (hφ' := hι) _ _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. A class of affine de Rham hypercohomology
restricts to the affine basis. On a cocycle of the fixed resolution it sends
the constant integer generator to the actual restrictions of that cocycle.
This characterizes the identification in every degree. -/
theorem basisClasses_exists [Smooth g] [Smooth f] (j : ℤ) :
    let p := projU
    let I := (affineResolution_exists p).choose.extend ComplexShape.embeddingUpNat
    let V := affineBaseSections p
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let L := (V.mapHomologicalComplex _).obj I
    let R₁ := ModuleCat.of Γ(Y, C.U) Γ(Y, C.U)
    let Z := (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    let Ω := (formsOnBasis f C f).extend ComplexShape.embeddingUpNat
    let Fg := (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
    let E := (Fg.mapHomologicalComplex _).obj (resolvedBasis f C)
    let inc := HomologicalComplex.extendMap (basisResolution_exists f C).exists.choose ComplexShape.embeddingUpNat
    ∃! e : ((DerivedCategory.singleFunctor _ j).obj R₁ ⟶ affineDeRham p) ≃+
        ((DerivedCategory.singleFunctor _ j).obj Z ⟶ DerivedCategory.Q.obj Ω),
      ∀ x : (CochainComplex.singleFunctor _ j).obj R₁ ⟶ L,
        ∃ y : (CochainComplex.singleFunctor _ j).obj Z ⟶ E.extend ComplexShape.embeddingUpNat,
          (∀ (n : ℕ) (hn : (n : ℤ) = j) (W : Zar),
            ((HomologicalComplex.singleObjXSelf (.up ℤ) j Z).inv ≫ y.f j ≫
              (E.extendXIso ComplexShape.embeddingUpNat (i := n) hn).hom).app W (ULift.up 1) =
            let z := ((HomologicalComplex.singleObjXSelf (.up ℤ) j R₁).inv ≫ x.f j) (1 : Γ(Y, C.U))
            let U := (fibreOpens f C).obj W
            (show _ from ((affineOpenModules p).obj ((affineResolution_exists p).choose.X n)).map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
              ((V.map ((affineResolution_exists p).choose.extendXIso ComplexShape.embeddingUpNat (i := n) hn).hom) z))) ∧
          e ((DerivedCategory.singleFunctorIsoCompQ _ j).hom.app R₁ ≫ DerivedCategory.Q.map x) ≫
            DerivedCategory.Q.map inc =
            (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app Z ≫ DerivedCategory.Q.map y := by
  dsimp only
  let p := projU
  let I := (affineResolution_exists p).choose
  let V := affineBaseSections p
  let : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let M := ModuleCat.of Γ(Y, C.U) Γ(Y, C.U)
  let Z := (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let L := (V.mapHomologicalComplex _).obj (I.extend ComplexShape.embeddingUpNat)
  let P := affineOpenModules p ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C) ⋙
    (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} Γ(Y, C.U)) AddCommGrpCat)
  let : P.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let E := (P.mapHomologicalComplex _).obj I
  let t := restrictCocycle (P := P) (V := V) (restrictSections f C) (integersToBase f C) I j
  let α := (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app M
  let β := (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app Z
  let a := AddMonoidHom.mk' (fun x : (CochainComplex.singleFunctor _ j).obj M ⟶ L =>
    α ≫ DerivedCategory.Q.map x) (by intro x y; rw [Functor.map_add, Preadditive.comp_add])
  let b := AddMonoidHom.mk' (fun x => β ≫ DerivedCategory.Q.map (t x))
    (by intro x y; rw [map_add, Functor.map_add, Preadditive.comp_add])
  let inc := DerivedCategory.Q.map (HomologicalComplex.extendMap
    (basisResolution_exists f C).exists.choose ComplexShape.embeddingUpNat)
  have := basisResolution_quasiIso f C
  have hinc : IsIso inc := by unfold inc; infer_instance
  have hd := injectiveBasisDescent f C I (affineResolution_exists p).choose_spec.1 j
  obtain ⟨e, he⟩ := classEquiv inc a b (singleFreeToDerived_surjective j L) hd.1 hd.2
  refine existsUnique_of_exists_of_unique ⟨e, fun x => ⟨t x, ?_, he x⟩⟩ ?_
  · intro n hn W
    have h := restrictCocycle_app (P := P) (V := V) (restrictSections f C) (integersToBase f C)
      I j x n hn
    refine (congrArg (fun w => w.app W (ULift.up 1)) h).trans ?_
    change ((affineOpenModules p).obj (I.X n)).map
        (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op
        ((V.map (I.extendXIso ComplexShape.embeddingUpNat hn).hom)
          (((HomologicalComplex.singleObjXSelf (.up ℤ) j M).inv ≫ x.f j)
            ((1 : ℤ) : Γ(Y, C.U)))) = _
    rw [Int.cast_one]
  · intro e₁ e₂ h₁ h₂
    apply AddEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := singleFreeToDerived_surjective j L z
    obtain ⟨y, hy, hx⟩ := h₁ x
    obtain ⟨y', hy', hx'⟩ := h₂ x
    apply (cancel_mono inc).mp
    refine hx.trans (Eq.trans ?_ hx'.symm)
    suffices y = y' by rw [this]
    apply HomologicalComplex.from_single_hom_ext
    by_cases hn : ∃ n : ℕ, (n : ℤ) = j
    · obtain ⟨n, hn⟩ := hn
      apply (cancel_mono (E.extendXIso ComplexShape.embeddingUpNat (i := n) hn).hom).mp
      apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) j Z).inv).mp
      apply NatTrans.ext
      funext W
      apply uliftInt_hom_ext
      exact (hy n hn W).trans (hy' n hn W).symm
    · exact (E.isZero_extend_X ComplexShape.embeddingUpNat j (fun n h => hn ⟨n, h⟩)).eq_of_tgt _ _

end BasisDescent

section Totals
variable {S : Type u} [CommRing S] {J : Type u} [Category.{u} J]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The product total complex of the affine
Čech replacement of a diagram of complexes. Coordinates are horizontal
chart strings and vertical resolution degrees. -/
structure BasisTotal (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) where
  complex : CochainComplex (ModuleCat.{u} S) ℤ
  coordinates (n : ℤ) : complex.X n ≃ₗ[S]
    (∀ (p : ℕ) (σ : Fin (p+1) ⥤ J), (I.X (n-p)).obj (σ.obj (Fin.last p)))
  differential₀ (n : ℤ) (x : complex.X n) (σ : Fin 1 ⥤ J) :
    coordinates (n+1) (complex.d n (n+1) x) 0 σ =
      (I.d (n-↑(0 : ℕ)) (n+1-↑(0 : ℕ))).app _ (coordinates n x 0 σ)
  differential (n : ℤ) (x : complex.X n) (p : ℕ) (σ : Fin (p+2) ⥤ J) :
    coordinates (n+1) (complex.d n (n+1) x) (p+1) σ =
      (-1 : ℤ) ^ (p+1) • (I.d _ _).app _ (coordinates n x (p+1) σ) +
      ∑ j : Fin (p+2),
        let θ := (SimplexCategory.δ (n := p) j).toOrderHom
        let w : n-(p : ℤ) = n+1-↑(p+1 : ℕ) := by omega
        (-1 : ℤ) ^ j.val • ((I.X _).map (σ.map (homOfLE (Fin.le_last (θ (Fin.last p))))) ≫
          (eqToHom (congrArg I.X w)).app _)
          (coordinates n x p (θ.monotone.functor ⋙ σ))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The flags in the barycentric subdivision
of a simplex are ordered by the successive entries of a permutation. Each
initial face is listed in increasing order inside the terminal simplex. -/
structure SimplexFlag (q : ℕ) (τ : Equiv.Perm (Fin (q+1))) where
  flag : Fin (q+1) ⥤ SimplexCategory
  length (i) : (flag.obj i).len = i.val
  last : flag.obj (Fin.last q) = SimplexCategory.mk q
  face (i : Fin (q+1)) : Set.range ((flag.map (homOfLE (Fin.le_last i)) ≫ eqToHom last).toOrderHom) =
    {j | ∃ k : Fin (q+1), k ≤ i ∧ τ k = j}

section FlagConstruction

private theorem flagEnumeration_full {q : ℕ} {s : Finset (Fin (q+1))}
    (enum : Fin (q+1) ≃o s) (hs : ∀ x, x ∈ s) (x : Fin (q+1)) : (enum x).val = x := by
  let e : Fin (q+1) ≃o Fin (q+1) :=
    enum.trans
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun j => ⟨j, hs j⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
  exact Fin.ext (Fin.coe_orderIso_apply e x)

end FlagConstruction

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The ordered faces give a flag for every
permutation, including the unique flag in degree zero. -/
theorem simplexFlag_exists (q : ℕ) (τ : Equiv.Perm (Fin (q+1))) : Nonempty (SimplexFlag q τ) := by
  let faces (i : Fin (q+1)) : Finset (Fin (q+1)) := (Finset.Iic i).map τ.toEmbedding
  have mem_faces (i j : Fin (q+1)) : j ∈ faces i ↔ ∃ k, k ≤ i ∧ τ k = j := by
    simp only [faces, Finset.mem_map, Finset.mem_Iic, Equiv.coe_toEmbedding]
  have faces_mono : Monotone faces :=
    fun _ _ h => Finset.map_subset_map.mpr (Finset.Iic_subset_Iic.mpr h)
  let enum (i : Fin (q+1)) : Fin (i.val+1) ≃o faces i :=
    (faces i).orderIsoOfFin (by simp only [faces, Finset.card_map, Fin.card_Iic])
  let faceMap (i j : Fin (q+1)) (h : i ≤ j) : SimplexCategory.mk i.val ⟶ SimplexCategory.mk j.val :=
    SimplexCategory.mkHom
      ⟨fun x => (enum j).symm ⟨(enum i x).val, faces_mono h (enum i x).property⟩,
        fun x y hxy => (enum j).symm.monotone ((enum i).monotone hxy)⟩
  have enum_map (i j : Fin (q+1)) (h : i ≤ j) (x : Fin (i.val+1)) :
      (enum j ((faceMap i j h).toOrderHom x)).val = (enum i x).val := by
    exact congrArg Subtype.val ((enum j).apply_symm_apply
      ⟨(enum i x).val, faces_mono h (enum i x).property⟩)
  have faceMap_id (i : Fin (q+1)) : faceMap i i le_rfl = 𝟙 _ := by
    ext x : 3
    apply (enum i).injective
    apply Subtype.ext
    exact enum_map i i le_rfl x
  have faceMap_comp (i j k : Fin (q+1)) (h : i ≤ j) (h' : j ≤ k) :
      faceMap i k (h.trans h') = faceMap i j h ≫ faceMap j k h' := by
    ext x : 3
    apply (enum k).injective
    apply Subtype.ext
    exact (enum_map i k (h.trans h') x).trans
      ((enum_map j k h' ((faceMap i j h).toOrderHom x)).trans (enum_map i j h x)).symm
  let F : Fin (q+1) ⥤ SimplexCategory :=
    { obj := fun i => SimplexCategory.mk i.val
      map := fun h => faceMap _ _ (leOfHom h)
      map_id := faceMap_id
      map_comp := fun a b => faceMap_comp _ _ _ (leOfHom a) (leOfHom b) }
  have hlast : F.obj (Fin.last q) = SimplexCategory.mk q := rfl
  have enum_last := flagEnumeration_full (enum (Fin.last q)) (fun j =>
    (mem_faces (Fin.last q) j).mpr ⟨τ.symm j, Fin.le_last _, τ.apply_symm_apply _⟩)
  refine ⟨⟨F, fun _ => rfl, hlast, ?_⟩⟩
  intro i
  have eq_face (x : Fin (i.val+1)) :
      ((F.map (homOfLE (Fin.le_last i)) ≫ eqToHom hlast).toOrderHom x) = (enum i x).val := by
    change (faceMap i (Fin.last q) (Fin.le_last i)).toOrderHom x = _
    exact (enum_last ((faceMap i (Fin.last q) (Fin.le_last i)).toOrderHom x)).symm.trans
      (enum_map i (Fin.last q) (Fin.le_last i) x)
  ext j
  constructor
  · rintro ⟨x, rfl⟩
    rw [eq_face x]
    exact (mem_faces _ _).mp (enum i x).property
  · intro hj
    let y : faces i := ⟨j, (mem_faces _ _).mpr hj⟩
    exact ⟨(enum i).symm y, (eq_face _).trans (congrArg Subtype.val ((enum i).apply_symm_apply y))⟩

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. A shuffle of a chart string and a
simplicial string is a monotone lattice path with one step at a time. -/
@[ext] structure ShufflePath (p q : ℕ) where
  horizontal : Fin (p+q+1) →o Fin (p+1)
  vertical : Fin (p+q+1) →o Fin (q+1)
  steps (i) : (horizontal i).val + (vertical i).val = i.val

instance instShuffleFinite (p q : ℕ) : Fintype (ShufflePath p q) :=
  letI := Finite.of_injective
    (fun s : ShufflePath p q => (s.horizontal.toFun, s.vertical.toFun))
    (fun _ _ h => ShufflePath.ext (DFunLike.ext' (congrArg Prod.fst h)) (DFunLike.ext' (congrArg Prod.snd h)))
  Fintype.ofFinite _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Taking the horizontal steps first
gives a path for every pair of degrees, including the empty path. -/
theorem shufflePath_exists (p q : ℕ) :
    ∃ s : ShufflePath p q, ∀ i, (s.horizontal i).val = min i.val p := by
  let horizontal : Fin (p+q+1) →o Fin (p+1) :=
    ⟨fun i => ⟨min i.val p, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      fun _ _ h => Fin.le_iff_val_le_val.mpr (min_le_min_right _ (Fin.le_iff_val_le_val.mp h))⟩
  let vertical : Fin (p+q+1) →o Fin (q+1) :=
    ⟨fun i => ⟨i.val - p, by have := i.isLt; omega⟩,
      fun _ _ h => Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp h) _)⟩
  refine ⟨⟨horizontal, vertical, ?_⟩, fun _ => rfl⟩
  intro i
  show min i.val p + (i.val - p) = i.val
  omega

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The shuffle sign counts earlier vertical
steps for each horizontal step. -/
def shuffleSign {p q : ℕ} (s : ShufflePath p q) : ℤ :=
  (-1) ^ ∑ i : Fin (p+q), if s.horizontal i.castSucc < s.horizontal i.succ then (s.vertical i.castSucc).val else 0

end Totals

section AlexanderAlgebra

open scoped TensorProduct

private theorem flatNsmul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [HasUniqueDiv R] [Module.Flat R M] : HasUniqueDiv M := by
  refine hasUniqueDiv_iff_isSMulRegular.mpr fun n hn => ?_
  have hl : IsLeftRegular (n : R) := by
    intro x y h
    exact nsmul_right_injective hn (by simpa only [nsmul_eq_mul] using h)
  have hr : IsRegular (n : R) :=
    ⟨hl, fun x y h => hl (by dsimp only at h ⊢; rw [mul_comm _ x, mul_comm _ y]; exact h)⟩
  intro x y h
  apply Module.Flat.isSMulRegular_of_isRegular (M := M) hr
  simpa only [Nat.cast_smul_eq_nsmul] using h

private theorem smoothFormsNsmul {R S : CommRingCat.{u}} [HasUniqueDiv S] (φ : R ⟶ S)
    (hs : φ.hom.Smooth) (q : ℕ) :
    HasUniqueDiv (⋀[S]^q (CommRingCat.KaehlerDifferential φ)) := by
  let := φ.hom.toAlgebra
  have := hs.toAlgebra
  let M := CommRingCat.KaehlerDifferential φ
  have hp : Module.Projective S M := Algebra.FormallySmooth.projective_kaehlerDifferential (R := R)
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hp
  have := exteriorPower.instFree S (M := M →₀ S) q
  have : Module.Projective S (⋀[S]^q M) :=
    Module.Projective.of_split (exteriorPower.map q s)
      (exteriorPower.map q (Finsupp.linearCombination S id))
      (by rw [← exteriorPower.map_comp, hs, exteriorPower.map_id])
  have : Module.Flat S (⋀[S]^q M) := Module.Flat.of_projective
  exact flatNsmul (R := S) (M := ⋀[S]^q M)

private theorem formsNsmul [Smooth g] [Smooth f] (_N : Normalization G) (W : Zar) (q : ℕ) :
    HasUniqueDiv (((formsOnBasis f C f).X q).obj W) := by
  let R := CommRingCat.of (A ⧸ G.I)
  let a := ((f ≫ g).appLE ⊤ W.obj.U (show W.obj.U ≤ (f ≫ g) ⁻¹ᵁ ⊤ from fun _ _ => trivial)).hom
  have ha : a.Smooth := HasRingHomProperty.appLE @Smooth (f ≫ g) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨W.obj.U, W.obj.affine⟩ _
  let b := a.comp (Scheme.ΓSpecIso R).inv.hom
  have hb : b.Smooth := RingHom.Smooth.propertyIsLocal.respectsIso.2 _
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv ha
  let := b.toAlgebra
  have : Module.Flat R Γ(X, W.obj.U) := hb.flat
  have : IsAddTorsionFree R := _N.torsionFree
  have : HasUniqueDiv R := hasUniqueDiv_iff_isSMulRegular.mpr fun n hn x y h => by
    apply sub_eq_zero.mp
    apply (nsmul_eq_zero_iff_right hn).mp
    rw [smul_sub, sub_eq_zero]
    exact h
  have : HasUniqueDiv Γ(X, W.obj.U) := flatNsmul (R := R)
  let φ := f.appLE C.U W.obj.U W.property
  have hφ : φ.hom.Smooth := HasRingHomProperty.appLE @Smooth f inferInstance
    ⟨C.U, C.affine⟩ ⟨W.obj.U, W.obj.affine⟩ W.property
  have := smoothFormsNsmul φ hφ q
  let e := Stacks.AlgebraicGeometry.AffineOpenDeRham.formsSectionsIso f W.obj.affine C.affine W.property q
  refine hasUniqueDiv_iff_isSMulRegular.mpr fun n hn x y h => e.toLinearEquiv.injective ?_
  apply nsmul_right_injective hn
  exact ((map_nsmul e.toLinearEquiv n x).symm.trans
    (congrArg e.toLinearEquiv h)).trans (map_nsmul e.toLinearEquiv n y)

private theorem clearJet {P E : Type u} [CommRing P] [CommRing E]
    (ι : P →+* E) (K : Ideal P) (j : E →+* ℚ ⊗[ℤ] (P ⧸ K))
    (hj : j.comp ι = Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _))
    (x : E) : ∃ (m : ℕ) (_ : m ≠ 0) (p : P), m • x - ι p ∈ RingHom.ker j := by
  let Q := P ⧸ K
  let := (Algebra.TensorProduct.rightAlgebra : Algebra Q (ℚ ⊗[ℤ] Q))
  let S := Algebra.algebraMapSubmonoid Q (Submonoid.pos ℤ)
  have : IsLocalization S (ℚ ⊗[ℤ] Q) := IsLocalization.tensorRight _ _
  obtain ⟨⟨y, ⟨_, m, hm, rfl⟩⟩, h⟩ := IsLocalization.surj S (j x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hp : 0 < m := hm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  refine ⟨n, by omega, p, ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_nsmul, ← RingHom.comp_apply, hj]
  change j x * algebraMap Q (ℚ ⊗[ℤ] Q) (algebraMap ℤ Q (n : ℤ)) =
    algebraMap Q (ℚ ⊗[ℤ] Q) (Ideal.Quotient.mk K p) at h
  rw [map_natCast, map_natCast, mul_comm, ← nsmul_eq_mul] at h
  exact h

include N in
private theorem clearWeight {E : Type u} [CommRing E] (φ : A →+* E)
    (r : ℕ) (J : Ideal E) {z : E} (hz : z ∈ J) :
    (r.factorial ^ r) • z ∈ (G.I ^ r).map φ ⊔ (factorialIdeal G r).map φ * J := by
  have hb : (r.factorial : A ⧸ G.I) ∈ (factorialIdeal G r).map (Ideal.Quotient.mk G.I) := by
    rw [factorialIdeal_specialFibre N r]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨b, hb, he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hb
  let u := (r.factorial : A) - b
  have hu : u ∈ G.I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [u, map_sub, he, map_natCast, sub_self]
  have hv : (r.factorial : A) ^ r - u ^ r ∈ factorialIdeal G r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
    simp only [u, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero, sub_self]
  have h₁ : φ (u ^ r) * z ∈ (G.I ^ r).map φ :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (Ideal.pow_mem_pow hu r))
  have h₂ := Ideal.mul_mem_mul (Ideal.mem_map_of_mem φ hv) hz
  have hd := Submodule.add_mem_sup h₁ h₂
  rw [← add_mul, ← map_add, add_sub_cancel, map_pow, map_natCast] at hd
  rwa [nsmul_eq_mul, Nat.cast_pow]

open MvPolynomial in
private theorem separatedExt {σ τ : Type u} {M : Type u} [AddCommGroup M] (q : ℕ)
    (a b : MvPolynomial (σ ⊕ (Fin (q+1) × τ)) A →+ M)
    (h : ∀ (B : MvPolynomial σ A) (P : Fin (q+1) → MvPolynomial τ A),
      let z := rename Sum.inl B *
        ∏ k, rename (fun v => Sum.inr (k,v) : τ → σ ⊕ (Fin (q+1) × τ)) (P k)
      a z = b z) (p : MvPolynomial (σ ⊕ (Fin (q+1) × τ)) A) : a p = b p := by
  let l (k : Fin (q+1)) := rename (R := A) (fun v => Sum.inr (k,v) : τ → σ ⊕ (Fin (q+1) × τ))
  let r := rename (R := A) (Sum.inl : σ → σ ⊕ (Fin (q+1) × τ))
  suffices ∀ B (P : Fin (q+1) → MvPolynomial τ A), a (p * r B * ∏ k, l k (P k)) = b (p * r B * ∏ k, l k (P k)) by
    simpa only [map_one, mul_one, Finset.prod_const_one] using this 1 (fun _ => 1)
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro B P
    have hr : r (MvPolynomial.C c * B) = MvPolynomial.C c * r B := by
      rw [map_mul, rename_C]
    rw [← hr]
    exact h _ _
  | add p p' hp hp' =>
    intro B P
    rw [add_mul, add_mul, map_add, map_add, hp, hp']
  | mul_X p v hp =>
    intro B P
    rcases v with v | ⟨i,v⟩
    · have hr : r (MvPolynomial.X v * B) = MvPolynomial.X (.inl v) * r B := by
        rw [map_mul, rename_X]
      rw [mul_assoc p, ← hr]
      exact hp _ _
    · let Q := fun k => (if k = i then MvPolynomial.X v else 1) * P k
      have hl : ∏ k, l k (Q k) = MvPolynomial.X (.inr (i,v)) * ∏ k, l k (P k) := by
        simp only [Q, l, map_mul, apply_ite, rename_X, map_one, Finset.prod_mul_distrib,
          Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_right_comm p, mul_assoc (p * r B), ← hl]
      exact hp _ _

end AlexanderAlgebra

section JetDensity

variable (W : ObjectProperty.FullSubcategory (above g f C)) (q : ℕ)
local notation "E₀" => mixedEnvelope N C Z₀ (W, SimplexCategory.mk q)
local notation "P₀" => MvPolynomial (Variables C Z₀ (W, SimplexCategory.mk q)) A
local notation "D₀" => mixedSystem N C Z₀ (W, SimplexCategory.mk q)

private theorem mixedJet_dense (x : E₀) :
    ∃ (m : ℕ) (_ : m ≠ 0) (p : P₀), m • x - algebraMap P₀ E₀ p ∈ (D₀).level q := by
  let r := q.succPNat
  let d := r.val.factorial ^ r.val
  let j := (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) r).exists.choose
  let ι := algebraMap P₀ E₀
  obtain ⟨m, hm, p, hp⟩ := clearJet ι (mixedKernel C Z₀ (W, SimplexCategory.mk q) ^ r.val) j
    (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) r).exists.choose_spec x
  refine ⟨d*m, mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) hm, d • p, ?_⟩
  rw [map_nsmul, mul_smul, ← smul_sub]
  change _ ∈ mixedPrecision N C Z₀ (W, SimplexCategory.mk q) r r
  rw [mixedPrecision_def]
  exact clearWeight N (ι.comp (algebraMap A P₀)) r.val (RingHom.ker j) hp

private theorem mixedLevel_le_jet :
    (D₀).level q ≤ RingHom.ker (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) q.succPNat).exists.choose := by
  let r := q.succPNat
  let ι := algebraMap P₀ E₀
  let j := (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) r).exists.choose
  have hK : G.I.map (algebraMap A P₀) ≤ mixedKernel C Z₀ (W, SimplexCategory.mk q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mixedKernel, RingHom.mem_ker, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  change mixedPrecision N C Z₀ (W, SimplexCategory.mk q) r r ≤ RingHom.ker j
  rw [mixedPrecision_def]
  refine sup_le ?_ Ideal.mul_le_right
  rw [← Ideal.map_map, Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) r).exists.choose_spec]
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_right_mono hK _ hx), map_zero]

end JetDensity

section SeparatedTensors

variable {σ τ B L Λ S M : Type u} [CommRing B] [CommRing L] [CommRing Λ] [CommRing S]
  [AddCommGroup M] [HasUniqueDiv M] [Module S M] {q : ℕ}

private def fibreTensor (σ : Type u) (P : Fin (q+1) → MvPolynomial τ A) :
    MvPolynomial (σ ⊕ (Fin (q+1) × τ)) A :=
  ∏ k, MvPolynomial.rename (fun v => Sum.inr (k,v) : τ → σ ⊕ (Fin (q+1) × τ)) (P k)

private theorem tensorExt
    (π : L →+* Λ) (u : B →+* L) (ρ : MvPolynomial (σ ⊕ (Fin (q+1) × τ)) A →+* L)
    (base : ∀ p : MvPolynomial σ A, ∃ b, u b = ρ (MvPolynomial.rename Sum.inl p))
    (dense : ∀ x, ∃ n : ℕ, n ≠ 0 ∧ ∃ p, π (n • x) = π (ρ p))
    (a b : L →+ M) (ha : ∀ x, π x = 0 → a x = 0) (hb : ∀ x, π x = 0 → b x = 0)
    (h : ∀ c (P : Fin (q+1) → MvPolynomial τ A),
      a (u c * ρ (fibreTensor σ P)) = b (u c * ρ (fibreTensor σ P))) : a = b := by
  have hp (p) : a (ρ p) = b (ρ p) := by
    refine separatedExt q (a.comp ρ.toAddMonoidHom) (b.comp ρ.toAddMonoidHom) ?_ p
    intro B P
    obtain ⟨c, hc⟩ := base B
    change a (ρ (MvPolynomial.rename Sum.inl B * fibreTensor σ P)) =
      b (ρ (MvPolynomial.rename Sum.inl B * fibreTensor σ P))
    rw [map_mul, ← hc, h]
  ext x
  obtain ⟨n, hn, p, he⟩ := dense x
  have hπ : π (n • x - ρ p) = 0 := by rw [map_sub, he, sub_self]
  have h₁ := ha _ hπ
  have h₂ := hb _ hπ
  rw [map_sub, map_nsmul, sub_eq_zero, hp] at h₁
  rw [map_sub, map_nsmul, sub_eq_zero] at h₂
  exact nsmul_right_injective hn (h₁.trans h₂.symm)

private theorem tensorScalar
    (π : L →+* Λ) (u : B →+* L) (ρ : MvPolynomial (σ ⊕ (Fin (q+1) × τ)) A →+* L)
    (base : ∀ p : MvPolynomial σ A, ∃ b, u b = ρ (MvPolynomial.rename Sum.inl p))
    (dense : ∀ x, ∃ n : ℕ, n ≠ 0 ∧ ∃ p, π (n • x) = π (ρ p))
    (v : B →+* S) (F : (Fin (q+1) → MvPolynomial τ A) → M)
    (a : L →+ M) (ha : ∀ x, π x = 0 → a x = 0)
    (h : ∀ c P, a (u c * ρ (fibreTensor σ P)) = v c • F P) (b : B) (x : L) :
    a (u b * x) = v b • a x := by
  suffices a.comp (AddMonoidHom.mulLeft (u b)) = v b • a by
    exact DFunLike.congr_fun this x
  refine tensorExt π u ρ base dense _ _ ?_ ?_ ?_
  · intro y hy
    exact ha (u b * y) (by rw [map_mul, hy, mul_zero])
  · intro y hy
    rw [AddMonoidHom.smul_apply, ha y hy, smul_zero]
  · intro c P
    change a (u b * (u c * _)) = v b • a (u c * _)
    rw [← mul_assoc, ← map_mul, h, h, map_mul, mul_smul]

end SeparatedTensors

section LevelEvaluation

variable {B E L M S : Type u} [CommRing B] [CommRing E] [CommRing L]
  [AddCommGroup M] [CommRing S] [Module S M]

private theorem approxTwo (D : System B) (x : D.limit) (q : ℕ) :
    ∃ b, (D.of b).val q = x.val q ∧ (D.of b).val 1 = x.val 1 := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (max q 1))
  have h (i : ℕ) (hi : i ≤ max q 1) : (D.of b).val i = x.val i := by
    rw [← D.compat x hi, ← hb, Ideal.Quotient.factor_mk]
    rfl
  exact ⟨b, h _ (le_max_left _ _), h _ (le_max_right _ _)⟩

private theorem liftEvaluation {T : Type u} (D : System B) (J : Ideal E) (q : ℕ)
    (π : L →+* E ⧸ J) (β : D.limit →+* L) (α : B →+* E) (v : D.limit →+* S)
    (hv : ∀ x y : D.limit, x.val 1 = y.val 1 → v x = v y)
    (hβ : ∀ x y : D.limit, x.val q = y.val q → π (β x) = π (β y))
    (hα : ∀ b, π (β (D.of b)) = Ideal.Quotient.mk J (α b))
    (P : T → E) (ρ : E →+* L) (hρ : ∀ x, π (ρ x) = Ideal.Quotient.mk J x)
    (F : T → M) (t : E →+ M) (ht : ∀ x ∈ J, t x = 0)
    (h : ∀ b x, t (α b * P x) = v (D.of b) • F x) :
    ∃ a : L →+ M, (∀ x, π x = 0 → a x = 0) ∧ ∀ b x, a (β b * ρ (P x)) = v b • F x := by
  let g : (E ⧸ J) →+ M := QuotientAddGroup.lift J.toAddSubgroup t (fun x hx => ht x hx)
  refine ⟨g.comp π.toAddMonoidHom, ?_, ?_⟩
  · intro x hx
    change g (π x) = 0
    rw [hx, map_zero]
  · intro b x
    obtain ⟨c, hc, hc'⟩ := approxTwo D b q
    change g (π (β b * ρ (P x))) = v b • F x
    rw [map_mul, ← hβ _ _ hc, hα, hρ, ← map_mul, ← hv _ _ hc']
    exact h c x

end LevelEvaluation

section AlexanderEvaluation

variable (W : ObjectProperty.FullSubcategory (above g f C)) (q : ℕ)
local notation "E₀" => mixedEnvelope N C Z₀ (W, SimplexCategory.mk q)
local notation "P₀" => MvPolynomial (Variables C Z₀ (W, SimplexCategory.mk q)) A
local notation "D₀" => mixedSystem N C Z₀ (W, SimplexCategory.mk q)
local notation "B₀" => C.precisionSystem 0 N
local notation "σ₀" => Fin 1 × C.V

private theorem augmentation_congr [Smooth g] (x y : (B₀).limit) (h : x.val 1 = y.val 1) :
    zeroAugmentation N C x = zeroAugmentation N C y := by
  rw [zeroAugmentation_def, pdProjection_def]
  exact congrArg (pdAugmentation_exists C Z₀ 1).exists.choose
    (congrArg (Ideal.quotientMap _ (C.reduction 0 N) (C.precision_le_pd 0 N 1)) h)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Integral evaluation on the image of the
mixed envelope in its rational jet, before factorial completion. The base map α
extends the inclusion of the first block of variables. Only its products
with separated fibre polynomials are prescribed. -/
private theorem integralJetEvaluation [Smooth g] [Smooth f] (_hc : G.IsICrystalline)
    (α : C.envelope 0 N →+* E₀)
    (hα : α.comp (C.polynomialMap 0 N) =
      (algebraMap P₀ E₀).comp (MvPolynomial.rename Sum.inl).toRingHom) :
    let jet := (mixedJet_exists N C Z₀ (W, SimplexCategory.mk q) q.succPNat).exists.choose
    ∃ t : jet.range →+ ((formsOnBasis f C f).X q).obj W,
      ∀ (b : C.envelope 0 N) (P : Fin (q+1) → MvPolynomial W.obj.V A),
        let z := fun k => MvPolynomial.eval₂Hom
          ((openScalars (f ≫ g) W.obj.U).comp (Ideal.Quotient.mk G.I)) (fun v : W.obj.V => v.val) (P k)
        let w := simpleForm f C f W q (z 0) (fun k => z k.succ)
        t (jet.rangeRestrict (α b * algebraMap P₀ E₀ (fibreTensor σ₀ P))) =
          f.appLE C.U W.obj.U W.property (zeroAugmentation N C ((B₀).of b)) •
            (show ((deRhamAlgebras f).exterior.piece q).val.obj (op W.obj.U) from w) := by sorry

end AlexanderEvaluation

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The local Čech–Alexander evaluation on
the smooth fibre chart. On separated polynomial tensors the map is
a₀ da₁ ∧ ... ∧ da_q. Base scalars specialize at the augmentation and
only the jet through order q contributes. -/
theorem alexanderForm_exists [Smooth g] [Smooth f] (_hc : G.IsICrystalline) (W : Zar) (q : ℕ) :
    let i := (W, SimplexCategory.mk q)
    let a := SimplexCategory.mk 0
    let D := mixedSystem N C a i
    let e := mixedResidues N C a i
    let poly := fun P : MvPolynomial (Variables C a i) A =>
      e.symm (D.of (algebraMap _ (mixedEnvelope N C a i) P))
    ∃! h : MixedRing N C a i →+ ((formsOnBasis f C f).X q).obj W,
      (∀ x, (e x).val q = 0 → h x = 0) ∧
      (∀ (b : C.completedEnvelope 0 N) x, h (baseInclusion N C a i b * x) =
        (f.appLE C.U W.obj.U W.property (zeroAugmentation N C b)) •
          (show ((deRhamAlgebras f).exterior.piece q).val.obj (op W.obj.U) from h x)) ∧
      ∀ (b : C.completedEnvelope 0 N) (P : Fin (q+1) → MvPolynomial W.obj.V A),
        let z := fun k => MvPolynomial.eval₂Hom
          ((openScalars (f ≫ g) W.obj.U).comp (Ideal.Quotient.mk G.I)) (fun v : W.obj.V => v.val) (P k)
        let lift := fun k => MvPolynomial.rename (fun w : W.obj.V =>
          (Sum.inr (k,w) : Variables C a i)) (P k)
        h (baseInclusion N C a i b * poly (∏ k, lift k)) =
          simpleForm f C f W q (f.appLE C.U W.obj.U W.property (zeroAugmentation N C b) * z 0)
            (fun k => z k.succ) := by
  intro i a D e poly
  let B := C.precisionSystem 0 N
  let E := mixedEnvelope N C a i
  let σ := Fin 1 × C.V
  let ι := algebraMap (MvPolynomial (Variables C a i) A) E
  let jet := (mixedJet_exists N C a i q.succPNat).exists.choose
  let π := ((Pi.evalRingHom (fun n => E ⧸ D.level n) q).comp D.limit.subtype).comp e.toRingHom
  let ρ := e.symm.toRingHom.comp D.of
  let u := baseInclusion N C a i
  let v := (f.appLE C.U W.obj.U W.property).hom.comp (zeroAugmentation N C)
  let M := ((deRhamAlgebras f).exterior.piece q).val.obj (op W.obj.U)
  have : HasUniqueDiv M := formsNsmul f C N W q
  let F := fun P : Fin (q+1) → MvPolynomial W.obj.V A =>
    let z := fun k => MvPolynomial.eval₂Hom
      ((openScalars (f ≫ g) W.obj.U).comp (Ideal.Quotient.mk G.I)) (fun w : W.obj.V => w.val) (P k)
    (show M from simpleForm f C f W q (z 0) (fun k => z k.succ))
  obtain ⟨α, hα, hlev, hu⟩ := baseInclusion_spec N C a i
  have hu' (b : C.envelope 0 N) : u (B.of b) = ρ (α b) := by
    apply e.injective
    exact (RingHom.congr_fun hu (B.of b)).trans
      ((B.map_of D α id monotone_id hlev b).trans (e.apply_symm_apply _).symm)
  have hρ (x : E) : π (ρ x) = Ideal.Quotient.mk (D.level q) x :=
    congrArg (fun y : D.limit => y.val q) (e.apply_symm_apply (D.of x))
  have base (p : MvPolynomial σ A) : ∃ b, u b = (ρ.comp ι) (MvPolynomial.rename Sum.inl p) :=
    ⟨B.of (C.polynomialMap 0 N p), (hu' _).trans (congrArg ρ (RingHom.congr_fun hα p))⟩
  have dense (x : MixedRing N C a i) :
      ∃ n : ℕ, n ≠ 0 ∧ ∃ p, π (n • x) = π ((ρ.comp ι) p) := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (π x)
    obtain ⟨m, hm, p, hp⟩ := mixedJet_dense f N C W q y
    refine ⟨m, hm, p, ?_⟩
    rw [map_nsmul, ← hy, ← map_nsmul, RingHom.comp_apply ρ, hρ]
    exact Ideal.Quotient.eq.mpr hp
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨t, ht⟩ := integralJetEvaluation f N C W q _hc α hα
    have hk (x : E) (hx : x ∈ D.level q) : jet.rangeRestrict x = 0 :=
      Subtype.ext (mixedLevel_le_jet f N C W q hx)
    have hv (x y : B.limit) (h : x.val 1 = y.val 1) : v x = v y :=
      congrArg (f.appLE C.U W.obj.U W.property).hom (augmentation_congr N C x y h)
    have hβ (x y : B.limit) (h : x.val q = y.val q) : π (u x) = π (u y) := by
      let proj := fun z : D.limit => z.val q
      exact (congrArg proj (RingHom.congr_fun hu x)).trans
        ((congrArg (Ideal.quotientMap _ α (hlev q)) h).trans
          (congrArg proj (RingHom.congr_fun hu y)).symm)
    obtain ⟨r, hr, hr'⟩ := liftEvaluation B (D.level q) q π u α v hv hβ
      (fun b => (congrArg π (hu' b)).trans (hρ _)) (fun P => ι (fibreTensor σ P)) ρ hρ F
      (t.comp jet.rangeRestrict.toAddMonoidHom)
      (fun x hx => (congrArg t (hk x hx)).trans (map_zero t)) ht
    refine ⟨r, hr, tensorScalar π u (ρ.comp ι) base dense v F r hr hr', ?_⟩
    intro b P
    refine (hr' b P).trans ?_
    exact (mul_smul (v b) _ _).symm
  · intro r s hr hs
    exact tensorExt (M := M) π u (ρ.comp ι) base dense r s hr.1 hs.1
      (fun b P => (hr.2.2 b P).trans (hs.2.2 b P).symm)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Restrict a chart cochain to a product of
an affine string and a simplex. The signed shuffle and subdivision are the
ordinary comparison from the simplicial replacement to the alternating
Čech–Alexander cochains. Then evaluate the last chart on relative forms. -/
def chartForm [Smooth g] [Smooth f] (hc : G.IsICrystalline) (p q : ℕ) (σ : Fin (p+1) ⥤ Zar)
    (x : (chartCochains f N C Z₀).complex.X ((p+q : ℕ) : ℤ)) :
    ((formsOnBasis f C f).X q).obj (σ.obj (Fin.last p)) :=
  let L := chartCochains f N C Z₀
  let M := (mixedDiagram_exists N C Z₀ (f := f)).choose
  let e := (mixedDiagram_exists N C Z₀ (f := f)).choose_spec.choose
  ∑ s : ShufflePath p q, ∑ τ : Equiv.Perm (Fin (q+1)),
    let F := (simplexFlag_exists q τ).some
    have h : (s.horizontal (Fin.last (p+q))).val + (s.vertical (Fin.last (p+q))).val = p+q :=
      s.steps (Fin.last (p+q))
    have h₁ := (s.horizontal (Fin.last (p+q))).isLt
    have h₂ := (s.vertical (Fin.last (p+q))).isLt
    have hp : s.horizontal (Fin.last (p+q)) = Fin.last p := Fin.ext (by simp only [Fin.val_last]; omega)
    have hq : s.vertical (Fin.last (p+q)) = Fin.last q := Fin.ext (by simp only [Fin.val_last]; omega)
    let γ := (s.horizontal.monotone.functor ⋙ σ).prod' (s.vertical.monotone.functor ⋙ F.flag)
    have w : γ.obj (Fin.last (p+q)) = (σ.obj (Fin.last p), SimplexCategory.mk q) :=
      Prod.ext (congrArg σ.obj hp) ((congrArg F.flag.obj hq).trans F.last)
    (shuffleSign s * (Equiv.Perm.sign τ : ℤ)) • (alexanderForm_exists f N C hc _ q).exists.choose
      (e _ (M.map (eqToHom w) (L.evaluate (p+q) x γ)))

local notation "upZ" => ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The augmented comparison commutes with
Čech–Alexander evaluation on every string of affine fibre charts, in every
exterior degree. Both sides are compared inside the same resolved Čech
complex. -/
def IsAugmentationComparison [Smooth g] [Smooth f] (hc : G.IsICrystalline)
    (Φ : (totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).functor.obj
      (relativeComplex f N C Z₀) ≅ affineDeRham (projU)) : Prop :=
  let p := projU
  let U := affineBaseSections p
  letI : U.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let I := (affineResolution_exists p).choose
  let K := chartCochains f N C Z₀
  let h := zeroAugmentation N C
  let S := ModuleCat.extendScalars.{u} h
  letI : S.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj h).isLeftAdjoint
  let I' := resolvedBasis f C
  ∃ (T : BasisTotal (I'.extend upZ))
    (res : (U.mapHomologicalComplex _).obj (I.extend upZ) ⟶ T.complex)
    (ca : (S.mapHomologicalComplex _).obj K.complex ⟶ T.complex),
    QuasiIso res ∧
    (∀ (n : ℤ) x (l : ℕ) (σ : Fin (l+1) ⥤ Zar), 0 < l → T.coordinates n (res.f n x) l σ = 0) ∧
    (∀ (n : ℕ) x (σ : Fin 1 ⥤ Zar), let W := σ.obj (Fin.last 0)
      let V := (fibreOpens f C).obj W
      ((I'.extendXIso upZ (i := n) (show (n : ℤ) = n-↑(0 : ℕ) by omega)).hom.app W)
          (T.coordinates n (res.f n x) 0 σ) =
        ((affineOpenModules p).obj (I.X n)).map (homOfLE (show V.unop ≤ ⊤ from le_top)).op
          ((U.map (I.extendXIso upZ (i := n) rfl).hom) x)) ∧
    (∀ (l q : ℕ) (σ : Fin (l+1) ⥤ Zar) (x : K.complex.X ((l+q : ℕ) : ℤ)),
      let W := σ.obj (Fin.last l)
      let lift := (ModuleCat.extendRestrictScalarsAdj h).homEquiv _ _ (ca.f ((l+q : ℕ) : ℤ))
      ((I'.extendXIso upZ (i := q) (show (q : ℤ) = ↑(l+q : ℕ)-(l : ℤ) by omega)).hom.app W)
          (T.coordinates _ (lift x) l σ) =
        ((basisResolution_exists f C).exists.choose.f q).app W (chartForm f N C hc l q σ x)) ∧
    Φ.hom ≫ DerivedCategory.Q.map res =
      (totalDerivedExtensionScalars.{u,u,0} h).comparison.app K.complex ≫ DerivedCategory.Q.map ca

section TotalConstruction
open AlgebraicTopology
variable {S : Type u} [CommRing S] {J : Type u} [Category.{u} J]

private def basisReplacement (F : J ⥤ ModuleCat.{u} S) :
    CosimplicialObject (ModuleCat.{u} S) where
  obj a := ModuleCat.of S (∀ σ : Fin (a.len+1) ⥤ J, F.obj (σ.obj (Fin.last a.len)))
  map {a b} θ := ModuleCat.ofHom
    (LinearMap.pi fun σ => (F.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))).hom
      ∘ₗ LinearMap.proj (θ.toOrderHom.monotone.functor ⋙ σ))
  map_id := by
    intro a
    ext x σ
    change F.map (σ.map (homOfLE (Fin.le_last (Fin.last a.len)))) (x σ) = x σ
    have h : σ.map (homOfLE (Fin.le_last (Fin.last a.len))) = 𝟙 _ := σ.map_id _
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((congrArg F.map h).trans (F.map_id _))) (x σ)
  map_comp := by
    intro a b c α β
    ext x σ
    change F.map (σ.map (homOfLE (Fin.le_last (β.toOrderHom (α.toOrderHom (Fin.last a.len))))))
        (x (α.toOrderHom.monotone.functor ⋙ β.toOrderHom.monotone.functor ⋙ σ)) =
      F.map (σ.map (homOfLE (Fin.le_last (β.toOrderHom (Fin.last b.len)))))
        (F.map (σ.map (homOfLE (β.toOrderHom.monotone
          (Fin.le_last (α.toOrderHom (Fin.last a.len))))))
          (x (α.toOrderHom.monotone.functor ⋙ β.toOrderHom.monotone.functor ⋙ σ)))
    rw [← ModuleCat.comp_apply, ← F.map_comp, ← σ.map_comp]
    rfl

private def basisReplacementMap {F G : J ⥤ ModuleCat.{u} S} (η : F ⟶ G) :
    basisReplacement F ⟶ basisReplacement G where
  app a := ModuleCat.ofHom (LinearMap.pi fun σ => (η.app (σ.obj (Fin.last a.len))).hom ∘ₗ
    LinearMap.proj σ)
  naturality := by
    intro a b θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext σ
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (η.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))))
      (x (θ.toOrderHom.monotone.functor ⋙ σ))

private def basisRow : (J ⥤ ModuleCat.{u} S) ⥤ CochainComplex (ModuleCat.{u} S) ℕ :=
  { obj := basisReplacement
    map := basisReplacementMap
    map_id := fun _ => by ext; rfl
    map_comp := fun _ _ => by ext; rfl } ⋙ alternatingCofaceMapComplex _

private def basisVertical (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (p : ℕ) (a b : ℤ) :
    ((basisRow.obj (I.X a)).X p) ⟶ ((basisRow.obj (I.X b)).X p) :=
  (basisReplacementMap (I.d a b)).app (SimplexCategory.mk p)

private def basisHorizontal (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ)
    (p : ℕ) {a b : ℤ} (h : a = b) :
    ((basisRow.obj (I.X a)).X p) ⟶ ((basisRow.obj (I.X b)).X (p+1)) :=
  h ▸ (basisRow.obj (I.X a)).d p (p+1)

private theorem basisVertical_sq (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (p : ℕ) (a b c : ℤ)
    (x : (basisRow.obj (I.X a)).X p) :
    basisVertical I p b c (basisVertical I p a b x) = 0 := by
  funext σ
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (NatTrans.congr_app (I.d_comp_d a b c) (σ.obj (Fin.last p)))) (x σ)

private theorem basisHorizontal_sq (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (p : ℕ) {a b c : ℤ}
    (h : a = b) (k : b = c) (x : (basisRow.obj (I.X a)).X p) :
    basisHorizontal I (p+1) k (basisHorizontal I p h x) = 0 := by
  subst b c
  change ((basisRow.obj (I.X a)).d p (p+1) ≫ (basisRow.obj (I.X a)).d (p+1) (p+1+1)) x = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

private theorem basisVertical_horizontal (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (p : ℕ)
    {a b c d : ℤ} (h : a = b) (k : c = d) (x : (basisRow.obj (I.X a)).X p) :
    basisVertical I (p+1) b d (basisHorizontal I p h x) =
      basisHorizontal I p k (basisVertical I p a c x) := by
  subst b d
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((basisRow.map (I.d a c)).comm p (p+1)).symm) x

private def basisTotalX (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) : ModuleCat.{u} S :=
  ModuleCat.of S (∀ p : ℕ, (basisRow.obj (I.X (n-(p : ℤ)))).X p)

private def basisTotalD (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) :
    basisTotalX I n ⟶ basisTotalX I (n+1) :=
  ModuleCat.ofHom (LinearMap.pi fun p =>
    match p with
    | 0 => (basisVertical I 0 _ _).hom ∘ₗ LinearMap.proj 0
    | p+1 =>
      (-1 : ℤ) ^ (p+1) • ((basisVertical I (p+1) _ _).hom ∘ₗ LinearMap.proj (p+1)) +
        (basisHorizontal I p (a := n-(p : ℤ)) (b := n+1-↑(p+1 : ℕ)) (by omega)).hom ∘ₗ
          LinearMap.proj p)

private theorem basisTotalD_zero (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ)
    (n : ℤ) (x : basisTotalX I n) :
    (basisTotalD I n x) 0 = basisVertical I 0 (n-↑(0 : ℕ)) (n+1-↑(0 : ℕ)) (x 0) := rfl

private theorem basisTotalD_succ (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ)
    (n : ℤ) (x : basisTotalX I n) (p : ℕ) :
    (basisTotalD I n x) (p+1) =
      (-1 : ℤ) ^ (p+1) • basisVertical I (p+1) (n-↑(p+1 : ℕ)) (n+1-↑(p+1 : ℕ)) (x (p+1)) +
        basisHorizontal I p (a := n-(p : ℤ)) (b := n+1-↑(p+1 : ℕ)) (by omega) (x p) := rfl

private theorem basisTotalD_sq (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) :
    basisTotalD I n ≫ basisTotalD I (n+1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply]
  have hcomm (p : ℕ) :
      basisVertical I (p+1) (n+1-↑(p+1 : ℕ)) (n+1+1-↑(p+1 : ℕ))
        (basisHorizontal I p (a := n-↑p) (by omega) (x p)) =
      basisHorizontal I p (b := n+1+1-↑(p+1 : ℕ)) (by omega)
        (basisVertical I p (n-↑p) (n+1-↑p) (x p)) :=
    basisVertical_horizontal I p (by omega) (by omega) (x p)
  funext p
  rcases p with _ | (_ | p)
  · rw [basisTotalD_zero, basisTotalD_zero, basisVertical_sq]
    rfl
  · rw [basisTotalD_succ, basisTotalD_succ, basisTotalD_zero]
    simp only [map_add, map_neg, basisVertical_sq, neg_zero, zero_add, pow_one, neg_one_zsmul,
      hcomm 0, neg_add_cancel]
    rfl
  · rw [basisTotalD_succ, basisTotalD_succ, basisTotalD_succ]
    simp only [map_add, map_zsmul, basisVertical_sq, basisHorizontal_sq, zsmul_zero,
      zero_add, add_zero, hcomm (p+1)]
    rw [pow_succ', neg_one_mul, neg_zsmul, neg_add_cancel]
    rfl

private theorem basisHorizontal_apply (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (p : ℕ) {a b : ℤ}
    (h : a = b) (x : (basisRow.obj (I.X a)).X p) (σ : Fin (p+2) ⥤ J) :
    basisHorizontal I p h x σ = ∑ j : Fin (p+2),
      let θ := (SimplexCategory.δ (n := p) j).toOrderHom
      (-1 : ℤ) ^ j.val • ((I.X a).map (σ.map (homOfLE (Fin.le_last (θ (Fin.last p))))) ≫
        (eqToHom (congrArg I.X h)).app _) (x (θ.monotone.functor ⋙ σ)) := by
  subst b
  change (basisRow.obj (I.X a)).d p (p+1) x σ = _
  simp only [eqToHom_refl, NatTrans.id_app, Category.comp_id]
  have hd : (basisRow.obj (I.X a)).d p (p+1) =
      AlternatingCofaceMapComplex.objD (basisReplacement (I.X a)) p :=
    CochainComplex.of_d (fun k => (basisReplacement (I.X a)).obj (SimplexCategory.mk k))
      (AlternatingCofaceMapComplex.objD (basisReplacement (I.X a))) p
  rw [hd]
  change (AlternatingCofaceMapComplex.objD (basisReplacement (I.X a)) p).hom x σ = _
  rw [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum]
  let summand (j : Fin (p+2)) :=
    ((-1 : ℤ) ^ j.val • (basisReplacement (I.X a)).δ j).hom
  refine (congrArg (fun t => t σ) (LinearMap.sum_apply Finset.univ summand x)).trans ?_
  exact Finset.sum_apply σ Finset.univ (fun j => summand j x)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The product totalization with its signed
chart and resolution differentials exists for a module diagram. -/
theorem basisTotal_exists (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) :
    Nonempty (BasisTotal I) := by
  let T := CochainComplex.of (basisTotalX I) (basisTotalD I) (basisTotalD_sq I)
  have hd (n : ℤ) : T.d n (n+1) = basisTotalD I n :=
    CochainComplex.of_d (basisTotalX I) (basisTotalD I) n
  refine ⟨⟨T, fun _ => LinearEquiv.refl _ _, ?_, ?_⟩⟩
  · intro n x σ
    rw [hd]
    rfl
  · intro n x p σ
    rw [hd]
    exact congrArg ((-1 : ℤ) ^ (p+1) •
        (I.d (n-↑(p+1 : ℕ)) (n+1-↑(p+1 : ℕ))).app _ (x (p+1) σ) + ·)
      (basisHorizontal_apply I p (by omega) (x p) σ)

end TotalConstruction

section TotalExt

variable {S : Type u} [CommRing S] {J : Type u} [Category.{u} J]
  {I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ}

private def totalTransport (T T' : BasisTotal I) : T.complex ⟶ T'.complex where
  f n := ModuleCat.ofHom ((T.coordinates n).trans (T'.coordinates n).symm).toLinearMap
  comm' := by
    rintro n _ rfl
    have coord (k : ℤ) (x : T.complex.X k) :
        T'.coordinates k (ModuleCat.ofHom ((T.coordinates k).trans
          (T'.coordinates k).symm).toLinearMap x) = T.coordinates k x :=
      (T'.coordinates k).apply_symm_apply _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (T'.coordinates (n+1)).injective
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    funext l σ
    cases l with
    | zero => rw [coord, T.differential₀, T'.differential₀, coord]
    | succ l => rw [coord, T.differential, T'.differential, coord]

private theorem totalTransport_coordinates (T T' : BasisTotal I) (k : ℤ) (x : T.complex.X k) :
    T'.coordinates k ((totalTransport T T').f k x) = T.coordinates k x :=
  (T'.coordinates k).apply_symm_apply _

variable {B : CochainComplex (J ⥤ ModuleCat.{u} S) ℕ}
  (T T' : BasisTotal (B.extend upZ))

private theorem zeroNegativeCoordinate {k : ℤ} (hk : k < 0) (W : J) :
    Subsingleton (((B.extend upZ).X k).obj W) := by
  have h := B.isZero_extend_X upZ k (fun n => by change (n : ℤ) ≠ k; omega)
  exact ModuleCat.isZero_iff_subsingleton.mp (((evaluation _ _).obj W).map_isZero h)

private theorem res_ext {L : CochainComplex (ModuleCat.{u} S) ℤ}
    (r : L ⟶ T.complex) (r' : L ⟶ T'.complex)
    (hr : ∀ (n : ℤ) x (l : ℕ) (σ : Fin (l+1) ⥤ J), 0 < l → T.coordinates n (r.f n x) l σ = 0)
    (hr' : ∀ (n : ℤ) x (l : ℕ) (σ : Fin (l+1) ⥤ J), 0 < l → T'.coordinates n (r'.f n x) l σ = 0)
    (h : ∀ (n : ℕ) x (σ : Fin 1 ⥤ J),
      T.coordinates n (r.f n x) 0 σ = T'.coordinates n (r'.f n x) 0 σ) :
    r ≫ totalTransport T T' = r' := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (T'.coordinates n).injective
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, totalTransport_coordinates]
  funext l σ
  cases l with
  | succ l => rw [hr _ _ _ _ (Nat.succ_pos _), hr' _ _ _ _ (Nat.succ_pos _)]
  | zero =>
    by_cases hn : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact h m x σ
    · exact (zeroNegativeCoordinate (B := B) (k := n-↑(0 : ℕ)) (by omega) _).elim _ _

private theorem ca_ext {R : Type u} [CommRing R] (ρ : R →+* S)
    {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (c : ((ModuleCat.extendScalars.{u} ρ).mapHomologicalComplex _).obj K ⟶ T.complex)
    (c' : ((ModuleCat.extendScalars.{u} ρ).mapHomologicalComplex _).obj K ⟶ T'.complex)
    (h : ∀ (l q : ℕ) (σ : Fin (l+1) ⥤ J) (x : K.X ((l+q : ℕ) : ℤ)),
      let n := ((l+q : ℕ) : ℤ)
      T.coordinates n ((ModuleCat.extendRestrictScalarsAdj ρ).homEquiv _ _ (c.f n) x) l σ =
        T'.coordinates n ((ModuleCat.extendRestrictScalarsAdj ρ).homEquiv _ _ (c'.f n) x) l σ) :
    c ≫ totalTransport T T' = c' := by
  apply HomologicalComplex.Hom.ext
  funext n
  let adj := ModuleCat.extendRestrictScalarsAdj ρ
  apply (adj.homEquiv (K.X n) (T'.complex.X n)).injective
  rw [HomologicalComplex.comp_f, adj.homEquiv_naturality_right]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (T'.coordinates n).injective
  change T'.coordinates n ((totalTransport T T').f n (adj.homEquiv _ _ (c.f n) x)) = _
  refine (totalTransport_coordinates T T' n (adj.homEquiv _ _ (c.f n) x)).trans ?_
  funext l σ
  by_cases hn : (l : ℤ) ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = ↑(l+q : ℕ) := ⟨(n-l).toNat, by omega⟩
    exact h l q σ x
  · exact (zeroNegativeCoordinate (B := B) (k := n-↑l) (by omega) _).elim _ _

end TotalExt

section RoosDescent

open HomologicalComplex Roos
attribute [local instance] abDiagramInjectives abLimAdditive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J] [Quiver.IsThin J]

private def sources {S : Type u} (j : S → J) : Neighbourhoods J S where
  mem s k := Nonempty (k ⟶ j s)
  down g _ h := ⟨g ≫ h.some⟩
  filtered s :=
    { nonempty := ⟨⟨j s, ⟨𝟙 _⟩⟩⟩
      cocone_objs i k := ⟨⟨j s, ⟨𝟙 _⟩⟩, ObjectProperty.homMk i.property.some,
        ObjectProperty.homMk k.property.some, trivial⟩
      cocone_maps _ _ _ _ := ⟨_, 𝟙 _, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩ }

private theorem coRep_vanish {S : Type u} (j : S → J) (M : S → ModuleCat.{u} B) (n : ℕ) :
    IsZero ((lim.rightDerived (n+1)).obj (coRep j M ⋙ forget₂ _ AddCommGrpCat)) := by
  let D := sources j
  let V (s : S) := (forget₂ _ AddCommGrpCat).obj (M s)
  let φ : D.sections V ⟶ coRep j M ⋙ forget₂ _ AddCommGrpCat :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x s h => x s ⟨⟨h⟩⟩) (fun _ _ => rfl)) }
  let ψ : coRep j M ⋙ forget₂ _ AddCommGrpCat ⟶ D.sections V :=
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x s h => x s h.down.some) (fun _ _ => rfl))
      naturality := by
        intro i k g
        ext x
        funext s h
        exact congrArg (x s) (Subsingleton.elim _ _) }
  let e : coRep j M ⋙ forget₂ _ AddCommGrpCat ≅ D.sections V :=
    { hom := ψ
      inv := φ
      hom_inv_id := by
        ext k x
        funext s h
        exact congrArg (x s) (Subsingleton.elim _ _)
      inv_hom_id := by ext k x; rfl }
  exact (D.lim_vanish V n).of_iso ((lim.rightDerived (n+1)).mapIso e)

/-- The terms of the cobar resolution become acyclic for the limit
after forgetting scalars. Since the forgetful functor preserves limits
and reflects quasi-isomorphisms, the Roos rows are exact in positive degrees. -/
private theorem roAcyclic_of_vanish (G : J ⥤ ModuleCat.{u} B)
    (hv : ∀ n : ℕ, IsZero ((lim.rightDerived (n+1)).obj (G ⋙ forget₂ _ AddCommGrpCat))) :
    RoAcyclic G := by
  let U := forget₂ (ModuleCat.{u} B) AddCommGrpCat
  let F := (Functor.whiskeringRight J _ _).obj U
  let A := lim (J := J) (C := AddCommGrpCat.{u})
  let ι := cobarι G
  have hι := HomologicalComplex.quasiIso_map_of_preservesHomology (cobarι G) F
  have hq : QuasiIso ((A.mapHomologicalComplex _).map ((F.mapHomologicalComplex _).map ι)) := by
    apply Stacks.AcyclicQuasiIso.quasiIso_map
    · intro i
      cases i with
      | zero =>
        apply Stacks.AcyclicQuasiIso.rightAcyclic_of_iso A
          (F.mapIso (singleObjXSelf (.up ℕ) 0 G).symm)
        apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived A _).mpr
        rintro (_|k) hk
        · exact (lt_irrefl _ hk).elim
        · exact hv k
      | succ i =>
        exact Stacks.Cohomology.Leray.rightAcyclic_of_injective A _ (F.map_isZero
          (isZero_single_obj_X (.up ℕ) 0 G (i+1) (Nat.succ_ne_zero i))).injective
    · intro i
      apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived A _).mpr
      rintro (_|k) hk
      · exact (lt_irrefl _ hk).elim
      · exact coRep_vanish (fun σ : Fin (i+1) ⥤ J => σ.obj 0)
          (fun σ => G.obj (σ.obj (Fin.last i))) k
  have h : QuasiIso ((lim.mapHomologicalComplex _).map ι) := by
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).mp
    let e := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := J) U) (.up ℕ)
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
      (e.hom.naturality ι).symm)).mpr hq
  refine roAcyclic_of_exactAt G fun p => ?_
  have hz : ((lim.mapHomologicalComplex _).obj
      ((CochainComplex.single₀ (J ⥤ ModuleCat.{u} B)).obj G)).ExactAt (p + 1) := by
    rw [exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp)]
    exact ShortComplex.exact_of_isZero_X₂ _ (Functor.map_isZero (lim : (J ⥤ ModuleCat.{u} B) ⥤ _)
      (isZero_single_obj_X (.up ℕ) 0 G (p + 1) (Nat.succ_ne_zero p)))
  exact (quasiIsoAt_iff_exactAt ((lim.mapHomologicalComplex _).map ι) (p + 1) hz).mp
    inferInstance

end RoosDescent

section TotalDescent

open Roos HomologicalComplex
variable {S : Type u} [CommRing S] {J : Type u} [Category.{u} J]
    {I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ} (T : BasisTotal I)

private theorem natₗ_bijective {F G : J ⥤ ModuleCat.{u} S} (f : F ⟶ G) [IsIso f] (p : ℕ) :
    Function.Bijective (natₗ f p) := by
  have hi {A B : J ⥤ ModuleCat.{u} S} (a : A ⟶ B) (b : B ⟶ A) (h : a ≫ b = 𝟙 A) :
      Function.LeftInverse (natₗ b p) (natₗ a p) := by
    intro x
    rw [natₗ_comp_apply, h, natₗ_id]
  exact ⟨(hi f (inv f) (IsIso.hom_inv_id f)).injective,
    (hi (inv f) f (IsIso.inv_hom_id f)).surjective⟩

private def shiftRow (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) (p : ℕ) :
    I.X (n-p) ⟶ I.X (n+1-↑(p+1 : ℕ)) := eqToHom (congrArg I.X (by omega))

private theorem shiftRow_iso (n : ℤ) (p : ℕ) : IsIso (shiftRow I n p) := by
  unfold shiftRow
  infer_instance

attribute [local instance] shiftRow_iso

private theorem next_row (n : ℤ) (x : T.complex.X n) (p : ℕ)
    (h : T.coordinates n x (p+1) = 0) :
    T.coordinates (n+1) (T.complex.d n (n+1) x) (p+1) =
      natₗ (shiftRow I n p) (p+1) (dₗ _ p (T.coordinates n x p)) := by
  funext σ
  rw [T.differential, h, Pi.zero_apply, map_zero, smul_zero, zero_add,
    natₗ_apply, dₗ_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [map_zsmul]
  rfl

private def firstRow (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) :
    (limit (I.X n) : ModuleCat.{u} S) →ₗ[S] Cochains (I.X (n-↑(0 : ℕ))) 0 :=
  (natₗ (eqToHom (congrArg I.X (show n = n-↑(0 : ℕ) by omega))) 0).comp (εₗ (I.X n))

private theorem firstRow_inj (n : ℤ) : Function.Injective (firstRow I n) :=
  (natₗ_bijective (eqToHom _) 0).injective.comp (εₗ_injective _)

private theorem firstRow_cycle (n : ℤ) (x : (limit (I.X n) : ModuleCat.{u} S)) :
    dₗ _ 0 (firstRow I n x) = 0 := by
  rw [firstRow, LinearMap.comp_apply, d_natₗ, d_εₗ, map_zero]

private theorem firstRow_surj (n : ℤ) (x : Cochains (I.X (n-↑(0 : ℕ))) 0)
    (hx : dₗ _ 0 x = 0) : ∃ a, firstRow I n a = x := by
  let f := eqToHom (congrArg I.X (show n = n-↑(0 : ℕ) by omega))
  obtain ⟨y, rfl⟩ := (natₗ_bijective f 0).surjective x
  rw [d_natₗ] at hx
  obtain ⟨a, rfl⟩ := exists_εₗ _ y ((natₗ_bijective f 1).injective (hx.trans (map_zero _).symm))
  exact ⟨a, rfl⟩

private theorem firstRow_natural (n : ℤ) (x : (limit (I.X n) : ModuleCat.{u} S)) :
    natₗ (I.d (n-↑(0 : ℕ)) (n+1-↑(0 : ℕ))) 0 (firstRow I n x) =
      firstRow I (n+1) ((lim.map (I.d n (n+1))).hom x) := by
  rw [firstRow, firstRow, LinearMap.comp_apply, LinearMap.comp_apply, ← εₗ_natural,
    natₗ_comp_apply, natₗ_comp_apply]
  have h {a b c d : ℤ} (hab : a = b) (hcd : c = d) :
      eqToHom (congrArg I.X hab) ≫ I.d b d = I.d a c ≫ eqToHom (congrArg I.X hcd) := by
    subst b d
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [h] <;> omega

private def inclRow (I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ) (n : ℤ) (p : ℕ) :
    (limit (I.X n) : ModuleCat.{u} S) →ₗ[S] Cochains (I.X (n-p)) p :=
  match p with
  | 0 => firstRow I n
  | _+1 => 0

private def includeLimit (n : ℤ) : limit (I.X n) ⟶ T.complex.X n :=
  ModuleCat.ofHom ((T.coordinates n).symm.toLinearMap.comp (LinearMap.pi (inclRow I n)))

private theorem includeLimit_zero (n : ℤ) (x : (limit (I.X n) : ModuleCat.{u} S)) :
    T.coordinates n (includeLimit T n x) 0 = firstRow I n x :=
  congrFun ((T.coordinates n).apply_symm_apply ((LinearMap.pi (inclRow I n)) x)) 0

private theorem includeLimit_succ (n : ℤ) (x : (limit (I.X n) : ModuleCat.{u} S)) (p : ℕ) :
    T.coordinates n (includeLimit T n x) (p+1) = 0 :=
  congrFun ((T.coordinates n).apply_symm_apply ((LinearMap.pi (inclRow I n)) x)) (p+1)

private theorem includeLimit_inj (n : ℤ) : Function.Injective (includeLimit T n) := by
  intro x y h
  apply firstRow_inj n
  rw [← includeLimit_zero T, ← includeLimit_zero T, h]

private def totalUnit : (lim.mapHomologicalComplex _).obj I ⟶ T.complex where
  f := includeLimit T
  comm' := by
    intro n m h
    obtain rfl : n+1 = m := h
    ext x
    apply (T.coordinates _).injective
    funext p
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    cases p with
    | zero =>
      rw [includeLimit_zero]
      refine (funext (T.differential₀ n (includeLimit T n x))).trans ?_
      rw [includeLimit_zero]
      exact firstRow_natural n x
    | succ p =>
      rw [includeLimit_succ, next_row T _ _ p (includeLimit_succ T n x p)]
      cases p with
      | zero => rw [includeLimit_zero, firstRow_cycle, map_zero]
      | succ p => rw [includeLimit_succ, map_zero, map_zero]

private theorem lift_row (n : ℤ) (p : ℕ) (c : Cochains (I.X (n+1-↑(p+1 : ℕ))) p) :
    ∃ b : T.complex.X n,
      T.coordinates (n+1) (T.complex.d n (n+1) b) (p+1) = dₗ _ p c ∧
      ∀ k > p+1, T.coordinates (n+1) (T.complex.d n (n+1) b) k = 0 := by
  obtain ⟨a, rfl⟩ := (natₗ_bijective (shiftRow I n p) p).surjective c
  let u : ∀ k : ℕ, Cochains (I.X (n-k)) k :=
    Pi.single p a
  let b := (T.coordinates n).symm u
  have hb : T.coordinates n b = u := (T.coordinates n).apply_symm_apply _
  have h0 (k : ℕ) (hk : p < k) : T.coordinates n b k = 0 := by
    rw [hb]
    exact Pi.single_eq_of_ne hk.ne' _
  refine ⟨b, ?_, ?_⟩
  · rw [next_row T _ _ p (h0 _ (Nat.lt_succ_self p)), hb, d_natₗ]
    dsimp only [u]
    rw [Pi.single_eq_same]
  · rintro (_|k) hk
    · omega
    rw [next_row T _ _ k (h0 _ (by omega)), h0 k (by omega), map_zero, map_zero]

private theorem closed_row (n : ℤ) (x : T.complex.X n)
    (hx : ∀ k : ℕ, T.coordinates (n+1) (T.complex.d n (n+1) x) (k+1) = 0)
    (p : ℕ) (hp : T.coordinates n x (p+1) = 0) :
    dₗ _ p (T.coordinates n x p) = 0 := by
  apply (natₗ_bijective (shiftRow I n p) (p+1)).injective
  rw [← next_row T n x p hp, hx, map_zero]

/-- If the differential is supported in horizontal degree zero, subtract
boundaries starting at the largest nonzero horizontal degree. The final
degree-zero cocycle comes from the limit. -/
private theorem lower_rows (ha : ∀ k, RoAcyclic (I.X k)) (n : ℤ) (x : T.complex.X (n+1))
    (hx : ∀ k : ℕ, T.coordinates (n+1+1) (T.complex.d (n+1) (n+1+1) x) (k+1) = 0)
    (p : ℕ) (hp : ∀ k > p, T.coordinates (n+1) x k = 0) :
    ∃ a b, x = includeLimit T (n+1) a + T.complex.d n (n+1) b := by
  induction p generalizing x with
  | zero =>
    obtain ⟨a, ha⟩ := firstRow_surj _ _ (closed_row T _ x hx 0 (hp _ (by omega)))
    refine ⟨a, 0, ?_⟩
    rw [map_zero, add_zero]
    apply (T.coordinates _).injective
    funext k
    cases k with
    | zero => rw [includeLimit_zero, ha]
    | succ k => rw [includeLimit_succ, hp _ (by omega)]
  | succ p ih =>
    obtain ⟨c, hc⟩ := ha _ p _ (closed_row T _ x hx (p+1) (hp _ (by omega)))
    obtain ⟨b, hb, hb'⟩ := lift_row T n p c
    have hy : T.complex.d (n+1) (n+1+1) (x - T.complex.d n (n+1) b) =
        T.complex.d (n+1) (n+1+1) x := by
      rw [map_sub, ← ModuleCat.comp_apply, d_comp_d]
      exact sub_zero _
    obtain ⟨a, z, hz⟩ := ih (x - T.complex.d n (n+1) b) (by rw [hy]; exact hx) (by
      intro k hk
      rw [map_sub, Pi.sub_apply]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | h
      · rw [hb, hc, sub_self]
      · rw [hp k h, hb' k h, sub_self])
    exact ⟨a, z + b, by rw [map_add, ← add_assoc]; exact sub_eq_iff_eq_add.mp hz⟩

private theorem reduce_rows (ha : ∀ k, RoAcyclic (I.X k)) (hz : ∀ k < 0, IsZero (I.X k))
    (n : ℤ) (x : T.complex.X (n+1))
    (hx : ∀ k : ℕ, T.coordinates (n+1+1) (T.complex.d (n+1) (n+1+1) x) (k+1) = 0) :
    ∃ a b, x = includeLimit T (n+1) a + T.complex.d n (n+1) b := by
  refine lower_rows T ha n x hx (n+1).toNat fun k hk => ?_
  exact cochains_eq_zero_of_isZero (hz _ (by omega)) _

private theorem totalUnit_quasiIso (ha : ∀ k, RoAcyclic (I.X k)) (hz : ∀ k < 0, IsZero (I.X k)) :
    QuasiIso (totalUnit T) := by
  let L : CochainComplex (ModuleCat.{u} S) ℤ := (lim.mapHomologicalComplex _).obj I
  let r : L ⟶ T.complex := totalUnit T
  have hr (n : ℤ) : Function.Injective (r.f n) := includeLimit_inj T n
  have hc (n : ℤ) (a : L.X n) :
      T.complex.d n (n+1) (r.f n a) = r.f (n+1) (L.d n (n+1) a) :=
    ConcreteCategory.congr_hom (r.comm n (n+1)) a
  have hdd (n : ℤ) (x : T.complex.X n) :
      T.complex.d (n+1) (n+1+1) (T.complex.d n (n+1) x) = 0 :=
    ConcreteCategory.congr_hom (T.complex.d_comp_d n (n+1) (n+1+1)) x
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ _ AddCommGrpCat)).mp
  constructor
  intro i
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1, by omega⟩
  apply HomologicalComplex₂.quasiIsoAt_of_elements
  · intro y hy
    change T.complex.d (n+1) (n+1+1) y = 0 at hy
    obtain ⟨a, b, e⟩ := reduce_rows T ha hz n y (by
      intro k
      rw [hy, map_zero]; rfl)
    refine ⟨a, hr _ ?_, b, e⟩
    change r.f _ (L.d _ _ a) = r.f _ 0
    rw [← hc, map_zero]
    change y = r.f (n+1) a + T.complex.d n (n+1) b at e
    rw [e, map_add, hdd, add_zero] at hy
    exact hy
  · intro x _ y hy
    change r.f (n+1) x = T.complex.d n (n+1) y at hy
    have H (m : ℤ) (h : m+1 = n) : ∃ a b, y = r.f n a + T.complex.d m n b := by
      subst n
      apply reduce_rows T ha hz
      intro k
      rw [← hy]
      exact includeLimit_succ T _ _ k
    obtain ⟨a, b, e⟩ := H (n-1) (by omega)
    refine ⟨a, hr _ ?_⟩
    change r.f _ (L.d _ _ a) = r.f _ x
    rw [← hc, hy, e, map_add, ← ModuleCat.comp_apply (T.complex.d (n-1) n), d_comp_d]
    exact (add_zero _).symm

end TotalDescent

section LimitDescent
open Roos HomologicalComplex
variable {S : Type u} [CommRing S] {J : Type u} [Category.{u} J]
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    {P : D ⥤ (J ⥤ ModuleCat.{u} S)} [P.PreservesZeroMorphisms]
    {V : D ⥤ ModuleCat.{u} S} [V.PreservesZeroMorphisms]
    (I : CochainComplex D ℕ) (α : V ≅ P ⋙ lim)
local notation "emb" => ComplexShape.embeddingUpNat

private def globalLimitIso (α : V ≅ P ⋙ lim) :
    (V.mapHomologicalComplex _).obj (I.extend emb) ≅
      (lim.mapHomologicalComplex _).obj (((P.mapHomologicalComplex _).obj I).extend emb) :=
  (NatIso.mapHomologicalComplex α _).app (I.extend emb) ≪≫
    (lim.mapHomologicalComplex _).mapIso (mapHomologicalComplexExtendIso P I emb).symm

private theorem globalLimitIso_app (n : ℕ) (W : J) :
    (globalLimitIso I α).hom.f n ≫ limit.π _ W ≫
        (((P.mapHomologicalComplex _).obj I).extendXIso emb (i := n) rfl).hom.app W =
    V.map (I.extendXIso emb (i := n) rfl).hom ≫ α.hom.app (I.X n) ≫ limit.π _ W := by
  let e := mapHomologicalComplexExtendIso P I emb
  have he : e.inv.f n ≫ (((P.mapHomologicalComplex _).obj I).extendXIso emb (i := n) rfl).hom =
      P.map (I.extendXIso emb (i := n) rfl).hom := by
    apply (cancel_epi (e.hom.f n)).mp
    have h : e.hom.f n ≫ e.inv.f n = 𝟙 _ := congrArg (fun t => t.f n) e.hom_inv_id
    rw [← Category.assoc, h, Category.id_comp, mapHomologicalComplexExtendIso_hom_f P I emb (i := n) (i' := (n : ℤ)) rfl,
      Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id]
    exact (Category.comp_id _).symm
  change (α.hom.app _ ≫ lim.map (e.inv.f n)) ≫ _ = _
  rw [Category.assoc, lim_map, limMap_π_assoc, ← NatTrans.comp_app, he,
    ← Category.assoc (V.map _), α.hom.naturality, Functor.comp_map, Category.assoc, lim_map, limMap_π]
  rfl

private theorem firstRow_extend (K : CochainComplex (J ⥤ ModuleCat.{u} S) ℕ)
    (n : ℕ) (a : (limit ((K.extend emb).X n) : ModuleCat.{u} S)) (σ : Fin 1 ⥤ J) :
    let W := σ.obj (Fin.last 0)
    ((K.extendXIso emb (i := n) (show (n : ℤ) = n-↑(0 : ℕ) by omega)).hom.app W)
      (firstRow (K.extend emb) n a σ) =
      ((K.extendXIso emb (i := n) rfl).hom.app W) (limit.π ((K.extend emb).X n) W a) := by
  intro W
  have he {m : ℤ} (h : (n : ℤ) = m) :
      eqToHom (congrArg (K.extend emb).X h) ≫ (K.extendXIso emb (i := n) h).hom =
        (K.extendXIso emb (i := n) rfl).hom := by
    subst m
    rw [eqToHom_refl, Category.id_comp]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app W)
    (he (show (n : ℤ) = n-↑(0 : ℕ) by omega))) (limit.π ((K.extend emb).X n) W a)

private theorem total_descent (T : BasisTotal (((P.mapHomologicalComplex _).obj I).extend emb)) (α : V ≅ P ⋙ lim)
    (ha : ∀ k, RoAcyclic (P.obj (I.X k))) :
    ∃ res : (V.mapHomologicalComplex _).obj (I.extend emb) ⟶ T.complex,
      QuasiIso res ∧
      (∀ (n : ℤ) x (l : ℕ) (σ : Fin (l+1) ⥤ J), 0 < l → T.coordinates n (res.f n x) l σ = 0) ∧
      ∀ (n : ℕ) x (σ : Fin 1 ⥤ J), let W := σ.obj (Fin.last 0)
        ((((P.mapHomologicalComplex _).obj I).extendXIso emb (i := n) (show (n : ℤ) = n-↑(0 : ℕ) by omega)).hom.app W)
            (T.coordinates n (res.f n x) 0 σ) =
          limit.π (P.obj (I.X n)) W (α.hom.app (I.X n) ((V.map (I.extendXIso emb (i := n) rfl).hom) x)) := by
  let e := globalLimitIso I α
  have := totalUnit_quasiIso T (roAcyclic_extend_X ((P.mapHomologicalComplex _).obj I) ha)
    (isZero_extend_X_neg ((P.mapHomologicalComplex _).obj I))
  refine ⟨e.hom ≫ totalUnit T, inferInstance, ?_, ?_⟩
  · rintro n x (_|l) σ hl
    · omega
    · exact congrFun (includeLimit_succ T n (e.hom.f n x) l) σ
  · intro n x σ W
    have ht : (e.hom ≫ totalUnit T).f n x = includeLimit T n (e.hom.f n x) := rfl
    rw [ht]
    rw [includeLimit_zero, firstRow_extend]
    exact ConcreteCategory.congr_hom (globalLimitIso_app I α n W) x

end LimitDescent

section ChartLimit

private def chartCone (M : _root_.SheafOfModules.{u} (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} (projU).base).obj (Spec Γ(Y, C.U)).sheaf))) :
    Cone ((affineOpenModules (projU) ⋙
    (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)).obj M) where
  pt := (affineBaseSections (projU)).obj M
  π :=
    { app := fun W => ((affineOpenModules (projU)).obj M).map
        (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op
      naturality := by
        intro W W' t
        exact (Category.id_comp _).trans (((affineOpenModules (projU)).obj M).map_comp
          (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op
          ((fibreOpens f C).map t)) }

private theorem coneNaturality {B J : Type*} [Category* B] [Category* J] [HasLimitsOfShape J B]
    {F G : J ⥤ B} (c : Cone F) (d : Cone G) (f : c.pt ⟶ d.pt) (g : F ⟶ G)
    (h : ∀ i, f ≫ d.π.app i = c.π.app i ≫ g.app i) :
    f ≫ limit.lift _ d = limit.lift _ c ≫ lim.map g := by
  refine limit.hom_ext fun i => ?_
  rw [lim_map, Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc, h]

private def chartLimit : affineBaseSections (projU) ⟶ (affineOpenModules (projU) ⋙
    (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)) ⋙ lim where
  app M := limit.lift _ (chartCone f C M)
  naturality := by
    intro M M' t
    let P := affineOpenModules (projU) ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)
    refine coneNaturality (chartCone f C M) (chartCone f C M')
      ((affineBaseSections (projU)).map t) (P.map t) fun W => ?_
    exact ((affineOpenModules (projU)).map t).naturality
      (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤ from le_top)).op |>.symm

private theorem chartLimit_iso [Smooth f] [Smooth g] : IsIso (chartLimit f C) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro M
  let H : TopCat.Sheaf AddCommGrpCat.{u} (f ⁻¹ᵁ C.U).toScheme.carrier :=
    ⟨M.val.presheaf, M.isSheaf⟩
  let D := (affineOpenModules (projU) ⋙
    (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)).obj M
  have hg (y : (limit D : ModuleCat.{u} Γ(Y, C.U))) :=
    glueBasis (fibreOpens f C) (fibreFiltered f C) H (fun j => limit.π D j y)
      (fun g => ConcreteCategory.congr_hom (limit.w D g) y)
  have hπ (x : (affineBaseSections (projU)).obj M) (j : Zar) :
      limit.π D j ((chartLimit f C).app M x) =
        H.obj.map (homOfLE (show ((fibreOpens f C).obj j).unop ≤ ⊤ from le_top)).op x :=
    ConcreteCategory.congr_hom (limit.lift_π (chartCone f C M) j) x
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    exact (hg ((chartLimit f C).app M y)).unique
      (fun j => (hπ x j).symm.trans (congrArg (limit.π D j) h)) (fun j => (hπ y j).symm)
  · intro y
    obtain ⟨a, ha, _⟩ := hg y
    exact ⟨a, Concrete.limit_ext D _ _ fun j => (hπ a j).trans (ha j)⟩

end ChartLimit

section Comparison

private theorem comparison_unique [Smooth g] [Smooth f] (hc : G.IsICrystalline)
    {Φ Ψ : (totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).functor.obj
      (relativeComplex f N C Z₀) ≅ affineDeRham (projU)}
    (hΦ : IsAugmentationComparison f N C hc Φ) (hΨ : IsAugmentationComparison f N C hc Ψ) :
    Φ = Ψ := by
  obtain ⟨T, r, c, hr, hz, h₀, hc₁, hΦ⟩ := hΦ
  obtain ⟨T', r', c', hr', hz', h₀', hc₂, hΨ⟩ := hΨ
  have hres : r ≫ totalTransport T T' = r' := by
    refine res_ext T T' r r' hz hz' ?_
    intro n x σ
    let e := ((resolvedBasis f C).extendXIso upZ (i := n)
      (show (n : ℤ) = n-↑(0 : ℕ) by omega)).app (σ.obj (Fin.last 0))
    exact e.toLinearEquiv.injective ((h₀ n x σ).trans (h₀' n x σ).symm)
  have hca : c ≫ totalTransport T T' = c' := by
    refine ca_ext T T' (zeroAugmentation N C) c c' ?_
    intro l q σ x
    let e := ((resolvedBasis f C).extendXIso upZ (i := q)
      (show (q : ℤ) = ↑(l+q : ℕ)-(l : ℤ) by omega)).app (σ.obj (Fin.last l))
    exact e.toLinearEquiv.injective ((hc₁ l q σ x).trans (hc₂ l q σ x).symm)
  apply Iso.ext
  apply (cancel_mono (DerivedCategory.Q.map r')).mp
  erw [hΨ, ← hres, ← hca, Functor.map_comp, Functor.map_comp, ← Category.assoc, hΦ, Category.assoc]
  rfl

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The Čech coaugmentation on the chosen
injective resolution computes global sections by Zariski descent and
contraction of the systems of generators. -/
private theorem resolvedCechDescent [Smooth g] [Smooth f]
    (T : BasisTotal ((resolvedBasis f C).extend upZ)) :
    let p := projU
    let U := affineBaseSections p
    letI : U.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let I := (affineResolution_exists p).choose
    ∃ res : (U.mapHomologicalComplex _).obj (I.extend upZ) ⟶ T.complex,
      QuasiIso res ∧
      (∀ (n : ℤ) x (l : ℕ) (σ : Fin (l+1) ⥤ Zar), 0 < l → T.coordinates n (res.f n x) l σ = 0) ∧
      ∀ (n : ℕ) x (σ : Fin 1 ⥤ Zar), let W := σ.obj (Fin.last 0)
        let V := (fibreOpens f C).obj W
        (((resolvedBasis f C).extendXIso upZ (i := n) (show (n : ℤ) = n-↑(0 : ℕ) by omega)).hom.app W)
            (T.coordinates n (res.f n x) 0 σ) =
          ((affineOpenModules p).obj (I.X n)).map (homOfLE (show V.unop ≤ ⊤ from le_top)).op
            ((U.map (I.extendXIso upZ (i := n) rfl).hom) x) := by
  intro p U I
  let P := affineOpenModules p ⋙ (Functor.whiskeringLeft _ _ _).obj (fibreOpens f C)
  let : P.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let : U.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have := chartLimit_iso f C
  have ha (n : ℕ) : Roos.RoAcyclic (P.obj (I.X n)) := by
    let : Quiver.IsThin Zar := fun _ _ =>
      ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
    have : Injective (I.X n) := (affineResolution_exists p).choose_spec.1 n
    exact roAcyclic_of_vanish _ (abSections_vanish (I.X n) (fibreOpens f C) (fibreFiltered f C))
  obtain ⟨res, hr, hz, h⟩ := total_descent (V := U) (P := P) I T (asIso (chartLimit f C)) ha
  refine ⟨res, hr, hz, ?_⟩
  intro n x σ W V
  exact (h n x σ).trans (ConcreteCategory.congr_hom
    (limit.lift_π (chartCone f C (I.X n)) W) ((U.map (I.extendXIso upZ (i := n) rfl).hom) x))

/-- The formula for the scalar adjoint of a map into the resolved Čech complex. -/
private def EvaluatesCharts [Smooth g] [Smooth f] (hc : G.IsICrystalline)
    (T : BasisTotal ((resolvedBasis f C).extend upZ))
    (ca : ((ModuleCat.extendScalars.{u} (zeroAugmentation N C)).mapHomologicalComplex _).obj
      (chartCochains f N C Z₀).complex ⟶ T.complex) : Prop :=
  ∀ (l q : ℕ) (σ : Fin (l+1) ⥤ Zar) (x : (chartCochains f N C Z₀).complex.X ((l+q : ℕ) : ℤ)),
    let W := σ.obj (Fin.last l)
    let lift := (ModuleCat.extendRestrictScalarsAdj (zeroAugmentation N C)).homEquiv _ _
      (ca.f ((l+q : ℕ) : ℤ))
    (((resolvedBasis f C).extendXIso upZ (i := q)
      (show (q : ℤ) = ↑(l+q : ℕ)-(l : ℤ) by omega)).hom.app W)
        (T.coordinates _ (lift x) l σ) =
      ((basisResolution_exists f C).exists.choose.f q).app W (chartForm f N C hc l q σ x)

section ChartBoundary

variable {J : Type u} [Category.{u} J] {R S : Type u} [CommRing R] [CommRing S]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (D : CochainComplex (J ⥤ AddCommGrpCat.{u}) ℤ)

/-- The two component identities for a map to the Čech total complex.
This formulation uses only abelian groups on the target. -/
private def BoundaryLaw
    (z : ∀ n : ℤ, K.X n → ∀ (p : ℕ) (σ : Fin (p+1) ⥤ J), (D.X (n-p)).obj (σ.obj (Fin.last p))) :
    Prop :=
  ∀ (n : ℤ) (x : K.X n),
    (∀ σ : Fin 1 ⥤ J, z (n+1) (K.d n (n+1) x) 0 σ =
      (D.d (n-↑(0 : ℕ)) (n+1-↑(0 : ℕ))).app _ (z n x 0 σ)) ∧
    ∀ (p : ℕ) (σ : Fin (p+2) ⥤ J), z (n+1) (K.d n (n+1) x) (p+1) σ =
      (-1 : ℤ) ^ (p+1) • (D.d _ _).app _ (z n x (p+1) σ) +
      ∑ j : Fin (p+2),
        let θ := (SimplexCategory.δ (n := p) j).toOrderHom
        let w : n-(p : ℤ) = n+1-↑(p+1 : ℕ) := by omega
        (-1 : ℤ) ^ j.val • ((D.X _).map (σ.map (homOfLE (Fin.le_last (θ (Fin.last p))))) ≫
          (eqToHom (congrArg D.X w)).app _) (z n x p (θ.monotone.functor ⋙ σ))

variable {K D}

private theorem BoundaryLaw.map {E : CochainComplex (J ⥤ AddCommGrpCat.{u}) ℤ}
    {z : ∀ n : ℤ, K.X n → ∀ (p : ℕ) (σ : Fin (p+1) ⥤ J), (D.X (n-p)).obj (σ.obj (Fin.last p))}
    (h : BoundaryLaw K D z) (t : D ⟶ E) :
    BoundaryLaw K E (fun n x p σ => (t.f (n-p)).app _ (z n x p σ)) := by
  have hd (a b : ℤ) (j : J) (y : (D.X a).obj j) :
      (t.f b).app j ((D.d a b).app j y) = (E.d a b).app j ((t.f a).app j y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (t.comm a b).symm j) y
  have hg {a b : ℤ} (w : a = b) {i j : J} (g : i ⟶ j) (y : (D.X a).obj i) :
      (t.f b).app j (((D.X a).map g ≫ (eqToHom (congrArg D.X w)).app j) y) =
        ((E.X a).map g ≫ (eqToHom (congrArg E.X w)).app j) ((t.f a).app i y) := by
    subst b
    exact ConcreteCategory.congr_hom ((t.f a).naturality g) y
  intro n x
  constructor
  · intro σ
    dsimp only
    rw [(h n x).1, hd]
  · intro p σ
    dsimp only
    rw [(h n x).2, map_add, map_zsmul, hd, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only
    rw [map_zsmul, hg (show n-↑p = n+1-↑(p+1 : ℕ) by omega)]
    rfl

private theorem assemble {I : CochainComplex (J ⥤ ModuleCat.{u} S) ℤ}
    (T : BasisTotal I) (ρ : R →+* S)
    (z : ∀ n : ℤ, K.X n → ∀ (p : ℕ) (σ : Fin (p+1) ⥤ J), (I.X (n-p)).obj (σ.obj (Fin.last p)))
    (hd : BoundaryLaw K (((Functor.whiskeringRight J _ _).obj
      (forget₂ (ModuleCat.{u} S) AddCommGrpCat)).mapHomologicalComplex _ |>.obj I) z)
    (ha : ∀ n x y p σ, z n (x + y) p σ = z n x p σ + z n y p σ)
    (hs : ∀ n (b : R) x p σ, z n (b • x) p σ = ρ b • z n x p σ) :
    ∃ c : ((ModuleCat.extendScalars.{u} ρ).mapHomologicalComplex _).obj K ⟶ T.complex,
      ∀ (n : ℤ) x, T.coordinates n ((ModuleCat.extendRestrictScalarsAdj ρ).homEquiv _ _ (c.f n) x) =
        z n x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} ρ
  let t (n : ℤ) : K.X n ⟶ (ModuleCat.restrictScalars ρ).obj (T.complex.X n) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ρ).obj (T.complex.X n))
      ({ toFun := fun x => (T.coordinates n).symm (z n x)
         map_add' := by
          intro x y
          rw [show z n (x + y) = z n x + z n y from funext fun p => funext fun σ => ha _ _ _ _ _,
             map_add]
          rfl
         map_smul' := by
          intro b x
          rw [show z n (b • x) = ρ b • z n x from funext fun p => funext fun σ => hs _ _ _ _ _,
             map_smul]
          rfl } : K.X n →ₗ[R] (ModuleCat.restrictScalars ρ).obj (T.complex.X n))
  have ht (n : ℤ) (x : K.X n) : T.coordinates n (t n x) = z n x :=
    (T.coordinates n).apply_symm_apply _
  have h (n m : ℤ) (h : (ComplexShape.up ℤ).Rel n m) :
      (adj.homEquiv _ _).symm (t n) ≫ T.complex.d n m =
        (ModuleCat.extendScalars ρ).map (K.d n m) ≫ (adj.homEquiv _ _).symm (t m) := by
    obtain rfl : n+1 = m := h
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    ext x
    apply (T.coordinates (n+1)).injective
    change T.coordinates _ (T.complex.d _ _ (t n x)) = T.coordinates _ (t (n+1) (K.d _ _ x))
    rw [ht]
    funext p σ
    cases p with
    | zero => erw [T.differential₀, ht]; exact ((hd n x).1 σ).symm
    | succ p =>
      erw [T.differential, ht]
      refine Eq.trans ?_ ((hd n x).2 p σ).symm
      refine congrArg₂ (· + ·) rfl ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      let F := (Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} S) AddCommGrpCat)
      have he {a b : ℤ} (w : a = b) {i k : J} (g : i ⟶ k) (y : (I.X a).obj i) :
          ((I.X a).map g ≫ (eqToHom (congrArg I.X w)).app k) y =
            ((F.obj (I.X a)).map g ≫ (eqToHom (congrArg (fun l => F.obj (I.X l)) w)).app k) y := by
        subst b
        rfl
      exact congrArg (fun y : (I.X (n+1-↑(p+1 : ℕ))).obj (σ.obj (Fin.last (p+1))) =>
        (-1 : ℤ) ^ j.val • y) (he (show n-↑p = n+1-↑(p+1 : ℕ) by omega) _ _)
  refine ⟨{ f := fun n => (adj.homEquiv _ _).symm (t n), comm' := h }, ?_⟩
  intro n x
  change T.coordinates _ (adj.homEquiv _ _ ((adj.homEquiv _ _).symm (t n)) x) = _
  rw [Equiv.apply_symm_apply, ht]

end ChartBoundary

section EvaluatedRows

open HomologicalComplex

variable {J : Type u} [Category.{u} J] {R S : Type u} [CommRing R] [CommRing S]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {D : CochainComplex (J ⥤ AddCommGrpCat.{u}) ℕ}
    (z : ∀ (p q : ℕ) (σ : Fin (p+1) ⥤ J),
      K.X ((p+q : ℕ) : ℤ) → (D.X q).obj (σ.obj (Fin.last p)))

private def rawRow (n : ℤ) (x : K.X n) (p : ℕ) (σ : Fin (p+1) ⥤ J) :
    ((D.extend upZ).X (n-p)).obj (σ.obj (Fin.last p)) :=
  if h : ∃ q : ℕ, n = ((p+q : ℕ) : ℤ) then
    ((D.extendXIso upZ (i := h.choose) (show (h.choose : ℤ) = n-p from by
      have := h.choose_spec; omega)).inv.app _) (z p h.choose σ ((eqToHom (congrArg K.X h.choose_spec)) x))
  else 0

private theorem rawRow_eq (p q : ℕ) (σ : Fin (p+1) ⥤ J) (x : K.X ((p+q : ℕ) : ℤ)) :
    rawRow z _ x p σ = ((D.extendXIso upZ (i := q)
      (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).inv.app _) (z p q σ x) := by
  have h : ∃ k : ℕ, ((p+q : ℕ) : ℤ) = ((p+k : ℕ) : ℤ) := ⟨q, rfl⟩
  rw [rawRow, dite_eq_left h]
  have aux (k : ℕ) (hk : ((p+q : ℕ) : ℤ) = ((p+k : ℕ) : ℤ))
      (h' : (k : ℤ) = ↑(p+q : ℕ)-(p : ℤ)) :
      ((D.extendXIso upZ (i := k) h').inv.app (σ.obj (Fin.last p)))
          (z p k σ ((eqToHom (congrArg K.X hk)) x)) =
        ((D.extendXIso upZ (i := q) (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).inv.app _)
          (z p q σ x) := by
    obtain rfl : k = q := by omega
    rw [eqToHom_refl]
    rfl
  exact aux _ h.choose_spec _

variable {I : CochainComplex (J ⥤ ModuleCat.{u} S) ℕ}
    (t : D ⟶ (((Functor.whiskeringRight J _ _).obj
      (forget₂ (ModuleCat.{u} S) AddCommGrpCat)).mapHomologicalComplex _).obj I)

private def resolvedRow (n : ℤ) (x : K.X n) (p : ℕ) (σ : Fin (p+1) ⥤ J) :
    ((I.extend upZ).X (n-p)).obj (σ.obj (Fin.last p)) :=
  let e := mapHomologicalComplexExtendIso
    ((Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} S) AddCommGrpCat)) I upZ
  ((extendMap t upZ ≫ e.hom).f (n-p)).app _ (rawRow z n x p σ)

private theorem resolvedRow_eq (p q : ℕ) (σ : Fin (p+1) ⥤ J) (x : K.X ((p+q : ℕ) : ℤ)) :
    let W := σ.obj (Fin.last p)
    ((I.extendXIso upZ (i := q)
      (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).hom.app W) (resolvedRow z t _ x p σ) =
      (t.f q).app W (z p q σ x) := by
  intro W
  have h : (upZ).f q = ↑(p+q : ℕ)-(p : ℤ) := by change (q : ℤ) = _; omega
  let e := mapHomologicalComplexExtendIso
    ((Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} S) AddCommGrpCat)) I upZ
  have eq : (D.extendXIso upZ h).inv ≫ (extendMap t upZ ≫ e.hom).f _ ≫
      ((Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} S) AddCommGrpCat)).map
        (I.extendXIso upZ h).hom = t.f q := by
    rw [comp_f, extendMap_f _ _ h, mapHomologicalComplexExtendIso_hom_f _ _ _ h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  dsimp only [resolvedRow]
  rw [rawRow_eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq W) (z p q σ x)

/-- Pass an additive formula through the chosen resolution. It suffices
to check the boundary identity before resolution and scalar compatibility
after resolution. The extension of scalars adjunction supplies the map. -/
private theorem assemble_rows (ρ : R →+* S) (T : BasisTotal (I.extend upZ))
    (hd : BoundaryLaw K (D.extend upZ) (rawRow z))
    (ha : ∀ p q σ x y, z p q σ (x+y) = z p q σ x + z p q σ y)
    (hs : ∀ p q σ (b : R) x, (t.f q).app _ (z p q σ (b • x)) =
      ρ b • (show (I.X q).obj (σ.obj (Fin.last p)) from (t.f q).app _ (z p q σ x))) :
    ∃ c : ((ModuleCat.extendScalars.{u} ρ).mapHomologicalComplex _).obj K ⟶ T.complex,
      ∀ (p q : ℕ) (σ : Fin (p+1) ⥤ J) (x : K.X ((p+q : ℕ) : ℤ)),
        let W := σ.obj (Fin.last p)
        let y := (ModuleCat.extendRestrictScalarsAdj ρ).homEquiv _ _ (c.f ((p+q : ℕ) : ℤ)) x
        ((I.extendXIso upZ (i := q)
          (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).hom.app W)
          (T.coordinates _ y p σ) = (t.f q).app W (z p q σ x) := by
  let v := resolvedRow z t
  let F := (Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} S) AddCommGrpCat)
  have h := hd.map (extendMap t upZ ≫ (mapHomologicalComplexExtendIso F I upZ).hom)
  have neg {n : ℤ} {p : ℕ} (hn : ¬ (p : ℤ) ≤ n) (W : J) :
      Subsingleton (((I.extend upZ).X (n-p)).obj W) := by
    let e := (evaluation J (ModuleCat.{u} S)).obj W
    exact ModuleCat.isZero_iff_subsingleton.mp
      (e.map_isZero (Roos.isZero_extend_X_neg I _ (by omega)))
  have hadd (n : ℤ) (x y : K.X n) (p : ℕ) (σ : Fin (p+1) ⥤ J) :
      v n (x + y) p σ = v n x p σ + v n y p σ := by
    by_cases hn : (p : ℤ) ≤ n
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = ↑(p+q : ℕ) := ⟨(n-p).toNat, by omega⟩
      let e := (I.extendXIso upZ (i := q)
        (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).app (σ.obj (Fin.last p))
      apply e.toLinearEquiv.injective
      refine (resolvedRow_eq z t p q σ (x+y)).trans ?_
      rw [ha, map_add, map_add]
      exact congrArg₂ (· + ·) (resolvedRow_eq z t p q σ x).symm (resolvedRow_eq z t p q σ y).symm
    · exact (neg hn _).elim _ _
  have hsmul (n : ℤ) (b : R) (x : K.X n) (p : ℕ) (σ : Fin (p+1) ⥤ J) :
      v n (b • x) p σ = ρ b • v n x p σ := by
    by_cases hn : (p : ℤ) ≤ n
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = ↑(p+q : ℕ) := ⟨(n-p).toNat, by omega⟩
      let e := (I.extendXIso upZ (i := q)
        (show (q : ℤ) = ↑(p+q : ℕ)-(p : ℤ) by omega)).app (σ.obj (Fin.last p))
      apply e.toLinearEquiv.injective
      refine (resolvedRow_eq z t p q σ (b • x)).trans ?_
      rw [hs, map_smul]
      exact congrArg (fun a : (I.X q).obj (σ.obj (Fin.last p)) => ρ b • a)
        (resolvedRow_eq z t p q σ x).symm
    · exact (neg hn _).elim _ _
  obtain ⟨c, hc⟩ := assemble T ρ v h hadd hsmul
  refine ⟨c, ?_⟩
  intro p q σ x W y
  dsimp only [y]
  rw [hc]
  exact resolvedRow_eq z t p q σ x

end EvaluatedRows

section BasisScalars
local notation "baseU" => C.affine.isoSpec.inv ≫ C.U.ι

private theorem fibre_scalar (W : Zar) :
    f.appLE C.U W.obj.U W.property ≫ (f ⁻¹ᵁ C.U).ι.app W.obj.U =
    (Scheme.ΓSpecIso Γ(Y, C.U)).inv ≫ (projU).appTop ≫
      (f ⁻¹ᵁ C.U).toScheme.presheaf.map (homOfLE (show ((fibreOpens f C).obj W).unop ≤ ⊤
        from le_top)).op := by
  let i := (f ⁻¹ᵁ C.U).ι
  let V := i ⁻¹ᵁ W.obj.U
  have ht : (⊤ : C.U.toScheme.Opens) ≤ C.U.ι ⁻¹ᵁ C.U := fun x _ => x.property
  have h : (⊤ : (Spec Γ(Y, C.U)).Opens) ≤ (baseU) ⁻¹ᵁ C.U :=
    fun x _ => ht (show C.affine.isoSpec.inv x ∈ (⊤ : C.U.toScheme.Opens) from trivial)
  have he : (baseU).appLE C.U ⊤ h = (Scheme.ΓSpecIso Γ(Y, C.U)).inv := by
    refine (Scheme.Hom.appLE_comp_appLE C.affine.isoSpec.inv C.U.ι C.U ⊤ ⊤ ht
      (fun _ _ => trivial)).symm.trans ?_
    have e : C.U.ι.appLE C.U ⊤ ht = C.U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
    rw [e]
    change C.U.topIso.inv ≫ C.affine.isoSpec.inv.appTop = _
    rw [C.affine.isoSpec_inv_appTop, Iso.inv_hom_id_assoc]
  refine (congrArg (_ ≫ ·) (i.app_eq_appLE (U := W.obj.U))).trans
    ((Scheme.Hom.appLE_comp_appLE i f C.U W.obj.U V W.property le_rfl).trans ?_)
  have H : ∀ (t : (f ⁻¹ᵁ C.U).toScheme ⟶ Y) (e : t = (projU) ≫ (baseU)) (hv : V ≤ t ⁻¹ᵁ C.U),
      t.appLE C.U V hv = (baseU).appLE C.U ⊤ h ≫ (projU).appLE ⊤ V (fun _ _ => trivial) := by
    rintro _ rfl _
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  rw [H _ (fibre_square f C), he]
  rfl

private theorem base_scalar {Z : Scheme.{u}} {R : CommRingCat.{u}} (p : Z ⟶ Spec R) (U : Z.Opens)
    (q : ℕ) (r : R) (x : ((deRhamAlgebras p).exterior.piece q).val.obj (op U)) :
    let M := ((affineOpenModules p).obj ((relativeDeRhamComplex p).X q)).obj (op U)
    r • (show M from x) =
      (show M from ((Scheme.ΓSpecIso R).inv ≫ p.appTop ≫
        Z.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) r • x) := by
  let O := (TopCat.Sheaf.pullback CommRingCat.{u} p.base).obj (Spec R).sheaf
  let η := Scheme.Hom.inverseImageGlobalSections p
  let φ := inverseImageStructureMap p
  let j := (homOfLE (show U ≤ ⊤ from le_top)).op
  have he : η ≫ φ.hom.app (op ⊤) = p.appTop := by
    have h := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv_unit
      (Spec R).sheaf Z.sheaf φ).symm.trans
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
          (Spec R).sheaf Z.sheaf).apply_symm_apply _)
    exact congrArg (fun g => g.hom.app (op ⊤)) h
  have h : (Scheme.ΓSpecIso R).inv ≫ η ≫ O.obj.map (𝟙 (op ⊤)) ≫ O.obj.map j ≫ φ.hom.app (op U) =
      (Scheme.ΓSpecIso R).inv ≫ p.appTop ≫ Z.presheaf.map j := by
    rw [O.obj.map_id, Category.id_comp, φ.hom.naturality, ← Category.assoc η, he]
    rfl
  exact congrArg (fun t : R ⟶ Γ(Z,U) => t r • x) h

private theorem basisResolution_scalar (W : Zar) (q : ℕ) (r : Γ(Y,C.U))
    (y : ((formsOnBasis f C f).X q).obj W) :
    let z := (f.appLE C.U W.obj.U W.property) r
    let t := ((basisResolution_exists f C).exists.choose.f q).app W
    t (z • (show ((deRhamAlgebras f).exterior.piece q).val.obj (op W.obj.U) from y)) =
      r • (show ((resolvedBasis f C).X q).obj W from t y) := by
  intro z t
  let M := ((resolvedBasis f C).X q).obj W
  let a : ((formsOnBasis f C f).X q).obj W ⟶ AddCommGrpCat.of M :=
    AddCommGrpCat.ofHom (t.hom.comp (DistribSMul.toAddMonoidHom
      (((deRhamAlgebras f).exterior.piece q).val.obj (op W.obj.U)) z))
  let b : ((formsOnBasis f C f).X q).obj W ⟶ AddCommGrpCat.of M :=
    AddCommGrpCat.ofHom ((DistribSMul.toAddMonoidHom M r).comp t.hom)
  suffices a = b from ConcreteCategory.congr_hom this y
  apply simpleForm_ext f C W q
  intro u x
  have hu : a (simpleForm f C f W q u x) = t (simpleForm f C f W q (z * u) x) :=
    congrArg t (smul_smul z u ((deRhamAlgebras f).exterior.toPresheafGradedAlgebra.homogeneousProdLeft
      (op W.obj.U) q (fun k => AlgebraicGeometry.SheafOfModules.exactOne _ _ (x k))))
  rw [hu]
  change ((basisResolution_exists f C).exists.choose.f q).app W _ =
    r • (show M from ((basisResolution_exists f C).exists.choose.f q).app W _)
  rw [(basisResolution_exists f C).exists.choose_spec, (basisResolution_exists f C).exists.choose_spec]
  let p := projU
  let U := (f ⁻¹ᵁ C.U).ι ⁻¹ᵁ W.obj.U
  let i := (f ⁻¹ᵁ C.U).ι.app W.obj.U
  let D := deRhamAlgebras p
  let ω := D.exterior.toPresheafGradedAlgebra.homogeneousProdLeft (op U) q
    (fun k => AlgebraicGeometry.SheafOfModules.exactOne D (op U) (i (x k)))
  let ι := (affineResolution_exists p).choose_spec.2.choose
  let m := ((affineOpenModules p).map (ι.f q)).app (op U)
  change m (i (z * u) • ω) = r • m (i u • ω)
  let M₀ := ((affineOpenModules p).obj ((relativeDeRhamComplex p).X q)).obj (op U)
  refine Eq.trans ?_ (map_smul m.hom r (show M₀ from i u • ω))
  apply congrArg (fun w : (D.exterior.piece q).val.obj (op U) => m w)
  have hs := base_scalar p U q r (i u • ω)
  rw [map_mul, mul_smul]
  exact (congrArg (fun a => a • (i u • ω))
    (ConcreteCategory.congr_hom (fibre_scalar f C W) r)).trans hs.symm

private theorem chartForm_add [Smooth g] [Smooth f] (hc : G.IsICrystalline) (p q : ℕ)
    (σ : Fin (p+1) ⥤ Zar) (x y : (chartCochains f N C Z₀).complex.X ((p+q : ℕ) : ℤ)) :
    chartForm f N C hc p q σ (x+y) =
      chartForm f N C hc p q σ x + chartForm f N C hc p q σ y := by
  simp only [chartForm, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem evaluate_scalar [Smooth g] [Smooth f] (hc : G.IsICrystalline)
    (W : Zar) (q : ℕ) (b : C.completedEnvelope 0 N)
    (x : (mixedDiagram_exists N C Z₀ (f := f)).choose.obj (W, SimplexCategory.mk q)) :
    let i := (W, SimplexCategory.mk q)
    let e := (mixedDiagram_exists N C Z₀ (f := f)).choose_spec.choose
    let a := (alexanderForm_exists f N C hc W q).exists.choose
    let t := ((basisResolution_exists f C).exists.choose.f q).app W
    t (a (e i (b • x))) =
      (zeroAugmentation N C b) • (show ((resolvedBasis f C).X q).obj W from t (a (e i x))) := by
  intro i e a t
  have he : e i (algebraMap _ _ b) = baseInclusion N C Z₀ i b :=
    RingHom.congr_fun ((mixedDiagram_exists N C Z₀ (f := f)).choose_spec.choose_spec.1 i) b
  have ha := (alexanderForm_exists f N C hc W q).exists.choose_spec.2.1 b (e i x)
  rw [Algebra.smul_def, map_mul, he]
  exact (congrArg t ha).trans (basisResolution_scalar f C W q _ _)

private theorem chartForm_scalar [Smooth g] [Smooth f] (hc : G.IsICrystalline) (p q : ℕ)
    (σ : Fin (p+1) ⥤ Zar) (b : C.completedEnvelope 0 N)
    (x : (chartCochains f N C Z₀).complex.X ((p+q : ℕ) : ℤ)) :
    let W := σ.obj (Fin.last p)
    let t := ((basisResolution_exists f C).exists.choose.f q).app W
    t (chartForm f N C hc p q σ (b • x)) =
      (zeroAugmentation N C b) •
        (show ((resolvedBasis f C).X q).obj W from t (chartForm f N C hc p q σ x)) := by
  intro W t
  simp only [chartForm, map_sum, map_zsmul, map_smul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [smul_comm (zeroAugmentation N C b)]
  exact congrArg (_ • ·) (evaluate_scalar f N C hc W q b _)
end BasisScalars

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. In the original relative forms the signed
sum over shuffle paths and simplex flags takes the alternating boundary to
the horizontal Čech differential plus the signed exterior differential. -/
private theorem chartForm_boundary [Smooth g] [Smooth f] (hc : G.IsICrystalline) :
    BoundaryLaw (chartCochains f N C Z₀).complex ((formsOnBasis f C f).extend upZ)
      (rawRow (K := (chartCochains f N C Z₀).complex) (D := formsOnBasis f C f)
        (chartForm f N C hc)) := by sorry

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The signed shuffle and subdivision followed
by local evaluation assemble to a cochain map after ordinary extension of scalars. -/
private theorem shuffleEvaluation [Smooth g] [Smooth f] (hc : G.IsICrystalline)
    (T : BasisTotal ((resolvedBasis f C).extend upZ)) :
    ∃ ca, EvaluatesCharts f N C hc T ca := by
  exact assemble_rows (K := (chartCochains f N C Z₀).complex) (I := resolvedBasis f C)
    (D := formsOnBasis f C f) (chartForm f N C hc) (basisResolution_exists f C).exists.choose
    (zeroAugmentation N C) T (chartForm_boundary f N C hc)
    (chartForm_add f N C hc) (chartForm_scalar f N C hc)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The finite PD comparison at order one
identifies the derived base change map induced by chart evaluation as an
isomorphism into the resolved Čech total complex. -/
private theorem orderOneComparison [Smooth g] [Smooth f] [IsProper f] (hc : G.IsICrystalline)
    (T : BasisTotal ((resolvedBasis f C).extend upZ))
    (ca : ((ModuleCat.extendScalars.{u} (zeroAugmentation N C)).mapHomologicalComplex _).obj
      (chartCochains f N C Z₀).complex ⟶ T.complex) (he : EvaluatesCharts f N C hc T ca) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).comparison.app
      (chartCochains f N C Z₀).complex ≫ DerivedCategory.Q.map ca) := by sorry

end Comparison

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Evaluating mixed cochains on the affine
fibre presentations gives the augmentation comparison, uniquely with its
chartwise Čech–Alexander normalization. -/
theorem at_augmentation_iso [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    ∃! Φ, IsAugmentationComparison f N C _hc Φ := by
  let T := (basisTotal_exists ((resolvedBasis f C).extend upZ)).some
  obtain ⟨res, hr, hz, h₀⟩ := resolvedCechDescent f C T
  obtain ⟨ca, he⟩ := shuffleEvaluation f N C _hc T
  let u := (totalDerivedExtensionScalars.{u,u,0} (zeroAugmentation N C)).comparison.app
    (chartCochains f N C Z₀).complex ≫ DerivedCategory.Q.map ca
  have : IsIso u := orderOneComparison f N C _hc T ca he
  let φ := asIso u ≪≫ (asIso (DerivedCategory.Q.map res)).symm
  refine existsUnique_of_exists_of_unique
    ⟨φ, T, res, ca, hr, hz, h₀, he, ?_⟩
    (fun _ _ => comparison_unique f N C _hc)
  change (u ≫ inv (DerivedCategory.Q.map res)) ≫ DerivedCategory.Q.map res = u
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The chart model of de Rham classes is
linear over the affine base. Scalar multiplication is induced by the
pointwise action on the resolved module diagram. The underlying additive
map is restriction of cocycles to the fibre charts. -/
theorem deRhamClasses [Smooth g] [Smooth f] (j : ℤ) :
    let R := Γ(Y, C.U)
    let Z := (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ))
    let Ω := (formsOnBasis f C f).extend upZ
    let H := (DerivedCategory.singleFunctor _ j).obj Z ⟶ DerivedCategory.Q.obj Ω
    let V := (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} R) AddCommGrpCat)
    let inc := DerivedCategory.Q.map (HomologicalComplex.extendMap
      (basisResolution_exists f C).exists.choose upZ)
    ∃ m : Module R H, letI := m
      ∃ e : ((DerivedCategory.singleFunctor _ j).obj (ModuleCat.of R R) ⟶ affineDeRham (projU)) ≃ₗ[R] H,
        e.toAddEquiv = (basisClasses_exists f C j).exists.choose ∧ ∀ (r : R) (x : H),
          let μ := (V.mapHomologicalComplex _).map (r • 𝟙 (resolvedBasis f C))
          (r • x) ≫ inc = x ≫ inc ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap μ upZ) := by
  dsimp only
  let R := Γ(Y, C.U)
  let Z := (Functor.const Zar).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let V := (Functor.whiskeringRight Zar _ _).obj (forget₂ (ModuleCat.{u} R) AddCommGrpCat)
  let B := resolvedBasis f C
  let E := (V.mapHomologicalComplex _).obj B
  let p := projU
  let I := (affineResolution_exists p).choose
  let Gs := affineBaseSections p
  let : Gs.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let L := (Gs.mapHomologicalComplex _).obj (I.extend upZ)
  let M := ModuleCat.of R R
  let α := (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app M
  let β := (DerivedCategory.singleFunctorIsoCompQ _ j).hom.app Z
  let inc := DerivedCategory.Q.map (HomologicalComplex.extendMap
    (basisResolution_exists f C).exists.choose upZ)
  let e := (basisClasses_exists f C j).exists.choose
  let m := e.symm.module R
  refine ⟨m, (e.symm.linearEquiv R).symm, rfl, ?_⟩
  intro r x
  let μ := (V.mapHomologicalComplex _).map (r • 𝟙 B)
  obtain ⟨k, hk⟩ := singleFreeToDerived_surjective j L (e.symm x)
  have hx : e (α ≫ DerivedCategory.Q.map k) = x := (congrArg e hk).trans (e.apply_symm_apply x)
  have hr : e (α ≫ DerivedCategory.Q.map (r • k)) = r • x := by
    have h : α ≫ DerivedCategory.Q.map (r • k) = r • (α ≫ DerivedCategory.Q.map k) :=
      (congrArg (α ≫ ·) (Functor.Linear.map_smul k r)).trans (Linear.comp_smul _ _ _ α r (DerivedCategory.Q.map k))
    exact congrArg e (h.trans (congrArg (r • ·) hk))
  have he := (basisClasses_exists f C j).exists.choose_spec
  obtain ⟨y, hy, hxy⟩ := he k
  obtain ⟨y', hy', hxy'⟩ := he (r • k)
  have hy_eq : y' = y ≫ HomologicalComplex.extendMap μ upZ := by
    apply HomologicalComplex.from_single_hom_ext
    by_cases hn : ∃ n : ℕ, (n : ℤ) = j
    · obtain ⟨n, hn⟩ := hn
      let a := (HomologicalComplex.singleObjXSelf (.up ℤ) j Z).inv
      let b := (E.extendXIso upZ (i := n) hn).hom
      have hcomp : a ≫ (y ≫ HomologicalComplex.extendMap μ upZ).f j ≫ b =
          (a ≫ y.f j ≫ b) ≫ μ.f n := by
        rw [HomologicalComplex.comp_f, HomologicalComplex.extendMap_f μ upZ hn]
        change a ≫ (y.f j ≫ b ≫ μ.f n ≫ (E.extendXIso upZ hn).inv) ≫ b = _
        simp only [b, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hinj {s t : _ ⟶ (E.extend upZ).X j} (h : a ≫ s ≫ b = a ≫ t ≫ b) : s = t :=
        (cancel_mono b).mp ((cancel_epi a).mp h)
      apply hinj
      rw [hcomp]
      apply NatTrans.ext
      funext W
      apply uliftInt_hom_ext
      change (a ≫ y'.f j ≫ b).app W (ULift.up 1) =
        (μ.f n).app W ((a ≫ y.f j ≫ b).app W (ULift.up 1))
      let U := (fibreOpens f C).obj W
      let restr : L.X j ⟶ (B.X n).obj W :=
        Gs.map (I.extendXIso upZ hn).hom ≫
          ((affineOpenModules p).obj (I.X n)).map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      let aR := (HomologicalComplex.singleObjXSelf (.up ℤ) j M).inv
      let z := (aR ≫ k.f j) (1 : R)
      have hscaled : (aR ≫ (r • k).f j) (1 : R) = r • z := by
        have h : aR ≫ (r • k).f j = r • (aR ≫ k.f j) :=
          (congrArg (aR ≫ ·) (HomologicalComplex.smul_f_apply r k j)).trans
            (Linear.comp_smul _ _ _ aR r (k.f j))
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)
      have hμ (v : (B.X n).obj W) : (μ.f n).app W v = r • v := rfl
      calc
        _ = restr ((aR ≫ (r • k).f j) (1 : R)) := hy' n hn W
        _ = restr (r • z) := congrArg restr.hom hscaled
        _ = r • restr z := restr.hom.map_smul r z
        _ = (μ.f n).app W (restr z) := (hμ _).symm
        _ = _ := congrArg (fun v : (B.X n).obj W => (μ.f n).app W v) (hy n hn W).symm
    · exact (E.isZero_extend_X upZ j (fun n h => hn ⟨n, h⟩)).eq_of_tgt _ _
  change (r • x) ≫ inc = x ≫ inc ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap μ upZ)
  rw [← hr, ← hx]
  calc
    _ = β ≫ DerivedCategory.Q.map y' := hxy'
    _ = (β ≫ DerivedCategory.Q.map y) ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap μ upZ) := by
      rw [hy_eq, Functor.map_comp, Category.assoc]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (· ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap μ upZ)) hxy.symm

end Masullo.ADIV.RelativeDiagonal
