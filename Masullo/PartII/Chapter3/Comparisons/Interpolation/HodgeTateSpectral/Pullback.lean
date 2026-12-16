module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Forms
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.FormsBase
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import StacksFrontier.RingTheory.DeRham.Basic

/-!
# Differential forms on the pullback of the affine charts

Compare exterior powers over the ring pushout with the actual relative
de Rham sheaf. We use the prescription for restriction of scalars in
ADIV §3 (`baseModulePresheaf` and the proof of `chart_scalar`), here
with an arbitrary affine target.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open scoped AlgebraicGeometry TensorProduct
universe u

section Pushout
variable {k C R : Type u} [CommRing k] [CommRing C] [CommRing R]
    [Algebra k C] [Algebra k R] {S T : CommRingCat.{u}}

private theorem left_change (e : CommRingCat.of C ≅ S)
    (M : Type u) [AddCommGroup M] [Module k M] :
    letI := e.hom.hom.toAlgebra
    letI := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
    ∃ E : (C ⊗[k] M) ≃ₗ[C] (S ⊗[k] M), ∀ x, E (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : C ≃ₐ[k] S := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv (fun _ => rfl)
  let b := TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl k M)
  have hb (c : C) (x : C ⊗[k] M) : b (c • x) = c • b x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul t x =>
      dsimp only [b]
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_mul a c t)
  refine ⟨{ b.toAddEquiv with map_smul' := hb }, fun x => ?_⟩
  change b (1 ⊗ₜ[k] x) = _
  dsimp only [b]
  rw [TensorProduct.congr_tmul]
  exact congrArg (fun z : S => z ⊗ₜ[k] x) (map_one a)

private theorem pushout_forms (e : CommRingCat.of C ≅ S) (η : CommRingCat.of R ⟶ T)
    (g : S ⟶ T)
    (h : IsPushout (CommRingCat.ofHom (algebraMap k R))
      (CommRingCat.ofHom (algebraMap k C) ≫ e.hom) η g) (j : ℕ) :
    letI := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
    ∃ E : (C ⊗[k] (⋀[R]^j (KaehlerDifferential k R))) ≃ₗ[C]
      (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)),
    ∀ (t : R) (v : Fin j → R),
      E (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) =
        η t • exteriorPower.ιMulti T j (fun i => CommRingCat.KaehlerDifferential.d (η (v i))) := by
  let := (e.hom ≫ g).hom.toAlgebra
  let := Module.compHom (⋀[T]^j ↥(CommRingCat.KaehlerDifferential g)) (e.hom ≫ g).hom
  let := e.hom.hom.toAlgebra
  let := (CommRingCat.ofHom (algebraMap k C) ≫ e.hom).hom.toAlgebra
  let := g.hom.toAlgebra
  let := η.hom.toAlgebra
  let := ((CommRingCat.ofHom (algebraMap k C) ≫ e.hom) ≫ g).hom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w.symm) x
  have : Algebra.IsPushout k S R T := CommRingCat.isPushout_iff_isPushout.mp h.flip
  let ψ := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k S R T)
  have hh := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := k) (A' := S) (B := R) (B' := T) ψ
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map k S R T))
  obtain ⟨a, ha⟩ := left_change (k := k) e (⋀[R]^j (KaehlerDifferential k R))
  have : IsScalarTower C T (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower C S (⋀[T]^j (KaehlerDifferential S T)) :=
    IsScalarTower.of_algebraMap_smul fun c x =>
      (IsScalarTower.algebraMap_smul T (algebraMap C S c) x).symm
  refine ⟨a ≪≫ₗ (hh.1 j).equiv.restrictScalars C, fun t v => ?_⟩
  change (hh.1 j).equiv
      (a (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) =
    algebraMap R T t • exteriorPower.ιMulti T j
      (fun i => KaehlerDifferential.D S T (algebraMap R T (v i)))
  rw [ha, IsBaseChange.equiv_tmul, one_smul]
  dsimp only [LinearMap.restrictScalars_apply, ψ]
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D, IsScalarTower.algebraMap_smul]

end Pushout

open Opposite

section Presheaf
variable {C : Type u} [CommRing C] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of C))

/-- Sections on each open, with scalars from the affine target of `g`. -/
@[expose] public def sectionsPresheaf :
    _root_.SheafOfModules.{u} (formBaseRing g) ⥤ Y.Opensᵒᵖ ⥤ ModuleCat.{u} C :=
  let S := Spec (CommRingCat.of C)
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app S.sheaf
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  let φ := ((B.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp (Scheme.ΓSpecIso _).inv.hom
  SheafOfModules.forget _ ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ)

private theorem scalar_sections (U : Y.Opens) (j : ℕ) (r : C)
    (x : ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op U)) :
    r • x = ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ U (fun _ _ => trivial)) r •
      (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x) := by
  let S := Spec (CommRingCat.of C)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj S.sheaf
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let q := (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  let t := (adj.unit.app S.sheaf).hom.app (op ⊤)
  let a := (inverseImageStructureMap g).hom
  have h : t ≫ a.app (op ⊤) = g.appTop :=
    congrArg (fun g => g.hom.app (op ⊤))
      ((adj.homEquiv_unit S.sheaf Y.sheaf (inverseImageStructureMap g)).symm.trans
        ((adj.homEquiv S.sheaf Y.sheaf).apply_symm_apply ⟨g.c⟩))
  have h' : q ≫ t ≫ B.presheaf.map (𝟙 (op ⊤)) ≫ B.presheaf.map i ≫ a.app (op U) =
      q ≫ g.appTop ≫ Y.presheaf.map i := by
    erw [B.presheaf.map_id, Category.id_comp, ← h, Category.assoc]
    exact congrArg (fun k => q ≫ t ≫ k) (a.naturality i)
  exact congrArg (fun b : Γ(Y,U) => b •
    (show Γ(Scheme.Hom.relativeDifferentialForms g (j : ℤ), U) from x))
    (ConcreteCategory.congr_hom h' r)

private def openSymbol {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ)
    (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op U) :=
  (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).inv
    (t • exteriorPower.ιMulti Γ(Y,U) j (fun i => CommRingCat.KaehlerDifferential.d (v i)))

private theorem sections_equiv {U : Y.Opens} (hU : IsAffineOpen U) (j : ℕ) :
    let φ := g.appLE ⊤ U (fun _ _ => trivial)
    letI := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
      ((Scheme.ΓSpecIso _).inv ≫ φ).hom
    ∃ E : (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ)) ≃ₗ[C]
      ((sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)).obj (op U),
    ∀ (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)), E (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun i => CommRingCat.KaehlerDifferential.d (v i))) = openSymbol g hU j t v := by
  intro φ
  let := Module.compHom (⋀[Γ(Y,U)]^j ↥(CommRingCat.KaehlerDifferential φ))
    ((Scheme.ΓSpecIso _).inv ≫ φ).hom
  let e := (formsSectionsIso g hU (isAffineOpen_top _) (fun _ _ => trivial) j).symm.toLinearEquiv
  refine ⟨{ e.toAddEquiv with map_smul' := ?_ }, fun _ _ => rfl⟩
  intro c x
  exact (map_smul e (((Scheme.ΓSpecIso _).inv ≫ φ) c) x).trans
    (scalar_sections g U j c (e x)).symm

private theorem section_restriction {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (j : ℕ) (t : Γ(Y,U)) (v : Fin j → Γ(Y,U)) :
    let F := (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)
    let m := Y.presheaf.map (homOfLE h).op
    F.map (homOfLE h).op (openSymbol g hU j t v) =
      openSymbol g hV j (m t) (fun i => m (v i)) := by
  intro F m
  unfold openSymbol
  refine (formsSectionsIso_inv_restrict (f := g) hU hV
    (isAffineOpen_top _) (fun _ _ => trivial) (fun _ _ => trivial) h j
    (t • exteriorPower.ιMulti Γ(Y,U) j
      (fun a => CommRingCat.KaehlerDifferential.d (v a)))).trans ?_
  unfold formsRestriction
  erw [formsMap_smul, formsMap_ιMulti_d]

end Presheaf

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (p : Nat.Primes)
open PrimeComparison
local notation "k₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "b₀" => Spec.map (CommRingCat.ofHom (completedResidue G p))
local notation "q" => pullback.fst f b₀
local notation "g" => pullback.snd f b₀
/-- The inverse image of a chart open by the first projection. -/
@[expose] public def pulledOpen (U : DiagonalChart f) : (pullback f b₀).Opens := q ⁻¹ᵁ U.U

local notation "W" U:arg => pulledOpen f p U
local notation "η" U:arg => Scheme.Hom.appLE q (DiagonalChart.U U) (W U) le_rfl
local notation "φ" U:arg => Scheme.Hom.appLE g ⊤ (W U) (fun _ _ => trivial)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Opens on the pullback
scheme obtained from the charts, indexed contravariantly by inclusion. -/
@[expose] public def pullbackOpens : DiagonalChart f ⥤ (pullback f b₀).Opensᵒᵖ where
  obj U := op (W U)
  map i := ((TopologicalSpace.Opens.map (q).base).map
    (homOfLE (show DiagonalChart.Refines _ _ from leOfHom i).subset)).op

/-- Each chart pulls back to an affine open of the algebraic model. -/
public theorem pullback_affine (U : DiagonalChart f) : IsAffineOpen (W U) := by
  exact IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback f b₀)
    (isAffineOpen_top _) U.affine (fun _ _ => trivial) (isAffineOpen_top _)
    (fun _ _ => trivial) (by simp [pulledOpen])

private theorem chart_pushout (U : DiagonalChart f) :
    IsPushout (CommRingCat.ofHom (algebraMap k₀ (chartRing f U)))
      (CommRingCat.ofHom (completedResidue G p) ≫ (Scheme.ΓSpecIso _).inv) (η U) (φ U) := by
  have h : W U = (W U) ⊓ g ⁻¹ᵁ ⊤ := by simp
  refine (isPushout_appLE_of_isPullback (IsPullback.of_hasPullback f b₀)
    (isAffineOpen_top _) U.affine (fun _ _ => trivial) (isAffineOpen_top _)
    (fun _ _ => trivial) h).of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
  · erw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]
    rfl
  · erw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, Scheme.ΓSpecIso_inv_naturality]
    erw [Scheme.Hom.appLE_eq_app]
  · erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
  · erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]

/-- The underlying presheaf of base modules of a single de Rham term. -/
@[expose] public def formPresheaf (j : ℕ) : (pullback f b₀).Opensᵒᵖ ⥤ ModuleCat.{u} C :=
  (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)

local notation "S" j:arg => formPresheaf f p j

private def pulledSymbol (U : DiagonalChart f) (j : ℕ)
    (t : chartRing f U) (v : Fin j → chartRing f U) : (S j).obj (op (W U)) :=
  openSymbol g (pullback_affine f p U) j ((η U) t) (fun i => (η U) (v i))

private theorem chart_iso (U : DiagonalChart f) (j : ℕ) :
    letI := (completedResidue G p).toAlgebra
    ∃ E : (algebraicForms f p j).obj U ≅ (S j).obj (op (W U)),
    ∀ (t : chartRing f U) (v : Fin j → chartRing f U),
      E.hom ((1 : C) ⊗ₜ[k₀] (t • exteriorPower.ιMulti (chartRing f U) j
        (fun i => KaehlerDifferential.D k₀ (chartRing f U) (v i)))) = pulledSymbol f p U j t v := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨e, he⟩ := @pushout_forms k₀ C (chartRing f U) _ _ _
    (completedResidue G p).toAlgebra (openScalars f U.U).toAlgebra _ _
    (Scheme.ΓSpecIso _).symm (η U) (φ U) (chart_pushout f p U) j
  obtain ⟨d, hd⟩ := sections_equiv g (pullback_affine f p U) j
  let := Module.compHom (⋀[Γ(pullback f b₀, W U)]^j ↥(CommRingCat.KaehlerDifferential (φ U)))
    ((Scheme.ΓSpecIso _).inv ≫ (φ U)).hom
  refine ⟨(e ≪≫ₗ d).toModuleIso, fun t v => ?_⟩
  exact (congrArg d (he t v)).trans (hd ((η U) t) (fun a => (η U) (v a)))

private theorem symbol_restrict {U V : DiagonalChart f} (i : U ⟶ V) (j : ℕ)
    (t : chartRing f U) (v : Fin j → chartRing f U) :
    (S j).map ((pullbackOpens f p).map i) (pulledSymbol f p U j t v) =
      pulledSymbol f p V j (chartMap f i t) (fun a => chartMap f i (v a)) := by
  let h : W V ≤ W U := leOfHom ((pullbackOpens f p).map i).unop
  let m := (pullback f b₀).presheaf.map (homOfLE h).op
  have e : (η U) ≫ m =
      X.presheaf.map (homOfLE (show U.Refines V from leOfHom i).subset).op ≫ (η V) := by
    dsimp only [m]
    erw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have eq (x : chartRing f U) : m ((η U) x) = (η V) (chartMap f i x) :=
    ConcreteCategory.congr_hom e x
  have a := section_restriction g (pullback_affine f p U) (pullback_affine f p V)
    h j ((η U) t) (fun a => (η U) (v a))
  refine a.trans ?_
  exact congrArg₂ (openSymbol g (pullback_affine f p V) j) (eq t) (funext fun a => eq (v a))

open HodgeTateCup in
/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Before completion the diagram of
affine forms is naturally the sections of the actual de Rham term on the pullback
of each chart. In particular the comparison respects all changes of generators. -/
public theorem algebraicForms_sections (j : ℕ) :
    Nonempty (algebraicForms f p j ≅ pullbackOpens f p ⋙ S j) := by
  let := (completedResidue G p).toAlgebra
  choose e he using fun U => chart_iso f p U j
  refine ⟨NatIso.ofComponents e ?_⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply baseChange_ext (k := k₀) («S» := C) (R := chartRing f U) j
  intro t v
  let x := t • exteriorPower.ιMulti (chartRing f U) j
    (fun a => KaehlerDifferential.D k₀ (chartRing f U) (v a))
  change (e V).hom (((pullForms (chartMap f i) j).baseChange C) (1 ⊗ₜ[k₀] x)) =
    (S j).map ((pullbackOpens f p).map i) ((e U).hom (1 ⊗ₜ[k₀] x))
  dsimp only [x]
  erw [LinearMap.baseChange_tmul, pullForms_smul, pullForms_apply, he V, he U]
  exact (symbol_restrict f p i j t v).symm

end Masullo.ADIV.Interpolation.HodgeTateSpectral
