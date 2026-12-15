module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Coefficients
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-! Complete, Part I, Chapter 3.

ADII v1, Proposition 10.1.1, p. 33. Normalization and completeness
after restriction along the Taylor homomorphism. -/

noncomputable section
namespace Masullo.ADII.Hab.Taylor

open CategoryTheory Limits SimplexCategory AlgebraicTopology DoldKan Opposite
  _root_.Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "res" => ModuleCat.restrictScalars taylor

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Normalization

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)
local notation "U₀" => Comparison.underlying

-- The projector onto normalized terms as in §7. We also need the homotopy
-- from that projector to the identity on the entire alternating complex.
variable {C : Type*} [Category* C] [Preadditive C]

private def projector (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_d (X : CosimplicialObject C) (n : ℕ) :
    projector X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm
private theorem projector_kills (X : CosimplicialObject C) {n : ℕ} (i : Fin (n+1)) :
    projector X (n+1) ≫ X.σ i = 0 :=
  (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem projector_fixed (X : CosimplicialObject C) {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (hvan : DegeneraciesVanish (X := X.op) (n := n) a.op) :
    a ≫ projector X n = a := by
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hvan
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

private theorem differential_val (n : ℕ) (x : normalizedTerm D n) :
    (differential D n x).val = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x.val := by
  simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

private theorem normalize_d (n : ℕ) :
    (normalize D).d n (n + 1) =
      ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1))
        (differential D n) :=
  CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm D j))
    (fun j => ModuleCat.ofHom (differential D j)) n

private theorem mem_normalized_succ (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (m : ℕ) (x : D.obj ⦋m+1⦌) :
    x ∈ normalizedTerm D (m+1) ↔ ∀ i : Fin (m+1), D.map (σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private theorem alt_d (n : ℕ) :
    ((Alt).obj (D ⋙ U₀)).d n (n+1) =
      AlternatingCofaceMapComplex.objD (D ⋙ U₀) n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (D ⋙ U₀)) n

private theorem differential_alt (n : ℕ) (x : normalizedTerm D n) :
    (differential D n x).val = AlternatingCofaceMapComplex.objD (D ⋙ U₀) n x.val := by
  rw [differential_val]
  have hsum (X : CosimplicialObject (ModuleCat.{0} Sh)) (z : X.obj ⦋n⦌) :
      AlternatingCofaceMapComplex.objD X n z =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • X.δ i z := by
    change (AlternatingCofaceMapComplex.objD X n).hom z = _
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
  exact (hsum (D ⋙ U₀) x.val).symm

private def inclAlt : normalize D ⟶ (Alt).obj (D ⋙ U₀) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (normalizedTerm D n).subtype) (fun n => by
    rw [normalize_d, alt_d]
    exact ModuleCat.hom_ext (LinearMap.ext (differential_alt D n)))

private theorem project_mem (n : ℕ) (x : D.obj ⦋n⦌) :
    projector (D ⋙ U₀) n x ∈ normalizedTerm D n := by
  cases n with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule Sh (D.obj ⦋0⦌)))
  | succ n =>
    apply (mem_normalized_succ D n _).mpr
    intro i
    exact ConcreteCategory.congr_hom (projector_kills (D ⋙ U₀) i) x

private def projectAlt : (Alt).obj (D ⋙ U₀) ⟶ normalize D :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((projector (D ⋙ U₀) n).hom.codRestrict (normalizedTerm D n) (project_mem D n)))
    (fun n => by
      rw [normalize_d, alt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom (projector_d (D ⋙ U₀) n).symm x).trans
        (differential_alt D n ⟨_, project_mem D n x⟩).symm)

private theorem incl_project : inclAlt D ≫ projectAlt D = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let X : CosimplicialObject (ModuleCat.{0} Sh) := D ⋙ U₀
  let a : (normalize D).X n ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (normalizedTerm D n).subtype
  have hvan : DoldKan.DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (DoldKan.degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (DoldKan.degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        exact (mem_normalized_succ D n y.val).mp y.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  exact ConcreteCategory.congr_hom (projector_fixed X a hvan) x

private def unopIso (X : CosimplicialObject (ModuleCat.{0} Sh)) :
    (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

private def equivalence : HomotopyEquiv (normalize D) ((Alt).obj (D ⋙ U₀)) where
  hom := inclAlt D
  inv := projectAlt D
  homotopyHomInvId := Homotopy.ofEq (incl_project D)
  homotopyInvHomId := by
    let X := D ⋙ U₀
    let E := unopIso X
    let H := (((homotopyPInftyToId X.op).unop).compLeft E.hom).compRight E.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · apply HomologicalComplex.Hom.ext
      funext i
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    · apply HomologicalComplex.Hom.ext
      funext i
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

end Normalization

section Restriction

open HomologicalComplex DerivedCompleteRecurrence

private def alternateIso (X : CosimplicialObject (ModuleCat.{0} Sh)) :
    ((res).mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex _).obj X) ≅
      (alternatingCofaceMapComplex _).obj (X ⋙ res) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change ((alternatingCofaceMapComplex _).obj (X ⋙ res)).d i (i+1) =
      (res).map (((alternatingCofaceMapComplex _).obj X).d i (i+1))
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

/-- The alternating complex of the restricted coefficients represents the
restricted normalized cochains, via the dual Dold–Kan homotopy. -/
public theorem normalize_iso (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    Nonempty (DerivedCategory.Q.obj (((alternatingCofaceMapComplex _).obj
      (D ⋙ restricted)).extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj ((((res).mapHomologicalComplex (.up ℕ)).obj
        (normalize D)).extend ComplexShape.embeddingUpNat)) := by
  let E := (res).mapHomotopyEquiv (equivalence D)
  let f := E.hom ≫ (alternateIso (D ⋙ Comparison.underlying)).hom
  have hq : QuasiIso f := by
    have := E.quasiIso_hom
    dsimp only [f]
    infer_instance
  have := (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr hq
  exact ⟨(asIso (DerivedCategory.Q.map (extendMap f ComplexShape.embeddingUpNat))).symm⟩

private theorem homology_criterion {A : Type} [CommRing A] (C : CochainComplex (ModuleCat.{0} A) ℤ)
    (z : A) : IsDerivedCompleteAt (DerivedCategory.Q.obj C) z ↔
      ∀ i, IsDerivedCompleteAt (C.homology i) z := by
  rw [isDerivedCompleteAt_iff_isIso, DerivedCategory.isIso_iff]
  exact forall_congr' fun i => (isIso_homology_map_oneSubSmulShift_iff A _ z i).trans
    (isDerivedCompleteAt_iff_of_iso ((DerivedCategory.homologyFunctorFactors _ i).app C) z)

private theorem restrict_module (M : ModuleCat.{0} Sh) (r : Habiro)
    (hm : IsDerivedCompleteAt M (taylor r)) : IsDerivedCompleteAt ((res).obj M) r := by
  rw [isDerivedCompleteAt_iff_isIso, isIso_oneSubSmulShift_moduleCat_iff] at hm ⊢
  exact hm

/-- Restriction along Taylor preserves completeness at h. -/
public theorem restrict_complete (C : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hc : IsDerivedCompleteAt (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat))
      (algebraMap S Sh h)) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj
      ((((res).mapHomologicalComplex (.up ℕ)).obj C).extend ComplexShape.embeddingUpNat))
      (algebraMap S Habiro h) := by
  let D := C.extend ComplexShape.embeddingUpNat
  let e := mapHomologicalComplexExtendIso (res) C ComplexShape.embeddingUpNat
  refine (isDerivedCompleteAt_iff_of_iso (DerivedCategory.Q.mapIso e) _).mpr ?_
  rw [homology_criterion]
  intro i
  have hi := (homology_criterion D _).mp hc i
  have E : (((res).mapHomologicalComplex (.up ℤ)).obj D).homology i ≅
      (res).obj (D.homology i) := (D.sc i).mapHomologyIso (res)
  apply (isDerivedCompleteAt_iff_of_iso E _).mpr
  apply restrict_module
  rw [taylor_algebraMap]
  exact hi

end Restriction
end Masullo.ADII.Hab.Taylor
