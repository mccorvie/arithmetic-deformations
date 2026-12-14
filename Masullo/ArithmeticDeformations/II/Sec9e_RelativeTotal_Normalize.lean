module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! Normalized totalization in Complete (I.3.5.4.2), p. 106.
We use the joint kernels as in ADII v1 §7.1, p. 13. The dual Dold–Kan
projector identifies these with a summand of the alternating complex.
Working with modules lets us normalize scalar multiplications as well. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits SimplexCategory AlgebraicTopology DoldKan Opposite
open scoped Simplicial

variable {A : Type} [CommRing A]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)

/-- Paper: ADII v1 §7.1, p. 13. The joint kernel in a cosimplicial module. -/
@[expose] def term (X : CosimplicialObject (ModuleCat.{0} A)) :
    (n : ℕ) → Submodule A (X.obj ⦋n⦌)
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+1), LinearMap.ker (X.σ i).hom

theorem mem_term (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ) (x : X.obj ⦋n+1⦌) :
    x ∈ term X (n+1) ↔ ∀ i : Fin (n+1), X.σ i x = 0 := by
  simp only [term, Submodule.mem_iInf, LinearMap.mem_ker]

section
variable (X : CosimplicialObject (ModuleCat.{0} A))

private def project (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem project_d (n : ℕ) :
    project X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ project X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem project_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    project X n x ∈ term X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term X n _).mpr
    intro i
    have e : project X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem project_fixed (n : ℕ) (x : term X n) :
    project X n x.val = x.val := by
  let a : ModuleCat.of A (term X n) ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (term X n).subtype
  have hv : DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_term X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have ee : a ≫ project X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ee x

private theorem d_mem (n : ℕ) (x : term X n) :
    AlternatingCofaceMapComplex.objD X n x.val ∈ term X (n+1) := by
  have e : AlternatingCofaceMapComplex.objD X n (project X n x.val) =
      project X (n+1) (AlternatingCofaceMapComplex.objD X n x.val) :=
    ConcreteCategory.congr_hom (project_d X n) x.val
  rw [project_fixed] at e
  rw [e]
  exact project_mem X _ _

end

/-- The alternating coface differential restricted to the joint kernels. -/
@[expose] def step (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ) :
    term X n →ₗ[A] term X (n+1) :=
  ((AlternatingCofaceMapComplex.objD X n).hom.comp (term X n).subtype).codRestrict
    _ (by exact d_mem X n)

/-- Paper: ADII v1 §7.1, p. 13. The first coface occurs with positive sign. -/
theorem step_val (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ) (x : term X n) :
    (step X n x).val = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • X.δ i x.val := by
  change (AlternatingCofaceMapComplex.objD X n).hom x.val = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

section
variable (X : CosimplicialObject (ModuleCat.{0} A))

private theorem alt_d (n : ℕ) :
    ((Alt).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n

private theorem step_sq (n : ℕ) :
    (step X (n+1)).comp (step X n) = 0 := by
  have he := ((Alt).obj X).d_comp_d n (n+1) (n+2)
  rw [alt_d, alt_d] at he
  exact LinearMap.ext fun x => Subtype.ext (ConcreteCategory.congr_hom he x.val)

end

/-- Paper: Complete (I.3.5.4.2), p. 106. Normalized cochain complex. -/
@[expose] def normalized (X : CosimplicialObject (ModuleCat.{0} A)) :
    CochainComplex (ModuleCat.{0} A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A (term X n))
    (fun n => ModuleCat.ofHom (step X n))
    (fun n => by exact congrArg ModuleCat.ofHom (step_sq X n))

theorem normalized_d (X : CosimplicialObject (ModuleCat.{0} A)) (n : ℕ) :
    (normalized X).d n (n+1) = ModuleCat.ofHom
      (X := (normalized X).X n) (Y := (normalized X).X (n+1)) (step X n) :=
  CochainComplex.of_d _ (fun j => ModuleCat.ofHom (step X j)) n

section
variable {X Y : CosimplicialObject (ModuleCat.{0} A)} (f : X ⟶ Y)

private theorem map_mem (n : ℕ) (x : term X n) :
    f.app ⦋n⦌ x.val ∈ term Y n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term Y n _).mpr
    intro i
    have e : Y.σ i (f.app ⦋n+1⦌ x.val) = f.app ⦋n⦌ (X.σ i x.val) :=
      ConcreteCategory.congr_hom (f.naturality (σ i)).symm x.val
    rw [e, (mem_term X n x.val).mp x.property i, map_zero]

private def onTerms (n : ℕ) : term X n →ₗ[A] term Y n :=
  ((f.app ⦋n⦌).hom.comp (term X n).subtype).codRestrict _ (map_mem f n)

/-- Restrict a cosimplicial map to the joint kernels. -/
def onCochains : normalized X ⟶ normalized Y :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (onTerms f n)) fun n => by
    rw [normalized_d, normalized_d]
    have h := ((Alt).map f).comm n (n+1)
    rw [alt_d, alt_d] at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom h.symm x.val)

end

/-- Paper: Complete (I.3.5.4.2), p. 106. The functor acts by restriction
of the given maps in every degree. -/
@[expose] def normalization (A : Type) [CommRing A] :
    CosimplicialObject (ModuleCat.{0} A) ⥤ CochainComplex (ModuleCat.{0} A) ℕ where
  obj := normalized
  map := onCochains
  map_id X := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)
  map_comp f g := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)

theorem normalization_map_val {X Y : CosimplicialObject (ModuleCat.{0} A)}
    (f : X ⟶ Y) (n : ℕ) (x : term X n) :
    (((normalization A).map f).f n x).val = f.app ⦋n⦌ x.val := by rfl

instance normalization_additive : (normalization A).Additive where
  map_add := by
    intro X Y f g
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl)

section
variable (X : CosimplicialObject (ModuleCat.{0} A))

/-- Natural inclusion of normalized terms into the alternating complex. -/
def inclusion (A : Type) [CommRing A] :
    normalization A ⟶ alternatingCofaceMapComplex (ModuleCat.{0} A) where
  app X := CochainComplex.ofHom (fun n => ModuleCat.ofHom (term X n).subtype) fun n => by
    erw [normalized_d, alt_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  naturality X Y f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem inclusion_val (n : ℕ) (x : term X n) : ((inclusion A).app X).f n x = x.val := by rfl

private def retraction : (Alt).obj X ⟶ normalized X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((project X n).hom.codRestrict _ (project_mem X n))) fun n => by
      rw [alt_d, normalized_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (ConcreteCategory.congr_hom (project_d X n).symm x))

private def unopIso : (Alt).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

/-- The alternating and normalized complexes compute the same totalization,
by the dual Dold–Kan homotopy. -/
def normalizationEquiv : HomotopyEquiv (normalized X) ((Alt).obj X) where
  hom := (inclusion A).app X
  inv := retraction X
  homotopyHomInvId := Homotopy.ofEq (by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed X n x)))
  homotopyInvHomId := by
    let e := unopIso X
    let H := (((homotopyPInftyToId X.op).unop).compLeft e.hom).compRight e.inv
    refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem inclusion_quasiIso : QuasiIso ((inclusion A).app X) :=
  (normalizationEquiv X).quasiIso_hom

end

end Masullo.ADII.Scholze.RelativeTotal
