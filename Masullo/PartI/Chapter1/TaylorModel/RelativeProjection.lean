module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! The dual Dold–Kan projector, with target the joint kernels used in the
relative complex. This supplies a natural arrow *to* normalized cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits AlgebraicTopology DoldKan Opposite
open scoped Simplicial

variable {B : Type} [CommRing B]
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)

section
variable (X : CosimplicialObject (ModuleCat.{0} B))

private def projector (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    projector X n x ∈ term X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term X n _).mpr
    intro i
    have e : projector X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom e x

private theorem projector_comm (n : ℕ) :
    projector X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) := by
  have h := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop h.symm

private def toNormalized : (Alt).obj X ⟶ normalized X :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((projector X n).hom.codRestrict _ (projector_mem X n))) fun n => by
      have hd : ((Alt).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
        CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
      rw [hd, normalized_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (ConcreteCategory.congr_hom (projector_comm X n).symm x))

private theorem projector_fixed (n : ℕ) (x : term X n) : projector X n x.val = x.val := by
  let a : ModuleCat.of B (term X n) ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (term X n).subtype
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
  have ha : a ≫ projector X n = a := congrArg Quiver.Hom.unop he
  exact ConcreteCategory.congr_hom ha x

end

/-- The alternating complex projects naturally onto the joint kernels of
the codegeneracies, with the alternating coface differential. -/
def projection (B : Type) [CommRing B] :
    alternatingCofaceMapComplex (ModuleCat.{0} B) ⟶ normalization B where
  app X := toNormalized X
  naturality X Y f := by
    ext n : 1
    have e : projector X n ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ projector Y n :=
      congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom e.symm x).trans
      (normalization_map_val f n ((toNormalized X).f n x)).symm

/-- The projection is the identity on normalized cochains. -/
theorem inclusion_projection (B : Type) [CommRing B] :
    inclusion B ≫ projection B = 𝟙 (normalization B) := by
  apply NatTrans.ext
  funext X
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (congrArg (projector X n) (inclusion_val X n x)).trans (projector_fixed X n x)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The reverse comparison
from alternating to normalized cochains is a quasi-isomorphism. -/
theorem projection_quasiIso (X : CosimplicialObject (ModuleCat.{0} B)) :
    QuasiIso ((projection B).app X) := by
  have := inclusion_quasiIso X
  rw [← quasiIso_iff_comp_left ((inclusion B).app X), ← NatTrans.comp_app,
    inclusion_projection, NatTrans.id_app]
  infer_instance

end Masullo.ADII.Scholze.RelativeTotal

namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits AlgebraicTopology DoldKan Opposite
open scoped Simplicial

section HigherCofaces
variable {B : Type} [CommRing B] (X : CosimplicialObject (ModuleCat.{0} B))

/-- In degree zero the normalization projector is the identity. -/
theorem projection_zero_val (x : X.obj ⦋0⦌) :
    (((projection B).app X).f 0 x).val = x := by rfl

/-- A coefficient map vanishing on the positive-index cofaces factors
through the specific Dold–Kan projector used by the relative model. -/
theorem projection_factor {N : ModuleCat.{0} B} {n : ℕ} (f : X.obj ⦋n+1⦌ ⟶ N)
    (hf : ∀ i : Fin (n+1), X.δ i.succ ≫ f = 0) (x : X.obj ⦋n+1⦌) :
    f (((projection B).app X).f (n+1) x).val = f x := by
  have hv : HigherFacesVanish (X := X.op) (n := n) (n+1) f.op :=
    fun i _ => (congrArg Quiver.Hom.op (hf i)).trans (op_zero _ _)
  have hp : f.op ≫ (PInfty (X := X.op)).f (n+1) = f.op := by
    rw [PInfty_f]
    exact hv.comp_P_eq_self
  have he : projector X (n+1) ≫ f = f := congrArg Quiver.Hom.unop hp
  exact ConcreteCategory.congr_hom he x

end HigherCofaces
end Masullo.ADII.Scholze.RelativeTotal
