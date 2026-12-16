module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Scalars
public import Mathlib.RingTheory.Derivation.Basic
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

/-! Complete I.3.5.7. An infinitesimal operator with values in a
specialized module induces an operator on the entire specialization. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem gen_scalar (f : A →+* B) (M : ModuleCat.{0} A) (a : A) (x : M) :
    gen f M (a • x) = f a • gen f M x :=
  ((extendRestrictScalarsAdj f).unit.app M).hom.map_smul _ _

private theorem extend_derivative (a : A →+* C) (M : ModuleCat.{0} A)
    (δ : Derivation ℤ C C) (d : M →+ (extendScalars a).obj M)
    (hd : ∀ b x, d (b • x) = δ (a b) • gen a M x + a b • d x) :
    ∃ T : (extendScalars a).obj M →+ (extendScalars a).obj M,
      (∀ x, T (gen a M x) = d x) ∧
      (∀ c x, T (c • x) = δ c • x + c • T x) := by
  let := a.toAlgebra
  let e := tensorIso a rfl M
  let u : M →+ (extendScalars a).obj M := ((extendRestrictScalarsAdj a).unit.app M).hom.toAddMonoidHom
  let b : C →+ M →+ (extendScalars a).obj M :=
    AddMonoidHom.mk' (fun c => δ c • u + c • d) (fun c z => by
      rw [map_add,add_smul,add_smul]
      abel)
  have hb (c : C) (x : M) : b c x = δ c • gen a M x + c • d x := rfl
  have h (r : A) (c : C) (x : M) : b (r • c) x = b c (r • x) := by
    rw [hb,hb,hd,gen_scalar,Algebra.smul_def]
    change δ (a r * c) • _ + (a r * c) • _ = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_smul,mul_smul,mul_smul,mul_smul,
      smul_add,smul_comm (δ c),smul_comm c (a r)]
    abel
  let t := TensorProduct.liftAddHom b h
  let T := t.comp e.inv.hom.toAddMonoidHom
  have he (c : C) (x : M) :
      T (c • gen a M x) = δ c • gen a M x + c • d x := by
    have hx : c • gen a M x = e.hom (c ⊗ₜ[A] x) := by
      rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,tensorIso_gen]
    rw [hx]
    change t (e.inv (e.hom _)) = _
    rw [← ModuleCat.comp_apply,Iso.hom_inv_id,ModuleCat.id_apply]
    exact (TensorProduct.liftAddHom_tmul ..).trans (hb _ _)
  refine ⟨T,fun x => by simpa only [one_smul,Derivation.map_one_eq_zero,zero_smul,zero_add] using he 1 x,
    fun c => ?_⟩
  apply gen_induct a M
  · intro x y hx hy
    rw [smul_add,map_add,hx,hy,map_add,smul_add,smul_add,add_add_add_comm]
  · intro z x
    rw [← mul_smul,he,he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      add_smul,mul_smul,mul_smul,mul_smul,smul_add,smul_comm z (δ c)]
    abel

@[expose] def moved (a : A →+* B) (f : B →+* C) {r : A →+* C} (ha : f.comp a = r)
    (M : ModuleCat.{0} A) :
    (extendScalars a).obj M →+ (extendScalars r).obj M :=
  (push f ha M).hom.toAddMonoidHom

theorem moved_gen (a : A →+* B) (f : B →+* C) {r : A →+* C} (ha : f.comp a = r)
    (M : ModuleCat.{0} A) (v : M) :
    moved a f ha M (gen a M v) = gen r M v := push_gen _ _ _ _

theorem moved_scalar (a : A →+* B) (f : B →+* C) {r : A →+* C} (ha : f.comp a = r)
    (M : ModuleCat.{0} A) (b : B) (x : (extendScalars a).obj M) :
    moved a f ha M (b • x) = f b • moved a f ha M x :=
  (push f ha M).hom.map_smul b x

theorem moved_derivative (a : A →+* B) (f : B →+* C) {r : A →+* C} (ha : f.comp a = r)
    (M : ModuleCat.{0} A) (δ : Derivation ℤ C C)
    (L : (extendScalars a).obj M →+ (extendScalars r).obj M)
    (hl : ∀ b x, L (b • x) = δ (f b) • moved a f ha M x + f b • L x) :
    ∃ T : (extendScalars r).obj M →+ (extendScalars r).obj M,
      ∀ x, T (moved a f ha M x) = L x := by
  let u : M →+ (extendScalars a).obj M :=
    ((extendRestrictScalarsAdj a).unit.app M).hom.toAddMonoidHom
  have h (b : A) (x : M) :
      L (gen a M (b • x)) = δ (r b) • gen r M x + r b • L (gen a M x) := by
    rw [gen_scalar,hl,moved_gen,← RingHom.comp_apply,ha]
  obtain ⟨T,hT,hD⟩ := extend_derivative r M δ (L.comp u) h
  refine ⟨T,fun x => gen_induct a M (fun x => T (moved a f ha M x) = L x) ?_ ?_ x⟩
  · intro z y hz hy
    rw [map_add,map_add,hz,hy,map_add]
  · intro z v
    rw [moved_scalar,hD,hl,moved_gen,hT]
    rfl

end Masullo.ADII.Scholze.TaylorCrystal
