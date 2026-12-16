module

public import Mathlib.RingTheory.Noetherian.Defs
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Nakayama

/-! Complete I.3.5.7. Lift the special fibre comparison of two
projective modules over a complete chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct

variable {A : Type} [CommRing A] (I : Ideal A)
local notation "π" => Ideal.Quotient.mk I
local notation "J(" M ")" => I • (⊤ : Submodule A M)

private theorem gen_onto (M : ModuleCat.{0} A) :
    Function.Surjective (gen π M) := by
  intro x
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  obtain ⟨y,hy⟩ := Submodule.mkQ_surjective J(M) (e x)
  exact ⟨y,e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I y).trans hy)⟩

private theorem lift_map {M N : ModuleCat.{0} A} [Module.Projective A M]
    (e : (extendScalars π).obj M ≅ (extendScalars π).obj N) :
    ∃ f : M ⟶ N, (extendScalars π).map f = e.hom := by
  let η := (extendRestrictScalarsAdj π).unit
  let u : M ⟶ (restrictScalars π).obj ((extendScalars π).obj N) := η.app M ≫ (restrictScalars π).map e.hom
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (η.app N).hom u.hom (gen_onto I N)
  exact ⟨ModuleCat.ofHom f,ExtendScalars.hom_ext fun x => DFunLike.congr_fun hf x⟩

private theorem onto_of_lift {M N : ModuleCat.{0} A} [Module.Finite A N]
    (hI : I ≤ Ring.jacobson A) (f : M ⟶ N) (hf : IsIso ((extendScalars π).map f)) :
    Function.Surjective f := by
  apply LinearMap.surjective_of_surjective_comp_mkQ f.hom I hI
  intro z
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective J(N) z
  obtain ⟨x,hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hf).2 (gen π N w)
  obtain ⟨v,rfl⟩ := gen_onto I M x
  refine ⟨v,?_⟩
  have he : gen π N (f v) = gen π N w := hx
  have ht := congrArg (TensorProduct.quotTensorEquivQuotSMul N I) he
  change TensorProduct.quotTensorEquivQuotSMul N I (1 ⊗ₜ[A] f v) =
    TensorProduct.quotTensorEquivQuotSMul N I (1 ⊗ₜ[A] w) at ht
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul] at ht
  exact ht

/-- A specified isomorphism modulo a Jacobson ideal has an invertible
lift between the finite projective modules themselves. -/
theorem lift_special_iso [IsNoetherianRing A]
    {M N : ModuleCat.{0} A} [Module.Finite A M] [Module.Finite A N]
    [Module.Projective A M] [Module.Projective A N] (hI : I ≤ Ring.jacobson A)
    (e : (extendScalars π).obj M ≅ (extendScalars π).obj N) :
    ∃ f : M ≅ N, (extendScalars π).map f.hom = e.hom := by
  obtain ⟨f,hf⟩ := lift_map I e
  obtain ⟨g,hg⟩ := lift_map I e.symm
  have h := onto_of_lift I hI f (by rw [hf]; infer_instance)
  have k := onto_of_lift I hI g (by rw [hg]; infer_instance)
  have hfg := OrzechProperty.injective_of_surjective_endomorphism (f ≫ g).hom (k.comp h)
  have hi : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr
    ⟨fun _ _ he => hfg (congrArg g he),h⟩
  exact ⟨asIso f,hf⟩

end Masullo.ADII.Scholze.TaylorCrystal
