module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Module.Projective

/-! Complete I.3.5.7. The additive part of arithmetic patching persists
after tensoring, and lifts to families of maps out of a projective module. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct

variable {R B I : Type} [CommRing R] [AddCommGroup B] [Module R B]
    {C L : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (k : ∀ i, B →ₗ[R] C i) (j : ∀ i, L i →ₗ[R] C i)

/-- The additive exactness needed on the overlap of an arithmetic square. -/
@[expose] def Approximation : Prop :=
  ∀ z : ∀ i, C i, ∃ x : B, ∀ i, ∃ y : L i, j i y = z i - k i x

theorem Approximation.tensor [Finite I] (h : Approximation k j)
    (M : Type) [AddCommGroup M] [Module R M] :
    Approximation (fun i => (k i).rTensor M) (fun i => (j i).rTensor M) := by
  classical
  let := Fintype.ofFinite I
  intro z
  obtain ⟨t,rfl⟩ := (TensorProduct.piLeft R M C).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul c m =>
    obtain ⟨x,hx⟩ := h c
    refine ⟨x ⊗ₜ[R] m, fun i => ?_⟩
    obtain ⟨y,hy⟩ := hx i
    refine ⟨y ⊗ₜ[R] m,?_⟩
    rw [LinearMap.rTensor_tmul,hy,TensorProduct.sub_tmul,LinearMap.rTensor_tmul]
    rfl
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    refine ⟨x+y, fun i => ?_⟩
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy i
    refine ⟨u+v,?_⟩
    rw [map_add,hu,hv,map_add,Pi.add_apply,map_add,sub_add_sub_comm]

theorem Approximation.projective (h : Approximation k j)
    {N : Type} [AddCommGroup N] [Module R N] [Module.Projective R N]
    (z : ∀ i, N →ₗ[R] C i) :
    ∃ x : N →ₗ[R] B, ∀ i, ∃ y : N →ₗ[R] L i,
      ∀ v, j i (y v) = z i v - k i (x v) := by
  let P := (∀ i, L i)
  let f : (B × P) →ₗ[R] (∀ i, C i) :=
    LinearMap.pi fun i => (k i).comp (LinearMap.fst R B P) +
      (j i).comp ((LinearMap.proj i).comp (LinearMap.snd R B P))
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := h v
    choose y hy using hx
    exact ⟨(x,y),funext fun i => (add_comm _ _).trans (eq_sub_iff_add_eq.mp (hy i))⟩
  obtain ⟨g,hg⟩ := Module.projective_lifting_property f (LinearMap.pi z) hf
  refine ⟨(LinearMap.fst R B P).comp g, fun i =>
    ⟨(LinearMap.proj i).comp ((LinearMap.snd R B P).comp g), fun v => ?_⟩⟩
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (congrFun (DFunLike.congr_fun hg v) i))

end Masullo.ADII.Scholze.Patching
