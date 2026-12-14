module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
ADII v1, Theorem 10.5.1 (proof), p. 37, lines 2926–2936.
Complete, Theorem I.3.1.3.1 (proof), p. 76, lines 5626–5636.

If an algebra map is bijective modulo a scalar, its extension along any
scalar map killing that scalar is bijective. We allow an intermediate
localization of the ground ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open scoped TensorProduct

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (T : Type) [CommRing T] [Algebra R T]

private theorem tensor_kill (c : R) (hc : algebraMap R T c = 0) (a : A)
    (ha : a ∈ Ideal.span {algebraMap R A c}) : (1 : T) ⊗ₜ[R] a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [← Algebra.smul_def, TensorProduct.tmul_smul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply R T (T ⊗[R] A), hc, map_zero, zero_mul]

private theorem tensor_criterion (c : R) (hc : algebraMap R T c = 0)
    (f : A →ₐ[R] B)
    (h : Ideal.span {algebraMap R A c} ≤ (Ideal.span {f (algebraMap R A c)}).comap f)
    (hf : Function.Bijective (Ideal.quotientMapₐ _ f h)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id T T) f :
      T ⊗[R] A →ₐ[T] T ⊗[R] B) := by
  let I := Ideal.span {algebraMap R A c}
  let J := Ideal.span {f (algebraMap R A c)}
  let q : (A ⧸ I) ≃ₐ[R] (B ⧸ J) := AlgEquiv.ofBijective _ hf
  let u : (A ⧸ I) →ₐ[R] T ⊗[R] A :=
    Ideal.Quotient.liftₐ I Algebra.TensorProduct.includeRight (tensor_kill T c hc)
  let g : B →ₐ[R] T ⊗[R] A := (u.comp q.symm.toAlgHom).comp (Ideal.Quotient.mkₐ R J)
  let G := AlgHom.liftEquiv R T B _ g
  let F : T ⊗[R] A →ₐ[T] T ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id T T) f
  have hg (a : A) : g (f a) = 1 ⊗ₜ[R] a := by
    change u (q.symm (q (Ideal.Quotient.mk I a))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hG (t : T) (b : B) : G (t ⊗ₜ[R] b) = t • g b := rfl
  have hF (t : T) (a : A) : F (t ⊗ₜ[R] a) = t ⊗ₜ[R] f a := rfl
  have hl : Function.LeftInverse G F := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul t a => rw [hF, hG, hg, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨hl.injective, ?_⟩
  change Function.Surjective F
  rintro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add F _ _⟩
  | tmul t b =>
    obtain ⟨y, hy⟩ := q.surjective (Ideal.Quotient.mk J b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (f a) = Ideal.Quotient.mk J b at hy
    have hz := Ideal.Quotient.eq.mp hy
    rw [show J = Ideal.span {algebraMap R B c} by rw [show J = Ideal.span {f (algebraMap R A c)} from rfl, f.commutes]] at hz
    have ht := tensor_kill T c hc _ hz
    rw [TensorProduct.tmul_sub, sub_eq_zero] at ht
    refine ⟨t ⊗ₜ[R] a, ?_⟩
    rw [hF]
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using congrArg (t • ·) ht

variable (V : Type) [CommRing V] [Algebra R V] [Algebra V T] [IsScalarTower R V T]

private theorem tower_bijective (f : A →ₐ[R] B)
    (hf : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id T T) f :
      T ⊗[R] A →ₐ[T] T ⊗[R] B)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id T T)
      (Algebra.TensorProduct.map (AlgHom.id V V) f : V ⊗[R] A →ₐ[V] V ⊗[R] B) :
        T ⊗[V] (V ⊗[R] A) →ₐ[T] T ⊗[V] (V ⊗[R] B)) := by
  let e := Algebra.TensorProduct.cancelBaseChange R V T T
  let F : T ⊗[R] A →ₐ[T] T ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id T T) f
  let G : V ⊗[R] A →ₐ[V] V ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id V V) f
  let H : T ⊗[V] (V ⊗[R] A) →ₐ[T] T ⊗[V] (V ⊗[R] B) :=
    Algebra.TensorProduct.map (AlgHom.id T T) G
  have he : (e B) ∘ H = F ∘ (e A) := by
    funext x
    simp only [Function.comp_apply]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul t x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hx, hy]
      | tmul v a =>
        change (e B) (t ⊗ₜ[V] (v ⊗ₜ[R] f a)) = F (e A (t ⊗ₜ[V] (v ⊗ₜ[R] a)))
        simp only [e, Algebra.TensorProduct.cancelBaseChange_tmul]
        rfl
  change Function.Bijective H
  have hfun : ⇑H = (e B).symm ∘ F ∘ (e A) := by
    rw [← he, ← Function.comp_assoc]
    funext x
    exact ((e B).symm_apply_apply (H x)).symm
  rw [hfun]
  exact (e B).symm.bijective.comp (hf.comp (e A).bijective)

/-- Base change through `V` followed by `T` preserves a map known to be
bijective modulo `c`, provided `c` vanishes in `T`. -/
theorem tensor_bijective (c : R) (hc : algebraMap R T c = 0)
    (f : A →ₐ[R] B)
    (h : Ideal.span {algebraMap R A c} ≤ (Ideal.span {f (algebraMap R A c)}).comap f)
    (hf : Function.Bijective (Ideal.quotientMapₐ _ f h)) :
    Function.Bijective (LinearMap.baseChange T
      (Algebra.TensorProduct.map (AlgHom.id V V) f : V ⊗[R] A →ₐ[V] V ⊗[R] B).toLinearMap) :=
  tower_bijective T V f (tensor_criterion T c hc f h hf)

end Masullo.ADII.Hab.PowerDescent
