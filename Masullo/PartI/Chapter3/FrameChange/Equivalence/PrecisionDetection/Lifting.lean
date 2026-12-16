module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 31–32, and Complete I.3.5.6.1, pp. 114–115.
Integral representatives at each order determine a unique integral vector when
their open images agree after passage to the common larger localization. -/

public section
noncomputable section

namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))

variable {R : Type} [CommRing R] {d : ℕ}

local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

section Transition

variable {A B C D M N : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private def along (p : B →ₐ[A] C) (f : B ⊗[A] M →ₗ[B] B ⊗[A] N) :
    C ⊗[A] M →ₗ[C] C ⊗[A] N :=
  LinearMap.liftBaseChange C
    (p.toLinearMap.rTensor N ∘ₗ f.restrictScalars A ∘ₗ TensorProduct.mk A B M 1)

private theorem along_gen (p : B →ₐ[A] C) (f : B ⊗[A] M →ₗ[B] B ⊗[A] N) (v : M) :
    along p f (1 ⊗ₜ[A] v) = p.toLinearMap.rTensor N (f (1 ⊗ₜ[A] v)) :=
  LinearMap.liftBaseChange_one_tmul C _ v

private theorem rTensor_scalar (p : B →ₐ[A] C) (b : B) (v : B ⊗[A] N) :
    p.toLinearMap.rTensor N (b • v) = p b • p.toLinearMap.rTensor N v := by
  induction v using TensorProduct.inductionOn with
  | tmul c n =>
    rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
    exact congrArg (fun x : C => x ⊗ₜ[A] n) (map_mul p b c)
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private theorem along_apply (p : B →ₐ[A] C) (f : B ⊗[A] M →ₗ[B] B ⊗[A] N) (x : B ⊗[A] M) :
    along p f (p.toLinearMap.rTensor M x) = p.toLinearMap.rTensor N (f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul f, rTensor_scalar, rTensor_scalar,
      map_smul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, along_gen]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem along_ext {f g : C ⊗[A] M →ₗ[C] C ⊗[A] N}
    (he : ∀ v, f (1 ⊗ₜ[A] v) = g (1 ⊗ₜ[A] v)) : f = g :=
  (LinearMap.liftBaseChangeEquiv C).symm.injective (LinearMap.ext he)

private theorem along_injective (p : B →ₐ[A] C) (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N) :
    Function.Injective (along p e.toLinearMap) := by
  have h : along p e.symm.toLinearMap ∘ₗ along p e.toLinearMap = LinearMap.id := by
    apply along_ext
    intro v
    rw [LinearMap.comp_apply, along_gen, along_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
  exact LinearMap.injective_of_comp_eq_id _ _ h

private theorem transition_iff (p : B →ₐ[A] C) (q : D →ₐ[A] C)
    (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N) (f : D ⊗[A] M ≃ₗ[D] D ⊗[A] N)
    (he : ∀ v, p.toLinearMap.rTensor N (e (1 ⊗ₜ[A] v)) =
      q.toLinearMap.rTensor N (f (1 ⊗ₜ[A] v))) (x : B ⊗[A] M) (y : D ⊗[A] M) :
    p.toLinearMap.rTensor N (e x) = q.toLinearMap.rTensor N (f y) ↔
      p.toLinearMap.rTensor M x = q.toLinearMap.rTensor M y := by
  have h : along p e.toLinearMap = along q f.toLinearMap :=
    along_ext fun v => (along_gen _ _ _).trans ((he v).trans (along_gen _ _ _).symm)
  rw [← (along_injective p e).eq_iff, along_apply, h, along_apply]
  rfl

/-- Paper: Complete I.3.5.6.1, p. 115. Comparison after scalar
extension preserves and reflects transition compatibility on all vectors
if it is compatible on the original generators. -/
theorem localized_transition_iff (p : B →ₐ[A] C) (q : D →ₐ[A] C)
    (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N) (f : D ⊗[A] M ≃ₗ[D] D ⊗[A] N)
    (he : ∀ v, p.toLinearMap.rTensor N (e (1 ⊗ₜ[A] v)) =
      q.toLinearMap.rTensor N (f (1 ⊗ₜ[A] v))) (x : B ⊗[A] M) (y : D ⊗[A] M) :
    p.toLinearMap.rTensor N (e x) = q.toLinearMap.rTensor N (f y) ↔
      p.toLinearMap.rTensor M x = q.toLinearMap.rTensor M y :=
  transition_iff p q e f he x y

end Transition

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The logarithmic comparison preserves
and reflects transition compatibility for arbitrary localized vectors. -/
theorem CanonicalFrameChange.precIso_transition_iff {d' : ℕ} {F : ZFrame d R} {G : ZFrame d' R}
    (P : CanonicalFrameChange F G) (m : ℕ) (X : QObj F)
    (x : QObj.precTensor R (m + 1) (P.equiv.functor.obj X).M)
    (y : QObj.precTensor R m (P.equiv.functor.obj X).M) :
    LinearMap.rTensor X.M (precNext R m).toLinearMap (P.precIso (m + 1) X x) =
        LinearMap.rTensor X.M (precWiden R m).toLinearMap (P.precIso m X y) ↔
      LinearMap.rTensor (P.equiv.functor.obj X).M (precNext R m).toLinearMap x =
        LinearMap.rTensor (P.equiv.functor.obj X).M (precWiden R m).toLinearMap y :=
  transition_iff (M := (P.equiv.functor.obj X).M) (N := X.M) (precNext R m) (precWiden R m)
    (P.precIso (m + 1) X) (P.precIso m X) (P.isLog.2.2.2 m X) x y

namespace QObj

variable {F : ZFrame d R}

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Completeness for the ideal generated by
the image of `h` in the completed constant lift. -/
theorem isAdicComplete_base (R : Type) [CommRing R] : IsAdicComplete (hIdeal(Ah(R))) Ah(R) := by
  have e : (hIdeal(S ⊗[ℤ] R)).map (algebraMap (S ⊗[ℤ] R) Ah(R)) = hIdeal(Ah(R)) := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  rw [← e, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. If the open vectors are compatible and
individually admit integral representatives, one unique integral vector
represents all of them. No coherence of the integral choices is required. -/
theorem existsUnique_precOf (X : QObj F) (x : ∀ m, precTensor R m X.M)
    (hx : ∀ m, LinearMap.rTensor X.M (precNext R m).toLinearMap
          (x (m + 1) : Bm(R, m + 1) ⊗[Ah(R)] X.M) =
        (LinearMap.rTensor X.M (precWiden R m).toLinearMap
          (x m : Bm(R, m) ⊗[Ah(R)] X.M) : Bt(R, m) ⊗[Ah(R)] X.M))
    (hint : ∀ m, ∃ v : X.M, precOf m v = x m) :
    ∃! v : X.M, ∀ m, precOf m v = x m := by
  choose u hu using hint
  have := X.finite
  have := isAdicComplete_base R
  have hc : AdicCompletion.IsAdicCauchy (hIdeal(Ah(R))) X.M u := by
    apply (AdicCompletion.isAdicCauchy_iff _ _ _).mpr
    intro m
    rw [SModEq.sub_mem, ← X.localized_tmul_eq_iff m _ (Nat.factorial_ne_zero (m + 1 + 1))]
    have h := hx m
    rw [← hu, ← hu, precOf, precOf, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, map_one] at h
    exact h.symm
  obtain ⟨v, hv⟩ := (IsPrecomplete.of_finite (hIdeal(Ah(R))) X.M).prec (f := u) hc
  have e (m) : precOf m v = x m :=
    ((X.precOf_eq_iff m _ _).mpr (SModEq.sub_mem.mp (hv m))).symm.trans (hu m)
  exact ⟨v, e, fun w hw => X.precOf_ext fun m => (hw m).trans (e m).symm⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Compatible open linear maps lift
uniquely if the image of each generator admits an integral representative
at each order. The integral representatives can be chosen independently. -/
theorem existsUnique_precTensorMap (X : QObj F) {M : ModuleCat.{0} Ah(R)}
    (g : ∀ m, precTensor R m M →ₗ[Bm(R, m)] precTensor R m X.M)
    (hg : ∀ (m : ℕ) (v : M),
      LinearMap.rTensor X.M (precNext R m).toLinearMap (g (m + 1) (precOf (m + 1) v)) =
        LinearMap.rTensor X.M (precWiden R m).toLinearMap (g m (precOf m v)))
    (hint : ∀ (m : ℕ) (v : M), ∃ w : X.M, precOf m w = g m (precOf m v)) :
    ∃! u : M →ₗ[Ah(R)] X.M, ∀ m, precTensorMap m u = g m := by
  choose f hf using fun v : M =>
    (X.existsUnique_precOf (fun m => g m (precOf m v))
      (fun m => hg m v) (fun m => hint m v)).exists
  let u : M →ₗ[Ah(R)] X.M :=
    { toFun := f
      map_add' := fun v w => X.precOf_ext fun m => by
        rw [hf, precOf_add, precOf_add, hf, hf, map_add]
      map_smul' := fun a v => X.precOf_ext fun m => by
        rw [hf, RingHom.id_apply, precOf_smul, precOf_smul, hf, map_smul] }
  have he (m) : precTensorMap m u = g m := by
    apply precTensor_linear_ext
    intro v
    rw [precTensorMap_precOf]
    exact hf v m
  exact ⟨u, he, fun u' hu' => X.precTensorMap_ext fun m => (hu' m).trans (he m).symm⟩

end QObj

end Masullo.ADII.Scholze
