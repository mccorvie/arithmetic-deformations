module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Composition

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 28, 32, and Complete I.3.5.6.1, pp. 110, 115.
The open composition identity forces preservation of the unit and tensor maps. -/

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

namespace CanonicalFrameChange

open QObj

variable {d' d'' : ℕ} {F : ZFrame d R} {G : ZFrame d' R} {H : ZFrame d'' R}

open Functor.LaxMonoidal

section Tensor

private def pair (X Y : QObj F) (v : X.M) (w : Y.M) : (X ⊗ Y).M :=
  v ⊗ₜ[Ah(R)] w

private def unitVec (F : ZFrame d R) : (𝟙_ (QObj F)).M := (1 : Ah(R))

private theorem tensor_hom_ext {X Y Z : QObj F} {f g : X ⊗ Y ⟶ Z}
    (he : ∀ v w, f.f (pair X Y v w) = g.f (pair X Y v w)) : f = g :=
  hom_ext (TensorProduct.ext' he)

/-- Scalar extension distributes over the tensor product in the direction
used by `PrecTensor`, with the bundled modules visible. -/
private def combine (m : ℕ) (X Y : QObj F) :
    (precTensor R m X.M ⊗[Bm(R, m)] precTensor R m Y.M) →ₗ[Bm(R, m)]
      precTensor R m (X ⊗ Y).M :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).symm.toLinearMap

private theorem combine_precOf (m : ℕ) (X Y : QObj F) (v : X.M) (w : Y.M) :
    combine m X Y (precOf m v ⊗ₜ[Bm(R, m)] precOf m w) =
      precOf (M := (X ⊗ Y).M) m (pair X Y v w) := by
  symm
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R, m) X.M Y.M).eq_symm_apply.mpr
    rfl

/-- Extend tensor compatibility in both arguments before composing two
changes of frame. The intermediate vectors can have denominators. -/
private theorem precIso_tensor_all (P : CanonicalFrameChange F G) (m : ℕ) (X Y : QObj F)
    (x : precTensor R m (P.equiv.functor.obj X).M)
    (y : precTensor R m (P.equiv.functor.obj Y).M) :
    letI := P.braided
    P.precIso m (X ⊗ Y) (precTensorMap m (μ P.equiv.functor X Y).f
        (combine m (P.equiv.functor.obj X) (P.equiv.functor.obj Y) (x ⊗ₜ[Bm(R, m)] y))) =
      combine m X Y (P.precIso m X x ⊗ₜ[Bm(R, m)] P.precIso m Y y) := by
  let := P.braided
  have e :
      (P.precIso m (X ⊗ Y)).toLinearMap ∘ₗ
          (precTensorMap m (μ P.equiv.functor X Y).f ∘ₗ
            combine m (P.equiv.functor.obj X) (P.equiv.functor.obj Y)) =
        combine m X Y ∘ₗ TensorProduct.map (P.precIso m X).toLinearMap
          (P.precIso m Y).toLinearMap := by
    apply TensorProduct.curry_injective
    refine precTensor_linear_ext fun v => precTensor_linear_ext fun w => ?_
    rw [TensorProduct.curry_apply, TensorProduct.curry_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, combine_precOf,
      precTensorMap_precOf]
    exact (P.prec_monoidal m).2 X Y v w
  exact LinearMap.congr_fun e (x ⊗ₜ[Bm(R, m)] y)

private theorem precIso_tensor (P : CanonicalFrameChange F G) (m : ℕ) (X Y : QObj F)
    (x : (P.equiv.functor.obj X).M) (y : (P.equiv.functor.obj Y).M) :
    letI := P.braided
    P.precIso m (X ⊗ Y) (precOf m ((μ P.equiv.functor X Y).f
        (pair (P.equiv.functor.obj X) (P.equiv.functor.obj Y) x y))) =
      combine m X Y (P.precIso m X (precOf m x) ⊗ₜ[Bm(R, m)] P.precIso m Y (precOf m y)) :=
  (P.prec_monoidal m).2 X Y x y

private theorem precIso_unit (P : CanonicalFrameChange F G) (m : ℕ) :
    letI := P.braided
    P.precIso m (𝟙_ (QObj F)) (precOf m ((ε P.equiv.functor).f (unitVec G))) =
      precOf m (unitVec F) :=
  (P.prec_monoidal m).1

private theorem unit_hom_ext {Y : QObj F} {f g : 𝟙_ (QObj F) ⟶ Y}
    (he : f.f (unitVec F) = g.f (unitVec F)) : f = g := by
  apply hom_ext
  apply LinearMap.ext
  intro a
  let b : Ah(R) := a
  have ha : a = b • unitVec F := (mul_one b).symm
  rw [ha, map_smul, map_smul, he]

end Tensor

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Compatibility of the open composition on
generators implies integral monoidality of the comparison. -/
theorem comp_isMonoidal (c : P.equiv.functor ⋙ Q.equiv.functor ≅ T.equiv.functor)
    (hc : ∀ (m : ℕ) (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
      T.precIso m X (precOf m ((c.hom.app X).f v)) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) :
    letI := P.braided
    letI := Q.braided
    letI := T.braided
    NatTrans.IsMonoidal c.hom := by
  let := P.braided
  let := Q.braided
  let := T.braided
  constructor
  · apply unit_hom_ext
    refine (T.equiv.functor.obj (𝟙_ (QObj F))).precOf_ext fun m => ?_
    apply (T.precIso m (𝟙_ (QObj F))).injective
    rw [comp_ε, comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply, hc,
      precIso_map_precOf, precIso_unit, precTensorMap_precOf, precIso_unit, precIso_unit]
  · intro X Y
    apply tensor_hom_ext
    intro v w
    refine (T.equiv.functor.obj (X ⊗ Y)).precOf_ext fun m => ?_
    apply (T.precIso m (X ⊗ Y)).injective
    rw [comp_μ, comp_f, comp_f, comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hc, precIso_map_precOf]
    erw [precIso_tensor Q m _ _ v w]
    rw [precIso_tensor_all]
    rw [← hc, ← hc]
    exact (precIso_tensor T m X Y ((c.hom.app X).f v) ((c.hom.app Y).f w)).symm

end CanonicalFrameChange

end Masullo.ADII.Scholze
