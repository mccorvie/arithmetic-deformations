module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Horizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting
import Mathlib.RingTheory.Nakayama

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 31–32, and Complete I.3.5.6.1, pp. 114–115.
A finite-order integrality criterion for the existence and uniqueness of the
natural composition isomorphism. -/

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

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. If the specified open comparison
carries integral generators to integral vectors at each order, it comes
from a unique linear map on complete modules. -/
theorem existsUnique_comp_linear (X : QObj F)
    (hint : ∀ (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
      ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) :
    ∃! u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M,
      ∀ m v, T.precIso m X (precOf m (u v)) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
  let g (m : ℕ) := (((Q.precIso m (P.equiv.functor.obj X)).trans (P.precIso m X)).trans
    (T.precIso m X).symm).toLinearMap
  have he (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
      T.precIso m X (g m (precOf m v)) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) :=
    (T.precIso m X).apply_symm_apply _
  obtain ⟨u, hu, -⟩ := (T.equiv.functor.obj X).existsUnique_precTensorMap
    (M := (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) g (fun m v => by
      apply (T.precIso_transition_iff m X _ _).mp
      rw [he, he]
      apply (P.precIso_transition_iff m X _ _).mpr
      exact Q.isLog.2.2.2 m (P.equiv.functor.obj X) v) (fun m v => by
      obtain ⟨w, hw⟩ := hint m v
      exact ⟨w, (T.precIso m X).injective (hw.trans (he m v).symm)⟩)
  have h (m v) : T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
    rw [← precTensorMap_precOf, hu, he]
  exact ⟨u, h, fun u' hu' => comp_unique P Q T X u' hu' u h⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. An integral linear comparison inducing
the open composition is invertible. Joint detection proves injectivity, and
the identified special fibres give surjectivity by Nakayama. -/
theorem comp_bijective (X : QObj F)
    (u : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M →ₗ[Ah(R)] (T.equiv.functor.obj X).M)
    (hu : ∀ m v, T.precIso m X (precOf m (u v)) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) :
    Function.Bijective u := by
  constructor
  · intro v w hvw
    refine (Q.equiv.functor.obj (P.equiv.functor.obj X)).precOf_ext fun m => ?_
    apply (Q.precIso m (P.equiv.functor.obj X)).injective
    apply (P.precIso m X).injective
    rw [← hu, ← hu, hvw]
  · have := (T.equiv.functor.obj X).finite
    have := isAdicComplete_base R
    apply LinearMap.surjective_of_surjective_comp_mkQ u (hIdeal(Ah(R)))
      (IsAdicComplete.le_jacobson _)
    intro z
    obtain ⟨w, rfl⟩ := (Submodule.mkQ_surjective _ z)
    obtain ⟨x, hx⟩ := (P.fiberIso X).surjective (T.fiberIso X w)
    obtain ⟨v, hv⟩ := (Q.fiberIso (P.equiv.functor.obj X)).surjective x
    refine ⟨v, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ← pow_one (hIdeal(Ah(R))), ← precOf_eq_iff]
    apply (T.precIso 1 X).injective
    rw [hu, precIso_one, precIso_one, precIso_one, hv, hx]

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. A unique natural isomorphism realizing
the open composition follows from a separate integrality check at each order.
Neither a lift of the inverse nor integral horizontality is required as input. -/
theorem existsUnique_comp_iso
    (hint : ∀ (X : QObj F) (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
      ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
        P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) :
    ∃! c : P.equiv.functor ⋙ Q.equiv.functor ≅ T.equiv.functor,
      ∀ (m : ℕ) (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
        T.precIso m X (precOf m ((c.hom.app X).f v)) =
          P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)) := by
  choose u hu using fun X => (existsUnique_comp_linear P Q T X (hint X)).exists
  let e (X : QObj F) : Q.equiv.functor.obj (P.equiv.functor.obj X) ≅ T.equiv.functor.obj X :=
    isoMk (LinearEquiv.ofBijective (u X) (comp_bijective P Q T X (u X) (hu X)))
      (comp_horizontal P Q T X (u X) (hu X))
  let c : P.equiv.functor ⋙ Q.equiv.functor ≅ T.equiv.functor :=
    NatIso.ofComponents e (fun f => comp_naturality P Q T (fun X => (e X).hom)
      (fun m X => hu X m) f)
  refine ⟨c, fun m X => hu X m, ?_⟩
  intro c' hc'
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact hom_ext (comp_unique P Q T X (c'.hom.app X).f (fun m => hc' m X) (u X) (hu X))

end CanonicalFrameChange

end Masullo.ADII.Scholze
