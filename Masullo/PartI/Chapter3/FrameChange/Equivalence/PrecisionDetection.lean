module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Integral
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Monoidal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Primewise

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 28, 31–32, and Complete I.3.5.6.1, pp. 110, 114–115.

The composition part reduces to integrality of a vector on the bottom row of
(9.5.2) for each prime dividing the factorial. The equivalences are arbitrary
fixed canonical frame changes. All coherence and the isomorphisms themselves
are conclusions. -/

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
local notation "Lp(" A "," p ")" => AdicCompletion (Ideal.span {(p : A)}) A
local notation "Cp(" A "," p ")" => Localization.Away (p : Lp(A, p))

variable {R : Type} [CommRing R]

open CanonicalFrameChange

/-- Paper: Complete Theorem I.3.5.6.1, p. 110–32. For fixed canonical changes of
frame, it suffices that the open comparison of the double change with the
direct one have integral values at each order. This gives the natural
composition isomorphisms and all four conditions of `exists_frameChange_cocycle`. -/
theorem exists_frameChange_cocycle_of_integral
    (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
    (hint : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (X : QObj F₁) (m : ℕ)
        (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
      ∃ w : ((Φ F₁ F₃).equiv.functor.obj X).M,
        (Φ F₁ F₃).precIso m X (QObj.precOf m w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X)
            (QObj.precOf m v))) :
    ∃ (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor),
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        letI := (Φ F₁ F₂).braided
        letI := (Φ F₂ F₃).braided
        letI := (Φ F₁ F₃).braided
        NatTrans.IsMonoidal (c F₁ F₂ F₃).hom) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
          (X : QObj F₁) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).fiberIso X (((c F₁ F₂ F₃).hom.app X).f v) -
            (Φ F₁ F₂).fiberIso X ((Φ F₂ F₃).fiberIso ((Φ F₁ F₂).equiv.functor.obj X) v) ∈
          (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) (m : ℕ)
          (X : QObj F₁)
          (w : QObj.precTensor R m
            ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).precIso m X (QObj.precTensorMap m ((c F₁ F₂ F₃).hom.app X).f w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) w)) ∧
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : QObj F₁),
        ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
            (Φ F₁ F₄).equiv.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
              (Φ F₁ F₄).equiv.functor.obj X) := by
  have h {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) :=
    (existsUnique_comp_iso (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) (hint F₁ F₂ F₃)).exists
  let c {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) :=
    (h F₁ F₂ F₃).choose
  refine ⟨@c, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ F₁ F₂ F₃
    exact comp_isMonoidal (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) (c F₁ F₂ F₃)
      (h F₁ F₂ F₃).choose_spec
  · intro _ _ _ F₁ F₂ F₃ X v
    exact comp_fiberIso (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) X ((c F₁ F₂ F₃).hom.app X).f
      (fun m => (h F₁ F₂ F₃).choose_spec m X) v
  · intro _ _ _ F₁ F₂ F₃ m X w
    exact comp_precIso (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) X ((c F₁ F₂ F₃).hom.app X).f
      (fun n => (h F₁ F₂ F₃).choose_spec n X) m w
  · intro _ _ _ _ F₁ F₂ F₃ F₄ X
    exact comp_pentagon Φ (@c) (fun A B C => (h A B C).choose_spec) F₁ F₂ F₃ F₄ X

section Overlap

open QObj

variable {d d' d'' : ℕ} {F : ZFrame d R} {G : ZFrame d' R} {H : ZFrame d'' R}

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The single-vector check needed by
`exists_frameChange_cocycle_of_integral` is equivalent to integrality on
the rational overlaps. Orders zero and one need no test. -/
theorem CanonicalFrameChange.comp_integral_iff_completed (X : QObj F) (m : ℕ)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    (∃ w : (T.equiv.functor.obj X).M, T.precIso m X (precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v))) ↔
    2 ≤ m →
    let Z := T.equiv.functor.obj X
    let x := (T.precIso m X).symm (P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m v)))
    ∀ p : ℕ, p.Prime → p ∣ (m + 1).factorial →
      ∃ (k : Bm(R, m) →ₐ[Ah(R)] Cp(Am(R, m), p)) (y : Lp(Am(R, m), p) ⊗[Ah(R)] Z.M),
        k.toLinearMap.rTensor Z.M x =
          (IsScalarTower.toAlgHom Ah(R) Lp(Am(R, m), p) Cp(Am(R, m), p)).toLinearMap.rTensor Z.M y := by
  by_cases hm : m = 1
  · subst m
    refine ⟨fun _ h => by omega, fun _ => ?_⟩
    refine ⟨(T.fiberIso X).symm (P.fiberIso X (Q.fiberIso (P.equiv.functor.obj X) v)), ?_⟩
    rw [precIso_one, precIso_one, precIso_one, LinearEquiv.apply_symm_apply]
  refine (exists_congr fun _ => (T.precIso m X).eq_symm_apply.symm).trans ?_
  refine ((T.equiv.functor.obj X).exists_precOf_iff_completed m _).trans ?_
  refine ⟨fun h _ => h, fun h p hp hd => h ?_ p hp hd⟩
  by_contra hlt
  have hm0 : m = 0 := by omega
  subst m
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

end Overlap

/-- Paper: Complete Theorem I.3.5.6.1, p. 110–32. For a fixed family of changes of
frame, the four conclusions in `exists_frameChange_cocycle` follow just from
integrality of the open comparison vectors on the completed factors in (9.5.2).
The vectors over the completed rings need not be chosen compatibly. -/
theorem exists_frameChange_cocycle_of_completed
    (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
    (hint : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (X : QObj F₁) (m : ℕ) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
      2 ≤ m →
      let Z := (Φ F₁ F₃).equiv.functor.obj X
      let x := ((Φ F₁ F₃).precIso m X).symm ((Φ F₁ F₂).precIso m X
        ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) (QObj.precOf m v)))
      ∀ p : ℕ, p.Prime → p ∣ (m + 1).factorial →
        ∃ (k : Bm(R, m) →ₐ[Ah(R)] Cp(Am(R, m), p)) (y : Lp(Am(R, m), p) ⊗[Ah(R)] Z.M),
          k.toLinearMap.rTensor Z.M x =
            (IsScalarTower.toAlgHom Ah(R) Lp(Am(R, m), p) Cp(Am(R, m), p)).toLinearMap.rTensor Z.M y) :
    ∃ (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).equiv.functor ⋙ (Φ F₂ F₃).equiv.functor ≅ (Φ F₁ F₃).equiv.functor),
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        letI := (Φ F₁ F₂).braided
        letI := (Φ F₂ F₃).braided
        letI := (Φ F₁ F₃).braided
        NatTrans.IsMonoidal (c F₁ F₂ F₃).hom) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
          (X : QObj F₁) (v : ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).fiberIso X (((c F₁ F₂ F₃).hom.app X).f v) -
            (Φ F₁ F₂).fiberIso X ((Φ F₂ F₃).fiberIso ((Φ F₁ F₂).equiv.functor.obj X) v) ∈
          (hIdeal(Ah(R))) • (⊤ : Submodule Ah(R) X.M)) ∧
      (∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R) (m : ℕ)
          (X : QObj F₁)
          (w : QObj.precTensor R m
            ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)).M),
        (Φ F₁ F₃).precIso m X (QObj.precTensorMap m ((c F₁ F₂ F₃).hom.app X).f w) =
          (Φ F₁ F₂).precIso m X ((Φ F₂ F₃).precIso m ((Φ F₁ F₂).equiv.functor.obj X) w)) ∧
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : QObj F₁),
        ((Φ F₃ F₄).equiv.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
            (Φ F₁ F₄).equiv.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).equiv.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).equiv.functor.obj ((Φ F₂ F₃).equiv.functor.obj ((Φ F₁ F₂).equiv.functor.obj X)) ⟶
              (Φ F₁ F₄).equiv.functor.obj X) := by
  apply exists_frameChange_cocycle_of_integral Φ
  intro _ _ _ F₁ F₂ F₃ X m v
  exact (comp_integral_iff_completed (Φ F₁ F₂) (Φ F₂ F₃) (Φ F₁ F₃) X m v).mpr
    (hint F₁ F₂ F₃ X m v)

end Masullo.ADII.Scholze
