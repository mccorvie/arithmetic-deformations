module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarIntegral

/-! Complete I.3.5.6.1 and I.3.5.7. Unconditional coherence for any
family of canonical frame equivalences. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest MonoidalCategory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
variable {R : Type} [CommRing R]

/-- Paper: Complete I.3.5.6.1, pp. 110–115. Every family of canonical
changes admits monoidal compositors satisfying the fibre, finite
precision and associativity identities. -/
public theorem exists_frameChange_cocycle_for_family
    (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂) :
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
  intro _ _ _ F₁ F₂ F₃
  apply CanonicalFrameChange.comp_integral_of_mixed
  intro m _ p _ _
  exact TaylorCrystal.scalar_integral _ m

end Masullo.ADII.Scholze
