module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryTransport
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBoundary
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSummand

/-! Complete II.3.8.4.1. Reduction from arc descent at p to ordinary arc descent
of the same functor on rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
universe u

open CategoryTheory Generic TorsionTotal ArcHigher ArcComparison

/-- Descent of a nonnegative complex over arbitrary ordinary arc covers. -/
@[expose] public def Ordinary
    (H : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) : Prop :=
  ∀ a : Arrow CommRingCat.{u}, a.hom.hom.IsArcCover → Descends H a

private theorem drop (p m : ℕ) {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : R ⟶ T) (f : S ⟶ T) (h : a ≫ f = b) (z : S)
    (hz : IsIdempotentElem z) (hone : f.hom z = 1) (hsurj : Function.Surjective f.hom)
    (hker : ∀ x, f.hom x = 0 → z * x = 0) (hinto : Completed.into (p : S) z = 1) :
    Descends (cochains p ⋙ part m _) (Arrow.mk a) ↔
      Descends (cochains p ⋙ part m _) (Arrow.mk b) := by
  let q : Arrow.mk a ⟶ Arrow.mk b := Arrow.homMk (𝟙 R) f (by simpa using h.symm)
  apply transport a b q _ rfl
  intro i
  obtain ⟨e, he, h₁, hs, hk, h₂⟩ :=
    ArcBoundary.exists_idempotent p a b f h z hz hone hsurj hker hinto i
  exact puncture_iso p m _ (ArcSummand.bijective p _ e he h₁ hs hk h₂)

private theorem from_enlargement (p m : ℕ) {R S : CommRingCat.{u}} (a : R ⟶ S)
    (h : Ordinary (cochains.{u} p ⋙ part m _)) (ha : IsArcAt p a.hom) :
    Descends (cochains p ⋙ part m _) (Arrow.mk a) := by
  let D := (R ⧸ Ideal.span {(p : R)}) × Localization.Away (p : R)
  let T := CommRingCat.of (S × D)
  let b : R ⟶ T := CommRingCat.ofHom (enlarge p a.hom)
  let f : T ⟶ S := CommRingCat.ofHom (RingHom.fst S D)
  have hid : IsIdempotentElem ((1, 0) : S × D) :=
    Prod.ext (one_mul _) (zero_mul _)
  have hs : Function.Surjective f.hom := fun y ↦ ⟨(y, 0), rfl⟩
  have hk : ∀ x : S × D, f.hom x = 0 → ((1, 0) : S × D) * x = 0 := by
    intro x hx
    exact Prod.ext ((one_mul x.1).trans hx) (zero_mul _)
  exact (drop p m b a f rfl (1, 0) hid rfl hs hk (projector p R S)).mp
    (h (Arrow.mk b) (cover p a.hom ha))

/-- Adjoin the special and inverted boundary pieces to a cover at p. On
every term of the conerve these pieces disappear after punctured completion.
Consequently ordinary arc descent of the punctured functor suffices. -/
public theorem descent_iff (p m : ℕ) :
    GenericDescent.{u} p m ↔ Ordinary (cochains.{u} p ⋙ part m _) := by
  constructor
  · exact fun h a ha ↦ h a (restrict p _ ha)
  · exact fun h a ha ↦ from_enlargement p m a.hom h ha

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
