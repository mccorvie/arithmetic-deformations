module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.EvaluateLaurent

/-! Complete II.3.8.4.1. Functions on the Čech nerve of the set of
all lifts. The index and coefficient ring vary in opposite directions. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open CategoryTheory
universe u

variable (I : Type u) (E : Type u) [CommRing E]

/-- Functions on all tuples of choices, with simplex maps given by
restriction of the tuple of choices. -/
@[expose] public def nerve : CosimplicialObject CommRingCat.{u} where
  obj a := CommRingCat.of ((Fin (a.len + 1) → I) → E)
  map {a b} θ := CommRingCat.ofHom (RingHom.pi fun v : Fin (b.len+1) → I ↦
    Pi.evalRingHom (fun _ : Fin (a.len+1) → I ↦ E) (v ∘ θ.toOrderHom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Constant functions in every degree. -/
@[expose] public def diagonal :
    (Functor.const SimplexCategory).obj (CommRingCat.of E) ⟶ nerve I E where
  app a := CommRingCat.ofHom (RingHom.pi fun _ : Fin (a.len+1) → I ↦ RingHom.id E)
  naturality _ _ _ := rfl

variable {I}

/-- Evaluation on tuples constant at one lift. -/
@[expose] public def pick (i : I) :
    nerve I E ⟶ (Functor.const SimplexCategory).obj (CommRingCat.of E) where
  app a := CommRingCat.ofHom
    (Pi.evalRingHom (fun _ : Fin (a.len+1) → I ↦ E) (fun _ ↦ i))
  naturality _ _ _ := rfl

/-- Evaluation is a retraction of constant functions. -/
public theorem diagonal_pick (i : I) : diagonal I E ≫ pick E i = 𝟙 _ := by
  apply NatTrans.ext
  rfl

/-- Pull back along a map between sets of lifts. -/
@[expose] public def reindex {J : Type u} (σ : I → J) : nerve J E ⟶ nerve I E where
  app a := CommRingCat.ofHom (RingHom.pi fun v : Fin (a.len+1) → I ↦
    Pi.evalRingHom (fun _ : Fin (a.len+1) → J ↦ E) (σ ∘ v))
  naturality _ _ _ := rfl

variable (I) {E} {B : Type u} [CommRing B]

/-- Apply a coefficient homomorphism pointwise, in particular Frobenius. -/
@[expose] public def post (f : E →+* B) : nerve I E ⟶ nerve I B where
  app a := CommRingCat.ofHom (RingHom.pi fun v : Fin (a.len+1) → I ↦
    f.comp (Pi.evalRingHom (fun _ : Fin (a.len+1) → I ↦ E) v))
  naturality _ _ _ := rfl

/-- Changing the lifts commutes with changing coefficients. -/
public theorem reindex_post {J : Type u} (σ : I → J) (f : E →+* B) :
    reindex E σ ≫ post I f = post J f ≫ reindex B σ := by
  apply NatTrans.ext
  rfl

/-- Constant functions respect every coefficient operation. -/
public theorem diagonal_post (f : E →+* B) :
    diagonal I E ≫ post I f =
      (Functor.const SimplexCategory).map (CommRingCat.ofHom f) ≫ diagonal I B := by
  apply NatTrans.ext
  rfl

/-- Evaluating a tuple respects every coefficient operation. -/
public theorem post_pick (f : E →+* B) (i : I) :
    post I f ≫ pick B i =
      pick E i ≫ (Functor.const SimplexCategory).map (CommRingCat.ofHom f) := by
  apply NatTrans.ext
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
