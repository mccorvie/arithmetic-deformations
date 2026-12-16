module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentTests
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentContraction

/-! Complete II.3.8.4.1. A single equivariant comparison of cosimplicial
diagrams, natural before passing to any derived category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open TauCeti CategoryTheory PrimeComparison CrystallinePullback Choices
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R} {e : T}
    (L : RelativeLaurent D e)

local notation "V" => vertices D
local notation "A" => coefficients p R e

/-- Evaluation on every tuple on every refinement. -/
@[expose] public def evaluateAt (X : Test p R) (a : SimplexCategory) :
    ULift.{u+1} (L.rings.obj a) →+* compatible (V) (A) X a :=
  assemble (V) (A) X a (fun Y _ v ↦
    (localEval L (canonical Y.point e) a v).comp ULift.ringEquiv.toRingHom) (by
      intro Y Z f g v x
      exact RingHom.congr_fun (localEval_transport L (canonical Y.point e)
        (canonical Z.point e) g.val g.property (changeRing (p := p) e g.val)
        (changeRing_loc Y.point Z.point e g.val) a v) x.down)

/-- The map from the actual relative Laurent presentation, natural in the
simplex category and simultaneously in the category of tests. -/
@[expose] public def evaluate :
    (Functor.const (Test p R)).obj (L.rings ⋙ upper) ⟶ diagram (V) (A) where
  app X :=
    { app := fun a ↦ CommRingCat.ofHom (evaluateAt L X a)
      naturality := by
        intro a b θ
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        apply Coherent.ext
        intro Y f v
        exact RingHom.congr_fun (localEval_simplex L (canonical Y.point e) θ v) x.down }
  naturality X Y f := by
    apply NatTrans.ext
    rfl

/-- Equivariance of the map of test diagrams, integrally. -/
public theorem evaluate_comm :
    (Functor.const (Test p R)).map (Functor.whiskerRight L.frob upper) ≫ evaluate L =
      evaluate L ≫ operate (V) (A) (operation p R e) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Coherent.ext
  intro Y f v
  exact RingHom.congr_fun (localEval_frob L (canonical Y.point e) a v) x.down

/-- Projection recovers the former presentation-level evaluation. -/
public theorem evaluate_project (X : Test p R) (i : Vertex D X.point) :
    (evaluate L).app X ≫ project (V) (A) X i =
      Functor.whiskerRight (atVertex L (canonical X.point e) i) upper := by
  apply NatTrans.ext
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
