module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceTuple
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceFixed
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Orbit

/-! Complete II.3.8.4.1. Simultaneous evaluation on all tuples
extends across localization and commutes with Frobenius. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open TauCeti CategoryTheory PrimeComparison CrystallinePullback
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R} {e : T}
    (L : RelativeLaurent D e) {C B : CommAlgCat.{u} T} {Z : RelativeMark p R C}
    {Y : RelativeMark p R B} {E A : Type u} [CommRing E] [CommRing A]

/-- A Frobenius-equivariant realization where every denominator is a unit. -/
public structure Realization (Z : RelativeMark p R C) (e : T) (E : Type u) [CommRing E] where
  loc : C →+* E
  frob : E →+* E
  units : ∀ x : Completed.orbit p e C, IsUnit (loc x)
  comm : ∀ x, frob (loc x) = loc (@DeltaRing.frobenius p.val C _ _ Z.delta x)

variable (U : Realization Z e E) (V : Realization Y e A)

private theorem invertible (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z)
    (x : Completed.orbit p e (D.rings.obj a)) :
    IsUnit ((U.loc.comp (atTuple D Z a v).hom.toRingHom) x) := by
  let f := (atTuple D Z a v).hom
  have h : Completed.orbit p e (D.rings.obj a) ≤
      (Completed.orbit p e C).comap f.toRingHom := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submonoid.subset_closure ⟨n, (f.commutes _).symm⟩
  exact U.units ⟨f x, h x.property⟩

/-- Evaluation with prescribed lifts at each vertex, after localization. -/
public def localEval (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    L.rings.obj a →+* E := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (Completed.orbit p e (D.rings.obj a)) (L.rings.obj a) := L.localizes a
  exact IsLocalization.lift (M := Completed.orbit p e (D.rings.obj a)) (invertible U a v)

/-- Evaluating an integral section and then localizing gives the same answer. -/
public theorem localEval_loc (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z)
    (x : D.rings.obj a) :
    localEval L U a v (L.loc a x) = U.loc ((atTuple D Z a v).hom x) := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (Completed.orbit p e (D.rings.obj a)) (L.rings.obj a) := L.localizes a
  exact IsLocalization.lift_eq (S := L.rings.obj a) (invertible U a v) x

private theorem ext_loc (a : SimplexCategory) {f g : L.rings.obj a →+* E}
    (h : ∀ x, f (L.loc a x) = g (L.loc a x)) : f = g := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (Completed.orbit p e (D.rings.obj a)) (L.rings.obj a) := L.localizes a
  exact IsLocalization.ringHom_ext (S := L.rings.obj a)
    (Completed.orbit p e (D.rings.obj a)) (RingHom.ext h)

/-- Restrict a tuple along a simplex map. -/
public theorem localEval_simplex {a b : SimplexCategory} (θ : a ⟶ b)
    (v : Fin (b.len+1) → Vertex D Z) :
    (localEval L U b v).comp (L.rings.map θ).hom =
      localEval L U a (v ∘ θ.toOrderHom) := by
  apply ext_loc L a
  intro x
  rw [RingHom.comp_apply, L.natural, localEval_loc, localEval_loc, ← atTuple_simplex]
  rfl

/-- The evaluation commutes with Frobenius before taking fixed points. -/
public theorem localEval_frob (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    (localEval L U a v).comp (L.frob.app a).hom = U.frob.comp (localEval L U a v) := by
  apply ext_loc L a
  intro x
  rw [RingHom.comp_apply, L.frob_loc, RingHom.comp_apply, localEval_loc, localEval_loc, U.comm]
  let := (D.point a).delta
  let := Z.delta
  exact congrArg U.loc (DeltaRing.map_frobenius (atTuple D Z a v).hom
    (atTuple_respects D Z a v).1 x)

/-- Strict compatibility under refinement, with induced choices. -/
public theorem localEval_transport (g : C ⟶ B) (hg : Respects Z Y g)
    (k : E →+* A) (hk : ∀ x, k (U.loc x) = V.loc (g.hom x))
    (a : SimplexCategory) (v : Fin (a.len+1) → Vertex D Z) :
    k.comp (localEval L U a v) =
      localEval L V a (transport D Z Y g hg ∘ v) := by
  apply ext_loc L a
  intro x
  rw [RingHom.comp_apply, localEval_loc, localEval_loc, hk, ← atTuple_transport]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
