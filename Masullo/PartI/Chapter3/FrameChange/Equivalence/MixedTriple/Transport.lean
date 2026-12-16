module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Legs
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Scalars

/-! ADII v1 Theorem 9.4.1 and (9.5.1), pp. 28–30, Complete §I.3.5.7,
pp. 112–113. For each given canonical frame change choose its comparison
on the actual pair envelope once. Its pullback to any two slots of the
triple respects arbitrary vectors, in both directions.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct


local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace CanonicalFrameChange

variable (P : CanonicalFrameChange F G)

/-- Paper: Complete (I.3.5.7.1), p. 112. Choose a witness of the integral
comparison supplied by the canonical frame change on the universal pair. -/
public def integral (p : ℕ) [Fact p.Prime] :
    (P.equiv.functor ⋙ QObj.forget G) ⋙ extendScalars (mixedTest F G p).right ≅
      QObj.forget F ⋙ extendScalars (mixedTest F G p).left :=
  (MixedTest.mixedTransport_iff.mp P.mixed p).choose

/-- The chosen witness realizes the two dilations and every positive
precision comparison. -/
public theorem integral_spec (p : ℕ) [Fact p.Prime] :
    let A := mixedTest F G p
    A.Dilation (Φ := P.equiv.functor) (P.integral p) ∧
      ∀ m : ℕ, 0 < m → ∀ (X : QObj F) (v : (P.equiv.functor.obj X).M),
        changeScalars (A.diagonal m) (A.diagonal_spec m).1 X.M
          ((P.integral p).hom.app X (gen A.right (P.equiv.functor.obj X).M v)) =
        A.openPush m X.M (P.precIso m X (QObj.precOf m v)) :=
  (MixedTest.mixedTransport_iff.mp P.mixed p).choose_spec

variable {U V : PDTest p} {a b : Ah(R) →+* U.B} {a' b' : Ah(R) →+* V.B}

/-- The integral comparison on two given endpoints, by restriction
from the canonical pair envelope. -/
public def tested (ab : Endpoints U F G a b) :
    (P.equiv.functor ⋙ QObj.forget G) ⋙ extendScalars b ≅ QObj.forget F ⋙ extendScalars a :=
  (mixedTest F G p).specialize (Φ := P.equiv.functor) (P.integral p) ab

/-- The specialized comparison is the pullback along the unique map
on rings. This equality is independent of the implementation of specialization. -/
public theorem tested_eq_pull (ab : Endpoints U F G a b) :
    let A := mixedTest F G p
    P.tested ab = pull (A.toTest ab) (A.toTest_spec ab).2.2.1 (A.toTest_spec ab).2.2.2
      (P.integral p) := by
  intro A
  apply Iso.ext
  apply NatTrans.ext
  funext X
  have hd := A.toTest_spec ab
  have h := A.specialize_gen (Φ := P.equiv.functor) (P.integral p) ab _
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X
  refine ExtendScalars.hom_ext fun v => ?_
  exact (h.1 v).trans (pull_gen _ hd.2.2.1 hd.2.2.2 (P.integral p) X v).symm

/-- Both directions of the integral comparison commute with scalar
extension along the unique pair map, on all vectors. -/
public theorem tested_apply (ab : Endpoints U F G a b) (X : QObj F) :
    let A := mixedTest F G p
    let Y := P.equiv.functor.obj X
    let f := A.toTest ab
    let ha := (A.toTest_spec ab).2.2.1
    let hb := (A.toTest_spec ab).2.2.2
    (∀ x : (extendScalars A.right).obj Y.M,
      (P.tested ab).hom.app X (changeScalars f hb Y.M x) =
        changeScalars f ha X.M ((P.integral p).hom.app X x)) ∧
    (∀ y : (extendScalars A.left).obj X.M,
      (P.tested ab).inv.app X (changeScalars f ha X.M y) =
        changeScalars f hb Y.M ((P.integral p).inv.app X y)) :=
  by
    intro A Y f ha hb
    rw [P.tested_eq_pull ab]
    exact MixedTriple.pull_apply f ha hb (P.integral p) X

/-- Specializations commute with further maps of tests on arbitrary vectors. -/
public theorem tested_change (ab : Endpoints U F G a b) (ab' : Endpoints V F G a' b')
    (f : U.B →+* V.B) (hf : DeltaRing.IsDeltaMap p f) (hj : U.J ≤ V.J.comap f)
    (ha : f.comp a = a') (hb : f.comp b = b') (X : QObj F) :
    let Y := P.equiv.functor.obj X
    (∀ x : (extendScalars b).obj Y.M,
      (P.tested ab').hom.app X (changeScalars f hb Y.M x) =
        changeScalars f ha X.M ((P.tested ab).hom.app X x)) ∧
    (∀ y : (extendScalars a).obj X.M,
      (P.tested ab').inv.app X (changeScalars f ha X.M y) =
        changeScalars f hb Y.M ((P.tested ab).inv.app X y)) := by
  have h := (mixedTest F G p).specialize_change (Φ := P.equiv.functor)
    (P.integral p) ab ab' f hf hj ha hb X
  exact ⟨MixedTriple.change_apply f ha hb _ _ h.1, MixedTriple.change_apply f hb ha _ _ h.2⟩

/-- Dilation rules on the actual test for a canonical change. -/
public theorem tested_dilation (ab : Endpoints U F G a b) (X : QObj F) :
    let Y := P.equiv.functor.obj X
    (∀ (j : Fin e) (v : Y.M),
      (P.tested (shift_right ab j)).hom.app X (gen (b.comp (G.lift.shift j).toRingHom) Y.M v) =
        (P.tested ab).hom.app X (gen b Y.M (Y.conn.dilation j v))) ∧
    (∀ (i : Fin d) (v : X.M),
      (P.tested (shift_left ab i)).inv.app X (gen (a.comp (F.lift.shift i).toRingHom) X.M v) =
        (P.tested ab).inv.app X (gen a X.M (X.conn.dilation i v))) := by
  have h := (mixedTest F G p).specialize_dilation (Φ := P.equiv.functor)
    (P.integral_spec p).1 ab X
  exact ⟨fun j => h.1 j _, fun i => h.2 i _⟩

end CanonicalFrameChange

namespace MixedTriple

variable (E : MixedTriple F G H p)
  (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H) (T : CanonicalFrameChange F H)

/-- Paper: Complete (I.3.5.7.2), p. 112. The three pair isomorphisms pulled
back along the actual legs, before evaluating the ordinary diagonal. -/
public theorem pullbacks :
    P.tested E.ab = pull E.legAB E.legAB_spec.2.2.1 E.legAB_spec.2.2.2.1 (P.integral p) ∧
    Q.tested E.bc = pull E.legBC E.legBC_spec.2.2.1 E.legBC_spec.2.2.2.1 (Q.integral p) ∧
    T.tested E.ac = pull E.legAC E.legAC_spec.2.2.1 E.legAC_spec.2.2.2.1 (T.integral p) :=
  ⟨P.tested_eq_pull E.ab, Q.tested_eq_pull E.bc, T.tested_eq_pull E.ac⟩

/-- The natural integral isomorphism between the two ways of reaching
the third frame after extension along its own endpoint. -/
@[expose] public def comparison :
    ((P.equiv.functor ⋙ Q.equiv.functor) ⋙ QObj.forget H) ⋙ extendScalars E.right ≅
      (T.equiv.functor ⋙ QObj.forget H) ⋙ extendScalars E.right :=
  Functor.isoWhiskerLeft P.equiv.functor (Q.tested E.bc) ≪≫ P.tested E.ab ≪≫ (T.tested E.ac).symm

/-- Formula on a general vector in the pullback at c. -/
public theorem comparison_apply (X : QObj F)
    (x : (extendScalars E.right).obj (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    (E.comparison P Q T).hom.app X x = (T.tested E.ac).inv.app X
      ((P.tested E.ab).hom.app X ((Q.tested E.bc).hom.app (P.equiv.functor.obj X) x)) := rfl

/-- Paper: Complete (I.3.5.7.2), p. 112. The pulled comparisons compose
to the direct one after the comparison of the two evaluations at c. -/
public theorem triangle :
    (E.comparison P Q T).hom ≫ (T.tested E.ac).hom =
      Functor.whiskerLeft P.equiv.functor (Q.tested E.bc).hom ≫ (P.tested E.ab).hom := by
  change (Functor.whiskerLeft P.equiv.functor (Q.tested E.bc).hom ≫ (P.tested E.ab).hom ≫
    (T.tested E.ac).inv) ≫ (T.tested E.ac).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end MixedTriple
end Masullo.ADII.Scholze
