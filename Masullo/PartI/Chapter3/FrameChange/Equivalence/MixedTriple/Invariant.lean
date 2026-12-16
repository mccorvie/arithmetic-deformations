module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Transport

/-! ADII v1 Theorem 9.4.1, pp. 30–32, Complete §I.3.5.7, pp. 112–115.
The integral comparison from the composite change to the direct change
is fixed by all independent dilations in the two auxiliary frames.
This uses the left and right rules in MixedTransport, before evaluation.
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


namespace MixedTriple

section Cancellation

variable {A B : Type} [CommRing A] [CommRing B]

/-- If the same change of a slot is seen through two comparisons, then
the slot can be changed without affecting their composite. -/
private theorem cancel_slot (a a' : A →+* B) (M : ModuleCat.{0} A)
    (U V : ModuleCat.{0} B) (u : U ≅ (extendScalars a).obj M)
    (u' : U ≅ (extendScalars a').obj M) (v : V ≅ (extendScalars a).obj M)
    (v' : V ≅ (extendScalars a').obj M) (d : M → M)
    (hu : ∀ x : M, u'.inv (gen a' M x) = u.inv (gen a M (d x)))
    (hv : ∀ x : M, v'.inv (gen a' M x) = v.inv (gen a M (d x))) (z : U) :
    v'.inv (u'.hom z) = v.inv (u.hom z) := by
  have he : u'.inv ≫ u.hom = v'.inv ≫ v.hom := by
    apply ExtendScalars.hom_ext
    intro x
    change u.hom (u'.inv (gen a' M x)) = v.hom (v'.inv (gen a' M x))
    rw [hu, hv, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, Iso.inv_hom_id, Iso.inv_hom_id]
  have h : u'.hom ≫ v'.inv = u.hom ≫ v.inv := by
    rw [← cancel_mono v.hom, Category.assoc, Category.assoc, ← he, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun k => k z) h

end Cancellation

variable (E : MixedTriple F G H p)

/-- Dilation in a, holding b and c fixed. -/
public def moveLeft (i : Fin d) : E.test.B →+* E.test.B :=
  E.toTest (shift_left E.ab i) E.bc

/-- Dilation in b, holding a and c fixed. -/
public def moveMiddle (j : Fin e) : E.test.B →+* E.test.B :=
  E.toTest (shift_right E.ab j) (shift_left E.bc j)

/-- The two families of auxiliary dilations fix the last endpoint. -/
public theorem moves_right :
    (∀ i : Fin d, (E.moveLeft i).comp E.right = E.right) ∧
    (∀ j : Fin e, (E.moveMiddle j).comp E.right = E.right) :=
  ⟨fun i => (E.toTest_spec (shift_left E.ab i) E.bc).2.2.2.2,
    fun j => (E.toTest_spec (shift_right E.ab j) (shift_left E.bc j)).2.2.2.2⟩

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H) (X : QObj F)

local notation "Y₀" => P.equiv.functor.obj X
local notation "Z₀" => T.equiv.functor.obj X
local notation "W₀" => Q.equiv.functor.obj (P.equiv.functor.obj X)

/-- Change of test for the composite on a vector from the last lift. -/
public theorem comparison_change {U : PDTest p} {a b c : Ah(R) →+* U.B}
    (ab : Endpoints U F G a b) (bc : Endpoints U G H b c) (ac : Endpoints U F H a c)
    (f : E.test.B →+* U.B) (hf : DeltaRing.IsDeltaMap p f) (hj : E.test.J ≤ U.J.comap f)
    (ha : f.comp E.left = a) (hb : f.comp E.middle = b) (hc : f.comp E.right = c)
    (v : (W₀).M) :
    changeScalars f hc (Z₀).M ((E.comparison P Q T).hom.app X (gen E.right (W₀).M v)) =
      (T.tested ac).inv.app X ((P.tested ab).hom.app X
        ((Q.tested bc).hom.app Y₀ (gen c (W₀).M v))) := by
  have ht := (T.tested_change E.ac ac f hf hj ha hc X).2
  have hp := (P.tested_change E.ab ab f hf hj ha hb X).1
  have hq := (Q.tested_change E.bc bc f hf hj hb hc Y₀).1
  let z := gen E.right (W₀).M v
  let y := (Q.tested E.bc).hom.app Y₀ z
  let x := (P.tested E.ab).hom.app X y
  have hz := (hq z).symm.trans (congrArg ((Q.tested bc).hom.app Y₀) (push_gen f hc (W₀).M v))
  have hy := (hp y).symm.trans (congrArg ((P.tested ab).hom.app X) hz)
  exact (ht x).symm.trans (congrArg ((T.tested ac).inv.app X) hy)

/-- A common dilation of a cancels between the two comparisons out of a. -/
public theorem fixed_left (i : Fin d) (v : (W₀).M) :
    let x := (E.comparison P Q T).hom.app X (gen E.right (W₀).M v)
    changeScalars (E.moveLeft i) (E.moves_right.1 i) (Z₀).M x = x := by
  intro x
  obtain ⟨hf, hj, ha, hb, hc⟩ := E.toTest_spec (shift_left E.ab i) E.bc
  refine (E.comparison_change P Q T X (shift_left E.ab i) E.bc (shift_left E.ac i) _ hf hj ha hb hc v).trans ?_
  exact cancel_slot E.left _ X.M _ _ ((P.tested E.ab).app X)
    ((P.tested (shift_left E.ab i)).app X) ((T.tested E.ac).app X)
    ((T.tested (shift_left E.ac i)).app X) (X.conn.dilation i)
    ((P.tested_dilation E.ab X).2 i) ((T.tested_dilation E.ac X).2 i)
    ((Q.tested E.bc).hom.app Y₀ (gen E.right (W₀).M v))

/-- A common dilation of b cancels between the incoming and outgoing comparisons. -/
public theorem fixed_middle (j : Fin e) (v : (W₀).M) :
    let x := (E.comparison P Q T).hom.app X (gen E.right (W₀).M v)
    changeScalars (E.moveMiddle j) (E.moves_right.2 j) (Z₀).M x = x := by
  intro x
  obtain ⟨hf, hj, ha, hb, hc⟩ := E.toTest_spec (shift_right E.ab j) (shift_left E.bc j)
  refine (E.comparison_change P Q T X (shift_right E.ab j) (shift_left E.bc j) E.ac _
    hf hj ha hb hc v).trans ?_
  exact congrArg ((T.tested E.ac).inv.app X)
    (cancel_slot E.middle _ (Y₀).M _ _ ((Q.tested E.bc).app Y₀)
      ((Q.tested (shift_left E.bc j)).app Y₀) ((P.tested E.ab).app X).symm
      ((P.tested (shift_right E.ab j)).app X).symm ((Y₀).conn.dilation j)
      ((Q.tested_dilation E.bc Y₀).2 j) ((P.tested_dilation E.ab X).1 j)
      (gen E.right (W₀).M v))

/-- The left move as specialization of the triple at the dilated first endpoint. -/
public theorem moveLeft_eq (i : Fin d) :
    E.moveLeft i = E.toTest (shift_left E.ab i) E.bc := by rfl

/-- The middle move leaves the other two endpoints unchanged. -/
public theorem moveMiddle_eq (j : Fin e) :
    E.moveMiddle j = E.toTest (shift_right E.ab j) (shift_left E.bc j) := by rfl

end MixedTriple
end Masullo.ADII.Scholze
