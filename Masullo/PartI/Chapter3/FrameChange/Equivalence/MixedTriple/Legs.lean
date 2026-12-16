module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Evaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest

/-! ADII v1 (9.5.1), p. 30, Complete (I.3.5.7.2) and (I.3.5.7.5), pp. 112–113.
Omitting one lift gives a map from a pair envelope to the triple envelope.
Each commutes with the ordinary diagonal at all h-precisions.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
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

variable {U : PDTest p} {a b c : Ah(R) →+* U.B}

/-- Unique specialization of the triple to another test. -/
public def toTest (E : MixedTriple F G H p) (ab : Endpoints U F G a b)
    (bc : Endpoints U G H b c) : E.test.B →+* U.B :=
  (E.universal U a b c ab bc).exists.choose

/-- Specialization preserves δ, the closed ideal and all endpoints. -/
public theorem toTest_spec (E : MixedTriple F G H p) (ab : Endpoints U F G a b)
    (bc : Endpoints U G H b c) :
    DeltaRing.IsDeltaMap p (E.toTest ab bc) ∧ E.test.J ≤ U.J.comap (E.toTest ab bc) ∧
      (E.toTest ab bc).comp E.left = a ∧ (E.toTest ab bc).comp E.middle = b ∧
      (E.toTest ab bc).comp E.right = c :=
  (E.universal U a b c ab bc).exists.choose_spec

/-- All three pair projections, for arbitrary presentations of the pair
tests, commute with specialization to any test with the same endpoints. -/
public theorem restrict_change (E : MixedTriple F G H p) (A : MixedTest F G p)
    (B : MixedTest G H p) (D : MixedTest F H p) (ab : Endpoints U F G a b)
    (bc : Endpoints U G H b c) (ac : Endpoints U F H a c) :
    A.toTest ab = (E.toTest ab bc).comp (A.toTest E.ab) ∧
    B.toTest bc = (E.toTest ab bc).comp (B.toTest E.bc) ∧
    D.toTest ac = (E.toTest ab bc).comp (D.toTest E.ac) := by
  obtain ⟨hf, hj, ha, hb, hc⟩ := E.toTest_spec ab bc
  exact ⟨A.toTest_change _ _ _ hf hj ha hb, B.toTest_change _ _ _ hf hj hb hc,
    D.toTest_change _ _ _ hf hj ha hc⟩

/-- Paper: ADII Lemma 9.5.1, p. 30. Any two endpoints on the triple
that evaluate to the ordinary diagonal induce the canonical pair
evaluation, including when a factor is repeated. -/
public theorem diagonal_pair (E : MixedTriple F G H p) (m : ℕ)
    {d₁ d₂ : ℕ} {F₁ : ZFrame d₁ R} {F₂ : ZFrame d₂ R} (A : MixedTest F₁ F₂ p)
    {l r : Ah(R) →+* E.test.B} (lr : Endpoints E.test F₁ F₂ l r)
    (hl : (E.diagonal m).comp l = r(R, m, p)) (hr : (E.diagonal m).comp r = r(R, m, p)) :
    (E.diagonal m).comp (A.toTest lr) = A.diagonal m := by
  obtain ⟨_, _, ha, hb⟩ := A.toTest_spec lr
  refine A.diagonal_unique m _ ?_ ?_ (fun x => (E.diagonal_spec m).2.2.2.2 (A.toTest lr x))
  · rw [RingHom.comp_assoc, ha, hl]
  · rw [RingHom.comp_assoc, hb, hr]

/-- Paper: ADII Lemma 9.5.1, p. 30. Both directions of factor
compatibility hold for changes of triple test as well. -/
public theorem diagonal_change (E : MixedTriple F G H p) {i j l : ℕ}
    {A : ZFrame i R} {B : ZFrame j R} {D : ZFrame l R} (W : MixedTriple A B D p)
    {u v w : Ah(R) →+* W.test.B} (uv : Endpoints W.test F G u v) (vw : Endpoints W.test G H v w)
    (m : ℕ) (hu : (W.diagonal m).comp u = r(R, m, p)) (hv : (W.diagonal m).comp v = r(R, m, p))
    (hw : (W.diagonal m).comp w = r(R, m, p)) :
    (W.diagonal m).comp (E.toTest uv vw) = E.diagonal m := by
  obtain ⟨_, _, ha, hb, hc⟩ := E.toTest_spec uv vw
  refine E.diagonal_unique m _ ?_ ?_ ?_ (fun x => (W.diagonal_spec m).2.2.2.2 (E.toTest uv vw x))
  · rw [RingHom.comp_assoc, ha, hu]
  · rw [RingHom.comp_assoc, hb, hv]
  · rw [RingHom.comp_assoc, hc, hw]

/-- The canonical ab restriction on rings. -/
@[expose] public def legAB (E : MixedTriple F G H p) :
    (mixedTest F G p).test.B →+* E.test.B := (mixedTest F G p).toTest E.ab

/-- The canonical bc restriction on rings. -/
@[expose] public def legBC (E : MixedTriple F G H p) :
    (mixedTest G H p).test.B →+* E.test.B := (mixedTest G H p).toTest E.bc

/-- The canonical ac restriction on rings. -/
@[expose] public def legAC (E : MixedTriple F G H p) :
    (mixedTest F H p).test.B →+* E.test.B := (mixedTest F H p).toTest E.ac


/-- The ab restriction respects the test structure, endpoints and every diagonal. -/
public theorem legAB_spec (E : MixedTriple F G H p) :
    let A := mixedTest F G p
    DeltaRing.IsDeltaMap p E.legAB ∧ A.test.J ≤ E.test.J.comap E.legAB ∧
      E.legAB.comp A.left = E.left ∧ E.legAB.comp A.right = E.middle ∧
      ∀ m, (E.diagonal m).comp E.legAB = A.diagonal m := by
  intro A
  obtain ⟨hd, hj, hl, hr⟩ := A.toTest_spec E.ab
  exact ⟨hd, hj, hl, hr, fun m => E.diagonal_pair m A E.ab (E.diagonal_spec m).1
    (E.diagonal_spec m).2.1⟩

/-- The bc restriction respects the test structure, endpoints and every diagonal. -/
public theorem legBC_spec (E : MixedTriple F G H p) :
    let A := mixedTest G H p
    DeltaRing.IsDeltaMap p E.legBC ∧ A.test.J ≤ E.test.J.comap E.legBC ∧
      E.legBC.comp A.left = E.middle ∧ E.legBC.comp A.right = E.right ∧
      ∀ m, (E.diagonal m).comp E.legBC = A.diagonal m := by
  intro A
  obtain ⟨hd, hj, hl, hr⟩ := A.toTest_spec E.bc
  exact ⟨hd, hj, hl, hr, fun m => E.diagonal_pair m A E.bc (E.diagonal_spec m).2.1
    (E.diagonal_spec m).2.2.1⟩

/-- The ac restriction respects the test structure, endpoints and every diagonal. -/
public theorem legAC_spec (E : MixedTriple F G H p) :
    let A := mixedTest F H p
    DeltaRing.IsDeltaMap p E.legAC ∧ A.test.J ≤ E.test.J.comap E.legAC ∧
      E.legAC.comp A.left = E.left ∧ E.legAC.comp A.right = E.right ∧
      ∀ m, (E.diagonal m).comp E.legAC = A.diagonal m := by
  intro A
  obtain ⟨hd, hj, hl, hr⟩ := A.toTest_spec E.ac
  exact ⟨hd, hj, hl, hr, fun m => E.diagonal_pair m A E.ac (E.diagonal_spec m).1
    (E.diagonal_spec m).2.2.1⟩

end MixedTriple
end Masullo.ADII.Scholze
