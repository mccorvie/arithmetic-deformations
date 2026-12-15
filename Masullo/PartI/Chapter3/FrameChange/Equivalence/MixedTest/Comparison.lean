module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Coproduct

/-! Complete, Part I, Chapter 3.

ADII v1 Theorem 9.4.1, pp. 28–32, Complete I.3.5.7, pp. 111–112.
The comparison on one mixed envelope determines comparisons on every
test. It suffices to check both dilation rules on that envelope. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}

namespace MixedTest

section Maps

variable {T U : PDTest p} {a b : Ah(R) →+* T.B} {a' b' : Ah(R) →+* U.B}

/-- The unique specialization to a prescribed pair of endpoints. -/
public def toTest (E : MixedTest F G p) (c : Endpoints T F G a b) : E.test.B →+* T.B :=
  (E.universal T a b c).exists.choose

/-- Specialization is a δ-map of tests over both lifts. -/
public theorem toTest_spec (E : MixedTest F G p) (c : Endpoints T F G a b) :
    DeltaRing.IsDeltaMap p (E.toTest c) ∧ E.test.J ≤ T.J.comap (E.toTest c) ∧
      (E.toTest c).comp E.left = a ∧ (E.toTest c).comp E.right = b :=
  (E.universal T a b c).exists.choose_spec

/-- Functoriality of the unique specialization. -/
public theorem toTest_change (E : MixedTest F G p) (c : Endpoints T F G a b)
    (c' : Endpoints U F G a' b') (f : T.B →+* U.B) (hf : DeltaRing.IsDeltaMap p f)
    (hj : T.J ≤ U.J.comap f) (ha : f.comp a = a') (hb : f.comp b = b') :
    E.toTest c' = f.comp (E.toTest c) := by
  obtain ⟨hd, hi, hl, hr⟩ := E.toTest_spec c
  apply (E.universal U a' b' c').unique (E.toTest_spec c')
  refine ⟨hf.comp hd, fun _ hx => hj (hi hx), ?_, ?_⟩
  · rw [RingHom.comp_assoc, hl, ha]
  · rw [RingHom.comp_assoc, hr, hb]

/-- The right dilation preserves mixed endpoints, for unrelated frames. -/
public theorem shift_right (c : Endpoints T F G a b) (j : Fin e) :
    Endpoints T F G a (b.comp (G.lift.shift j).toRingHom) := by
  refine ⟨c.first, (congrArg b ((G.lift.shift j).commutes _)).trans c.second, ?_, c.x, ?_⟩
  · intro x
    have hq : b (algebraMap S Ah(R) h) ∈ T.J := by
      change b (algebraMap S Ah(R) (Polynomial.X - 1)) ∈ T.J
      rw [map_sub, map_one, map_sub, map_one, c.second]
      exact T.base
    have he : b (G.lift.shift j x) - b x ∈ T.J := by
      rw [← map_sub, ← G.lift.partial_difference, map_mul, map_mul]
      exact T.J.mul_mem_right _ (T.J.mul_mem_right _ hq)
    exact sub_sub_sub_cancel_right (a x) (b (G.lift.shift j x)) (b x) ▸
      T.J.sub_mem (c.agree x) he
  · intro i
    change DeltaRing.delta p (b (G.lift.shift j (G.lift.t i))) = 0
    rw [G.lift.shift_t]
    split
    · rw [map_mul, c.second, DeltaRing.delta_mul, c.y, T.toric]
      simp only [mul_zero, add_zero]
    · exact c.y i

private theorem swap (c : Endpoints T F G a b) : Endpoints T G F b a :=
  ⟨c.second, c.first, fun x => by rw [← neg_sub]; exact neg_mem (c.agree x), c.y, c.x⟩

/-- The left dilation preserves mixed endpoints. -/
public theorem shift_left (c : Endpoints T F G a b) (i : Fin d) :
    Endpoints T F G (a.comp (F.lift.shift i).toRingHom) b :=
  swap (shift_right (swap c) i)

variable {Φ : QObj F ⥤ QObj G}

/-- Integral comparison induced on an arbitrary test by the one on the
mixed coproduct. The construction preserves naturality in the object. -/
public def specialize (E : MixedTest F G p)
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left)
    (c : Endpoints T F G a b) :
    Φ ⋙ QObj.forget G ⋙ extendScalars b ≅ QObj.forget F ⋙ extendScalars a :=
  pull (E.toTest c) (E.toTest_spec c).2.2.1 (E.toTest_spec c).2.2.2 u

/-- Formula for specialization along any morphism with the prescribed endpoints. -/
public theorem specialize_gen (E : MixedTest F G p)
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left)
    (c : Endpoints T F G a b) (f : E.test.B →+* T.B) (hf : DeltaRing.IsDeltaMap p f)
    (hj : E.test.J ≤ T.J.comap f) (ha : f.comp E.left = a) (hb : f.comp E.right = b)
    (X : QObj F) :
    (∀ v, (E.specialize u c).hom.app X (gen b (Φ.obj X).M v) =
      changeScalars f ha X.M (u.hom.app X (gen E.right (Φ.obj X).M v))) ∧
    (∀ v, (E.specialize u c).inv.app X (gen a X.M v) =
      changeScalars f hb (Φ.obj X).M (u.inv.app X (gen E.left X.M v))) := by
  have he := (E.universal T a b c).unique ⟨hf, hj, ha, hb⟩ (E.toTest_spec c)
  subst f
  exact ⟨pull_gen _ _ _ u X, pull_inv_gen _ _ _ u X⟩

/-- Both directions commute with arbitrary changes of test. -/
public theorem specialize_change (E : MixedTest F G p)
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left)
    (c : Endpoints T F G a b) (c' : Endpoints U F G a' b') (f : T.B →+* U.B)
    (hf : DeltaRing.IsDeltaMap p f) (hj : T.J ≤ U.J.comap f)
    (ha : f.comp a = a') (hb : f.comp b = b') (X : QObj F) :
    (∀ v, (E.specialize u c').hom.app X (gen b' (Φ.obj X).M v) =
      changeScalars f ha X.M ((E.specialize u c).hom.app X (gen b (Φ.obj X).M v))) ∧
    (∀ v, (E.specialize u c').inv.app X (gen a' X.M v) =
      changeScalars f hb (Φ.obj X).M ((E.specialize u c).inv.app X (gen a X.M v))) := by
  obtain ⟨hd, hi, hl, hr⟩ := E.toTest_spec c
  have h := E.specialize_gen u c _ hd hi hl hr X
  have h' := E.specialize_gen u c' (f.comp (E.toTest c)) (hf.comp hd)
    (fun _ hx => hj (hi hx)) (by rw [RingHom.comp_assoc, hl, ha])
    (by rw [RingHom.comp_assoc, hr, hb]) X
  constructor
  · intro v
    rw [h'.1, h.1]
    exact changeScalars_comp _ _ hl ha _ _ _
  · intro v
    rw [h'.2, h.2]
    exact changeScalars_comp _ _ hr hb _ _ _

/-- The two generator identities to check on the universal test. Each shift
uses the unique endomorphism of the test with the shifted endpoints. -/
@[expose] public def Dilation (E : MixedTest F G p)
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left) :
    Prop :=
  ∀ X : QObj F,
    (∀ (j : Fin e) (v : (Φ.obj X).M),
      (E.specialize u (shift_right E.endpoints j)).hom.app X
        (gen (E.right.comp (G.lift.shift j).toRingHom) (Φ.obj X).M v) =
      u.hom.app X (gen E.right (Φ.obj X).M ((Φ.obj X).conn.dilation j v))) ∧
    (∀ (i : Fin d) (v : X.M),
      (E.specialize u (shift_left E.endpoints i)).inv.app X
        (gen (E.left.comp (F.lift.shift i).toRingHom) X.M v) =
      u.inv.app X (gen E.left X.M (X.conn.dilation i v)))

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. The two universal
dilation identities propagate to all mixed tests. -/
public theorem specialize_dilation (E : MixedTest F G p)
    {u : (Φ ⋙ QObj.forget G) ⋙ extendScalars E.right ≅ QObj.forget F ⋙ extendScalars E.left}
    (hu : E.Dilation u) (c : Endpoints T F G a b) (X : QObj F) :
    (∀ j (c' : Endpoints T F G a (b.comp (G.lift.shift j).toRingHom)) (v : (Φ.obj X).M),
      (E.specialize u c').hom.app X (gen (b.comp (G.lift.shift j).toRingHom) (Φ.obj X).M v) =
      (E.specialize u c).hom.app X (gen b (Φ.obj X).M ((Φ.obj X).conn.dilation j v))) ∧
    (∀ i (c' : Endpoints T F G (a.comp (F.lift.shift i).toRingHom) b) (v : X.M),
      (E.specialize u c').inv.app X (gen (a.comp (F.lift.shift i).toRingHom) X.M v) =
      (E.specialize u c).inv.app X (gen a X.M (X.conn.dilation i v))) := by
  obtain ⟨hd, hi, hl, hr⟩ := E.toTest_spec c
  have he := E.specialize_gen u c _ hd hi hl hr X
  constructor
  · intro j c' v
    have h := E.specialize_change u (shift_right E.endpoints j) c' _ hd hi hl
      (by rw [← RingHom.comp_assoc, hr]) X
    rw [h.1, (hu X).1, he.1]
  · intro i c' v
    have h := E.specialize_change u (shift_left E.endpoints i) c' _ hd hi
      (by rw [← RingHom.comp_assoc, hl]) hr X
    rw [h.2, (hu X).2, he.2]

end Maps

end MixedTest
end Masullo.ADII.Scholze
