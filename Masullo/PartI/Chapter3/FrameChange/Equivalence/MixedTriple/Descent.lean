module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coordinates
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Invariant

/-! ADII v1 Theorem 9.4.1, pp. 30–32, Complete §I.3.5.7, pp. 112–115.
For descent it suffices to test scalar functions invariant under the
independent dilations of the first and middle frames. A finite congruence
on the integral envelope suffices for the test at each h-precision.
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

variable (E : MixedTriple F G H p)

/-- Invariance with respect to both auxiliary lifts. -/
@[expose] public def Fixed (z : E.test.B) : Prop :=
  (∀ i, E.moveLeft i z = z) ∧ (∀ j, E.moveMiddle j z = z)

/-- An integral descent condition on scalars, independent of modules,
connections and the choices of change of frame. -/
@[expose] public def Descends (m : ℕ) : Prop :=
  ∀ z : E.test.B, E.Fixed z → ∃ y, E.diagonal m z = ι(R, m, p) y

/-- At precision one every element of the triple envelope evaluates
integrally at every prime. -/
public theorem integral_one (z : E.test.B) : ∃ y, E.diagonal 1 z = ι(R, 1, p) y := by
  simpa only [Nat.sub_self, mul_zero, pow_zero, one_mul] using (E.diagonal_spec 1).2.2.2.2 z

private theorem bound_congr {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (g : A →+* C) (i : B →+* C) (p m n : ℕ) {q z w : A}
    (hb : ∀ x, ∃ y, (p : C) ^ n * g x = i y) (hz : g ((q - 1) ^ m) = 0)
    (hw : ∃ y, g w = i y) (he : z - w ∈ pI(p, A) ^ n ⊔ Ideal.span {q - 1} ^ m) :
    ∃ y, g z = i y := by
  obtain ⟨u, hu, t, ht, he⟩ := Submodule.mem_sup.mp he
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu ht
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := ht
  obtain ⟨v, hv⟩ := hw
  obtain ⟨y, hy⟩ := hb x
  refine ⟨y + v, ?_⟩
  rw [← sub_add_cancel z w, ← he, map_add, map_add, map_mul, map_pow, map_natCast, hy,
    map_mul, hz, zero_mul, add_zero, hv, map_add]

/-- A single finite congruence suffices at each order. The error is
allowed to be in the sum of the indicated powers, and the approximant
comes from the third lift alone. -/
public theorem integral_of_congr {m : ℕ} {z : E.test.B} (v : Ah(R))
    (hv : z - E.right v ∈ pI(p, E.test.B) ^ (2 * (m - 1)) ⊔
      Ideal.span {E.test.q - 1} ^ m) :
    ∃ y, E.diagonal m z = ι(R, m, p) y := by
  have hz : E.diagonal m ((E.test.q - 1) ^ m) = 0 := by
    let a := algebraMap S Ah(R) h
    have ha : E.right a = E.test.q - 1 := by
      change E.right (algebraMap S Ah(R) (Polynomial.X - 1)) = E.test.q - 1
      rw [map_sub, map_one, map_sub, map_one, E.bc.second]
    have hπ : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m) (a ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
    rw [← ha, ← map_pow, ← RingHom.comp_apply, (E.diagonal_spec m).2.2.1, RingHom.comp_apply,
      RingHom.comp_apply, hπ, map_zero, map_zero]
  exact bound_congr (E.diagonal m) ι(R, m, p) p m _ (E.diagonal_spec m).2.2.2.2 hz
    ⟨π(R, m, p) v, RingHom.congr_fun (E.diagonal_spec m).2.2.1 v⟩ hv

/-- A purely integral sufficient criterion for scalar descent.
In particular no ordinary diagonal map into the lattice is required. -/
public theorem descends_of_congr (m : ℕ) (h : ∀ z : E.test.B, E.Fixed z →
    ∃ v : Ah(R), z - E.right v ∈ pI(p, E.test.B) ^ (2 * (m - 1)) ⊔
      Ideal.span {E.test.q - 1} ^ m) : E.Descends m := by
  intro z hz
  obtain ⟨v, hv⟩ := h z hz
  exact E.integral_of_congr v hv

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H) (X : QObj F)

/-- Scalar coefficients of the integral map from the twice-changed
module to the directly changed module, before diagonal evaluation. -/
@[expose] public def coefficient
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) : E.test.B :=
  coordinate E.right (T.equiv.functor.obj X).M l
    ((E.comparison P Q T).hom.app X (gen E.right (Q.equiv.functor.obj (P.equiv.functor.obj X)).M v))

/-- The comparison coefficients belong to the simultaneous fixed ring. -/
public theorem coefficient_fixed (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) :
    E.Fixed (E.coefficient P Q T X v l) := by
  let Z := (T.equiv.functor.obj X).M
  let x := (E.comparison P Q T).hom.app X (gen E.right
    (Q.equiv.functor.obj (P.equiv.functor.obj X)).M v)
  constructor
  · intro i
    exact (coordinate_change E.right Z l (E.moveLeft i) (E.moves_right.1 i) x).symm.trans
      (congrArg (coordinate E.right Z l) (E.fixed_left P Q T X i v))
  · intro j
    exact (coordinate_change E.right Z l (E.moveMiddle j) (E.moves_right.2 j) x).symm.trans
      (congrArg (coordinate E.right Z l) (E.fixed_middle P Q T X j v))

end MixedTriple
end Masullo.ADII.Scholze
