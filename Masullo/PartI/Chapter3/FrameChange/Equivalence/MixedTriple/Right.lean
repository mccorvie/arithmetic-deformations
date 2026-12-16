module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Descent
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! ADII Theorem 9.4.1, pp. 28–32, Complete I.3.5.6.1 and §I.3.5.7,
pp. 110–115. An integral route to the arithmetic diagonal from the
crystal restrictions. It only asks for preimages in the completed
module at c, before restricting the triple to any ordinary jet.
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
local notation "j(" R "," p ")" => algebraMap Ah(R) pc(p, Ah(R))

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace MixedTriple

variable (E : MixedTriple F G H p)

private theorem right_continuous : (pI(p, Ah(R))).map E.right ≤ pI(p, E.test.B) := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The third endpoint on the p-completed lift. -/
public def completedRight : pc(p, Ah(R)) →+* E.test.B :=
  have := MixedTest.test_complete_p E.test
  AdicCompletion.liftOfComplete E.right E.right_continuous

/-- Restriction of the completed endpoint. -/
public theorem completedRight_spec : E.completedRight.comp j(R, p) = E.right := by
  have := MixedTest.test_complete_p E.test
  exact RingHom.ext (AdicCompletion.liftOfComplete_algebraMap E.right E.right_continuous)

private theorem lift_approx {A B : Type} [CommRing A] [CommRing B]
    (p : ℕ) (f : A →+* B) (g : pc(p, A) →+* B) (he : g.comp (algebraMap A _) = f)
    (n : ℕ) (z : pc(p, A)) : ∃ a : A, g z - f a ∈ pI(p, B) ^ n := by
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : A)) n z
  have h := Ideal.mem_map_of_mem g ha
  rw [map_sub, ← RingHom.comp_apply g, he, Ideal.map_map, he, Ideal.map_pow,
    Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact ⟨a, h⟩

/-- Density at the third endpoint in the integral test. -/
public theorem completedRight_approx (n : ℕ) (z : pc(p, Ah(R))) :
    ∃ a : Ah(R), E.completedRight z - E.right a ∈ pI(p, E.test.B) ^ n :=
  lift_approx p E.right E.completedRight E.completedRight_spec n z

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete (I.3.5.7.2), p. 112. A sufficient descent condition
on the actual integral triple. For every generator the composite of the
two restrictions comes from the completed third module via the direct
restriction. There is no requirement on how preimages are chosen. -/
@[expose] public def RightDescent : Prop :=
  ∀ (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M),
    let Z := T.equiv.functor.obj X
    let W := Q.equiv.functor.obj (P.equiv.functor.obj X)
    ∃ w : (extendScalars j(R, p)).obj Z.M,
      (P.tested E.ab).hom.app X ((Q.tested E.bc).hom.app (P.equiv.functor.obj X)
        (gen E.right W.M v)) =
      (T.tested E.ac).hom.app X
        (changeScalars E.completedRight E.completedRight_spec Z.M w)

/-- The integral triangle implies the coefficient congruences for all
powers of p, without choosing a basis or using a rational specialization. -/
public theorem coefficient_approx (hd : E.RightDescent P Q T)
    (X : QObj F) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) (n : ℕ) :
    ∃ a : Ah(R), E.coefficient P Q T X v l - E.right a ∈ pI(p, E.test.B) ^ n := by
  obtain ⟨w, hw⟩ := hd X v
  let Z := T.equiv.functor.obj X
  let W := Q.equiv.functor.obj (P.equiv.functor.obj X)
  let z := changeScalars E.completedRight E.completedRight_spec Z.M w
  have he : (E.comparison P Q T).hom.app X (gen E.right W.M v) = z := by
    rw [E.comparison_apply, hw]
    exact congrArg (fun k => k z) ((T.tested E.ac).app X).hom_inv_id
  have hc : E.coefficient P Q T X v l =
      E.completedRight (coordinate j(R, p) Z.M l w) := by
    rw [coefficient, he]
    exact coordinate_change _ _ _ _ E.completedRight_spec _
  rw [hc]
  exact E.completedRight_approx n _

end MixedTriple
end Masullo.ADII.Scholze
