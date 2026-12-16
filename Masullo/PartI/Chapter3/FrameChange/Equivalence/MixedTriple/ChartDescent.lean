module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.SelfChart
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple

/-! Complete I.3.5.7.1, pp. 112–115. Comparing restriction maps
through a shared crystal requires agreement with the chosen mixed
witnesses only on the ordinary overlap. -/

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
open CrystalEvaluation

variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

section Pair
variable {i j : ℕ} {D : ZFrame i R} {D' : ZFrame j R} (U : CanonicalFrameChange D D')
  {a b : Ah(R) →+* E.test.B} (ab : Endpoints E.test D D' a b)

/-- Propagation of the ordinary comparison on generators to all test
vectors for a separately given comparison. -/
public theorem compatible_on_test {m : ℕ} (hm : 0 < m)
    (ha : (E.diagonal m).comp a = r(R, m, p)) (hb : (E.diagonal m).comp b = r(R, m, p))
    (X : QObj D)
    (l : (extendScalars b).obj (U.equiv.functor.obj X).M ⟶ (extendScalars a).obj X.M)
    (hl : ∀ v : (U.equiv.functor.obj X).M,
      changeScalars (E.diagonal m) ha X.M (l (gen b _ v)) =
        E.overlap m X.M (U.precIso m X (QObj.precOf m v)))
    (x : (extendScalars b).obj (U.equiv.functor.obj X).M) :
    (pull (E.diagonal m) ha hb (U.tested ab)).hom.app X
      (changeScalars (E.diagonal m) hb _ x) = changeScalars (E.diagonal m) ha X.M (l x) := by
  apply change_apply
  intro v
  erw [hl, ← E.overlap_gen m (U.equiv.functor.obj X).M v]
  exact (E.diagonal_square U ab hm ha hb X).1 _

end Pair

/-- If the actual restrictions admit a last-chart representative,
every coefficient computed using the independently chosen witnesses
has integral diagonal. -/
public theorem diagonal_of_representative {m : ℕ} (hm : 0 < m) (X : QObj F)
    (A : MixedTest H H p)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R))
    (u : (extendScalars E.middle).obj (P.equiv.functor.obj X).M ⟶ (extendScalars E.left).obj X.M)
    (s : (extendScalars E.right).obj (Q.equiv.functor.obj (P.equiv.functor.obj X)).M ⟶
      (extendScalars E.middle).obj (P.equiv.functor.obj X).M)
    (t : (extendScalars E.right).obj (T.equiv.functor.obj X).M ⟶ (extendScalars E.left).obj X.M)
    (hu : ∀ x : (P.equiv.functor.obj X).M, changeScalars (E.diagonal m) (E.diagonal_spec m).1
      X.M (u (gen E.middle _ x)) = E.overlap m X.M (P.precIso m X (QObj.precOf m x)))
    (hs : ∀ x : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M,
      changeScalars (E.diagonal m) (E.diagonal_spec m).2.1 (P.equiv.functor.obj X).M
        (s (gen E.right _ x)) = E.overlap m (P.equiv.functor.obj X).M
          (Q.precIso m (P.equiv.functor.obj X) (QObj.precOf m x)))
    (ht : ∀ x : (T.equiv.functor.obj X).M, changeScalars (E.diagonal m) (E.diagonal_spec m).1
      X.M (t (gen E.right _ x)) = E.overlap m X.M (T.precIso m X (QObj.precOf m x)))
    (z : (extendScalars A.left).obj (T.equiv.functor.obj X).M)
    (hz : u (s (gen E.right _ v)) = t (changeScalars (A.toTest E.cc)
      (A.toTest_spec E.cc).2.2.1 _ z)) :
    ∃ y, E.diagonal m (E.coefficient P Q T X v l) = ι(R, m, p) y := by
  let Y := P.equiv.functor.obj X
  let M := (Q.equiv.functor.obj Y).M
  let N := (T.equiv.functor.obj X).M
  have ha := (E.diagonal_spec m).1
  have hb := (E.diagonal_spec m).2.1
  have hc := (E.diagonal_spec m).2.2.1
  let w := changeScalars (A.toTest E.cc) (A.toTest_spec E.cc).2.2.1 N z
  let x := gen E.right M v
  have hu' := E.compatible_on_test P E.ab hm ha hb X u hu (s x)
  have hs' := E.compatible_on_test Q E.bc hm hb hc Y s hs x
  have ht' := E.compatible_on_test T E.ac hm ha hc X t ht w
  have hq := (pull_apply _ hb hc (Q.tested E.bc) Y).1 x
  have hp := (pull_apply _ ha hb (P.tested E.ab) X).1 ((Q.tested E.bc).hom.app Y x)
  have hi := (pull_apply _ ha hc (T.tested E.ac) X).2
    ((P.tested E.ab).hom.app X ((Q.tested E.bc).hom.app Y x))
  have hl : changeScalars (E.diagonal m) hc N ((E.comparison P Q T).hom.app X x) =
      changeScalars (E.diagonal m) hc N w := by
    have he : u (s x) = t w := hz
    erw [E.comparison_apply, ← hi, ← hp, ← hq, hs', hu', he, ← ht']
    exact congrArg (fun u => u (changeScalars (E.diagonal m) hc N w))
      ((pull _ ha hc (T.tested E.ac)).app X).hom_inv_id
  erw [coefficient, ← coordinate_change E.right N l _ hc ((E.comparison P Q T).hom.app X x), hl,
    coordinate_change E.right N l _ hc w, coordinate_change A.left N l _ (A.toTest_spec E.cc).2.2.1 z]
  exact E.integral_fromLast A m _

end MixedTriple
end Masullo.ADII.Scholze
