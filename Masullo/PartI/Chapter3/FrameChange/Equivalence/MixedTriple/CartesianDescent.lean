module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.ChartDescent

/-! Complete I.3.5.7.1. Compute the last integral restriction of the
crystal independently of all chosen comparison witnesses. -/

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

variable (A : MixedTest H H p)

/-- Evaluation on the integral triple as modules over its test ring. -/
@[expose] public def evalTriple :
    (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory ⥤ ModuleCat.{0} E.test.B :=
  E.chart.evaluation

/-- Paper: Complete (I.3.5.7.1)–(I.3.5.7.2), p. 112. Evaluate a
crystal on the repeated last frame and restrict it to the triple.
The result is expressed in the coordinates of an integral lattice. -/
@[expose] public def last {M : ModuleCat.{0} Ah(R)}
    {U : (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory}
    (i : (extendScalars A.left).obj M ≅ A.chart.evaluation.obj U) :
    (extendScalars E.right).obj M ≅ E.evalTriple.obj U :=
  atTest (PDChart.restriction (E.fromLast A)) (A.toTest_spec E.cc).2.2.1 i

/-- Both coordinates on the last frame are compared before passing
to the triple or taking an ordinary diagonal. -/
public theorem last_restriction {M N : ModuleCat.{0} Ah(R)}
    {U : (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory}
    (iw : (extendScalars A.left).obj M ≅ A.chart.evaluation.obj U)
    (iz : (extendScalars A.left).obj N ≅ A.chart.evaluation.obj U) (v : M) :
    (E.last A iw).hom (gen E.right M v) =
      (E.last A iz).hom (changeScalars (A.toTest E.cc) (A.toTest_spec E.cc).2.2.1
        N ((iw.hom ≫ iz.inv) (gen A.left M v))) := by
  have h := atTest_change (PDChart.restriction (E.fromLast A))
    (A.toTest_spec E.cc).2.2.1 iw (gen A.left M v)
  have h' := atTest_change (PDChart.restriction (E.fromLast A))
    (A.toTest_spec E.cc).2.2.1 iz ((iw.hom ≫ iz.inv) (gen A.left M v))
  have he : changeScalars (E.fromLast A).map (A.toTest_spec E.cc).2.2.1 M
      (gen A.left M v) = gen E.right M v := push_gen _ _ M v
  rw [he] at h
  erw [ModuleCat.comp_apply iw.hom iz.inv, Iso.inv_hom_id_apply] at h'
  exact h.trans h'.symm

/-- Paper: Complete I.3.5.7, pp. 112–115. A common cartesian
evaluation is enough for the three comparisons. The first two modules
are identified over the triple and the last two over the repeated
last-frame chart. All ordinary comparisons are tested on generators.
No compatibility is assumed between independently chosen witnesses
for the field `CanonicalFrameChange.mixed`. -/
@[expose] public def CartesianComparison (m : ℕ) (X : QObj F) : Prop :=
  ∃ (U : (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory)
    (ia : (extendScalars E.left).obj X.M ≅ E.evalTriple.obj U)
    (ib : (extendScalars E.middle).obj (P.equiv.functor.obj X).M ≅ E.evalTriple.obj U)
    (iw : (extendScalars A.left).obj
      (Q.equiv.functor.obj (P.equiv.functor.obj X)).M ≅ A.chart.evaluation.obj U)
    (iz : (extendScalars A.left).obj (T.equiv.functor.obj X).M ≅ A.chart.evaluation.obj U),
    (∀ x : (P.equiv.functor.obj X).M, changeScalars (E.diagonal m) (E.diagonal_spec m).1
      X.M (ia.inv (ib.hom (gen E.middle _ x))) = E.overlap m X.M (P.precIso m X (QObj.precOf m x))) ∧
    (∀ x : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M,
      changeScalars (E.diagonal m) (E.diagonal_spec m).2.1 (P.equiv.functor.obj X).M
        (ib.inv ((E.last A iw).hom (gen E.right _ x))) =
        E.overlap m (P.equiv.functor.obj X).M (Q.precIso m (P.equiv.functor.obj X) (QObj.precOf m x))) ∧
    (∀ x : (T.equiv.functor.obj X).M, changeScalars (E.diagonal m) (E.diagonal_spec m).1
      X.M (ia.inv ((E.last A iz).hom (gen E.right _ x))) =
        E.overlap m X.M (T.precIso m X (QObj.precOf m x)))

/-- A common cartesian evaluation forces diagonal integrality of all
coefficients of the canonical comparison on the mixed triple. -/
public theorem integral_of_cartesian {m : ℕ} (hm : 0 < m) (X : QObj F)
    (h : E.CartesianComparison P Q T A m X)
    (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) :
    ∃ y, E.diagonal m (E.coefficient P Q T X v l) = ι(R, m, p) y := by
  obtain ⟨U, ia, ib, iw, iz, hu, hs, ht⟩ := h
  refine E.diagonal_of_representative P Q T hm X A v l (ib.hom ≫ ia.inv)
    ((E.last A iw).hom ≫ ib.inv) ((E.last A iz).hom ≫ ia.inv) hu hs ht
    ((iw.hom ≫ iz.inv) (gen A.left _ v)) ?_
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  exact congrArg ia.inv (E.last_restriction A iw iz v)

end MixedTriple

/-- Integral composition from ordinary comparisons of a cartesian
module, using only the p-adic factors at primes p ≤ m. This is the
input to `exists_frameChange_cocycle_of_integral`. -/
public theorem CanonicalFrameChange.comp_integral_of_cartesian
    (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
    (T : CanonicalFrameChange F H)
    (h : ∀ (m : ℕ), 2 ≤ m → ∀ (p : ℕ) [Fact p.Prime], p ≤ m → ∀ X : QObj F,
      (mixedTriple F G H p).CartesianComparison P Q T (mixedTest H H p) m X)
    (X : QObj F) (m : ℕ) (v : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M) :
    ∃ w : (T.equiv.functor.obj X).M, T.precIso m X (QObj.precOf m w) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (QObj.precOf m v)) := by
  apply (P.comp_integral_iff_mixed Q T X m v).mpr
  intro hm p hp hpm
  exact (mixedTriple F G H p).integral_of_cartesian P Q T (mixedTest H H p) (by omega) X
    (h m hm p hpm X) v

end Masullo.ADII.Scholze
