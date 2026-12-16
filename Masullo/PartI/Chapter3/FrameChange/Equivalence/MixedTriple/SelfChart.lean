module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.PDCharts
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal

/-! Complete I.3.5.7.1. The repeated-frame envelope maps to every
test with a toric point of that frame. Its ordinary specialization
factors through an integral test at every precision. -/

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


namespace MixedTest

/-- The ordinary diagonal of the repeated-frame envelope is integral
even when m ≥ p. The repeated toric point is essential here. -/
public theorem self_integral (A : MixedTest H H p) (m : ℕ) (z : A.test.B) :
    ∃ y, A.diagonal m z = ι(R, m, p) y := by
  obtain ⟨T, a, c, g, _, ha, _, hg⟩ := exists_self_diagonal_test H p m
  obtain ⟨f, ⟨_, _, _, _, h⟩, _⟩ :=
    A.diagonal_factor m T a a c g ha ha (N := 0) (by simpa only [pow_zero, one_mul])
  rw [← h]
  exact hg (f z)

/-- The repeated-frame chart is labelled by its first endpoint. -/
@[expose] public def chart (A : MixedTest H H p) : PDChart R p :=
  ⟨A.test, A.left, A.endpoints.first⟩

end MixedTest

namespace MixedTriple

variable (E : MixedTriple F G H p) (A : MixedTest H H p)

/-- Both endpoints of the repeated-frame envelope evaluate at c. -/
public theorem cc : Endpoints E.test H H E.right E.right :=
  ⟨E.bc.second, E.bc.second, fun _ => by rw [sub_self]; exact Ideal.zero_mem _, E.bc.y, E.bc.y⟩

/-- Label the triple by its last endpoint. -/
@[expose] public def chart : PDChart R p := ⟨E.test, E.right, E.bc.second⟩

/-- The morphism of labelled q-PD charts realizing the last restriction. -/
@[expose] public def fromLast : A.chart ⟶ E.chart := by
  obtain ⟨hd, hi, hl, _⟩ := A.toTest_spec E.cc
  refine ⟨A.toTest E.cc, hd, hi, ?_, ?_⟩
  · exact (congrArg (A.toTest E.cc) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans E.bc.second)
  · intro x
    change A.toTest E.cc (A.left x) - E.right x ∈ E.test.J
    rw [← RingHom.comp_apply, hl, sub_self]
    exact Ideal.zero_mem _

/-- All elements of the repeated-frame chart restrict integrally on
the triple diagonal. The triple itself can have denominators. -/
public theorem integral_fromLast (m : ℕ) (z : A.test.B) :
    ∃ y, E.diagonal m ((E.fromLast A).map z) = ι(R, m, p) y := by
  change ∃ y, ((E.diagonal m).comp (A.toTest E.cc)) z = ι(R, m, p) y
  rw [E.diagonal_pair m A E.cc (E.diagonal_spec m).2.2.1 (E.diagonal_spec m).2.2.1]
  exact A.self_integral m z

end MixedTriple
end Masullo.ADII.Scholze
