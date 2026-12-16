module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.FrameEvaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.CartesianDescent

/-! Complete I.3.5.7.1. Comparing integral evaluation functors through
one triple, at a common precision, on arbitrary cartesian modules. -/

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

private def viaTest {K : Type*} [Category* K] {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] {Γ : K ⥤ ModuleCat.{0} A} {Ω : K ⥤ ModuleCat.{0} B}
    {f : A →+* B} {g : B →+* C} {h : A →+* C}
    (ρ : Γ ⋙ extendScalars f ≅ Ω) (he : g.comp f = h) :
    Γ ⋙ extendScalars h ≅ Ω ⋙ extendScalars g := by
  subst h
  exact Functor.isoWhiskerLeft Γ (extendScalarsComp f g) ≪≫
    (Functor.associator Γ _ _).symm ≪≫ Functor.isoWhiskerRight ρ _

section Endpoint

variable {i : ℕ} {D : ZFrame i R} (A : MixedTest D D p)
    {u : Ah(R) →+* E.test.B}

/-- The labelled morphism from a repeated-frame chart to the triple. -/
@[expose] public def fromPoint (hu : Endpoints E.test D D u u)
    (hJ : ∀ a, u a - E.right a ∈ E.test.J) : A.chart ⟶ E.chart := by
  obtain ⟨hd, hi, hl, _⟩ := A.toTest_spec hu
  refine ⟨A.toTest hu, hd, hi, ?_, ?_⟩
  · exact (congrArg (A.toTest hu) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans hu.first)
  · intro x
    change A.toTest hu (A.left x) - E.right x ∈ E.test.J
    rw [← RingHom.comp_apply, hl]
    exact hJ x

/-- A frame evaluated over its completed precision ring recovers the
common triple evaluation after extension to the rational overlap. -/
public def toOverlap (m : ℕ) (hu : Endpoints E.test D D u u)
    (hJ : ∀ a, u a - E.right a ∈ E.test.J)
    (h : (E.diagonal m).comp u = r(R, m, p)) :
    A.frameEvaluation m ⋙ extendScalars ι(R, m, p) ≅ E.evalTriple ⋙ extendScalars (E.diagonal m) :=
  A.frameEvaluation_open m ≪≫ viaTest (PDChart.restriction (E.fromPoint A hu hJ))
    (E.diagonal_pair m A hu h h)

end Endpoint

/-- At one precision on a single triple all three integral evaluations
admit a common comparison. No relation between m and p is needed. -/
public theorem shared_evaluation (A : MixedTest F F p) (B : MixedTest G G p)
    (D : MixedTest H H p) (m : ℕ) :
    let Γ := E.evalTriple ⋙ extendScalars (E.diagonal m)
    Nonempty (A.frameEvaluation m ⋙ extendScalars ι(R, m, p) ≅ Γ) ∧
      Nonempty (B.frameEvaluation m ⋙ extendScalars ι(R, m, p) ≅ Γ) ∧
      Nonempty (D.frameEvaluation m ⋙ extendScalars ι(R, m, p) ≅ Γ) := by
  have aa : Endpoints E.test F F E.left E.left :=
    ⟨E.ab.first, E.ab.first, fun _ => by rw [sub_self]; exact Ideal.zero_mem _, E.ab.x, E.ab.x⟩
  have bb : Endpoints E.test G G E.middle E.middle :=
    ⟨E.bc.first, E.bc.first, fun _ => by rw [sub_self]; exact Ideal.zero_mem _, E.bc.x, E.bc.x⟩
  exact ⟨⟨E.toOverlap A m aa E.ac.agree (E.diagonal_spec m).1⟩,
    ⟨E.toOverlap B m bb E.bc.agree (E.diagonal_spec m).2.1⟩,
    ⟨E.toOverlap D m E.cc E.cc.agree (E.diagonal_spec m).2.2.1⟩⟩

end MixedTriple
end Masullo.ADII.Scholze
