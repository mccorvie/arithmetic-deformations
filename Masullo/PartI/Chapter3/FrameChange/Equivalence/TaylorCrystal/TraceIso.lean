module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ReduceDiagonal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GluedFunctor
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartCompares

/-! Complete I.3.5.7. Lift the patched comparison on each mixed test to an integral isomorphism. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))


namespace Glued
open QObj
variable {d e : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (G : ZFrame e R)
  (p : ℕ) [Fact p.Prime]
local notation "B" => mixedTest F G p
local notation "D" => mixedTriple F F G p
local notation "A" => mixedTest G G p
local notation "E" => mixedTriple F G G p
local notation "H" => Classical.choice (chart_exists (p := p) G)

theorem trace_exists (X : QObj F) (v : X.M) :
    ∃ y : (system p X).single H A E, ∀ m,
      traceSection H X B D A E m y = (D).overlap m X.M (change G X m (precOf m v)) := by
  let x := fun m => change G X m (precOf m v)
  apply ExistsUnique.exists
  apply trace_limit H X B D A E (fun m => (D).overlap m X.M (x m))
  · intro m
    let f := (ordinary_one X B D H A E).choose
    obtain ⟨y,hy⟩ := (matrix_range B X D H A E f m (x m)).mp ((patched G X).generator m v p)
    exact ⟨y,hy.symm⟩
  · intro m y hy
    exact reduce_diagonal H X B D A E m (x (m+1)) (x m) ((patched G X).2.2.2 m v) y hy

theorem trace_iso (X : QObj F) :
    ∃ k : (extendScalars (H).a).obj ((transport F G).obj X).M ≅ (system p X).single H A E,
      ∀ m (v : ((transport F G).obj X).M),
        (D).overlap m X.M (change G X m (precOf m v)) =
          traceSection H X B D A E m (k.hom (gen (H).a ((transport F G).obj X).M v)) :=
  lift_identification H X B D A E (change G X) (patched G X).2.1 (trace_exists F G p X)

end Glued
end Masullo.ADII.Scholze.TaylorCrystal
