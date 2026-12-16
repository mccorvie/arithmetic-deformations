module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateRange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartReduction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ActualHorizontal

/-! Complete I.3.5.7. Stability of the ordinary integral comparison lattice
under the transported Jackson operators, at every prime and precision. -/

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
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  (X : QObj F) (D : MixedTriple F F G p) (H : Chart G p)
  (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj
local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)

/-- A localized section passes the integral matrix test exactly when
its specialization is represented by a section of the target chart. -/
theorem matrix_range (f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M)
    (m : ℕ) (x : precTensor R m X.M) :
    inverseMatrix B (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f) m
      ((D.openAlg m).toLinearMap.rTensor X.M x) ∈
      LinearMap.range ((j(R,m,p)).toLinearMap.rTensor X.M) ↔
    ∃ y : V, D.overlap m X.M x =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (η y) := by
  obtain ⟨t,ht,hs,he⟩ := chart_reduction H B A m
  have hb := backward_range (lattice_structure R m p) (structure_eq R m p)
    j(R,m,p) rfl (evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1
      (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f))
    ((D.openAlg m).toLinearMap.rTensor X.M x)
  exact hb.trans (coordinates_range (H.right_spec B).2 (mixedIso X B D H A E) f
    t ht ι(R,m,p) rfl (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1
    he hs (D.overlap m X.M x))

/-- Paper: Complete I.3.5.7, pp. 112–114. The target Jackson operator
preserves the comparison lattice at every finite order. -/
theorem integral_horizontal (f : (system p X).single H A E ≅ (extendScalars H.a).obj X.M)
    (m : ℕ) (j : Fin e) (x : precTensor R m X.M)
    (hx : inverseMatrix B (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f) m
      ((D.openAlg m).toLinearMap.rTensor X.M x) ∈
      LinearMap.range ((j(R,m,p)).toLinearMap.rTensor X.M)) :
    inverseMatrix B (inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) f) m
      ((D.openAlg m).toLinearMap.rTensor X.M
      (((precBaseChange F m X).changeFrame G).D j x)) ∈
      LinearMap.range ((j(R,m,p)).toLinearMap.rTensor X.M) := by
  obtain ⟨y,hy⟩ := (matrix_range B X D H A E f m x).mp hx
  exact (matrix_range B X D H A E f m _).mpr
    ⟨_,overlap_horizontal B X D H A E m j x y hy⟩

end Masullo.ADII.Scholze.TaylorCrystal
