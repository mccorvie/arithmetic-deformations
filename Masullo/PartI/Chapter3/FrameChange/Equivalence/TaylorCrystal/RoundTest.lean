module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CancelShift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorDiagonal

/-! Complete I.3.5.7. The two opposite comparisons give an invariant section with the prescribed open values. -/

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


namespace RoundTrip
open QObj
variable {d e : ℕ} {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {Φ : QObj F ⥤ QObj G} {Ψ : QObj G ⥤ QObj F}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {c : ∀ m (Y : QObj G), precTensor R m (Ψ.obj Y).M ≃ₗ[Bm(R,m)] precTensor R m Y.M}
  {u : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}
  {v : ∀ Y : QObj G, (Ψ.obj Y).M ≃ₗ[Ah(R)] Y.M}

open TensorSection
variable {p : ℕ} [Fact p.Prime] {B : MixedTest G F p}
  {D : MixedTriple G G F p} {D' : MixedTriple F F G p}
  (U : Witness Φ b (exchange B) D') (W : Witness Ψ c B D)
  (X : QObj F) (z : (Ψ.obj (Φ.obj X)).M)

/-- The representative over the pair, obtained by applying the two comparisons. -/
@[expose] def sectionValue : (extendScalars B.right).obj X.M :=
  (U.iso X).hom (W.put (Φ.obj X) z)

theorem fixed : PairInvariant.Fixed B X.M (sectionValue U W X z) := by
  intro i
  apply cancel_shift B.left B.right (leftShift B i).map (leftShift_right B i)
    X.M (Φ.obj X).M (Ψ.obj (Φ.obj X)).M (W.iso (Φ.obj X)) (U.iso X)
    ((Φ.obj X).conn.dilation i) (W.left (Φ.obj X) i) _ z
  intro y
  exact (along_equal B.right B.right (exchange_sigma B i).symm (leftShift_right B i)
    (sigma_left (exchange B) i) X.M _).trans (U.right X i y)

theorem diagonal (m : ℕ) :
    moved B.right (B.diagonal m) (B.diagonal_spec m).2.1 X.M (sectionValue U W X z) =
      D.overlap m X.M (b m X (c m (Φ.obj X) (precOf m z))) := by
  let s := (exchange B).diagonal m
  have ha := ((exchange B).diagonal_spec m).1
  have hb := ((exchange B).diagonal_spec m).2.1
  have eq : moved (exchange B).right s hb (Φ.obj X).M (W.put (Φ.obj X) z) =
      D'.overlap m (Φ.obj X).M (c m (Φ.obj X) (precOf m z)) := by
    exact (along_equal B.left _ (exchange_diagonal B m) hb (B.diagonal_spec m).1 _ _).trans
      ((W.diag (Φ.obj X) m z).trans (overlap_independent D D' _ _ _))
  refine (along_equal B.right _ (exchange_diagonal B m).symm (B.diagonal_spec m).2.1 ha
    X.M (sectionValue U W X z)).trans ?_
  let f := evaluate s ha hb (U.iso X)
  have h := change_apply s ha hb (U.iso X).hom f.hom (evaluate_gen s ha hb (U.iso X))
    (W.put (Φ.obj X) z)
  exact h.symm.trans ((congrArg f.hom eq).trans ((U.diag_all X m _).trans
    (overlap_independent D D' _ _ _).symm))

end RoundTrip
end Masullo.ADII.Scholze.TaylorCrystal
