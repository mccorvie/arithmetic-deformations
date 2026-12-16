module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Permutation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Descent
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap

/-! Complete I.3.5.6.1 and I.3.5.7, pp. 110–115. The integral calculation on
a triple of reordered frames is valid even for p = 2 and m ≥ 2. The claim
only concerns the coefficients of the module comparison. -/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open CategoryTheory ModuleCat MixedTest QObj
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

variable (E : MixedTriple F G H p)

/-- If the comparison lifts integrally in the third module, every
coefficient on the mixed triple has exactly the diagonal value of the
corresponding coefficient of the lift. -/
public theorem coefficient_of_lift (P : CanonicalFrameChange F G)
    (Q : CanonicalFrameChange G H) (T : CanonicalFrameChange F H)
    (X : QObj F) {m : ℕ} (hm : 0 < m)
    (x : (Q.equiv.functor.obj (P.equiv.functor.obj X)).M)
    (y : (T.equiv.functor.obj X).M)
    (hy : T.precIso m X (precOf m y) =
      P.precIso m X (Q.precIso m (P.equiv.functor.obj X) (precOf m x)))
    (l : (T.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) :
    E.diagonal m (E.coefficient P Q T X x l) = r(R, m, p) (l y) := by
  let Z := (T.equiv.functor.obj X).M
  have hc := E.comparison_diagonal P Q T hm X x
  dsimp only at hc
  rw [← hy, LinearEquiv.symm_apply_apply, overlap_gen] at hc
  exact (coordinate_change E.right Z l _ (E.diagonal_spec m).2.2.1
    ((E.comparison P Q T).hom.app X
      (gen E.right (Q.equiv.functor.obj (P.equiv.functor.obj X)).M x))).symm.trans
    ((congrArg (coordinate r(R, m, p) Z l) hc).trans (coordinate_gen _ Z l y))

/-- Integral diagonal evaluation at all primes, including two, on every
comparison coefficient of three reordered frames. -/
public theorem permutation_integral (u : FramePermutation F G) (v : FramePermutation G H)
    (w : FramePermutation F H) (X : QObj F) {m : ℕ} (hm : 0 < m)
    (x : (v.canonical.equiv.functor.obj (u.canonical.equiv.functor.obj X)).M)
    (l : (w.canonical.equiv.functor.obj X).M →ₗ[Ah(R)] Ah(R)) :
    ∃ a, E.diagonal m (E.coefficient u.canonical v.canonical w.canonical X x l) =
      ι(R, m, p) a := by
  obtain ⟨y, hy⟩ := u.integral v w X m x
  exact ⟨π(R, m, p) (l y), E.coefficient_of_lift _ _ _ X hm x y hy l⟩

end Masullo.ADII.Scholze.MixedTriple
