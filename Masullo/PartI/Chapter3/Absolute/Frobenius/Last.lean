module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.EnvelopeFrobenius
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Cochains

/-! Frobenius along the last arrow of the affine comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Masullo.ADII.Affine PrimeAction
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- Paper: Proposition I.3.5.2.2, p. 101. On a normalized cochain represented
by a single fractional p-component, the last arrow of (I.3.2.4.1) followed
by completed Frobenius applies the toric operation to that component. -/
theorem envelopeFrobenius_lastArrow (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R]
    [Algebra S R] (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (n : ℕ) (x : normalizedCoeff U.cech n) :
    let B := U.blocks n
    let y := (lastArrow U A φ).f n
      (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x)
    let z := (normalizeMap (toCompletedCommon p A)).f n y
    ∀ t : B.Ef B.J p, x.val = includeAt B p t →
      (((envelopeFrobenius p).normalizedMap A).f n z).val =
        (toCompletedCommon p A).app ⦋n⦌
          ((liftMap U A φ).app ⦋n⦌ (includeAt B p (action B.toAmbient B.J p t))) := by
  intro B y z t ht
  have hy := (lastArrow_apply_val U A φ n x).trans
    (congrArg ((liftMap U A φ).app ⦋n⦌) ht)
  have hz := (normalizeMap_apply_val (toCompletedCommon p A) n y).trans
    (congrArg ((toCompletedCommon p A).app ⦋n⦌) hy)
  exact ((envelopeFrobenius p).normalizedMap_apply_val A n z).trans
    ((congrArg ((envelopeFrobenius p).phi A ⦋n⦌) hz).trans
      (envelopeFrobenius_lift p U A φ ⦋n⦌ t))

end Masullo.ADII.Scholze
