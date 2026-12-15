module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Common

/-! Frobenius on a toric presentation mapping to the common affine complex. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory Limits Masullo.ADII.Affine PrimeAction
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- Paper: Proposition I.3.5.2.2, p. 101. Frobenius obtained by the compatible
toric operations on finite quotients of the common complex. -/
def envelopeFrobenius (p : Nat.Primes) : Frobenius p := by
  let D : FrobeniusData p := ⟨fun A a => PrimeAction.operation A a p⟩
  refine ⟨D, ?_⟩
  constructor
  · exact fun A {_ _} f x => PrimeAction.operation_simplex A _ p f x
  · exact fun {_ _} f n x => PrimeAction.operation_natural _ n p f x
  · obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
    exact fun A n => PrimeAction.operation_base A n p _ hu
  · exact fun A n => PrimeAction.operation_lift A n p

/-- Paper: Proposition I.3.5.2.2, p. 101. The lift from *any* presentation
to the common object carries the Frobenius on each fractional p-factor
to the completed action. Repeated special-fibre labels are allowed. -/
theorem envelopeFrobenius_lift (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) (a : SimplexCategory) :
    let B := U.blocks a.len
    let j := fun x => (toCompletedCommon p A).app a ((liftMap U A φ).app a (includeAt B p x))
    ∀ x, (envelopeFrobenius p).phi A a (j x) = j (action B.toAmbient B.J p x) := by
  intro B j x
  obtain ⟨i, v, hv, -, hU, -⟩ := exists_liftStage U A φ
  obtain ⟨g, -, hg⟩ := substitution_spec U (stage A i) _ v hv a
  let V := (stage A i).blocks a.len
  let k := fun y => (toCompletedCommon p A).app a
    (((colimit.ι (stages A) i).app a) (includeAt V p y))
  have hj (y : B.Ef B.J p) :
      j y = k ⟨g.localized p y, g.maps_fraction p y⟩ := by
    dsimp only [j]
    rw [hU]
    apply congrArg ((toCompletedCommon p A).app a)
    apply congrArg ((colimit.ι (stages A) i).app a)
    exact (RingHom.congr_fun hg _).trans (includeAt_map _ _ _ g y)
  rw [hj, hj, ← action_map]
  exact operation_on_stage A a p i _

end Masullo.ADII.Scholze
