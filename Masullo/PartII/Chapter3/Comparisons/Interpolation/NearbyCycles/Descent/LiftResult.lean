module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftTotal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResult
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Zigzag

/-! Complete II.3.8.4.1. The common-target problem is unchanged on
passing to the completed fixed complex. This supplies the two integral
augmentations without any assumption on their effect on cohomology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open TauCeti CategoryTheory PrimeComparison FiniteFixed DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- The fixed-side augmentation on the same source as toGeneric. -/
public def toPerfectFixed (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    constants p (Reflection.rings he D) ⟶ completedFixed p (Reflection.action he D) :=
  toFixed p _ (Reflection.action_power he D)

/-- Complete the coefficients of the fixed object on perfect tests. -/
@[expose] public def completeFixed (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    Reflection.fixed he D ⟶ Q.obj (completedFixed p (Reflection.action he D)) :=
  (Reflection.fixedIso he D).hom ≫ toCompleted p (Reflection.action he D) ≫
    (Coherent.changeUniverseDerived (action p (Reflection.action he D))).hom

private theorem transport {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {A B X Y : C} (u : A ≅ B) (v : X ≅ Y) (f : B ⟶ X) (h : IsIso (F.map f)) :
    IsIso (F.map (u.hom ≫ f ≫ v.hom)) := by
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The same integral arrow is invertible at every finite precision. -/
public theorem completeFixed_pow (he : H = Ideal.span {e}) (D : RelativeCech p R) (n : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ n)).map (completeFixed he D)) := by
  exact transport (FiniteFixed.derivedReduction (p.val ^ n)) (Reflection.fixedIso he D)
    (Coherent.changeUniverseDerived (action p (Reflection.action he D))) _
    (invert p _ (Reflection.action_power he D) (Reflection.regular_rings he D) n)

/-- The second hypothesis of Generic.presentation may equivalently be
established using the completed rings. -/
public theorem comparison_iff (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    Nonempty (CommonTarget p.val (Q.obj (Generic.assembled he D)) (Reflection.fixed he D)) ↔
      Nonempty (CommonTarget p.val (Q.obj (Generic.assembled he D))
        (Q.obj (completedFixed p (Reflection.action he D)))) := by
  have hi := completeFixed_pow he D 1
  rw [pow_one] at hi
  let w := CommonTarget.ofMap _ hi
  exact ⟨fun ⟨v⟩ ↦ v.join w, fun ⟨v⟩ ↦ v.join w.reverse⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
