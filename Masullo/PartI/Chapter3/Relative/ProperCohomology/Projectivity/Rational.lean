module

public import Masullo.PartI.Chapter3.Relative.FramedComplex
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Torsion

/-! Complete, Part I, Chapter 3.

ADII v1, (9.3.1), p. 27. A version of the rational criterion using
the very same coefficient rings and reduction maps as `RationalDiagrams`.
This only needs maps from the rational de Rham groups that are surjective. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "t(" R ")" => algebraMap S Ah(R) h
local notation "B(" R "," m ")" => (Ah(R) ⧸ hIdeal(Ah(R)) ^ m) ⊗[ℤ] ℚ
local notation "c(" R "," m ")" => RingHom.comp (ratPrecMap R m) (constIncl R)

/-- The transition between the actual rational coefficient rings is onto. -/
theorem ratPrecRed_surjective (R : Type) [CommRing R] (m : ℕ) :
    Function.Surjective (ratPrecRed R m) := by
  let I := hIdeal(Ah(R))
  let hle : I ^ (m+1) ≤ I ^ m := Ideal.pow_le_pow_right (Nat.le_succ m)
  exact Algebra.TensorProduct.map_surjective
    (f := (Ideal.Quotient.factor hle).toIntAlgHom) (g := AlgHom.id ℤ ℚ)
    (Ideal.Quotient.factor_surjective hle) Function.surjective_id

variable {R : Type} [CommRing R] (K : DerivedCategory (ModuleCat.{0} Ah(R))) (i : ℤ)
  (P : ModuleCat.{0} R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A sufficient cohomological form of the
global rational comparison, in the direction from de Rham to the relative
complex. The inverses of compatible rational isomorphisms supply these maps.
The equality on pure tensors records reduction of both the coefficient
and the class. We need no injectivity on this side. -/
@[expose] def RationalClasses : Prop :=
  ∃ u : ∀ n : ℕ, (ModuleCat.extendScalars c(R,n+1)).obj P →+
      ℚ ⊗[ℤ] precision t(R) K i n,
    (∀ n, Function.Surjective (u n)) ∧
    ∀ (n : ℕ) (a : B(R,n+2)) (x : P),
      rationalReduction t(R) K i n (u (n+1) (a ⊗ₜ[R,c(R,n+2)] x)) =
        u n (ratPrecRed R (n+1) a ⊗ₜ[R,c(R,n+1)] x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Truncation is surjective after rationalization,
as seen directly on de Rham generators over the finite coefficient rings. -/
theorem RationalClasses.surjective (hQ : RationalClasses K i P) (n : ℕ) :
    Function.Surjective (rationalReduction t(R) K i n) := by
  obtain ⟨u, hu, he⟩ := hQ
  intro x
  obtain ⟨v, rfl⟩ := hu n x
  induction v using TensorProduct.inductionOn with
  | tmul a p =>
    obtain ⟨b, hb⟩ := ratPrecRed_surjective R (n+1) a
    exact ⟨_, (he n b p).trans (congrArg (fun z : B(R,n+1) => u n (z ⊗ₜ[R,c(R,n+1)] p)) hb)⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]; exact (map_add (u n) x y).symm⟩

end Masullo.ADII.Scholze.Projectivity
