module

public import Masullo.ArithmeticDeformations.IV.Sec5b

public section
noncomputable section

namespace Masullo.ADIV.Interpolation

open CategoryTheory PrimeComparison TauCeti
open scoped TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p

-- TODO(later): Define the Frobenius on the Tate line, then identify its
-- linearization with the comparison in §5.5 and its localization at e.
/-- Paper: §5.5, p. 32. At a perfect prism the Frobenius pullback of the
weight-n Tate line is isomorphic to its tensor product with the (−n)-th
power of the prism ideal. Inverting the generator gives isomorphic Laurent
coefficient lines. This statement records the underlying module isomorphisms. -/
theorem perfect_tate_frobenius (_hc : G.IsICrystalline) (B' : CommAlgCat.{u} (CompletedBase G p))
    (P : PerfectTarget p N B') (n : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let φ := @DeltaRing.frobenius p.val B' _ _ P.delta
    let L := (ModuleCat.extendScalars ((algebraMap B B').comp (toCompletedBase G p))).obj (tateLine N n)
    let I := @Prism.ideal p.val _ B' _ P.delta P.prism
    let source := (ModuleCat.extendScalars φ).obj L
    let W := linePower (ModuleCat.of B' I) (-n)
    let loc := ModuleCat.extendScalars (algebraMap B' (Localization.Away P.e))
    Nonempty (source ≅ ModuleCat.of B' (W ⊗[B'] L)) ∧ Nonempty (loc.obj source ≅ loc.obj L) := by sorry

end Masullo.ADIV.Interpolation
