module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueResult
public import TauCeti.RingTheory.Prismatic.Crystalline

/-! Complete II.3.8.4.1. The empty family of valuations is represented by
the zero prism. This avoids a nonempty generic fibre hypothesis on pullbacks. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

private def trivial (A C : Type*) [CommRing A] [CommRing C] [Subsingleton C] :
    A →+* C where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

variable (p) in
/-- A marked test representing the unique point with values in the zero ring. -/
public theorem zero {A : Type u} [CommRing A] [Subsingleton A] (ρ : R →+* A) :
    ∃ (Y : 𝒫) (w : (perfectResidue p R).obj Y ≃+* A), Realizes ρ Y w := by
  let : Algebra T A := (trivial T A).toAlgebra
  let : DeltaRing p.val A := default
  have hr : IsRegular (p.val : A) :=
    ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  have hc : IsDerivedComplete (Ideal.span {(p.val : A)}) A :=
    IsDerivedComplete.of_isAdicComplete
  let J := H.map (algebraMap T A)
  have hj : J = ⊤ := Subsingleton.elim _ _
  have : Subsingleton (A ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr hj
  let w : (A ⧸ J) ≃+* A :=
    (RingEquiv.ofBijective (Ideal.Quotient.mk J) ⟨Function.injective_of_subsingleton _, Ideal.Quotient.mk_surjective⟩).symm
  let X : Test p R := ⟨CommAlgCat.of T A, inferInstanceAs (DeltaRing p.val A),
    Prism.crystalline hr hc, Prism.isBounded_crystalline hr hc, Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _, w.symm.toRingHom.comp ρ, fun _ ↦ Subsingleton.elim _ _⟩
  let Y : 𝒫 := ⟨X, show DeltaRing.IsPerfect p.val A from
    DeltaRing.isPerfect_iff.mpr (Function.bijective_of_subsingleton _)⟩
  refine ⟨Y, w, fun _ ↦ Subsingleton.elim _ _, ?_, ?_⟩
  · intro S _ _ _ _
    exact ⟨trivial S A, RingHom.ext (fun _ ↦ Subsingleton.elim _ _),
      fun _ _ ↦ RingHom.ext (fun _ ↦ Subsingleton.elim _ _)⟩
  · intro S _ _ _ _ _
    exact Subsingleton.elim (α := A) _ _


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
