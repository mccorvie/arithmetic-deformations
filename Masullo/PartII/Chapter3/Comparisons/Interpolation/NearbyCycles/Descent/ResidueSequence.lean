module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueDiagram

/-! Complete II.3.8.4.1. Exactness at the locally constant and fixed
terms, with a criterion for the remaining epimorphism. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory Limits Coherent PrimeComparison.ArtinSchreier
variable (p : Nat.Primes) [Fact p.val.Prime]

variable (A : CommRingCat.{u})

/-- The short complex of prime-field functions, the closed fibre and
one minus its Frobenius, before any sheafification. -/
@[expose] public def residueSequence : ShortComplex AddCommGrpCat.{u+1} :=
  ShortComplex.mk ((residueNat p).app A) ((difference p).app A) (by
    apply ConcreteCategory.hom_ext
    intro f
    apply ULift.ext
    exact sub_eq_zero.mpr (residue_fixed (killed p.val A) f).symm)

/-- Every fixed element comes from a locally constant function. -/
public theorem residue_exact : (residueSequence p A).Exact := by
  apply (ShortComplex.ab_exact_iff _).mpr
  rintro ⟨b⟩ h
  have e : b - b ^ p.val = 0 := congrArg ULift.down h
  obtain ⟨f, hf⟩ := (range_residue (killed p.val A) b).mpr (sub_eq_zero.mp e).symm
  exact ⟨f, congrArg ULift.up hf⟩

/-- This holds on all opens, independently of local surjectivity. -/
public theorem residue_mono : Mono ((residueNat p).app A) := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro f g h
  exact residue_injective (killed p.val A) (congrArg ULift.down h)

/-- The only remaining condition for short exactness on an affine
is solvability of its Artin–Schreier equation. -/
public theorem residue_shortExact_iff : (residueSequence p A).ShortExact ↔
    Function.Surjective (fun b : ModP A p.val ↦ b - b ^ p.val) := by
  constructor
  · intro h b
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective _).mp h.epi_g (ULift.up b)
    exact ⟨y.down, congrArg ULift.down hy⟩
  · intro h
    refine ShortComplex.ShortExact.mk' (residue_exact p A) (residue_mono p A)
      ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
    rintro ⟨b⟩
    obtain ⟨y, hy⟩ := h b
    exact ⟨ULift.up y, congrArg ULift.up hy⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
