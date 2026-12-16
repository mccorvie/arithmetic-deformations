module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueDiagram

/-! Complete II.3.8.4.1. Present the two closed-fibre groups by
multiplication by p on the integral groups. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory Limits

/-- The specified quotient is the cokernel of regular multiplication. -/
public structure Presents (m : ℕ) {V : Type*} [Category* V] [Abelian V]
    {A B : V} (π : A ⟶ B) : Prop where
  zero : (m • 𝟙 A) ≫ π = 0
  exact : (ShortComplex.mk _ _ zero).ShortExact

variable {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]

/-- Presentations pass to additive exact functors. -/
public theorem Presents.map {m : ℕ} {A B : V} {π : A ⟶ B} (h : Presents m π)
    (F : V ⥤ W) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Presents m (F.map π) := by
  have hz : (m • 𝟙 (F.obj A)) ≫ F.map π = 0 := by
    rw [← F.map_id, ← Functor.map_nsmul, ← F.map_comp, h.zero, F.map_zero]
  refine ⟨hz, ?_⟩
  have e : (ShortComplex.mk _ _ h.zero).map F = ShortComplex.mk _ _ hz := by
    simp only [ShortComplex.map, Functor.map_nsmul, F.map_id]
  rw [← e]
  exact h.exact.map_of_exact F

variable (p : Nat.Primes) [Fact p.val.Prime] (A : CommRingCat.{u})

/-- The coefficient reduction presents the locally constant residue sections. -/
public theorem present_constants : Presents p.val ((reduceNat p).app A) := by
  let X := PrimeSpectrum (ModP A p.val)
  have hz : (p.val • 𝟙 _) ≫ (reduceNat p).app A = 0 := by
    apply ConcreteCategory.hom_ext
    intro f
    exact (reduce_zero_iff p.val X _).mpr ⟨f, rfl⟩
  refine ⟨hz, ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr (section_regular p.val X p.property.ne_zero))
    ((AddCommGrpCat.epi_iff_surjective _).mpr (reduce_surjective p.val X))⟩
  intro f hf
  exact (reduce_zero_iff p.val X f).mp hf

/-- Vanishing at the first precision level is divisibility by p. -/
public theorem first_zero (x : (completion p.val).obj A) :
    first p.val A x = 0 ↔ ∃ y, p.val • y = x := by
  change (modEquiv p.val A).symm (Ideal.Quotient.mk _ x) = 0 ↔ _
  erw [map_eq_zero_iff _ (modEquiv p.val A).symm.injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, (nsmul_eq_mul p.val y).trans h.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, nsmul_eq_mul p.val y⟩

/-- Regularity on the uncompleted ring suffices for the presentation
on the completed coefficients. -/
public theorem present_groups (hr : IsLeftRegular (p.val : A)) :
    Presents p.val ((project p).app A) := by
  have hz : (p.val • 𝟙 _) ≫ (project p).app A = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ULift.ext ((first_zero p A _).mpr ⟨x.down, rfl⟩)
  refine ⟨hz, ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (first_zero p A x.down).mp (congrArg ULift.down hx)
    exact ⟨ULift.up y, ULift.ext hy⟩
  · intro x y h
    have he : p.val • x.down = p.val • y.down := congrArg ULift.down h
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    exact ULift.ext (regular p.val A hr he)
  · intro x
    obtain ⟨y, hy⟩ := (first_lifting p.val A).surj x.down
    exact ⟨ULift.up y, ULift.ext hy⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
