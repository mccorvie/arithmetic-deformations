module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import StacksFrontier.RingTheory.Flat.ReducedFibres

/-! A smooth algebra over a reduced Noetherian ring is reduced (Stacks 033B, Noetherian case).

This is a port of the private Noetherian argument in
`StacksFrontier.RingTheory.Nagata.SmoothDescent`. The public Stacks lemma
`Algebra.isReduced_of_smooth` lives in `StacksFrontier.RingTheory.Smooth.Reduced`. That module
transitively imports `StacksFrontier.RingTheory.Coherent.Basic`, whose `Module.IsCoherent` collides
with TauCeti's, so it cannot be loaded beside the rest of the library. This file depends only on
Mathlib and `StacksFrontier.RingTheory.Flat.ReducedFibres` (Stacks 0C21). -/

public section

namespace Masullo

/-- An étale algebra over a reduced Noetherian ring is reduced: its fibres are formally
unramified over fields, hence reduced, and reducedness ascends along flat maps of Noetherian
rings with reduced fibres (Stacks 0C21). -/
theorem isReduced_of_etale_of_isNoetherianRing (P C : Type*) [CommRing P] [CommRing C]
    [Algebra P C] [IsNoetherianRing P] [IsReduced P] [Algebra.Etale P C] : IsReduced C :=
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing P C
  isReduced_of_flat_of_isReduced_fiber (R := P) (S := C) fun p _ =>
    Algebra.FormallyUnramified.isReduced_of_field p.ResidueField (p.Fiber C)

/-- Stacks 033B in the Noetherian case: a smooth algebra over a reduced Noetherian ring is
reduced. Locally on the target it is étale over a polynomial ring, hence reduced, and a
nilpotent element which vanishes in a localization away from every maximal ideal is zero. -/
theorem isReduced_of_smooth_of_isNoetherianRing (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  have key : ∀ p : Ideal B, p.IsPrime → ∃ f ∉ p, IsReduced (Localization.Away f) := by
    intro p hp
    obtain ⟨f, hf, n, alg, htow, hstd⟩ :=
      Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (S := B) (p := p)
    have : Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away f) :=
      Algebra.Etale.of_formallyUnramified_of_flat
    exact ⟨f, hf, isReduced_of_etale_of_isNoetherianRing (MvPolynomial (Fin n) A)
      (Localization.Away f)⟩
  refine ⟨fun x hx => ?_⟩
  have hJ : (Submodule.span B {x}).annihilator = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hred⟩ := key m hm.isPrime
    have hx0 : algebraMap B (Localization.Away f) x = 0 := (hx.map _).eq_zero
    obtain ⟨⟨g, k, rfl⟩, hgx⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) x).mp hx0
    exact hf (hm.isPrime.mem_of_pow_mem k
      (hle ((Submodule.mem_annihilator_span_singleton x _).mpr (by simpa using hgx))))
  have h1 : (1 : B) ∈ (Submodule.span B {x}).annihilator := hJ ▸ Submodule.mem_top
  simpa using (Submodule.mem_annihilator_span_singleton x 1).mp h1

end Masullo
