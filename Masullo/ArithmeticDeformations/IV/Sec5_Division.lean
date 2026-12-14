module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
public import TauCeti.RingTheory.DeltaRing.Quotient
public import Mathlib.Algebra.MvPolynomial.Eval

/-! ADIV §5.1. Algebraic presentation of the freely lifted coordinates before completion.
The target of a marked map has a regular generator d of the prism ideal. We can therefore
impose d-saturation at the same time as δ-stability, even with redundant equations. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

section

variable (p : ℕ) {A : Type*} [CommRing A] [DeltaRing p A] (d : A) (J : Ideal A)

/-- The least δ-stable, d-saturated ideal containing J. -/
@[expose] def deltaSaturation : Ideal A :=
  sInf {K : Ideal A | J ≤ K ∧ (∀ x ∈ K, delta p x ∈ K) ∧ ∀ x, d * x ∈ K → x ∈ K}

/-- Saturation retains all original equations. -/
theorem le_deltaSaturation : J ≤ deltaSaturation p d J :=
  le_sInf fun _ h => h.1

/-- Stability under δ allows the quotient to carry a δ-ring structure. -/
theorem delta_mem_deltaSaturation (x : A) (hx : x ∈ deltaSaturation p d J) :
    delta p x ∈ deltaSaturation p d J :=
  Ideal.mem_sInf.mpr fun _ h => h.2.1 x (Ideal.mem_sInf.mp hx h)

/-- The generator is regular on the saturated quotient. -/
theorem regular_deltaSaturation :
    IsLeftRegular (Ideal.Quotient.mk (deltaSaturation p d J) d) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sInf.mpr fun _ h => h.2.2 x (Ideal.mem_sInf.mp hy h))

/-- A δ-map killing the equations kills the entire saturation when d stays regular. -/
theorem deltaSaturation_le_ker {T : Type*} [CommRing T] [DeltaRing p T] {f : A →+* T}
    (hf : IsDeltaMap p f) (hd : IsLeftRegular (f d)) (hJ : J ≤ RingHom.ker f) :
    deltaSaturation p d J ≤ RingHom.ker f := by
  refine sInf_le ⟨hJ, hf.delta_mem_ker, fun x hx => ?_⟩
  rw [RingHom.mem_ker, map_mul] at hx
  exact RingHom.mem_ker.mpr (isLeftRegular_iff_right_eq_zero_of_mul.mp hd _ hx)

end

section

open MvPolynomial (aeval)

variable (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
variable {V E : Type*} (d : B) (g : E → MvPolynomial V B)

local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "Z" => fun e : E => (FreeDeltaAlgebra.X (Sum.inr e) 0 : P)

/-- Adjoin a free lift for each variable and a witness of division for each equation. -/
@[expose] def divisionRelations : Ideal P :=
  Ideal.span (Set.range fun e => algebraMap B P d * Z e - aeval Y (g e))

local notation "J" => divisionRelations p d g
local notation "I" => deltaSaturation p (algebraMap B P d) J
local notation "U" => P ⧸ I
local notation "q" => Ideal.Quotient.mkₐ B I

/-- The saturated model has a regular orientation and satisfies the required divisions. -/
theorem divisionRelations_spec :
    IsLeftRegular (algebraMap B U d) ∧
      ∀ e, aeval (fun i => q (Y i)) (g e) = algebraMap B U d * q (Z e) := by
  refine ⟨regular_deltaSaturation p (algebraMap B P d) J, fun e => ?_⟩
  have h : q (algebraMap B P d * Z e - aeval Y (g e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le_deltaSaturation _ _ J
      (Ideal.subset_span (Set.mem_range_self e)))
  rw [map_sub, sub_eq_zero, map_mul, AlgHom.commutes, MvPolynomial.comp_aeval_apply] at h
  exact h.symm

variable {T : Type*} [CommRing T] [Algebra B T] [DeltaRing p T]

private theorem sec5_division_lift (hT : IsDeltaMap p (algebraMap B T))
    (hd : IsLeftRegular (algebraMap B T d)) (t : V → T)
    (ht : ∀ e, algebraMap B T d ∣ aeval t (g e)) :
    ∃ f : P →ₐ[B] T, IsDeltaMap p f.toRingHom ∧ I ≤ RingHom.ker f.toRingHom ∧
      ∀ i, f (Y i) = t i := by
  choose z hz using ht
  let f := FreeDeltaAlgebra.lift p B (V ⊕ E) hT (Sum.elim t z)
  have hy (i : V) : f.val (Y i) = t i := FreeDeltaAlgebra.lift_apply_X _ _ _ 0
  have hw (e : E) : f.val (Z e) = z e := FreeDeltaAlgebra.lift_apply_X _ _ _ 0
  refine ⟨f.val, f.property, deltaSaturation_le_ker p _ _ f.property ?_ ?_, hy⟩
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    exact hd
  · apply Ideal.span_le.mpr
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, sub_eq_zero, map_mul, AlgHom.commutes, hw, MvPolynomial.comp_aeval_apply]
    simp only [hy, hz]

/-- The uncompleted quotient represents arbitrary lifts of the coordinates satisfying
the residue equations, against every δ-algebra in which d is regular. No regularity
of the list of equations or choice of compatible δ-iterates is needed. -/
theorem divisionRelations_lift (hT : IsDeltaMap p (algebraMap B T))
    (hd : IsLeftRegular (algebraMap B T d)) (t : V → T)
    (ht : ∀ e, algebraMap B T d ∣ aeval t (g e)) :
    letI := quotient I (delta_mem_deltaSaturation p _ J)
    ∃! f : U →ₐ[B] T, IsDeltaMap p f.toRingHom ∧ ∀ i, f (q (Y i)) = t i := by
  let := quotient I (delta_mem_deltaSaturation p _ J)
  obtain ⟨f, hf, hI, hy⟩ := sec5_division_lift p d g hT hd t ht
  have hzero : ∀ a ∈ I, f a = 0 := fun _ ha => RingHom.mem_ker.mp (hI ha)
  let l := Ideal.Quotient.liftₐ I f hzero
  have hl : IsDeltaMap p l.toRingHom :=
    isDeltaMap_quotient_lift (delta_mem_deltaSaturation p _ J) hf hzero
  have he (i) : l (q (Y i)) = t i := hy i
  refine ⟨l, ⟨hl, he⟩, fun k hk => ?_⟩
  have hq : IsDeltaMap p (q).toRingHom :=
    isDeltaMap_quotient_mk (delta_mem_deltaSaturation p _ J)
  apply Ideal.Quotient.algHom_ext B
  refine FreeDeltaAlgebra.isDeltaMap_ext (hk.1.comp hq) (hl.comp hq) ?_
  rintro (i | e)
  · exact (hk.2 i).trans (he i).symm
  · have hz (m : U →ₐ[B] T) (hm : ∀ i, m (q (Y i)) = t i) :
        algebraMap B T d * m (q (Z e)) = aeval t (g e) := by
      have h := congrArg m ((divisionRelations_spec p d g).2 e)
      rw [map_mul, AlgHom.commutes, MvPolynomial.comp_aeval_apply] at h
      simpa only [hm] using h.symm
    exact hd ((hz k hk.2).trans (hz l he).symm)

end

end Masullo.ADIV.PrimeComparison
