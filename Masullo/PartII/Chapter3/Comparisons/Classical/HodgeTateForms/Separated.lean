module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Closed
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Principal

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The degree-zero calculation
modulo the integral parameter implies that boundaries in degree one
are saturated and closed. In particular we can test maps to first
cohomology on a dense set of one-forms. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex HodgeTateZero
open scoped Simplicial TensorProduct

universe u

section Exact

variable {S U T Q : Type u} [CommRing S] [AddCommGroup U] [Module S U]
    [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q]
    (h : S) (f : U →ₗ[S] T) (q : T →ₗ[S] Q)

private theorem smul_mem (n : ℕ) (x : Q) :
    x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule S Q) ↔ ∃ y : Q, h ^ n • y = x := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

/-- A regular quotient is separated if the relations come from a
complete module and the ambient module is separated. -/
theorem separated_cokernel [IsAdicComplete (Ideal.span {h}) U]
    [IsHausdorff (Ideal.span {h}) T] (hex : Function.Exact f q)
    (hs : Function.Surjective q) (hr : IsSMulRegular Q h) :
    IsHausdorff (Ideal.span {h}) Q := by
  refine ⟨fun x hx => ?_⟩
  have lift (n : ℕ) : ∃ y : T, h ^ n • q y = x := by
    obtain ⟨v, hv⟩ := (smul_mem h n x).mp (SModEq.zero.mp (hx n))
    obtain ⟨y, rfl⟩ := hs v
    exact ⟨y, hv⟩
  choose y hy using lift
  have dif (n : ℕ) : ∃ a : U, f a = y n - h • y (n+1) := by
    apply (hex _).mp
    rw [map_sub, map_smul, sub_eq_zero]
    apply hr.pow n
    change h ^ n • q (y n) = h ^ n • h • q (y (n+1))
    rw [← mul_smul, ← pow_succ, hy, hy]
  choose a ha using dif
  obtain ⟨z, hz⟩ := IsAdicComplete.exists_smodEq_sum_range (Ideal.mem_span_singleton_self h) a
  have he : y 0 = f z := by
    apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {h})).mpr
    intro n
    let w := ∑ i ∈ Finset.range n, h ^ i • a i
    have hw : f w = y 0 - h ^ n • y n := by
      simp only [w, map_sum, map_smul, ha, smul_sub, ← mul_smul, ← pow_succ]
      simpa only [pow_zero, one_smul] using
        Finset.sum_range_sub' (fun i => h ^ i • y i) n
    apply SModEq.trans (y := f w)
    · rw [SModEq.sub_mem, hw, sub_sub_cancel, smul_mem]
      exact ⟨_, rfl⟩
    · obtain ⟨b, hb⟩ := (smul_mem h n (w - z)).mp (SModEq.sub_mem.mp (hz n))
      rw [SModEq.sub_mem, ← map_sub, ← hb, map_smul, smul_mem]
      exact ⟨_, rfl⟩
  rw [← hy 0, pow_zero, one_smul, he]
  exact (hex _).mpr ⟨_, rfl⟩

private theorem regular_cokernel (hex : Function.Exact f q) (hs : Function.Surjective q)
    (hr : IsSMulRegular T h)
    (hd : ∀ u v, f u = h • v → ∃ z w, f z = 0 ∧ u - z = h • w) :
    IsSMulRegular Q h := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨v, rfl⟩ := hs x
  obtain ⟨u, hu⟩ := (hex (h • v)).mp (by rw [map_smul, hx])
  obtain ⟨z, w, hz, hw⟩ := hd u v hu
  apply (hex v).mpr
  refine ⟨w, hr ?_⟩
  change h • f w = h • v
  rw [← map_smul, ← hw, map_sub, hz, sub_zero, hu]

end Exact

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation "U" a:arg => D.algebras.obj a
local notation "L" a:arg => Ideal.map (algebraMap B (U a)) J
local notation "red" a:arg => Ideal.Quotient.mk (L a)
local notation "T" n:arg => (U ⦋n⦌) ⧸ L ⦋n⦌
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)

include N in
/-- The integral parameter on the Cartier base defines the p-adic topology. -/
theorem parameter_dvd (h : A) (hI : G.I = Ideal.span {h}) :
    j h ∣ (p.val : C) ∧ (p.val : C) ∣ j h ^ p.val := by
  have hj (x : A) (hx : x ∈ G.J p) : j x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  have hd := hj _ ((N.generates p) ▸ Ideal.mem_span_singleton_self (N.d p))
  have hm : N.d p - (p.val : A) ∈ G.I :=
    Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
  rw [hI, Ideal.mem_span_singleton] at hm
  have hv := map_dvd (j) hm
  rw [map_sub, hd, zero_sub, dvd_neg, map_natCast] at hv
  refine ⟨hv, ?_⟩
  have hi : h ∈ G.I := hI.symm ▸ Ideal.mem_span_singleton_self _
  have he := hj _ (G.map_I_le p (Ideal.mem_map_of_mem _ hi))
  rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p, map_add,
    map_pow, map_mul, map_natCast] at he
  exact ⟨-j (canonicalDelta G.lambda p h), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩

private theorem cochains_complete (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ) :
    IsAdicComplete (Ideal.span {j h}) ((K).X n) := by
  change IsAdicComplete (Ideal.span {j h}) (T n)
  have : IsAdicComplete (Ideal.span {(p.val : T n)}) (T n) := diagonal_quotient_complete D _
  rw [← IsAdicComplete.map_algebraMap_iff (S := T n), Ideal.map_span, Set.image_singleton]
  obtain ⟨hp, hh⟩ := parameter_dvd (p := p) (N := N) h hI
  apply complete_parameter _ p.val
  · simpa only [map_natCast] using map_dvd (algebraMap C (T n)) hp
  · simpa only [map_natCast, map_pow] using map_dvd (algebraMap C (T n)) hh

/-- The kernel of the projection to degree-one cochains modulo
boundaries is the range of the alternating difference. -/
theorem opcycles_exact :
    Function.Exact ((K).d 0 1).hom ((K).pOpcycles 1).hom := by
  let t := ShortComplex.mk _ _ ((K).d_pOpcycles 0 1)
  have ht : t.Exact := t.exact_of_g_is_cokernel
    ((K).opcyclesIsCokernel 0 1 (ComplexShape.prev_eq' _ rfl))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht

/-- The image of the alternating difference is saturated for h. This uses
the marked equalizer on the closed fibre, before lifting to all orders. -/
theorem opcycles_regular (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h) :
    IsSMulRegular ((K).opcycles 1) (j h) := by
  apply regular_cokernel (j h) _ _ (opcycles_exact D)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  · change IsSMulRegular (T 1) (j h)
    exact (isSMulRegular_algebraMap_iff (T 1)).mp
      (diagonal_quotient_parameter D hD ⦋1⦌ h hh hI)
  intro u v huv
  change T 1 at v
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := L ⦋0⦌) u
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  have hm (n : ℕ) : (m n) (ι h) = algebraMap C (T n) (j h) := (D.point ⦋n⦌).over _
  have he : (red ⦋1⦌) (diagonalDifferential D.algebras 0 w) =
      algebraMap C (T 1) (j h) * v :=
    (cartierFibre_d_mk J D.algebras 0 w).symm.trans (huv.trans (Algebra.smul_def (j h) v))
  rw [diagonalDifferential_apply, Fin.sum_univ_two] at he
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, map_sub] at he
  obtain ⟨y, z, hz⟩ := (closed_equalizer W D hD h hI).2 w (by rw [hm]; exact ⟨v, he⟩)
  rw [hm] at hz
  refine ⟨(m 0) y, z, ?_, hz.trans (Algebra.smul_def (j h) z).symm⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((m 0) y)
  rw [← ha]
  exact (cartierFibre_d_mk J D.algebras 0 a).trans (marked_zero_closed D y a ha)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. One-cochains modulo boundaries
are p-adically complete on the Adams diagonal. -/
theorem opcycles_complete (hD : D.IsAdamsDiagonal) :
    IsAdicComplete (Ideal.span {(p.val : C)}) ((K).opcycles 1) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · obtain ⟨hp, _⟩ := parameter_dvd (p := p) (N := N) 0 (hI.trans Ideal.span_singleton_zero.symm)
    rw [map_zero, zero_dvd_iff] at hp
    rw [hp]
    infer_instance
  have := cochains_complete D h hI 0
  have := cochains_complete D h hI 1
  have hs := (ModuleCat.epi_iff_surjective ((K).pOpcycles 1)).mp inferInstance
  have : IsAdicComplete (Ideal.span {j h}) ((K).opcycles 1) :=
    { toIsHausdorff := separated_cokernel (j h) _ _ (opcycles_exact D) hs
        (opcycles_regular D hD h hI hh)
      toIsPrecomplete := IsPrecomplete.of_surjective _ ((K).pOpcycles 1).hom hs }
  exact IsAdicComplete.span_singleton_of_dvd (parameter_dvd (p := p) (N := N) h hI).1

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. First fibre cohomology is separated.
Thus the prescription on algebraic one-forms determines at most one map
on continuous one-forms. -/
theorem homology_separated (hD : D.IsAdamsDiagonal) :
    IsHausdorff (Ideal.span {(p.val : C)}) ((K).homology 1) := by
  have := opcycles_complete D hD
  exact IsHausdorff.of_injective _ ((K).homologyι 1).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

end Diagram

end Masullo.ADIV.PrimeComparison.HodgeTateForms
