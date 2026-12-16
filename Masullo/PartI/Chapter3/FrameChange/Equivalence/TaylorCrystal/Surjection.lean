module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Geometric
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Complete I.3.5.7, p. 112. Faithfulness on the adic reductions
of the actual inclusion of the pair into the mixed triple. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti
variable {d e k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)

local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- The comparison carries (p,h) onto the ideal of completion in the
sense of extension of ideals. -/
theorem map_pair :
    (I(A.test)).map (A.toTest E.bc) = I(E.test) := by
  have h : A.toTest E.bc A.test.q = E.test.q := (includePair A E).toric
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one, h]

/-- Map induced on the joint reductions modulo (p,h)^n. -/
@[expose] def reduction (n : ℕ) :
    A.test.B ⧸ I(A.test) ^ n →+* E.test.B ⧸ I(E.test) ^ n :=
  Ideal.quotientMap _ (A.toTest E.bc)
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, map_pair]))

private theorem geometric_kernel {B : Type} [CommRing B] (P : PrimeSpectrum B) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (a : B →+* K), RingHom.ker a = P.asIdeal := by
  let k := P.asIdeal.ResidueField
  let i := algebraMap k (AlgebraicClosure k)
  exact ⟨AlgebraicClosure k, inferInstance, inferInstance, i.comp (algebraMap B k),
    (RingHom.ker_comp_of_injective _ i.injective).trans (Ideal.ker_algebraMap_residueField _)⟩

private theorem kills {B K : Type} [CommRing B] [Field K] (I : Ideal B)
    (n : ℕ) (a : B ⧸ I ^ n →+* K) (x : B) (hx : x ∈ I) :
    a (Ideal.Quotient.mk _ x) = 0 := by
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx _), map_zero]

/-- Surjectivity on spectra of every joint reduction, with arbitrary
source and target frames and no restriction on the prime. -/
theorem reduction_surjective (n : ℕ) :
    Function.Surjective (PrimeSpectrum.comap (reduction A E n)) := by
  intro P
  obtain ⟨K, _, _, a, ha⟩ := geometric_kernel P
  let r := a.comp (Ideal.Quotient.mk (I(A.test) ^ n))
  have hp : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr <| by
    rw [← map_natCast r p]
    exact kills _ _ a _ (Ideal.subset_span (Set.mem_insert _ _))
  have hr : r A.test.q = 1 := by
    rw [← sub_eq_zero, ← map_one r, ← map_sub]
    exact kills _ _ a _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨b, hb⟩ := lift_pair F A E r hr
  have hq : A.toTest E.bc A.test.q = E.test.q := (includePair A E).toric
  have h : I(E.test) ≤ RingHom.ker b := by
    rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨RingHom.mem_ker.mpr ?_, RingHom.mem_ker.mpr ?_⟩
    · rw [map_natCast, CharP.cast_eq_zero]
    · rw [map_sub, map_one, ← hq, ← RingHom.comp_apply, hb, hr, sub_self]
  have hn : n ≠ 0 := by
    intro hn
    subst n
    have h1 : r (1 : A.test.B) = 0 := by
      change a (Ideal.Quotient.mk _ _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top), map_zero]
    exact one_ne_zero ((map_one r).symm.trans h1)
  let s := Ideal.Quotient.lift (I(E.test) ^ n) b ((Ideal.pow_le_self hn).trans h)
  have he : s.comp (reduction A E n) = a := by
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext (fun x => RingHom.congr_fun hb x)
  refine ⟨⟨RingHom.ker s, RingHom.ker_isPrime s⟩, PrimeSpectrum.ext ?_⟩
  exact (congrArg RingHom.ker he).trans ha

/-- For the mixed cover at finite precision only flatness remains
to check in order to deduce faithful flatness. -/
theorem reduction_faithfullyFlat_iff (n : ℕ) :
    (reduction A E n).FaithfullyFlat ↔ (reduction A E n).Flat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  exact and_iff_left (reduction_surjective A E n)

end Masullo.ADII.Scholze.TaylorCrystal
