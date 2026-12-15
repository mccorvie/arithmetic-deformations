module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Evaluation
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots
import Mathlib.RingTheory.Derivation.ToSquareZero
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
Degree-zero lifting for the mod p comparison. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial
open scoped Simplicial

universe u

section Constants

variable {S L : Type u} [CommRing S] [CommRing L] [Algebra S L]
    (p : ℕ) [Fact p.Prime]
local notation "Ω" => KaehlerDifferential S L
local notation "q" => Ideal.Quotient.mk (Ideal.span {(p : L)})

private theorem test_constant (a : L) (ha : ∃ t : Ω, KaehlerDifferential.D S L a = (p : S) • t)
    {M : Type u} [CommRing M] (J : Ideal M) (hJ : J ^ 2 = 0) (hp : (p : M) = 0)
    (f g : L →+* M) (h : ∀ z, f (algebraMap S L z) = g (algebraMap S L z))
    (he : ∀ z, f z - g z ∈ J) : f a = g a := by
  let := g.toAlgebra
  let := (g.comp (algebraMap S L)).toAlgebra
  have : IsScalarTower S L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : L →ₐ[S] M := { f with commutes' := h }
  have hu : (Ideal.Quotient.mkₐ S J).comp u = IsScalarTower.toAlgHom S L (M ⧸ J) :=
    AlgHom.ext fun z => Ideal.Quotient.eq.mpr (he z)
  let d := derivationToSquareZeroOfLift J hJ u hu
  obtain ⟨t, ht⟩ := ha
  have hd : d a = 0 := by
    rw [← d.liftKaehlerDifferential_comp_D, ht, Nat.cast_smul_eq_nsmul, map_nsmul]
    apply Subtype.ext
    change p • (d.liftKaehlerDifferential t : M) = 0
    rw [nsmul_eq_mul, hp, zero_mul]
  exact sub_eq_zero.mp (congrArg Subtype.val hd)

variable [Algebra.Smooth S L]

private theorem constants (a : L) (ha : ∃ t : Ω, KaehlerDifferential.D S L a = (p : S) • t) :
    q a ∈ Algebra.adjoin S (Set.range (powerModPrime p L)) := by
  let U := Algebra.adjoin S (Set.range (powerModPrime p L))
  let b := algebraMap S U
  let y : L →+* U := (powerModPrime p L).codRestrict U
    (fun x => Algebra.subset_adjoin ⟨x, rfl⟩)
  let e := U.val.toRingHom
  have hi : Function.Injective e := Subtype.val_injective
  have hz : (p : U) = 0 := hi (by
    rw [map_natCast, map_zero, ← map_natCast (q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hext {M : Type u} [CommRing M] (f g : U →+* M) (hb : ∀ z, f (b z) = g (b z))
      (hy : ∀ z, f (y z) = g (y z)) : f = g := by
    apply RingHom.ext
    rintro ⟨z, hz'⟩
    induction hz' using Algebra.adjoin_induction with
    | mem t ht =>
      obtain ⟨x, rfl⟩ := ht
      exact hy x
    | algebraMap z => exact hb z
    | add z w hz hw ih ik =>
      exact (map_add f ⟨z,hz⟩ ⟨w,hw⟩).trans ((congrArg₂ (· + ·) ih ik).trans
        (map_add g ⟨z,hz⟩ ⟨w,hw⟩).symm)
    | mul z w hz hw ih ik =>
      exact (map_mul f ⟨z,hz⟩ ⟨w,hw⟩).trans ((congrArg₂ (· * ·) ih ik).trans
        (map_mul g ⟨z,hz⟩ ⟨w,hw⟩).symm)
  obtain ⟨z, hz'⟩ := (HodgeTateZero.frobenius_image p b y (q) e hz
    Ideal.Quotient.mk_surjective Ideal.mk_ker
    (fun _ => Subtype.ext rfl) (fun _ => rfl) (fun _ => rfl) hext).2 a (test_constant p a ha)
  exact hz' ▸ z.property

end Constants


section Envelope

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
    {L : Type u} [CommRing L] [Algebra s.A L]
attribute [local instance] tensorPowerEnvelopeAlgebra
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n))
local notation:max "d" i:arg => envelopeReindexAlgHom s f (SimplexCategory.δ (n := 0) (i : Fin 2))
local notation:max "q" T:arg => Ideal.Quotient.mk (Ideal.span {(s.p : T)})
local notation "R₁" => DividedPowerRing.carrier (DividedPowerEnvelope.object (E 1))
local notation "F" => powerModPrime s.p R₁
private local instance constantsPrime : Fact s.p.Prime := s.prime
local notation "Ω" => KaehlerDifferential s.A L

private theorem lift_power (x : ι → L) (hgen : Algebra.adjoin s.A (Set.range x) = ⊤)
    (g : (E 0).object →ₐ[s.A] L) (hg : ∀ i : Fin 1 × ι, g (j 0 (X i)) = x i.2) (y : L) :
    ∃ z, g z = y ∧ F (d 0 z) = F (d 1 z) := by
  have hy : y ∈ Algebra.adjoin s.A (Set.range x) := hgen.symm ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    refine ⟨_, hg (0,i), ?_⟩
    let z := j 0 (X (0,i))
    have h : d 0 z - d 1 z ∈ (E 1).object.ideal := by
      have hδ (a : Fin 2) : d a z = j 1 (X (simplexVariableMap (SimplexCategory.δ a) (0,i))) :=
        (envelopeReindex_polynomial s f (SimplexCategory.δ a) (X (0,i))).trans
          (congrArg (j 1) (rename_X _ _))
      rw [hδ, hδ, ← map_sub]
      apply (E 1).algebraMap.ideal_comp
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      simp [tensorPowerPresentation, simplexVariableMap]
    rw [← sub_eq_zero, ← map_sub, powerModPrime_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (dp_pow_mem_prime (E 1).object.dividedPowers h)
  | algebraMap t =>
    exact ⟨algebraMap s.A _ t, g.commutes t, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | add _ _ _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u + v, map_add g _ _, by rw [map_add, map_add, map_add, map_add, hu, hv]⟩
  | mul _ _ _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u * v, map_mul g _ _, by rw [map_mul, map_mul, map_mul, map_mul, hu, hv]⟩


/-- A function with differential divisible by p on the smooth lift comes
modulo p from a function on the PD envelope whose two cofaces agree modulo p. -/
theorem crystallineClosedLift [Algebra.Smooth s.A L]
    (x : ι → L) (hgen : Algebra.adjoin s.A (Set.range x) = ⊤)
    (g : (E 0).object →ₐ[s.A] L) (hg : ∀ i : Fin 1 × ι, g (j 0 (X i)) = x i.2)
    (a : L) (ha : ∃ t : Ω, KaehlerDifferential.D s.A L a = (s.p : s.A) • t) :
    ∃ z, q L (g z) = q L a ∧ q R₁ (d 0 z) = q R₁ (d 1 z) := by
  have h := constants s.p a ha
  generalize q L a = y at h ⊢
  induction h using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨u, rfl⟩ := ht
    obtain ⟨z, hz, hd⟩ := lift_power s f x hgen g hg u
    refine ⟨z ^ s.p, ?_, ?_⟩
    · rw [map_pow, hz, powerModPrime_apply]
    · rw [map_pow, map_pow, map_pow, map_pow]
      exact hd
  | algebraMap t =>
    exact ⟨algebraMap s.A _ t, by rw [AlgHom.commutes]; rfl,
      by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | add _ _ _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u + v, by rw [map_add, map_add], by rw [map_add, map_add, map_add, map_add, hu, hv]⟩
  | mul _ _ _ _ i k =>
    obtain ⟨u, rfl, hu⟩ := i
    obtain ⟨v, rfl, hv⟩ := k
    exact ⟨u * v, by rw [map_mul, map_mul], by rw [map_mul, map_mul, map_mul, map_mul, hu, hv]⟩

end Envelope

end Masullo.ADIV.PrimeComparison
