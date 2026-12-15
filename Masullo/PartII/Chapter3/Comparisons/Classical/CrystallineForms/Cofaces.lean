module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope
public import StacksFrontier.RingTheory.DeRham.Complex
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! The comparison on the ordinary PD envelopes of ADIV 5.3.1, pp. 30–31
(Complete II.3.8.2.1, p. 208). The zeroth coface realizes the de Rham
differential. Each of the other cofaces is killed separately. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline MvPolynomial

universe u

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)

attribute [local instance] tensorPowerEnvelopeAlgebra

local notation "S" => DividedPowerRing.carrier s.A
local notation "P" => MvPolynomial ι S
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n))
local notation "W" => crystallineWord s f

section Ext

variable {n : ℕ}

private theorem word_mul_variable (i : Fin (n+1)) (y : ι) (a : Fin (n+1) → P) :
    j n (X (i,y)) * W a = W (Function.update a i (X y * a i)) := by
  unfold crystallineWord
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _),
    mvPolynomialCoprojection, map_mul, rename_X, mul_assoc]

private theorem polynomial_ext {M : Type u} [AddCommGroup M] [Module S M]
    {g h : (E n).object →ₗ[S] M} (hw : ∀ a : Fin (n+1) → P, g (W a) = h (W a))
    (p : MvPolynomial (Fin (n+1) × ι) S) :
    g (j n p) = h (j n p) := by
  have aux (a : Fin (n+1) → P) : g (j n p * W a) = h (j n p * W a) := by
    induction p using MvPolynomial.induction_on generalizing a with
    | C r =>
      rw [show j n (C r) = algebraMap S (E n).object r from
        RingHom.congr_fun (E n).algebraMap_comp r, ← Algebra.smul_def, map_smul, map_smul, hw]
    | add p q hp hq =>
      rw [map_add, add_mul, map_add, map_add h, hp, hq]
    | mul_X p i ih =>
      obtain ⟨i,y⟩ := i
      rw [map_mul (j n), mul_assoc, word_mul_variable]
      exact ih _
  have hone : W (fun _ : Fin (n+1) => 1) = 1 := by
    simp only [crystallineWord, map_one, Finset.prod_const_one]
  simpa only [hone, mul_one] using aux (fun _ => 1)

/-- Linear maps to modules with regular factorials are determined on the
entire envelope by products of polynomial representatives at the vertices. -/
theorem crystallineEnvelope_ext {M : Type u} [AddCommGroup M] [Module S M]
    (hr : ∀ k : ℕ, IsSMulRegular M (k.factorial : S))
    {g h : (E n).object →ₗ[S] M} (hw : ∀ a : Fin (n+1) → P, g (W a) = h (W a)) :
    g = h := by
  apply LinearMap.ext
  intro z
  obtain ⟨k, hk, p, hp⟩ := crystallineEnvelope_multiple (E n) z
  have ht : IsSMulRegular M (k : S) := by
    obtain ⟨r, hr'⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hk) le_rfl
    have h' := hr k
    rw [hr', Nat.cast_mul] at h'
    exact (IsSMulRegular.mul_iff.mp h').1
  apply ht
  change (k : S) • g z = (k : S) • h z
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ← hp]
  exact polynomial_ext s f hw p

end Ext

section Faces

variable {L : Type u} [CommRing L] [Algebra s.A L] {n : ℕ}
local notation "Ω" => KaehlerDifferential S L
local notation "D" => KaehlerDifferential.D S L
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation:max "d" i:arg => envelopeReindexAlgHom s f (SimplexCategory.δ i)

/-- On products the coface map inserts a unit in the omitted slot. -/
theorem crystallineWord_coface (i : Fin (n+2)) (a : Fin (n+1) → P) :
    d i (W a) = W (i.insertNth (1 : P) a) := by
  unfold crystallineWord
  rw [map_prod, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, map_one, map_one, one_mul]
  apply Finset.prod_congr rfl
  intro k _
  rw [Fin.insertNth_apply_succAbove]
  change (envelopeReindex s f (SimplexCategory.δ i)).val (j n _) = _
  rw [envelopeReindex_polynomial]
  simp only [mvPolynomialCoprojection, rename_rename]
  rfl

private theorem forms_regular [Algebra.Smooth S L]
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S)) (m k : ℕ) :
    IsSMulRegular (⋀[L]^m Ω) (k.factorial : S) := by
  have : Module.Projective L (⋀[L]^m Ω) := exteriorPower.instProjective m
  have : Module.Flat L (⋀[L]^m Ω) := Module.Flat.of_projective
  have : Module.Flat S (⋀[L]^m Ω) := Module.Flat.trans S L _
  exact Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr k))

/-- Coface equations on arbitrary elements, including divided powers.
Only the face with sign +1 at index zero can contribute. -/
theorem crystallineEnvelopeForms_faces [Algebra.Smooth S L] (x : ι → L)
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (g : (E n).object →ₗ[S] ⋀[L]^n Ω) (h : (E (n+1)).object →ₗ[S] ⋀[L]^(n+1) Ω)
    (hg : ∀ a : Fin (n+1) → P, g (W a) =
      aeval x (a 0) • exteriorPower.ιMulti L n (fun i => D (aeval x (a i.succ))))
    (hh : ∀ a : Fin (n+2) → P, h (W a) =
      aeval x (a 0) • exteriorPower.ιMulti L (n+1) (fun i => D (aeval x (a i.succ))))
    (i : Fin (n+2)) (z : (E n).object) :
    h (d i z) = if i = 0 then ((DR).d n (n+1)).hom (g z) else 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl, KaehlerDifferential.deRhamComplex_d]
    have he : h.comp (d (0 : Fin (n+2))).toLinearMap =
        (KaehlerDifferential.deRhamDifferential (A := S) (B := L) n).comp g := by
      apply crystallineEnvelope_ext s f (forms_regular s (L := L) hr _)
      intro a
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, crystallineWord_coface, hh,
        LinearMap.comp_apply, hg, Fin.insertNth_zero', Fin.cons_zero, map_one, one_smul]
      exact (KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := S) n
        (fun t => aeval x (a t))).symm
    exact DFunLike.congr_fun he z
  | succ i =>
    rw [ite_eq_right (Fin.succ_ne_zero _)]
    have he : h.comp (d i.succ).toLinearMap = 0 := by
      apply crystallineEnvelope_ext s f (forms_regular s (L := L) hr _)
      intro a
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, crystallineWord_coface, hh]
      refine (smul_eq_zero_of_right _ ?_).trans (LinearMap.zero_apply _).symm
      apply AlternatingMap.map_coord_zero _ i
      rw [Fin.insertNth_apply_same, map_one, Derivation.map_one_eq_zero]
    exact DFunLike.congr_fun he z

/-- When the coordinates generate the smooth lift, every differential
form is attained, already before completion. -/
theorem crystallineEnvelopeForms_surjective (x : ι → L)
    (hx : Algebra.adjoin S (Set.range x) = ⊤) (g : (E n).object →ₗ[S] ⋀[L]^n Ω)
    (hg : ∀ a : Fin (n+1) → P, g (W a) =
      aeval x (a 0) • exteriorPower.ιMulti L n (fun i => D (aeval x (a i.succ)))) :
    Function.Surjective g := by
  have hs : Function.Surjective (aeval (R := S) x) := by
    rw [← AlgHom.range_eq_top, aeval_range, hx]
  intro y
  have hy : y ∈ Submodule.span L
      (exteriorPower.ιMulti L n '' {a : Fin n → Ω | Set.range a ⊆ Set.range D}) := by
    rw [exteriorPower.ιMulti_span_of_span L n Ω (KaehlerDifferential.span_range_derivation S L)]
    exact Submodule.mem_top
  suffices ∀ r : L, ∃ z, g z = r • y by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have h (i : Fin n) : ∃ a : P, D (aeval x a) = w i := by
      obtain ⟨b, hb⟩ := hw (Set.mem_range_self i)
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨a, hb⟩
    choose a ha using h
    intro r
    obtain ⟨c, rfl⟩ := hs r
    refine ⟨W (Fin.cons c a), ?_⟩
    rw [hg, Fin.cons_zero]
    simp only [Fin.cons_succ, ha]
  | zero =>
    intro r
    exact ⟨0, by rw [map_zero, smul_zero]⟩
  | add y z _ _ hy hz =>
    intro r
    obtain ⟨a, ha⟩ := hy r
    obtain ⟨b, hb⟩ := hz r
    exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
  | smul c y _ hy =>
    intro r
    rw [smul_smul]
    exact hy (r*c)

end Faces

end Masullo.ADIV.PrimeComparison
