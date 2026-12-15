module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Diagonals
import TauCeti.RingTheory.DividedPowers.Extension
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

/-! Evaluation at the chosen lift and its differential on the first PD envelope. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open scoped Classical

universe u

open Crystalline DividedPowers MvPolynomial
open scoped Pointwise
attribute [local instance] tensorPowerEnvelopeAlgebra dpMorphismRingHomClass

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u} [Fintype ι]
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)

local notation "S" => DividedPowerRing.carrier s.A
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "Y" n:arg => envelopeCoord (E n)
local notation:max "d" n:arg => lastD s f n

variable {L : Type u} [CommRing L] [Algebra s.A L]
local notation "B" => L ⧸ Ideal.span {(s.p : L)}
local notation "q" => Ideal.Quotient.mk (Ideal.span {(s.p : L)})
local notation "j" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (E 0))
local notation "P₁" => MvPolynomial (Fin 1 × ι) S
local notation "δL" => KaehlerDifferential.D S L

private theorem residue_kernel (g : P₁ →ₐ[S] L)
    (hg : RingHom.ker (tensorPowerPresentation s f 0).toRingHom =
      RingHom.ker ((q).comp g.toRingHom))
    (ε : R 0 →+* L) (he : ε.comp j = g.toRingHom)
    (h : (E 0).object.ideal ≤ RingHom.ker ((q).comp ε)) :
    RingHom.ker ((q).comp ε) = (E 0).object.ideal := by
  obtain ⟨-,u,hu,-,-,hk,-⟩ := dividedPowerEnvelope_factorization _ _ _ _ (E 0)
  refine le_antisymm ?_ h
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (u x)
  have hm : x - j y ∈ (E 0).object.ideal := by
    apply hk.le
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hy.symm.trans (RingHom.congr_fun hu y).symm
  have hy' : j y ∈ RingHom.ker ((q).comp ε) :=
    sub_sub_cancel x (j y) ▸ Ideal.sub_mem _ hx (h hm)
  have hy0 : y ∈ RingHom.ker (tensorPowerPresentation s f 0).toRingHom := by
    rw [hg, ← he]
    exact hy'
  exact sub_add_cancel x (j y) ▸ Ideal.add_mem _ hm
    ((E 0).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hy0))

private theorem lift_eval (hA : s.A.ideal = Ideal.span {(s.p : S)})
    (g : P₁ →ₐ[S] L)
    (hg : RingHom.ker (tensorPowerPresentation s f 0).toRingHom =
      RingHom.ker ((q).comp g.toRingHom)) :
    ∃ ε : R 0 →ₐ[S] L, (∀ x, ε (j x) = g x) ∧
      RingHom.ker ((q).comp ε.toRingHom) = (E 0).object.ideal := by
  let γ := s.A.dividedPowers.mapOfSpanSingleton (algebraMap S L) hA
  let U := DividedPowerRing.of _ _ γ
  let b : DPMorphism s.A.dividedPowers U.dividedPowers :=
    DPMorphism.mk' (s.A.dividedPowers.isDPMorphism_mapOfSpanSingleton (algebraMap S L) hA)
  have hi : U.ideal = Ideal.span {(s.p : L)} := by
    have h := congrArg (Ideal.map (algebraMap S L)) hA
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using h
  have hl : (RingHom.ker (tensorPowerPresentation s f 0).toRingHom).map g.toRingHom ≤ U.ideal := by
    rw [hg, hi, Ideal.map_le_iff_le_comap]
    intro x hx
    change g x ∈ Ideal.span {(s.p : L)}
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (g x) = 0 from hx)
  have hI : s.A.ideal.map (algebraMap S P₁) ≤
      RingHom.ker (tensorPowerPresentation s f 0).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change tensorPowerPresentation s f 0 (algebraMap S P₁ x) = 0
    rw [AlgHom.commutes]
    exact (Ideal.map_eq_bot_iff_le_ker _).mp s.ideal_map_eq_bot hx
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (algebraMap S P₁) hI)
      (IdealPair.Hom.ofDPMorphism b) :=
    ⟨IdealPair.Hom.ofRingHom g.toRingHom hl,
      IdealPair.Hom.ext_toRingHom _ _ (RingHom.ext (g.commutes))⟩
  let u := ((E 0).homEquiv U b).symm t
  have he : u.val.toRingHom.comp j = g.toRingHom := by
    have h := congrArg Subtype.val (((E 0).homEquiv U b).apply_symm_apply t)
    rw [DividedPowerEnvelope.homEquiv_apply] at h
    exact congrArg IdealPair.Hom.toRingHom h
  let ε : R 0 →ₐ[S] L :=
    { u.val.toRingHom with commutes' := fun a => DFunLike.congr_fun u.property a }
  refine ⟨ε, RingHom.congr_fun he, residue_kernel s f g hg _ he ?_⟩
  intro x hx
  have h : u.val.toRingHom x ∈ U.ideal := u.val.ideal_comp (Ideal.mem_map_of_mem _ hx)
  exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hi.le h))

private theorem chain_rule [Algebra.Smooth S L]
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (ε : R 0 →ₐ[S] L) (v : ι → L)
    (hv : ∀ i : Fin 1 × ι, ε (Y 0 i) = v i.2)
    (x : R 0) : δL (ε x) = ∑ i, ε (d 0 i x) • δL (v i) := by
  have h (a : P₁) : δL (ε (j a)) = ∑ i, ε (d 0 i (j a)) • δL (v i) := by
    induction a using MvPolynomial.induction_on with
    | C a =>
      have hj : j (C a) = algebraMap S (R 0) a := RingHom.congr_fun (E 0).algebraMap_comp a
      have hz (i) : d 0 i (algebraMap S (R 0) a) = 0 := by
        obtain ⟨t,ht,-⟩ := PDCoordinate.delta_spec (E 0) (Fin.last 0,i)
        exact (ht _).symm.trans (t.map_ringHom a)
      simp only [hj, ε.commutes, Derivation.map_algebraMap, hz, map_zero, zero_smul,
        Finset.sum_const_zero]
    | add a b ha hb =>
      simp only [map_add, ha, hb, add_smul, Finset.sum_add_distrib]
    | mul_X a i ha =>
      have hX (k) : d 0 k (j (X i)) = if k = i.2 then 1 else 0 := by
        have ht := envelopeDelta_coord (E 0) (Fin.last 0,k) i
        obtain ⟨l,y⟩ := i
        refine ht.trans ?_
        simp only [Prod.mk.injEq, show Fin.last 0 = l from Fin.ext (by omega), true_and]
      have he : ε (j (X i)) = v i.2 := hv i
      simp only [map_mul (j), map_mul ε, Derivation.leibniz, he, ha, lastD_mul,
        hX, map_add, apply_ite ε, map_zero, mul_ite, mul_one, mul_zero, add_smul,
        Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.smul_sum, mul_smul]
  obtain ⟨k,hk,a,ha⟩ := crystallineEnvelope_multiple (E 0) x
  have : Module.Flat L Ω[L⁄S] := Module.Flat.of_projective
  have : Module.Flat S Ω[L⁄S] := Module.Flat.trans S L _
  have ht : IsSMulRegular S (k : S) := by
    obtain ⟨z,hz⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hk) le_rfl
    have h' := hr k
    rw [hz, Nat.cast_mul] at h'
    exact (IsSMulRegular.mul_iff.mp h').1
  apply (Module.Flat.isSMulRegular_of_isRegular (M := Ω[L⁄S]) (isLeftRegular_iff_isRegular.mp ht))
  have h' := h a
  rw [ha] at h'
  simp only [map_nsmul, smul_assoc, ← Finset.smul_sum] at h'
  simpa only [Nat.cast_smul_eq_nsmul] using h'


/-- Lift the polynomial presentation to the ordinary PD envelope using
the extended divided powers on pL. The differential is computed on all
PD coefficients and the mod p kernel is exactly the PD ideal. -/
public theorem augmentation [Algebra.Smooth S L]
    (hA : s.A.ideal = Ideal.span {(s.p : S)})
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (v : ι → L) (hv : Function.Surjective (aeval («R» := S) v))
    (w : B ≃+* s.C) (hw : ∀ z, w (q (aeval v z)) = f z) :
    ∃ ε : R 0 →ₐ[S] L, Function.Surjective ε ∧
      (∀ z, ε (j (mvPolynomialCoprojection S (0 : Fin 1) z)) = aeval v z) ∧
      RingHom.ker ((q).comp ε.toRingHom) = (E 0).object.ideal ∧
      ∀ x, δL (ε x) = ∑ i, ε (d 0 i x) • δL (v i) := by
  let b := rename («R» := S) (Prod.snd : Fin 1 × ι → ι)
  let g : P₁ →ₐ[S] L := (aeval v).comp b
  have hg : RingHom.ker (tensorPowerPresentation s f 0).toRingHom =
      RingHom.ker ((q).comp g.toRingHom) := by
    ext x
    change f (b x) = 0 ↔ q (aeval v (b x)) = 0
    rw [← hw, map_eq_zero_iff _ w.injective]
  obtain ⟨ε,he,hk⟩ := lift_eval s f hA g hg
  have h (z) : ε (j (mvPolynomialCoprojection S (0 : Fin 1) z)) = aeval v z := by
    rw [he, AlgHom.comp_apply]
    exact congrArg (aeval v) (by simp only [b, mvPolynomialCoprojection, rename_rename,
      show (Prod.snd : Fin 1 × ι → ι) ∘ (fun i => ((0 : Fin 1),i)) = id from rfl,
      rename_id, AlgHom.id_apply])
  refine ⟨ε, fun y => ?_, h, hk, chain_rule s f hr ε v ?_⟩
  · obtain ⟨z,rfl⟩ := hv y
    exact ⟨_,h z⟩
  · intro i
    change ε (j (X i)) = _
    rw [he, AlgHom.comp_apply, show b (X i) = X i.2 from rename_X _ _, aeval_X]

end Masullo.ADIV.PrimeComparison.Poincare
