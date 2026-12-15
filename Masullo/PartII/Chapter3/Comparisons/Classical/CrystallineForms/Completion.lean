module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.DeRham
import StacksFrontier.RingTheory.AdicCompletion.HomCompletion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! Complete, Part II, Chapter 3.

ADIV 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The cosimplicial PD chart and termwise completion over the base ring. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory HomologicalComplex MvPolynomial
open scoped Simplicial

universe u

section ChangeRing

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] (p : ℕ)
local notation:max "I" R:arg => Ideal.span {(p : R)}
local notation "P" => AdicCompletion (I S) T
local notation "Q" => AdicCompletion (I T) T

/-- The two completions of an algebra at a natural number agree as
modules over the base. Compare the quotients at each precision. -/
private theorem completion_equiv :
    ∃ e : P ≃ₗ[S] Q, ∀ x, e (AdicCompletion.of (I S) T x) = AdicCompletion.of (I T) T x := by
  have hi : I T = (I S).map (algebraMap S T) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e (n : ℕ) :=
    Submodule.quotEquivOfEqRestrictScalars ((I S)^n • ⊤ : Submodule S T)
      ((I T)^n • ⊤ : Submodule T T)
      (by rw [hi, ← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
        Submodule.restrictScalars_top])
  let f (n : ℕ) := (e n).symm.toLinearMap.comp
    ((AdicCompletion.eval (I T) T n).restrictScalars S)
  have h {m n : ℕ} (hm : m ≤ n) :
      (AdicCompletion.transitionMap (I S) T hm).comp (f n) = f m := by
    apply LinearMap.ext
    intro y
    change AdicCompletion.transitionMap (I S) T hm ((e n).symm (y.val n)) = (e m).symm (y.val m)
    rw [← y.property hm]
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (y.val n)
    rw [← hz]
    simp only [e, Submodule.mkQ_apply, AdicCompletion.transitionMap_mk,
      Submodule.quotEquivOfEqRestrictScalars_symm_mk]
  let l : Q →ₗ[S] P := AdicCompletion.lift (I S) f h
  have hl (x : Q) (n : ℕ) : (l x).val n = (e n).symm (x.val n) := rfl
  have hinj : Function.Injective l := by
    intro x y hxy
    apply AdicCompletion.ext
    intro n
    apply (e n).symm.injective
    rw [← hl, ← hl, hxy]
  have hsur : Function.Surjective l := by
    intro y
    have he {m n : ℕ} (hm : m ≤ n) :
        AdicCompletion.transitionMap (I T) T hm (e n (y.val n)) = e m (y.val m) := by
      rw [← y.property hm]
      obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (y.val n)
      rw [← hz]
      simp only [e, Submodule.mkQ_apply, AdicCompletion.transitionMap_mk,
        Submodule.quotEquivOfEqRestrictScalars_mk]
    refine ⟨⟨fun n => e n (y.val n), fun hm => he hm⟩, AdicCompletion.ext fun n => ?_⟩
    exact (e n).symm_apply_apply _
  let u := LinearEquiv.ofBijective l ⟨hinj, hsur⟩
  refine ⟨u.symm, fun x => u.symm_apply_eq.mpr ?_⟩
  exact (AdicCompletion.ext fun n =>
    Submodule.quotEquivOfEqRestrictScalars_symm_mk _ _ _ _).symm

end ChangeRing

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
attribute [local instance] tensorPowerEnvelopeAlgebra
local notation "S" => DividedPowerRing.carrier s.A
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "η" n:arg => AdicCompletion.of (Ideal.span {(s.p : R n)}) (R n)
local notation "I" => Ideal.span {(s.p : S)}
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (s.p : S)) (ComplexShape.up ℕ)

/-- The ordinary cosimplicial algebra of PD envelopes, before completion. -/
@[expose] def ordinaryPDChart : CosimplicialObject (CommAlgCat.{u} S) where
  obj a := CommAlgCat.of S (R a.len)
  map θ := CommAlgCat.ofHom (envelopeReindexAlgHom s f θ)
  map_id a := CommAlgCat.hom_ext (AlgHom.ext (envelopeReindex_id s f a))
  map_comp θ φ := CommAlgCat.hom_ext (AlgHom.ext (envelopeReindex_comp s f θ φ))

local notation "Δ₀" => ordinaryPDChart s f
local notation:max "Δ" h:arg => completedPDChart s f h
local notation "K" => Functor.obj (affineCochains S) Δ₀
local notation:max "PD" h:arg => Functor.obj (affineCochains S) (Δ h)

private theorem differential_of (hf : Function.Surjective f) (n : ℕ) (z : R n) :
    ((PD hf).d n (n+1)).hom (η n z) = η (n+1) (((K).d n (n+1)).hom z) := by
  have e := (affineCochains_d_apply (Δ hf) n (η n z)).trans (diagonalDifferential_apply (Δ hf) n (η n z))
  have g := (affineCochains_d_apply Δ₀ n z).trans (diagonalDifferential_apply Δ₀ n z)
  refine e.trans (Eq.trans ?_ (congrArg (η (n+1)) g.symm))
  let v (i : Fin (n+2)) : R (n+1) := envelopeReindexAlgHom s f (SimplexCategory.δ i) z
  refine Eq.trans ?_ (map_sum (η (n+1)) (fun i => (-1 : ℤ)^i.val • v i) Finset.univ).symm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Eq.trans ?_ (map_zsmul (η (n+1)) ((-1 : ℤ)^i.val) (v i)).symm
  exact congrArg (((-1 : ℤ)^i.val) • ·)
    (adicCompletionRingMap_of (envelopeReindex s f (SimplexCategory.δ i)).val.toRingHom
      (map_pAdicIdeal_le s.p _) z)

/-- The comparison of the two p-adic completions commutes with the
alternating coface differential and identifies the ordinary inputs. -/
theorem crystallineChartCompletion (hf : Function.Surjective f) :
    ∃ e : (hat).obj K ≅ PD hf, ∀ (n : ℕ) (z : R n),
      (e.hom.f n) (AdicCompletion.of I (R n) z) = η n z := by
  choose l hl using fun n => completion_equiv S (R n) s.p
  let u (n : ℕ) : ((hat).obj K).X n ≅ (PD hf).X n := (l n).toModuleIso
  suffices hu : ∀ n m, (ComplexShape.up ℕ).Rel n m →
      (u n).hom ≫ (PD hf).d n m = ((hat).obj K).d n m ≫ (u m).hom from
    ⟨Hom.isoOfComponents u hu, hl⟩
  intro n m h
  obtain rfl : n+1 = m := h
  have : IsAdicComplete I ((PD hf).X (n+1)) :=
    (IsAdicComplete.span_natCast_iff («S» := R (n+1)) («R» := S)
      (M := AdicCompletion (Ideal.span {(s.p : R (n+1))}) (R (n+1))) s.p).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  apply ModuleCat.hom_ext
  apply AdicCompletion.linearMap_ext_of (Submodule.fg_span_singleton (s.p : S))
  intro z
  refine (congrArg ((PD hf).d n (n+1)).hom (hl n z)).trans ?_
  refine (differential_of s f hf n z).trans ?_
  exact (hl (n+1) _).symm.trans
    (congrArg (l (n+1)) (AdicCompletion.map_of I ((K).d n (n+1)).hom z).symm)

end Masullo.ADIV.PrimeComparison
