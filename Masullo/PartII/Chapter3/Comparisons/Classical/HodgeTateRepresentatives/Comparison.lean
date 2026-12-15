module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (Complete II.3.8.3.1, p. 209).
The ordinary toric and tensor-power presentations have the same ideal.
Their canonical PD comparison intertwines the two coface actions and
identifies the reduction of the underlying modules with the ring quotients. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open Crystalline CategoryTheory MvPolynomial
open scoped Simplicial Pointwise

universe u

section Envelopes

variable {D : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {c : D →+* P} {I J : Ideal P} {hI : D.ideal.map c ≤ I} {hJ : D.ideal.map c ≤ J}
    (E : DividedPowerEnvelope D c I hI) (F : DividedPowerEnvelope D c J hJ)

private theorem pd_map_ext (M : DividedPowerRing.{u}) {f g : E.object →+* M}
    (hf : E.object.dividedPowers.IsDPMorphism M.dividedPowers f)
    (hg : E.object.dividedPowers.IsDPMorphism M.dividedPowers g)
    (h : f.comp E.algebraMap.toRingHom = g.comp E.algebraMap.toRingHom) : f = g := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E M (.mk' hf) (.mk' hg) ?_ h)
  apply DividedPowers.DPMorphism.ext
  have hc : f.comp E.structureMap.toRingHom = g.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  exact funext (RingHom.congr_fun hc)

private theorem pd_equiv (h : I = J) :
    ∃ e : E.object ≃+* F.object,
      E.object.dividedPowers.IsDPMorphism F.object.dividedPowers e.toRingHom ∧
      e.toRingHom.comp E.algebraMap.toRingHom = F.algebraMap.toRingHom := by
  subst J
  obtain ⟨f,hf,df⟩ := AffineCharts.envelope_exists E F.object F.algebraMap.toRingHom
    F.algebraMap.ideal_comp (by rw [F.algebraMap_comp]; exact F.structureMap.isDPMorphism)
  obtain ⟨g,hg,dg⟩ := AffineCharts.envelope_exists F E.object E.algebraMap.toRingHom
    E.algebraMap.ideal_comp (by rw [E.algebraMap_comp]; exact E.structureMap.isDPMorphism)
  have l : g.comp f = RingHom.id _ := by
    apply pd_map_ext E E.object (dg.comp _ df) (DividedPowers.DPMorphism.id _).isDPMorphism
    rw [RingHom.comp_assoc, hf, hg]
    rfl
  have r : f.comp g = RingHom.id _ := by
    apply pd_map_ext F F.object (df.comp _ dg) (DividedPowers.DPMorphism.id _).isDPMorphism
    rw [RingHom.comp_assoc, hg, hf]
    rfl
  exact ⟨{ f with invFun := g, left_inv := RingHom.congr_fun l, right_inv := RingHom.congr_fun r },
    df, hf⟩

end Envelopes

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (Z : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "𝓢" => CrystallineFibre.situation N Z
local notation "ε" => CrystallineFibre.presentation N Z V
local notation "K" => Functor.obj (affineCochains S) (ordinaryPDChart 𝓢 ε)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)
local notation "env" n:arg => CrystallineFibre.envelope Z (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "PD" n:arg => DividedPowerEnvelope.object (env n)
local notation "T" n:arg => DividedPowerRing.carrier (PD n)
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (T n))
local notation:max "bar" n:arg => (T n) ⧸ pI (T n)
local notation:max "j" n:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (env n))
local notation:max "E" n:arg => tensorPowerEnvelope 𝓢 ε n
local notation:max "k" n:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (E n))

local notation "qr" => Ideal.Quotient.mk (pI R)
local notation:max "Vars" n:arg => Fin (n+1) × V.generators

private theorem same_presentation (n : ℕ) :
    (tensorPowerPresentation 𝓢 ε n).toRingHom =
      eval₂Hom Z.residue (fun i : Vars n => qr i.2.val) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    exact ((tensorPowerPresentation 𝓢 ε n).commutes a).trans (eval₂Hom_C _ _ _).symm
  · intro i
    change (ε) (rename Prod.snd (X i)) = _
    rw [rename_X]
    refine Eq.trans ?_ (eval₂Hom_X' Z.residue (fun l : Vars n => qr l.2.val) i).symm
    exact aeval_X (R := (𝓢).A) (S₁ := (𝓢).C) (fun v : V.generators => qr (v : R)) i.2

private theorem compare_exists (n : ℕ) :
    ∃ e : T n ≃+* (E n).object,
      (PD n).dividedPowers.IsDPMorphism (E n).object.dividedPowers e.toRingHom ∧
      e.toRingHom.comp (j n) = k n :=
  pd_equiv (env n) (E n) ((HodgeTateZero.toric_ideal V Z n).trans
    (congrArg RingHom.ker (same_presentation N Z V n).symm))

/-- Integral identification of the toric PD envelope with the ordinary
tensor-power envelope used by the Poincaré comparison. -/
def pdOrdinaryEquiv (n : ℕ) : T n ≃+* (E n).object :=
  (compare_exists N Z V n).choose

/-- The comparison preserves divided powers and fixes all polynomials. -/
theorem pdOrdinaryEquiv_spec (n : ℕ) :
    let e := pdOrdinaryEquiv N Z V n
    (PD n).dividedPowers.IsDPMorphism (E n).object.dividedPowers e.toRingHom ∧
      e.toRingHom.comp (j n) = k n :=
  (compare_exists N Z V n).choose_spec

section Faces

local notation:max "e" n:arg => RingEquiv.toRingHom (pdOrdinaryEquiv N Z V n)
local notation:max "d" i:arg => envelopeReindex 𝓢 ε (SimplexCategory.δ i)
local notation:max "c" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (env n))

private theorem compare_face (n : ℕ) (i : Fin (n+2)) (f : T n →+* T (n+1))
    (hf : (PD n).dividedPowers.IsDPMorphism (PD (n+1)).dividedPowers f)
    (hc : f.comp (c n) = c (n+1))
    (hx : ∀ a t, f (j n (X (a,t))) =
      j (n+1) (X ((SimplexCategory.δ i).toOrderHom a,t))) :
    (e (n+1)).comp f = (d i).val.toRingHom.comp (e n) := by
  have hpoly : f.comp (j n) = (j (n+1)).comp
      (rename (simplexVariableMap (ι := V.generators) (SimplexCategory.δ i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [← (env n).algebraMap_comp, ← (env (n+1)).algebraMap_comp] at hc
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
      exact RingHom.congr_fun hc a
    rintro ⟨a,t⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
    exact hx a t
  obtain ⟨hd,hj⟩ := pdOrdinaryEquiv_spec N Z V n
  obtain ⟨hd',hj'⟩ := pdOrdinaryEquiv_spec N Z V (n+1)
  apply pd_map_ext (env n) (E (n+1)).object (hd'.comp _ hf) ((d i).val.isDPMorphism.comp _ hd)
  rw [RingHom.comp_assoc, hpoly, ← RingHom.comp_assoc, hj', RingHom.comp_assoc, hj]
  exact RingHom.ext fun z => (envelopeReindex_polynomial 𝓢 ε (SimplexCategory.δ i) z).symm

end Faces

section Reduction

private theorem mod_equiv {U M Λ : Type u} [CommRing U] [CommRing M] [CommRing Λ]
    [Algebra Λ M] (p : ℕ) (e : U ≃+* M) :
    ∃ a : (U ⧸ Ideal.span {(p : U)}) ≃+ QuotSMulTop (p : Λ) M,
      ∀ x, a (Ideal.Quotient.mk _ x) = Submodule.Quotient.mk (e x) := by
  let Q := (p : Λ) • (⊤ : Submodule Λ M)
  let f := Q.mkQ.toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom
  have h : (Ideal.span {(p : U)}).toAddSubgroup = f.ker := by
    ext x
    change x ∈ Ideal.span {(p : U)} ↔ Q.mkQ (e x) = 0
    rw [Ideal.mem_span_singleton, ← map_dvd_iff e, map_natCast, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Submodule.mem_top, true_and,
      dvd_def, eq_comm]
  have hs : Function.Surjective f := Q.mkQ_surjective.comp e.surjective
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs), fun _ => rfl⟩

local notation "Kp" => Functor.obj red K
local notation:max "pr" n:arg => Submodule.mkQ ((p.val : S) • (⊤ : Submodule S (ModuleCat.carrier (HomologicalComplex.X K n))))

private theorem reduced_exists (n : ℕ) :
    ∃ a : bar n ≃+ (Kp).X n, ∀ x, a (q n x) = pr n (pdOrdinaryEquiv N Z V n x) := by
  let : Algebra S (E n).object := tensorPowerEnvelopeAlgebra 𝓢 ε n
  exact mod_equiv (Λ := S) p.val (pdOrdinaryEquiv N Z V n)

/-- The reduced toric presentation in the actual source of the reduced
ordered map. -/
def pdReductionEquiv (n : ℕ) : bar n ≃+ (Kp).X n :=
  (reduced_exists N Z V n).choose

/-- On ordinary representatives the module reduction is the ring
reduction transported by the integral PD equivalence. -/
theorem pdReductionEquiv_mk (n : ℕ) (x : T n) :
    pdReductionEquiv N Z V n (q n x) = pr n (pdOrdinaryEquiv N Z V n x) :=
  (reduced_exists N Z V n).choose_spec x

local notation:max "δ" i:arg => envelopeReindex 𝓢 ε (SimplexCategory.δ i)

private theorem reduced_face (n : ℕ) (i : Fin (n+2)) (x : T n) :
    pdReductionEquiv N Z V (n+1) (pdCoface V Z n i (q n x)) =
      pr (n+1) ((δ i).val (pdOrdinaryEquiv N Z V n x)) := by
  obtain ⟨f,hf,hc,hx,hq⟩ := pdCoface_spec V Z n i
  rw [hq, pdReductionEquiv_mk]
  exact congrArg (pr (n+1)) (RingHom.congr_fun (compare_face N Z V n i f hf hc hx) x)

/-- The comparison commutes with the full alternating differential
on the ring quotients, including classes of divided powers. -/
theorem pdReductionEquiv_d (n : ℕ) (x : bar n) :
    pdReductionEquiv N Z V (n+1) (pdDifferential V Z n x) =
      (Kp).d n (n+1) (pdReductionEquiv N Z V n x) := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [pdReductionEquiv_mk]
  let a := pdOrdinaryEquiv N Z V n z
  change _ = pr (n+1) ((K).d n (n+1) a)
  have hd := (affineCochains_d_apply (ordinaryPDChart 𝓢 ε) n a).trans
    (diagonalDifferential_apply (ordinaryPDChart 𝓢 ε) n a)
  refine Eq.trans ?_ (congrArg (pr (n+1)) hd.symm)
  let v (i : Fin (n+2)) : (K).X (n+1) := (δ i).val a
  change _ = pr (n+1) (∑ i, (-1 : ℤ) ^ i.val • v i)
  rw [pdDifferential_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, reduced_face]
  rfl

end Reduction

end Masullo.ADIV.PrimeComparison.HodgeTateCup
