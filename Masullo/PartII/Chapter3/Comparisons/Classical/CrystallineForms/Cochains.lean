module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Completion
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Cofaces
import Mathlib.RingTheory.AdicCompletion.Exactness
import StacksFrontier.RingTheory.AdicCompletion.HomCompletion

/-! Complete, Part II, Chapter 3.

ADIV 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The cochain comparison before and after completion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory HomologicalComplex MvPolynomial

universe u

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)

attribute [local instance] tensorPowerEnvelopeAlgebra

local notation "S" => DividedPowerRing.carrier s.A
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "η" n:arg => AdicCompletion.of (Ideal.span {(s.p : R n)}) (R n)
local notation "I" => Ideal.span {(s.p : S)}
local notation "Δ₀" => ordinaryPDChart s f
local notation "K" => Functor.obj (affineCochains S) Δ₀

section Ordinary

variable {L : Type u} [CommRing L] [Algebra s.A L] [Algebra.Smooth s.A L]
local notation "P" => MvPolynomial ι S
local notation "Ω" => KaehlerDifferential S L
local notation "D" => KaehlerDifferential.D S L
local notation "DR" => KaehlerDifferential.deRhamComplex S L

private theorem coface_sum (x : ι → L)
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (g : ∀ n, R n →ₗ[S] ⋀[L]^n Ω)
    (hg : ∀ n (a : Fin (n+1) → P), g n (crystallineWord s f a) =
      aeval x (a 0) • exteriorPower.ιMulti L n (fun i => D (aeval x (a i.succ))))
    (n : ℕ) (z : R n) :
    g (n+1) (((K).d n (n+1)).hom z) = ((DR).d n (n+1)).hom (g n z) := by
  have hd := (affineCochains_d_apply Δ₀ n z).trans (diagonalDifferential_apply Δ₀ n z)
  refine (congrArg (g (n+1)) hd).trans ?_
  let v (i : Fin (n+2)) : R (n+1) := envelopeReindexAlgHom s f (SimplexCategory.δ i) z
  change g (n+1) (∑ i : Fin (n+2), (-1 : ℤ)^i.val • v i) = _
  have hv (i : Fin (n+2)) :
      g (n+1) (v i) = if i = 0 then ((DR).d n (n+1)).hom (g n z) else 0 :=
    crystallineEnvelopeForms_faces s f x hr (g n) (g (n+1)) (hg n) (hg (n+1)) i z
  rw [map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Fin.val_zero, pow_zero, one_zsmul, hv, ite_eq_left rfl]
  · intro i _
    rw [map_zsmul, hv, ite_eq_right (Fin.succ_ne_zero _)]
    change (-1 : ℤ)^i.succ.val • (0 : ↥(⋀[L]^(n+1) Ω)) = 0
    rw [smul_zero]

/-- The comparison before completion is a degreewise surjective chain
map for a generating family of lifts. -/
theorem crystallineEnvelopeCochain (e : L →ₐ[S] s.C)
    (he : RingHom.ker e.toRingHom ≤ TauCeti.factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x)) (hgen : Algebra.adjoin S (Set.range x) = ⊤)
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S)) :
    ∃ g : K ⟶ DR, (∀ n, Function.Surjective (g.f n)) ∧
      ∀ n (a : Fin (n+1) → P), g.f n (crystallineWord s f a) =
        aeval x (a 0) • exteriorPower.ιMulti L n (fun i => D (aeval x (a i.succ))) := by
  choose g hg using crystallineEnvelopeForms s f e he x hx hr
  refine ⟨{ f n := ModuleCat.ofHom (g n)
            comm' n m h := ?_ }, fun n =>
    crystallineEnvelopeForms_surjective s f x hgen (g n) (hg n), hg⟩
  obtain rfl : n+1 = m := h
  exact ModuleCat.hom_ext (LinearMap.ext fun z => (coface_sum s f x hr g hg n z).symm)

end Ordinary

section Completion

variable {Y : CochainComplex (ModuleCat.{u} s.A) ℕ}
local notation:max "PD" h:arg => Functor.obj (affineCochains S) (completedPDChart s f h)
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (s.p : S)) (ComplexShape.up ℕ)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (s.p : S)) (ComplexShape.up ℕ)
local notation "unitMap" => principalCochainUnit (s.p : S)

/-- Termwise completion of a map from ordinary envelopes, with source
the alternating cochains of the completed cosimplicial algebra. -/
def completePDMap (hf : Function.Surjective f) (g : K ⟶ Y) : PD hf ⟶ (hat).obj Y :=
  (crystallineChartCompletion s f hf).choose.inv ≫ (hat).map g

/-- The completed map restricts to the original map on the full PD
envelope, followed by completion of the target. -/
theorem completePDMap_of (hf : Function.Surjective f) (g : K ⟶ Y) (n : ℕ) (z : R n) :
    (completePDMap s f hf g).f n (η n z) = AdicCompletion.of I (Y.X n) (g.f n z) := by
  let e := (crystallineChartCompletion s f hf).choose
  have h : (e.inv.f n) (η n z) = AdicCompletion.of I (R n) z := by
    have he : e.hom.f n ≫ e.inv.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, e.hom_inv_id]
      rfl
    exact (congrArg (e.inv.f n) ((crystallineChartCompletion s f hf).choose_spec n z).symm).trans
      (ConcreteCategory.congr_hom he _)
  exact (congrArg ((hat).map g |>.f n) h).trans (AdicCompletion.map_of I (g.f n).hom z)

/-- Degreewise surjections stay surjective after completion. -/
theorem completePDMap_surjective (hf : Function.Surjective f) (g : K ⟶ Y) (hg : ∀ n, Function.Surjective (g.f n))
    (n : ℕ) : Function.Surjective ((completePDMap s f hf g).f n) := by
  let e := (crystallineChartCompletion s f hf).choose
  have hi : Function.Surjective (e.inv.f n) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp (by infer_instance)).surjective
  exact (AdicCompletion.map_surjective I (f := (g.f n).hom) (hg n)).comp hi

/-- One can test the remaining quasi-isomorphism modulo p entirely on
the ordinary envelopes and ordinary forms. -/
theorem completePDMap_reduction_iff (hf : Function.Surjective f) (g : K ⟶ Y) :
    QuasiIso ((red).map (completePDMap s f hf g)) ↔ QuasiIso ((red).map g) := by
  let e := (crystallineChartCompletion s f hf).choose
  have h : unitMap K ≫ (hat).map g = g ≫ unitMap Y := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun z => AdicCompletion.map_of I (g.f n).hom z)
  have := isIso_reduction_principalCochainUnit (s.p : S) K
  have := isIso_reduction_principalCochainUnit (s.p : S) Y
  change QuasiIso ((red).map (e.inv ≫ (hat).map g)) ↔ _
  rw [Functor.map_comp, quasiIso_iff_comp_left,
    ← quasiIso_iff_comp_left ((red).map (unitMap K)), ← Functor.map_comp, h,
    Functor.map_comp, quasiIso_iff_comp_right]

/-- In any degree, linear maps on completed cochains into a separated
module with regular factorials are determined by the vertex products. -/
theorem completedPDMap_ext (hf : Function.Surjective f) {M : Type u} [AddCommGroup M] [Module s.A M]
    [IsHausdorff I M] (hr : ∀ k : ℕ, IsSMulRegular M (k.factorial : S)) (n : ℕ)
    (a b : (PD hf).X n →ₗ[S] M)
    (hab : ∀ t : Fin (n+1) → MvPolynomial ι S,
      a (η n (crystallineWord s f t)) = b (η n (crystallineWord s f t))) : a = b := by
  let e := (crystallineChartCompletion s f hf).choose
  let u₀ : AdicCompletion I (R n) →ₗ[S] (PD hf).X n := (e.hom.f n).hom
  let v := u₀.comp (AdicCompletion.of I (R n))
  have hv (z : R n) : v z = η n z := (crystallineChartCompletion s f hf).choose_spec n z
  have h : a.comp v = b.comp v := by
    apply crystallineEnvelope_ext s f hr
    intro t
    exact (congrArg a (hv _)).trans ((hab t).trans (congrArg b (hv _)).symm)
  have hu : a.comp u₀ = b.comp u₀ :=
    AdicCompletion.linearMap_ext_of (Submodule.fg_span_singleton _) _ _
      (fun z => DFunLike.congr_fun h z)
  have hs : Function.Surjective u₀ :=
    ((ConcreteCategory.isIso_iff_bijective (e.hom.f n)).mp (by infer_instance)).surjective
  exact LinearMap.ext fun y => by
    obtain ⟨z, rfl⟩ := hs y
    exact DFunLike.congr_fun hu z

end Completion

end Masullo.ADIV.PrimeComparison
