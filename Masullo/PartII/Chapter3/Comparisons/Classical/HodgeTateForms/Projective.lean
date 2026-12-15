module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Detector
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Testing divisibility of base-changed one-forms by tangent vectors. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Scalars

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

private theorem reflect_dvd (p a z : R) (ha : a ∣ p)
    (hz : let q := algebraMap R (AdicCompletion (Ideal.span {p}) R)
          q a ∣ q z) : a ∣ z := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨y,hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := Ideal.span {p}) (Submodule.fg_span_singleton _) 1 w
  have hm : z - a*y ∈ Ideal.span {p} ^ 1 := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp
    rw [map_sub, map_mul, hw, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hy
  rw [pow_one, Ideal.mem_span_singleton] at hm
  exact (dvd_sub_left (dvd_mul_right a y)).mp (ha.trans hm)

private theorem projective_test {M : Type u} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] [Module.Finite R M] [Module.Projective R M]
    (a : S) (x : S ⊗[k] M)
    (hx : ∀ l : M →ₗ[R] R, ∃ z, ((l.restrictScalars k).baseChange S) x = a • z) :
    ∃ y, x = a • y := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := Pi.basisFun R (Fin n)
  let l (i : Fin n) := (e.coord i).comp g
  let b (i : Fin n) := f (e i)
  have hs (v : M) : ∑ i, l i v • b i = v := by
    have h := congrArg f (e.sum_repr (g v))
    rw [map_sum, ← LinearMap.comp_apply, hfg, LinearMap.id_apply] at h
    simp only [map_smul] at h
    exact h
  let c (i : Fin n) := ((l i).restrictScalars k).baseChange S
  let d (i : Fin n) := ((LinearMap.toSpanSingleton R M (b i)).restrictScalars k).baseChange S
  have hd (u : S ⊗[k] M) : ∑ i, d i (c i u) = u := by
    induction u using TensorProduct.inductionOn with
    | add v w h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
    | tmul s v =>
      simp only [d, c, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, ← TensorProduct.tmul_sum, hs]
  choose y hy using fun i => hx (l i)
  refine ⟨∑ i, d i (y i), (hd x).symm.trans ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, ← hy]

end Scalars

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "i₁" => ModuleCat.Hom.hom (homologyι (K) 1)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)

private theorem algebraic_test (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : C ⊗[A₀] Ω, (∃ v, i₁ (oriented D (AdicCompletion.of I _ x)) = j h • v) →
      ∃ y, x = j h • y := by
  let := (completedResidue G p).toAlgebra
  intro x hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨e,he,_,ht⟩ := detectors D hD h hI
  let X := C ⊗[A₀] R
  let α := algebraMap X (AdicCompletion (pI X) X)
  have hα (c : C) : algebraMap C Y c = α (algebraMap C X c) :=
    IsScalarTower.algebraMap_apply C X (AdicCompletion (pI X) X) c
  let u := exteriorPower.oneEquiv R (KaehlerDifferential A₀ R)
  have := V.smooth
  let := Module.Finite.equiv u.symm
  let := Module.Projective.of_equiv u.symm
  apply projective_test (R := R)
  intro l
  let δ := (l.comp u.symm.toLinearMap).compDer (KaehlerDifferential.D A₀ R)
  obtain ⟨F,hF,hY,hδ⟩ := ht δ
  let s := (l.restrictScalars A₀).baseChange C
  let f := F.comp (((i₁).comp ((oriented D).comp (AdicCompletion.of I _))).toAddMonoidHom)
  let g := (e.comp α).toAddMonoidHom.comp s.toAddMonoidHom
  have eq : f x = g x := by
    apply algebraic_ext (fun c z => e (algebraMap C Y c) * z)
    · intro c w
      change F (i₁ (oriented D (AdicCompletion.of I _ (c • w)))) = _
      rw [map_smul, map_smul, map_smul, hF]
      rfl
    · intro c w
      change e (α (s (c • w))) = e (algebraMap C Y c) * e (α (s w))
      rw [map_smul, Algebra.smul_def, map_mul, hα]
      exact map_mul e _ _
    intro t a
    let b := exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R a)
    change F (i₁ (oriented D (AdicCompletion.of I _ (1 ⊗ₜ[A₀] (t • b))))) =
      e (α (s (1 ⊗ₜ[A₀] (t • b))))
    rw [oriented_apply, hY, hδ, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      map_smul, smul_eq_mul]
    have hb : l b = δ a := by
      change l b = l (u.symm (KaehlerDifferential.D A₀ R a))
      exact congrArg l (u.symm_apply_eq.mpr (exteriorPower.oneEquiv_ιMulti _).symm).symm
    rw [hb, ← map_mul, ← map_mul]
    rfl
  have hz : α (s x) ∈ RingHom.ker e := by
    change g x = 0
    rw [← eq]
    change F (i₁ (oriented D (AdicCompletion.of I _ x))) = 0
    have ha : e (ι h) = 0 := RingHom.mem_ker.mp (he.symm ▸ Ideal.mem_span_singleton_self _)
    rw [hv, hF, show e (algebraMap C Y (j h)) = 0 from ha, zero_mul]
  rw [he] at hz
  have hdiv : algebraMap C Y (j h) ∣ α (s x) := Ideal.mem_span_singleton.mp hz
  rw [hα] at hdiv
  have ha := map_dvd (algebraMap C X) (parameter_dvd (N := N) (p := p) h hI).1
  rw [map_natCast] at ha
  obtain ⟨y,hy⟩ := reflect_dvd _ _ _ ha hdiv
  exact ⟨y, hy.trans (Algebra.smul_def _ _).symm⟩

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. On the closed fibre the
Bockstein symbols are independent even in one-cochains modulo boundaries.
Here h generates the original prism ideal, not the Cartier ideal. -/
theorem oriented_reflects_parameter (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W, (∃ v, i₁ (oriented D x) = j h • v) → ∃ y, x = j h • y := by
  let := (completedResidue G p).toAlgebra
  intro x hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨u,z,hz⟩ := approximate (p.val : C) x 1
  obtain ⟨c,hc⟩ := (parameter_dvd (N := N) (p := p) h hI).1
  rw [pow_one] at hz
  have hz := hz.trans ((congrArg (· • z) hc).trans (mul_smul _ _ _))
  have hu : AdicCompletion.of I _ u = x - j h • c • z := by
    rw [← hz, sub_sub_cancel]
  obtain ⟨w,hw⟩ := algebraic_test D hD h hI u ⟨v - i₁ (oriented D (c • z)), by
    rw [hu, map_sub, map_sub, map_smul, map_smul, hv, smul_sub]⟩
  refine ⟨AdicCompletion.of I _ w + c • z, ?_⟩
  rw [smul_add, ← map_smul, ← hw, ← hz, add_sub_cancel]

end Masullo.ADIV.PrimeComparison.HodgeTateForms
