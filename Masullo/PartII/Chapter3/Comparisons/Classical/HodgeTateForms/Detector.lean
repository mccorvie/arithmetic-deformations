module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Residue
import Mathlib.RingTheory.Regular.Flat
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Tangent-vector evaluations
on one-cochains modulo boundaries. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open TrivSqZeroExt

section Descent

private theorem descend {U M T : Type u} [AddCommGroup U] [AddCommGroup M] [AddCommGroup T]
    (q : U →+ M) (g : U →+ T) (hs : Function.Surjective q)
    (hg : ∀ x, q x = 0 → g x = 0) : ∃ l : M →+ T, ∀ x, l (q x) = g x := by
  have hk : q.ker ≤ g.ker := fun x h => hg x h
  let s := Function.surjInv hs
  have he : Function.RightInverse s q := Function.rightInverse_surjInv hs
  exact ⟨_, q.liftOfRightInverse_comp_apply s he ⟨g,hk⟩⟩

end Descent

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "j" => RingHom.comp (π) (algebraMap A B)
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation "H" => ModuleCat.carrier (homology (K) 1)
local notation "M" => ModuleCat.carrier (opcycles (K) 1)
local notation "i₁" => ModuleCat.Hom.hom (homologyι (K) 1)
local notation "π₁" => ModuleCat.Hom.hom (pOpcycles (K) 1)

private theorem detector_lift (e : Y →+* T) {Z : Type u} [CommRing Z]
    (b : T →+* Z) (g : Q 1 →+* DualNumber Z) (l : Z →+ T)
    (hl : ∀ x z, l (b x * z) = x * l z)
    (hm : ∀ y, g ((m 1) y) = inlHom Z Z (b (e y)))
    (hd : ∀ w, l (g (red 1 (diagonalDifferential D.algebras 0 w))).snd = 0) :
    ∃ F : M →+ T, (∀ z, F (π₁ z) = l (g z).snd) ∧
      (∀ (a : C) (z : M), F (a • z) = e (algebraMap C Y a) * F z) ∧
      ∀ (y : Y) (z : H), F (i₁ (markedAction D 1 y z)) = e y * F (i₁ z) := by
  let t := l.comp ((sndHom Z Z).toAddMonoidHom.comp g.toAddMonoidHom)
  have hs : Function.Surjective (π₁) :=
    (ModuleCat.epi_iff_surjective ((K).pOpcycles 1)).mp inferInstance
  have ht (x : Q 1) (hx : π₁ x = 0) : t x = 0 := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w,hw⟩ := (fibreClass_eq_zero_iff J D.algebras 0 x).mp hx
    change (red 1) (diagonalDifferential D.algebras 0 w) = red 1 x at hw
    rw [← hw]
    exact hd w
  obtain ⟨F,hF⟩ := descend (π₁).toAddMonoidHom t hs ht
  have he (z : Q 1) : F (π₁ z) = l (g z).snd := hF z
  have mul (y : Y) (w : Q 1) :
      F (π₁ ((m 1) y * w)) = e y * F (π₁ w) := by
    rw [he, he, map_mul, hm, DualNumber.snd_mul, inlHom_apply, fst_inl, snd_inl,
      zero_mul, add_zero, hl]
  refine ⟨F,he,?_,?_⟩
  · intro a z
    obtain ⟨w,rfl⟩ := hs z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    have h : (m 1) (algebraMap C Y (π a)) = algebraMap C (Q 1) (π a) := (D.point ⦋1⦌).over _
    refine Eq.trans ?_ (mul _ w)
    rw [h]
    have hh (u : Q 1) : algebraMap C (Q 1) (π a) * u = π a • u := (Algebra.smul_def _ _).symm
    refine Eq.trans ?_ (congrArg (fun t => F (π₁ t)) (hh w).symm)
    exact congrArg F ((π₁).map_smul _ _).symm
  intro y z
  obtain ⟨w,hw⟩ := hs (i₁ z)
  exact (congrArg F (markedAction_apply D 1 y z w hw.symm)).trans
    ((mul y w).trans (congrArg (fun a => e y * F a) hw))

include N V in
private theorem chart_regular : IsLeftRegular (p.val : R) := by
  have : IsAddTorsionFree A₀ := N.torsionFree
  have := V.smooth
  have hp : IsLeftRegular (p.val : A₀) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have ht := hp.isSMulRegular.of_flat (S := R)
  rw [map_natCast] at ht
  exact ht

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. After reduction by the parameter
every tangent vector gives a functional on cochains modulo boundaries.
On the Bockstein of x it takes the value (δx)ᵖ. -/
theorem detectors (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ e : Y →+* T, RingHom.ker e = Ideal.span {ι h} ∧ (∀ x, e (r x) = qr x ^ p.val) ∧
    ∀ δ : Derivation A₀ R R, ∃ F : M →+ T,
      (∀ (a : C) (z : M), F (a • z) = e (algebraMap C Y a) * F z) ∧
      (∀ (y : Y) (z : H), F (i₁ (markedAction D 1 y z)) = e y * F (i₁ z)) ∧
      ∀ x, F (i₁ (beta D (r x))) = e (r (δ x)) := by
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨e,he,hx,hu⟩ := residue_pair D W hD h hI
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  refine ⟨e,he,hx,fun δ => ?_⟩
  obtain ⟨Z,_,b,f,l,hf,hp,hl,hz,ht⟩ := tangent_test p.val δ (qr)
    Ideal.Quotient.mk_surjective Ideal.mk_ker (chart_regular (N := N) (V := V))
  obtain ⟨g,hm,hd,hg⟩ := hu b f hf hp
  obtain ⟨F, hF, hS, hY⟩ := detector_lift D e b g l hl hm (by
    intro w
    obtain ⟨t,ht'⟩ := hd w
    rw [ht',hz])
  refine ⟨F,hS,hY,fun x => ?_⟩
  have hx' : x ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
  induction hx' using Algebra.adjoin_induction with
  | mem x hx' =>
    let i : V.generators := ⟨x,hx'⟩
    obtain ⟨_,hf'⟩ := markedBockstein_exists D
    obtain ⟨w,hw,_⟩ := (hf' _ _ (D.residue ⦋0⦌ (0,i))).exists
    have hβ : i₁ (beta D (r x)) = π₁ (red 1 w) :=
      beta_apply D _ _ _ (D.residue ⦋0⦌ (0,i)) hw
    refine (congrArg F hβ).trans ((hF _).trans ?_)
    rw [hg i w hw,ht,hx]
  | algebraMap a =>
    have h1 : beta D 1 = 0 := by
      have hβ := beta_leibniz D 1 1
      rw [one_mul, map_one (markedAction D 1)] at hβ
      change beta D 1 = beta D 1 + beta D 1 at hβ
      exact (add_left_cancel ((add_zero _).trans hβ)).symm
    rw [HodgeTateZero.pullback_scalar, ← mul_one (algebraMap C Y _), ← Algebra.smul_def,
      map_smul, h1, smul_zero, map_zero, map_zero, Derivation.map_algebraMap, map_zero, map_zero]
  | add x y _ _ x' y' =>
    rw [map_add, map_add, map_add, map_add, x', y', map_add, map_add, map_add]
  | mul x y _ _ x' y' =>
    rw [map_mul, beta_leibniz, map_add, map_add, hY, hY, x', y', Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul]

end Masullo.ADIV.PrimeComparison.HodgeTateForms
