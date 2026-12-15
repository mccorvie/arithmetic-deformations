module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Natural
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Multiplicativity on arbitrary completed exterior powers. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct

universe u

section Bilinear

variable {R M N P : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (S : Type u) [CommRing S] [Algebra R S] (I : Ideal R)
    (f : M →ₗ[R] N →ₗ[R] P)

/-- Extension of scalars in both arguments of a bilinear map. -/
private def extend₂ : S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S ⊗[R] P :=
  ((LinearMap.baseChangeHom R S N P).comp f).liftBaseChange S

private theorem extend₂_tmul (a b : S) (x : M) (y : N) :
    extend₂ S f (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a*b) ⊗ₜ[R] f x y := by
  rw [extend₂, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- Complete first in the second argument, then in the first. -/
private def complete₂ (hI : I.FG) :
    AdicCompletion I M →ₗ[R] AdicCompletion I N →ₗ[R] AdicCompletion I P :=
  let g := ((AdicCompletion.map I).comp f).restrictScalars₁₂ R R
  letI : IsAdicComplete I (AdicCompletion I P) := AdicCompletion.isAdicComplete hI
  (((AdicCompletion.map I).comp g.flip).restrictScalars₁₂ R R).flip.compr₂
    (AdicCompletion.ofLinearEquiv I (AdicCompletion I P)).symm.toLinearMap

private theorem complete₂_of (hI : I.FG) (x : M) (y : N) :
    complete₂ I f hI (AdicCompletion.of I _ x) (AdicCompletion.of I _ y) =
      AdicCompletion.of I _ (f x y) := by
  let g := ((AdicCompletion.map I).comp f).restrictScalars₁₂ R R
  let : IsAdicComplete I (AdicCompletion I P) := AdicCompletion.isAdicComplete hI
  change (AdicCompletion.ofLinearEquiv I (AdicCompletion I P)).symm
    (AdicCompletion.map I (g.flip (AdicCompletion.of I _ y)) (AdicCompletion.of I _ x)) = _
  rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  rfl

end Bilinear

section Square

variable {k S R U M N P : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing U]
    [Algebra k S] [Algebra k R] [Algebra R U] [Algebra S U]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module k M] [Module k N] [Module k P] [Module R M] [Module R N] [Module R P]
    [IsScalarTower k R M] [IsScalarTower k R N] [IsScalarTower k R P] (s : S)

local notation "I" => Ideal.span (Set.singleton s)
local notation "W" X:arg => AdicCompletion I (S ⊗[k] X)
local notation:max "inc" X:arg x:arg => AdicCompletion.of I (S ⊗[k] X) (1 ⊗ₜ[k] x)

private theorem completed_product [IsHausdorff I (U ⊗[R] P)]
    (f : M →ₗ[R] N →ₗ[R] P)
    (a : W M →ₗ[S] U ⊗[R] M) (b : W N →ₗ[S] U ⊗[R] N) (c : W P →ₗ[S] U ⊗[R] P)
    (ha : ∀ x, a (inc M x) = 1 ⊗ₜ[R] x) (hb : ∀ y, b (inc N y) = 1 ⊗ₜ[R] y)
    (hc : ∀ z, c (inc P z) = 1 ⊗ₜ[R] z) (x : W M) (y : W N) :
    c (complete₂ I (extend₂ S (f.restrictScalars₁₂ k k)) (Submodule.fg_span_singleton _) x y) =
      extend₂ U f (a x) (b y) := by
  let g := complete₂ I (extend₂ S (f.restrictScalars₁₂ k k)) (Submodule.fg_span_singleton _)
  let t := (extend₂ U f).restrictScalars₁₂ S S
  have he (m : M) : c.comp (g (inc M m)) = (t (a (inc M m))).comp b := by
    apply completedTensor_ext
    intro n
    change c (complete₂ I (extend₂ S (f.restrictScalars₁₂ k k)) (Submodule.fg_span_singleton _)
      (inc M m) (inc N n)) = extend₂ U f (a (inc M m)) (b (inc N n))
    erw [complete₂_of, extend₂_tmul, one_mul, hc, ha, hb, extend₂_tmul, one_mul]
    rfl
  have he' : c.comp (g.flip y) = (t.flip (b y)).comp a := by
    apply completedTensor_ext
    intro m
    exact LinearMap.congr_fun (he m) y
  exact LinearMap.congr_fun he' x

end Square

section Forms

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R]

variable (k R) (s : S)
local notation "I" => Ideal.span (Set.singleton s)

local notation "Ω" => KaehlerDifferential k R
local notation "W" n:arg => AdicCompletion I (S ⊗[k] (⋀[R]^n Ω))

/-- Exterior multiplication on completed, base-changed forms. -/
def completedWedge (i j : ℕ) : W i →ₗ[S] W j →ₗ[S] W (i+j) :=
  complete₂ I (extend₂ S ((exteriorPower.wedge R Ω i j).restrictScalars₁₂ k k))
    (Submodule.fg_span_singleton _)

theorem completedWedge_apply (i j : ℕ) (x : ⋀[R]^i Ω) (y : ⋀[R]^j Ω) :
    completedWedge k R s i j (AdicCompletion.of I _ (1 ⊗ₜ[k] x))
      (AdicCompletion.of I _ (1 ⊗ₜ[k] y)) =
    AdicCompletion.of I _ (1 ⊗ₜ[k] exteriorPower.wedge R Ω i j x y) := by
  erw [completedWedge, complete₂_of, extend₂_tmul, one_mul]
  rfl

end Forms

section Products

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation "r" => pullbackCoordinate G R p
local notation "Ω" => KaehlerDifferential A₀ R
local notation "T" n:arg => Y ⊗[R] (⋀[R]^n Ω)
local notation "F" n:arg => ⋀[R]^n Ω
local notation "P" => Ideal.span {(p.val : C)}
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] F n)

theorem symbol_append {i j : ℕ} (v : Fin i → Y) (w : Fin j → Y) :
    symbol D (i+j) (Fin.append v w) =
      cup E (rfl : i+j = i+j) (symbol D i v) (symbol D j w) := by
  rw [symbol_split D (rfl : i+j = i+j)]
  have hl : (fun k : Fin i => Fin.append v w ⟨k.val, by omega⟩) = v :=
    funext (Fin.append_left v w)
  have hr : (fun k : Fin j => Fin.append v w ⟨i+k.val, by omega⟩) = w :=
    funext (Fin.append_right v w)
  rw [hl, hr]

private theorem append_exact {M L : Type u} {i j : ℕ} (f : M → L) (v : Fin i → M) (w : Fin j → M) :
    Fin.append (f ∘ v) (f ∘ w) = f ∘ Fin.append v w := by
  funext k
  cases k using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem action_product {i j : ℕ} (y z : Y) (v : Fin i → R) (w : Fin j → R) :
    markedAction D (i+j) (y*z) (symbol D (i+j) (r ∘ Fin.append v w)) =
      cup E (rfl : i+j = i+j) (markedAction D i y (symbol D i (r ∘ v)))
        (markedAction D j z (symbol D j (r ∘ w))) := by
  rw [← append_exact, symbol_append, cup_action_left, cup_action_right, map_mul]
  rfl

private theorem tensor_cup (i j : ℕ) :
    letI : Algebra R Y := (r).toAlgebra
    let := Module.compHom (H i) (markedAction D i).toRingHom
    let := Module.compHom (H j) (markedAction D j).toRingHom
    let := Module.compHom (H (i+j)) (markedAction D (i+j)).toRingHom
    ∀ (f : T i →ₗ[Y] (H i)) (g : T j →ₗ[Y] (H j)) (h : T (i+j) →ₗ[Y] (H (i+j))),
      (∀ v : Fin i → R, f (1 ⊗ₜ[R]
        exteriorPower.ιMulti R i (fun k => KaehlerDifferential.D A₀ R (v k))) =
          symbol D i (r ∘ v)) →
      (∀ w : Fin j → R, g (1 ⊗ₜ[R]
        exteriorPower.ιMulti R j (fun k => KaehlerDifferential.D A₀ R (w k))) =
          symbol D j (r ∘ w)) →
      (∀ u : Fin (i+j) → R, h (1 ⊗ₜ[R]
        exteriorPower.ιMulti R (i+j) (fun k => KaehlerDifferential.D A₀ R (u k))) =
          symbol D (i+j) (r ∘ u)) →
      ∀ (x : T i) (y : T j), h (extend₂ Y (exteriorPower.wedge R Ω i j) x y) =
        cup E (rfl : i+j = i+j) (f x) (g y) := by
  let : Algebra R Y := (r).toAlgebra
  let := Module.compHom (H i) (markedAction D i).toRingHom
  let := Module.compHom (H j) (markedAction D j).toRingHom
  let := Module.compHom (H (i+j)) (markedAction D (i+j)).toRingHom
  intro _ _ _ f g h hf hg hh x y
  let b := extend₂ Y (exteriorPower.wedge R Ω i j)
  let c := cup E (rfl : i+j = i+j)
  have he (y : T j) : h.toAddMonoidHom.comp (b.flip y).toAddMonoidHom =
      (c.flip (g y)).toAddMonoidHom.comp f.toAddMonoidHom := by
    apply formsTensor_ext
    intro a v
    let m := a ⊗ₜ[R] exteriorPower.ιMulti R i (fun k => KaehlerDifferential.D A₀ R (v k))
    have e : h.toAddMonoidHom.comp (b m).toAddMonoidHom =
        (c (f m)).toAddMonoidHom.comp g.toAddMonoidHom := by
      apply formsTensor_ext
      intro d w
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, b, m, extend₂_tmul,
        exteriorPower.wedge_ιMulti]
      have hd := append_exact (KaehlerDifferential.D A₀ R) v w
      simp only [Function.comp_def] at hd
      rw [hd]
      have ht {k : ℕ} (z : Y) (u : F k) :
          z ⊗ₜ[R] u = z • ((1 : Y) ⊗ₜ[R] u) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht (a*d), map_smul h, hh, ht a, map_smul f, hf, ht d, map_smul g, hg]
      exact action_product D a d v w
    exact DFunLike.congr_fun e y
  exact DFunLike.congr_fun (he y) x

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The oriented map preserves exterior
products on the full completed modules, in every pair of degrees. -/
theorem continuous_wedge (hD : D.IsAdamsDiagonal) (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W i) (y : W j),
      continuous D hD (i+j) (completedWedge A₀ R (p.val : C) i j x y) =
        cup E (rfl : i+j = i+j) (continuous D hD i x) (continuous D hD j y) := by
  let := (completedResidue G p).toAlgebra
  let : Algebra R Y := (r).toAlgebra
  let := Module.compHom (H i) (markedAction D i).toRingHom
  let := Module.compHom (H j) (markedAction D j).toRingHom
  let := Module.compHom (H (i+j)) (markedAction D (i+j)).toRingHom
  let : Algebra.Smooth A₀ R := V.smooth
  have : Module.Projective R Ω := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective R (F (i+j)) := exteriorPower.instProjective _
  have : IsAdicComplete (Ideal.span {(p.val : Y)}) Y := HodgeTateZero.pullback_complete R p
  have : IsAdicComplete P (T (i+j)) := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := Y), Ideal.map_span, Set.image_singleton,
      map_natCast]
    exact IsAdicComplete.of_finite_projective _ _
  obtain ⟨a,f,ha,hf,ea⟩ := continuous_factors D hD i
  obtain ⟨b,g,hb,hg,eb⟩ := continuous_factors D hD j
  obtain ⟨c,h,hc,hh,ec⟩ := continuous_factors D hD (i+j)
  intro x y
  rw [ea, eb, ec]
  have e := completed_product (p.val : C) (exteriorPower.wedge R Ω i j) a b c ha hb hc x y
  exact (congrArg h e).trans (tensor_cup D i j f g h hf hg hh (a x) (b y))

end Products

end Masullo.ADIV.PrimeComparison.HodgeTateCup
