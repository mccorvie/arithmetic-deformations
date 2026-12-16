module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Scalars
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Transpose
public import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Terms
import Masullo.AppendixA.Preparations.GaussianAnalogs
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete I.3.5.3.1, p. 102. The finite Taylor nerve after extension
to D_p maps to the normalized prime factors by a derived completion map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat PrimeAction AffineCompletion
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t" => algebraMap S Sh h
variable (p : Nat.Primes)
local instance factPadicBridge : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "b" => toPadicTaylor p.val
local notation "Ip" => Ideal.span ({(p.val : Sh)} : Set Sh)

/-- The coefficient map is the completion of the noetherian Taylor base. -/
theorem padic_flat : (b).Flat := by
  have he : b = (padicTaylorEquiv p.val).toRingHom.comp
      (algebraMap Sh (AdicCompletion Ip Sh)) :=
    RingHom.ext fun x => (padicTaylorEquiv_algebraMap p.val x).symm
  rw [he]
  have : IsNoetherianRing Sh := isNoetherianRing_of_ringEquiv (PowerSeries ℤ) Masullo.ADI.completion_base.choose.symm
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective (padicTaylorEquiv p.val).bijective)

private theorem padic_dense (y : Dp) :
    ∃ x z, y = b x + b (p.val : Sh) * z := by
  let e := padicTaylorEquiv p.val
  let i := algebraMap Sh (AdicCompletion Ip Sh)
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : Sh)) 1 (e.symm y)
  rw [pow_one, Ideal.map_span, Set.image_singleton] at hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨x, e z, ?_⟩
  have he := congrArg e hz
  rw [map_sub, map_mul, e.apply_symm_apply] at he
  rw [← padicTaylorEquiv_algebraMap, ← padicTaylorEquiv_algebraMap, add_comm]
  exact sub_eq_iff_eq_add.mp he

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ}
  {V : ToricPresentation l R} (q : Equations V)
local notation "X" => Affine.normalize (Affine.finiteCech V)
local notation "Y" => Functor.obj (primeCochains p) (cech q)
local notation "E" => Functor.mapHomologicalComplex (extendScalars b) (ComplexShape.up ℕ)

/-- Extend the actual map from the finite Taylor cochains to the
coefficientwise completed nerve by scalar adjunction. -/
@[expose] def toPrime : (E).obj (X) ⟶ (Y) :=
  chainTranspose b (jointUnit p (Affine.finiteCech V) ≫ (taylorCochainIso p q).inv)

/-- In every degree, the comparison identifies the joint quotients by
h and p and is a map of regular terms. -/
theorem toPrime_pair (n : ℕ) :
    PairComparison (PowerSeries.X : Dp) (p.val : Dp) ((toPrime p q).f n) := by
  have hpair := chainTranspose_pair b t (p.val : Sh) (padic_flat p) (padic_dense p)
    (jointUnit p (Affine.finiteCech V) ≫ (taylorCochainIso p q).inv)
    (fun i => pair_post _ _ _ ((HomologicalComplex.eval _ _ i).mapIso
      (taylorCochainIso p q).symm) (finite_comparison p V i)) n
  rw [toPadicTaylor_h, map_natCast] at hpair
  exact hpair

open _root_.Masullo.ADII.Affine

private theorem jointUnit_square {D F : SimplexCategory ⥤ CommAlgCat.{0} Sh} (f : D ⟶ F) :
    CommSq (normalizeMap f) (jointUnit p D) (jointUnit p F)
      (normalizeMap (Functor.whiskerRight f (primeCompletionFunctor p))) := by
  constructor
  rw [jointUnit, jointUnit, ← normalizeMap_comp, ← normalizeMap_comp]
  apply congrArg normalizeMap
  ext1 a
  exact (completionUnit p).naturality (f.app a)

local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-- The transpose to the prime factors commutes with substitution,
before passing to the derived category. -/
theorem toPrime_natural {T : Type} [CommRing T] [Algebra S T] {k : ℕ}
    {W : ToricPresentation k T} (s : Equations W)
    (f : red(R) →+* red(T)) (v : Fin l → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (v i)))) :
    (E).map (normalizeMap (Affine.substitution V W f v hv)) ≫ toPrime p s =
      toPrime p q ≫ (primeCochains p).map (substitution q s f v hv) := by
  let u := Affine.substitution V W f v hv
  let r := (primeCochains p).map (substitution q s f v hv)
  have h₁ := CommSq.mk (taylorCochainIso_natural p q s f v hv)
  have h₂ := ((jointUnit_square p u).vert_comp h₁.vert_inv).w
  ext n : 1
  exact (extendRestrictScalarsAdj b).homEquiv_naturality_right_square
    ((normalizeMap u).f n) ((jointUnit p _ ≫ (taylorCochainIso p s).inv).f n)
    ((jointUnit p _ ≫ (taylorCochainIso p q).inv).f n) (r.f n)
    (congrArg (fun z => z.f n) h₂)

end Masullo.ADII.Scholze.ToricNerve
