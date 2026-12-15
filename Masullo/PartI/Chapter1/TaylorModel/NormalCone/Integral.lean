module

public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Flat
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Local
public import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Flat.TorsionFree

/-!
Complete, Theorem I.1.6.3.1, p. 44 (`1:thm:hab-independence`, lines
3098–3128). The localization in the integral argument inverts the
prime and the other prime-power cyclotomics. Its reduction embeds into
the cyclotomic field. It is therefore flat over the integers, which
allows the same evaluation argument before extending to that field.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open _root_.Masullo.ADII.Affine

local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

variable (p m : ℕ)

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The denominators
of `S'`, with the retained order denoted by `m` (the paper uses `e`). -/
@[expose] def completeDenominators : Submonoid S :=
  Submonoid.closure {x | x = (p : S) ∨ ∃ j, IsPrimePow j ∧ j ≠ m ∧ x = cycl j}

variable [Fact p.Prime] [NeZero m]

private theorem away (x : completeDenominators p m) : evalZeta m x.val ≠ 0 := by
  have h : completeDenominators p m ≤
      (IsUnit.submonoid _).comap (evalZeta m).toMonoidHom := by
    rw [completeDenominators, Submonoid.closure_le]
    rintro _ (rfl | ⟨j, hj, hne, rfl⟩)
    · change IsUnit (evalZeta m (p : S))
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero)
    · change IsUnit (evalZeta m (cycl j))
      rw [isUnit_iff_ne_zero]
      intro he
      rw [evalZeta, cycl, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map,
        Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def,
        Polynomial.isRoot_cyclotomic_iff_charZero hj.pos] at he
      exact hne (he.unique (zeta_isPrimitiveRoot m))
  exact (show IsUnit (evalZeta m x.val) from h x.property).ne_zero

/-- The inverted polynomials are all nonzero in the ambient field. -/
theorem regular_denominators : completeDenominators p m ≤ nonZeroDivisors S := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  exact fun he => away p m ⟨x, hx⟩ ((congrArg _ he).trans (map_zero _))

/-- The coefficient ring `S'` embedded in the same ambient fraction field
as the chart used for rational power descent. -/
@[expose] def completeBase : Subalgebra S K :=
  Localization.subalgebra K (completeDenominators p m) (regular_denominators p m)

/-- The embedded ring has the stated localization property. -/
theorem completeBase_localization :
    IsLocalization (completeDenominators p m) (completeBase p m) := by
  rw [completeBase]
  infer_instance

local notation "U" => (completeBase p m)
local notation "t" => (algebraMap S U (cycl m))
local notation "J" => (Ideal.span {t})
local notation "L" => (U ⧸ J)

/-- The integral coefficient quotient embeds in the rational fibre and
is flat over the integers. -/
theorem completeBase_flat : Module.Flat ℤ L := by
  have := completeBase_localization p m
  let φ : U →+* CyclotomicField m ℚ :=
    IsLocalization.lift (M := completeDenominators p m)
      (g := evalZeta m) (fun x => isUnit_iff_ne_zero.mpr (away p m x))
  have hz := zeta_isPrimitiveRoot m
  have h : (RingHom.ker φ).under S = Ideal.span {cycl m} := by
    ext f
    change φ (algebraMap S U f) = 0 ↔ _
    rw [show φ (algebraMap S U f) = evalZeta m f from IsLocalization.lift_eq _ _,
      Ideal.mem_span_singleton, cycl, Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos m)]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos m)) f
  have hk : RingHom.ker φ = J := by
    rw [← IsLocalization.map_under (completeDenominators p m) U (RingHom.ker φ),
      h, Ideal.map_span, Set.image_singleton]
  have : Module.IsTorsionFree ℤ L := by
    rw [← hk]
    exact Function.Injective.moduleIsTorsionFree _ (RingHom.kerLift_injective φ)
      (fun r x => by rw [zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul])
  infer_instance

attribute [local instance high] Ring.toIntAlgebra

variable (A : SmoothZ) (W : generatingSets A.obj)
local notation "P[" n "]" => MvPolynomial (Fin ((n+1)*Finset.card (Subtype.val W))) L
local notation "I[" n "]" =>
  (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n))
local notation "N[" n "]" => SymmetricAlgebra (P[n] ⧸ I[n]) (Ideal.Cotangent I[n])
local notation "s" => (algebraMap S K (cycl m))
local notation "D" => (chart U A W s)
local notation "Q[" n "]" => (Ideal.span {algebraMap U (PolynomialNerve.ring D n) t})
local notation "red[" n "]" => (Ideal.Quotient.mk Q[n])

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The actual chart
over the localization inverting `p` and all other prime-power cyclotomics,
before power substitution, reduced over `S'/(Φₘ)`. This applies in particular
when `m` is a positive power of `p`. -/
theorem integralEquiv_exists (n : ℕ) :
    ∃ E : ((D).ring n ⧸ Q[n]) ≃+* N[n],
      (∀ v, E (red[n] (algebraMap U _ v)) = onBase A W L n (C (Ideal.Quotient.mk J v))) ∧
      (∀ i, E (red[n] ⟨X i, (D).hasX n i⟩) = onBase A W L n (X i)) ∧
      ∀ f : relations A W n, E (red[n] ⟨divided s f.val,
        Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) = equation A W L f := by
  have := completeBase_flat p m
  exact exists_chartEquiv A W (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective t
    Ideal.mk_ker s (IsScalarTower.algebraMap_apply S U K _)
    ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ))
    (IsFractionRing.injective U K) n

/-- The `S'/(Φₘ)`-algebra structure on the reduced chart. -/
def integralScalar (n : ℕ) : L →+* ((D).ring n ⧸ Q[n]) :=
  Ideal.quotientMap Q[n] (algebraMap U ((D).ring n)) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem flat_transfer {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    (f : R →+* B) (g : R →+* T) (E : B ≃+* T) (he : E.toRingHom.comp f = g)
    (hg : g.Flat) : f.Flat := by
  rw [← he] at hg
  exact (RingHom.Flat.comp_iff_of_bijective_left E.bijective).mp hg

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The special fibre
before power substitution is flat over the localized cyclotomic quotient. -/
theorem integralScalar_flat (n : ℕ) : (integralScalar p m A W n).Flat := by
  obtain ⟨E, h, _⟩ := integralEquiv_exists p m A W n
  have he : E.toRingHom.comp (integralScalar p m A W n) = (onBase A W L n).comp C := by
    apply RingHom.ext
    intro a
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact h v
  exact flat_transfer _ _ E he (normal_flat A W L n)

end Masullo.ADII.Hab.PowerDescent.NormalCone
