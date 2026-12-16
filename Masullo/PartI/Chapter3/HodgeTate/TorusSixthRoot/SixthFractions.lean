module

public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.Base
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeDerived
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeCoefficients
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Precision
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Flat.Localization

/-!
ADII v1, Theorem 10.2.1, p. 33 (`thm:hab-six`, TeX lines 2551–2584).
Complete, Remark I.3.1.3.3, p. 78 (`1:eq:sixth-distinction`, lines 5808–5843).

At a primitive root of order greater than one with at least two distinct prime
factors, the original factorial completion specializes to the ambient polynomial
algebra. We first clear denominators away from the cyclotomic point, then reduce
the completion modulo the primitive divisor. Both steps keep the coefficient map.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open scoped TensorProduct
open PowerDescent

local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "k[" m "]" => CyclotomicField m ℚ
attribute [local instance] rootPrime

/-- Paper: Complete Remark I.3.1.3.3, p. 78. Multiplication by the image of
`Φ₆` from the polynomial ambient ring is injective on the original fractions. -/
theorem fractional_cyclotomic_six_regular_of_embedding {e : ℕ} {R : Type} [CommRing R]
    [Algebra S R] (U : ToricPresentation e R) :
    IsSMulRegular (U.toAmbient.Bf U.J) (algebraMap S P[e] (Polynomial.cyclotomic 6 ℤ)) := by
  intro x y hxy
  apply fractional_regular U (by decide : 1 < 6) (isCyclOrQInt_cycl 6)
  exact (Algebra.smul_def _ x).symm.trans (hxy.trans (Algebra.smul_def _ y))

section Denominators

local notation "Q[" e "]" => Localization (commonDenominators e)
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    {m : ℕ} [NeZero m]

private theorem at_primitive_root {j : ℕ} (hj : 0 < j) :
    evalZeta m (cycl j) = 0 ↔ j = m := by
  rw [evalZeta, cycl, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map,
    Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff_charZero hj]
  exact ⟨fun h => h.unique (zeta_isPrimitiveRoot m), fun h => h.symm ▸ zeta_isPrimitiveRoot m⟩

-- The common localization inverts Φ_m as well. Only invert denominators
-- away from the point when clearing elements of the original subring.
private theorem clear_at_zeta (hnp : ¬ IsPrimePow m) (b : U.toAmbient.Bf U.J) :
    ∃ s : S, evalZeta m s ≠ 0 ∧ ∃ f : P[e],
      U.scalar s * b = algebraMap P[e] (U.toAmbient.Bf U.J) f := by
  let M := (RingHom.ker (evalZeta m)).primeCompl.map (algebraMap S Q[e])
  let A : Subalgebra P[e] Q[e] := ⊥
  have hM : M ≤ A.toSubmonoid := by
    rintro _ ⟨s, _, rfl⟩
    rw [IsScalarTower.algebraMap_apply S P[e] Q[e]]
    exact A.algebraMap_mem _
  have hb : U.toCommon b ∈ A.saturation M hM := by
    refine primewise_mem U (A.saturation M hM).toSubring
      (fun x => (A.saturation M hM).algebraMap_mem x) ?_ ?_ b
    · intro p z hz
      refine Subalgebra.mem_saturation_of_mul_mem_left (H := hM) hz ?_
      refine ⟨(p.val : S), ?_, map_natCast _ _⟩
      change evalZeta m (p.val : S) ≠ 0
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr p.property.ne_zero
    · intro x _ j hj
      have hne : evalZeta m (cycl j) ≠ 0 :=
        (at_primitive_root (Nat.zero_lt_of_lt hj.one_lt)).not.mpr (fun he => hnp (he ▸ hj))
      refine ⟨_, ⟨cycl j, hne, rfl⟩, ?_⟩
      rw [IsScalarTower.algebraMap_apply S P[e] Q[e], frac, Localization.mk_eq_mk'_apply]
      exact ⟨_, (IsLocalization.mk'_spec' Q[e] _ ⟨_, cycl_mem_commonDenominators e hj.one_lt⟩).symm⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, f, hf⟩ := hb
  refine ⟨s, hs, f, U.toCommon_injective ?_⟩
  rw [map_mul, ToricPresentation.scalar, AlgHom.commutes, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]
  exact hf.symm

private theorem polynomial_injective :
    Function.Injective (algebraMap P[e] (U.toAmbient.Bf U.J)) := by
  intro x y h
  have hp := congrArg U.toCommon h
  rw [AlgHom.commutes, AlgHom.commutes] at hp
  have hq := congrArg (realize e) hp
  rw [realize_poly, realize_poly] at hq
  exact MvPolynomial.map_injective _ (IsFractionRing.injective S (FractionRing S)) hq

end Denominators

section BaseChange

open TensorProduct.AlgebraTensorModule

variable {D A B : Type} [CommRing D] [AddCommGroup A] [AddCommGroup B]
    [Module D A] [Module D B] (V K : Type) [CommRing V] [CommRing K]
    [Algebra D V] [Algebra D K] [Algebra V K] [IsScalarTower D V K]

-- First localize, where flatness preserves the injection. Clearing a
-- denominator in the second factor gives a preimage of each pure tensor.
private theorem bijective_after_localizing (M : Submonoid D) [IsLocalization M V]
    (f : A →ₗ[D] B) (hi : Function.Injective f)
    (hc : ∀ b, ∃ s ∈ M, ∃ a, s • b = f a) :
    Function.Bijective (f.baseChange V) := by
  have : Module.Flat D V := IsLocalization.flat V M
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := V) f hi, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | tmul v b =>
    obtain ⟨s, hs, a, ha⟩ := hc b
    obtain ⟨w, hw⟩ := (IsLocalization.smul_bijective V (⟨s, hs⟩ : M)).surjective v
    refine ⟨w ⊗ₜ[D] a, ?_⟩
    rw [LinearMap.baseChange_tmul, ← ha, ← TensorProduct.smul_tmul, show s • w = v from hw]

-- Cancel the intermediate scalar extension in either comparison.
private theorem bijective_down_tower (f : A →ₗ[D] B)
    (h : Function.Bijective ((f.baseChange V).baseChange K)) :
    Function.Bijective (f.baseChange K) := by
  rw [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp] at h
  exact (Function.Bijective.of_comp_iff _ (cancelBaseChange D V K K A).bijective).mp
    ((Function.Bijective.of_comp_iff' (cancelBaseChange D V K K B).symm.bijective _).mp h)

end BaseChange

local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))

/-- Paper: Complete Remark I.3.1.3.3, p. 78. For every order `m > 1` with
two distinct prime factors the ambient map to the original fractional
algebra becomes bijective over `ℚ(ζ_m)`. This includes the factors at
both 2 and 3 when `m = 6`. -/
theorem fractional_baseChange_bijective_of_not_isPrimePow {e : ℕ} {R : Type}
    [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (m : ℕ) [NeZero m] (hm : 1 < m) (hnp : ¬ IsPrimePow m) :
    letI := (evalZeta m).toAlgebra
    letI : Algebra S (U.toAmbient.Bf U.J) :=
      ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
    let f : P[e] →ₐ[S] U.toAmbient.Bf U.J :=
      { algebraMap P[e] (U.toAmbient.Bf U.J) with commutes' := fun _ => rfl }
    Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id (CyclotomicField m ℚ) (CyclotomicField m ℚ)) f) := by
  let _ := (evalZeta m).toAlgebra
  let _ := ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
  let f : P[e] →ₐ[S] U.toAmbient.Bf U.J :=
    { algebraMap P[e] (U.toAmbient.Bf U.J) with commutes' := fun _ => rfl }
  let _ := (NormalCone.residue m).toAlgebra
  have : IsScalarTower S V[m] k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (NormalCone.residue_algebraMap m s).symm
  -- Clearing actually works at order one too. Keep the range from §10.2.
  have _ := hm
  have hf : Function.Bijective (f.toLinearMap.baseChange V[m]) := by
    refine bijective_after_localizing V[m] (RingHom.ker (evalZeta m)).primeCompl
      f.toLinearMap (polynomial_injective U) ?_
    intro b
    obtain ⟨s, hs, a, ha⟩ := clear_at_zeta U hnp b
    exact ⟨s, hs, a, (Algebra.smul_def s b).trans ha⟩
  exact bijective_down_tower V[m] k[m] f.toLinearMap
    ((LinearEquiv.ofBijective _ hf).baseChange V[m] k[m] _ _).bijective

section Completion

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    {m : ℕ} [NeZero m]

-- Work first over S. As in Sec10i_PrimeCoefficients, tensor the
-- bijection modulo Φ_m through the cyclotomic local ring. Here the
-- quotient comparison is for the original H-system at arbitrary m > 1.
private theorem completion_bijective (hm : 1 < m) :
    letI := (evalZeta m).toAlgebra
    letI := ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
    letI := (U.toHabiroEnvelope.comp (algebraMap S (U.toAmbient.Bf U.J))).toAlgebra
    let a : U.toAmbient.Bf U.J →ₐ[S] U.habiroEnvelope :=
      { U.toHabiroEnvelope with commutes' := fun _ => rfl }
    Function.Bijective (a.toLinearMap.baseChange k[m]) := by
  let _ := (evalZeta m).toAlgebra
  let _ := ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
  let _ := (U.toHabiroEnvelope.comp (algebraMap S (U.toAmbient.Bf U.J))).toAlgebra
  let a : U.toAmbient.Bf U.J →ₐ[S] U.habiroEnvelope :=
    { U.toHabiroEnvelope with commutes' := fun _ => rfl }
  let _ := (NormalCone.residue m).toAlgebra
  have : IsScalarTower S V[m] k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (NormalCone.residue_algebraMap m s).symm
  have ht : algebraMap S k[m] (cycl m) = 0 := (at_primitive_root (NeZero.pos m)).mpr rfl
  have hq := habiroEnvelope_quotient_bijective U hm (isCyclOrQInt_cycl m) 1
  rw [pow_one] at hq
  exact bijective_down_tower V[m] k[m] a.toLinearMap
    (tensor_bijective k[m] V[m] (cycl m) ht a
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)))) hq)

-- Every Habiro scalar has a polynomial representative modulo the
-- primitive divisor, which annihilates the field. Hence the S-tensor
-- product already satisfies the Habiro balancing relations.
private theorem habiro_balanced (hm : 1 < m) {N : Type} [AddCommGroup N]
    [Module S N] [Module Habiro N] [IsScalarTower S Habiro N] :
    letI := (evalZeta m).toAlgebra
    letI := (zetaHom m).toAlgebra
    TensorProduct.CompatibleSMul S Habiro k[m] N := by
  let _ := (evalZeta m).toAlgebra
  let _ := (zetaHom m).toAlgebra
  have : IsScalarTower S Habiro k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) s).symm
  have ht : algebraMap S k[m] (cycl m) = 0 := (at_primitive_root (NeZero.pos m)).mpr rfl
  have hz (x : k[m]) : cycl m • x = 0 := by rw [Algebra.smul_def, ht, zero_mul]
  constructor
  intro b x y
  obtain ⟨u, hu⟩ := (quotient_bijective (t := cycl m) (.inr ⟨m, hm, rfl⟩)
    (s := 1) le_rfl).surjective (Ideal.Quotient.mk _ b)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hu
  obtain ⟨v, hv⟩ := hu
  rw [sub_eq_iff_eq_add'.mp hv]
  simp only [add_smul, mul_smul, algebraMap_smul, hz, add_zero, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul, TensorProduct.zero_tmul]

end Completion

section Coefficients

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The ambient polynomial map
to the original factorial completion used in the Habiro nerve. -/
@[expose] def ambientToHabiro : P[e] →+* habiroData.obj U :=
  U.toHabiroEnvelope.comp (algebraMap P[e] (U.toAmbient.Bf U.J))

/-- The image of a polynomial is the compatible family of its residues. -/
theorem ambientToHabiro_apply (f : P[e]) :
    ambientToHabiro U f = U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) f) := rfl

/-- The polynomial coefficient map respects the Habiro scalar action. -/
theorem ambientToHabiro_algebraMap (s : S) :
    ambientToHabiro U (algebraMap S P[e] s) =
      algebraMap Habiro (habiroData.obj U) (algebraMap S Habiro s) :=
  U.toHabiroEnvelope_algebraMap s

/-- Paper: Complete Remark I.3.1.3.3, p. 78. Extension of the ambient
polynomial map along `q ↦ ζ_m` on the source and the corresponding Habiro
point on the target. The map is defined at every positive order. -/
def ambientSpecialization (m : ℕ) [NeZero m] :
    letI := (evalZeta m).toAlgebra
    letI := (zetaHom m).toAlgebra
    k[m] ⊗[S] P[e] →ₐ[k[m]] k[m] ⊗[Habiro] (habiroData.obj U) := by
  let _ := (evalZeta m).toAlgebra
  let _ := (zetaHom m).toAlgebra
  let F := Algebra.TensorProduct.mapRingHom (algebraMap S Habiro) (RingHom.id k[m])
    (ambientToHabiro U)
    (RingHom.ext fun s => (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) s).symm)
    (RingHom.ext (ambientToHabiro_algebraMap U))
  refine { F with commutes' := fun c => ?_ }
  change F (c ⊗ₜ[S] (1 : P[e])) = c ⊗ₜ[Habiro] (1 : habiroData.obj U)
  simp only [F, Algebra.TensorProduct.mapRingHom_tmul, map_one, RingHom.id_apply]

/-- Paper: Complete Remark I.3.1.3.3, p. 78. On a pure tensor the
coefficient is unchanged and the polynomial enters the original completion. -/
theorem ambientSpecialization_tmul (m : ℕ) [NeZero m] (c : k[m]) (f : P[e]) :
    letI := (evalZeta m).toAlgebra
    letI := (zetaHom m).toAlgebra
    ambientSpecialization U m (c ⊗ₜ[S] f) =
      c ⊗ₜ[Habiro] U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) f) := by
  let _ := (evalZeta m).toAlgebra
  let _ := (zetaHom m).toAlgebra
  exact Algebra.TensorProduct.mapRingHom_tmul (algebraMap S Habiro) (RingHom.id k[m])
    (ambientToHabiro U)
    (RingHom.ext fun s => (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) s).symm)
    (RingHom.ext (ambientToHabiro_algebraMap U)) c f

/-- Paper: Complete Remark I.3.1.3.3, p. 78. At every order greater than
one divisible by two distinct primes the canonical coefficient map from
polynomials to the original completed term is bijective. -/
theorem ambientSpecialization_bijective (m : ℕ) [NeZero m] (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) :
    Function.Bijective (ambientSpecialization U m) := by
  let _ := (evalZeta m).toAlgebra
  let _ := (zetaHom m).toAlgebra
  let _ := ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
  let _ := (U.toHabiroEnvelope.comp (algebraMap S (U.toAmbient.Bf U.J))).toAlgebra
  have : IsScalarTower S Habiro U.habiroEnvelope :=
    IsScalarTower.of_algebraMap_eq U.toHabiroEnvelope_algebraMap
  have : IsScalarTower S Habiro k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) s).symm
  have : TensorProduct.CompatibleSMul S Habiro k[m] U.habiroEnvelope := habiro_balanced hm
  let i : P[e] →ₐ[S] U.toAmbient.Bf U.J :=
    { algebraMap P[e] (U.toAmbient.Bf U.J) with commutes' := fun _ => rfl }
  let a : U.toAmbient.Bf U.J →ₐ[S] U.habiroEnvelope :=
    { U.toHabiroEnvelope with commutes' := fun _ => rfl }
  let j := TensorProduct.equivOfCompatibleSMul Habiro S k[m] k[m] U.habiroEnvelope
  have hi : Function.Bijective (i.toLinearMap.baseChange k[m]) :=
    fractional_baseChange_bijective_of_not_isPrimePow U m hm hnp
  have ha : Function.Bijective (a.toLinearMap.baseChange k[m]) := completion_bijective U hm
  have hF : (ambientSpecialization U m).toLinearMap =
      j.toLinearMap ∘ₗ a.toLinearMap.baseChange k[m] ∘ₗ i.toLinearMap.baseChange k[m] :=
    TensorProduct.AlgebraTensorModule.ext (ambientSpecialization_tmul U m)
  change Function.Bijective (ambientSpecialization U m).toLinearMap
  rw [hF]
  exact j.bijective.comp (ha.comp hi)

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The specialized original
term as a polynomial algebra, with forward map induced by the ambient ring. -/
def ambientSpecializationEquiv (m : ℕ) [NeZero m] (hm : 1 < m) (hnp : ¬ IsPrimePow m) :
    letI := (evalZeta m).toAlgebra
    letI := (zetaHom m).toAlgebra
    k[m] ⊗[S] P[e] ≃ₐ[k[m]] k[m] ⊗[Habiro] (habiroData.obj U) :=
  AlgEquiv.ofBijective (ambientSpecialization U m) (ambientSpecialization_bijective U m hm hnp)

/-- The equivalence is the specified coefficient map on all pure tensors. -/
theorem ambientSpecializationEquiv_tmul (m : ℕ) [NeZero m] (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) (c : k[m]) (f : P[e]) :
    letI := (evalZeta m).toAlgebra
    letI := (zetaHom m).toAlgebra
    ambientSpecializationEquiv U m hm hnp (c ⊗ₜ[S] f) =
      c ⊗ₜ[Habiro] ambientToHabiro U f :=
  ambientSpecialization_tmul U m c f

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The sixth-root comparison
applies to each finite toric presentation, including every block degree. -/
theorem ambientSpecialization_six_bijective :
    Function.Bijective (ambientSpecialization U 6) :=
  ambientSpecialization_bijective U 6 (by decide) twoPrimes_six.not_isPrimePow

/-- Bridge for a separately constructed coefficient map. It suffices to
check its value on `1 ⊗ f` for every ambient polynomial `f`. -/
theorem sixth_bijective_of_polynomials :
    letI := (evalZeta 6).toAlgebra
    letI := (zetaHom 6).toAlgebra
    ∀ F : k[6] ⊗[S] P[e] →ₗ[k[6]] k[6] ⊗[Habiro] (habiroData.obj U),
      (∀ f, F (1 ⊗ₜ[S] f) =
        (1 : k[6]) ⊗ₜ[Habiro] U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) f)) →
      Function.Bijective F := by
  let _ := (evalZeta 6).toAlgebra
  let _ := (zetaHom 6).toAlgebra
  intro F hF
  have he : F = (ambientSpecialization U 6).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c f
    rw [show c ⊗ₜ[S] f = c • ((1 : k[6]) ⊗ₜ[S] f) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, hF]
    exact congrArg (c • ·) (ambientSpecialization_tmul U 6 1 f).symm
  rw [he]
  exact ambientSpecialization_six_bijective U

end Coefficients

section Substitution

open CategoryTheory
open scoped ChangeOfRings
local notation "U₀" =>
  (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
    forget₂ (AlgCat Habiro) (ModuleCat Habiro))

variable {e d : ℕ} {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
    (U : ToricPresentation e R) (W : ToricPresentation d T)

/-- The ambient map to the actual completion commutes with substitutions. -/
theorem ambientToHabiro_map (g : PresentationMap U.toAmbient U.J W.toAmbient W.J)
    (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J) (f : P[e]) :
    habiroData.map g hg (ambientToHabiro U f) = ambientToHabiro W (g.toRingHom f) := by
  change ToricPresentation.habiroEnvelopeMap g
    (U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) f)) = _
  rw [ToricPresentation.habiroEnvelopeMap_apply, ambientToHabiro_apply]
  apply congrArg W.toHabiroEnvelope
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes f,
    ToricPresentation.fractionalMap_includeFraction,
    ← (W.toAmbient.includeFraction W.J p).commutes (g.toRingHom f)]
  exact congrArg (W.toAmbient.includeFraction W.J p)
    (Subtype.ext (IsLocalization.map_eq (M := U.denoms p) (T := W.denoms p)
      (g.maps_denoms p) f))

/-- The canonical coefficient map on the scalar extensions of the modules
in the finite nerve, using the forgetful functor of `cosimplicialModule`. -/
def ambientCoefficientMap (m : ℕ) [NeZero m] :
    (ModuleCat.extendScalars (evalZeta m)).obj (ModuleCat.of S P[e]) ⟶
      (ModuleCat.extendScalars (zetaHom m)).obj ((U₀).obj (habiroData.obj U)) := by
  let _ := (evalZeta m).toAlgebra
  let _ := (zetaHom m).toAlgebra
  exact ModuleCat.ofHom (R := k[m]) (X := k[m] ⊗[S] P[e])
    (Y := k[m] ⊗[Habiro] (habiroData.obj U)) (ambientSpecialization U m).toLinearMap

/-- Formula on the scalar extensions in the module category. -/
theorem ambientCoefficientMap_tmul (m : ℕ) [NeZero m] (c : k[m]) (f : P[e]) :
    ambientCoefficientMap U m (c ⊗ₜ[S,evalZeta m] f) =
      c ⊗ₜ[Habiro,zetaHom m] ambientToHabiro U f :=
  ambientSpecialization_tmul U m c f

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The canonical arrow of
specialized modules is an isomorphism at each order with two distinct
prime factors. -/
theorem ambientCoefficientMap_isIso (m : ℕ) [NeZero m] (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) : IsIso (ambientCoefficientMap U m) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (ambientSpecialization_bijective U m hm hnp)

/-- The coefficient comparison intertwines any polynomial substitution
that induces the given presentation map, including maps identifying labels. -/
theorem ambientCoefficientMap_natural (m : ℕ) [NeZero m]
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J)
    (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J)
    (p : P[e] →ₐ[S] P[d]) (hp : g.toRingHom = p.toRingHom) :
    (ModuleCat.extendScalars (evalZeta m)).map (ModuleCat.ofHom p.toLinearMap) ≫
        ambientCoefficientMap W m =
      ambientCoefficientMap U m ≫
        (ModuleCat.extendScalars (zetaHom m)).map ((U₀).map (habiroData.map g hg)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro f
  change ambientCoefficientMap W m ((1 : k[m]) ⊗ₜ[S,evalZeta m] p f) =
    (ModuleCat.extendScalars (zetaHom m)).map ((U₀).map (habiroData.map g hg))
      (ambientCoefficientMap U m ((1 : k[m]) ⊗ₜ[S,evalZeta m] (show P[e] from f)))
  rw [ambientCoefficientMap_tmul, ambientCoefficientMap_tmul]
  have h := ambientToHabiro_map U W g hg f
  rw [hp] at h
  exact congrArg (fun y : habiroData.obj W => (1 : k[m]) ⊗ₜ[Habiro,zetaHom m] y) h.symm

/-- Paper: Complete Remark I.3.1.3.3, p. 78. In the finite Čech nerve
each simplex operator acts on the specialized polynomials by relabelling
the blocks. This square uses the actual arrow of `cech habiroData U`. -/
theorem ambientCoefficientMap_blocks (m : ℕ) [NeZero m] {a b : SimplexCategory} (α : a ⟶ b) :
    (ModuleCat.extendScalars (evalZeta m)).map (ModuleCat.ofHom
        (MvPolynomial.rename (ToricPresentation.blockIndex (e := e) α.toOrderHom)
          (R := S)).toLinearMap) ≫ ambientCoefficientMap (U.blocks b.len) m =
      ambientCoefficientMap (U.blocks a.len) m ≫
        (ModuleCat.extendScalars (zetaHom m)).map ((U₀).map ((cech habiroData U).map α)) :=
  ambientCoefficientMap_natural (U.blocks a.len) (U.blocks b.len) m
    (blockPresentationMap U α.toOrderHom) (blockPresentationMap_J U _) _
    (blockPresentationMap_toRingHom U _)

end Substitution

end Masullo.ADII.Hab
