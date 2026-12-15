module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Completion
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.PrimePower
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Precision
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone
import Masullo.Foundations.Completion.Reduction
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
Complete, Theorem I.3.1.3.1, p. 76 (`1:thm:hab-rat`, lines 5596–5618, 5625–5659).
ADII v1, Theorem 10.5.1, p. 37 (`thm:hab-rat`, lines 2906–2936, 2951–2967).

At a prime power, the inclusion of the original factorial completion into
either enlargement induces an isomorphism on rational cyclotomic fibres.
We reduce the completions at finite precision before comparing the fractions.
-/

noncomputable section
namespace Masullo.ADII.Hab.TaylorNerve

open CategoryTheory PowerDescent
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "P[" r "]" => MvPolynomial (Fin r) S

section Ordinary

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
    {m : ℕ}

-- Choose a multiple of m strictly beyond the requested factorial.
private theorem later_factor (hm : 1 < m) (n : ℕ) :
    ∃ k, n + 1 ≤ k ∧ d (n + 1) * cycl m ∣ d (k + 1) := by
  have hlt : n + 1 < (n + 1) * m := lt_mul_of_one_lt_right (Nat.succ_pos n) hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
  have hnk : n + 1 ≤ k := Nat.le_of_lt_succ (hk ▸ hlt)
  refine ⟨k, hnk, ?_⟩
  rw [d_eq_prod (k + 1), Finset.prod_range_succ, qInt_eq_prod_cycl (Nat.succ_pos k), d_eq_prod]
  apply mul_dvd_mul
  · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
      ⟨hm.ne', Nat.mem_divisors.mpr ⟨hk ▸ dvd_mul_left m (n + 1), Nat.succ_ne_zero k⟩⟩)

-- H is the system used in habiroEnvelope. Pass through G to divide its
-- deeper levels by the extra cyclotomic factor of the q-factorial.
private theorem ordinary_shrinks (hm : 1 < m) :
    U.fractional.HSystem.Shrinks (U.scalar (cycl m)) := by
  intro n
  obtain ⟨k, hnk, c, hc⟩ := later_factor hm n
  refine ⟨3 * (k + 1), by omega, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ U.fractional.F (k + 1), U.scalar (d (k + 1)) * y = x :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (U.fractional.H_three_le_G (k + 1) hx)
  have hy' := Hab.OrderRing.F_antitone' U.fractional (hnk.trans (Nat.le_succ k)) hy
  refine ⟨U.scalar (d (n + 1)) * (U.scalar c * y),
    U.fractional.HSystem.anti (Nat.le_succ n) (U.fractional.G_le_H (n + 1)
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨_, Ideal.mul_mem_left _ (U.scalar c) hy', rfl⟩)), ?_⟩
  simp only [hc, ToricPresentation.scalar, map_mul]
  ac_rfl

private theorem ordinary_quotient (hm : 1 < m) :
    Function.Bijective (U.fractional.HSystem.reduce (U.scalar (cycl m))) := by
  have hs := ordinary_shrinks U hm
  refine ⟨U.fractional.HSystem.reduce_injective _ hs,
    U.fractional.HSystem.reduce_surjective _ ?_ hs⟩
  intro x y hxy
  apply U.toCommon_injective
  apply (IsLocalization.map_units (Localization (commonDenominators r))
    ⟨_, cycl_mem_commonDenominators r hm⟩).mul_left_cancel
  rw [← U.toCommon.commutes, ← map_mul, ← map_mul]
  exact congrArg U.toCommon hxy

end Ordinary

section Scalars

private theorem bijective_of_square {T A B X Y : Type} [CommRing T]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
    [Module T A] [Module T B] [Module T X] [Module T Y]
    {f : A →ₗ[T] B} {g : X →ₗ[T] Y} {a : A →ₗ[T] X} {b : B →ₗ[T] Y}
    (ha : Function.Bijective a) (hb : Function.Bijective b) (hf : Function.Bijective f)
    (h : g ∘ₗ a = b ∘ₗ f) : Function.Bijective g := by
  apply (Function.Bijective.of_comp_iff g ha).mp
  change Function.Bijective (g ∘ₗ a)
  rw [h]
  exact hb.comp hf

variable {D H K : Type} [CommRing D] [CommRing H] [CommRing K]
    [Algebra D H] [Algebra D K] [Algebra H K] [IsScalarTower D H K]
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module D M] [Module D N] [Module H M] [Module H N]
    [IsScalarTower D H M] [IsScalarTower D H N]

-- Every H-scalar is represented by a D-scalar modulo t. The difference
-- acts trivially on K, so the tensor product over D is already H-balanced.
private theorem balanced (t : D) (ht : algebraMap D K t = 0)
    (hs : ∀ b : H, ∃ a u, b = algebraMap D H a + algebraMap D H t * u) :
    TensorProduct.CompatibleSMul D H K M := by
  have hz (x : K) : t • x = 0 := by rw [Algebra.smul_def, ht, zero_mul]
  constructor
  intro b x y
  obtain ⟨a, u, rfl⟩ := hs b
  simp only [add_smul, mul_smul, algebraMap_smul, hz, add_zero, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul, TensorProduct.zero_tmul]

private theorem specialize_over (t : D) (ht : algebraMap D K t = 0)
    (hs : ∀ b : H, ∃ a u, b = algebraMap D H a + algebraMap D H t * u)
    (g : M →ₗ[H] N) (hg : Function.Bijective ((g.restrictScalars D).baseChange K)) :
    Function.Bijective (g.baseChange K) := by
  have : TensorProduct.CompatibleSMul D H K M := balanced t ht hs
  have : TensorProduct.CompatibleSMul D H K N := balanced t ht hs
  let a := TensorProduct.equivOfCompatibleSMul H D K K M
  let b := TensorProduct.equivOfCompatibleSMul H D K K N
  exact bijective_of_square (a := a.toLinearMap) (b := b.toLinearMap)
    a.bijective b.bijective hg (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)

end Scalars

section Localization

open TensorProduct.AlgebraTensorModule

variable {D : Type} [CommRing D] (V K : Type) [CommRing V] [CommRing K]
    [Algebra D V] [Algebra D K] [Algebra V K] [IsScalarTower D V K]
    {A B X Y : Type} [CommRing A] [CommRing B] [CommRing X] [CommRing Y]
    [Algebra D A] [Algebra D B] [Algebra D X] [Algebra D Y]

-- Compare the two completions after scalar extension to the local ring
-- and then to its residue field. Cancel the intermediate base change.
private theorem specialize_square (a : A →ₐ[D] X) (b : B →ₐ[D] Y) (g : X →ₗ[D] Y)
    (e : V ⊗[D] A ≃ₐ[V] V ⊗[D] B)
    (ha : Function.Bijective ((a.toLinearMap.baseChange V).baseChange K))
    (hb : Function.Bijective ((b.toLinearMap.baseChange V).baseChange K))
    (h : ∀ v x, v ⊗ₜ[D] g (a x) = b.toLinearMap.baseChange V (e (v ⊗ₜ[D] x))) :
    Function.Bijective (g.baseChange K) := by
  have square : g.baseChange V ∘ₗ a.toLinearMap.baseChange V =
      b.toLinearMap.baseChange V ∘ₗ e.toLinearEquiv.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext h
  have hd : Function.Bijective ((g.baseChange V).baseChange K) := by
    refine bijective_of_square ha hb (f := e.toLinearEquiv.toLinearMap.baseChange K)
      (e.toLinearEquiv.baseChange V K _ _).bijective ?_
    rw [← LinearMap.baseChange_comp, square, LinearMap.baseChange_comp]
  rw [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp] at hd
  exact (Function.Bijective.of_comp_iff _ (cancelBaseChange D V K K X).bijective).mp
    ((Function.Bijective.of_comp_iff' (cancelBaseChange D V K K Y).symm.bijective _).mp hd)

end Localization

private theorem scalar_lift {m : ℕ} (hm : 1 < m) (b : Habiro) :
    ∃ a u, b = algebraMap S Habiro a + algebraMap S Habiro (cycl m) * u := by
  have hs := (quotient_bijective (.inr ⟨m, hm, rfl⟩) (s := 1) le_rfl).surjective
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hy
  obtain ⟨u, hu⟩ := hy
  exact ⟨a, u, sub_eq_iff_eq_add'.mp hu⟩

attribute [local instance] rootPrime
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "k[" m "]" => CyclotomicField m ℚ

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. For one finite toric
presentation and a prime power `m`, the inclusion of the original Habiro
envelope into either enlargement is an isomorphism after specialization to
`ℚ(ζ_m)`. The map is natural in the presentation by `includeEnvelope_natural`. -/
public theorem includeEnvelope_isIso_of_isPrimePow
    {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
    (ν : Enlargement) {m : ℕ} [NeZero m] (hm : IsPrimePow m) :
    IsIso ((ModuleCat.extendScalars (zetaHom m)).map
      ((forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
        forget₂ (AlgCat Habiro) (ModuleCat Habiro)).map (includeEnvelope U ν))) := by
  let _ := (zetaHom m).toAlgebra
  let _ := (evalZeta m).toAlgebra
  let _ := (NormalCone.residue m).toAlgebra
  have : IsScalarTower S Habiro k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) s).symm
  have : IsScalarTower S V[m] k[m] := IsScalarTower.of_algebraMap_eq fun s =>
    (NormalCone.residue_algebraMap m s).symm
  have ht : algebraMap S k[m] (cycl m) = 0 := by
    rw [IsScalarTower.algebraMap_apply S V[m]]
    exact RingHom.mem_ker.mp (by rw [NormalCone.residue_ker]; exact Ideal.mem_span_singleton_self _ :
      algebraMap S V[m] (cycl m) ∈ RingHom.ker (NormalCone.residue m))
  let _ := ((algebraMap P[r] (U.toAmbient.Bf U.J)).comp (algebraMap S P[r])).toAlgebra
  let _ := (U.toHabiroEnvelope.comp (algebraMap S (U.toAmbient.Bf U.J))).toAlgebra
  let _ : Algebra S (U.enlargedEnvelope ν) := ToricPresentation.instAlgebraGνLimit U ν
  have : IsScalarTower S Habiro U.habiroEnvelope :=
    IsScalarTower.of_algebraMap_eq U.toHabiroEnvelope_algebraMap
  have : IsScalarTower S Habiro (U.enlargedEnvelope ν) := IsScalarTower.of_algebraMap_eq fun s =>
    (habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ s).symm
  let a : U.toAmbient.Bf U.J →ₐ[S] U.habiroEnvelope :=
    { U.toHabiroEnvelope with commutes' := fun _ => rfl }
  let b : U.enlarged ν →ₐ[S] U.enlargedEnvelope ν :=
    { (U.GνSystem ν).of with commutes' := fun _ => rfl }
  let g := (includeEnvelope U ν).hom.toLinearMap
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (g.baseChange k[m])
  apply specialize_over (cycl m) ht (scalar_lift hm.one_lt)
  refine specialize_square V[m] k[m] a b (g.restrictScalars S) (originalEquiv U ν hm) ?_ ?_ ?_
  · exact tensor_bijective k[m] V[m] (cycl m) ht a
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)))) (ordinary_quotient U hm.one_lt)
  · have hq := enlargedEnvelope_quotient_bijective U ν hm.one_lt (isCyclOrQInt_cycl m) (s := 1) le_rfl
    rw [pow_one] at hq
    exact tensor_bijective k[m] V[m] (cycl m) ht b
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)))) hq
  · intro v x
    rw [originalEquiv_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun y : U.enlargedEnvelope ν => v ⊗ₜ[S] y) (includeEnvelope_of U ν x)

end Masullo.ADII.Hab.TaylorNerve
