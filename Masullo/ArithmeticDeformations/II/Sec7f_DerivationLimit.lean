module

public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion
public import Masullo.ArithmeticDeformations.II.Sec7f_PDUniversal

/-!
# Extending a PD derivation to the factorial completion

ADII v1, Proposition 7.2.2, pp. 15–16 (`prop:classfun`, TeX lines 898–920).
Use the kernels of the original quotient projections on the completed ring.
Finite projective coefficients are complete and separated for the induced
module filtration, by taking a retract of a finite free module. A representative
at level `n + 1` then determines the differential at level `n`.

`limitDerivation D d` is the ordinary ℤ-derivation and `limitPDDerivation D d`
also records its chain rule. In both, the original ring acts on the
coefficients via `(toPDCompletion D).toRingHom`.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.PDVertical

open Crystalline
open scoped Pointwise

universe u v w

section Coefficients

variable (D : DividedPowerRing.{u})

/-- The order `n` neighborhood of zero in a module over the factorial completion. -/
@[expose] def moduleLevel (M : Type v) [AddCommGroup M] [Module (pdCompletion D) M]
    (n : ℕ) : Submodule (pdCompletion D) M :=
  RingHom.ker (pdProjection D n) • (⊤ : Submodule (pdCompletion D) M)

variable {D} {E : DividedPowerRing.{u}}
  {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]

/-- A semilinear map respects any bound on the precision lost by its scalar map. -/
theorem map_moduleLevel {N : Type w} [AddCommGroup N] [Module (pdCompletion E) N]
    {φ : pdCompletion D →+* pdCompletion E} (f : M →ₛₗ[φ] N) {m n : ℕ}
    (hφ : ∀ z, pdProjection D m z = 0 → pdProjection E n (φ z) = 0)
    {x y : M} (h : x ≡ y [SMOD moduleLevel D M m]) :
    f x ≡ f y [SMOD moduleLevel E N n] := by
  rw [SModEq.sub_mem, ← map_sub]
  refine Submodule.smul_induction_on (SModEq.sub_mem.mp h)
    (fun c hc z _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [map_smulₛₗ]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.mpr (hφ c hc)) Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

private theorem linear_map_level {N : Type w} [AddCommGroup N] [Module (pdCompletion D) N]
    (f : M →ₗ[pdCompletion D] N) {n : ℕ} {x y : M}
    (h : x ≡ y [SMOD moduleLevel D M n]) : f x ≡ f y [SMOD moduleLevel D N n] :=
  map_moduleLevel f (fun _ hz ↦ hz) h

/-- In the scalar module, congruence is equality of the original residues. -/
theorem moduleLevel_scalar_iff {x y : pdCompletion D} {n : ℕ} :
    x ≡ y [SMOD moduleLevel D (pdCompletion D) n] ↔
      pdProjection D n x = pdProjection D n y := by
  rw [SModEq.sub_mem, moduleLevel, smul_eq_mul, Ideal.mul_top, RingHom.mem_ker,
    map_sub, sub_eq_zero]

/-- Scalar multiplication is compatible with congruence in both variables. -/
theorem smul_moduleLevel {n : ℕ} {a b : pdCompletion D} {x y : M}
    (hab : pdProjection D n a = pdProjection D n b)
    (hxy : x ≡ y [SMOD moduleLevel D M n]) :
    a • x ≡ b • y [SMOD moduleLevel D M n] := by
  refine (hxy.smul a).trans ?_
  rw [SModEq.sub_mem, ← sub_smul]
  exact Submodule.smul_mem_smul (RingHom.mem_ker.mpr (by rw [map_sub, hab, sub_self]))
    Submodule.mem_top

private theorem coord_congr {n : ℕ} {x y : M} (h : x ≡ y [SMOD moduleLevel D M n])
    (f : M →ₗ[pdCompletion D] pdCompletion D) :
    pdProjection D n (f x) = pdProjection D n (f y) :=
  moduleLevel_scalar_iff.mp (linear_map_level f h)

private theorem free_congr {k n : ℕ} {x y : Fin k → pdCompletion D}
    (h : ∀ i, pdProjection D n (x i) = pdProjection D n (y i)) :
    x ≡ y [SMOD moduleLevel D (Fin k → pdCompletion D) n] := by
  rw [SModEq.sub_mem, pi_eq_sum_univ' (x - y)]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [RingHom.mem_ker, Pi.sub_apply, map_sub, h i, sub_self]

variable [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]

/-- Finite projective coefficients are separated for the projection kernels. -/
theorem moduleLevel_ext {x y : M} (h : ∀ n, x ≡ y [SMOD moduleLevel D M n]) : x = y := by
  obtain ⟨k, _, i, _, hi, _⟩ := Module.Finite.exists_comp_eq_id_of_projective (pdCompletion D) M
  apply hi
  funext j
  exact (pdProjection_isLimit D).ext fun n ↦ coord_congr (h n) ((LinearMap.proj j).comp i)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A compatible sequence of
approximations in a finite projective module over the completion has a
unique limit. Compute each coordinate in a finite free module and retract. -/
theorem existsUnique_moduleLimit (s : ℕ → M)
    (hs : ∀ n, s (n + 1) ≡ s n [SMOD moduleLevel D M n]) :
    ∃! x : M, ∀ n, x ≡ s n [SMOD moduleLevel D M n] := by
  obtain ⟨k, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective (pdCompletion D) M
  have coord (j : Fin k) : ∃ x : pdCompletion D,
      ∀ n, pdProjection D n x = pdProjection D n (i (s n) j) := by
    apply ((pdProjection_isLimit D).existsUnique _ ?_).exists
    intro n
    rw [(pdProjection_isLimit D).τ_π]
    exact coord_congr (hs n) ((LinearMap.proj j).comp i)
  choose z hz using coord
  have hp (n : ℕ) : p z ≡ s n [SMOD moduleLevel D M n] := by
    have h := linear_map_level p (free_congr (x := z) (y := i (s n)) (fun j ↦ hz j n))
    rwa [← LinearMap.comp_apply, hpi, LinearMap.id_apply] at h
  exact ⟨p z, hp, fun _ hx ↦ moduleLevel_ext fun n ↦ (hx n).trans (hp n).symm⟩

end Coefficients

section Continuity

variable {D E : DividedPowerRing.{u}}

/-- The canonical image has the expected projection at every order. -/
@[simp] theorem pdProjection_of (D : DividedPowerRing.{u}) (n : ℕ) (a : D) :
    pdProjection D n (toPDCompletion D a) = Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) a :=
  (pdProjection_apply D n _).trans (toPDCompletion_val D a n)

private theorem lower_rep {m n : ℕ} (hmn : m ≤ n) {a : D} {x : pdCompletion D}
    (ha : Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) a = pdProjection D n x) :
    Ideal.Quotient.mk ((pdSystem D.dividedPowers).level m) a = pdProjection D m x := by
  rw [pdProjection_apply] at ha ⊢
  have e := (pdSystem D.dividedPowers).compat x hmn
  rwa [← ha, Ideal.Quotient.factor_mk] at e

/-- Uniform continuity in the projection filtrations, allowing a change of rings.
For additive maps this is continuity at zero, expressed on differences. -/
@[expose] def ModuleContinuous (D E : DividedPowerRing.{u})
    {N : Type w} [AddCommGroup N] [Module (pdCompletion E) N] (f : pdCompletion D → N) : Prop :=
  ∀ n, ∃ m, ∀ x y, pdProjection D m x = pdProjection D m y →
    f x ≡ f y [SMOD moduleLevel E N n]

variable {N : Type w} [AddCommGroup N] [Module (pdCompletion E) N]
  [Module.Finite (pdCompletion E) N] [Module.Projective (pdCompletion E) N]

/-- Continuous maps to finite projective coefficients agree everywhere if
they agree on the original ring. The two input precisions may differ. -/
theorem continuous_ext {f g : pdCompletion D → N}
    (hf : ModuleContinuous D E f) (hg : ModuleContinuous D E g)
    (h : ∀ a : D, f (toPDCompletion D a) = g (toPDCompletion D a)) : f = g := by
  funext x
  apply moduleLevel_ext (D := E)
  intro n
  obtain ⟨m, hm⟩ := hf n
  obtain ⟨k, hk⟩ := hg n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (pdProjection D (max m k) x)
  have rep (i : ℕ) (hi : i ≤ max m k) :
      pdProjection D i (toPDCompletion D a) = pdProjection D i x :=
    (pdProjection_of D i a).trans (lower_rep hi ha)
  refine (hm _ _ (rep m (le_max_left _ _))).symm.trans ?_
  rw [h a]
  exact hk _ _ (rep k (le_max_right _ _))

/-- Extensionality for continuous semilinear maps from a factorial completion.
The scalar action for semilinearity can be independent of the one defining
the target filtration, for instance for ℤ-linear maps with values in forms. -/
theorem continuous_semilinear_ext {R S : Type*} [Semiring R] [Semiring S]
    [Module R (pdCompletion D)] [Module S N] {σ : R →+* S}
    {f g : pdCompletion D →ₛₗ[σ] N}
    (hf : ModuleContinuous D E f) (hg : ModuleContinuous D E g)
    (h : ∀ a : D, f (toPDCompletion D a) = g (toPDCompletion D a)) : f = g :=
  LinearMap.ext (congrFun (continuous_ext hf hg h))

/-- To compare continuous maps across a continuous ring map and a semilinear
coefficient map, it suffices to compare on the original ring. -/
theorem continuous_semilinear_compare
    {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]
    {φ : pdCompletion D →+* pdCompletion E}
    (hφ : ∀ n, ∃ m, ∀ z, pdProjection D m z = 0 → pdProjection E n (φ z) = 0)
    (F : M →ₛₗ[φ] N) {f : pdCompletion D → M} {g : pdCompletion E → N}
    (hf : ModuleContinuous D D f) (hg : ModuleContinuous E E g)
    (h : ∀ a : D, F (f (toPDCompletion D a)) = g (φ (toPDCompletion D a)))
    (x : pdCompletion D) : F (f x) = g (φ x) := by
  have h₁ : ModuleContinuous D E (F ∘ f) := by
    intro n
    obtain ⟨m, hm⟩ := hφ n
    obtain ⟨k, hk⟩ := hf m
    exact ⟨k, fun a b hab ↦ map_moduleLevel F hm (hk a b hab)⟩
  have h₂ : ModuleContinuous D E (g ∘ φ) := by
    intro n
    obtain ⟨m, hm⟩ := hg n
    obtain ⟨k, hk⟩ := hφ m
    refine ⟨k, fun a b hab ↦ hm _ _ ?_⟩
    have e := hk (a - b) (by rw [map_sub, hab, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at e
  exact congrFun (continuous_ext h₁ h₂ h) x

end Continuity

section Approximation

variable (D : DividedPowerRing.{u}) {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]
  (d : letI := Module.compHom M (toPDCompletion D).toRingHom
       DividedPowerDerivation ℤ D (algebraMap ℤ D) M)

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. Differentiating two representatives
of the same class at order `n + 1` gives the same result at order `n`. -/
theorem pdDerivation_congr (n : ℕ) {a b : D}
    (h : Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n + 1)) a =
      Ideal.Quotient.mk _ b) :
    d a ≡ d b [SMOD moduleLevel D M n] := by
  let _ := Module.compHom M (toPDCompletion D).toRingHom
  rw [SModEq.sub_mem, ← map_sub]
  refine Submodule.smul_induction_on (pdDerivation_mem_pdSystem_smul d n (Ideal.Quotient.eq.mp h))
    (fun c hc z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
  have hc' : toPDCompletion D c ∈ RingHom.ker (pdProjection D n) := by
    rw [RingHom.mem_ker, pdProjection_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  exact Submodule.smul_mem_smul hc' Submodule.mem_top

variable [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. There is a unique value
of the differential at `x` whose class at every level `n` is obtained by
differentiating any representative of `x` at level `n + 1`. -/
theorem existsUnique_approximation (x : pdCompletion D) :
    ∃! z : M, ∀ (n : ℕ) (a : D),
      Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n + 1)) a = pdProjection D (n + 1) x →
      z ≡ d a [SMOD moduleLevel D M n] := by
  choose a ha using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (pdProjection D (n + 1) x)
  have hs (n : ℕ) : d (a (n + 1)) ≡ d (a n) [SMOD moduleLevel D M n] :=
    pdDerivation_congr D d n ((lower_rep (Nat.le_succ _) (ha (n + 1))).trans (ha n).symm)
  obtain ⟨z, hz, hu⟩ := existsUnique_moduleLimit (fun n ↦ d (a n)) hs
  exact ⟨z, fun n b hb ↦ (hz n).trans (pdDerivation_congr D d n ((ha n).trans hb.symm)),
    fun y hy ↦ hu y fun n ↦ hy n (a n) (ha n)⟩

private def value (x : pdCompletion D) : M :=
  (existsUnique_approximation D d x).exists.choose

private theorem value_rep (n : ℕ) {x : pdCompletion D} {a : D}
    (ha : Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n + 1)) a =
      pdProjection D (n + 1) x) :
    value D d x ≡ d a [SMOD moduleLevel D M n] :=
  (existsUnique_approximation D d x).exists.choose_spec n a ha

private theorem value_add (x y : pdCompletion D) :
    value D d (x + y) = value D d x + value D d y := by
  let _ := Module.compHom M (toPDCompletion D).toRingHom
  apply moduleLevel_ext (D := D)
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (pdProjection D (n + 1) x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (pdProjection D (n + 1) y)
  refine (value_rep D d n (a := a + b) (by rw [map_add, ha, hb, map_add])).trans ?_
  rw [d.map_add]
  exact ((value_rep D d n ha).add (value_rep D d n hb)).symm

private theorem value_leibniz (x y : pdCompletion D) :
    value D d (x * y) = x • value D d y + y • value D d x := by
  let _ := Module.compHom M (toPDCompletion D).toRingHom
  apply moduleLevel_ext (D := D)
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (pdProjection D (n + 1) x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (pdProjection D (n + 1) y)
  refine (value_rep D d n (a := a * b) (by rw [map_mul, ha, hb, map_mul])).trans ?_
  rw [d.leibniz]
  exact (smul_moduleLevel ((pdProjection_of D n a).trans (lower_rep (Nat.le_succ n) ha))
      (value_rep D d n hb).symm).add
    (smul_moduleLevel ((pdProjection_of D n b).trans (lower_rep (Nat.le_succ n) hb))
      (value_rep D d n ha).symm)

end Approximation

section Extension

variable (D : DividedPowerRing.{u}) {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]
  (d : letI := Module.compHom M (toPDCompletion D).toRingHom
       DividedPowerDerivation ℤ D (algebraMap ℤ D) M)
variable [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. The continuous ℤ-derivation
on the completed ring with the given PD derivation on the original ring. -/
def limitDerivation : Derivation ℤ (pdCompletion D) M :=
  Derivation.mk' (AddMonoidHom.mk' (value D d) (value_add D d)).toIntLinearMap
    (value_leibniz D d)

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. A representative at level
`n + 1` computes the derivative modulo the `n`-th projection kernel times `M`. -/
theorem limitDerivation_rep (n : ℕ) {x : pdCompletion D} {a : D}
    (ha : Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n + 1)) a =
      pdProjection D (n + 1) x) :
    limitDerivation D d x ≡ d a [SMOD moduleLevel D M n] :=
  value_rep D d n ha

/-- The extension takes the prescribed values on the original ring. -/
@[simp] theorem limitDerivation_of (a : D) : limitDerivation D d (toPDCompletion D a) = d a :=
  moduleLevel_ext fun n ↦ limitDerivation_rep D d n (pdProjection_of D _ a).symm

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. On the completion the
differential still loses at most one level of precision. -/
theorem limitDerivation_congr (n : ℕ) {x y : pdCompletion D}
    (h : pdProjection D (n + 1) x = pdProjection D (n + 1) y) :
    limitDerivation D d x ≡ limitDerivation D d y [SMOD moduleLevel D M n] := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (pdProjection D (n + 1) x)
  exact (limitDerivation_rep D d n ha).trans (limitDerivation_rep D d n (ha.trans h)).symm

/-- Kernel form of the continuity estimate. -/
theorem limitDerivation_mem (n : ℕ) {x : pdCompletion D}
    (hx : x ∈ RingHom.ker (pdProjection D (n + 1))) :
    limitDerivation D d x ∈ moduleLevel D M n := by
  have h := limitDerivation_congr D d n (x := x) (y := 0)
    ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
  rw [map_zero, SModEq.zero] at h
  exact h

/-- Continuity for the inverse limit filtration with finite projective coefficients. -/
theorem limitDerivation_continuous : ModuleContinuous D D (limitDerivation D d) :=
  fun n ↦ ⟨n + 1, fun _ _ ↦ limitDerivation_congr D d n⟩

/-- Even among ordinary continuous ℤ-derivations, this extension is unique. -/
theorem existsUnique_limitDerivation :
    ∃! δ : Derivation ℤ (pdCompletion D) M,
      ModuleContinuous D D δ ∧ ∀ a : D, δ (toPDCompletion D a) = d a := by
  refine ⟨limitDerivation D d, ⟨limitDerivation_continuous D d, limitDerivation_of D d⟩, ?_⟩
  intro δ hδ
  exact Derivation.ext (congrFun (continuous_ext hδ.1 (limitDerivation_continuous D d)
    fun a ↦ (hδ.2 a).trans (limitDerivation_of D d a).symm))

end Extension

section DividedPowers

variable (D : DividedPowerRing.{u}) {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]
  (d : letI := Module.compHom M (toPDCompletion D).toRingHom
       DividedPowerDerivation ℤ D (algebraMap ℤ D) M)
variable [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The chain rule holds on the
whole completed PD ideal. Choose representatives in the original ideal at
the precision required for differentiating. -/
theorem limitDerivation_map_dpow (k : ℕ) (hk : 0 < k) (x : pdCompletion D)
    (hx : x ∈ (pdCompletion D).ideal) :
    limitDerivation D d ((pdCompletion D).dividedPowers.dpow k x) =
      (pdCompletion D).dividedPowers.dpow (k - 1) x • limitDerivation D d x := by
  let _ := Module.compHom M (toPDCompletion D).toRingHom
  apply moduleLevel_ext (D := D)
  intro n
  obtain ⟨a, ha, he⟩ := (mem_completedPDIdeal_iff D.dividedPowers x).mp hx (n + 1)
  have rep (j : ℕ) :
      Ideal.Quotient.mk ((pdSystem D.dividedPowers).level (n + 1)) (D.dividedPowers.dpow j a) =
        pdProjection D (n + 1) ((pdCompletion D).dividedPowers.dpow j x) := by
    rw [pdProjection_apply]
    exact (completedDividedPowers_apply D.dividedPowers j x hx _ a ha he).symm
  refine (limitDerivation_rep D d n (rep k)).trans ?_
  rw [d.map_dpow k hk a ha]
  have he' := he.trans (pdProjection_apply D (n + 1) x).symm
  exact smul_moduleLevel
    ((pdProjection_of D n _).trans (lower_rep (Nat.le_succ n) (rep (k - 1))))
    (limitDerivation_rep D d n he').symm

/-- The extension bundled with its divided-power chain rule. -/
@[expose] def limitPDDerivation :
    DividedPowerDerivation ℤ (pdCompletion D) (algebraMap ℤ (pdCompletion D)) M where
  toDerivation := limitDerivation D d
  map_ringHom' := (limitDerivation D d).map_algebraMap
  map_dpow' := limitDerivation_map_dpow D d

end DividedPowers

section Naturality

variable {D E : DividedPowerRing.{u}}
  {M : Type v} [AddCommGroup M] [Module (pdCompletion D) M]
  [Module.Finite (pdCompletion D) M] [Module.Projective (pdCompletion D) M]
  {N : Type w} [AddCommGroup N] [Module (pdCompletion E) N]
  [Module.Finite (pdCompletion E) N] [Module.Projective (pdCompletion E) N]

/-- `pdMap` with domain and codomain bundled as PD completions, so that
semilinear maps use the same module instances as the derivations. -/
@[expose] def completionRingHom (φ : DividedPowers.DPMorphism D.dividedPowers E.dividedPowers) :
    pdCompletion D →+* pdCompletion E :=
  pdMap φ.isDPMorphism

/-- The induced map extends the map on the original rings. -/
@[simp] theorem completionRingHom_of (φ : DividedPowers.DPMorphism D.dividedPowers E.dividedPowers)
    (a : D) : completionRingHom φ (toPDCompletion D a) = toPDCompletion E (φ.toRingHom a) :=
  pdMap_of φ.isDPMorphism a

/-- The map on factorial completions induced by a PD morphism sends the
kernel of each projection to the kernel of the corresponding projection. -/
theorem completionRingHom_projection_zero (φ : DividedPowers.DPMorphism D.dividedPowers E.dividedPowers)
    (n : ℕ) (x : pdCompletion D) (hx : pdProjection D n x = 0) :
    pdProjection E n (completionRingHom φ x) = 0 := by
  rw [pdProjection_apply] at hx ⊢
  exact (congrArg (Ideal.quotientMap _ φ.toRingHom (pd_le φ.isDPMorphism n)) hx).trans (map_zero _)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Compatibility with a PD map
and a semilinear coefficient map passes to the continuous extensions. -/
theorem limitDerivation_natural (φ : DividedPowers.DPMorphism D.dividedPowers E.dividedPowers)
    (F : M →ₛₗ[completionRingHom φ] N)
    (d : letI := Module.compHom M (toPDCompletion D).toRingHom
         DividedPowerDerivation ℤ D (algebraMap ℤ D) M)
    (d' : letI := Module.compHom N (toPDCompletion E).toRingHom
          DividedPowerDerivation ℤ E (algebraMap ℤ E) N)
    (h : ∀ a : D, F (d a) = d' (φ.toRingHom a)) (x : pdCompletion D) :
    F (limitDerivation D d x) = limitDerivation E d' (completionRingHom φ x) := by
  refine continuous_semilinear_compare (fun n ↦ ⟨n, completionRingHom_projection_zero φ n⟩) F
    (limitDerivation_continuous D d) (limitDerivation_continuous E d') ?_ x
  intro a
  rw [limitDerivation_of, completionRingHom_of, limitDerivation_of, h]

end Naturality

end Masullo.ADII.Affine.ClassicalCech.PDVertical
