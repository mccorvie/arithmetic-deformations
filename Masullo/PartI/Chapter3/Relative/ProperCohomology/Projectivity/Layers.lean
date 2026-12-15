module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Torsion

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Recover the integral short exact sequences
of Complete, (I.3.5.5.3), with the specified multiplication map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {A : Type} [CommRing A] (t : A) (K : DerivedCategory (ModuleCat.{0} A))
  (i : ℤ) (n : ℕ)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

private theorem exists_lastLayer
    (hs : Function.Surjective (toPrecision t K i 0)) :
    ∃ j : precision t K i 0 ⟶ precision t K i (n+1), ∀ x : (H i).obj K,
      j (toPrecision t K i 0 x) = toPrecision t K i (n+1) (t ^ (n+1) • x) := by
  let q := (toPrecision t K i 0).hom
  let g := (toPrecision t K i (n+1)).hom.comp (LinearMap.lsmul A ((H i).obj K) (t ^ (n+1)))
  have hk : LinearMap.ker q ≤ LinearMap.ker g := by
    intro x hx
    change toPrecision t K i 0 x = 0 at hx
    rw [toPrecision_eq_zero_iff, pow_one] at hx
    obtain ⟨y, rfl⟩ := hx
    change toPrecision t K i (n+1) (t ^ (n+1) • t • y) = 0
    rw [toPrecision_eq_zero_iff, ← mul_smul, ← pow_succ]
    exact ⟨y, rfl⟩
  exact ⟨ModuleCat.ofHom (q.liftOfSurjective hs ⟨g, hk⟩),
    fun _ => LinearMap.equivOfSurjective_apply hs hk⟩

private theorem lastLayer_injective (hr : IsSMulRegular ((H i).obj K) t)
    (hs : Function.Surjective (toPrecision t K i 0))
    (j : precision t K i 0 ⟶ precision t K i (n+1))
    (hj : ∀ x : (H i).obj K, j (toPrecision t K i 0 x) = toPrecision t K i (n+1) (t ^ (n+1) • x)) :
    Function.Injective j := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  rw [hj, toPrecision_eq_zero_iff] at hy
  obtain ⟨z, hz⟩ := hy
  rw [pow_succ _ (n+1), mul_smul] at hz
  rw [toPrecision_eq_zero_iff, pow_one]
  exact ⟨z, hr.pow (n+1) hz⟩

private theorem lastLayer_exact
    (hs : ∀ m, Function.Surjective (toPrecision t K i m))
    (j : precision t K i 0 ⟶ precision t K i (n+1))
    (hj : ∀ x : (H i).obj K, j (toPrecision t K i 0 x) = toPrecision t K i (n+1) (t ^ (n+1) • x)) :
    Function.Exact j (reduction t K i n) := by
  have he (x : (H i).obj K) : reduction t K i n (toPrecision t K i (n+1) x) = toPrecision t K i n x :=
    congrArg (fun f : (H i).obj K ⟶ precision t K i n => f x) (toPrecision_reduction t K i n)
  intro y
  constructor
  · obtain ⟨x, rfl⟩ := hs (n+1) y
    rw [he, toPrecision_eq_zero_iff]
    rintro ⟨z, rfl⟩
    exact ⟨_, hj z⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hs 0 x
    rw [hj, he, toPrecision_eq_zero_iff]
    exact ⟨_, rfl⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, short exact sequence before lifting
de Rham classes (Complete, (I.3.5.5.3)). The first map is induced by
multiplication by `t^(n+1)` and the last map is the transition in the
principal Koszul tower. No finite generation or projectivity is needed. -/
theorem precision_shortExact (hc : IsDerivedCompleteAt K t)
    [Module.Flat ℤ (precision t K i 0)] [Module.Flat ℤ (precision t K (i+1) 0)]
    (hprev : ∀ m, Function.Surjective (rationalReduction t K (i-1) m))
    (hcur : ∀ m, Function.Surjective (rationalReduction t K i m)) :
    ∃ j : precision t K i 0 ⟶ precision t K i (n+1),
      (∀ x : (H i).obj K, j (toPrecision t K i 0 x) = toPrecision t K i (n+1) (t ^ (n+1) • x)) ∧
      Function.Injective j ∧ Function.Exact j (reduction t K i n) ∧
      Function.Surjective (reduction t K i n) := by
  have hs := toPrecision_surjective t K hc i hcur
  have hr := regular_of_rationalReduction t K hc (i-1) i (sub_add_cancel i 1) hprev
  obtain ⟨j, hj⟩ := exists_lastLayer t K i n (hs 0)
  exact ⟨j, hj, lastLayer_injective t K i n hr (hs 0) j hj, lastLayer_exact t K i n hs j hj,
    reduction_surjective t K i n (hcur n)⟩

section BaseChange

open scoped TensorProduct
open ModuleCat
local notation "red(" k ")" => Ideal.Quotient.mk ((Ideal.span (Set.singleton t)) ^ (k+1))

/-- Scalar extension along a surjection is the quotient by the kernel,
with the canonical map induced by the unit. This is the quotient calculation
of ADII §7.3 applied to both the special fibre and higher precisions. -/
theorem scalar_quotient {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (hs : Function.Surjective φ) (M : ModuleCat.{0} R) :
    let U := ModuleCat.restrictScalars φ
    let E := ModuleCat.extendScalars φ
    ∃ e : U.obj (E.obj M) ≃ₗ[R] M ⧸ (RingHom.ker φ • (⊤ : Submodule R M)),
      ∀ x : M, e ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M x) =
        Submodule.Quotient.mk x := by
  let B := (ModuleCat.restrictScalars φ).obj (ModuleCat.of T T)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : B ≃ₗ[R] R ⧸ RingHom.ker φ := {
    a.toAddEquiv with
    map_smul' := by
      intro r x
      let y : T := x
      change a (φ r * y) = r • a y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }
  let u : B := (1 : T)
  have hu : b u = 1 := map_one a
  let q := TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker φ)
  refine ⟨(TensorProduct.congr b (LinearEquiv.refl R M)).trans q, fun x => ?_⟩
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  change q (TensorProduct.congr b (LinearEquiv.refl R M) (u ⊗ₜ[R] x)) = _
  rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker φ) x

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Cohomology commutes with every finite
reduction. The isomorphism is required to identify the two quotient maps. -/
theorem precision_iso (hs : Function.Surjective (toPrecision t K i n)) :
    ∃ e : (restrictScalars red(n)).obj ((extendScalars red(n)).obj ((H i).obj K)) ≅
        precision t K i n,
      ∀ x : (H i).obj K, e.hom ((extendRestrictScalarsAdj red(n)).unit.app _ x) =
        toPrecision t K i n x := by
  let I := (Ideal.span {t}) ^ (n+1)
  let q := (toPrecision t K i n).hom
  obtain ⟨a, ha⟩ := scalar_quotient (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective ((H i).obj K)
  have hk : RingHom.ker (Ideal.Quotient.mk I) • (⊤ : Submodule A ((H i).obj K)) =
      LinearMap.ker q := by
    rw [Ideal.mk_ker]
    ext x
    change x ∈ (Ideal.span {t}) ^ (n+1) • (⊤ : Submodule A ((H i).obj K)) ↔
      toPrecision t K i n x = 0
    rw [toPrecision_eq_zero_iff, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
  let b := (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hs)
  exact ⟨(a.trans b).toModuleIso, fun x => congrArg b (ha x)⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Reducing any chosen lift of the fibre
gives isomorphisms from `A/(t^(n+1)) ⊗[R] P` to the cohomology at that
precision. On all generators they are the projections of a single lift,
so `toPrecision_reduction` gives their compatibility. -/
theorem precision_lifts {R : Type} [CommRing R] (ι : R →+* A) (P : ModuleCat.{0} R)
    (u : (extendScalars ι).obj P ≅ (H i).obj K)
    (hs : ∀ m, Function.Surjective (toPrecision t K i m)) :
    ∃ e : ∀ m : ℕ, (restrictScalars red(m)).obj ((extendScalars ((red(m)).comp ι)).obj P) ≅
        precision t K i m,
      ∀ m (p : P), (e m).hom ((extendRestrictScalarsAdj ((red(m)).comp ι)).unit.app P p) =
        toPrecision t K i m (u.hom ((extendRestrictScalarsAdj ι).unit.app P p)) := by
  choose a ha using fun m => precision_iso t K i m (hs m)
  refine ⟨fun m => (restrictScalars red(m)).mapIso
    ((extendScalarsComp ι red(m)).app P ≪≫ (extendScalars red(m)).mapIso u) ≪≫ a m,
    fun m p => ?_⟩
  let v := (extendRestrictScalarsAdj ι).unit.app P p
  refine Eq.trans ?_ (ha m (u.hom v))
  exact congrArg (fun x => (a m).hom ((extendScalars red(m)).map u.hom x))
    (extendScalarsComp_hom_app_one_tmul ι red(m) P p)

end BaseChange

end Masullo.ADII.Scholze.Projectivity
