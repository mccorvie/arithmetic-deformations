module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import Masullo.PartI.Chapter3.Periods.BettiLattices_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.2, pp. 24–26. The algebra of Betti lattices: the canonical
`D`-lattice of Proposition 9.2.3(2), and the degree-zero obstruction in the proof of
Theorem 9.2.2. Here `B = ℤ[1/N]`, `D = B⟦h⟧` and `L = D[1/h]`, which is the
Laurent series ring `B⸨h⸩` (Mathlib's `LaurentSeries` is the localization of
`PowerSeries` at the variable). The modules `Q_Y`, `V_Y` and the period comparisons
`β_{Y,p}` themselves are not stated here; see `.agent/REPORT.md`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open scoped LaurentSeries

section Helpers

/-- In a ring of Hahn series over a domain, the leading coefficient of a square root
of `-1` is again a square root of `-1`. -/
private theorem leadingCoeff_sq_eq_neg_one {R : Type*} [CommRing R] [NoZeroDivisors R]
    {x : HahnSeries ℤ R} (hx : x ^ 2 = -1) : x.leadingCoeff ^ 2 = -1 := by
  have h := congrArg HahnSeries.leadingCoeff hx
  rwa [pow_two, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_neg,
    HahnSeries.leadingCoeff_one, ← pow_two] at h

/-- `ℤ[1/n]` is a domain for `n ≠ 0`. -/
private theorem away_isDomain {n : ℤ} (hn : n ≠ 0) : IsDomain (Localization.Away n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hn)

/-- `ℤ[1/n]` has no square root of `-1`: it maps to `ℚ`. -/
private theorem away_no_sqrt_neg_one {n : ℤ} (hn : n ≠ 0) (y : Localization.Away n) :
    y ^ 2 ≠ -1 := by
  intro hy
  have hu : IsUnit (Int.castRingHom ℚ n) := isUnit_iff_ne_zero.mpr (by simpa using hn)
  have h : (IsLocalization.Away.lift n hu y) ^ 2 = -1 := by
    rw [← map_pow, hy, map_neg, map_one]
  nlinarith [sq_nonneg (IsLocalization.Away.lift n hu y)]

end Helpers

section LatticeHelpers

open PowerSeries

/-- `ℤ[1/n]` is a principal ideal ring. -/
private theorem away_isPrincipalIdealRing (n : ℤ) : IsPrincipalIdealRing (Localization.Away n) :=
  ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers n) (Localization.Away n) I]
    exact (IsPrincipalIdealRing.principal _).map_ringHom _⟩

/-- Over a principal ideal domain `B`, a submodule of `B⟦X⟧ⁿ` that is saturated for `X` is free
of finite rank: lift a basis of its module of constant terms, and conclude by Nakayama. -/
private theorem free_of_X_saturated {B : Type*} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    {n : ℕ} (N : Submodule B⟦X⟧ (Fin n → B⟦X⟧))
    (hsat : ∀ v : Fin n → B⟦X⟧, (X : B⟦X⟧) • v ∈ N → v ∈ N) :
    ∃ s : ℕ, Nonempty (Module.Basis (Fin s) B⟦X⟧ N) := by
  classical
  -- constant coefficients of the vectors of `N`
  let c0 : (Fin n → B⟦X⟧) → (Fin n → B) := fun v j => constantCoeff (v j)
  have c0_add : ∀ v w, c0 (v + w) = c0 v + c0 w := fun v w => by
    funext j; simp [c0]
  have c0_smul : ∀ (d : B⟦X⟧) v, c0 (d • v) = constantCoeff d • c0 v := fun d v => by
    funext j; simp [c0]
  have c0_sum : ∀ (s : ℕ) (g : Fin s → B⟦X⟧) (v : Fin s → Fin n → B⟦X⟧),
      c0 (∑ i, g i • v i) = ∑ i, constantCoeff (g i) • c0 (v i) := fun s g v => by
    funext j; simp [c0, Finset.sum_apply]
  have c0_zero : ∀ v, c0 v = 0 → ∃ u, v = (X : B⟦X⟧) • u := fun v hv => by
    have h : ∀ j, ∃ y, v j = X * y := fun j => X_dvd_iff.mpr (congrFun hv j)
    choose u hu using h
    exact ⟨u, funext fun j => by simp [hu j]⟩
  let W : Submodule B (Fin n → B) :=
    { carrier := {w | ∃ v ∈ N, c0 v = w}
      zero_mem' := ⟨0, N.zero_mem, by funext j; simp [c0]⟩
      add_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, N.add_mem hv hw, c0_add v w⟩
      smul_mem' := by
        rintro b _ ⟨v, hv, rfl⟩
        exact ⟨C b • v, N.smul_mem _ hv, by rw [c0_smul]; simp⟩ }
  obtain ⟨s, ⟨bW⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun B (Fin n)) W
  have hex : ∀ i, ∃ v ∈ N, c0 v = (bW i : Fin n → B) := fun i => (bW i).2
  choose v hvN hv using hex
  have hX : ∀ w : Fin n → B⟦X⟧, (X : B⟦X⟧) • w = 0 → w = 0 := fun w hw => by
    funext j
    have := congrFun hw j
    simpa [X_ne_zero] using this
  -- a relation has coefficients with vanishing constant term
  have key : ∀ g : Fin s → B⟦X⟧, ∑ i, g i • v i = 0 → ∀ i, constantCoeff (g i) = 0 := by
    intro g hg
    have h1 : ∑ i, constantCoeff (g i) • (bW i : Fin n → B) = 0 := by
      have := c0_sum s g v
      rw [hg] at this
      simp only [hv] at this
      rw [← this]; funext j; simp [c0]
    have h2 : ∑ i, constantCoeff (g i) • bW i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using h1
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ h2
  have div : ∀ k : ℕ, ∀ g : Fin s → B⟦X⟧, ∑ i, g i • v i = 0 → ∀ i, (X : B⟦X⟧) ^ k ∣ g i := by
    intro k
    induction k with
    | zero => intro g _ i; simp
    | succ k ih =>
      intro g hg
      have h : ∀ i, ∃ y, g i = X * y := fun i => X_dvd_iff.mpr (key g hg i)
      choose g' hg' using h
      have hg0 : ∑ i, g' i • v i = 0 := by
        apply hX
        rw [Finset.smul_sum, ← hg]
        exact Finset.sum_congr rfl fun i _ => by rw [hg' i, smul_smul]
      intro i
      rw [hg' i, pow_succ']
      exact mul_dvd_mul_left _ (ih g' hg0 i)
  have hli : LinearIndependent B⟦X⟧ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    ext m
    have := X_pow_dvd_iff.mp (div (m + 1) g hg i) m (Nat.lt_succ_self m)
    simpa using this
  -- spanning, by Nakayama
  have hNoeth : IsNoetherianRing B⟦X⟧ := inferInstance
  have hfg : N.FG := IsNoetherian.noetherian N
  have hJ : Ideal.span {(X : B⟦X⟧)} ≤ Ring.jacobson B⟦X⟧ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ring.mem_jacobson_iff.mpr fun y => isUnit_iff_constantCoeff.mpr (by simp)
  have hspan : N ≤ Submodule.span B⟦X⟧ (Set.range v) := by
    refine Submodule.le_of_le_smul_of_le_jacobson hfg hJ ?_
    intro x hx
    have hxW : c0 x ∈ W := ⟨x, hx, rfl⟩
    have hsum := bW.sum_repr ⟨c0 x, hxW⟩
    set a := bW.repr ⟨c0 x, hxW⟩ with ha
    have hy : ∑ i, C (a i) • v i ∈ Submodule.span B⟦X⟧ (Set.range v) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hyN : ∑ i, C (a i) • v i ∈ N :=
      Submodule.sum_mem _ fun i _ => N.smul_mem _ (hvN i)
    have hc : c0 (x - ∑ i, C (a i) • v i) = 0 := by
      have h1 : c0 (∑ i, C (a i) • v i) = c0 x := by
        rw [c0_sum]
        simp only [hv, constantCoeff_C]
        have := congrArg Subtype.val hsum
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
      have h2 := c0_add (x - ∑ i, C (a i) • v i) (∑ i, C (a i) • v i)
      rw [sub_add_cancel, h1] at h2
      exact (add_eq_right.mp h2.symm)
    obtain ⟨u, hu⟩ := c0_zero _ hc
    have huN : u ∈ N := hsat u (hu ▸ N.sub_mem hx hyN)
    have : x = ∑ i, C (a i) • v i + (X : B⟦X⟧) • u := by rw [← hu]; abel
    rw [this]
    exact Submodule.add_mem_sup hy
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) huN)
  -- assemble the basis of `N`
  let v' : Fin s → N := fun i => ⟨v i, hvN i⟩
  have hli' : LinearIndependent B⟦X⟧ v' := LinearIndependent.of_comp N.subtype hli
  have hspan' : ⊤ ≤ Submodule.span B⟦X⟧ (Set.range v') := by
    rintro ⟨x, hx⟩ -
    have h1 := hspan hx
    have h2 : Set.range v = N.subtype '' Set.range v' := by
      rw [← Set.range_comp]; rfl
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy
  exact ⟨s, ⟨Module.Basis.mk hli' hspan'⟩⟩

/-- The dual of a finite `B⟦X⟧`-module is finite free: evaluation at generators identifies it
with an `X`-saturated submodule of `B⟦X⟧ⁿ`. -/
private theorem dual_free_finite {B : Type*} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (M : Type*) [AddCommGroup M] [Module B⟦X⟧ M] [Module.Finite B⟦X⟧ M] :
    Module.Free B⟦X⟧ (Module.Dual B⟦X⟧ M) ∧ Module.Finite B⟦X⟧ (Module.Dual B⟦X⟧ M) := by
  classical
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin (R := B⟦X⟧) (M := M)
  let E : Module.Dual B⟦X⟧ M →ₗ[B⟦X⟧] (Fin n → B⟦X⟧) :=
    LinearMap.pi fun i => LinearMap.applyₗ (p i)
  have hE : ∀ φ i, E φ i = φ (p i) := fun φ i => rfl
  have hEinj : Function.Injective E := by
    intro φ ψ h
    apply LinearMap.ext_on_range hp
    intro i; exact congrFun h i
  have hsat : ∀ w : Fin n → B⟦X⟧,
      (X : B⟦X⟧) • w ∈ LinearMap.range E → w ∈ LinearMap.range E := by
    rintro w ⟨φ, hφ⟩
    have hdiv : ∀ m, ∃ y, φ m = X * y := by
      have h : (⊤ : Submodule B⟦X⟧ M) ≤ Submodule.comap φ (Ideal.span {(X : B⟦X⟧)}) := by
        rw [← hp, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe,
          Ideal.mem_span_singleton]
        exact ⟨w i, by rw [← hE, hφ]; rfl⟩
      intro m
      exact Ideal.mem_span_singleton.mp (h (Submodule.mem_top (x := m)))
    choose ψ hψ using hdiv
    have hX : (X : B⟦X⟧) ≠ 0 := X_ne_zero
    refine ⟨{ toFun := ψ, map_add' := fun a b => ?_, map_smul' := fun d a => ?_ }, ?_⟩
    · apply mul_left_cancel₀ hX; rw [← hψ, map_add, hψ, hψ, mul_add]
    · apply mul_left_cancel₀ hX
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [← hψ, map_smul, hψ, smul_eq_mul]; ring
    · funext i
      apply mul_left_cancel₀ hX
      rw [hE]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hψ, ← hE, hφ]; rfl
  obtain ⟨s, ⟨b⟩⟩ := free_of_X_saturated (LinearMap.range E) hsat
  let e : Module.Dual B⟦X⟧ M ≃ₗ[B⟦X⟧] LinearMap.range E := LinearEquiv.ofInjective E hEinj
  exact ⟨Module.Free.of_basis (b.map e.symm), Module.Finite.of_basis (b.map e.symm)⟩

/-- If `φ` is a basis of the dual of `M`, then the coordinate map `M → B⟦X⟧ʳ` has image whose
`X`-saturation is everything. -/
private theorem dual_coords {B : Type*} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (M : Type*) [AddCommGroup M] [Module B⟦X⟧ M] {r : ℕ}
    (φ : Module.Basis (Fin r) B⟦X⟧ (Module.Dual B⟦X⟧ M)) (w : Fin r → B⟦X⟧) :
    ∃ (k : ℕ) (m : M), (fun i => φ i m) = (X : B⟦X⟧) ^ k • w := by
  classical
  let Φ : M →ₗ[B⟦X⟧] (Fin r → B⟦X⟧) := LinearMap.pi fun i => φ i
  have hΦ : ∀ m i, Φ m i = φ i m := fun m i => rfl
  have G : ∀ χ : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] B⟦X⟧, χ ∘ₗ Φ = 0 → χ = 0 := by
    intro χ hχ
    have h1 : ∑ j, χ (fun l => if j = l then 1 else 0) • φ j = 0 := by
      refine LinearMap.ext fun m => ?_
      have := LinearMap.congr_fun hχ m
      rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ χ (Φ m)] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at this ⊢
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [hΦ, mul_comm]
    have h2 := Fintype.linearIndependent_iff.mp φ.linearIndependent _ h1
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ χ w]
    simp [h2]
  let Sat : Submodule B⟦X⟧ (Fin r → B⟦X⟧) :=
    { carrier := {w | ∃ k : ℕ, (X : B⟦X⟧) ^ k • w ∈ LinearMap.range Φ}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        have : (X : B⟦X⟧) ^ (k + l) • (a + b) =
            (X : B⟦X⟧) ^ l • ((X : B⟦X⟧) ^ k • a) + (X : B⟦X⟧) ^ k • ((X : B⟦X⟧) ^ l • b) := by
          rw [smul_add, smul_smul, smul_smul, pow_add, mul_comm]
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hk) (Submodule.smul_mem _ _ hl)
      smul_mem' := by
        rintro d a ⟨k, hk⟩
        exact ⟨k, by rw [smul_comm]; exact Submodule.smul_mem _ _ hk⟩ }
  have hSat : ∀ w, (X : B⟦X⟧) • w ∈ Sat → w ∈ Sat := by
    rintro w ⟨k, hk⟩
    exact ⟨k + 1, by rwa [pow_succ, mul_smul]⟩
  obtain ⟨s, ⟨g⟩⟩ := free_of_X_saturated Sat hSat
  have hΦS : ∀ m, Φ m ∈ Sat := fun m => ⟨0, by simp⟩
  let Φ' : M →ₗ[B⟦X⟧] Sat := Φ.codRestrict Sat hΦS
  let τ : Fin s → ((Fin r → B⟦X⟧) →ₗ[B⟦X⟧] B⟦X⟧) := fun i =>
    ∑ j, φ.repr ((g.coord i) ∘ₗ Φ') j • (LinearMap.proj j : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] B⟦X⟧)
  have hτΦ : ∀ i m, τ i (Φ m) = g.coord i (Φ' m) := by
    intro i m
    have := congrArg (fun ψ : Module.Dual B⟦X⟧ M => ψ m) (φ.sum_repr ((g.coord i) ∘ₗ Φ'))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply] at this
    simp only [τ, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, hΦ]
    exact this
  have hτ : ∀ i (w : Sat), τ i w = g.coord i w := by
    rintro i ⟨w, k, m, hm⟩
    have hX : (X : B⟦X⟧) ^ k ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_left_cancel₀ hX
    have hw : Φ' m = (X : B⟦X⟧) ^ k • (⟨w, k, m, hm⟩ : Sat) := Subtype.ext hm
    calc (X : B⟦X⟧) ^ k * τ i w = τ i ((X : B⟦X⟧) ^ k • w) := by rw [map_smul, smul_eq_mul]
      _ = τ i (Φ m) := by rw [hm]
      _ = g.coord i (Φ' m) := hτΦ i m
      _ = (X : B⟦X⟧) ^ k * g.coord i ⟨w, k, m, hm⟩ := by rw [hw, map_smul, smul_eq_mul]
  let ρ : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] (Fin r → B⟦X⟧) :=
    ∑ i, (τ i).smulRight (g i : Fin r → B⟦X⟧)
  have hρ_apply : ∀ u, ρ u = ∑ i, τ i u • (g i : Fin r → B⟦X⟧) := fun u => by
    simp only [ρ, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hρ : ∀ u : Sat, ρ u = u := by
    intro u
    have := congrArg Subtype.val (g.sum_repr u)
    rw [hρ_apply]
    simp only [hτ, Module.Basis.coord_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
  have hρS : ∀ u, ρ u ∈ Sat := fun u => by
    rw [hρ_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (g i).2
  have hz : ∀ l, (LinearMap.proj l : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] B⟦X⟧) ∘ₗ (LinearMap.id - ρ) = 0 := by
    intro l
    apply G
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.proj_apply, LinearMap.zero_apply, Pi.sub_apply]
    rw [hρ ⟨Φ m, hΦS m⟩, sub_self]
  have hw : w = ρ w := by
    funext l
    have := LinearMap.congr_fun (hz l) w
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.proj_apply, LinearMap.zero_apply, Pi.sub_apply] at this
    exact sub_eq_zero.mp this
  obtain ⟨k, m, hm⟩ : w ∈ Sat := hw ▸ hρS w
  exact ⟨k, m, hm⟩

/-- The double dual of a finite torsionless submodule `M` of a `B⟦X⟧`-module `Qf` on which `X`
is bijective and which is the union of the `X⁻ᵏ M` is finite free, and embeds in `Qf` as a
localization at the powers of `X`, extending the inclusion of `M`. -/
private theorem lattice_abstract {B : Type*} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    {Qf : Type*} [AddCommGroup Qf] [Module B⟦X⟧ Qf]
    (hbij : Function.Bijective fun q : Qf => (X : B⟦X⟧) • q)
    (M : Submodule B⟦X⟧ Qf) [Module.Finite B⟦X⟧ M]
    (hinj : Function.Injective (Module.Dual.eval B⟦X⟧ M))
    (hM : ∀ q : Qf, ∃ k : ℕ, (X : B⟦X⟧) ^ k • q ∈ M) :
    Module.Free B⟦X⟧ (Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M)) ∧
      Module.Finite B⟦X⟧ (Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M)) ∧
      ∃ j : Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M) →ₗ[B⟦X⟧] Qf,
        IsLocalizedModule (Submonoid.powers (X : B⟦X⟧)) j ∧
        ∀ m : M, j (Module.Dual.eval B⟦X⟧ M m) = m := by
  classical
  obtain ⟨hNfree, hNfin⟩ := dual_free_finite (B := B) M
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨r, ⟨φ⟩⟩ : ∃ r : ℕ, Nonempty (Module.Basis (Fin r) B⟦X⟧ (Module.Dual B⟦X⟧ M)) :=
    ⟨_, ⟨Module.finBasis B⟦X⟧ (Module.Dual B⟦X⟧ M)⟩⟩
  have hpow : ∀ k : ℕ, Function.Bijective fun q : Qf => (X : B⟦X⟧) ^ k • q := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_smul]
      exact Function.bijective_id
    | succ k ih =>
      have : (fun q : Qf => (X : B⟦X⟧) ^ (k + 1) • q) =
          (fun q => (X : B⟦X⟧) ^ k • q) ∘ (fun q => (X : B⟦X⟧) • q) := by
        funext q; simp [pow_succ, mul_smul]
      rw [this]; exact ih.comp hbij
  have hΦinj : ∀ m : M, (∀ i, φ i m = 0) → m = 0 := by
    intro m hm
    apply hinj
    rw [map_zero]
    refine LinearMap.ext fun ψ => ?_
    have h := congrArg (fun f : Module.Dual B⟦X⟧ M => f m) (φ.sum_repr ψ)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hm, smul_zero,
      Finset.sum_const_zero] at h
    rw [Module.Dual.eval_apply, LinearMap.zero_apply]
    exact h.symm
  have hex : ∀ i : Fin r, ∃ (k : ℕ) (m : M),
      (fun l => φ l m) = (X : B⟦X⟧) ^ k • (Pi.single i 1 : Fin r → B⟦X⟧) :=
    fun i => dual_coords M φ _
  choose k m hm using hex
  let K := ∑ i, k i
  let m' : Fin r → M := fun i => (X : B⟦X⟧) ^ (K - k i) • m i
  have hm' : ∀ i l, φ l (m' i) = (X : B⟦X⟧) ^ K * (Pi.single i 1 : Fin r → B⟦X⟧) l := by
    intro i l
    have hk : k i ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h := congrFun (hm i) l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simp only [m', map_smul, smul_eq_mul]
    rw [h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  have hq : ∀ i, ∃ q : Qf, (X : B⟦X⟧) ^ K • q = m' i := fun i => (hpow K).2 _
  choose q hq using hq
  let J : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] Qf :=
    ∑ i, (LinearMap.proj i : (Fin r → B⟦X⟧) →ₗ[B⟦X⟧] B⟦X⟧).smulRight (q i)
  have hJ : ∀ w, J w = ∑ i, w i • q i := fun w => by
    simp only [J, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hJΦ : ∀ x : M, J (fun l => φ l x) = x := by
    intro x
    have hsum : (∑ i, φ i x • m' i : M) = (X : B⟦X⟧) ^ K • x := by
      rw [← sub_eq_zero]
      apply hΦinj
      intro l
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, hm', Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    apply (hpow K).1
    change (X : B⟦X⟧) ^ K • J (fun l => φ l x) = (X : B⟦X⟧) ^ K • (x : Qf)
    rw [hJ, Finset.smul_sum, ← Submodule.coe_smul, ← hsum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hq]
    rfl
  let ev : Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M) →ₗ[B⟦X⟧] (Fin r → B⟦X⟧) :=
    LinearMap.pi fun i => LinearMap.applyₗ (φ i)
  have hev : ∀ a, ev a = fun l => a (φ l) := fun a => rfl
  have hj : ∀ x : M, (J ∘ₗ ev) (Module.Dual.eval B⟦X⟧ M x) = x := fun x => by
    rw [LinearMap.comp_apply, hev]
    exact hJΦ x
  have hJinj : ∀ w, J w = 0 → w = 0 := by
    intro w hw
    obtain ⟨k, x, hx⟩ := dual_coords M φ w
    have h1 : (x : Qf) = 0 := by rw [← hJΦ x, hx, map_smul, hw, smul_zero]
    have hx0 : x = 0 := Subtype.ext h1
    have h2 : (X : B⟦X⟧) ^ k • w = 0 := by
      rw [← hx, hx0]; funext l; simp
    funext l
    have h3 := congrFun h2 l
    simpa [X_ne_zero] using h3
  have hevinj : Function.Injective ev := by
    intro a b hab
    apply φ.ext
    intro i; exact congrFun hab i
  refine ⟨J ∘ₗ ev, ⟨?_, ?_, ?_⟩, hj⟩
  · rintro ⟨_, k, rfl⟩
    rw [Module.End.isUnit_iff]
    exact hpow k
  · intro y
    obtain ⟨k, hk⟩ := hM y
    refine ⟨(Module.Dual.eval B⟦X⟧ M ⟨_, hk⟩, ⟨_, k, rfl⟩), ?_⟩
    rw [hj]; rfl
  · intro a b hab
    refine ⟨1, ?_⟩
    have h1 : ev (a - b) = 0 :=
      hJinj _ (by rw [map_sub, map_sub, sub_eq_zero]; exact hab)
    have h2 : a - b = 0 := hevinj (by rw [h1, map_zero])
    rw [sub_eq_zero.mp h2]

end LatticeHelpers

section Lattice

variable (N : ℕ+)
local notation "B" => Localization.Away (N.val : ℤ)
local notation "D" => PowerSeries B
local notation "L" => LaurentSeries B

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 104. Canonical `D`-lattice. Let `H` be a
finite `D`-module, `Q = H[1/h]` (a `D`-linear map `ι` exhibiting `Q` as the
localization at the powers of `h`), and `Q^f = Q/Q_tors`. Let `M` be the image of
`H` in `Q^f`. Then `Λ = M^∨∨`, duals over `D`, is finite free over `D` of rank
`b = rank_L Q^f`. It embeds in `Q^f`, extending `M ⊆ Q^f`, and this embedding exhibits
`Q^f` as `Λ[1/h]`.
Deviation: stated for an arbitrary finite `D`-module `H`; the paper applies it to
`H = Hⁱ(C)`, whose `D`-module structure is not yet available upstream. -/
theorem canonical_lattice (H : Type) [AddCommGroup H] [Module D H] [Module.Finite D H]
    (Q : Type) [AddCommGroup Q] [Module L Q] [Module D Q] [IsScalarTower D L Q]
    (ι : H →ₗ[D] Q) (_ : IsLocalizedModule (Submonoid.powers (PowerSeries.X : D)) ι) :
    let Qf := Q ⧸ Submodule.torsion L Q
    let π : Q →ₗ[D] Qf := (Submodule.mkQ (Submodule.torsion L Q)).restrictScalars D
    let M := LinearMap.range (π ∘ₗ ι)
    Module.Free D (Module.Dual D (Module.Dual D M)) ∧
      Module.Finite D (Module.Dual D (Module.Dual D M)) ∧
      Module.finrank D (Module.Dual D (Module.Dual D M)) = Module.finrank L Qf ∧
      ∃ j : Module.Dual D (Module.Dual D M) →ₗ[D] Qf,
        IsLocalizedModule (Submonoid.powers (PowerSeries.X : D)) j ∧
        ∀ m : M, j (Module.Dual.eval D M m) = m := by
  intro Qf π M
  have hB : IsDomain B := away_isDomain (Int.natCast_ne_zero.mpr N.ne_zero)
  have hPID : IsPrincipalIdealRing B := away_isPrincipalIdealRing _
  have hu : IsUnit (algebraMap D L PowerSeries.X) :=
    IsLocalization.map_units L
      (⟨PowerSeries.X, Submonoid.mem_powers _⟩ : Submonoid.powers (PowerSeries.X : D))
  have hsm : ∀ (d : D) (q : Qf), d • q = algebraMap D L d • q :=
    fun d q => (algebraMap_smul L d q).symm
  have hbij : Function.Bijective fun q : Qf => (PowerSeries.X : D) • q := by
    obtain ⟨u, hu'⟩ := hu
    constructor
    · intro a b hab
      simp only [hsm, ← hu'] at hab
      have h := congrArg (fun z => ((u⁻¹ : Lˣ) : L) • z) hab
      simpa only [smul_smul, Units.inv_mul, one_smul] using h
    · intro y
      refine ⟨((u⁻¹ : Lˣ) : L) • y, ?_⟩
      simp only [hsm, ← hu', smul_smul, Units.mul_inv, one_smul]
  have hTF : Module.IsTorsionFree D Qf := by
    refine ⟨fun r hr => ?_⟩
    have hr0 : algebraMap D L r ≠ 0 := fun h =>
      hr.ne_zero (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
    intro a b hab
    simp only [hsm] at hab
    exact (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hr0)) hab
  have hinj : Function.Injective (Module.Dual.eval D M) :=
    ((isTorsionFree_of_isReflexive_and_dualEval_isTorsion_and_injective_iff
      (R := D) (M := M)).2.2 inferInstance).mpr inferInstance
  have hM : ∀ q : Qf, ∃ k : ℕ, (PowerSeries.X : D) ^ k • q ∈ M := by
    intro q
    obtain ⟨q', rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, s⟩, hx⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (PowerSeries.X : D)) ι q'
    obtain ⟨k, hk⟩ := s.2
    refine ⟨k, x, ?_⟩
    change π (ι x) = _
    rw [← hx, Submonoid.smul_def, ← hk, map_smul]
    rfl
  obtain ⟨hfree, hfin, j, hjloc, hj⟩ := lattice_abstract hbij M hinj hM
  refine ⟨hfree, hfin, ?_, j, hjloc, hj⟩
  have hp : Submonoid.powers (PowerSeries.X : D) ≤ nonZeroDivisors D :=
    powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero
  exact ((IsLocalization.finrank_eq L (Submonoid.powers (PowerSeries.X : D)) hp).trans
    (IsLocalizedModule.finrank_eq (Submonoid.powers (PowerSeries.X : D)) j hp)).symm

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 104. Non-vacuity witness for the hypotheses
of `canonical_lattice`: `L` is nontrivial, `D → L` is the localization at `h`,
and `L` has rank one. -/
theorem canonical_lattice_witness :
    Nontrivial L ∧
      IsLocalizedModule (Submonoid.powers (PowerSeries.X : D)) (Algebra.linearMap D L) ∧
      Module.finrank L L = 1 := by
  have hdom : IsDomain B := away_isDomain (Int.natCast_ne_zero.mpr N.ne_zero)
  exact ⟨inferInstance, inferInstance, Module.finrank_self L⟩

end Lattice

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. `z² + 1` does not split over `ℚ⸨h⸩`:
a square root of `-1` would have valuation zero, and its leading coefficient would
square to `-1` in `ℚ`. -/
theorem laurent_no_sqrt_neg_one : ¬ ∃ x : LaurentSeries ℚ, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  have h := leadingCoeff_sq_eq_neg_one hx
  nlinarith [sq_nonneg x.leadingCoeff]

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The degree-zero obstruction for
`B = ℤ[1/2]` and `Y = Spec(B[z]/(z² + 1))`: the algebra `Q_Y = L[z]/(z² + 1)` and the
algebra `V_Y = L × L` of the two complex points are not isomorphic as `L`-algebras,
although both are free `L`-modules of rank two. So no `L`-linear isomorphism
preserving unit and multiplication can descend the period comparisons. -/
theorem split_obstruction :
    ¬ Nonempty (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial (LaurentSeries (Localization.Away (2 : ℤ))))
        ≃ₐ[LaurentSeries (Localization.Away (2 : ℤ))]
        LaurentSeries (Localization.Away (2 : ℤ)) × LaurentSeries (Localization.Away (2 : ℤ))) ∧
      Module.finrank (LaurentSeries (Localization.Away (2 : ℤ)))
          (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial (LaurentSeries (Localization.Away (2 : ℤ))))) = 2 ∧
      Module.finrank (LaurentSeries (Localization.Away (2 : ℤ)))
          (LaurentSeries (Localization.Away (2 : ℤ)) × LaurentSeries (Localization.Away (2 : ℤ))) = 2 := by
  have hdom : IsDomain (Localization.Away (2 : ℤ)) := away_isDomain two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have hr := AdjoinRoot.eval₂_root
      (Polynomial.X ^ 2 + 1 : Polynomial (LaurentSeries (Localization.Away (2 : ℤ))))
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at hr
    have h := congrArg Prod.fst (congrArg e hr)
    simp only [map_add, map_pow, map_one, map_zero, Prod.fst_add, Prod.pow_fst, Prod.fst_one,
      Prod.fst_zero] at h
    exact away_no_sqrt_neg_one two_ne_zero _
      (leadingCoeff_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h))
  · have hm : (Polynomial.X ^ 2 + 1 :
        Polynomial (LaurentSeries (Localization.Away (2 : ℤ)))).Monic := by
      simpa only [map_one] using Polynomial.monic_X_pow_add_C
        (1 : LaurentSeries (Localization.Away (2 : ℤ))) two_ne_zero
    rw [(AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim]
    simpa only [map_one] using Polynomial.natDegree_X_pow_add_C (n := 2)
      (r := (1 : LaurentSeries (Localization.Away (2 : ℤ))))
  · rw [Module.finrank_prod, Module.finrank_self]

-- TODO(later): Theorem 9.2.2 (`Q_Y ≃ V_Y` over `L`, the period comparisons `β_{Y,p}`
-- and their naturality (9.2.1), the single-arrow and diagram assertions) and
-- Proposition 9.2.3(1), (3) and the affine-Grassmannian part of (2). They need a
-- `D`-module structure on `RΓ(Cris_q(Y), 𝒪)`, Betti cohomology of `Y(ℂ)`, and
-- étale/`AΩ` comparisons; see `.agent/REPORT.md`.

end Masullo.ADII.Scholze
