module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.Models

/-! Complete Lemma III.4.2.4.3 and Proposition III.4.2.4.4, p. 324. The finite quotient towers and their multiplication maps. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

/-! #### Lemma III.4.2.4.3: Powers of `h` on the finite quotients `A_r = E / G_r` -/

section FiniteQuotHelpers

/-- Antitonicity of `hFactorialFiltration` extracted from `hFactorialSystem`. -/
theorem hFactorial_anti {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    hFactorialFiltration M K hh r₂ ≤ hFactorialFiltration M K hh r₁ := by
  simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hle

private def finiteQuotRing {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Type :=
  adamsEnvelope M K ⧸ hFactorialFiltration M K hh (r + 1)

private instance instCommRingFiniteQuot {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : CommRing (finiteQuotRing M K hh r) :=
  inferInstanceAs (CommRing (adamsEnvelope M K ⧸ hFactorialFiltration M K hh (r + 1)))

private instance instAlgebraSFiniteQuot {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Algebra S (finiteQuotRing M K hh r) :=
  inferInstanceAs (Algebra S (adamsEnvelope M K ⧸ hFactorialFiltration M K hh (r + 1)))

private def finiteQuotTrans {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    finiteQuotRing M K hh (r + 1) →ₗ[S] finiteQuotRing M K hh r :=
  (Ideal.Quotient.liftₐ (hFactorialFiltration M K hh (r + 2))
    (Ideal.Quotient.mkₐ S (hFactorialFiltration M K hh (r + 1)))
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (hFactorial_anti M K hh (Nat.le_succ (r + 1)) hx))).toLinearMap

private def finiteQuotHmSub {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r k : ℕ) :
    Submodule S (finiteQuotRing M K hh r) :=
  LinearMap.range (Algebra.lsmul S S (finiteQuotRing M K hh r) (PowerSeries.X ^ k : S))

private def finiteQuotHmTrans {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    finiteQuotHmSub M K hh (r + 1) m →ₗ[S] finiteQuotHmSub M K hh r m :=
  (finiteQuotTrans M K hh r).restrict fun _ hx ↦ by
    rcases hx with ⟨y, rfl⟩
    exact ⟨finiteQuotTrans M K hh r y, (map_smul (finiteQuotTrans M K hh r) _ _).symm⟩

private def finiteQuotMulHm {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    finiteQuotRing M K hh r →ₗ[S] finiteQuotHmSub M K hh r m :=
  (Algebra.lsmul S S (finiteQuotRing M K hh r) (PowerSeries.X ^ m : S)).rangeRestrict

private def finiteQuotModH {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Type :=
  finiteQuotRing M K hh r ⧸ finiteQuotHmSub M K hh r 1

private instance instAddCommGroupFiniteQuotModH {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : AddCommGroup (finiteQuotModH M K hh r) :=
  inferInstanceAs (AddCommGroup (finiteQuotRing M K hh r ⧸ finiteQuotHmSub M K hh r 1))

private instance instModuleSFiniteQuotModH {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Module S (finiteQuotModH M K hh r) :=
  inferInstanceAs (Module S (finiteQuotRing M K hh r ⧸ finiteQuotHmSub M K hh r 1))

private def finiteQuotHmGraded {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) : Type :=
  finiteQuotHmSub M K hh r m ⧸
    (finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype

private instance instAddCommGroupFiniteQuotHmGraded {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    AddCommGroup (finiteQuotHmGraded M K hh r m) :=
  inferInstanceAs (AddCommGroup (finiteQuotHmSub M K hh r m ⧸
    (finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype))

private instance instModuleSFiniteQuotHmGraded {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    Module S (finiteQuotHmGraded M K hh r m) :=
  inferInstanceAs (Module S (finiteQuotHmSub M K hh r m ⧸
    (finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype))

private def finiteQuotModHTrans {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    finiteQuotModH M K hh (r + 1) →ₗ[S] finiteQuotModH M K hh r :=
  Submodule.mapQ (finiteQuotHmSub M K hh (r + 1) 1) (finiteQuotHmSub M K hh r 1)
    (finiteQuotTrans M K hh r) fun _ hx ↦ by
      rcases hx with ⟨y, rfl⟩
      exact ⟨finiteQuotTrans M K hh r y, (map_smul (finiteQuotTrans M K hh r) _ _).symm⟩

private def finiteQuotHmGradedTrans {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    finiteQuotHmGraded M K hh (r + 1) m →ₗ[S] finiteQuotHmGraded M K hh r m :=
  Submodule.mapQ
    ((finiteQuotHmSub M K hh (r + 1) (m + 1)).comap (finiteQuotHmSub M K hh (r + 1) m).subtype)
    ((finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype)
    (finiteQuotHmTrans M K hh r m) fun x hx ↦ by
      rcases hx with ⟨y, hy⟩
      have hy' : (PowerSeries.X ^ (m + 1) : S) • y = x.val := hy
      exact ⟨finiteQuotTrans M K hh r y, by
        change (PowerSeries.X ^ (m + 1) : S) • finiteQuotTrans M K hh r y =
          finiteQuotTrans M K hh r x.val
        rw [← map_smul, hy']⟩

private def finiteQuotModHMulHm {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r m : ℕ) :
    finiteQuotModH M K hh r →ₗ[S] finiteQuotHmGraded M K hh r m :=
  Submodule.mapQ (finiteQuotHmSub M K hh r 1)
    ((finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype)
    (finiteQuotMulHm M K hh r m) fun _ hx ↦ by
      rcases hx with ⟨y, rfl⟩
      exact ⟨y, by
        change (PowerSeries.X ^ (m + 1) : S) • y =
          (PowerSeries.X ^ m : S) • ((PowerSeries.X ^ 1 : S) • y)
        rw [smul_smul, pow_one, pow_succ]⟩

private theorem finiteQuot_mulHm_comm {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (ModuleCat.ofHom (finiteQuotTrans M K hh r) :
        ModuleCat.of S (finiteQuotRing M K hh (r + 1)) ⟶ ModuleCat.of S (finiteQuotRing M K hh r)) ≫
      ModuleCat.ofHom (finiteQuotMulHm M K hh r m) =
    ModuleCat.ofHom (finiteQuotMulHm M K hh (r + 1) m) ≫
      ModuleCat.ofHom (finiteQuotHmTrans M K hh r m) := by
  ext x
  exact (map_smul (finiteQuotTrans M K hh r) (PowerSeries.X ^ m : S) x).symm

private theorem finiteQuot_modHMulHm_comm {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (ModuleCat.ofHom (finiteQuotModHTrans M K hh r) :
        ModuleCat.of S (finiteQuotModH M K hh (r + 1)) ⟶ ModuleCat.of S (finiteQuotModH M K hh r)) ≫
      ModuleCat.ofHom (finiteQuotModHMulHm M K hh r m) =
    ModuleCat.ofHom (finiteQuotModHMulHm M K hh (r + 1) m) ≫
      ModuleCat.ofHom (finiteQuotHmGradedTrans M K hh r m) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    let p := (finiteQuotHmSub M K hh r (m + 1)).comap (finiteQuotHmSub M K hh r m).subtype
    change Submodule.Quotient.mk (p := p) ⟨(PowerSeries.X ^ m : S) • finiteQuotTrans M K hh r a, _⟩ =
      Submodule.Quotient.mk (p := p) ⟨finiteQuotTrans M K hh r ((PowerSeries.X ^ m : S) • a), _⟩
    congr 1
    exact Subtype.ext (map_smul (finiteQuotTrans M K hh r) (PowerSeries.X ^ m : S) a).symm

/-- Milnor derived inverse limit `R lim_r A_r` (`r ≥ 1`). -/
def finiteQuotTowerComplex {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CochainComplex (ModuleCat.{0} S) ℤ :=
  milnorTowerComplex (fun r ↦ ModuleCat.of S (finiteQuotRing M K hh r))
    (fun r ↦ ModuleCat.ofHom (finiteQuotTrans M K hh r))

/-- Milnor derived inverse limit `R lim_r (h^m A_r)` (`r ≥ 1`). -/
def finiteQuotHmTowerComplex {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) : CochainComplex (ModuleCat.{0} S) ℤ :=
  milnorTowerComplex (fun r ↦ ModuleCat.of S (finiteQuotHmSub M K hh r m))
    (fun r ↦ ModuleCat.ofHom (finiteQuotHmTrans M K hh r m))

/-- Paper: Complete Proposition III.4.2.4.4, (III.4.2.4.11), p. 324. Multiplication-by-`h^m`
morphism `R lim_r A_r ⟶ R lim_r (h^m A_r)`. -/
def finiteQuotMulHmTowerMap {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) :
    finiteQuotTowerComplex M K hh ⟶ finiteQuotHmTowerComplex M K hh m :=
  milnorTowerMap (fun r ↦ ModuleCat.ofHom (finiteQuotMulHm M K hh r m))
    (finiteQuot_mulHm_comm M K hh m)

/-- Milnor derived inverse limit `R lim_r (A_r / h A_r)` (`r ≥ 1`). -/
def finiteQuotModHTowerComplex {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CochainComplex (ModuleCat.{0} S) ℤ :=
  milnorTowerComplex (fun r ↦ ModuleCat.of S (finiteQuotModH M K hh r))
    (fun r ↦ ModuleCat.ofHom (finiteQuotModHTrans M K hh r))

/-- Milnor derived inverse limit `R lim_r (h^m A_r / h^{m+1} A_r)` (`r ≥ 1`). -/
def finiteQuotHmGradedTowerComplex {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) : CochainComplex (ModuleCat.{0} S) ℤ :=
  milnorTowerComplex (fun r ↦ ModuleCat.of S (finiteQuotHmGraded M K hh r m))
    (fun r ↦ ModuleCat.ofHom (finiteQuotHmGradedTrans M K hh r m))

/-- Paper: Complete Proposition III.4.2.4.4, (III.4.2.4.11), p. 324. Multiplication-by-`h^m`
morphism `R lim_r (A_r / h A_r) ⟶ R lim_r (h^m A_r / h^{m+1} A_r)`. -/
def finiteQuotModHMulHmTowerMap {ι : Type} (K : Ideal (MvPolynomial ι S))
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) :
    finiteQuotModHTowerComplex M K hh ⟶ finiteQuotHmGradedTowerComplex M K hh m :=
  milnorTowerMap (fun r ↦ ModuleCat.ofHom (finiteQuotModHMulHm M K hh r m))
    (finiteQuot_modHMulHm_comm M K hh m)

end FiniteQuotHelpers

section FactorialDivisibility

private theorem finiteQuot_factorialSeries_dvd {i j : ℕ} (hij : i ≤ j) :
    factorialSeries M i ∣ factorialSeries M j := by
  classical
  have support_le (n : ℕ) :
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
        ∏ k ∈ Finset.Icc 1 n, M.divisionFactor v k ^ (n / v.asIdeal.absNorm ^ k)) ⊆
        {v | v.asIdeal.absNorm ≤ n} := by
    intro v hv
    change v.asIdeal.absNorm ≤ n
    by_contra! h
    apply hv
    apply Finset.prod_eq_one
    intro k hk
    rw [Nat.div_eq_of_lt (h.trans_le (le_self_pow₀ (by omega)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1))), pow_zero]
  let primes : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ j}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le j
  rw [factorialSeries, factorialSeries,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := primes.toFinset)
      (fun v hv ↦ primes.mem_toFinset.mpr (Nat.le_trans (support_le i hv) hij)),
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := primes.toFinset)
      (fun v hv ↦ primes.mem_toFinset.mpr (support_le j hv))]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ ↦ ?_
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦
    pow_dvd_pow _ (Nat.div_le_div_right hij)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hij))

end FactorialDivisibility

/-- Paper: Complete Lemma III.4.2.4.3 (first assertion), (III.4.2.4.8), p. 324. For a finite
polynomial presentation `P ↠ R` of a smooth `B`-algebra `R`, `A_r = E / G_r`, `m ≥ 1`, and
`r ≥ 1`, the transition map `A_{r+m} → A_r` kills the `h^m`-torsion `A_{r+m}[h^m]`. -/
theorem finiteQuot_hTorsion_transition_zero {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let E := adamsEnvelope M K
    let G := hFactorialFiltration M K hh
    let trans : E ⧸ G (r + m) →+* E ⧸ G r :=
      Ideal.quotientMap (G r) (RingHom.id E) (fun _ hx ↦
        hFactorial_anti M K hh (Nat.le_add_right r m) hx)
    ∀ x : E ⧸ G (r + m), (PowerSeries.X ^ m : S) • x = 0 → trans x = 0 := by
  dsimp only
  let K := RingHom.ker (presentationMap H u)
  let hh := presentationMap_ker_mem_h (H := H) u
  let E := adamsEnvelope M K
  let G := hFactorialFiltration M K hh
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : (algebraMap S E PowerSeries.X) ^ m * a ∈ G (r + m) := by
    have hpow : (algebraMap S E PowerSeries.X) ^ m * a = (PowerSeries.X ^ m : S) • a := by
      rw [Algebra.smul_def, map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((congrArg (Ideal.Quotient.mk (G (r + m))) hpow).trans
        ((map_smul (Ideal.Quotient.mkₐ S (G (r + m))) (PowerSeries.X ^ m : S) a).trans hx))
  have hcolon := (hFactorialFiltration_colon_and_torsion M hR u hu m (r + m) hm
    (hr.trans (Nat.le_add_right r m))).1 a
  have ha := hcolon.mp hmem
  rw [Nat.add_sub_cancel] at ha
  have hspan : Ideal.span {algebraMap S E (factorialSeries M (r + m))} ≤
      Ideal.span {algebraMap S E (factorialSeries M r)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (finiteQuot_factorialSeries_dvd M (Nat.le_add_right r m))
  exact (Ideal.quotientMap_mk (J := G (r + m)) (I := G r) (f := RingHom.id E)).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mul_mono hspan le_rfl) ha))

section ScalarCancellation

private theorem map_eq_smul_of_kills_torsion {B U V : Type*} [CommRing B]
    [AddCommGroup U] [Module B U] [AddCommGroup V] [Module B V]
    (f : U →ₗ[B] V) (t : B) (m : ℕ) (h : ∀ a, t ^ m • a = 0 → f a = 0)
    {x y : U} (hxy : t ^ m • x = t ^ (m + 1) • y) : f x = t • f y := by
  have ht : t ^ m • (x - t • y) = 0 := by
    rw [smul_sub, smul_smul, ← pow_succ, hxy, sub_self]
  simpa only [map_sub, map_smul, sub_eq_zero] using h (x - t • y) ht

end ScalarCancellation

/-- Paper: Complete Lemma III.4.2.4.3 (second assertion), (III.4.2.4.9), p. 324. For `m ≥ 1` and
`r ≥ 1`, the kernel of the surjection `A_{r+m} / h A_{r+m} → h^m A_{r+m} / h^{m+1} A_{r+m}`
(`x̄ ↦ h^m x̄`) maps to zero under the transition `A_{r+m} / h A_{r+m} → A_r / h A_r`. -/
theorem finiteQuot_hMul_ker_transition_zero {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let E := adamsEnvelope M K
    let G := hFactorialFiltration M K hh
    let A (n : ℕ) := E ⧸ G n
    let trans : A (r + m) →+* A r :=
      Ideal.quotientMap (G r) (RingHom.id E) (fun _ hx ↦
        hFactorial_anti M K hh (Nat.le_add_right r m) hx)
    ∀ x : A (r + m),
      (∃ y : A (r + m), (PowerSeries.X ^ m : S) • x = (PowerSeries.X ^ (m + 1) : S) • y) →
      ∃ z : A r, trans x = (PowerSeries.X : S) • z := by
  dsimp only
  intro x ⟨y, hy⟩
  let K := RingHom.ker (presentationMap H u)
  let hh := presentationMap_ker_mem_h (H := H) u
  let f := Ideal.Quotient.factorₐ S (hFactorial_anti M K hh (Nat.le_add_right r m))
  exact ⟨f y, map_eq_smul_of_kills_torsion f.toLinearMap PowerSeries.X m
    (finiteQuot_hTorsion_transition_zero M hR u hu m r hm hr) hy⟩

section MilnorCone

open CochainComplex CategoryTheory.Category

variable {Λ : Type} [CommRing Λ] {P : CochainComplex (ModuleCat.{0} Λ) ℤ}

-- A square differing from the identity by a factor through the differential
-- differs on cones by a factor through the contractible cone of the identity.
private theorem coneMap_eq_id (d a g : P ⟶ P) (h : d ≫ a = a ≫ d)
    (hl : d ≫ g = 𝟙 P - a) (hr : g ≫ d = 𝟙 P - a) :
    DerivedCategory.Q.map (mappingCone.map d d a a h) = 𝟙 _ := by
  let i := mappingCone.map d (𝟙 P) d (𝟙 P) rfl
  let p := mappingCone.map (𝟙 P) d g (g ≫ d) (id_comp _)
  have e : 𝟙 _ - mappingCone.map d d a a h = i ≫ p := by
    dsimp only [i, p]
    rw [← mappingCone.map_comp]
    ext n : 1
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map, hl, hr,
      Preadditive.sub_comp, Preadditive.comp_sub]
  have hz := DerivedCategory.Q_map_eq_of_homotopy _ (mappingCone.homotopyToZeroOfId P)
  rw [Functor.map_zero] at hz
  apply Eq.symm
  rw [← sub_eq_zero, ← DerivedCategory.Q.map_id, ← Functor.map_sub, e,
    ← Category.id_comp p, Functor.map_comp, Functor.map_comp, hz, zero_comp, comp_zero]

end MilnorCone

section MilnorLinear

open CochainComplex

variable {Λ U V : Type} [CommRing Λ] [AddCommGroup U] [Module Λ U]
  [AddCommGroup V] [Module Λ V]
  (D : ModuleCat.{0} Λ ⥤ CochainComplex (ModuleCat.{0} Λ) ℤ) [D.Additive]

private theorem coneMap_shiftPow (T : Module.End Λ U) (m : ℕ)
    (a : D.obj (ModuleCat.of Λ U) ⟶ D.obj (ModuleCat.of Λ U))
    (ha : a = D.map (ModuleCat.ofHom (T ^ m)))
    (h : D.map (ModuleCat.ofHom (1 - T)) ≫ a = a ≫ D.map (ModuleCat.ofHom (1 - T))) :
    DerivedCategory.Q.map (mappingCone.map _ _ a a h) = 𝟙 _ := by
  subst a
  apply coneMap_eq_id _ _ (D.map (ModuleCat.ofHom (∑ i ∈ Finset.range m, T ^ i))) h
  · rw [← D.map_comp, ← D.map_id, ← D.map_sub]
    exact congrArg (fun f : Module.End Λ U ↦ D.map (ModuleCat.ofHom f)) (geom_sum_mul_neg T m)
  · rw [← D.map_comp, ← D.map_id, ← D.map_sub]
    exact congrArg (fun f : Module.End Λ U ↦ D.map (ModuleCat.ofHom f)) (mul_neg_geom_sum T m)

-- The kernel hypothesis lets T^m descend along the surjection, providing the
-- inverse on cones. Both composites are respective m-th powers of the shifts.
private theorem coneMap_isIso_of_ker (T : Module.End Λ U) (W : Module.End Λ V)
    (f : U →ₗ[Λ] V) (hf : Function.Surjective f) (hc : Function.Semiconj f T W)
    (m : ℕ) (hk : f.ker ≤ LinearMap.ker (T ^ m))
    (h : D.map (ModuleCat.ofHom (1 - T)) ≫ D.map (ModuleCat.ofHom f) =
      D.map (ModuleCat.ofHom f) ≫ D.map (ModuleCat.ofHom (1 - W))) :
    IsIso (DerivedCategory.Q.map ((mappingCone.map _ _ _ _ h)⟦(-1 : ℤ)⟧')) := by
  let g := LinearMap.liftOfSurjective hf ⟨T ^ m, hk⟩
  have hg (x : U) : g (f x) = (T ^ m) x := LinearMap.equivOfSurjective_apply hf hk
  have hg' : Function.Semiconj g W T := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [← hc x, hg, hg, pow_apply_eq_iterate, pow_apply_eq_iterate]
    exact (Function.Commute.refl T).iterate_left m x
  have h' : D.map (ModuleCat.ofHom (1 - W)) ≫ D.map (ModuleCat.ofHom g) =
      D.map (ModuleCat.ofHom g) ≫ D.map (ModuleCat.ofHom (1 - T)) := by
    rw [← D.map_comp, ← D.map_comp]
    apply congrArg D.map
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun y ↦ (map_sub g y (W y)).trans (congrArg (g y - ·) (hg' y))
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_shift_iff,
    ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨⟨DerivedCategory.Q.map (mappingCone.map _ _ _ _ h'), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← mappingCone.map_comp]
    apply coneMap_shiftPow D T m
    rw [← D.map_comp, ← ModuleCat.ofHom_comp]
    exact congrArg (fun a : Module.End Λ U ↦ D.map (ModuleCat.ofHom a)) (LinearMap.ext hg)
  · rw [← Functor.map_comp, ← mappingCone.map_comp]
    apply coneMap_shiftPow D W m
    rw [← D.map_comp, ← ModuleCat.ofHom_comp]
    refine congrArg (fun a : Module.End Λ V ↦ D.map (ModuleCat.ofHom a)) (LinearMap.ext ?_)
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [LinearMap.comp_apply, hg, pow_apply_eq_iterate, pow_apply_eq_iterate]
    exact hc.iterate_right m x

end MilnorLinear

section MilnorTower

variable {Λ : Type} [CommRing Λ] {X Y : ℕ → ModuleCat.{0} Λ}
    {stepX : ∀ r : ℕ, X (r + 1) ⟶ X r} {stepY : ∀ r : ℕ, Y (r + 1) ⟶ Y r}

private def towerShift (step : ∀ r : ℕ, X (r + 1) ⟶ X r) : Module.End Λ (∀ r, X r) :=
  LinearMap.pi fun r ↦ (step r).hom.comp (LinearMap.proj (r + 1))

private theorem towerShift_pow_mk {A : Type} (q : ∀ r, A → X r)
    (hq : ∀ r a, (stepX r).hom (q (r + 1) a) = q r a)
    (m r : ℕ) (x : ∀ r, X r) (a : A) (hx : x (r + m) = q (r + m) a) :
    (towerShift stepX ^ m) x r = q r a := by
  induction m generalizing x with
  | zero => rw [pow_zero]; exact hx
  | succ n ih =>
    rw [pow_apply_eq_iterate, Function.iterate_succ_apply, ← pow_apply_eq_iterate]
    apply ih
    exact (congrArg (stepX (r + n)).hom hx).trans (hq _ a)

private theorem towerMap_isIso_of_ker (φ : ∀ r : ℕ, X r ⟶ Y r)
    (hφ : ∀ r : ℕ, stepX r ≫ φ r = φ (r + 1) ≫ stepY r)
    (m : ℕ) (hs : ∀ r, Function.Surjective (φ r).hom)
    (hk : ∀ x : ∀ r, X r, (∀ r, (φ r).hom (x r) = 0) →
      ∀ r, (towerShift stepX ^ m) x r = 0) :
    IsIso (DerivedCategory.Q.map (milnorTowerMap φ hφ)) := by
  let f := LinearMap.piMap fun r ↦ (φ r).hom
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun r ↦ hs r (y r)
    exact ⟨x, funext hx⟩
  have hc : Function.Semiconj f (towerShift stepX) (towerShift stepY) := by
    intro x
    exact funext fun r ↦ congrArg (fun g ↦ ModuleCat.Hom.hom g (x (r + 1))) (hφ r)
  have hker : f.ker ≤ LinearMap.ker (towerShift stepX ^ m) := by
    intro x hx
    exact funext (hk x (fun r ↦ congrFun (LinearMap.mem_ker.mp hx) r))
  obtain ⟨h, e⟩ := quasiIso_milnorTowerMap_iff φ hφ
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, e, ← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact coneMap_isIso_of_ker
    (CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙ ComplexShape.embeddingUpNat.extendFunctor _)
    _ _ f hf hc m hker h

private theorem towerMap_isIso_of_lifts {A : Type} (φ : ∀ r : ℕ, X r ⟶ Y r)
    (hφ : ∀ r : ℕ, stepX r ≫ φ r = φ (r + 1) ≫ stepY r)
    (m : ℕ) (q : ∀ r, A → X r) (hq : ∀ r, Function.Surjective (q r))
    (ht : ∀ r a, (stepX r).hom (q (r + 1) a) = q r a)
    (hs : ∀ r, Function.Surjective (φ r).hom)
    (hk : ∀ r a, (φ (r + m)).hom (q (r + m) a) = 0 → q r a = 0) :
    IsIso (DerivedCategory.Q.map (milnorTowerMap φ hφ)) := by
  apply towerMap_isIso_of_ker φ hφ m hs
  intro x hx r
  obtain ⟨a, ha⟩ := hq (r + m) (x (r + m))
  rw [towerShift_pow_mk q ht m r x a ha.symm]
  apply hk r a
  rw [ha]
  exact hx _

end MilnorTower

section FiniteQuotComparison

variable {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]

private theorem finiteQuot_mk_torsion (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (m r : ℕ) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let G := hFactorialFiltration M K hh
    ∀ a, (PowerSeries.X ^ m : S) • Ideal.Quotient.mk (G (r + m + 1)) a = 0 →
      Ideal.Quotient.mk (G (r + 1)) a = 0 := by
  intro K hh G a
  rw [Nat.add_right_comm r m 1]
  by_cases hm : 1 ≤ m
  · exact finiteQuot_hTorsion_transition_zero M hR u hu m (r + 1) hm (Nat.succ_pos _)
      (Ideal.Quotient.mk (G (r + 1 + m)) a)
  · have : m = 0 := by omega
    subst m
    intro hx
    have h1 (x : finiteQuotRing M K hh r) : (PowerSeries.X ^ 0 : S) • x = x := by
      rw [pow_zero, one_smul]
    exact (h1 (Ideal.Quotient.mk (G (r + 1)) a)).symm.trans hx

private theorem finiteQuot_mk_graded (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (m r : ℕ) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let G := hFactorialFiltration M K hh
    ∀ a, (∃ y : adamsEnvelope M K ⧸ G (r + m + 1),
        (PowerSeries.X ^ m : S) • Ideal.Quotient.mk (G (r + m + 1)) a =
          (PowerSeries.X ^ (m + 1) : S) • y) →
      ∃ z : adamsEnvelope M K ⧸ G (r + 1),
        Ideal.Quotient.mk (G (r + 1)) a = (PowerSeries.X : S) • z := by
  intro K hh G a
  rw [Nat.add_right_comm r m 1]
  by_cases hm : 1 ≤ m
  · exact finiteQuot_hMul_ker_transition_zero M hR u hu m (r + 1) hm (Nat.succ_pos _)
      (Ideal.Quotient.mk (G (r + 1 + m)) a)
  · have : m = 0 := by omega
    subst m
    rintro ⟨z, hz⟩
    have h1 (x : finiteQuotRing M K hh r) : (PowerSeries.X ^ 0 : S) • x = x := by
      rw [pow_zero, one_smul]
    rw [pow_one] at hz
    exact ⟨z, (h1 (Ideal.Quotient.mk (G (r + 1)) a)).symm.trans hz⟩

end FiniteQuotComparison

/-- Paper: Complete Proposition III.4.2.4.4 (chart-level derived-limit equivalences),
(III.4.2.4.11), p. 324. On any finite polynomial presentation `P ↠ R` of a smooth `B`-algebra `R`
and any `m ≥ 0`, multiplication by `h^m` induces equivalences in `D(S)` on the Milnor derived
inverse limits `R lim_r A_r ≃ R lim_r (h^m A_r)` and
`R lim_r (A_r / h A_r) ≃ R lim_r (h^m A_r / h^{m+1} A_r)` (indexed by `r ≥ 1`). -/
theorem finiteQuot_derivedLimit_hPow_equiv {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m : ℕ) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    IsIso (DerivedCategory.Q.map (finiteQuotMulHmTowerMap M K hh m)) ∧
    IsIso (DerivedCategory.Q.map (finiteQuotModHMulHmTowerMap M K hh m)) := by
  intro K hh
  let G := hFactorialFiltration M K hh
  let q (r : ℕ) : adamsEnvelope M K → finiteQuotRing M K hh r :=
    Ideal.Quotient.mk (G (r + 1))
  let p (r : ℕ) := finiteQuotHmSub M K hh r 1
  let v (r : ℕ) := (finiteQuotHmSub M K hh r (m + 1)).comap
    (finiteQuotHmSub M K hh r m).subtype
  have hq (r : ℕ) : Function.Surjective (q r) := Ideal.Quotient.mk_surjective
  have hs (r : ℕ) : Function.Surjective (finiteQuotMulHm M K hh r m) :=
    LinearMap.surjective_rangeRestrict _
  constructor
  · refine towerMap_isIso_of_lifts _ (finiteQuot_mulHm_comm M K hh m) m q hq
      (fun _ _ ↦ rfl) hs ?_
    intro r a ha
    exact finiteQuot_mk_torsion M hR u hu m r a (congrArg Subtype.val ha)
  · refine towerMap_isIso_of_lifts _ (finiteQuot_modHMulHm_comm M K hh m) m
      (fun r a ↦ (p r).mkQ (q r a)) (fun r ↦ (p r).mkQ_surjective.comp (hq r))
      (fun _ _ ↦ rfl) ?_ ?_
    · intro r b
      obtain ⟨x, rfl⟩ := (v r).mkQ_surjective b
      obtain ⟨y, rfl⟩ := hs r x
      exact ⟨(p r).mkQ y, rfl⟩
    · intro r a ha
      have hx : finiteQuotMulHm M K hh (r + m) m (q (r + m) a) ∈ v (r + m) :=
        (Submodule.Quotient.mk_eq_zero (v (r + m))).mp ha
      obtain ⟨y, hy⟩ := hx
      obtain ⟨z, hz⟩ := finiteQuot_mk_graded M hR u hu m r a ⟨y, hy.symm⟩
      apply (Submodule.Quotient.mk_eq_zero (p r)).mpr
      refine ⟨z, ?_⟩
      have hp : (PowerSeries.X ^ 1 : S) • (z : finiteQuotRing M K hh r) =
          (PowerSeries.X : S) • z := by rw [pow_one]
      exact hp.trans hz.symm


end HFiltration

end Masullo.ADIII
