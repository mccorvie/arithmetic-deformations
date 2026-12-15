module

public import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Masullo.PartIII.Chapter1.Principalizers.Coherence_Imports

/-! Complete, Part III, Chapter 1.

ADIII v1, §2.1. Coherence, local norms, the second ordinary Hilbert class field
and the comparison with transfer on a finite extension. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {F H : Type*} [Field F] [NumberField F] [Field H] [baseNumberField : NumberField H] [Algebra F H]

/-- Paper: Complete §III.1.3.1. Each extended finite prime is principal in the ordinary
Hilbert field. The generator here is chosen for a single ideal. -/
theorem Ground.prime_principalizes (g : Ground F H) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ b : 𝓞 H, Ideal.span {b} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by sorry

section

private theorem generator_span_conj (p : PrimeGenerators F H) (v : HeightOneSpectrum (𝓞 F))
    (σ : Gal(H/F)) :
    Ideal.span {RingOfIntegers.mapAlgEquiv σ (p.pi v)} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  let f := (RingOfIntegers.mapAlgEquiv σ).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (p.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (p.generates v)

private theorem generator_ne_zero (p : PrimeGenerators F H) (v : HeightOneSpectrum (𝓞 F)) :
    p.pi v ≠ 0 := by
  intro hz
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot
    (by rw [← p.generates v, hz, Ideal.span_singleton_zero])

end

/-- Paper: Complete Definition III.1.3.1.1, p. 239. Arbitrarily chosen generators are nonzero and the
twisted products differ by a unique integral unit. This also specifies their quotient in H. -/
theorem PrimeGenerators.exists_commutationUnit (p : PrimeGenerators F H) (g : Ground F H)
    (v t : HeightOneSpectrum (𝓞 F)) :
    p.pi t * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal t)) (p.pi v) ≠ 0 ∧
    ∃! u : (𝓞 H)ˣ, (u : 𝓞 H) * (p.pi t * RingOfIntegers.mapAlgEquiv
      (g.sigma (primeIdeal t)) (p.pi v)) =
      p.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (p.pi t) := by
  have hd := mul_ne_zero (generator_ne_zero p t)
    (fun h ↦ generator_ne_zero p v ((RingOfIntegers.mapAlgEquiv
      (g.sigma (primeIdeal t))).injective (h.trans (map_zero _).symm)))
  refine ⟨hd, ?_⟩
  have ha := Ideal.span_singleton_eq_span_singleton.mp (show
      Ideal.span {p.pi t * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal t)) (p.pi v)} =
      Ideal.span {p.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (p.pi t)} by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      generator_span_conj p, generator_span_conj p, p.generates, p.generates, mul_comm])
  obtain ⟨u, hu⟩ := ha
  rw [mul_comm] at hu
  exact ⟨u, hu, fun w hw ↦ Units.ext (mul_right_cancel₀ hd (hw.trans hu.symm))⟩

/-- Paper: Complete Definition III.1.3.1.1, p. 239. The unit in (III.1.3.1.1), with the order v,t in the numerator. -/
def PrimeGenerators.commutationUnit (p : PrimeGenerators F H) (g : Ground F H)
    (v t : HeightOneSpectrum (𝓞 F)) : (𝓞 H)ˣ :=
  (p.exists_commutationUnit g v t).2.exists.choose

/-- Paper: Complete Definition III.1.3.1.1, p. 239. The unit represents the ratio in the fraction field. -/
theorem PrimeGenerators.commutationUnit_val (p : PrimeGenerators F H) (g : Ground F H)
    (v t : HeightOneSpectrum (𝓞 F)) :
    ((p.commutationUnit g v t : 𝓞 H) : H) =
      (p.pi v : H) * g.sigma (primeIdeal v) (p.pi t) /
        ((p.pi t : H) * g.sigma (primeIdeal t) (p.pi v)) := by
  have h := (p.exists_commutationUnit g v t).2.exists.choose_spec
  have hH := congrArg (algebraMap (𝓞 H) H) h
  have hd : (p.pi t : H) * g.sigma (primeIdeal t) (p.pi v) ≠ 0 :=
    fun hz ↦ (p.exists_commutationUnit g v t).1
      (RingOfIntegers.coe_injective (show
        ((p.pi t * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal t)) (p.pi v) : 𝓞 H) : H) =
          (↑(0 : 𝓞 H) : H) from hz))
  exact (eq_div_iff hd).mpr hH

/-- Paper: Complete Definition III.1.3.1.1, p. 239. All commutation units are one exactly when this
same family of generators satisfies the coherence condition of §1. -/
theorem PrimeGenerators.coherent_iff (p : PrimeGenerators F H) (g : Ground F H) :
    (∃ c : CoherentGenerators g, c.toPrimeGenerators = p) ↔
      ∀ v t, p.commutationUnit g v t = 1 := by
  constructor
  · rintro ⟨c, rfl⟩ v t
    have hu := (c.toPrimeGenerators.exists_commutationUnit g v t).2
    exact hu.unique hu.exists.choose_spec (by rw [Units.val_one, one_mul]; exact (c.commute v t).symm)
  · intro hu
    refine ⟨{ toPrimeGenerators := p, commute := fun v t ↦ ?_ }, rfl⟩
    have heq : (p.commutationUnit g v t : 𝓞 H) *
        (p.pi t * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal t)) (p.pi v)) =
        p.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (p.pi t) :=
      (p.exists_commutationUnit g v t).2.exists.choose_spec
    rw [hu v t, Units.val_one, one_mul] at heq
    exact heq.symm

section

private theorem principalizer_prime_for_norm {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) : idealPrincipalizer c (primeIdeal v) = c.pi v := by
  have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp))
  change c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 =
    idealPrincipalizer c (primeIdeal v) at h
  rw [map_one, mul_one] at h
  exact h.symm

private theorem principalizer_prime_pow {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    idealPrincipalizer c (primeIdeal v ^ n) =
      ∏ j ∈ Finset.range n, RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j) (c.pi v) := by
  induction n with
  | zero =>
    have h := congrArg Prod.fst (primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil]))
    simpa only [pow_zero, Finset.range_zero, Finset.prod_empty] using (show idealPrincipalizer c 1 = 1 from h.symm)
  | succ n ih =>
    rw [pow_succ, idealPrincipalizer_mul, ih, principalizer_prime_for_norm, Finset.prod_range_succ,
      show g.sigma (primeIdeal v ^ n) = g.sigma (primeIdeal v) ^ n from
        by simp only [Ground.sigma, map_pow]]

end

/-- Paper: Complete Lemma III.1.3.1.3 and Proposition III.1.3.1.2, pp. 239, 240. For each prime the Frobenius-cycle
product descends to the base integers and generates the indicated power there. -/
theorem normParameter_descends {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ ξ : 𝓞 F, algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      Ideal.span {ξ} = v.asIdeal ^ orderOf (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let I := primeIdeal v ^ orderOf (g.sigma (primeIdeal v))
  have hpow : g.sigma I = 1 := by
    simp only [I, Ground.sigma, map_pow, pow_orderOf_eq_one]
  have hparam : idealPrincipalizer c I = normParameter g v ⟨c.pi v, c.generates v⟩ :=
    principalizer_prime_pow c v _
  have hfix (σ : Gal(H/F)) : σ (idealPrincipalizer c I : H) = idealPrincipalizer c I := by
    obtain ⟨J, hJ⟩ := (g.artin.surjective.comp ClassGroup.mk0_surjective) σ
    change g.sigma J = σ at hJ
    have h := idealPrincipalizer_mul c I J
    rw [mul_comm I J, idealPrincipalizer_mul, hpow, hJ] at h
    have hone (x : 𝓞 H) : RingOfIntegers.mapAlgEquiv (1 : Gal(H/F)) x = x := by
      apply RingOfIntegers.coe_injective
      rfl
    rw [hone, mul_comm (idealPrincipalizer c I)] at h
    have h' := mul_left_cancel₀ (idealPrincipalizer_ne_zero c J) h
    exact congrArg (algebraMap (𝓞 H) H) h'
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  let ξ : 𝓞 F := ⟨x, (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := H)).mp
    (hx.symm ▸ (idealPrincipalizer c I).property)⟩
  have hξ : algebraMap (𝓞 F) (𝓞 H) ξ = idealPrincipalizer c I :=
    RingOfIntegers.coe_injective hx
  refine ⟨ξ, hξ.trans hparam, Ideal.map_injective_of_faithfullyFlat (B := 𝓞 H) ?_⟩
  rw [Ideal.map_span, Set.image_singleton, hξ, idealPrincipalizer_generates]
  rfl

section

open IsDedekindDomain.HeightOneSpectrum
open scoped Valued Pointwise
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "K" => v.adicCompletion F
local notation "E" => w.adicCompletion H

open UniformSpace in
private theorem completion_map_exists (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ f : K →+* E, Continuous f ∧ ∀ x : F,
      f (algebraMap F K x) = algebraMap H E (algebraMap F H x) := by
  let := hw
  let f := algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation H))
  have hf : Continuous f := (uniformContinuous_algebraMap_liesOver F H v w).continuous
  let ext := (adicCompletion.equiv H w).symm.toRingHom.comp
    ((Completion.mapRingHom f hf).comp (adicCompletion.equiv F v).toRingHom)
  refine ⟨ext, (adicCompletion.continuous_ofCompletion H w).comp
    (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion F v)), fun a ↦ ?_⟩
  apply adicCompletion.ext
  change ((adicCompletion.equiv H w).symm
    (Completion.mapRingHom f hf ((adicCompletion.equiv F v)
      (algebraMap F K a)))).toCompletion = _
  rw [← adicCompletion.equiv_apply, RingEquiv.apply_symm_apply,
    adicCompletion.equiv_apply, algebraMap_adicCompletion_toCompletion,
    algebraMap_adicCompletion_toCompletion]
  exact Completion.mapRingHom_coe hf _

variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [IsScalarTower F (v.adicCompletion F) (w.adicCompletion H)]
  [ContinuousSMul (v.adicCompletion F) (w.adicCompletion H)]

/-- The roots of a global splitting polynomial generate a closed subspace containing
the dense image of `H` in its completion. -/
private theorem local_galois [IsGalois F H] : IsGalois K E := by
  obtain ⟨p, hp, hsplit⟩ := IsGalois.is_separable_splitting_field F H
  suffices (p.map (algebraMap F K)).IsSplittingField K E from
    IsGalois.of_separable_splitting_field (p := p.map (algebraMap F K)) hp.map
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom hsplit.splits' (IsScalarTower.toAlgHom F H E)
  · rw [Polynomial.rootSet_map]
    let A := Algebra.adjoin K (p.rootSet E)
    have hrange : (IsScalarTower.toAlgHom F H E).range ≤ A.restrictScalars F := by
      rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range H p]
      exact Algebra.adjoin_le Algebra.subset_adjoin
    apply top_unique
    intro x _
    have hc : IsClosed (A : Set E) := A.toSubmodule.isClosed_of_finiteDimensional
    exact closure_minimal (show Set.range (algebraMap H E) ⊆ A from hrange) hc
      (w.denseRange_algebraMap H x)

private def completionRestriction [Normal F H] : Gal(E/K) →* Gal(H/F) :=
  (AlgEquiv.restrictNormalHom H).comp (AlgEquiv.restrictScalarsHom F)

private theorem completionRestriction_apply [Normal F H] (φ : Gal(E/K)) (x : H) :
    algebraMap H E (completionRestriction (v := v) φ x) = φ (algebraMap H E x) :=
  (φ.restrictScalars F).restrictNormal_commutes H x

private theorem completionRestriction_injective [Normal F H] :
    Function.Injective (completionRestriction (v := v) (w := w)) := by
  intro φ ψ h
  apply AlgEquiv.ext
  apply congrFun
  apply (w.denseRange_algebraMap H).equalizer
    φ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  funext x
  exact (completionRestriction_apply φ x).symm.trans
    ((congrArg (fun σ : Gal(H/F) ↦ algebraMap H E (σ x)) h).trans
      (completionRestriction_apply ψ x))

/-- An integral element lies in `w` precisely when its powers tend to zero in the completion. -/
private theorem completionRestriction_mem [Normal F H] (φ : Gal(E/K)) :
    completionRestriction (v := v) φ ∈ MulAction.stabilizer (Gal(H/F)) w.asIdeal := by
  let r := completionRestriction (v := v) (w := w)
  have maps (ψ : Gal(E/K)) (x : 𝓞 H) (hx : x ∈ w.asIdeal) : r ψ • x ∈ w.asIdeal := by
    rw [← FinitePlace.norm_lt_one_iff_mem H] at hx ⊢
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hx ⊢
    have hc : Continuous ψ := ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have ht := (hc.tendsto 0).comp hx
    change Filter.Tendsto (fun n : ℕ ↦ (algebraMap H E (r ψ x)) ^ n) _ _
    rw [completionRestriction_apply]
    simpa only [Function.comp_def, map_zero, map_pow, FinitePlace.embedding_apply,
      algebraMap_adicCompletion, Algebra.algebraMap_self, RingHom.id_apply,
      RingOfIntegers.coe_eq_algebraMap, Function.comp_apply] using ht
  change r φ • w.asIdeal = w.asIdeal
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  exact ⟨fun hx ↦ by simpa only [map_inv, smul_inv_smul] using maps φ _ hx,
    maps φ⁻¹ x⟩

/-- Every restriction stabilizes `w`, and the continuous lift of Frobenius supplies a generator. -/
private theorem completionRestriction_range {g : Ground F H} [Normal F H]
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (completionRestriction (v := v) (w := w)).range = Subgroup.zpowers (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let := g.unramified w
  have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal v)) w.asIdeal := g.arithmetic v w hw
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rw [Ideal.zpowers_eq_stabilizer_of_isArithFrobAt w.asIdeal hf]
    rintro _ ⟨φ, rfl⟩
    exact completionRestriction_mem φ
  · obtain ⟨s⟩ := localGround_nonempty g hw
    have hfix (a : K) : s.tau (algebraMap K E a) = algebraMap K E a := by
      have hc := continuous_algebraMap K E
      apply congrFun ((v.denseRange_algebraMap F).equalizer (s.tau_continuous.comp hc) hc ?_) a
      funext x
      simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply F K E,
        IsScalarTower.algebraMap_apply F H E, s.tau_extends, AlgEquiv.commutes]
    let φ : Gal(E/K) := { s.tau with
      map_smul' a b := by
        change s.tau (a • b) = a • s.tau b
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hfix] }
    refine ⟨φ, AlgEquiv.ext fun x ↦ (algebraMap H E).injective ?_⟩
    exact (completionRestriction_apply φ x).trans (s.tau_extends x)

private theorem completion_norm_product {g : Ground F H} (hw : w.asIdeal.LiesOver v.asIdeal)
    (x : H) :
    algebraMap K E (Algebra.norm K (algebraMap H E x)) =
      ∏ j ∈ Finset.range (orderOf (g.sigma (primeIdeal v))),
        algebraMap H E ((g.sigma (primeIdeal v) ^ j) x) := by
  classical
  let := g.abelian
  let : IsGalois K E := local_galois
  let σ := g.sigma (primeIdeal v)
  let r := completionRestriction (v := v) (w := w)
  have hinj : Function.Injective r := completionRestriction_injective
  let e := (finEquivZPowers (isOfFinOrder_of_finite σ)).trans
    ((MulEquiv.subgroupCongr (completionRestriction_range (g := g) hw).symm).toEquiv.trans
      (MonoidHom.ofInjective hinj).symm.toEquiv)
  rw [Algebra.norm_eq_prod_automorphisms, Finset.prod_range]
  refine (Fintype.prod_equiv e.symm _ _ fun φ ↦ ?_)
  have hr (j : Fin (orderOf σ)) : r (e j) = σ ^ (j : ℕ) :=
    MonoidHom.apply_ofInjective_symm hinj _
  change φ _ = algebraMap H E ((σ ^ (e.symm φ : ℕ)) x)
  rw [← hr, e.apply_symm_apply]
  exact (completionRestriction_apply φ x).symm

end

/-- Paper: Complete Lemma III.1.3.1.3, p. 240. At each w above v the continuous inclusion of the completed
fields extending F → H has finite degree and the local field norm is the descended product. -/
theorem normParameter_localNorm {g : Ground F H} (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    ∃ ι : v.adicCompletion F →+* w.adicCompletion H, Continuous ι ∧
      (∀ x : F, ι (algebraMap F _ x) = algebraMap H _ (algebraMap F H x)) ∧
      letI := ι.toAlgebra
      FiniteDimensional (v.adicCompletion F) (w.adicCompletion H) ∧
        Algebra.norm (v.adicCompletion F) (algebraMap H (w.adicCompletion H) (c.pi v)) =
          algebraMap F _ ξ := by
  obtain ⟨ι, hι, hext⟩ := completion_map_exists hw
  refine ⟨ι, hι, hext, ?_⟩
  let := ι.toAlgebra
  let : IsScalarTower F (v.adicCompletion F) (w.adicCompletion H) :=
    .of_algebraMap_eq fun x ↦ (hext x).symm
  let := continuousSMul_of_algebraMap (v.adicCompletion F) (w.adicCompletion H) hι
  refine ⟨inferInstance, (algebraMap (v.adicCompletion F) (w.adicCompletion H)).injective ?_⟩
  rw [completion_norm_product (g := g) hw, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply F H (w.adicCompletion H), ← map_prod]
  apply congrArg (algebraMap H (w.adicCompletion H))
  have h := congrArg (algebraMap (𝓞 H) H) hξ
  simp only [normParameter, map_prod] at h
  exact h.symm

/-- Paper: Complete Definition III.1.3.1.4, p. 240. Coordinates on a chosen product of cyclic groups.
The empty product is allowed. Each coordinate uses the residue of 1 as its generator. -/
structure CyclicFactors (G : Type*) [Group G] (r : ℕ) where
  order : Fin r → ℕ
  positive (i) : 0 < order i
  coord : G ≃* ((i : Fin r) → Multiplicative (ZMod (order i)))

/-- Paper: Complete Definition III.1.3.1.4, p. 240. The generator of coordinate i, lifted back along the
specified decomposition. -/
@[expose] def CyclicFactors.generator {G : Type*} [Group G] {r : ℕ} (q : CyclicFactors G r)
    (i : Fin r) : G :=
  q.coord.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (q.order i))))

/-- Paper: Complete Definition III.1.3.1.4, p. 240. The kernel of coordinate i is the product of the other
cyclic factors. Its fixed field in H is the intermediate field Kᵢ. -/
@[expose] def CyclicFactors.complement {G : Type*} [Group G] {r : ℕ} (q : CyclicFactors G r)
    (i : Fin r) : Subgroup G := ((Pi.evalMonoidHom _ i).comp q.coord.toMonoidHom).ker

/-- Paper: Complete Definition III.1.3.1.4, p. 240. There are cyclic coordinates with ideal representatives
for their generators under the ordinary arithmetic Artin isomorphism. -/
theorem exists_cyclicIdealRepresentatives (g : Ground F H) :
    ∃ (r : ℕ) (q : CyclicFactors (Gal(H/F)) r) (a : Fin r → (Ideal (𝓞 F))⁰),
      ∀ i, g.sigma (a i) = q.generator i := by
  classical
  let : CommGroup (Gal(H/F)) :=
    g.artin.symm.injective.commGroup g.artin.symm (map_one _) (map_mul _) (map_inv _) (map_div _)
      (map_pow _) (map_zpow _)
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Gal(H/F))
  let := hι
  let d := (Fintype.equivFin ι).symm
  let k : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (d i)))) :=
    { Equiv.piCongrLeft' _ d.symm with map_mul' := fun _ _ ↦ rfl }
  let q : CyclicFactors (Gal(H/F)) (Fintype.card ι) :=
    ⟨n ∘ d, fun i ↦ Nat.zero_lt_of_lt (hn (d i)), e.trans k⟩
  have hs : Function.Surjective g.sigma := g.artin.surjective.comp ClassGroup.mk0_surjective
  exact ⟨_, q, fun i ↦ (hs (q.generator i)).choose, fun i ↦ (hs (q.generator i)).choose_spec⟩

section

open Filter
open scoped Topology

variable (K : Type*) [Field K] [NumberField K]

/-- Group the defining Dirichlet series by the absolute norms of the nonzero ideals. -/
private theorem ideal_zeta_sum {s : ℝ} (hs : 1 < s) (hz : dedekindZeta K s ≠ 0) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ (I.val.absNorm : ℝ) ^ (-s)) (dedekindZeta K s).re := by
  classical
  let c (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hc : LSeriesSummable c s := by
    by_contra h
    exact hz (LSeries.eq_zero_of_not_LSeriesSummable c s h)
  let a (I : Ideal (𝓞 K)) := (I.absNorm : ℝ) ^ (-s)
  have hfinite (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
  have hsn : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
  have ha (n : ℕ) : (∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, a I.val) =
      (LSeries.term c s n).re := by
    let := Fintype.ofFinite {I : Ideal (𝓞 K) // I.absNorm = n}
    rw [tsum_fintype]
    simp only [a, (fun I : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ I.property),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, LSeries.term_of_ne_zero' hsn]
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    change _ = (↑(Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) /
      ((n : ℝ) : ℂ) ^ (s : ℂ)).re
    rw [← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
  have ht := Complex.hasSum_re hc.hasSum
  have hsum : Summable a := by
    refine (summable_partition (s := fun n ↦ {I : Ideal (𝓞 K) | I.absNorm = n})
      (fun I ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun I ↦ ⟨_, rfl, fun _ h ↦ h.symm⟩)).mpr
      ⟨fun _ ↦ .of_finite, ?_⟩
    change Summable (fun n ↦ ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, a I.val)
    simpa only [ha] using ht.summable
  have hval := hsum.hasSum.tsum_fiberwise (fun I : Ideal (𝓞 K) ↦ I.absNorm)
  change HasSum (fun n ↦ ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, a I.val) _ at hval
  simp only [ha] at hval
  have heq : ∑' I, a I = (dedekindZeta K s).re := hval.unique ht
  rw [← heq]
  apply (hasSum_subtype_iff_of_support_subset (f := a) (s := (Ideal (𝓞 K))⁰) ?_).mpr hsum.hasSum
  exact fun I h ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr fun hI ↦ h (by
      simp only [a, hI, map_zero, Nat.cast_zero, Real.zero_rpow (by linarith : -s ≠ 0)])

private theorem re_residue_limit {u : ℝ → ℂ} {r : ℝ}
    (h : Tendsto (fun s : ℝ ↦ (s - 1 : ℂ) * u s) (𝓝[>] 1) (𝓝 (r : ℂ))) :
    Tendsto (fun s : ℝ ↦ (s - 1) * (u s).re) (𝓝[>] 1) (𝓝 r) := by
  simpa only [Function.comp_def, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.mul_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul] using
    (Complex.continuous_re.tendsto _).comp h

private theorem zeta_re_residue :
    Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) :=
  re_residue_limit (u := fun s ↦ dedekindZeta K s) (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)

private theorem eventually_dedekindZeta_ne_zero : ∀ᶠ s : ℝ in 𝓝[>] 1, dedekindZeta K s ≠ 0 := by
  filter_upwards [(zeta_re_residue K).eventually_ne (dedekindZeta_residue_ne_zero K)] with s hs hz
  exact hs (by rw [hz, Complex.zero_re, mul_zero])

/-- A norm-preserving injection of pairs of ideals would give
`ζ_K(s)² ≤ ζ_E(s)` for real `s` just above one, contradicting the simple poles. -/
private theorem no_ideal_pair_embedding {E : Type*} [Field E] [NumberField E]
    (f : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↪ (Ideal (𝓞 E))⁰)
    (hf : ∀ i, (f i).val.absNorm = i.1.val.absNorm * i.2.val.absNorm) : False := by
  have hle : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ((s - 1) * (dedekindZeta K s).re) ^ 2 ≤ (s - 1) * ((s - 1) * (dedekindZeta E s).re) := by
    filter_upwards [eventually_dedekindZeta_ne_zero K, eventually_dedekindZeta_ne_zero E,
      self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hK hE hs
    have hs' : 1 < s := hs
    have a := ideal_zeta_sum K hs' hK
    have b := ideal_zeta_sum E hs' hE
    have p := a.mul a (a.summable.mul_of_nonneg a.summable
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := p.summable.tsum_le_tsum_of_inj f f.injective
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun i ↦ le_of_eq (by rw [hf, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)])) b.summable
    rw [p.tsum_eq, b.tsum_eq] at h
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.mpr h)]
  have ht : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.sub continuous_const).continuousAt (s := Set.Ioi (1 : ℝ))
      (a := (1 : ℝ)) : Tendsto (fun s : ℝ ↦ s - 1) _ (𝓝 (1 - 1)))
  have h := le_of_tendsto_of_tendsto ((zeta_re_residue K).pow 2)
    (ht.mul (zeta_re_residue E)) hle
  nlinarith [dedekindZeta_residue_pos K, sq_pos_of_pos (dedekindZeta_residue_pos K)]

open UniqueFactorizationMonoid
local notation:max "Primes " L:arg => HeightOneSpectrum (𝓞 L)

private def primeFactorizationEquiv : Multiset (Primes K) ≃ (Ideal (𝓞 K))⁰ where
  toFun m := (m.map primeIdeal).prod
  invFun I := (normalizedFactors I.val).attach.map fun q ↦
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor q.val q.property)
  left_inv m := by
    apply Multiset.map_injective (fun _ _ ↦ HeightOneSpectrum.asIdeal_inj)
    simp only [primeIdeal, Multiset.map_map, Function.comp_def, HeightOneSpectrum.ofPrime_asIdeal,
      Multiset.attach_map_val, Submonoid.coe_multiset_prod]
    apply normalizedFactors_prod_of_prime
    intro q hq
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hq
    exact w.prime
  right_inv I := by
    apply Subtype.ext
    simp only [primeIdeal, Submonoid.coe_multiset_prod, Multiset.map_map, Function.comp_def,
      HeightOneSpectrum.ofPrime_asIdeal, Multiset.attach_map_val]
    exact associated_iff_eq.mp (prod_normalizedFactors (mem_nonZeroDivisors_iff_ne_zero.mp I.property))

private theorem primeFactorizationEquiv_norm (m : Multiset (Primes K)) :
    ((primeFactorizationEquiv K m).val).absNorm = (m.map fun w ↦ w.asIdeal.absNorm).prod := by
  simp only [primeFactorizationEquiv, primeIdeal, Equiv.coe_fn_mk, Submonoid.coe_multiset_prod, Multiset.map_map,
    Function.comp_def, map_multiset_prod]

private theorem no_prime_pair_embedding {E : Type*} [Field E] [NumberField E]
    (t : Primes K ⊕ Primes K ↪ Primes E)
    (ht₁ : ∀ v, (t (.inl v)).asIdeal.absNorm = v.asIdeal.absNorm)
    (ht₂ : ∀ v, (t (.inr v)).asIdeal.absNorm = v.asIdeal.absNorm) : False := by
  classical
  let u (i : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) :=
    ((primeFactorizationEquiv K).symm i.1).disjSum ((primeFactorizationEquiv K).symm i.2)
  have hn (m : Multiset (Primes K)) : m.filterMap (fun _ ↦ (none : Option (Primes K))) = 0 := by
    induction m using Multiset.induction with
    | empty => rfl
    | cons a m ih => rwa [Multiset.filterMap_cons_none _ _ rfl]
  have hu : Function.Injective u := by
    intro i j h
    apply Prod.ext <;> apply (primeFactorizationEquiv K).symm.injective
    · simpa [u, Multiset.disjSum, Multiset.filterMap_map, Function.comp_def, hn] using
        congrArg (Multiset.filterMap Sum.getLeft?) h
    · simpa [u, Multiset.disjSum, Multiset.filterMap_map, Function.comp_def, hn] using
        congrArg (Multiset.filterMap Sum.getRight?) h
  let f := (⟨u, hu⟩ : _ ↪ _).trans <|
    (⟨_, Multiset.map_injective t.injective⟩ : _ ↪ _).trans (primeFactorizationEquiv E).toEmbedding
  refine no_ideal_pair_embedding K f fun i ↦ ?_
  change ((primeFactorizationEquiv E ((u i).map t)).val).absNorm = _
  rw [primeFactorizationEquiv_norm, Multiset.map_map]
  dsimp only [u]
  rw [Multiset.map_disjSum, Multiset.prod_add]
  simp only [Function.comp_apply, ht₁, ht₂, ← primeFactorizationEquiv_norm, Equiv.apply_symm_apply]

open scoped Pointwise
/-- With trivial decomposition groups, a nonidentity automorphism would give two distinct
norm-preserving lifts of every prime. -/
private theorem eq_one_of_split {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (h : ∀ w : Primes E, MulAction.stabilizer (Gal(E/K)) w.asIdeal = ⊥) (σ : Gal(E/K)) :
    σ = 1 := by
  classical
  by_contra hσ
  have two (v : Primes K) :
      ∃ a b : Primes E, a.asIdeal.LiesOver v.asIdeal ∧ b.asIdeal.LiesOver v.asIdeal ∧ a ≠ b := by
    obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
    let a : Primes E := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    let b : Primes E := ⟨σ • P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
    refine ⟨a, b, hover, inferInstanceAs ((σ • P).LiesOver v.asIdeal), fun heq ↦ hσ ?_⟩
    have hs : σ ∈ MulAction.stabilizer (Gal(E/K)) a.asIdeal :=
      (congrArg HeightOneSpectrum.asIdeal heq).symm
    rwa [h a] at hs
  choose a b ha hb hab using two
  have under {v : Primes K} {w : Primes E} (hw : w.asIdeal.LiesOver v.asIdeal) :
      w.under (𝓞 K) = v := HeightOneSpectrum.ext_iff.mpr (Ideal.over_def w.asIdeal v.asIdeal).symm
  have norm {v : Primes K} {w : Primes E} (hw : w.asIdeal.LiesOver v.asIdeal) :
      w.asIdeal.absNorm = v.asIdeal.absNorm := by
    have hf := ((Ideal.stabilizer_eq_bot_iff_ramificationIdxIn_eq_one_and_inertiaDegIn_eq_one
      (Gal(E/K)) v.asIdeal w.asIdeal).mp (h w)).2
    rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (Gal(E/K))] at hf
    simpa only [hf, pow_one] using (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
  have eq_under {v u : Primes K} {x y : Primes E} (hx : x.asIdeal.LiesOver v.asIdeal)
      (hy : y.asIdeal.LiesOver u.asIdeal) (e : x = y) : v = u :=
    (under hx).symm.trans ((congrArg (HeightOneSpectrum.under (𝓞 K)) e).trans (under hy))
  let t : Primes K ⊕ Primes K ↪ Primes E := ⟨Sum.elim a b, by
    rintro (v | v) (u | u) heq
    · exact congrArg Sum.inl (eq_under (ha v) (ha u) heq)
    · obtain rfl := eq_under (ha v) (hb u) heq
      exact (hab v heq).elim
    · obtain rfl := eq_under (hb v) (ha u) heq
      exact (hab v heq.symm).elim
    · exact congrArg Sum.inr (eq_under (hb v) (hb u) heq)⟩
  exact no_prime_pair_embedding K t (fun v ↦ norm (ha v)) (fun v ↦ norm (hb v))

/-- The fixed field of a kernel containing all Frobenius elements splits at every finite prime. -/
private theorem eq_one_of_frobenius {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    {C : Type*} [Group C] (f : Gal(E/K) →* C)
    (hf : ∀ (w : Primes E) (σ : Gal(E/K)), IsArithFrobAt (𝓞 K) σ w.asIdeal → f σ = 1)
    (σ : Gal(E/K)) : f σ = 1 := by
  let L := IntermediateField.fixedField f.ker
  let r := AlgEquiv.restrictNormalHom (K₁ := E) (F := K) L
  have hker : r.ker = f.ker :=
    L.restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField f.ker)
  have hsplit (p : Primes L) : MulAction.stabilizer (Gal(L/K)) p.asIdeal = ⊥ := by
    obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) p.asIdeal
    let w : Primes E := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩
    have hstab := Ideal.stabilizer_le_of_forall_isArithFrobAt_mem (K := K) w.asIdeal w.ne_bot
      (H := f.ker) (hf w)
    let : IsGaloisGroup L.fixingSubgroup L E := IsGaloisGroup.intermediateField (Gal(E/K)) K E L
    let : IsGaloisGroup L.fixingSubgroup (𝓞 L) (𝓞 E) :=
      IsGaloisGroup.of_isFractionRing L.fixingSubgroup (𝓞 L) (𝓞 E) L E
    rw [← Ideal.map_stabilizer_of_surjective r L.fixingSubgroup p.asIdeal Q
      (AlgEquiv.restrictNormalHom_surjective E) L.restrictNormalHom_ker.ge
      algebraMap_restrictNormal_smul]
    exact (Subgroup.map_eq_bot_iff _).mpr (hstab.trans_eq hker.symm)
  have hs : σ ∈ r.ker := eq_one_of_split K hsplit (r σ)
  rwa [hker] at hs

private theorem hom_eq_of_frobenius {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    {C : Type*} [CommGroup C] (f f' : Gal(E/K) →* C)
    (hf : ∀ (w : Primes E) (σ : Gal(E/K)), IsArithFrobAt (𝓞 K) σ w.asIdeal → f σ = f' σ)
    (σ : Gal(E/K)) : f σ = f' σ := by
  have h := eq_one_of_frobenius K (f / f') (fun w τ ht ↦ div_eq_one.mpr (hf w τ ht)) σ
  exact div_eq_one.mp h

end

section

variable {H L M : Type*} [Field H] [NumberField H] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra H L] [Algebra H M] [Algebra L M] [IsScalarTower H L M]

private theorem restriction_artin_frob (h : Ground H L) [Normal H L]
    (w : HeightOneSpectrum (𝓞 M)) (σ : Gal(M/H)) (hσ : IsArithFrobAt (𝓞 H) σ w.asIdeal) :
    h.artin.symm (σ.restrictNormal L) = ClassGroup.mk0 (primeIdeal (w.under (𝓞 H))) := by
  let p := w.under (𝓞 L)
  have hp : p.asIdeal.LiesOver (w.under (𝓞 H)).asIdeal :=
    ⟨(Ideal.under_under w.asIdeal).symm⟩
  let : Algebra.IsUnramifiedAt (𝓞 H) (w.asIdeal.under (𝓞 L)) := h.unramified p
  apply h.artin.injective
  rw [MulEquiv.apply_symm_apply]
  exact isArithFrobAt_eq_of_isUnramifiedAt (hσ.restrictNormal (M := L))
    (h.arithmetic _ _ hp)

/-- On Frobenius elements conjugating upstairs transports the prime class downstairs.
The comparison on the whole group follows from the splitting criterion. -/
private theorem restriction_artin_conjugate (h : Ground H L) [Normal H L] [IsGalois H M]
    (a : H ≃+* H) (b : M ≃+* M) (hab : ∀ x : H, b (algebraMap H M x) = algebraMap H M (a x))
    (σ : Gal(M/H)) :
    h.artin.symm ((RingEquiv.algAutCongr a b hab σ).restrictNormal L) =
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv a) (h.artin.symm (σ.restrictNormal L)) := by
  let r := h.artin.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom (F := H) (K₁ := M) L)
  refine hom_eq_of_frobenius H (r.comp (RingEquiv.algAutCongr a b hab).toMonoidHom)
    ((ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv a)).toMonoidHom.comp r) ?_ σ
  intro w τ hτ
  let e := RingOfIntegers.mapRingEquiv b
  let w' : HeightOneSpectrum (𝓞 M) :=
    HeightOneSpectrum.equivOfRingEquiv e w
  have hτ' := RingEquiv.isArithFrobAt_algAutCongr a b hab hτ
  change h.artin.symm ((RingEquiv.algAutCongr a b hab τ).restrictNormal L) = _
  rw [restriction_artin_frob h w' _ hτ']
  change _ = ClassGroup.mulEquiv _ (h.artin.symm (τ.restrictNormal L))
  rw [restriction_artin_frob h w τ hτ, ClassGroup.mulEquiv_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact RingEquiv.under_comap_mapRingEquiv_symm a b hab w.asIdeal

/-- Inside a finite Galois overfield, conjugation preserves the kernel of the Artin map
on the ambient group, hence preserves the embedded field `L`. -/
private theorem ground_galois_of_ambient {F : Type*} [Field F] [NumberField F]
    [Algebra F H] [Algebra F L] [Algebra F M] [IsScalarTower F H M]
    [IsScalarTower F L M] [Normal F H] [IsGalois F M] (h : Ground H L) : IsGalois F L := by
  let := h.abelian
  let := IsGalois.tower_top_of_isGalois F H M
  let := IsGalois.tower_top_of_isGalois F L M
  let i := IsScalarTower.toAlgHom F L M
  have hnormal : Normal F i.fieldRange := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    rintro b _ ⟨_, ⟨x, rfl⟩, rfl⟩
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (E := M) _).mpr
    intro τ
    let σ := τ.restrictScalars H
    let a := (b.symm.restrictNormal H).toRingEquiv
    have hab (z : H) : b.symm.toRingEquiv (algebraMap H M z) = algebraMap H M (a z) :=
      (b.symm.restrictNormal_commutes H z).symm
    let ψ := RingEquiv.algAutCongr a b.symm.toRingEquiv hab σ
    have hσ : σ.restrictNormal L = 1 := by
      ext y
      exact (algebraMap L M).injective ((σ.restrictNormal_commutes L y).trans (τ.commutes y))
    have hψ : ψ.restrictNormal L = 1 := by
      apply h.artin.symm.injective
      rw [map_one, restriction_artin_conjugate h a b.symm.toRingEquiv hab, hσ, map_one, map_one]
    have hfix := (ψ.restrictNormal_commutes L x).symm
    rw [hψ, AlgEquiv.one_apply] at hfix
    apply b.symm.injective
    change b.symm (τ (b (algebraMap L M x))) = b.symm (b (algebraMap L M x))
    rw [b.symm_apply_apply]
    simpa only [ψ, RingEquiv.algAutCongr_apply, AlgEquiv.toRingEquiv_symm, AlgEquiv.symm_symm,
      AlgEquiv.coe_toRingEquiv, σ, AlgEquiv.restrictScalars_apply] using hfix
  let := hnormal
  let : Normal F L := Normal.of_algEquiv i.equivFieldRange.symm
  exact .mk

end

/-- Paper: Complete Lemma III.1.3.1.5, p. 240. The second ordinary Hilbert class field is Galois over F. -/
theorem secondHilbert_isGalois {L : Type*} [Field L] [NumberField L] [Algebra H L] [Algebra F L]
    [IsScalarTower F H L] (g : Ground F H) (h : Ground H L) : IsGalois F L := by
  let Ω := AlgebraicClosure L
  let : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  let M := IntermediateField.normalClosure F L Ω
  let : NumberField M := { to_finiteDimensional := Module.Finite.trans F M }
  let : Algebra H M := ((algebraMap L M).comp (algebraMap H L)).toAlgebra
  let : IsScalarTower H L M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F H M := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F L M, IsScalarTower.algebraMap_apply F H L]
    rfl
  let := g.abelian
  let : IsGalois F M := .mk
  exact ground_galois_of_ambient (M := M) h

/-- Paper: Complete Lemma III.1.3.1.5, p. 240. Restriction of scalars embeds the abelian upper Galois
group as the commutator subgroup of the full group. -/
theorem secondHilbert_commutator {L : Type*} [Field L] [NumberField L] [Algebra H L] [Algebra F L]
    [IsScalarTower F H L] (g : Ground F H) (h : Ground H L) :
    (AlgEquiv.restrictScalarsHom F : Gal(L/H) →* Gal(L/F)).range = commutator (Gal(L/F)) := by sorry

/-- Paper: Complete Lemmas III.1.3.1.5 and III.1.3.2.2, pp. 240, 247. Transfer along an injective homomorphism, transported
from its image and factored through the abelianization of the source of transfer. -/
@[expose] def transferAlong {P V : Type*} [Group P] [Finite P] [Group V]
    (inc : V →* P) (hinj : Function.Injective inc) : Group.Abelianization P →* Group.Abelianization V :=
  Group.Abelianization.lift (MonoidHom.transfer
    (Group.Abelianization.of.comp (MonoidHom.ofInjective hinj).symm.toMonoidHom))

/-- Paper: Complete Lemma III.1.3.1.5, p. 240. The two squares (III.1.3.1.6) commute in the same Artin
identifications. The middle map is specified at arithmetic Frobenius elements, the
bottom and top maps by the given ordinary Artin maps. Take K to be the fixed field
of the complement of a cyclic coordinate as in (2.1.4). -/
theorem classGroup_transferDiagram {L : Type*} [Field L] [NumberField L]
    [Algebra H L] [Algebra F L] [IsScalarTower F H L] (g : Ground F H) (h : Ground H L)
    (K : Type*) [Field K] [NumberField K] [Algebra F K] [Algebra K H] [Algebra K L]
    [IsScalarTower F K H] [IsScalarTower F K L] [IsScalarTower K H L] :
    ∃ (aF : ClassGroup (𝓞 F) ≃* Group.Abelianization (Gal(L/F)))
      (aK : ClassGroup (𝓞 K) ≃* Group.Abelianization (Gal(L/K))),
      (∀ (σ : Gal(L/F)) (τ : Gal(H/F)), (∀ x : H, σ (algebraMap H L x) = algebraMap H L (τ x)) →
        aF (g.artin.symm τ) = Group.Abelianization.of σ) ∧
      (∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)),
        w.asIdeal.LiesOver v.asIdeal →
        let frob := fun σ : Gal(L/K) ↦
          (RingOfIntegers.mapAlgEquiv (k := K) σ).toAlgHom.IsArithFrobAt w.asIdeal
        (∃ σ, frob σ) ∧ ∀ σ, frob σ → aK (ClassGroup.mk0 (primeIdeal v)) = Group.Abelianization.of σ) ∧
      (∀ x, aK (ClassGroup.extendedHom (𝓞 F) (𝓞 K) x) =
        transferAlong (AlgEquiv.restrictScalarsHom F) (AlgEquiv.restrictScalarsHom_injective F) (aF x)) ∧
      (∀ x, Group.Abelianization.of (h.artin (ClassGroup.extendedHom (𝓞 K) (𝓞 H) x)) =
        transferAlong (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K) (aK x)) :=
  by sorry

/-- Paper: Complete §III.1.3.1. A continuous parameter section into the discrete integers
takes u to a nilpotent element, which in the integers must be zero. -/
theorem discreteDiskParameter (H : Type*) [Field H] [NumberField H]
    (φ : PowerSeries (𝓞 H) →ₐ[𝓞 H] 𝓞 H)
    (hφ : @Continuous _ _ (Ideal.span {PowerSeries.X (R := 𝓞 H)}).adicTopology ⊥ φ) :
    φ PowerSeries.X = 0 ∧ ∀ f, φ f = f.constantCoeff := by
  let I : Ideal (PowerSeries (𝓞 H)) := Ideal.span {PowerSeries.X}
  let : TopologicalSpace (PowerSeries (𝓞 H)) := I.adicTopology
  let : TopologicalSpace (𝓞 H) := ⊥
  have : DiscreteTopology (𝓞 H) := ⟨rfl⟩
  have h₀ : ({0} : Set (𝓞 H)) ∈ nhds (φ 0) := by
    rw [map_zero]
    exact mem_nhds_discrete.mpr rfl
  have hpre : φ ⁻¹' ({0} : Set (𝓞 H)) ∈ nhds (0 : PowerSeries (𝓞 H)) :=
    hφ.continuousAt.preimage_mem_nhds h₀
  obtain ⟨n, _, hn⟩ := (I.hasBasis_nhds_zero_adic.mem_iff).mp hpre
  have hx : PowerSeries.X (R := 𝓞 H) ∈ I := Ideal.subset_span rfl
  have hp : φ (PowerSeries.X ^ n) = 0 := hn (Ideal.pow_mem_pow hx n)
  rw [map_pow] at hp
  have hX : φ PowerSeries.X = 0 := eq_zero_of_pow_eq_zero hp
  refine ⟨hX, fun f ↦ ?_⟩
  have hz : PowerSeries.X ∣ f - PowerSeries.C f.constantCoeff :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  obtain ⟨q, hq⟩ := hz
  have h := congrArg φ hq
  rw [map_sub, map_mul, hX, zero_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes] at h
  exact sub_eq_zero.mp h

section FactorSets

open scoped TensorProduct

variable {Γ M : Type*} [Group Γ] [Fintype Γ] [AddCommGroup M]

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. A normalized left factor set for the specified
action of the finite group on the additive layer. -/
structure NormFactorSet (ρ : Γ →* AddMonoid.End M) where
  c : Γ → Γ → M
  left_one (g) : c 1 g = 0
  right_one (g) : c g 1 = 0
  cocycle (g h k) : c g h + c (g*h) k = ρ g (c h k) + c g (h*k)

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. The translate on the component above g. -/
@[expose] def NormFactorSet.translate {ρ : Γ →* AddMonoid.End M} (c : NormFactorSet ρ) (g : Γ) : M :=
  ∑ r : Γ, c.c r g

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. The additive fixed subgroup Mᴳ, inside the original layer. -/
@[expose] def factorInvariants (ρ : Γ →* AddMonoid.End M) : AddSubgroup M :=
  ⨅ g : Γ, AddMonoidHom.eqLocus (ρ g) (AddMonoidHom.id M)

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. Each component translate is fixed by the action. -/
theorem NormFactorSet.translate_mem {ρ : Γ →* AddMonoid.End M} (c : NormFactorSet ρ) (g : Γ) :
    c.translate g ∈ factorInvariants ρ := by
  rw [factorInvariants, AddSubgroup.mem_iInf]
  intro s
  change ρ s (c.translate g) = c.translate g
  have h (r : Γ) : ρ s (c.c r g) = c.c s r + c.c (s * r) g - c.c s (r * g) :=
    eq_sub_of_add_eq (c.cocycle s r g).symm
  have hl := Equiv.sum_comp (Equiv.mulLeft s) (fun r ↦ c.c r g)
  have hr := Equiv.sum_comp (Equiv.mulRight g) (c.c s)
  change (∑ r : Γ, c.c (s * r) g) = ∑ r : Γ, c.c r g at hl
  change (∑ r : Γ, c.c s (r * g)) = ∑ r : Γ, c.c s r at hr
  simp only [NormFactorSet.translate, map_sum, h, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hl, hr, add_sub_cancel_left]

section

private theorem factorAction_mul (ρ : Γ →* AddMonoid.End M) (g h : Γ) (a : M) :
    ρ (g * h) a = ρ g (ρ h a) :=
  congrArg (fun f : AddMonoid.End M ↦ f a) (map_mul ρ g h)

private theorem factorSum_action (ρ : Γ →* AddMonoid.End M) (g : Γ) (a : M) :
    (∑ r : Γ, ρ r (ρ g a)) = ∑ r : Γ, ρ r a := by
  have he : (∑ r : Γ, ρ (r * g) a) = ∑ r : Γ, ρ r a :=
    Equiv.sum_comp (Equiv.mulRight g) (fun r ↦ ρ r a)
  simpa only [factorAction_mul] using he

private def factorNorm (ρ : Γ →* AddMonoid.End M) : M →+ factorInvariants ρ where
  toFun a := ⟨∑ r : Γ, ρ r a, by
    rw [factorInvariants, AddSubgroup.mem_iInf]
    intro s
    change ρ s (∑ r : Γ, ρ r a) = _
    rw [map_sum]
    have he : (∑ r : Γ, ρ (s * r) a) = ∑ r : Γ, ρ r a :=
      Equiv.sum_comp (Equiv.mulLeft s) (fun r ↦ ρ r a)
    simpa only [factorAction_mul, AddMonoidHom.id_apply] using he⟩
  map_zero' := Subtype.ext (by simp only [map_zero, Finset.sum_const_zero]; rfl)
  map_add' a b := Subtype.ext (by
    change (∑ r : Γ, ρ r (a + b)) = (∑ r : Γ, ρ r a) + ∑ r : Γ, ρ r b
    simp only [map_add, Finset.sum_add_distrib])

private theorem translate_mul_add_norm {ρ : Γ →* AddMonoid.End M} (c : NormFactorSet ρ)
    (g h : Γ) :
    (factorNorm ρ (c.c g h) : M) + c.translate (g * h) = c.translate g + c.translate h := by
  have hr : (∑ r : Γ, c.c (r * g) h) = ∑ r : Γ, c.c r h :=
    Equiv.sum_comp (Equiv.mulRight g) (fun r ↦ c.c r h)
  simpa only [factorNorm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, NormFactorSet.translate,
    Finset.sum_add_distrib, hr] using
    (Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) ↦ (c.cocycle r g h).symm))

@[instance_reducible] private def factorGroup {ρ : Γ →* AddMonoid.End M} (c : NormFactorSet ρ) : Group (M × Γ) := by
  letI : One (M × Γ) := ⟨(0, 1)⟩
  letI : Mul (M × Γ) := ⟨fun x y ↦ (x.1 + ρ x.2 y.1 + c.c x.2 y.2, x.2 * y.2)⟩
  letI : Inv (M × Γ) := ⟨fun x ↦ (-(ρ x.2⁻¹ x.1 + c.c x.2⁻¹ x.2), x.2⁻¹)⟩
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · rintro ⟨a, g⟩ ⟨b, h⟩ ⟨d, k⟩
    apply Prod.ext
    · change a + ρ g b + c.c g h + ρ (g * h) d + c.c (g * h) k =
        a + ρ g (b + ρ h d + c.c h k) + c.c g (h * k)
      rw [factorAction_mul, map_add, map_add]
      calc
        _ = a + ρ g b + ρ g (ρ h d) + (c.c g h + c.c (g * h) k) := by abel
        _ = _ := by rw [c.cocycle]; abel
    · exact mul_assoc g h k
  · rintro ⟨a, g⟩
    exact Prod.ext (by change 0 + ρ 1 a + c.c 1 g = a
                       rw [map_one, AddMonoid.End.one_apply, c.left_one, zero_add, add_zero])
      (one_mul g)
  · rintro ⟨a, g⟩
    apply Prod.ext
    · change -(ρ g⁻¹ a + c.c g⁻¹ g) + ρ g⁻¹ a + c.c g⁻¹ g = 0
      rw [add_assoc, neg_add_cancel]
    · exact inv_mul_cancel g

end

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. The group law on the labelled product and its
continuous transfer homomorphism, with the original product topology. -/
theorem NormFactorSet.continuousTransfer [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace M] [IsTopologicalAddGroup M] (ρ : Γ →* AddMonoid.End M)
    (hρ : ∀ g, Continuous (ρ g)) (c : NormFactorSet ρ) :
    ∃ grp : Group (M × Γ), letI := grp
      IsTopologicalGroup (M × Γ) ∧
      (∀ (a b : M) (g h : Γ), (a,g) * (b,h) = (a + ρ g b + c.c g h, g*h)) ∧
      ∃ t : M × Γ →* Multiplicative (factorInvariants ρ), Continuous t ∧
        ∀ a g, (Multiplicative.toAdd (t (a,g))).val =
          (∑ r : Γ, ρ r a) + c.translate g := by
  let := factorGroup c
  refine ⟨factorGroup c, ?_, fun _ _ _ _ ↦ rfl, ?_⟩
  · have heval : Continuous (fun z : M × Γ ↦ ρ z.2 z.1) :=
      continuous_prod_of_discrete_right.mpr hρ
    have hc : Continuous (fun z : Γ × Γ ↦ c.c z.1 z.2) := continuous_of_discreteTopology
    have hm : Continuous (fun z : Γ × Γ ↦ z.1 * z.2) := continuous_of_discreteTopology
    have hi : Continuous (fun g : Γ ↦ g⁻¹) := continuous_of_discreteTopology
    have hd : Continuous (fun g : Γ ↦ c.c g⁻¹ g) := continuous_of_discreteTopology
    refine { continuous_mul := ?_, continuous_inv := ?_ }
    · apply Continuous.prodMk
      · exact (continuous_fst.fst.add (heval.comp
          (continuous_snd.fst.prodMk continuous_fst.snd))).add
          (hc.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      · exact hm.comp (continuous_fst.snd.prodMk continuous_snd.snd)
    · exact ((heval.comp (continuous_fst.prodMk (hi.comp continuous_snd))).add
        (hd.comp continuous_snd)).neg.prodMk (hi.comp continuous_snd)
  · let T (z : M × Γ) : factorInvariants ρ :=
      factorNorm ρ z.1 + ⟨c.translate z.2, c.translate_mem z.2⟩
    let t : M × Γ →* Multiplicative (factorInvariants ρ) :=
      { toFun := fun z ↦ Multiplicative.ofAdd (T z)
        map_one' := by
          apply Subtype.ext
          change (factorNorm ρ 0 : M) + c.translate 1 = 0
          simp only [map_zero, AddSubgroup.coe_zero, NormFactorSet.translate,
            c.right_one, Finset.sum_const_zero, add_zero]
        map_mul' := by
          rintro ⟨a, g⟩ ⟨b, h⟩
          apply Subtype.ext
          change (factorNorm ρ (a + ρ g b + c.c g h) : M) + c.translate (g * h) =
            ((factorNorm ρ a : M) + c.translate g) + ((factorNorm ρ b : M) + c.translate h)
          simp only [map_add, AddSubgroup.coe_add]
          have ha : (factorNorm ρ (ρ g b) : M) = factorNorm ρ b := factorSum_action ρ g b
          rw [ha, add_assoc, translate_mul_add_norm]
          abel }
    refine ⟨t, ?_, fun _ _ ↦ rfl⟩
    change Continuous T
    apply Continuous.subtype_mk
    have ht : Continuous (c.translate : Γ → M) := continuous_of_discreteTopology
    change Continuous (fun z : M × Γ ↦ (∑ r : Γ, ρ r z.1) + c.translate z.2)
    exact (continuous_finsetSum _ fun r _ ↦ (hρ r).comp continuous_fst).add
      (ht.comp continuous_snd)

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. Reduction of the translates gives a homomorphism
from the abelianization to Mᴳ/NM. It is onto exactly when the component images cover Mᴳ. -/
theorem NormFactorSet.normQuotient (ρ : Γ →* AddMonoid.End M) (c : NormFactorSet ρ) :
    ∃ N : M →+ factorInvariants ρ, (∀ x, (N x : M) = ∑ r : Γ, ρ r x) ∧
      ∃ t : Group.Abelianization Γ →* Multiplicative (factorInvariants ρ ⧸ N.range),
        (∀ g, Multiplicative.toAdd (t (Group.Abelianization.of g)) =
          (QuotientAddGroup.mk' N.range ⟨c.translate g, c.translate_mem g⟩)) ∧
        (Function.Surjective t ↔
          ∀ y : factorInvariants ρ, ∃ (g : Γ) (x : M), (y : M) = (N x : M) + c.translate g) := by
  let N := factorNorm ρ
  let q := QuotientAddGroup.mk' N.range
  let u (g : Γ) : factorInvariants ρ := ⟨c.translate g, c.translate_mem g⟩
  have hkill (x : M) : q (N x) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  let s : Γ →* Multiplicative (factorInvariants ρ ⧸ N.range) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (q (u g))
      map_one' := by
        have h : u 1 = 0 := Subtype.ext (by
          change c.translate 1 = 0
          simp only [NormFactorSet.translate, c.right_one, Finset.sum_const_zero])
        change q (u 1) = 0
        rw [h, map_zero]
      map_mul' := fun g h ↦ by
        have hadd : N (c.c g h) + u (g * h) = u g + u h :=
          Subtype.ext (translate_mul_add_norm c g h)
        have hh := congrArg q hadd
        change q (u (g * h)) = q (u g) + q (u h)
        simpa only [map_add, hkill, zero_add] using hh }
  let t := Group.Abelianization.lift s
  have ht (g : Γ) : Multiplicative.toAdd (t (Group.Abelianization.of g)) = q (u g) :=
    congrArg Multiplicative.toAdd (Group.Abelianization.lift_apply_of s g)
  refine ⟨N, fun _ ↦ rfl, t, ht, ?_⟩
  constructor
  · intro hs y
    obtain ⟨z, hz⟩ := hs (Multiplicative.ofAdd (q y))
    obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of Γ z
    have hqy : q y = q (u g) := (congrArg Multiplicative.toAdd hz).symm.trans (ht g)
    obtain ⟨x, hx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hqy
    exact ⟨g, x, congrArg Subtype.val (sub_eq_iff_eq_add.mp hx.symm)⟩
  · intro hs z
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective N.range (Multiplicative.toAdd z)
    obtain ⟨g, x, hx⟩ := hs y
    have hxy : y = N x + u g := Subtype.ext hx
    refine ⟨Group.Abelianization.of g, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [ht, ← hy, hxy, map_add, hkill, zero_add]

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. A coboundary changes the translate by N b(g),
so the residue in the norm quotient depends only on the class. -/
theorem NormFactorSet.changeByCoboundary (ρ : Γ →* AddMonoid.End M) (c c' : NormFactorSet ρ)
    (b : Γ → M) (hb : ∀ g h, c'.c g h = c.c g h + b g + ρ g (b h) - b (g*h)) (g : Γ) :
    c'.translate g = c.translate g + ∑ r : Γ, ρ r (b g) := by
  have hr : (∑ r : Γ, b (r * g)) = ∑ r : Γ, b r :=
    Equiv.sum_comp (Equiv.mulRight g) b
  simp only [NormFactorSet.translate, hb, Finset.sum_sub_distrib, Finset.sum_add_distrib, hr]
  abel

/-- Paper: Complete Proposition III.1.3.1.6, p. 241. For the trivial C₂-action on ℤ the carry cocycle
gives t₁ = 0 and t at the nonidentity element equal to 1. The two norm cosets are distinct. -/
theorem factorSetCarryWitness :
    let g := Multiplicative.ofAdd (1 : ZMod 2)
    ∃ c : NormFactorSet (1 : Multiplicative (ZMod 2) →* AddMonoid.End ℤ),
      c.translate 1 = 0 ∧ c.translate g = 1 ∧ ¬ (2 : ℤ) ∣ c.translate g := by
  let G := Multiplicative (ZMod 2)
  let γ : G := Multiplicative.ofAdd (1 : ZMod 2)
  let carry (g h : G) : ℤ := if g = γ ∧ h = γ then 1 else 0
  have hc : ∀ g h k : G, carry g h + carry (g * h) k = carry h k + carry g (h * k) := by
    decide
  let c : NormFactorSet (1 : G →* AddMonoid.End ℤ) :=
    { c := carry
      left_one := by decide
      right_one := by decide
      cocycle := hc }
  have h1 : c.translate 1 = 0 := by
    simp only [NormFactorSet.translate, c.right_one, Finset.sum_const_zero]
  have hg : c.translate γ = 1 := by
    rw [NormFactorSet.translate, Finset.sum_eq_single γ]
    · change carry γ γ = 1
      simp only [carry, true_and, ite_true]
    · intro r _ hr
      change carry r γ = 0
      simp only [carry, hr, false_and, ite_false]
    · exact fun h ↦ (h (Finset.mem_univ γ)).elim
  exact ⟨c, h1, hg, hg ▸ (by decide : ¬ (2 : ℤ) ∣ 1)⟩

/-- Paper: Complete §III.1.3.1. Pushing the factor set along an equivariant homomorphism
preserves surjectivity of transfer if the map on fixed groups is onto. -/
theorem NormFactorSet.pushforward_onto {D : Type*} [AddCommGroup D]
    (ρ : Γ →* AddMonoid.End M) (τ : Γ →* AddMonoid.End D)
    (c : NormFactorSet ρ) (c' : NormFactorSet τ) (f : M →+ D)
    (heq : ∀ g a, f (ρ g a) = τ g (f a)) (hc : ∀ g h, c'.c g h = f (c.c g h))
    (hf : ∀ y ∈ factorInvariants τ, ∃ x ∈ factorInvariants ρ, f x = y)
    (ht : ∀ y ∈ factorInvariants ρ, ∃ (g : Γ) (a : M), y = (∑ r : Γ, ρ r a) + c.translate g) :
    ∀ y ∈ factorInvariants τ, ∃ (g : Γ) (a : D), y = (∑ r : Γ, τ r a) + c'.translate g := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hf y hy
  obtain ⟨g, a, ha⟩ := ht x hx
  refine ⟨g, f a, ?_⟩
  have h := congrArg f ha
  simpa only [map_add, map_sum, heq, NormFactorSet.translate, hc] using h

section

private theorem gaussian_trace_re (z : GaussianInt) : Algebra.trace ℤ GaussianInt z = 2 * z.re := by
  let e : GaussianInt ≃+ (Fin 2 → ℤ) :=
    { toFun := fun x ↦ ![x.re, x.im]
      invFun := fun x ↦ ⟨x 0, x 1⟩
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by funext i; fin_cases i <;> rfl }
  let b := Module.Basis.ofEquivFun e.toIntLinearEquiv
  have h₀ : b 0 = 1 := by
    change Module.Basis.ofEquivFun e.toIntLinearEquiv 0 = _
    rw [Module.Basis.coe_ofEquivFun]
    apply e.injective
    change e (e.symm (Pi.single 0 1)) = e 1
    rw [e.apply_symm_apply]
    decide
  have h₁ : b 1 = Zsqrtd.sqrtd := by
    change Module.Basis.ofEquivFun e.toIntLinearEquiv 1 = _
    rw [Module.Basis.coe_ofEquivFun]
    apply e.injective
    change e (e.symm (Pi.single 1 1)) = e Zsqrtd.sqrtd
    rw [e.apply_symm_apply]
    decide
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h₀, h₁, mul_one]
  change z.re + (z * Zsqrtd.sqrtd).im = _
  rw [Zsqrtd.im_mul, Zsqrtd.im_sqrtd, Zsqrtd.re_sqrtd, mul_one, mul_zero, add_zero, two_mul]

end

/-- Paper: Complete Example III.1.3.1.7, p. 242. On the square-zero ideal J = (ℤ/2)², the Gaussian
trace tensored with J vanishes. Two translates cannot cover the four base points. -/
theorem gaussianSquareZeroNorm :
    let J := ZMod 2 × ZMod 2
    let N := (TensorProduct.lid ℤ J).toLinearMap.comp ((Algebra.trace ℤ GaussianInt).rTensor J)
    (∀ z : GaussianInt, Algebra.trace ℤ GaussianInt z = 2 * z.re) ∧ N = 0 ∧
      Fintype.card J = 4 ∧ ∀ t : Fin 2 → J,
        ¬ Function.Surjective (fun z : Fin 2 × (GaussianInt ⊗[ℤ] J) ↦ t z.1 + N z.2) := by
  dsimp only
  let J := ZMod 2 × ZMod 2
  have hN : (TensorProduct.lid ℤ J).toLinearMap.comp
      ((Algebra.trace ℤ GaussianInt).rTensor J) = 0 := by
    apply TensorProduct.ext'
    intro z j
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, LinearMap.zero_apply, gaussian_trace_re, mul_smul]
    have h2 (x : J) : (2 : ℤ) • x = 0 := by
      have h : (2 : ZMod 2) = 0 := by decide
      apply Prod.ext
      · change (2 : ℤ) • x.1 = (0 : ZMod 2)
        rw [zsmul_eq_mul, Int.cast_ofNat, h, zero_mul]
      · change (2 : ℤ) • x.2 = (0 : ZMod 2)
        rw [zsmul_eq_mul, Int.cast_ofNat, h, zero_mul]
    exact h2 _
  have hJ : Fintype.card J = 4 := by
    rw [Fintype.card_prod, ZMod.card]
  refine ⟨gaussian_trace_re, hN, hJ, fun t hs ↦ ?_⟩
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨⟨i, z⟩, hz⟩ := hs y
    change t i + ((TensorProduct.lid ℤ J).toLinearMap.comp
      ((Algebra.trace ℤ GaussianInt).rTensor J)) z = y at hz
    exact ⟨i, by simpa only [hN, LinearMap.zero_apply, add_zero] using hz⟩
  have h := Fintype.card_le_of_surjective t ht
  rw [Fintype.card_fin, hJ] at h
  omega

section

private theorem gaussian_unit_norm (u : GaussianIntˣ) : (u : GaussianInt).norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit

private theorem gaussian_unit_cases (i : GaussianIntˣ)
    (hi : (i : GaussianInt) = Zsqrtd.sqrtd) (u : GaussianIntˣ) :
    u = 1 ∨ u = -1 ∨ u = i ∨ u = -i := by
  have hs := gaussian_unit_norm u
  rw [Zsqrtd.norm_def] at hs
  let a := (u : GaussianInt).re
  let b := (u : GaussianInt).im
  have h : a ^ 2 + b ^ 2 = 1 := by change a * a - (-1 : ℤ) * b * b = 1 at hs; nlinarith
  have ha : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg b]) (by decide)
  have hb : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg a]) (by decide)
  have har : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hbr : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases har with har | har | har <;> rcases hbr with hbr | hbr | hbr <;>
    norm_num [har, hbr] at h
  · exact Or.inr (Or.inl (Units.ext (Zsqrtd.ext har hbr)))
  · exact Or.inr (Or.inr (Or.inr (Units.ext (by rw [Units.val_neg, hi]; exact Zsqrtd.ext har hbr))))
  · exact Or.inr (Or.inr (Or.inl (Units.ext (by rw [hi]; exact Zsqrtd.ext har hbr))))
  · exact Or.inl (Units.ext (Zsqrtd.ext har hbr))

end

/-- Paper: Complete Example III.1.3.1.7, p. 242. Gaussian units all have norm one. Cocycles are thus
all units and the group of coboundaries consists precisely of ±1. Its index is two. -/
theorem gaussianUnitsCocycles :
    (∀ u : GaussianIntˣ, (u : GaussianInt) * star (u : GaussianInt) = 1) ∧
      let B := (powMonoidHom 2 : GaussianIntˣ →* GaussianIntˣ).range
      (∀ u : GaussianIntˣ, u ∈ B ↔ u = 1 ∨ u = -1) ∧ B.index = 2 := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_mul_conj, gaussian_unit_norm, Int.cast_one]
  · let i : GaussianIntˣ := Units.mkOfMulEqOne Zsqrtd.sqrtd (-Zsqrtd.sqrtd) (by decide)
    let B := (powMonoidHom 2 : GaussianIntˣ →* GaussianIntˣ).range
    have hB (u : GaussianIntˣ) : u ∈ B ↔ u = 1 ∨ u = -1 := by
      constructor
      · rintro ⟨v, rfl⟩
        change v ^ 2 = 1 ∨ v ^ 2 = -1
        rcases gaussian_unit_cases i rfl v with rfl | rfl | rfl | rfl <;> decide
      · rintro (rfl | rfl)
        · exact ⟨1, by decide⟩
        · exact ⟨i, by decide⟩
    refine ⟨hB, ?_⟩
    let e : Fin 4 → GaussianIntˣ := ![1, -1, i, -i]
    have he : Function.Bijective e := by
      refine ⟨by decide, fun u ↦ ?_⟩
      rcases gaussian_unit_cases i rfl u with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hu : Nat.card GaussianIntˣ = 4 := by
      rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_fin]
    have hcard : Nat.card B = 2 := by
      have heq : (B : Set GaussianIntˣ) = {1, -1} :=
        Set.ext fun u ↦ (hB u).trans (by rw [Set.mem_insert_iff, Set.mem_singleton_iff])
      change (B : Set GaussianIntˣ).ncard = 2
      rw [heq, Set.ncard_pair (by decide)]
    have h := B.card_mul_index
    rw [hcard, hu] at h
    change B.index = 2
    omega

end FactorSets

section Labels

variable {J K L U : Type*} [Group J] [Group K] [Group L] [CommGroup U]

/-- Paper: Complete §III.1.3.1. Multiply all entries whose label lies above s. -/
@[expose] def labelProduct [Fintype K] (ρ : K →* J) (a : K → U) (s : J) : U := by
  classical
  exact ∏ t ∈ Finset.univ.filter (fun t ↦ ρ t = s), a t

/-- Paper: Complete §III.1.3.1. Fibre products are surjective and respect multiplication and
the left permutation of labels. These two identities give the map on the split extensions. -/
theorem labelProduct_surjective [Fintype K] (ρ : K →* J) (hρ : Function.Surjective ρ) :
    Function.Surjective (labelProduct (U := U) ρ) ∧
      (∀ a b : K → U, labelProduct ρ (a*b) = labelProduct ρ a * labelProduct ρ b) ∧
      ∀ (g : K) (a : K → U) s, labelProduct ρ (fun t ↦ a (g⁻¹*t)) s =
        labelProduct ρ a ((ρ g)⁻¹*s) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro b
    let lift (s : J) : K := (hρ s).choose
    have hlift (s : J) : ρ (lift s) = s := (hρ s).choose_spec
    let a (t : K) : U := if lift (ρ t) = t then b (ρ t) else 1
    refine ⟨a, funext fun s ↦ ?_⟩
    rw [labelProduct, Finset.prod_eq_single_of_mem (lift s)]
    · simp only [a, hlift, ite_true]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift s⟩
    · intro t ht hne
      simp only [a, (Finset.mem_filter.mp ht).2, Ne.symm hne, ite_false]
  · intro a b
    funext s
    simp only [labelProduct, Pi.mul_apply, Finset.prod_mul_distrib]
  · intro g a s
    rw [labelProduct, labelProduct]
    refine Finset.prod_nbij' (fun t : K ↦ g⁻¹ * t) (fun t : K ↦ g * t)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, map_inv, (Finset.mem_filter.mp ht).2]⟩
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, (Finset.mem_filter.mp ht).2, mul_inv_cancel_left]⟩
    · intro t _
      exact mul_inv_cancel_left g t
    · intro t _
      exact inv_mul_cancel_left g t

/-- Paper: Complete §III.1.3.1. Fibre products compose along the tower. -/
theorem labelProduct_comp [Fintype K] [Fintype L] (σ : L →* K) (ρ : K →* J) (a : L → U) :
    labelProduct ρ (labelProduct σ a) = labelProduct (ρ.comp σ) a := by
  classical
  funext s
  simpa only [labelProduct, Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.comp_apply]
    using Finset.prod_fiberwise_eq_prod_filter Finset.univ
      (Finset.univ.filter fun t ↦ ρ t = s) σ a

/-- Paper: Complete §III.1.3.1. Identity-supported tuples give an injective compatible family
for every U, hence a nonidentity inverse-limit element for each u ≠ 1. -/
theorem labelProduct_identityLabel [Fintype K] [DecidableEq K] [DecidableEq J] (ρ : K →* J) :
    Function.Injective (fun u : U ↦ Pi.mulSingle (M := fun _ : J ↦ U) 1 u) ∧
      ∀ u : U, labelProduct ρ (Pi.mulSingle 1 u) = Pi.mulSingle 1 u := by
  refine ⟨?_, ?_⟩
  · intro u v h
    simpa only [Pi.mulSingle_eq_same] using congrFun h 1
  · intro u
    funext s
    let : DecidablePred (fun t : K ↦ ρ t = s) := fun _ ↦ Classical.propDecidable _
    rw [labelProduct]
    by_cases hs : s = 1
    · subst s
      calc
        _ = Pi.mulSingle (M := fun _ : K ↦ U) 1 u 1 :=
          Finset.prod_eq_single_of_mem 1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_one ρ⟩)
            (fun t _ ht ↦ Pi.mulSingle_eq_of_ne (M := fun _ : K ↦ U) ht u)
        _ = _ := by simp only [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hs]
      apply Finset.prod_eq_one
      intro t ht
      refine Pi.mulSingle_eq_of_ne (M := fun _ : K ↦ U) (fun ht' ↦ hs ?_) u
      exact (Finset.mem_filter.mp ht).2.symm.trans (ht' ▸ map_one ρ)

section

private def labelPermutation (G : Type*) [Group G] : G →* MulAut (G → U) where
  toFun g := MulEquiv.arrowCongr (Equiv.mulLeft g) (MulEquiv.refl U)
  map_one' := by
    apply MulEquiv.ext
    intro a
    funext t
    change a ((1 : G)⁻¹ * t) = a t
    rw [inv_one, one_mul]
  map_mul' g h := by
    apply MulEquiv.ext
    intro a
    funext t
    change a ((g * h)⁻¹ * t) = a (h⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_assoc]

end

/-- Paper: Complete §III.1.3.1. On labelled copies the left permutation actions give a
surjective homomorphism of the actual split extensions with the prescribed coordinates. -/
theorem labelProduct_splitExtension [Fintype K] (ρ : K →* J) (hρ : Function.Surjective ρ) :
    ∃ (α : K →* MulAut (K → U)) (β : J →* MulAut (J → U)),
      (∀ g a t, α g a t = a (g⁻¹*t)) ∧ (∀ g a s, β g a s = a (g⁻¹*s)) ∧
      ∃ φ : ((K → U) ⋊[α] K) →* ((J → U) ⋊[β] J), Function.Surjective φ ∧
        ∀ z, (φ z).left = labelProduct ρ z.left ∧ (φ z).right = ρ z.right := by
  obtain ⟨hsurj, hmul, heq⟩ := labelProduct_surjective (U := U) ρ hρ
  let f : (K → U) →* (J → U) :=
    { toFun := labelProduct ρ
      map_one' := funext fun s ↦ by
        simp only [labelProduct, Pi.one_apply, Finset.prod_const_one]
      map_mul' := hmul }
  let α := labelPermutation (U := U) K
  let β := labelPermutation (U := U) J
  have hf (g : K) : f.comp (α g).toMonoidHom = (β (ρ g)).toMonoidHom.comp f := by
    apply MonoidHom.ext
    intro a
    exact funext (heq g a)
  let φ := SemidirectProduct.map f ρ hf
  refine ⟨α, β, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, φ, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  intro z
  obtain ⟨a, ha⟩ := hsurj z.left
  obtain ⟨g, hg⟩ := hρ z.right
  exact ⟨⟨a, g⟩, SemidirectProduct.ext ha hg⟩

/-- Paper: Complete §III.1.3.1. For the scalar unit −1 over the rationals, an identity-supported
tuple has nontrivial image even on passage from two labels to a single label. -/
theorem rationalUnitLabelWitness :
    let ε := (-1 : (𝓞 ℚ)ˣ)
    let ρ : Multiplicative (ZMod 2) →* Unit := 1
    let a := Pi.mulSingle (M := fun _ : Multiplicative (ZMod 2) ↦ (𝓞 ℚ)ˣ) 1 ε
    Function.Surjective ρ ∧ labelProduct ρ a () = ε ∧ ε ≠ 1 := by
  dsimp only
  refine ⟨fun x ↦ ⟨1, Subsingleton.elim _ x⟩, ?_, ?_⟩
  · have h := (labelProduct_identityLabel (1 : Multiplicative (ZMod 2) →* Unit)).2
        (-1 : (𝓞 ℚ)ˣ)
    simpa only [Pi.mulSingle_eq_same] using congrFun h (1 : Unit)
  · intro h
    have hq : (-1 : ℚ) = 1 := congrArg (fun u : (𝓞 ℚ)ˣ ↦ ((u : 𝓞 ℚ) : ℚ)) h
    exact (by decide : (-1 : ℚ) ≠ 1) hq

end Labels

end Masullo.ADIII
