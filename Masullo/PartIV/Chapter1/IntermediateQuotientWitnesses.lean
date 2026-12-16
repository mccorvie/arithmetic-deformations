module

public import Masullo.PartIV.Chapter1.IntermediateQuotientStages
public import Masullo.PartIV.Chapter1.IntermediateQuotientImages
import Masullo.PartIV.Chapter1.IntermediateQuotientWitnesses_Imports

/-! Complete §IV.1.8 (2026-12-13), joint tests of the constructions, pp. 397–401. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

variable {A : ClosureData D} (p : Points M A) (a : Generator D)

section RationalInput

private theorem rational_place_at_norm (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g₀ v v)
    (n : ℕ) (hn : n.Prime) (hv : v.asIdeal.absNorm = n)
    (hc : c₀.pi v = (n : 𝓞 ℚ)) :
    ∃ d : Place g₀, d.v = v ∧ d.q = n ∧ d.w.p = n ∧
      adicOrd d.v (algebraMap ℚ (d.v.adicCompletion ℚ) (n : ℚ)) = 1 := by
  have hπ : Irreducible (n : v.adicCompletionIntegers ℚ) := by
    simpa only [hc, map_natCast] using primeGenerator_uniformizer c₀ s.liesOver
  have hm : (n : 𝓞 ℚ) ∈ v.asIdeal := by
    by_contra h
    exact hπ.not_isUnit ((v.isUnit_natCast_adicCompletionIntegers_iff n).mpr h)
  have hval := v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  let w : ChartPlace ℚ := ⟨v, n, hn, hm, n, hval⟩
  let d : Place g₀ := ⟨v, w, s, n, hπ, map_natCast s.intMap n⟩
  refine ⟨d, rfl, hv, rfl, ?_⟩
  have hcast : algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) =
      ((n : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) := by
    rw [map_natCast]
    exact (map_natCast (v.adicCompletionIntegers ℚ).subtype n).symm
  show adicOrd v (algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ)) = 1
  have hvn : Valued.v ((n : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      WithZero.exp (-1 : ℤ) := hval
  rw [hcast, adicOrd, hvn, WithZero.log_exp, neg_neg]

private theorem rational_unramified_eq_bot :
    maximalUnramifiedExtension ℚ = ⊥ := by
  rw [maximalUnramifiedExtension_def]
  refine le_bot_iff.mp (iSup_le fun L ↦ iSup_le fun hL ↦ ?_)
  obtain ⟨hfin, hu⟩ := hL
  let : NumberField L := NumberField.of_module_finite ℚ L
  suffices h : Module.finrank ℚ L = 1 from (IntermediateField.finrank_eq_one_iff.mp h).le
  by_contra h
  obtain ⟨P, hP, hram⟩ :=
    NumberField.exists_not_isUnramifiedAt_int (K := L) (𝒪 := 𝓞 L) h
  have hz : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    .of_surjective (Algebra.ofId ℤ (𝓞 ℚ))
      (Module.Free.bijective_algebraMap_of_finrank_eq_one
        ((RingOfIntegers.rank ℚ).trans (Module.finrank_self ℚ))).2
  have := hu ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  exact hram (Algebra.IsUnramifiedAt.comp (P.under (𝓞 ℚ)) P)

private theorem rational_residual_trivial {g₀ : Ground ℚ ℚ} {d : Place g₀}
    (w : Reduction d) (s : Gal(AlgebraicClosure
      (IsLocalRing.ResidueField (d.w.w.adicCompletionIntegers ℚ)) /
      IsLocalRing.ResidueField (d.w.w.adicCompletionIntegers ℚ))) :
    delta w s = 1 := by
  have hgal : Subsingleton (Gal((maximalUnramifiedExtension ℚ) / ℚ)) := by
    rw [rational_unramified_eq_bot]
    refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    have hdeg : Module.finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 1 :=
      IntermediateField.finrank_bot
    obtain ⟨y, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg).2 x
    rw [σ.commutes, τ.commutes]
  exact Subsingleton.elim _ _

private theorem frobenius_ne_one (d : Place g) : frobeniusAt d ≠ 1 := by
  intro h
  have he := degree_frobenius d
  rw [h, map_one] at he
  let P := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of ℤˣ)
  let χ : GrpCat.of (Multiplicative ℤ) ⟶ (forget₂ ProfiniteGrp GrpCat).obj P :=
    GrpCat.ofHom {
      toFun := fun (n : Multiplicative ℤ) ↦ (-1 : ℤˣ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n ↦ zpow_add _ m.toAdd n.toAdd }
  let χhat := ProfiniteGrp.ProfiniteCompletion.lift χ
  have happ : (χhat (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
      (Multiplicative.ofAdd (1 : ℤ))) : ℤˣ) = (-1 : ℤˣ) ^ (1 : ℤ) :=
    congrArg (fun k : GrpCat.of (Multiplicative ℤ) ⟶
      (forget₂ ProfiniteGrp GrpCat).obj P ↦ k (Multiplicative.ofAdd (1 : ℤ)))
      (ProfiniteGrp.ProfiniteCompletion.lift_eta χ)
  have hsign : (χhat (1 : ProfiniteGrp.ProfiniteCompletion.completion
      (GrpCat.of (Multiplicative ℤ))) : ℤˣ) = (-1 : ℤˣ) ^ (1 : ℤ) :=
    (congrArg (fun x ↦ (χhat x : ℤˣ)) he).trans happ
  exact (by decide : (1 : ℤˣ) ≠ -1)
    ((map_one χhat.hom).symm.trans (hsign.trans (zpow_one _)))

end RationalInput

/-- Joint input over the rational field. The generator is 2, with 3
available for a discontinuous character. The same local closures and
model support both generic fibres and the reduction at the chosen embedding. -/
theorem rational_input :
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀)
      (d d' : Place g₀) (a₀ : Generator d) (A₀ : ClosureData d) (p₀ : Points M₀ A₀)
      (_ : Pinned p₀) (b : Above A₀) (T : TowerParameter d.w M₀),
      d.q = 2 ∧ d.w.p = 2 ∧ d'.q = 3 ∧ d'.v ≠ d.v ∧ a₀.a.val = 2 ∧
      b.embed 1 ≠ 0 ∧ T.root p₀.pb.x.toIntegralLocalTest 0 ≠ 0 ∧
      (∃ s, jw b s ≠ 1) ∧ (∃ s, s ≠ 1 ∧ delta b.reduction s = 1) := by
  obtain ⟨g₀, c₀, v, s, M₀, hc, hv, _, _⟩ := rationalLocalExample
  obtain ⟨d, hdv, hdq, hdp, hdord⟩ :=
    rational_place_at_norm g₀ c₀ v s 2 Nat.prime_two hv ((hc v).trans (by rw [hv]))
  let I : Ideal (𝓞 ℚ) := Ideal.span {((3 : ℕ) : 𝓞 ℚ)}
  have hI : I.absNorm = 3 := by
    dsimp only [I]
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hIprime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hI ▸ Nat.prime_three)
  have hIne : I ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hI
    omega
  let v' : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hIprime, hIne⟩
  have hv' : v'.asIdeal.absNorm = 3 := hI
  have hover : v'.asIdeal.LiesOver v'.asIdeal := ⟨by
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]⟩
  obtain ⟨s'⟩ := localGround_nonempty g₀ hover
  obtain ⟨d', hdv', hdq', _, _⟩ :=
    rational_place_at_norm g₀ c₀ v' s' 3 Nat.prime_three hv' ((hc v').trans (by rw [hv']))
  let a₀ : Generator d := ⟨Units.mk0 2 (by norm_num), by
    simpa only [Nat.cast_ofNat, Units.val_mk0, map_ofNat] using hdord⟩
  obtain ⟨A₀⟩ := closureData_nonempty d
  obtain ⟨p₀⟩ := points_nonempty M₀ A₀
  obtain ⟨e⟩ := pinned_nonempty p₀
  obtain ⟨b⟩ := above_nonempty A₀
  obtain ⟨T⟩ := towerParameter_nonempty d.w M₀
  have hne := frobenius_ne_one d
  obtain ⟨σ, hσ⟩ := res_surjective A₀ (frobeniusAt d)
  have hσne : σ ≠ 1 := fun h ↦ hne (hσ.symm.trans (h ▸ map_one (res A₀)))
  let : Nontrivial p₀.pb.x.test.carrier :=
    (algebraMap p₀.pb.x.test.carrier p₀.pb.Ω).domain_nontrivial
  refine ⟨g₀, c₀, M₀, d, d', a₀, A₀, p₀, e, b, T, hdq, hdp, hdq', ?_, rfl,
    (map_one b.embed).trans_ne one_ne_zero, (p₀.pb.x.puncture T).isUnit.ne_zero,
    ⟨σ, fun h ↦ hσne (jw_injective b (h.trans (map_one (jw b)).symm))⟩,
    ⟨frobeniusAt d, hne, rational_residual_trivial b.reduction _⟩⟩
  intro he
  have hq : d'.q = d.q := congrArg (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.asIdeal.absNorm) he
  omega

section AnnularPoints

open TauCeti.ValuationSpectrum

-- Substitution by a positive power commutes with the transition X ↦ X^p.
private theorem tower_power (k : Type) [CommRing k] (p m : ℕ) (hp : p ≠ 0) (hm : m ≠ 0) :
    let S := towerStage (0 : k) (PowerSeries.X ^ p) 0
    ∃ e : CompletedTower (0 : k) (PowerSeries.X ^ p) →+*
        CompletedTower (0 : k) (PowerSeries.X ^ p),
      e (S PowerSeries.X) = S PowerSeries.X ^ m ∧
      ∀ b, e (S (PowerSeries.C b)) = S (PowerSeries.C b) := by
  let f : PowerSeries k := PowerSeries.X ^ p
  let I := discIdeal (0 : k) f
  have hs := PowerSeries.HasSubst.X_pow (R := k) hm
  have hf := PowerSeries.HasSubst.X_pow (R := k) hp
  let s : PowerSeries k →+* PowerSeries k := (PowerSeries.substAlgHom (R := k) hs).toRingHom
  have h (P : PowerSeries k) : s P = P.subst (PowerSeries.X ^ m) :=
    congrFun (PowerSeries.coe_substAlgHom (R := k) hs) P
  have hc (P : PowerSeries k) : s (P.subst f) = PowerSeries.subst f (s P) := by
    dsimp only [f]
    rw [h, h, PowerSeries.subst_comp_subst_apply hf hs, PowerSeries.subst_comp_subst_apply hs hf,
      PowerSeries.subst_pow hs, PowerSeries.subst_pow hf, PowerSeries.subst_X hs,
      PowerSeries.subst_X hf, ← pow_mul, ← pow_mul, mul_comm m p]
  obtain ⟨r, hr⟩ := DiscUnion.exists_lift f (fun i ↦ (discStage f i).comp s)
    (fun i P ↦ by rw [RingHom.comp_apply, hc, discStage_succ]; rfl)
  have hx : r (discStage f 0 PowerSeries.X) = discStage f 0 PowerSeries.X ^ m := by
    rw [hr, RingHom.comp_apply, h, PowerSeries.subst_X hs, map_pow]
  have hb (b : k) : r (discStage f 0 (PowerSeries.C b)) = discStage f 0 (PowerSeries.C b) := by
    rw [hr, RingHom.comp_apply, h, PowerSeries.subst_C]
    rfl
  have hi : I ≤ I.comap r.toIntAlgHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl | h')
    · show r (discStage f 0 (PowerSeries.C 0)) ∈ I
      rw [hb]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · obtain rfl := Set.mem_singleton_iff.mp h'
      show r (discStage f 0 PowerSeries.X) ∈ I
      rw [hx]
      exact I.pow_mem_of_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _ (Nat.pos_of_ne_zero hm)
  refine ⟨(AdicCompletion.mapₐ r.toIntAlgHom hi).toRingHom, ?_, fun b ↦ ?_⟩
  · rw [← map_pow, towerStage_apply, towerStage_apply]
    exact (AdicCompletion.mapₐ_of r.toIntAlgHom hi _).trans
      (congrArg (AdicCompletion.of I _) (hx.trans (map_pow _ _ _).symm))
  · rw [towerStage_apply]
    exact (AdicCompletion.mapₐ_of r.toIntAlgHom hi _).trans (congrArg (AdicCompletion.of I _) (hb b))

-- The tilt equivalence realizes the new parameter on the very same test.
private theorem powered_test (T : TowerParameter D.w M) {B : Base D} (U : X M B)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ x : PuncturedTowerPoint M.action U.test,
      T.root { U.toIntegralLocalTest with pt := x } 0 = T.root U.toIntegralLocalTest 0 ^ m := by
  obtain ⟨A⟩ := closureData_nonempty D
  let : Fact D.w.p.Prime := ⟨D.w.prime⟩
  let : Fact (¬IsUnit (D.w.p : ltIntegers A)) := ⟨lt_nonunit A⟩
  obtain ⟨e⟩ := tilt_presentation A
  let W : OverV D := ⟨U.test, U.toV, U.continuous_toV, U.map_plus, U.commutes⟩
  obtain ⟨φ, hφ⟩ := ivFF A e M T W
  let y := φ U.pt
  obtain ⟨r, hr, hc⟩ := tower_power (IsLocalRing.ResidueField (D.v.adicCompletionIntegers F))
    D.w.p m D.w.prime.ne_zero hm
  let b := e.toRingHom.comp (r.comp e.symm.toRingHom)
  have hb (t) : b (e t) = e (r t) :=
    congrArg (fun v ↦ e (r v)) (e.symm_apply_apply t)
  have hx : y.sharp 0 (b (e (residueStage D PowerSeries.X))) =
      T.root U.toIntegralLocalTest 0 ^ m := by
    rw [hb, residueStage, hr, map_pow, map_pow]
    exact congrArg (· ^ m) (hφ U.pt 0)
  let z : TiltPoint A e W :=
    { sharp := fun n ↦ (y.sharp n).comp b.toMonoidHom
      zero := fun n ↦ (congrArg (y.sharp n) (map_zero b)).trans (y.zero n)
      bounded := fun n t ↦ y.bounded n (b t)
      compatible := fun n t ↦ y.compatible n (b t)
      add := fun n x t ↦ by
        have h := y.add n (b x) (b t)
        rw [← map_add] at h
        exact h
      constants := fun t ht ↦ (congrArg (y.sharp 0) ((hb _).trans
        (congrArg e (hc _)))).trans (y.constants t ht)
      puncture := by
        show TauCeti.Huber.IsPseudoUniformizer (y.sharp 0 (b (e (residueStage D PowerSeries.X))))
        rw [hx, TauCeti.Huber.isPseudoUniformizer_iff]
        exact ⟨(U.puncture T).isUnit.pow m,
          (U.puncture T).isTopologicallyNilpotent.pow hm⟩ }
  obtain ⟨x, h⟩ := φ.surjective z
  exact ⟨x, (hφ x 0).symm.trans ((congrArg (fun t ↦ t.sharp 0
    (e (residueStage D PowerSeries.X))) h).trans hx)⟩

-- Use the private plus-ring calculation from IntermediateQuotientAnnuli
-- to iterate the adic radius formula on a common refinement.
/-- The formal tower evaluates in the chosen plus ring of a test. -/
private theorem towerEvaluation_mem_plus (W : IntegralLocalTest M D.w.w)
    (z : CompletedTower D.w.π (divisionStep D.w M)) :
    (existsUnique_towerEvaluation D.w W).exists.choose z ∈ W.test.plus := by
  let f := divisionStep D.w M
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  obtain ⟨N, hN⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  obtain ⟨i, P, hP⟩ := chart_stage_approx D.w.π f z N
  have hconst (b : D.w.w.adicCompletionIntegers H) (j : ℕ) :
      towerStage D.w.π f j (PowerSeries.C b) = towerStage D.w.π f 0 (PowerSeries.C b) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hb : (PowerSeries.C b).subst f = PowerSeries.C b := PowerSeries.subst_C b
      exact (congrArg (towerStage D.w.π f (j + 1)) hb).symm.trans
        ((towerStage_succ D.w.π f j (PowerSeries.C b)).trans ih)
  let E := φ.comp (towerStage D.w.π f i)
  have hC (b : D.w.w.adicCompletionIntegers H) : (E.comp PowerSeries.C) b ∈ W.test.plus := by
    rw [RingHom.comp_apply, show E (PowerSeries.C b) = φ (towerStage D.w.π f i
      (PowerSeries.C b)) from rfl, hconst, hφ.constants]
    exact W.map_plus b
  have hX : E PowerSeries.X ∈ W.test.plus := by
    rw [show E PowerSeries.X = φ (towerStage D.w.π f i PowerSeries.X) from rfl, hφ.coord]
    exact W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent _)
  obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
  have htail := hN _ (show towerStage D.w.π f i
      (PowerSeries.X ^ (m * N) * PowerSeries.mk (fun j ↦ P.coeff (j + m * N))) ∈
        towerIdeal D.w.π f ^ N by
    rw [map_mul, map_pow, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm N))
  have htrunc : E (↑(P.trunc (m * N)) : PowerSeries _) ∈ W.test.plus := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, Polynomial.eval₂_eq_sum_range]
    exact W.test.plus.sum_mem fun j _ ↦ W.test.plus.mul_mem (hC _) (W.test.plus.pow_mem hX j)
  have hstage : E P ∈ W.test.plus := by
    rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (m * N) P, map_add]
    exact W.test.plus.add_mem htail htrunc
  have hdiff := hN _ hP
  rw [map_sub] at hdiff
  exact sub_add_cancel (φ z) (E P) ▸ W.test.plus.add_mem hdiff hstage

variable (T : TowerParameter D.w M)

private theorem adic_radius_step (U : IntegralLocalTest M D.w.w) (x : spa U.test.plus) :
    x.val.valuation (T.root (translate D a.localScalar U) 0) =
      x.val.valuation (T.root U 0) ^ D.q := by
  obtain ⟨f, ε, hε⟩ := uniformizer_parameter a T
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have he : x.val.valuation (φ ε) = 1 :=
    valuation_units_eq_one_of_mem_spa x.property (ε.map φ.toMonoidHom)
      (towerEvaluation_mem_plus U ε) (towerEvaluation_mem_plus U ↑ε⁻¹)
  rw [formalPull_eval T f U, hε, map_mul, map_pow, map_mul, map_pow, he, mul_one]
  rfl

private theorem adic_iterate (W : IntegralLocalTest M D.w.w) (x : spa W.test.plus)
    (n : ℤ) (k : ℕ) :
    x.val.valuation (T.root (translate D (a.localScalar ^ (n + k)) W) 0) =
      x.val.valuation (T.root (translate D (a.localScalar ^ n) W) 0) ^ (D.q ^ k) := by
  let y (n : ℤ) : W.test.carrier := T.root (translate D (a.localScalar ^ n) W) 0
  have hstep (l : ℤ) : x.val.valuation (y (l + 1)) = x.val.valuation (y l) ^ D.q := by
    have htrans : translate D (a.localScalar ^ (l + 1)) W =
        translate D a.localScalar (translate D (a.localScalar ^ l) W) := by
      rw [← translate_mul, mul_comm, zpow_add_one]
    have hroot {Z Z' : IntegralLocalTest M D.w.w} (h : Z = Z') :
        HEq (T.root Z 0) (T.root Z' 0) := h ▸ HEq.rfl
    have hy' : y (l + 1) =
        (T.root (translate D a.localScalar (translate D (a.localScalar ^ l) W)) 0 : W.test.carrier) :=
      eq_of_heq (hroot htrans)
    rw [hy']
    exact adic_radius_step a T (translate D (a.localScalar ^ l) W) x
  show x.val.valuation (y (n + k)) = x.val.valuation (y n) ^ (D.q ^ k)
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, pow_zero, pow_one]
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, hstep, ih, ← pow_mul, pow_succ]

-- Equal comparisons with every power of π determine any relation by integral powers.
private theorem compare_exponents {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (u v s : Γ) (hu : 0 < u) (hu' : u < 1) (hs : 0 < s)
    (hsmall : ∀ k : ℕ, ∃ n : ℕ, s ^ n < u ^ k)
    (hlarge : ∀ n : ℕ, ∃ k : ℕ, u ^ k < s ^ n)
    (he : ∀ k n : ℕ, u ^ k ≤ s ^ n ↔ v ^ k ≤ s ^ n)
    {b c : ℕ} (h : u ^ b = v ^ c) : c ≤ b := by
  classical
  by_contra! hbc
  obtain ⟨n, hn⟩ := hsmall c
  have hex := hlarge n
  let k := Nat.find hex
  have hk : u ^ k < s ^ n := Nat.find_spec hex
  have hck : c < k := lt_of_not_ge fun hle ↦
    (hk.trans hn).not_ge ((pow_right_strictAnti₀ hu hu').antitone hle)
  have hmin : s ^ n ≤ u ^ (k - 1) :=
    le_of_not_gt (Nat.find_min hex (show k - 1 < k by omega))
  have h₁ := pow_le_pow_left₀ zero_le ((he k n).mp hk.le) c
  have h₂ := pow_le_pow_left₀ (pow_pos hs n).le hmin c
  have h₃ := h₁.trans h₂
  rw [← pow_mul, mul_comm k c, pow_mul, ← h, ← pow_mul, ← pow_mul] at h₃
  have h₄ : (k - 1) * c ≤ b * k := le_of_not_gt fun hl ↦
    (pow_right_strictAnti₀ hu hu' hl).not_ge h₃
  have h₅ := Nat.mul_le_mul_right k hbc
  rw [Nat.sub_mul, one_mul, mul_comm k c] at h₄
  rw [Nat.succ_mul] at h₅
  omega

private theorem comap_exponents {S R : UniformTateTest (𝓞 H)} (x : spa R.plus)
    (f g : S ⟶ R) (h : comap f.toRingHom x.val = comap g.toRingHom x.val)
    (y π : S.carrier) (hy : TauCeti.Huber.IsPseudoUniformizer y)
    (hπ : TauCeti.Huber.IsPseudoUniformizer π) (he : f.toRingHom π = g.toRingHom π)
    {b c : ℕ}
    (hp : x.val.valuation (f.toRingHom y) ^ b = x.val.valuation (g.toRingHom y) ^ c) :
    b = c := by
  let v := x.val.valuation
  have hv := (TauCeti.ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff R.plus x.val).mp x.property).1
  have small {r t : R.carrier} (hr : IsTopologicallyNilpotent r) (ht : IsUnit t) (n : ℕ) :
      ∃ m : ℕ, v r ^ m < v t ^ n := by
    rw [← map_pow]
    have hopen : IsOpen {d | v d < v (t ^ n)} := Valuation.isContinuous_def.mp hv _
    refine Valuation.exists_pow_lt_of_isTopologicallyNilpotent (hopen.mem_nhds ?_) hr
    show v 0 < v (t ^ n)
    rw [map_zero]
    exact pos_iff_ne_zero.mpr ((ht.pow n).map v).ne_zero
  have cmp (k n : ℕ) :
      v (f.toRingHom y) ^ k ≤ v (f.toRingHom π) ^ n ↔
      v (g.toRingHom y) ^ k ≤ v (g.toRingHom π) ^ n := by
    simp only [← map_pow]
    rw [valuation_le_iff, valuation_le_iff, ← comap_vle, ← comap_vle]
    exact (congrArg (fun t : TauCeti.ValuationSpectrum S.carrier ↦
      t.toValuativeRel.vle (y ^ k) (π ^ n)) h).to_iff
  have aux (j : S ⟶ R) (w : R.carrier)
      (hh : ∀ k n : ℕ, v (j.toRingHom y) ^ k ≤ v (j.toRingHom π) ^ n ↔
        v w ^ k ≤ v (j.toRingHom π) ^ n) {l m : ℕ}
      (hpow : v (j.toRingHom y) ^ l = v w ^ m) : m ≤ l :=
    compare_exponents _ _ _ (pos_iff_ne_zero.mpr ((hy.isUnit.map j.toRingHom).map v).ne_zero)
      (hv.lt_one_of_isTopologicallyNilpotent (hy.isTopologicallyNilpotent.map j.continuous_toRingHom))
      (pos_iff_ne_zero.mpr ((hπ.isUnit.map j.toRingHom).map v).ne_zero)
      (small (hπ.isTopologicallyNilpotent.map j.continuous_toRingHom) (hy.isUnit.map j.toRingHom))
      (small (hy.isTopologicallyNilpotent.map j.continuous_toRingHom) (hπ.isUnit.map j.toRingHom))
      hh hpow
  have cmp' (k n : ℕ) := cmp k n
  simp only [he] at cmp'
  exact le_antisymm (aux g (f.toRingHom y) (fun k n ↦ (cmp' k n).symm) hp.symm)
    (aux f (g.toRingHom y) (fun k n ↦ by rw [he]; exact cmp' k n) hp)

variable {B : Base D}

private theorem generic_uniformizer_isUnit (U : X M B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    IsUnit (U.toV D.w.π) := by
  rcases hB with rfl | ⟨A, rfl⟩
  · exact (generic_iff U.toIntegralLocalTest).mp ⟨U, rfl⟩
  · have hπ : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    rw [← RingHom.congr_fun U.comm D.w.π]
    exact (hπ.isUnit.map A.inc).map U.coeff

private theorem arrow_root {U Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z) :
    f.φ.toRingHom (T.root U.toIntegralLocalTest 0) =
      T.root (translate D f.a Z.toIntegralLocalTest) 0 := by
  have h : f.φ.toRingHom.comp U.toV = Z.toV := by
    rw [← U.comm, ← RingHom.comp_assoc]
    exact (congrArg (fun t ↦ t.comp B.ι) f.coeff).trans Z.comm
  exact root_natural T (W := U.toIntegralLocalTest)
    (W' := translate D f.a Z.toIntegralLocalTest) ⟨⟨f.φ, f.point⟩, h⟩ 0

private theorem arrow_power {U Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z)
    (x : spa Z.test.plus) (n : ℤ) (hn : a.localScalar ^ n = f.a) (k : ℕ) :
    x.val.valuation (f.φ.toRingHom (T.root U.toIntegralLocalTest 0)) ^ (D.q ^ k) =
      x.val.valuation (T.root (translate D (a.localScalar ^ (n + k)) Z.toIntegralLocalTest) 0) := by
  rw [adic_iterate a T Z.toIntegralLocalTest x n k, hn, arrow_root]

-- A common refinement for t and t^(q+1) would give q^k = (q+1)q^j.
private theorem atlas_nontrivial (Q : OrbitAtlas a T B) (U : X M B) (x : spa U.test.plus)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : Nontrivial Q.space := by
  obtain ⟨t, ht⟩ := powered_test T U (D.q + 1) (Nat.succ_ne_zero _)
  let V : X M B := { U with pt := t }
  refine ⟨Q.proj U x, Q.proj V x, fun he ↦ ?_⟩
  obtain ⟨Z, f, g, z, hf, hg⟩ := (Q.orbit U V x x).mp he
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp f.allowed
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp g.allowed
  let k := (l - n).toNat
  let j := (n - l).toNat
  have hkl : n + k = l + j := by dsimp only [k, j]; omega
  have heq := arrow_power a T f z n hn k
  rw [hkl, ← arrow_power a T g z l hl j] at heq
  have ht' : T.root V.toIntegralLocalTest 0 = T.root U.toIntegralLocalTest 0 ^ (D.q + 1) := ht
  rw [ht', map_pow, map_pow, ← pow_mul] at heq
  have hπ : TauCeti.Huber.IsPseudoUniformizer (U.toV D.w.π) := by
    have h : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact TauCeti.Huber.isPseudoUniformizer_iff.mpr
      ⟨generic_uniformizer_isUnit U hB, h.map U.continuous_toV⟩
  have hc : f.φ.toRingHom (U.toV D.w.π) = g.φ.toRingHom (U.toV D.w.π) := by
    rw [← RingHom.congr_fun U.comm D.w.π]
    exact (RingHom.congr_fun f.coeff _).trans (RingHom.congr_fun g.coeff _).symm
  have hq : 0 < D.q := Nat.zero_lt_of_lt D.q_spec.1
  have hpow := comap_exponents z f.φ g.φ (hf.trans hg.symm) _ _ (U.puncture T) hπ hc
    heq
  have hcop : Nat.Coprime (D.q + 1) D.q := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hdiv : D.q + 1 ∣ D.q ^ k := ⟨_, hpow⟩
  exact (Nat.ne_of_gt (Nat.succ_lt_succ hq)) ((hcop.pow_right k).eq_one_of_dvd hdiv)

private theorem two_chart_points (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    ∃ (C : Annulus T B) (v w : spa C.chart.test.plus), Q.proj C.chart v ≠ Q.proj C.chart w := by
  let := orbit_connected a T Q hB
  obtain ⟨C, x, _⟩ := Q.cover (Classical.choice (inferInstance : Nonempty Q.space))
  obtain ⟨y, z, hyz⟩ := atlas_nontrivial a T Q C.chart x hB
  by_contra! h
  have hd : DiscreteTopology Q.space := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro t
    obtain ⟨A, v, rfl⟩ := Q.cover t
    have hr : Set.range (Q.proj A.chart) = {Q.proj A.chart v} := by
      ext w
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ h A u v, fun he ↦ ⟨v, (Set.mem_singleton_iff.mp he).symm⟩⟩
    exact hr ▸ (Q.charts A).isOpen_range
  have hy : IsClopen ({y} : Set Q.space) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact hyz (Eq.symm (show z ∈ ({y} : Set Q.space) from
    (hy.eq_univ (Set.singleton_nonempty y)).symm ▸ Set.mem_univ z))

-- Without rank-one points the two evaluations of the split algebra would agree.
private theorem rank_on_chart (C : Annulus T B) (v : spa C.chart.test.plus) :
    Nonempty (RankOneSpectrum C.chart.test (T.root C.chart.toIntegralLocalTest 0) (1/2)) := by
  let R := C.chart.test.carrier
  have h01 : (1 : R) ≠ 0 := fun h ↦ zero_ne_one ((map_zero v.val.valuation).symm.trans
    ((congrArg v.val.valuation h.symm).trans (map_one _)))
  by_contra h
  let e (b : Bool) := Pi.evalAlgHom R (fun _ : Bool ↦ R) b
  have he := RankOneSpectrum.section_ext_rankOne (S := C.chart.test) (C.chart.puncture T)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (e true) (e false)
    (fun x ↦ (h ⟨x⟩).elim)
  exact h01 (AlgHom.congr_fun he (fun i ↦ if i then 1 else 0))

private theorem strict_radius {s y z : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hy : 0 < y) (hy' : y < 1) (hz : 0 < z)
    (he : Real.log z / Real.log s = D.q * (Real.log y / Real.log s)) : z < y := by
  rw [← mul_div_assoc] at he
  have h := (div_left_inj₀ (Real.log_neg hs hs').ne).mp he
  have hq : (1 : ℝ) < D.q := by exact_mod_cast D.q_spec.1
  exact (Real.log_lt_log_iff hz hy).mp (h.trans_lt
    ((mul_lt_mul_of_neg_right hq (Real.log_neg hy hy')).trans_eq (one_mul _)))

end AnnularPoints

/-- Both generic quotients have genuine adic points on a small annulus,
and the radius calculation compares distinct positive parameter values. -/
theorem annular_example (T : TowerParameter D.w M) {B : Base D}
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    ∃ (Q : OrbitAtlas a T B) (C : Annulus T B) (v v' : TauCeti.ValuationSpectrum.spa C.chart.test.plus)
      (x : RankOneSpectrum C.chart.test (T.root C.chart.toIntegralLocalTest 0) (1/2)),
      let y := T.root C.chart.toIntegralLocalTest 0
      let z := T.root (translate D a.localScalar C.chart.toIntegralLocalTest) 0
      Q.proj C.chart v ≠ Q.proj C.chart v' ∧
      0 < x.seminorm z ∧ x.seminorm z < x.seminorm y ∧
      0 < x.seminorm (C.chart.toV D.w.π) ∧ x.seminorm (C.chart.toV D.w.π) < 1 ∧
      ConnectedSpace Q.space ∧ CompactSpace Q.space ∧ QuasiSeparatedSpace Q.space := by
  obtain ⟨Q⟩ := orbitAtlas_nonempty a T hB
  obtain ⟨C, v, w, hvw⟩ := two_chart_points a T Q hB
  obtain ⟨x⟩ := rank_on_chart T C v
  obtain ⟨hs, hs', hy, hy', hz, _, he⟩ :=
    radius a T C.chart x (by norm_num) (by norm_num) (C.chart.puncture T) hB
  exact ⟨Q, C, v, w, x, hvw, hz, strict_radius (D := D) hs hs' hy hy' hz he,
    hs, hs', orbit_connected a T Q hB, orbit_compact a T Q hB, orbit_separated a T Q hB⟩

section SpecialParameter

open TauCeti

private theorem residue_series_reflects {V S : Type*} [CommRing V] [IsLocalRing V]
    [CommRing S] [Nontrivial S] (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    (ψ : PowerSeries V →+* S) (hzero : ψ (PowerSeries.C π) = 0)
    (hX : IsUnit (ψ PowerSeries.X)) {P Q : PowerSeries V} (he : ψ P = ψ Q) :
    P.map (IsLocalRing.residue V) = Q.map (IsLocalRing.residue V) := by
  classical
  let r := PowerSeries.map (IsLocalRing.residue V)
  have hker : RingHom.ker r ≤ RingHom.ker ψ := by
    intro f hf
    have hz : r f = 0 := hf
    have hdiv (n : ℕ) : π ∣ PowerSeries.coeff n f := by
      have h := congrArg (PowerSeries.coeff n) hz
      rw [PowerSeries.coeff_map, map_zero] at h
      exact Ideal.mem_span_singleton.mp (hπ ▸ (IsLocalRing.residue_eq_zero_iff _).mp h)
    choose b hb using hdiv
    have hfactor : f = PowerSeries.C π * PowerSeries.mk b := by
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      exact hb n
    show ψ f = 0
    rw [hfactor, map_mul, hzero, zero_mul]
  let lift := RingHom.liftOfSurjective r
    (PowerSeries.map_surjective _ IsLocalRing.residue_surjective) ⟨ψ, hker⟩
  have hlift (f : PowerSeries V) : lift (r f) = ψ f := RingHom.liftOfSurjective_comp_apply ..
  have hlX : IsUnit (lift PowerSeries.X) := by
    rw [← PowerSeries.map_X (IsLocalRing.residue V)]
    exact (hlift PowerSeries.X).symm ▸ hX
  have hinj : Function.Injective lift := by
    apply (injective_iff_map_eq_zero lift).mpr
    intro f hf
    by_contra hn
    have hunit : IsUnit (lift f) := by
      rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow]
      exact (hlX.pow _).mul ((PowerSeries.isUnit_divided_by_X_pow_order hn).map lift)
    exact hunit.ne_zero hf
  exact hinj ((hlift P).trans (he.trans (hlift Q).symm))

local notation "O" => D.v.adicCompletionIntegers F
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "E" => D.v.adicCompletion F

private theorem formal_pull_special_detect (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    [Nontrivial W.test.carrier] (hW : W.toV D.w.π = 0) {b : Eˣ} (f : FormalPull M D b)
    (hseries : (series D M f.b).map (IsLocalRing.residue V) ≠ PowerSeries.X) :
    let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
    f.φ t ≠ t ∧ T.root (translate D b W) 0 ≠ T.root W 0 := by
  let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
  let S := towerStage D.w.π (divisionStep D.w M) 0
  let ev := (existsUnique_towerEvaluation D.w W).exists.choose
  let ψ := ev.comp S
  let : Algebra O V := D.loc.intMap.toAlgebra
  have hev := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  have hψ : ψ (PowerSeries.C D.w.π) = 0 := (hev.constants D.w.π).trans hW
  have hX : ψ PowerSeries.X = T.root W 0 := by
    rw [T.root_special W hW]
    simpa only [ψ, S, RingHom.comp_apply, pow_zero, PNat.mk_one] using hev.coord 0
  have hXunit : IsUnit (ψ PowerSeries.X) := hX.symm ▸ (T.punctured W).isUnit
  have hmapC : f.φ (S (PowerSeries.C D.w.π)) = S (PowerSeries.C D.w.π) :=
    (f.stage 0 _).trans (congrArg S (PowerSeries.subst_C D.w.π))
  have hmapX : f.φ (S PowerSeries.X) = S (series D M f.b) :=
    (f.stage 0 _).trans (congrArg S (PowerSeries.subst_X ((completedAction D M).act f.b).hasSubst))
  have hcompare : ev (f.φ t) = ψ (series D M f.b) := by
    have hdiv : ev (f.φ (S (PowerSeries.C D.w.π))) ∣ ev (f.φ (t - S PowerSeries.X)) :=
      map_dvd (ev.comp f.φ) (Ideal.mem_span_singleton.mp T.mod_pi)
    have hz : ev (S (PowerSeries.C D.w.π)) = 0 := hψ
    rw [hmapC, hz, map_sub, map_sub, hmapX] at hdiv
    exact sub_eq_zero.mp (zero_dvd_iff.mp hdiv)
  have hmove : ev (f.φ t) ≠ ev t := by
    intro he
    have hp : ψ (series D M f.b) = ψ PowerSeries.X := hcompare.symm.trans (he.trans hX.symm)
    have hm : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      Valuation.maximalIdeal_eq_span_of_map_eq_exp_neg_one Valued.v D.w.uniformizer
    exact hseries ((residue_series_reflects D.w.π hm ψ hψ hXunit hp).trans (PowerSeries.map_X _))
  exact ⟨fun h ↦ hmove (congrArg ev h), fun h ↦ hmove ((formalPull_eval T f W).symm.trans h)⟩

private theorem uniformizer_residue_moves (a : Generator D) (f : FormalPull M D a.localScalar) :
    (series D M f.b).map (IsLocalRing.residue V) ≠ PowerSeries.X := by
  have hn : ¬ IsUnit f.b := by
    intro h
    have hv := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h
    have he : (f.b : E) = algebraMap F E a.a.val := f.value
    have ho := a.order
    rw [adicOrd, ← he, hv, WithZero.log_one, neg_zero] at ho
    exact zero_ne_one ho
  have hf : f.b ∈ Ideal.span {D.π} := D.prime.maximalIdeal_eq ▸
    (IsLocalRing.mem_maximalIdeal _).mpr hn
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hf
  have hπ : IsLocalRing.residue V (D.loc.intMap D.π) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ← localUniformizer_span_eq_maximalIdeal D.loc D.π D.prime]
    exact Ideal.mem_span_singleton_self _
  have hbzero : IsLocalRing.residue V (D.loc.intMap f.b) = 0 := by
    rw [hb, map_mul, map_mul, hπ, zero_mul]
  intro h
  have he := congrArg (PowerSeries.coeff 1) h
  let : Algebra O V := D.loc.intMap.toAlgebra
  exact zero_ne_one (by simpa only [PowerSeries.coeff_map, series, FormalModule.coeff_one_act,
    RingHom.algebraMap_toAlgebra, hbzero, PowerSeries.coeff_one_X] using he)

private theorem principal_unit_residue_moves :
    (series D M (1 + D.π)).map (IsLocalRing.residue V) ≠ PowerSeries.X := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let r := IsLocalRing.residue V
  let : Algebra O k := (r.comp D.loc.intMap).toAlgebra
  let j : V →ₐ[O] k := { toRingHom := r, commutes' := fun _ ↦ rfl }
  let ρ := (completedAction D M).map j
  let G := (M.law.map (algebraMap (𝓞 H) V)).map r
  let s (b : O) : G.Point Unit := ⟨(ρ.act b).toPowerSeries, (ρ.act b).hasSubst⟩
  have hs (b : O) : (s b).val = (series D M b).map r := by
    show (ρ.act b).toPowerSeries = _
    rw [FormalModule.map_act, FormalGroupHom.map_toPowerSeries]
    rfl
  have hadd : s (1 + D.π) = s 1 + s D.π := Subtype.ext (ρ.act_add _ _)
  have h1 : (s 1).val = PowerSeries.X :=
    (congrArg FormalGroupHom.toPowerSeries ρ.act_one).trans (FormalGroupHom.id_toPowerSeries _)
  intro h
  have he : s (1 + D.π) = s 1 := Subtype.ext ((hs _).trans (h.trans h1.symm))
  have hz : s D.π = 0 := add_left_cancel (hadd.symm.trans (he.trans (add_zero _).symm))
  obtain ⟨u, _, hu, hseries⟩ := height_one D M
  have hpower : PowerSeries.subst (PowerSeries.X ^ D.q : PowerSeries k) u = 0 :=
    hseries.symm.trans ((hs _).symm.trans (congrArg Subtype.val hz))
  have hc := congrArg (PowerSeries.coeff D.q) hpower
  have hq : D.q ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one D.q_spec.1)
  rw [PowerSeries.coeff_subst_X_pow hq, ite_eq_left (dvd_refl _), Nat.div_self (Nat.pos_of_ne_zero hq),
    Algebra.algebraMap_self_apply, map_zero] at hc
  exact hu.ne_zero hc

end SpecialParameter

/-- Neither formal parameter identity can be witnessed by a zero parameter.
The same special test sees contraction, and a nontrivial unit acts on it. -/
theorem parameter_example (T : TowerParameter D.w M) :
    ∃ (u : D.units) (f : FormalPull M D a.localScalar) (h : FormalPull M D u.val)
      (ε η : (CompletedTower D.w.π (divisionStep D.w M))ˣ),
      let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
      let U := p.pb.x.toIntegralLocalTest
      u ≠ 1 ∧ t ≠ 0 ∧ f.φ t = t ^ D.q * ε.val ∧ h.φ t = t * η.val ∧
      f.φ t ≠ t ∧ h.φ t ≠ t ∧ Band T 2 U ∧ Band T (D.q * 2) (translate D a.localScalar⁻¹ U) ∧
      T.root U 0 ≠ 0 ∧ T.root (translate D a.localScalar U) 0 ≠ T.root U 0 := by
  let O := D.v.adicCompletionIntegers F
  have hunit : IsUnit (1 + D.π : O) := by
    have he : (1 + D.π : O) + (-D.π) = 1 := add_neg_cancel_right _ _
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one he).resolve_right (by
      rw [IsUnit.neg_iff]
      exact D.prime.not_isUnit)
  let u : D.units := ⟨Units.map O.subtype.toMonoidHom hunit.unit, ⟨hunit.unit, rfl⟩⟩
  have huval : (u.val : D.v.adicCompletion F) = ((1 + D.π : O) : D.v.adicCompletion F) :=
    congrArg Subtype.val hunit.unit_spec
  have hu : u ≠ 1 := by
    intro h
    have he : (1 + D.π : O) = 1 := Subtype.ext
      (huval.symm.trans (congrArg (fun t : D.units ↦ (t.val : D.v.adicCompletion F)) h))
    exact D.prime.ne_zero (add_left_cancel (he.trans (add_zero 1).symm))
  obtain ⟨f, ε, hf⟩ := uniformizer_parameter a T
  obtain ⟨h, η, hh⟩ := unit_parameter T u
  have hb : h.b = 1 + D.π := Subtype.ext (h.value.trans huval)
  have hm : (series D M h.b).map (IsLocalRing.residue _) ≠ PowerSeries.X := by
    rw [hb]
    exact principal_unit_residue_moves
  let W := p.pb.x.toIntegralLocalTest
  have hz : W.toV D.w.π = 0 :=
    (special_iff W).mp ⟨(barToS D).onTest p.pb.x, rfl⟩
  let : Nontrivial W.test.carrier :=
    (algebraMap W.test.carrier p.pb.Ω).domain_nontrivial
  have hW := ((band_limit T W).mpr hz) 2 (by decide)
  have hn := (T.punctured W).isUnit.ne_zero
  have hfne := formal_pull_special_detect T W hz f (uniformizer_residue_moves a f)
  have hhne := formal_pull_special_detect T W hz h hm
  have ht : T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X) ≠ 0 := by
    intro he
    exact hn ((congrArg (existsUnique_towerEvaluation D.w W).exists.choose he).trans (map_zero _))
  exact ⟨u, f, h, ε, η, hu, ht, hf, hh, hfne.1, hhne.1, hW, (band_image a T 2 (by decide) W).mp hW,
    hn, hfne.2⟩

section DiscreteParity

private def valuationOrder (v : HeightOneSpectrum (𝓞 F)) : Fˣ →* Multiplicative ℤ where
  toFun d := Multiplicative.ofAdd (adicOrd v (algebraMap F (v.adicCompletion F) d.val))
  map_one' := by
    simp only [Units.val_one, map_one, adicOrd, WithZero.log_one, neg_zero, ofAdd_zero]
  map_mul' d e := by
    have hn (u : Fˣ) : Valued.v (algebraMap F (v.adicCompletion F) u.val) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr u.ne_zero)
    rw [← ofAdd_add]
    simp only [adicOrd, Units.val_mul, map_mul]
    rw [WithZero.log_mul (hn d) (hn e), neg_add]

private def valuationParity (v : HeightOneSpectrum (𝓞 F)) : Fˣ →* ℤˣ :=
  (show Multiplicative ℤ →* ℤˣ from
    { toFun := fun n ↦ n.toAdd.negOnePow
      map_one' := Int.negOnePow_zero
      map_mul' := fun m n ↦ Int.negOnePow_add m.toAdd n.toAdd }).comp (valuationOrder v)

private def parityLevel (v : HeightOneSpectrum (𝓞 F)) :
    FiniteIndexNormalSubgroup (GrpCat.of Fˣ) :=
  FiniteIndexNormalSubgroup.ofSubgroup (valuationParity v).ker

private theorem mem_parityLevel (v : HeightOneSpectrum (𝓞 F)) (d : Fˣ) :
    d ∈ (parityLevel v).toSubgroup ↔
      Even (adicOrd v (algebraMap F (v.adicCompletion F) d.val)) :=
  Int.negOnePow_eq_one_iff _

private theorem parity_outside_continuous (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v) :
    ∃ δ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ),
      lambdaV F D.v δ = 1 ∧ δ.val (parityLevel v') ≠ 1 := by
  let E := D.v.adicCompletion F
  let P := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
  let N := parityLevel v'
  let S : Set Eˣ := {b | ∃ d : Fˣ, Units.map (algebraMap F E).toMonoidHom d = b ∧
    adicOrd v' (algebraMap F (v'.adicCompletion F) d.val) = 1}
  let U : Set P := {δ | δ.val N ≠ 1}
  have hU : IsClosed U := by
    let _ : TopologicalSpace (Fˣ ⧸ N.toSubgroup) := ⊥
    let _ : DiscreteTopology (Fˣ ⧸ N.toSubgroup) := ⟨rfl⟩
    have hcont : Continuous (fun δ : P ↦ δ.val N) :=
      (continuous_apply N).comp continuous_subtypeVal
    exact ((isOpen_discrete ({1} : Set (Fˣ ⧸ N.toSubgroup))).preimage hcont).isClosed_compl
  have himg : IsClosed (lambdaV F D.v '' U) :=
    (hU.isCompact.image (lambdaV F D.v).continuous).isClosed
  have hsub : eta Eˣ '' S ⊆ lambdaV F D.v '' U := by
    rintro _ ⟨b, ⟨d, rfl, hd⟩, rfl⟩
    refine ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) d, ?_, lambdaV_apply F D.v d⟩
    intro h
    have he := (mem_parityLevel v' d).mp (QuotientGroup.eq_one_iff d |>.mp h)
    rw [hd] at he
    exact (by decide : ¬ Even (1 : ℤ)) he
  have h1 : (1 : Hat Eˣ) ∈ closure (eta Eˣ '' S) := by
    rw [← map_one (eta Eˣ)]
    exact image_closure_subset_closure_image (continuous_eta Eˣ)
      ⟨1, other_prime_approximation D v' hv, rfl⟩
  obtain ⟨δ, hδ, hlocal⟩ := closure_minimal hsub himg h1
  exact ⟨δ, hlocal, hδ⟩

private theorem distinct_discrete_sheets {B : Base D} (z : Point M ⟨B, ⊤⟩)
    {N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)} (R : Regular M B N)
    {x : (fiber z).obj R.Y} {r s : Fˣ ⧸ N.toSubgroup}
    (hr : Sheet z R x r) (hs : Sheet z R x s) : r = s := by
  classical
  by_contra h
  let t := (R.split z.x).symm (Pi.single r (1 : z.x.test.carrier))
  have he := (hr t).symm.trans (hs t)
  simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
    map_one, map_zero] at he
  exact one_ne_zero he

end DiscreteParity

/-- At each of the five base points one discrete torsor has a moved
identity sheet, even for a loop invisible on every continuous cover. -/
theorem discontinuous_sheet (i : Locus) (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v) :
    ∃ (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) (R : Regular M (base A i) N)
      (x : (fiber (point p i)).obj R.Y) (γ : Aut (fiber (point p i))),
      (∀ d : Fˣ, d ∈ N.toSubgroup ↔ Even (adicOrd v' (algebraMap F (v'.adicCompletion F) d.val))) ∧
      Sheet (point p i) R x 1 ∧ γ.asIso.hom.app R.Y x ≠ x ∧
      rightPi (point p i) γ = 1 ∧ scalar (point p i) γ ≠ 1 ∧
      lambdaV F D.v (scalar (point p i) γ) = 1 := by
  let N := parityLevel v'
  obtain ⟨R⟩ := regular_nonempty M (base A i) N
  obtain ⟨x, hx, _⟩ := sheet_unique (point p i) R 1
  obtain ⟨δ, hδ, hN⟩ := parity_outside_continuous v' hv
  let m : middle p i := ⟨(1, δ), (mem_middle p i _).mpr ((map_one (thetaY p i)).trans hδ.symm)⟩
  let γ := (intergroup p i).symm m
  have hcoords : (rightPi (point p i) γ, scalar (point p i) γ) = (1, δ) :=
    (intergroup_apply p i γ).symm.trans (congrArg Subtype.val ((intergroup p i).apply_symm_apply m))
  have hscalar : scalar (point p i) γ = δ := congrArg Prod.snd hcoords
  let label (d : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)) :
      Fˣ ⧸ N.toSubgroup := d.val N
  refine ⟨N, R, x, γ, mem_parityLevel v', hx, ?_, congrArg Prod.fst hcoords, ?_, by rw [hscalar, hδ]⟩
  · intro he
    have hm : Sheet (point p i) R (γ.asIso.hom.app R.Y x)
        (label (scalar (point p i) γ) * 1) :=
      scalar_apply (point p i) R γ x 1 hx
    rw [he, hscalar, mul_one] at hm
    exact hN (distinct_discrete_sheets (point p i) R hm hx)
  · rw [hscalar]
    exact fun h ↦ hN (congrArg (fun d : ProfiniteGrp.ProfiniteCompletion.completion
      (GrpCat.of Fˣ) ↦ d.val N) h)

section UnitParity

private theorem odd_unit_in_open (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v)
    (S : Set D.units) (hS : IsOpen S) (h1 : 1 ∈ S) :
    ∃ u : gamma0 D, inclusion D u ∈ S ∧ valuationOrder v' u.val = Multiplicative.ofAdd 1 := by
  let E := D.v.adicCompletion F
  let V : Set Eˣ := Subtype.val '' S
  have hV : IsOpen V := D.density.2.2.1.isOpenMap_subtypeVal _ hS
  have hV1 : 1 ∈ V := ⟨1, h1, rfl⟩
  obtain ⟨b, ⟨r, hr, hrb⟩, d, hdb, hd⟩ :=
    mem_closure_iff.mp (other_prime_approximation D v' hv) V hV hV1
  let u : gamma0 D := ⟨d, by
    show Units.map (algebraMap F E).toMonoidHom d ∈ D.units
    rw [hdb, ← hrb]
    exact r.property⟩
  have he : inclusion D u = r := Subtype.ext (hdb.trans hrb.symm)
  exact ⟨u, he.symm ▸ hr, congrArg Multiplicative.ofAdd hd⟩

private def unitParity (D : Place g) (v' : HeightOneSpectrum (𝓞 F)) : Level D :=
  ⟨((valuationParity v').comp (gamma0 D).subtype).ker, inferInstance⟩

private theorem parity_refinement_closure (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v)
    (U : OpenSubgroup D.units) (N N' : Level D)
    (hN' : N'.group = U.toSubgroup.comap (inclusion D))
    (hN : N.group = N'.group ⊓ (unitParity D v').group) :
    L N = U.toSubgroup := by
  have hle : L N ≤ U.toSubgroup := by
    refine (N.group.map (inclusion D)).topologicalClosure_minimal ?_ U.isClosed
    rintro _ ⟨d, hd, rfl⟩
    rw [hN, hN'] at hd
    exact hd.1
  obtain ⟨u, hu, hodd⟩ := odd_unit_in_open v' hv (L N) (L_open N) (L N).one_mem
  have hu' : u ∈ N'.group := hN'.symm ▸ hle hu
  have hsign : valuationParity v' u.val = -1 := congrArg (fun (n : Multiplicative ℤ) ↦
    n.toAdd.negOnePow) hodd
  have hdense : (U : Set D.units) ∩ Set.range (inclusion D) ⊆ (L N : Set D.units) := by
    rintro _ ⟨hd, d, rfl⟩
    have hd' : d ∈ N'.group := hN'.symm ▸ hd
    rcases Int.units_eq_one_or (valuationParity v' d.val) with he | ho
    · exact delta_le N (hN.symm ▸ ⟨hd', he⟩)
    · have hm : d * u ∈ N.group := by
        rw [hN]
        refine ⟨N'.group.mul_mem hd' hu', ?_⟩
        show valuationParity v' (d.val * u.val) = 1
        rw [map_mul, ho, hsign]
        decide
      have hp : inclusion D (d * u) ∈ L N := delta_le N hm
      rw [map_mul] at hp
      exact ((L N).mul_mem_cancel_right hu).mp hp
  refine le_antisymm hle fun x hx ↦ ?_
  exact closure_minimal hdense ((N.group.map (inclusion D)).isClosed_topologicalClosure)
    ((inclusion_dense D).open_subset_closure_inter U.isOpen hx)

end UnitParity

section SignCovers

local notation "E" => D.v.adicCompletion F

private theorem sign_character (a : Generator D) (s : ℤˣ) :
    ∃ χ : Eˣ →ₜ* ℤˣ, χ a.localScalar = s ∧ ∀ u : D.units, χ u.val = 1 := by
  obtain ⟨e, he, _⟩ := local_decomposition a
  let sign : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun n ↦ s ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n ↦ zpow_add _ m.toAdd n.toAdd }
  let χ : Eˣ →ₜ* ℤˣ :=
    ⟨sign.comp ((MonoidHom.fst _ _).comp e.symm.toMulEquiv.toMonoidHom),
      (continuous_of_discreteTopology (f := sign)).comp (continuous_fst.comp e.symm.continuous)⟩
  have h (n : ℤ) (u : D.units) : χ (a.localScalar ^ n * u.val) = s ^ n := by
    have hh : e (Multiplicative.ofAdd n, u) = a.localScalar ^ n * u.val := he _ _
    rw [← hh]
    exact congrArg (fun t ↦ sign t.1) (e.symm_apply_apply _)
  refine ⟨χ, ?_, fun u ↦ ?_⟩
  · simpa only [zpow_one, OneMemClass.coe_one, mul_one] using h 1 1
  · simpa only [zpow_zero, one_mul] using h 0 u

variable {B : Base D} {G : Type} [Group G]

private def signPull {S T : UniformTateTest (𝓞 H)} (φ : S ⟶ T) (s : ℤˣ) :
    (ℤˣ → S.carrier) →+* (ℤˣ → T.carrier) :=
  RingHom.pi fun r ↦ φ.toRingHom.comp (Pi.evalRingHom _ (s * r))

private theorem signCartesian {Q : Presentation D} {U V : X M Q.base}
    (f : LocalCompletion.Arrow Q U V) (s : ℤˣ) :
    Cartesian (R := CommAlgCat.FiniteEtale.of _ (ℤˣ → U.test.carrier))
      (S := CommAlgCat.FiniteEtale.of _ (ℤˣ → V.test.carrier)) f (signPull f.φ s) := by
  let := f.φ.toRingHom.toAlgebra
  refine ⟨(Algebra.TensorProduct.piScalarRight U.test.carrier V.test.carrier
    V.test.carrier ℤˣ).trans (AlgEquiv.piCongrLeft' _ _ (Equiv.mulLeft s).symm), ?_⟩
  intro t
  funext r
  exact (Algebra.smul_def (t (s * r)) (1 : V.test.carrier)).trans (mul_one _)

private theorem signComp {S T V : UniformTateTest (𝓞 H)} (φ : S ⟶ T) (ψ : T ⟶ V)
    (s t : ℤˣ) :
    signPull (φ ≫ ψ) (s * t) = (signPull ψ t).comp (signPull φ s) := by
  apply RingHom.ext
  intro x
  funext r
  exact congrArg (fun i ↦ ψ.toRingHom (φ.toRingHom (x i))) (mul_assoc s t r)

variable (χ : (D.v.adicCompletion F)ˣ →* ℤˣ)

private def signCover (M : IntegralModel c) (a : Generator D) (B : Base D) :
    Cover M (cyclic a B) where
  alg U := CommAlgCat.FiniteEtale.of _ (ℤˣ → U.test.carrier)
  pull f := signPull f.φ (χ f.a)
  descent := {
    cartesian := fun f ↦ signCartesian f _
    identity := by
      intro U f ha hφ
      show signPull f.φ (χ f.a) = RingHom.id _
      rw [ha, map_one, hφ]
      apply RingHom.ext
      intro x
      funext r
      exact congrArg x (one_mul r)
    composition := by
      intro U V W f h j ha hφ
      show signPull j.φ (χ j.a) = (signPull h.φ (χ h.a)).comp (signPull f.φ (χ f.a))
      rw [ha, map_mul, hφ]
      exact signComp _ _ _ _
    continuous := by
      intro U S x
      let : DiscreteTopology (cyclic a B).scalars := cyclic_discrete a
      let := moduleTopology U.test.carrier (ℤˣ → U.test.carrier)
      exact continuous_of_discreteTopology }

-- χ controls the generator, and ψ lets a finite label act on the same two sheets.
private def signLift (q : G →* D.units) (ψ : G →* ℤˣ) :
    Lift (signCover χ M a B) q where
  pull u f := signPull f.arrow.φ (χ f.arrow.a * ψ u)
  cartesian u f := signCartesian f.arrow (χ f.arrow.a * ψ u)
  mul u v f h j ha hφ := by
    rw [ha, hφ, map_mul, map_mul, mul_mul_mul_comm]
    exact signComp _ _ _ _
  cyclicPull f h ha hφ := by
    rw [ha, hφ, map_one, mul_one]
    rfl

private theorem signContinuous {P : Type} [TopologicalSpace P]
    (U : UniformTateTest (𝓞 H)) (φ : P → (U ⟶ U)) (s : P → ℤˣ)
    (hc : ∀ b, Continuous (fun u ↦ (φ u).toRingHom b)) (hs : Continuous s)
    (x : ℤˣ → U.carrier) :
    letI := moduleTopology U.carrier (ℤˣ → U.carrier)
    Continuous (fun u ↦ signPull (φ u) (s u) x) := by
  have htop := (eq_moduleTopology U.carrier (ℤˣ → U.carrier)).symm
  rw [htop]
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro u
  refine (hc (x (s u * i))).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_discrete ({s u} : Set ℤˣ)).preimage hs).mem_nhds
      (Set.mem_singleton (s u))] with v hv
  exact congrArg (fun j ↦ (φ v).toRingHom (x (j * i))) (show s v = s u from hv)

private theorem signLift_continuous [TopologicalSpace G] (q : G →* D.units)
    (ψ : G →* ℤˣ) (hψ : Continuous ψ) (hχ : ∀ u : D.units, χ u.val = 1) :
    (signLift (M := M) (B := B) a χ q ψ).ContinuousAction := by
  intro U S f ha _ _ hc x
  refine signContinuous U.test (fun u ↦ (f u).arrow.φ)
    (fun u ↦ χ (f u).arrow.a * ψ u.val) hc ?_ x
  exact (hψ.comp continuous_subtypeVal).congr fun u ↦ by
    rw [ha, hχ, one_mul]
    rfl

private def signSwap (M : IntegralModel c) (a : Generator D) (B : Base D) :
    Aut (signCover χ M a B) := by
  let Y := signCover χ M a B
  let h : Y ⟶ Y :=
    ⟨fun U ↦ AlgHom.pi (fun i ↦ Pi.evalAlgHom _ (fun _ : ℤˣ ↦ U.test.carrier) (-i)), by
      intro U V f x
      funext i
      exact congrArg (fun j ↦ f.φ.toRingHom (x j)) (mul_neg (χ f.a) i)⟩
  have hh : h ≫ h = 𝟙 Y := by
    apply Cover.Hom.ext
    funext U
    exact AlgHom.ext fun x ↦ funext fun i ↦ congrArg x (neg_neg i)
  exact .of ⟨h, h, hh, hh⟩

private theorem signSwap_ne (U : X M B) [Nontrivial U.test.carrier] :
    signSwap χ M a B ≠ 1 := by
  intro he
  let x : ℤˣ → U.test.carrier := fun i ↦ if i = 1 then 1 else 0
  have h : x (-1) = x 1 :=
    congrArg (fun h : Aut (signCover χ M a B) ↦ h.asIso.hom.app U x 1) he
  simp only [x, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), ite_eq_left rfl, zero_ne_one] at h

private theorem signSwap_intertwines (q : G →* D.units) (ψ : G →* ℤˣ) :
    Intertwines (signLift (M := M) (B := B) a χ q ψ) (signLift a χ q ψ)
      (signSwap χ M a B).asIso.hom := by
  intro U V u f x
  funext i
  exact congrArg (fun j ↦ f.arrow.φ.toRingHom (x j)) (mul_neg (χ f.arrow.a * ψ u) i)

private theorem signRestricts (q : G →* D.units) :
    Restricts (signLift (M := M) (B := integral D) a χ q 1)
      (signLift (M := M) (B := special D) a χ q 1) := by
  intro X Z v r s ha hφ
  exact congrArg₂ signPull hφ.symm (congrArg (fun b ↦ χ b * (1 : ℤˣ)) ha.symm)

private theorem nontrivial_unit (D : Place g) : ∃ u : D.units, u ≠ 1 := by
  let u : D.units := ⟨-1, ⟨-1, by simp⟩⟩
  have hu : u ≠ 1 := by
    intro h
    have he : (-1 : (D.v.adicCompletion F)ˣ) = 1 := congrArg Subtype.val h
    have ho := local_minus_one_order D
    rw [he, map_one, orderOf_one] at ho
    exact (by decide : (1 : ℕ) ≠ 2) ho
  exact ⟨u, hu⟩

end SignCovers

section SignDescent

variable {B : Base D}
local notation "loc" => (Units.map (algebraMap F (D.v.adicCompletion F)) : Fˣ →* (D.v.adicCompletion F)ˣ)

-- Match the cyclic restriction and the discrete unit action at once.
private theorem signModel (Y : W M B) (χ : (D.v.adicCompletion F)ˣ →* ℤˣ)
    (ψ : gamma0 D →* ℤˣ) (halg : (signCover χ M a B).alg = Y.alg)
    (hp : ∀ {U V : X M B} (h : LocalCompletion.Arrow (Zv B) U V) (n : ℤ) (u : gamma0 D),
      h.a = a.localScalar ^ n * (inclusion D u).val →
      HEq (Y.pull h) (signPull h.φ (χ h.a * ψ u))) :
    cyclicCover a Y = signCover χ M a B ∧
    HEq (original a Y) (signLift (M := M) (B := B) a χ (inclusion D) ψ) := by
  have ht : cyclicCover a Y = signCover χ M a B := by
    apply cyclicCover_eq a Y _ halg
    intro U V f h ha hφ
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp f.allowed
    have hh : h.a = a.localScalar ^ n * (inclusion D 1).val := by
      rw [map_one, OneMemClass.coe_one, mul_one, hn, ha]
    have he := hp h n 1 hh
    rw [map_one, mul_one, ← ha, ← hφ] at he
    exact he.symm
  refine ⟨ht, ?_⟩
  have hr : ∀ {U V : X M B} (u : gamma0 D) (f : LiftArrow a (inclusion D) u U V),
      HEq ((original a Y).pull u f) (signPull f.arrow.φ (χ f.arrow.a * ψ u)) := by
    intro U V u f
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp f.allowed
    have he : f.arrow.a = a.localScalar ^ n * (inclusion D u).val := by
      rw [hn, inv_mul_cancel_right]
    let h : LocalCompletion.Arrow (Zv B) U V :=
      ⟨f.arrow.a, ⟨a.a ^ n * u.val, by rw [map_mul, map_zpow]; exact he.symm⟩,
        f.arrow.φ, f.arrow.coeff, f.arrow.point⟩
    exact (original_apply a Y u f h rfl rfl).trans (hp h n u he)
  generalize original a Y = ρ at hr ⊢
  generalize cyclicCover a Y = T at ht ρ
  subst T
  obtain ⟨r, rc, rm, ru⟩ := ρ
  have he : @r = @(signLift (M := M) (B := B) a χ (inclusion D) ψ).pull := by
    funext U V u f
    exact eq_of_heq (hr u f)
  cases he
  exact HEq.rfl

private def discreteSign (M : IntegralModel c) (B : Base D) (η : Fˣ →* ℤˣ) : W M B := by
  let d {U V : X M B} (f : LocalCompletion.Arrow (Zv B) U V) : Fˣ := f.allowed.choose
  have hd {U V : X M B} (f : LocalCompletion.Arrow (Zv B) U V) :
      loc (d f) = f.a := f.allowed.choose_spec
  have hinj : Function.Injective loc := Units.map_injective (RingHom.injective (algebraMap F (D.v.adicCompletion F)))
  refine { alg := fun U ↦ CommAlgCat.FiniteEtale.of _ (ℤˣ → U.test.carrier)
           pull := fun f ↦ signPull f.φ (η (d f))
           cartesian := fun f ↦ signCartesian f _
           identity := ?_
           composition := ?_ }
  · intro U f ha hφ
    have he : d f = 1 := hinj ((hd f).trans (ha.trans (map_one _).symm))
    rw [he, map_one, hφ]
    exact RingHom.ext fun x ↦ funext fun r ↦ congrArg x (one_mul r)
  · intro U V W f h j ha hφ
    have he : d j = d f * d h := hinj (by
      rw [map_mul, hd j, hd f, hd h, ha])
    rw [he, map_mul, hφ]
    exact signComp _ _ _ _

private theorem discreteSign_pull (η : Fˣ →* ℤˣ) {U V : X M B}
    (h : LocalCompletion.Arrow (Zv B) U V) (d : Fˣ) (hd : loc d = h.a) :
    (discreteSign M B η).pull h = signPull h.φ (η d) := by
  have he : h.allowed.choose = d := Units.map_injective
    (RingHom.injective (algebraMap F (D.v.adicCompletion F))) (h.allowed.choose_spec.trans hd.symm)
  exact congrArg (fun b ↦ signPull h.φ (η b)) he

private def signRegular (M : IntegralModel c) (B : Base D) (η : Fˣ →* ℤˣ)
    (hs : Function.Surjective η) :
    Regular M B (FiniteIndexNormalSubgroup.ofSubgroup η.ker) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective η hs
  refine ⟨discreteSign M B η, fun U ↦ AlgEquiv.piCongrLeft' _ _ e.toEquiv.symm, ?_⟩
  intro U V f d hd t r
  rw [discreteSign_pull η f d.d (congrArg LocalCompletion.Arrow.a hd)]
  exact congrArg (fun i ↦ f.φ.toRingHom ((t : ℤˣ → U.test.carrier) i)) (map_mul e (QuotientGroup.mk d.d) r).symm

private theorem discreteSign_model (M : IntegralModel c) (B : Base D) (η : Fˣ →* ℤˣ)
    (χ : (D.v.adicCompletion F)ˣ →* ℤˣ) (ha : χ a.localScalar = η a.a)
    (hu : ∀ u : D.units, χ u.val = 1) :
    cyclicCover a (discreteSign M B η) = signCover χ M a B ∧
    HEq (original a (discreteSign M B η))
      (signLift (M := M) (B := B) a χ (inclusion D) (η.comp (gamma0 D).subtype)) := by
  apply signModel a _ _ _ rfl
  intro U V h n u he
  have hd : loc (a.a ^ n * u.val) = h.a := by
    rw [map_mul, map_zpow]
    exact he.symm
  rw [discreteSign_pull η h _ hd, map_mul, map_zpow, he, map_mul, map_zpow, ha, hu, mul_one]
  exact HEq.rfl

variable (χ : (D.v.adicCompletion F)ˣ →* ℤˣ) (Δ : Level D) (e : J Δ ≃* ℤˣ)

private def labelSign : unitGroup Δ →* ℤˣ :=
  e.toMonoidHom.comp ((MonoidHom.snd D.units (J Δ)).comp (unitGroup Δ).subtype)

private theorem signFormula (hL : L Δ = ⊤) :
    UnitFormula (signLift (M := M) (B := B) a χ (inclusion D) (e.toMonoidHom.comp (modDelta Δ)))
      (signLift a χ (first Δ) (labelSign Δ e)) ⊤
      (signLift a χ (⊤ : OpenSubgroup D.units).toSubgroup.subtype 1) := by
  intro z u hu
  refine ⟨⟨z.val.1 * (inclusion D u)⁻¹, Subgroup.mem_top _⟩, rfl, ?_, ?_⟩
  · rw [hL]
    exact Subgroup.mem_top _
  intro X₁ X₂ X₃ f h j ha hφ
  show signPull j.arrow.φ (χ j.arrow.a * e z.val.2) =
    (signPull h.arrow.φ (χ h.arrow.a * e (modDelta Δ u))).comp
      (signPull f.arrow.φ (χ f.arrow.a * 1))
  rw [ha, hφ, hu, map_mul, mul_one, mul_assoc]
  exact signComp _ _ _ _

private theorem signMoves (hL : L Δ = ⊤) (U : X M B) [Nontrivial U.test.carrier] :
    ∃ (z : unitGroup Δ) (f : LiftArrow a (first Δ) z U U)
      (x : ((signCover χ M a B).alg U).obj),
      first Δ z = 1 ∧ z ≠ 1 ∧ f.arrow.a = 1 ∧ f.arrow.φ = 𝟙 U.test ∧
      (signLift a χ (first Δ) (labelSign Δ e)).pull z f x ≠ x := by
  let z : unitGroup Δ := ⟨(1, e.symm (-1)), by
    rw [mem_unitGroup]
    obtain ⟨u, hu⟩ : ∃ u, modDelta Δ u = e.symm (-1) := QuotientGroup.mk_surjective _
    dsimp only
    rw [← hu, changeLevel_apply, QuotientGroup.mk_one, eq_comm, QuotientGroup.eq_one_iff, hL]
    exact Subgroup.mem_top _⟩
  have hz : labelSign Δ e z = -1 := e.apply_symm_apply _
  have h1 : first Δ z = 1 := rfl
  obtain ⟨j, ha, hφ⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) U).1
  let f : LiftArrow a (first Δ) z U U := ⟨j, by
    rw [ha, h1, OneMemClass.coe_one, inv_one, mul_one]
    exact Subgroup.one_mem _⟩
  let x : ℤˣ → U.test.carrier := fun r ↦ if r = 1 then 1 else 0
  refine ⟨z, f, x, h1, ?_, ha, hφ, ?_⟩
  · intro he
    rw [he, map_one] at hz
    exact (by decide : (1 : ℤˣ) ≠ -1) hz
  · intro he
    have h : j.φ.toRingHom (x (χ j.a * labelSign Δ e z * 1)) = x 1 :=
      congrFun (show signPull j.φ (χ j.a * labelSign Δ e z) x = x from he) 1
    rw [ha, map_one, hz, one_mul, mul_one, hφ] at h
    exact zero_ne_one (α := U.test.carrier) (by
      simpa only [x, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), ite_eq_left rfl, map_zero] using h)

private theorem signActions (hL : L Δ = ⊤) (U : X M B) [Nontrivial U.test.carrier]
    (huχ : ∀ u : D.units, χ u.val = 1)
    (T : Cover M (cyclic a B)) (ρ : Lift T (inclusion D)) (ht : T = signCover χ M a B)
    (hr : HEq ρ (signLift (M := M) (B := B) a χ (inclusion D)
      (e.toMonoidHom.comp (modDelta Δ)))) :
    ∃ (τ : Lift T (⊤ : OpenSubgroup D.units).toSubgroup.subtype)
      (σ : Lift T (first Δ)) (h : Aut T) (z : unitGroup Δ)
      (f : LiftArrow a (first Δ) z U U) (x : (T.alg U).obj),
      τ.ContinuousAction ∧ σ.ContinuousAction ∧ ExtendsAction ρ σ ∧ UnitFormula ρ σ ⊤ τ ∧
      h ≠ 1 ∧ Intertwines σ σ h.asIso.hom ∧ Intertwines ρ ρ h.asIso.hom ∧
      first Δ z = 1 ∧ z ≠ 1 ∧ f.arrow.a = 1 ∧ f.arrow.φ = 𝟙 U.test ∧ σ.pull z f x ≠ x := by
  subst T
  obtain rfl := eq_of_heq hr
  obtain ⟨z, f, x, hz⟩ := signMoves a χ Δ e hL U
  have hc : Continuous (labelSign Δ e) :=
    (continuous_of_discreteTopology (f := e)).comp (continuous_snd.comp continuous_subtypeVal)
  refine ⟨signLift a χ _ 1, signLift a χ _ (labelSign Δ e), signSwap χ M a B, z, f, x,
    signLift_continuous a χ _ _ continuous_const huχ, signLift_continuous a χ _ _ hc huχ,
    ?_, signFormula a χ Δ e hL, signSwap_ne a χ U, signSwap_intertwines a χ _ _,
    signSwap_intertwines a χ _ _, hz⟩
  intro V W u f
  rfl

end SignDescent

/-- A two-sheeted torsor at a different prime supplies a dense, proper Δ.
A nonidentity element above the identity of Γ moves a section over the
identity test arrow. The same deck map intertwines both actions. -/
theorem unit_example (i : Locus) (hi : i = .geom ∨ i = .arith ∨ i = .closed)
    (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v) :
    ∃ (N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ)) (R : Regular M (base A i) N)
      (Δ : Level D) (U : OpenSubgroup D.units)
      (τ : Lift (cyclicCover a R.Y) U.toSubgroup.subtype)
      (σ : Lift (cyclicCover a R.Y) (first Δ))
      (h : Aut (cyclicCover a R.Y)) (z : unitGroup Δ)
      (f : LiftArrow a (first Δ) z (point p i).x (point p i).x)
      (x : ((cyclicCover a R.Y).alg (point p i).x).obj),
      (∀ d : Fˣ, d ∈ N.toSubgroup ↔ Even (adicOrd v' (algebraMap F (v'.adicCompletion F) d.val))) ∧
      (∀ u : gamma0 D, u ∈ Δ.group ↔ u.val ∈ N.toSubgroup) ∧
      Nat.card (J Δ) = 2 ∧ L Δ = ⊤ ∧ U = ⊤ ∧
      τ.ContinuousAction ∧ σ.ContinuousAction ∧ ExtendsAction (original a R.Y) σ ∧
      UnitFormula (original a R.Y) σ U τ ∧ occurs a Δ M (base A i) R.Y ∧
      atStage a Δ M A i R.Y ∧
      h ≠ 1 ∧ Intertwines σ σ h.asIso.hom ∧
      Intertwines (original a R.Y) (original a R.Y) h.asIso.hom ∧
      first Δ z = 1 ∧ z ≠ 1 ∧ f.arrow.a = 1 ∧ f.arrow.φ = 𝟙 (point p i).x.test ∧
      σ.pull z f x ≠ x := by
  let η := valuationParity v'
  let ψ := η.comp (gamma0 D).subtype
  obtain ⟨w, _, hw⟩ := odd_unit_in_open v' hv Set.univ isOpen_univ (Set.mem_univ 1)
  have hs : Function.Surjective ψ := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, map_one ψ⟩
    · exact ⟨w, congrArg (fun n : Multiplicative ℤ ↦ n.toAdd.negOnePow) hw⟩
  have hη : Function.Surjective η := fun s ↦
    let ⟨u, hu⟩ := hs s
    ⟨u.val, hu⟩
  let Δ := unitParity D v'
  let e : J Δ ≃* ℤˣ := QuotientGroup.quotientKerEquivOfSurjective ψ hs
  have hcard : Nat.card (J Δ) = 2 :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans Fintype.card_units_int)
  have hL : L Δ = ⊤ := by
    let N' : Level D := ⟨⊤, inferInstance⟩
    exact parity_refinement_closure v' hv ⊤ Δ N' (Subgroup.comap_top _).symm
      (top_inf_eq Δ.group).symm
  let R : Regular M (base A i) (parityLevel v') := signRegular M (base A i) η hη
  obtain ⟨χ, ha, hu⟩ := sign_character a (η a.a)
  obtain ⟨ht, hr⟩ := discreteSign_model a M (base A i) η χ.toMonoidHom ha hu
  let : Nontrivial (point p i).x.test.carrier :=
    (algebraMap (point p i).x.test.carrier (point p i).Ω).domain_nontrivial
  obtain ⟨τ, σ, h, z, f, x, hτ, hσ, he, hf, rest⟩ := signActions a χ.toMonoidHom Δ e hL
    (point p i).x hu (cyclicCover a R.Y) (original a R.Y) ht hr
  have ho : occurs a Δ M (base A i) R.Y := ⟨σ, hσ, he⟩
  refine ⟨parityLevel v', R, Δ, ⊤, τ, σ, h, z, f, x, mem_parityLevel v', fun _ ↦ Iff.rfl,
    hcard, hL, rfl, hτ, hσ, he, hf, ho, ?_, rest⟩
  rcases hi with rfl | rfl | rfl <;> exact ho

/-- The lift restrictions are simultaneously inhabited on a nontrivial
cyclic cover. A unit arrow and a generator arrow act on the same test family. -/
theorem restriction_example (M : IntegralModel c) :
    ∃ (T : Cover M (cyclic a (integral D))) (ρ : Lift T (inclusion D))
      (τ : Lift T (MonoidHom.id D.units))
      (σ : Lift (((cyclicMap a).restrict M).obj T) (inclusion D))
      (ν : Lift (((cyclicMap a).restrict M).obj T) (MonoidHom.id D.units))
      (U : X M (special D)) (u : D.units)
      (f : LocalCompletion.Arrow (cyclic a (special D)) (shift u U) (shift u U)),
      Restricts ρ σ ∧ Restricts τ ν ∧ τ.ContinuousAction ∧ ν.ContinuousAction ∧ u ≠ 1 ∧
      f.a = a.localScalar ∧ Nontrivial (T.alg ((cyclicMap a).onTest U)).obj ∧
      (∃ x : ((((cyclicMap a).restrict M).obj T).alg (shift u U)).obj,
        x ≠ 0 ∧ x ≠ 1 ∧ x * x = x ∧ (((cyclicMap a).restrict M).obj T).pull f x = 1 - x) ∧
      (∃ h : Aut T, h ≠ 1 ∧ Intertwines τ τ h.asIso.hom) := by
  obtain ⟨χ, hχ, huχ⟩ := sign_character a (-1)
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨_, U, _, hfield, _, _, _, hinit, _⟩ := special_point (D := D) T
  let : Nontrivial U.test.carrier := hfield.nontrivial
  obtain ⟨u, hu⟩ := nontrivial_unit D
  let V : X M (special D) := { U with pt := (translate D a.localScalar U.toIntegralLocalTest).pt }
  obtain ⟨j, _, _⟩ := hinit V
  have hj : j.a = 1 := j.allowed
  have hpt : U.pt.map j.φ = V.pt := by
    obtain ⟨k, hk, hφ⟩ := (arrow_laws (Q := ⟨special D, ⊥⟩) V).1
    have he := k.point
    rw [hφ, PuncturedTowerPoint.map_id, hk] at he
    have hp := j.point
    rw [hj] at hp
    exact hp.trans he.symm
  let f : LocalCompletion.Arrow (cyclic a (special D)) U U :=
    ⟨a.localScalar, Subgroup.mem_zpowers _, j.φ, j.coeff, hpt⟩
  let W := (cyclicMap a).onTest U
  let : Nontrivial W.test.carrier := hfield.nontrivial
  let Y := signCover χ.toMonoidHom M a (integral D)
  let q := MonoidHom.id D.units
  refine ⟨Y, signLift a χ.toMonoidHom (inclusion D) 1, signLift a χ.toMonoidHom q 1,
    signLift (M := M) (B := special D) a χ.toMonoidHom (inclusion D) 1,
    signLift (M := M) (B := special D) a χ.toMonoidHom q 1, U, u,
    shiftArrow a u f, signRestricts a _ _, signRestricts a _ _,
    signLift_continuous a _ q 1 continuous_const huχ,
    signLift_continuous (M := M) (B := special D) a _ q 1 continuous_const huχ, hu, rfl, ?_, ?_,
    signSwap χ.toMonoidHom M a (integral D), signSwap_ne a _ W, signSwap_intertwines a _ q 1⟩
  · exact inferInstanceAs (Nontrivial (ℤˣ → U.test.carrier))
  · let x : ℤˣ → U.test.carrier := fun i ↦ if i = 1 then 1 else 0
    have hx0 : x ≠ 0 := fun h ↦ (one_ne_zero : (1 : U.test.carrier) ≠ 0) (congrFun h 1)
    have hx1 : x ≠ 1 := by
      intro h
      have he : x (-1) = 1 := congrFun h (-1)
      simp only [x, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), zero_ne_one] at he
    refine ⟨x, hx0, hx1, ?_, ?_⟩
    · funext i
      show x i * x i = x i
      simp only [x]
      split <;> simp
    · funext i
      show j.φ.toRingHom (x (χ a.localScalar * i)) = 1 - x i
      rw [hχ]
      rcases Int.units_eq_one_or i with rfl | rfl <;>
        simp [x, (by decide : (-1 : ℤˣ) ≠ 1)]

section ContinuousSign

variable {B : Base D} (χ : (D.v.adicCompletion F)ˣ →ₜ* ℤˣ)

-- The local character acts on the same two sheets for every base.
private def fullSign (M : IntegralModel c) (B : Base D) : Cover M ⟨B, ⊤⟩ where
  alg U := CommAlgCat.FiniteEtale.of _ (ℤˣ → U.test.carrier)
  pull f := signPull f.φ (χ f.a)
  descent := {
    cartesian := fun f ↦ signCartesian f _
    identity := by
      intro U f ha hφ
      show signPull f.φ (χ f.a) = RingHom.id _
      rw [ha, map_one, hφ]
      exact RingHom.ext fun x ↦ funext fun r ↦ congrArg x (one_mul r)
    composition := by
      intro U V W f h j ha hφ
      show signPull j.φ (χ j.a) = (signPull h.φ (χ h.a)).comp (signPull f.φ (χ f.a))
      rw [ha, map_mul, hφ]
      exact signComp _ _ _ _
    continuous := by
      intro U S x
      refine signContinuous U.test (fun u ↦ (S.act u).φ) (fun u ↦ χ (S.act u).a) S.continuous ?_ x
      exact (χ.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).congr
        fun u ↦ congrArg χ (S.scalar u).symm }

private theorem fullSign_occurs (M : IntegralModel c) (B : Base D)
    (hu : ∀ u : D.units, χ u.val = 1) (N : Level D) :
    occurs a N M B ((right M B).obj (fullSign χ M B)) := by
  let Y := (right M B).obj (fullSign χ M B)
  have hp {U V : X M B} (h : LocalCompletion.Arrow (Zv B) U V) (_ : ℤ) (_ : gamma0 D) :
      HEq (Y.pull h) (signPull h.φ (χ h.a * 1)) := by
    rw [mul_one]
    exact HEq.rfl
  obtain ⟨ht, hr⟩ := signModel a Y χ.toMonoidHom 1 rfl (fun h n u _ ↦ hp h n u)
  show ∃ σ : Lift (cyclicCover a Y) (first N),
    σ.ContinuousAction ∧ ExtendsAction (original a Y) σ
  generalize original a Y = ρ at hr ⊢
  generalize cyclicCover a Y = T at ht ρ
  subst T
  obtain rfl := eq_of_heq hr
  exact ⟨signLift a χ.toMonoidHom (first N) 1,
    signLift_continuous a _ _ _ continuous_const hu, fun _ _ ↦ rfl⟩

private theorem fullSign_moves (z : Point M ⟨B, ⊤⟩) (ha : χ a.localScalar = -1)
    (γ : Aut (fiber z))
    (hγ : scalar z γ = ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a.a) :
    ∃ x : z.fiber.obj (fullSign χ M B),
      (rightPi z γ).asIso.hom.app (fullSign χ M B) x ≠ x := by
  let η := χ.toMonoidHom.comp (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom)
  have hs : Function.Surjective η := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, map_one η⟩
    · exact ⟨a.a, ha⟩
  let N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ) := .ofSubgroup η.ker
  let e := QuotientGroup.quotientKerEquivOfSurjective η hs
  let Y := fullSign χ M B
  let R : Regular M B N :=
    ⟨(right M B).obj Y, fun U ↦ AlgEquiv.piCongrLeft' U.test.carrier
      (fun _ : ℤˣ ↦ U.test.carrier) e.toEquiv.symm, by
      intro U V f d hd t r
      have he : η d.d = χ f.a := congrArg χ (congrArg LocalCompletion.Arrow.a hd)
      have he' : e (QuotientGroup.mk d.d * r) = χ f.a * e r :=
        (map_mul e _ _).trans (congrArg (· * e r) he)
      exact congrArg (fun i ↦ f.φ.toRingHom ((t : ℤˣ → U.test.carrier) i)) he'.symm⟩
  obtain ⟨x, hx, _⟩ := sheet_unique z R 1
  refine ⟨x, ?_⟩
  intro hfix
  have he : (rightPi z γ).asIso.hom.app Y x = γ.asIso.hom.app R.Y x :=
    congrArg (fun σ : Aut z.fiber ↦ σ.asIso.hom.app Y x)
      (induced_apply (Ψ := fiber z) (right M B) (Iso.refl z.fiber) γ)
  let label (d : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)) :
      Fˣ ⧸ N.toSubgroup := d.val N
  have hm : Sheet z R (γ.asIso.hom.app R.Y x) (label (scalar z γ) * 1) :=
    scalar_apply z R γ x 1 hx
  rw [he.symm.trans hfix, hγ, mul_one] at hm
  have hmem : a.a ∈ η.ker := (QuotientGroup.eq_one_iff a.a).mp (distinct_discrete_sheets z R hm hx)
  exact (by decide : (-1 : ℤˣ) ≠ 1) (ha.symm.trans hmem)

end ContinuousSign

/-- All five bases see a nontrivial continuous action of the valuation
quotient, already present at every unit stage. The same point and
scalar are used before and after forgetting continuity. -/
theorem all_stages_example (i : Locus) :
    ∃ (Y : Cover M ⟨base A i, ⊤⟩) (γ : Aut (fiber (point p i)))
      (x : (point p i).fiber.obj Y),
      (∀ N : Level D, atStage a N M A i ((right M (base A i)).obj Y)) ∧
      scalar (point p i) γ = ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a.a ∧
      (rightPi (point p i) γ).asIso.hom.app Y x ≠ x ∧
      thetaY p i (rightPi (point p i) γ) ≠ 1 := by
  obtain ⟨χ, ha, hu⟩ := sign_character a (-1)
  obtain ⟨w⟩ := reduction_nonempty D
  let d := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) a.a
  have him : (1, d) ∈ Set.range (leftPi w p i) := by
    rw [left_image]
    exact ⟨⟨1, map_one _⟩, Set.mem_univ _⟩
  obtain ⟨γ, hγ⟩ := him
  have hs : scalar (point p i) γ = d := congrArg Prod.snd hγ
  obtain ⟨x, hx⟩ := fullSign_moves a χ (point p i) ha γ hs
  refine ⟨fullSign χ M (base A i), γ, x, ?_, hs, hx, ?_⟩
  · intro N
    cases i <;> exact fullSign_occurs a χ M _ hu N
  · rw [compatibility, hs, lambdaV_apply]
    intro he
    have h := lift_eta χ a.localScalar
    have h1 : eta (D.v.adicCompletion F)ˣ a.localScalar = 1 := he
    rw [h1, map_one, ha] at h
    exact (by decide : (1 : ℤˣ) ≠ -1) h

section MixedStage

private theorem thetaY_surjective (p : Points M A) (i : Locus) :
    Function.Surjective (thetaY p i) := by
  intro b
  obtain ⟨τ, hτ⟩ := thetaC_surjective p b
  have hs := congrArg (fun f : Aut p.pc.fiber →ₜ* Aut p.s ↦ f τ) p.specialization_square
  have hs' : p.specialize (p.fromC τ) = p.fromBar (p.geometricSpecialize τ) := hs
  have ht : p.fromS (p.fromBar (p.geometricSpecialize τ)) = p.fromη (p.fromC τ) :=
    (congrArg p.fromS hs'.symm).trans (p.specialize_spec _)
  cases i with
  | geom => exact ⟨τ, hτ⟩
  | arith => exact ⟨p.fromC τ, hτ⟩
  | disc => exact ⟨p.fromη (p.fromC τ), hτ⟩
  | closed =>
    refine ⟨p.specialize (p.fromC τ), ?_⟩
    show theta p (p.fromS (p.specialize (p.fromC τ))) = b
    rw [p.specialize_spec]
    exact hτ
  | bar =>
    refine ⟨p.geometricSpecialize τ, ?_⟩
    show theta p (p.fromS (p.fromBar (p.geometricSpecialize τ))) = b
    rw [ht]
    exact hτ

private theorem mixed_levels (v' : HeightOneSpectrum (𝓞 F)) (hv : v' ≠ D.v) :
    ∃ (N N' : Level D) (h : N.group ≤ N'.group) (u : gamma0 D),
      N.group ≠ N'.group ∧ (changeLevel N).ker ≠ ⊥ ∧
      changeLevel N (modDelta N u) ^ 2 ≠ 1 ∧ transition h (modDelta N u) ≠ 1 ∧
      unitDiagonal N u ≠ 1 ∧ inclusion D u ≠ 1 := by
  obtain ⟨u, _, hu⟩ := odd_unit_in_open v' hv Set.univ isOpen_univ (Set.mem_univ 1)
  have hinj : Function.Injective (inclusion D) := fun x y h ↦ Subtype.ext
    (Units.map_injective (RingHom.injective (algebraMap F (D.v.adicCompletion F)))
      (congrArg Subtype.val h))
  have hu2 : inclusion D u ^ 2 ≠ 1 := by
    intro h
    have he : u ^ 2 = 1 := hinj ((map_pow (inclusion D) u 2).trans
      (h.trans (map_one (inclusion D)).symm))
    let χ := (valuationOrder v').comp (gamma0 D).subtype
    have hχ : χ u = Multiplicative.ofAdd 1 := hu
    have hp := congrArg (fun x ↦ χ x) he
    rw [map_pow χ, hχ, map_one χ] at hp
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1) hp
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean ({inclusion D u ^ 2}ᶜ : Set D.units)
    (isOpen_compl_singleton.mem_nhds (by exact hu2.symm))
  have huU : inclusion D u ∉ U := fun h ↦ hU (U.toSubgroup.pow_mem h 2) rfl
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N' : Level D := ⟨U.toSubgroup.comap (inclusion D), inferInstance⟩
  let N : Level D := ⟨N'.group ⊓ (unitParity D v').group, inferInstance⟩
  have hL : L N = U.toSubgroup := parity_refinement_closure v' hv U N N' rfl rfl
  obtain ⟨w, hw, hwod⟩ := odd_unit_in_open v' hv U U.isOpen U.one_mem
  have hws : valuationParity v' w.val = -1 :=
    congrArg (fun (n : Multiplicative ℤ) ↦ n.toAdd.negOnePow) hwod
  have hwN : w ∉ N.group := fun h ↦ (by decide : (-1 : ℤˣ) ≠ 1)
    (hws.symm.trans (show w ∈ (unitParity D v').group from h.2))
  have hu1 : inclusion D u ≠ 1 := fun h ↦ huU (h ▸ U.one_mem)
  refine ⟨N, N', inf_le_left, u, fun h ↦ hwN (h.symm ▸ hw), ?_, ?_, ?_,
    fun h ↦ hu1 (congrArg (fun z : unitGroup N ↦ z.val.1) h), hu1⟩
  · intro hker
    have hwker : modDelta N w ∈ (changeLevel N).ker := by
      rw [MonoidHom.mem_ker, changeLevel_apply, QuotientGroup.eq_one_iff, hL]
      exact hw
    exact hwN ((QuotientGroup.eq_one_iff w).mp (Subgroup.mem_bot.mp (hker ▸ hwker)))
  · rw [changeLevel_apply]
    intro he
    have hpow : (QuotientGroup.mk (inclusion D u ^ 2) : D.units ⧸ L N) = 1 :=
      (map_pow (QuotientGroup.mk' (L N)) (inclusion D u) 2).trans he
    have hmem := (QuotientGroup.eq_one_iff (inclusion D u ^ 2)).mp hpow
    rw [hL] at hmem
    exact hU hmem rfl
  · intro h
    exact huU ((QuotientGroup.eq_one_iff u).mp h)

end MixedStage

/-- A mixed stage with both a continuous finite quotient and an additional
discontinuous label. Both survive in the projective system. -/
theorem stage_example (i : Locus) :
    ∃ (N N' : Level D) (h : N.group ≤ N'.group) (u : gamma0 D)
      (x : unitLimit a p i) (y : coherent a p i) (γ : Aut (fiber (point p i))),
      N.group ≠ N'.group ∧ (changeLevel N).ker ≠ ⊥ ∧
      changeLevel N (modDelta N u) ^ 2 ≠ 1 ∧ transition h (modDelta N u) ≠ 1 ∧
      unitDiagonal N u ≠ 1 ∧ inclusion D u ≠ 1 ∧
      onSheets a N p i (1, modDelta N u) 1 ≠ changeLevel N (modDelta N u) ∧
      torsorCharacter a N p i x.val.1 = changeLevel N (modDelta N u) ∧
      (∀ Δ, (y.val Δ).val = (x.val.1, reduceUnits Δ x.val.2)) ∧
      x.val.1 = rightPi (point p i) γ ∧ x.val.2 = globalUnits a (scalar (point p i) γ) ∧
      unitMap D x.val.2 = localUnits a (thetaY p i x.val.1) ∧
      reduceUnits N x.val.2 = modDelta N u := by
  obtain ⟨v', hv⟩ := exists_ne D.v
  obtain ⟨N, N', h, u, hne, hker, hsq, htrans, hdiag, hunit⟩ := mixed_levels v' hv
  let d := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ) u.val
  let uhat := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (gamma0 D)) u
  obtain ⟨β, hβ⟩ := thetaY_surjective p i (lambdaV F D.v d)
  let m : middle p i := ⟨(β, d), (mem_middle p i _).mpr hβ⟩
  let γ := (intergroup p i).symm m
  have hcoords : (rightPi (point p i) γ, scalar (point p i) γ) = (β, d) :=
    (intergroup_apply p i γ).symm.trans (congrArg Subtype.val ((intergroup p i).apply_symm_apply m))
  have hright : rightPi (point p i) γ = β := congrArg Prod.fst hcoords
  have hscalar : scalar (point p i) γ = d := congrArg Prod.snd hcoords
  have hglob : globalUnits a d = uhat := by
    simpa only [zpow_zero, one_mul] using globalUnits_apply a 0 u
  have hmatch : unitMap D uhat = localUnits a (thetaY p i β) := by
    rw [hβ, units_compatible, hglob]
  let x : unitLimit a p i := ⟨(β, uhat), hmatch.symm⟩
  obtain ⟨e, he, _⟩ := inverse_limit a p i
  refine ⟨N, N', h, u, x, e x, γ, hne, hker, hsq, htrans, hdiag, hunit, ?_, ?_, he x,
    hright.symm, (congrArg (globalUnits a) hscalar |>.trans hglob).symm, hmatch,
    reduceUnits_apply N u⟩
  · show torsorCharacter a N p i 1 * 1 * (changeLevel N (modDelta N u))⁻¹ ≠
      changeLevel N (modDelta N u)
    rw [map_one, one_mul, one_mul]
    intro hh
    let r := changeLevel N (modDelta N u)
    exact hsq ((pow_two r).trans ((congrArg (· * r) hh.symm).trans (inv_mul_cancel r)))
  · show QuotientGroup.mk (localUnits a (thetaY p i β)) = changeLevel N (modDelta N u)
    rw [← hmatch, unitMap_apply, changeLevel_apply]

end Masullo.PartIV.Chapter1.IntermediateQuotient
