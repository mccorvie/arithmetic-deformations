module

public import Masullo.PartIV.Chapter1.GluingFamily
import Masullo.PartIV.Chapter1.GluingSequence_Imports

/-! Complete IV.1.5.1 (2026-12-13), sequences on a single test and cofinite reductions (p. 388). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

/-- Realize an admissible family with the indicated members definitionally.
All three conditions are transported along the same equality. -/
@[expose] def AdmissibleFamily.realize (m : ℕ → TestOverX M)
    (h : ∃ A : AdmissibleFamily M ρ, A.member = m) : AdmissibleFamily M ρ where
  hρ₀ := h.choose.hρ₀
  hρ₁ := h.choose.hρ₁
  member := m
  isUnit_h := by rw [← h.choose_spec]; exact h.choose.isUnit_h
  cond_a := by rw [← h.choose_spec]; exact h.choose.cond_a
  cond_b := by rw [← h.choose_spec]; exact h.choose.cond_b

/-- Paper: Complete Lemma IV.1.5.1.1 (iv:compat), p. 388. The hypotheses
on a sequence on one test. Topological nilpotence is part of U.pt. -/
structure Approach (U : TestOverX M) (ρ : ℝ) where
  pos : 0 < ρ
  lt : ρ < 1
  unit : IsUnit (U.pt.coord 1)
  x : ℕ → RankOneSpectrum U.test (U.pt.coord 1) ρ
  vertical : ∀ i, ¬ IsHorizontal (x i)
  constants : ∀ b : 𝓞 H, b ≠ 0 →
    Tendsto (fun i ↦ (x i).seminorm (U.test.algebraMapB b)) cofinite (𝓝 1)

namespace Approach

variable {U : TestOverX M} (X : Approach U ρ)

/-- Paper: Complete IV.1.5.1, p. 388. The fixed coordinate estimate
comes from topological nilpotence on U, uniformly in the points. -/
theorem coord_bound (n : ℕ+) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, (X.x i).seminorm (U.pt.coord n) ≤ ρ ^ δ := by
  obtain ⟨h, hh⟩ := X.unit
  have ht : Tendsto (fun k : ℕ ↦ (↑h⁻¹ : U.test.carrier) * U.pt.coord n ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (U.pt.isTopologicallyNilpotent n).const_mul (↑h⁻¹ : U.test.carrier)
  obtain ⟨k, hk, hk₀⟩ := ((ht.eventually_mem (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₀
  have hkR : 0 < (k : ℝ) := zero_lt_one.trans_le hk₁
  refine ⟨(k : ℝ)⁻¹, inv_pos.mpr hkR, inv_le_one_of_one_le₀ hk₁, fun i ↦ ?_⟩
  let x := X.x i
  have he : U.pt.coord n ^ k = U.pt.coord 1 * ((↑h⁻¹ : U.test.carrier) * U.pt.coord n ^ k) := by
    rw [← hh, ← mul_assoc, Units.mul_inv, one_mul]
  have hp : x.seminorm (U.pt.coord n) ^ k ≤ ρ := by
    rw [← map_pow, he, map_mul, x.normalized]
    exact mul_le_of_le_one_right X.pos.le (x.le_one_on_plus _ hk)
  have hr := Real.rpow_le_rpow (pow_nonneg (apply_nonneg x.seminorm _) k) hp (inv_nonneg.mpr hkR.le)
  rwa [Real.pow_rpow_inv_natCast (apply_nonneg x.seminorm _) (Nat.ne_of_gt hk₀)] at hr

section

/-- The normalization fixes the power relating two absolute values with the same unit ball. -/
private theorem fieldNorm_eq {K : Type u} [NormedField K] {t : K} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (ht : ‖t‖ = r) (q : MulRingSeminorm K) (hq : q t = r)
    (hplus : ∀ b : K, ‖b‖ ≤ 1 → q b ≤ 1) (a : K) : q a = ‖a‖ := by
  let v := NormedField.toAbsoluteValue K
  let w : AbsoluteValue K ℝ :=
    (⟨q, fun b hb ↦ by
      by_contra h
      have he := map_mul q b b⁻¹
      have hb' : q b = 0 := hb
      rw [mul_inv_cancel₀ h, map_one, hb', zero_mul] at he
      exact one_ne_zero he⟩ : MulRingNorm K).toAbsoluteValue
  have hv : v.IsNontrivial := ⟨t, norm_pos_iff.mp (ht.symm ▸ hr), ht.trans_ne hr'.ne⟩
  have hvw : v.IsEquiv w := AbsoluteValue.isEquiv_of_lt_one_imp hv fun b hb ↦ by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hb
    have hle := hplus (b ^ n / t) (by rw [norm_div, norm_pow, ht, div_le_one hr]; exact hn.le)
    rw [map_div₀, map_pow, hq, div_le_one hr] at hle
    exact lt_of_not_ge fun hge ↦ hr'.not_ge ((one_le_pow₀ hge).trans hle)
  obtain ⟨d, _, hd⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hvw
  have htd : ‖t‖ ^ d = q t := congrFun hd t
  rw [ht, hq] at htd
  have hd₁ := (Real.rpow_right_inj hr hr'.ne).mp (htd.trans (Real.rpow_one r).symm)
  have had : ‖a‖ ^ d = q a := congrFun hd a
  rw [hd₁, Real.rpow_one] at had
  exact had.symm

private theorem approachCoord (i : ℕ) (n : ℕ+) :
    (U.atRankOne (X.x i) X.pos X.lt).pt.coord n = (X.x i).residueMap (U.pt.coord n) :=
  (PuncturedTowerPoint.map_coord ((X.x i).residueFieldTestHom X.pos X.lt) U.pt n).trans
    (RingHom.congr_fun ((X.x i).residueFieldTestHom_toRingHom X.pos X.lt) _)

private theorem approachSpectralNorm (i : ℕ) (a : (X.x i).CompletedResidueField) :
    let V := U.atRankOne (X.x i) X.pos X.lt
    normalizedSpectralNorm V.test (V.pt.coord 1) ρ a = ‖a‖ := by
  let x := X.x i
  let V := U.atRankOne x X.pos X.lt
  let t := V.pt.coord 1
  let tK : x.CompletedResidueField := t
  have ht : ‖tK‖ = ρ :=
    (congrArg (norm : x.CompletedResidueField → ℝ) (approachCoord X i 1)).trans
      ((x.norm_residueMap _).trans x.normalized)
  have hunit : IsUnit t := by
    show IsUnit ((U.atRankOne (X.x i) X.pos X.lt).pt.coord 1)
    rw [approachCoord X i 1]
    exact X.unit.map x.residueMap
  have he (z : RankOneSpectrum V.test t ρ) : z.seminorm a = ‖a‖ :=
    fieldNorm_eq (K := x.CompletedResidueField) X.pos X.lt ht z.seminorm z.normalized
      (fun b hb ↦ z.le_one_on_plus b hb) a
  have hne : Nonempty (RankOneSpectrum V.test t ρ) := by
    by_contra! h
    have : IsEmpty (RankOneSpectrum V.test t ρ) := h
    have hz := (normalizedSpectralNorm_spec V.test t hunit (V.pt.isTopologicallyNilpotent 1)
      ρ X.pos X.lt).2.2.2.2.2.2.1 (1 : V.test.carrier)
    exact (one_ne_zero (α := x.CompletedResidueField)) (hz.mp (by
      show sSup (Set.range fun z : RankOneSpectrum V.test t ρ ↦ z.seminorm 1) = 0
      rw [Set.range_eq_empty, Real.sSup_empty]))
  have hrange : Set.range (fun z : RankOneSpectrum V.test t ρ ↦ z.seminorm a) = {‖a‖} := by
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact Set.mem_singleton_iff.mpr (he z)
    · intro hb
      obtain ⟨y⟩ := hne
      exact ⟨y, (he y).trans (Set.mem_singleton_iff.mp hb).symm⟩
  calc
    normalizedSpectralNorm V.test t ρ a = sSup (Set.range fun z : RankOneSpectrum V.test t ρ ↦
      z.seminorm a) := rfl
    _ = ‖a‖ := hrange ▸ csSup_singleton ‖a‖

end

/-- Paper: Complete IV.1.5.1, p. 388. Nonzero constants are eventually
units, with reciprocal norms tending to one, even for special points. -/
theorem admissible :
    ∃ A : AdmissibleFamily M ρ, A.member = fun i ↦ U.atRankOne (X.x i) X.pos X.lt := by
  let V (i : ℕ) := U.atRankOne (X.x i) X.pos X.lt
  have hnorm (i : ℕ) (a : (X.x i).CompletedResidueField) :
      normalizedSpectralNorm (V i).test ((V i).pt.coord 1) ρ a = ‖a‖ := approachSpectralNorm X i a
  refine ⟨⟨X.pos, X.lt, V, fun i ↦ ?_, fun b hb ↦ ?_, fun n ↦ ?_⟩, rfl⟩
  · exact (approachCoord X i 1).symm ▸ X.unit.map (X.x i).residueMap
  · have ht : Tendsto (fun i ↦ ‖(X.x i).residueMap (U.test.algebraMapB b)‖) cofinite (𝓝 1) :=
      (X.constants b hb).congr fun i ↦ ((X.x i).norm_residueMap _).symm
    refine ⟨?_, ht.congr (fun i ↦ (hnorm i _).symm), ?_⟩
    · filter_upwards [ht.eventually (Ioi_mem_nhds zero_lt_one)] with i hi
      exact isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hi)
    · have hinv (i : ℕ) :
          normalizedSpectralNorm (V i).test ((V i).pt.coord 1) ρ
            (Ring.inverse ((V i).test.algebraMapB b)) =
          ‖(X.x i).residueMap (U.test.algebraMapB b)‖⁻¹ := by
        let a : (X.x i).CompletedResidueField := (X.x i).residueMap (U.test.algebraMapB b)
        have ha := congrArg (norm : (X.x i).CompletedResidueField → ℝ) (Ring.inverse_eq_inv a)
        exact (hnorm i _).trans (ha.trans (norm_inv a))
      simpa only [inv_one] using (ht.inv₀ one_ne_zero).congr (fun i ↦ (hinv i).symm)
  · obtain ⟨δ, hδ, _, hn⟩ := X.coord_bound n
    refine ⟨ρ ^ δ, Real.rpow_lt_one X.pos.le X.lt hδ, fun i ↦ ?_⟩
    have he := congrArg (norm : (X.x i).CompletedResidueField → ℝ) (approachCoord X i n)
    exact ((hnorm i _).trans (he.trans ((X.x i).norm_residueMap _))).trans_le (hn i)

/-- Paper: Complete IV.1.5.1, p. 388. The completed residue field family. -/
@[expose] def family : AdmissibleFamily M ρ :=
  .realize (fun i ↦ U.atRankOne (X.x i) X.pos X.lt) X.admissible

/-- Paper: Complete IV.1.5.1, p. 388. Normalizing the residue field preserves the original seminorm. -/
theorem memberNorm (i : ℕ) (a : U.test.carrier) :
    X.family.memberNorm i ((X.x i).residueMap a) = (X.x i).seminorm a :=
  (approachSpectralNorm X i _).trans ((X.x i).norm_residueMap a)

/-- Paper: Complete IV.1.5.1, p. 388. The centre on B distinguishes
places over the same prime, including when the seminorm has kernel. -/
@[expose] def over (i : ℕ) (v : ChartPlace H) : Prop :=
  ∀ b : 𝓞 H, b ∈ v.w.asIdeal ↔ (X.x i).seminorm (U.test.algebraMapB b) < 1

/-- Paper: Complete IV.1.5.1, p. 388. A nonhorizontal point has a finite centre. -/
theorem place (i : ℕ) : ∃ v, X.over i v := by
  let x := X.x i
  let f := U.test.algebraMapB
  let I : Ideal (𝓞 H) :=
    { carrier := {b | x.seminorm (f b) < 1}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using zero_lt_one
      add_mem' {a b} ha hb := by
        rw [Set.mem_ofPred_eq, map_add]
        exact (x.isNonarchimedean _ _).trans_lt (max_lt ha hb)
      smul_mem' a b hb := by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg x.seminorm _)
          (x.le_one_on_plus _ (U.test.map_mem_plus a))).trans_lt hb }
  have he (b : 𝓞 H) : b ∈ I ↔ x.seminorm (f b) < 1 := Iff.rfl
  have hprime : I.IsPrime := by
    refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h1 := (he 1).mp (h ▸ Submodule.mem_top)
      rw [map_one, map_one] at h1
      exact (lt_irrefl (1 : ℝ)) h1
    · rw [he, he]
      rw [he, map_mul, map_mul] at hab
      by_contra! h
      exact hab.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)
  have hne : I ≠ ⊥ := by
    intro h
    refine X.vertical i (fun b hb ↦ (x.le_one_on_plus _ (U.test.map_mem_plus b)).eq_of_not_lt ?_)
    exact fun hlt ↦ hb (Ideal.mem_bot.mp (h ▸ (he b).mpr hlt))
  let w : HeightOneSpectrum (𝓞 H) := ⟨I, hprime, hne⟩
  obtain ⟨v, hv, _⟩ := chartPlace_exists w
  exact ⟨v, fun b ↦ (congrArg HeightOneSpectrum.asIdeal hv) ▸ he b⟩

/-- Paper: Complete IV.1.5.1, p. 388. Every subsequence of disagreements
has a further subsequence over one place or over distinct rational primes. -/
theorem dichotomy (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ((∃ v, ∀ i, X.over (σ (τ i)) v) ∨
       ∃ v : ℕ → ChartPlace H, Function.Injective (fun i ↦ (v i).p) ∧
         ∀ i, X.over (σ (τ i)) (v i)) := by
  classical
  clear hσ
  choose v hv using fun i ↦ X.place (σ i)
  let centre (i : ℕ) := (v i).w
  by_cases h : ∃ w, {i | centre i = w}.Infinite
  · obtain ⟨w, hw⟩ := h
    obtain ⟨τ, hτ, hwτ⟩ := Nat.exists_strictMono_subsequence (P := fun i ↦ centre i = w) fun N ↦ by
      obtain ⟨i, hi, hNi⟩ := hw.exists_gt N
      exact ⟨i, hNi, hi⟩
    refine ⟨τ, hτ, Or.inl ⟨v (τ 0), fun i b ↦ ?_⟩⟩
    have he : (v (τ 0)).w = (v (τ i)).w := (hwτ 0).trans (hwτ i).symm
    exact (congrArg HeightOneSpectrum.asIdeal he).symm ▸ hv (τ i) b
  · let p (i : ℕ) := (v i).p
    have hf (q : ℕ) : (p ⁻¹' {q}).Finite := by
      let S := p ⁻¹' {q}
      by_cases hS : S.Nonempty
      · obtain ⟨j, hj⟩ := hS
        have hjq : (v j).p = q := Set.mem_singleton_iff.mp hj
        have hq : (q : 𝓞 H) ≠ 0 := Nat.cast_ne_zero.mpr (hjq ▸ (v j).prime.ne_zero)
        apply Set.Finite.of_finite_fibers centre
        · apply (TauCeti.finite_setOf_mem_asIdeal hq).subset
          rintro _ ⟨i, hi, rfl⟩
          have he : (v i).p = q := Set.mem_singleton_iff.mp hi
          exact he ▸ (v i).above
        · intro w _
          have hw : {i | centre i = w}.Finite := by
            by_contra hn
            exact h ⟨w, hn⟩
          exact hw.subset fun i hi ↦ Set.mem_singleton_iff.mp hi.2
      · exact Set.finite_empty.subset fun i hi ↦ (hS ⟨i, hi⟩).elim
    have hp : Tendsto p cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton hf
    rw [Nat.cofinite_eq_atTop] at hp
    obtain ⟨τ, hτ, hpτ⟩ := strictMono_subseq_of_tendsto_atTop hp
    exact ⟨τ, hτ, Or.inr ⟨fun i ↦ v (τ i), hpτ.injective, fun i ↦ hv (τ i)⟩⟩

/-- Paper: Complete IV.1.5.1, p. 388. The comparison on the original
sequence follows by applying the two cases to subsequences of failures. -/
theorem cofinite_of_branches (good : ℕ → Prop)
    (fixed : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ v, (∀ i, X.over (σ i) v) →
      ∀ᶠ i in cofinite, good (σ i))
    (varying : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ v : ℕ → ChartPlace H,
      Function.Injective (fun i ↦ (v i).p) → (∀ i, X.over (σ i) (v i)) →
      ∀ᶠ i in cofinite, good (σ i)) :
    ∀ᶠ i in cofinite, good i := by
  by_contra h
  have hbad : {i | ¬ good i}.Infinite := fun hf ↦ h (eventually_cofinite.mpr hf)
  obtain ⟨σ, hσ, hσbad⟩ := Nat.exists_strictMono_subsequence (P := fun i ↦ ¬ good i) fun N ↦ by
    obtain ⟨i, hi, hNi⟩ := hbad.exists_gt N
    exact ⟨i, hNi, hi⟩
  obtain ⟨τ, hτ, hbranch⟩ := X.dichotomy σ hσ
  have hgood : ∀ᶠ i in cofinite, good (σ (τ i)) := by
    rcases hbranch with ⟨v, hv⟩ | ⟨v, hp, hv⟩
    · exact fixed (σ ∘ τ) (hσ.comp hτ) v hv
    · exact varying (σ ∘ τ) (hσ.comp hτ) v hp hv
  obtain ⟨i, hi⟩ := hgood.exists
  exact hσbad (τ i) hi

end Approach

section

/-- Pulling back normalized multiplicative seminorms gives a contraction at a fixed radius. -/
private theorem memberNorm_map_le {A D : AdmissibleFamily M ρ} {i : ℕ}
    (φ : A.member i ⟶ D.member i) (a : (A.member i).test.carrier) :
    D.memberNorm i (φ.hom.toRingHom a) ≤ A.memberNorm i a := by
  refine Real.iSup_le (fun z ↦ ?_) (Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a)
  have hpt : φ.hom.toRingHom ((A.member i).pt.coord 1) = (D.member i).pt.coord 1 :=
    (PuncturedTowerPoint.map_coord φ.hom (A.member i).pt 1).symm.trans
      (congrArg (fun pt ↦ pt.coord 1) φ.map_pt)
  let q : MulRingSeminorm (A.member i).test.carrier :=
    { toFun := fun b ↦ z.seminorm (φ.hom.toRingHom b)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun b d ↦ by rw [map_mul, map_mul]
      neg' := fun b ↦ by rw [map_neg, map_neg_eq_map]
      add_le' := fun b d ↦ by rw [map_add]; exact map_add_le_add z.seminorm _ _ }
  let x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ :=
    ⟨q, z.continuous_seminorm.comp φ.hom.continuous_toRingHom,
      fun b hb ↦ z.le_one_on_plus _ (φ.hom.map_mem_plus b hb),
      (congrArg z.seminorm hpt).trans z.normalized⟩
  exact le_csSup ((normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a) (Set.mem_range_self x)

private theorem productNorm_le_iff (A : AdmissibleFamily M ρ) (f : BoundedProduct A) (C : ℝ) :
    BoundedProduct.norm A f ≤ C ↔ ∀ i, A.memberNorm i (f.val i) ≤ C := by
  obtain ⟨r, hr⟩ := f.property
  exact (csSup_le_iff ⟨r, Set.forall_mem_range.mpr hr⟩ (Set.range_nonempty _)).trans Set.forall_mem_range

private theorem productNorm_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f := by
  have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h 0)
    ((A.member 0).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  exact (h.2.1 (f.val 0)).trans ((productNorm_le_iff A f _).mp le_rfl 0)

private theorem productNorm_mul_le (A : AdmissibleFamily M ρ) (f g : BoundedProduct A) :
    BoundedProduct.norm A (f * g) ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
  refine (productNorm_le_iff A _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul ((productNorm_le_iff A f _).mp le_rfl i)
    ((productNorm_le_iff A g _).mp le_rfl i) (h.2.1 _) (productNorm_nonneg A f))

private theorem quotientNorm_mk_le (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    quotientNorm A (Ideal.Quotient.mk (vanishingIdeal A) f) ≤ BoundedProduct.norm A f :=
  csInf_le ⟨0, fun _ ⟨g, _, h⟩ ↦ h.symm ▸ productNorm_nonneg A g⟩ ⟨f, rfl, rfl⟩

private theorem quotientNorm_rep_lt (A : AdmissibleFamily M ρ)
    (x : BoundedProduct A ⧸ vanishingIdeal A) {ε : ℝ} (h : quotientNorm A x < ε) :
    ∃ f : BoundedProduct A, Ideal.Quotient.mk (vanishingIdeal A) f = x ∧ BoundedProduct.norm A f < ε := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (show {s | ∃ f : BoundedProduct A, Ideal.Quotient.mk (vanishingIdeal A) f = x ∧
      s = BoundedProduct.norm A f}.Nonempty from ⟨_, g, hg, rfl⟩) h
  exact ⟨f, hf, hlt⟩

/-- Applying the contraction to the inverse gives equality on nonzero horizontal elements. -/
private theorem horizontalNorm_eq_of_le (D : AdmissibleFamily M ρ)
    (ψ : HorizontalField H →+* (BoundedProduct D ⧸ vanishingIdeal D))
    (h : ∀ x, quotientNorm D (ψ x) ≤ horizontalNorm H ρ x) (x : HorizontalField H) :
    quotientNorm D (ψ x) = horizontalNorm H ρ x := by
  have h1 : quotientNorm D 1 = 1 := by
    simpa only [map_one, horizontalNorm, one_ne_zero, ite_false, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec D).2.2.1 1
  refine le_antisymm (h x) ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ x)
  refine le_csInf ⟨_, f, hf, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  by_cases hx : x = 0
  · rw [horizontalNorm, ite_eq_left hx]
    exact productNorm_nonneg D g
  have hmul (k : BoundedProduct D) (hk : Ideal.Quotient.mk (vanishingIdeal D) k = ψ x⁻¹) :
      1 ≤ BoundedProduct.norm D g * BoundedProduct.norm D k := by
    have hm := quotientNorm_mk_le D (g * k)
    rw [map_mul, hg, hk, ← map_mul, mul_inv_cancel₀ hx, map_one, h1] at hm
    exact hm.trans (productNorm_mul_le D g k)
  obtain ⟨k, hk⟩ := Ideal.Quotient.mk_surjective (ψ x⁻¹)
  have hg₀ : 0 < BoundedProduct.norm D g := by
    by_contra! hn
    have hgz := le_antisymm hn (productNorm_nonneg D g)
    have hm := hmul k hk
    rw [hgz, zero_mul] at hm
    exact one_pos.not_ge hm
  have hi : (BoundedProduct.norm D g)⁻¹ ≤ quotientNorm D (ψ x⁻¹) := by
    refine le_csInf ⟨_, k, hk, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (inv_le_iff_one_le_mul₀ hg₀).mpr (by rw [mul_comm]; exact hmul z hz)
  have hnorm : horizontalNorm H ρ x⁻¹ = (horizontalNorm H ρ x)⁻¹ := by
    have hn : HorizontalField.toLaurentSeries H x ≠ 0 := (map_ne_zero _).mpr hx
    have ho := HahnSeries.order_mul (inv_ne_zero hn) hn
    rw [inv_mul_cancel₀ hn, HahnSeries.order_one] at ho
    rw [horizontalNorm, horizontalNorm, ite_eq_right (inv_ne_zero hx), ite_eq_right hx, map_inv₀,
      eq_neg_of_add_eq_zero_left ho.symm, zpow_neg]
  have hx₀ : 0 < horizontalNorm H ρ x := by
    rw [horizontalNorm, ite_eq_right hx]
    exact zpow_pos D.hρ₀ _
  exact (inv_le_inv₀ hg₀ hx₀).mp ((hi.trans (h x⁻¹)).trans_eq hnorm)

private theorem familyHom_of_members {A D : AdmissibleFamily M ρ} (φ : ∀ i, A.member i ⟶ D.member i) :
    ∃ Φ : FamilyHom A D, (∀ i, Φ.memberHom i = (φ i).hom) ∧
      Φ.boundaryMap = RingHom.id _ ∧ Continuous Φ.toRingHom := by
  let q : BoundedProduct A →+* BoundedProduct D :=
    { toFun := fun f ↦ ⟨fun i ↦ (φ i).hom.toRingHom (f.val i),
        BoundedProduct.norm A f, fun i ↦ (memberNorm_map_le (φ i) _).trans
          ((productNorm_le_iff A f _).mp le_rfl i)⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (φ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (φ i).hom.toRingHom)
      map_mul' f g := Subtype.ext (funext fun i ↦ map_mul (φ i).hom.toRingHom (f.val i) (g.val i))
      map_add' f g := Subtype.ext (funext fun i ↦ map_add (φ i).hom.toRingHom (f.val i) (g.val i)) }
  have hq (f : BoundedProduct A) : BoundedProduct.norm D (q f) ≤ BoundedProduct.norm A f :=
    (productNorm_le_iff D _ _).mpr fun i ↦ (memberNorm_map_le (φ i) _).trans
      ((productNorm_le_iff A f _).mp le_rfl i)
  let mk := Ideal.Quotient.mk (vanishingIdeal D)
  let Q := Ideal.Quotient.lift (vanishingIdeal A) (mk.comp q) fun f hf ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact squeeze_zero (fun i ↦ Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm ((q f).val i))
      (fun i ↦ memberNorm_map_le (φ i) (f.val i)) hf
  let ψ := Q.comp (familyBoundaryMap A)
  have hle (x : HorizontalField H) : quotientNorm D (ψ x) ≤ horizontalNorm H ρ x := by
    refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨f, hf, hfr⟩ := quotientNorm_rep_lt A (familyBoundaryMap A x)
      ((familyBoundaryMap_spec A).2.2.1 x |>.trans_lt hr)
    have hψ : ψ x = mk (q f) := (congrArg Q hf.symm).trans (Ideal.Quotient.lift_mk _ _ _)
    rw [hψ]
    exact (quotientNorm_mk_le D _).trans_lt ((hq f).trans_lt hfr)
  have hψ : ψ = familyBoundaryMap D := by
    refine (existsUnique_familyBoundaryMap D).unique ⟨?_, ?_, horizontalNorm_eq_of_le D ψ hle⟩
      ⟨(familyBoundaryMap_spec D).1, (familyBoundaryMap_spec D).2.1, (familyBoundaryMap_spec D).2.2.1⟩
    · dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).1, Ideal.Quotient.lift_mk]
      apply congrArg mk (Subtype.ext (funext fun i ↦ ?_))
      exact (PuncturedTowerPoint.map_coord (φ i).hom (A.member i).pt 1).symm.trans
        (congrArg (fun pt ↦ pt.coord 1) (φ i).map_pt)
    · intro b
      dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).2.1, Ideal.Quotient.lift_mk]
      exact congrArg mk (Subtype.ext (funext fun i ↦ RingHom.congr_fun (φ i).hom.commutes b))
  have he (f : FamilyTestRing A) : familyBoundaryMap D ((familyTestToHorizontal A).toRingHom f) =
      mk (q f.val) := by
    rw [← hψ]
    exact (congrArg Q ((familyTestToHorizontal_spec A).1 f)).trans (Ideal.Quotient.lift_mk _ _ _)
  let r : FamilyTestRing A →+* FamilyTestRing D :=
    (q.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring D) (fun f ↦ ⟨_, he f⟩)
  refine ⟨⟨r, fun i ↦ (φ i).hom, RingHom.id _, continuous_id, fun _ _ ↦ rfl, RingHom.ext fun f ↦
    (familyBoundaryMap_spec D).2.2.2 (((familyTestToHorizontal_spec D).1 (r f)).trans (he f).symm)⟩,
    fun _ ↦ rfl, rfl, ?_⟩
  let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
  let : MetricSpace (FamilyTestRing D) := inferInstanceAs (MetricSpace (familyTestSubring D))
  apply (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  show BoundedProduct.norm D ((r x).val - (r y).val) ≤ BoundedProduct.norm A (x.val - y.val)
  exact (map_sub q x.val y.val).symm ▸ hq (x.val - y.val)

private theorem tensorEquiv_ext {R S E L : Type u} [CommRing R] [CommRing S] [CommRing E] [CommRing L]
    [Algebra R S] [Algebra R E] [Algebra S L] {e f : (S ⊗[R] E) ≃ₐ[S] L}
    (h : ∀ s, e (1 ⊗ₜ[R] s) = f (1 ⊗ₜ[R] s)) : e = f := by
  refine AlgEquiv.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b => rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]

private theorem coverMap_injective (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) (hU : RankOneFieldTest U) (hV : RankOneFieldTest V) :
    Function.Injective (Y.pullbackMap φ) := by
  let := hU.1.toField
  let := hV.1.toField
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ)
  have hf (s : (Y.alg U).obj) : f (1 ⊗ₜ[U.test.carrier] s) = Y.pullbackMap φ s := by
    have he : f (1 ⊗ₜ[U.test.carrier] s) =
        algebraMap V.test.carrier (Y.alg V).obj 1 * Y.pullbackMap φ s :=
      Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
    rw [he, map_one, one_mul]
  have hinc : Function.Injective
      (Algebra.TensorProduct.includeRight : (Y.alg U).obj →ₐ[U.test.carrier]
        V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) :=
    Algebra.TensorProduct.includeRight_injective φ.hom.toRingHom.injective
  intro a b hab
  exact hinc ((Y.isBaseChange φ).injective ((hf a).trans (hab.trans (hf b).symm)))

end

namespace HorizontalComparison.Normalization.Tail

variable {P : C.Normalization} {A : AdmissibleFamily M ρ}

/-- Paper: Complete IV.1.5.1, p. 388. Agreement at an original index, with
a proof that the index occurs in the chosen tail. -/
@[expose] def Agrees (t : P.Tail A) (i : ℕ) : Prop :=
  ∃ (hi : t.start ≤ i) (h : RankOneFieldTest (A.member i)),
    t.atIndex i hi = P.prescribed (A.member i) h

/-- Paper: Complete IV.1.5.1, p. 388. Agreement is unchanged by extension
of valued fields, including reflection of equality by the extension. -/
theorem agrees_map {D : AdmissibleFamily M ρ} (t : P.Tail A) (t' : P.Tail D)
    (φ : ∀ i, A.member i ⟶ D.member i)
    (hA : ∀ i, RankOneFieldTest (A.member i)) (hD : ∀ i, RankOneFieldTest (D.member i)) :
    ∀ᶠ i in cofinite, t.Agrees i ↔ t'.Agrees i := by
  obtain ⟨Φ, hφ, h₀, hc⟩ := familyHom_of_members φ
  filter_upwards [t.evaluate t' φ Φ hφ h₀ hc] with i hi
  obtain ⟨hAi, hDi, htail⟩ := hi
  let := (A.member i).test.algebraMapB.toAlgebra
  let := (D.member i).test.algebraMapB.toAlgebra
  have hprescribed (s : P.P.V.unop.obj) :
      C.Y.cover.pullbackMap (φ i) (P.prescribed (A.member i) (hA i) (1 ⊗ₜ[𝓞 H] s)) =
        P.prescribed (D.member i) (hD i) (1 ⊗ₜ[𝓞 H] s) :=
    (P.prescribed_natural (hA i) (hD i) (φ i) 1 s).trans
      (congrArg (fun b ↦ P.prescribed (D.member i) (hD i) (b ⊗ₜ[𝓞 H] s)) (map_one (φ i).hom.toRingHom))
  constructor
  · rintro ⟨hi, h, he⟩
    refine ⟨hDi, hD i, tensorEquiv_ext fun s ↦ ?_⟩
    exact (htail s).symm.trans ((congrArg (fun f ↦ C.Y.cover.pullbackMap (φ i) (f (1 ⊗ₜ[𝓞 H] s)))
      he).trans (hprescribed s))
  · rintro ⟨hi, h, he⟩
    refine ⟨hAi, hA i, tensorEquiv_ext fun s ↦ coverMap_injective C.Y.cover (φ i) (hA i) (hD i) ?_⟩
    exact (htail s).trans ((DFunLike.congr_fun he _).trans (hprescribed s).symm)

section

private theorem continuous_familyRingHom_of_norm_le {A D : AdmissibleFamily M ρ}
    (r : FamilyTestRing A →+* FamilyTestRing D)
    (h : ∀ f, BoundedProduct.norm D (r f).val ≤ BoundedProduct.norm A f.val) : Continuous r := by
  let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
  let : MetricSpace (FamilyTestRing D) := inferInstanceAs (MetricSpace (familyTestSubring D))
  apply (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact (congrArg (fun z : FamilyTestRing D ↦ BoundedProduct.norm D z.val)
    (map_sub r x y).symm).trans_le (h (x - y))

private theorem tail_proj (A : AdmissibleFamily M ρ) (N k : ℕ) (f : FamilyTestRing A) :
    (familyTestProj (A.tail N) k).toRingHom (tailRingHom A N f) =
      (familyTestProj A (k + N)).toRingHom f :=
  (subfamilyRingHom_spec A (fun i ↦ i + N) _).1 f k

-- Restriction to a tail preserves the plus ring and cannot increase the sup norm.
private def tailTestHom (A : AdmissibleFamily M ρ) (N : ℕ) :
    familyTestObj A ⟶ familyTestObj (A.tail N) := by
  have hn (f : FamilyTestRing A) : BoundedProduct.norm (A.tail N) (tailRingHom A N f).val ≤
      BoundedProduct.norm A f.val := by
    refine (productNorm_le_iff (A.tail N) _ _).mpr fun k ↦ ?_
    exact (congrArg (A.memberNorm (k + N)) (tail_proj A N k f)).trans_le
      ((productNorm_le_iff A f.val _).mp le_rfl (k + N))
  let φ : familyTest A ⟶ familyTest (A.tail N) :=
    { toRingHom := tailRingHom A N
      continuous_toRingHom := continuous_familyRingHom_of_norm_le _ hn
      map_mem_plus := fun f hf ↦ by
        obtain ⟨h₁, h₂⟩ := (mem_compatiblePlus_iff A f).mp hf
        exact (mem_compatiblePlus_iff (A.tail N) _).mpr
          ⟨(hn f).trans h₁, fun k ↦ (tail_proj A N k f).symm ▸ h₂ (k + N)⟩
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun k ↦
        tail_proj A N k ((familyTest A).algebraMapB b))) }
  refine ⟨φ, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩
  apply Subtype.ext
  apply Subtype.ext
  funext k
  refine (tail_proj A N k ((familyTestObj A).pt.coord n)).trans ?_
  exact (congrArg (fun x ↦ x.coord n) ((familyTestObj_spec A).1 (k + N))).trans
    (congrArg (fun x ↦ x.coord n) ((familyTestObj_spec (A.tail N)).1 k)).symm

-- The classifying bijection on tests is natural on integral generators.
private theorem points_comp_one {U V W : TestOverX M} (J : P.IsomScheme U)
    (φ : U ⟶ V) (ψ : V ⟶ W) (χ : U ⟶ W) (hχ : φ ≫ ψ = χ)
    (x : letI := φ.hom.toRingHom.toAlgebra; J.alg.obj →ₐ[U.test.carrier] V.test.carrier)
    (y : letI := χ.hom.toRingHom.toAlgebra; J.alg.obj →ₐ[U.test.carrier] W.test.carrier)
    (hy : ∀ e, y e = ψ.hom.toRingHom (x e)) (s : P.P.V.unop.obj) :
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap ψ (J.points φ x (1 ⊗ₜ[𝓞 H] s)) = J.points χ y (1 ⊗ₜ[𝓞 H] s) := by
  subst χ
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  let := W.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let ψA : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  have hxy : ψA.comp x = y := AlgHom.ext fun e ↦ (hy e).symm
  let Y := C.Y.cover
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  let : Algebra U.test.carrier (Y.alg W).obj :=
    ((algebraMap W.test.carrier (Y.alg W).obj).comp (φ ≫ ψ).hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower U.test.carrier W.test.carrier (Y.alg W).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ)
  let g := baseChangeHom M (φ ≫ ψ) (Y.pullbackMap (φ ≫ ψ)) (Y.pullbackMap_algebraMap (φ ≫ ψ))
  have h (z : V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) :
      Y.pullbackMap ψ (f z) = g (Algebra.TensorProduct.map ψA (AlgHom.id _ _) z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b e =>
      have hf : f (b ⊗ₜ[U.test.carrier] e) = algebraMap V.test.carrier (Y.alg V).obj b *
          Y.pullbackMap φ e := Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
      have hg : g (ψA b ⊗ₜ[U.test.carrier] e) = algebraMap W.test.carrier (Y.alg W).obj (ψA b) *
          Y.pullbackMap (φ ≫ ψ) e :=
        Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
      have hc : Y.pullbackMap ψ (algebraMap V.test.carrier (Y.alg V).obj b) =
          algebraMap W.test.carrier (Y.alg W).obj (ψA b) :=
        RingHom.congr_fun (Y.pullbackMap_algebraMap ψ) b
      rw [hf, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hg,
        Y.pullbackMap_comp, RingHom.comp_apply, hc]
  refine (congrArg (Y.pullbackMap ψ) (J.points_spec φ x s)).trans ?_
  refine (h _).trans (Eq.trans ?_ (J.points_spec (φ ≫ ψ) y s).symm)
  exact congrArg g ((J.natural ψA x s).trans (congrArg (fun z ↦
    J.classify W.test.carrier z (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s))) hxy))

private theorem pullback_boundary (t : P.Tail A) (s : P.P.V.unop.obj) :
    letI := (familyTestObj (A.tail t.start)).test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap (familyTestToHorizontalHom (A.tail t.start))
        ((P.J (familyTestObj A)).points (tailTestHom A t.start) t.lift (1 ⊗ₜ[𝓞 H] s)) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
  have hπ : tailTestHom A t.start ≫ familyTestToHorizontalHom (A.tail t.start) =
      familyTestToHorizontalHom A :=
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (subfamilyRingHom_spec A (fun i ↦ i + t.start) _).2)
  obtain ⟨x, hx, hboundary⟩ := t.boundary
  exact (points_comp_one (P.J (familyTestObj A)) _ _ _ hπ t.lift x hx s).trans (hboundary s)

-- Coordinate k of the restricted section evaluates the original lift at k + t.start.
private theorem pullback_atIndex (t : P.Tail A) (k : ℕ) (s : P.P.V.unop.obj) :
    letI := (familyTestObj (A.tail t.start)).test.algebraMapB.toAlgebra
    letI := (A.member (k + t.start)).test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap (familyTestProjHom (A.tail t.start) k)
        ((P.J (familyTestObj A)).points (tailTestHom A t.start) t.lift (1 ⊗ₜ[𝓞 H] s)) =
      t.atIndex (k + t.start) (Nat.le_add_left _ _) (1 ⊗ₜ[𝓞 H] s) := by
  let N := t.start
  let J := P.J (familyTestObj A)
  let φ := tailTestHom A N
  have hNk : N ≤ k + N := Nat.le_add_left _ _
  let ψ := familyTestProjHom (A.tail N) k
  let χ := familyTestProjHom A (k + N)
  have hχ : φ ≫ ψ = χ := TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext (tail_proj A N k)))
  have hp (e : J.alg.obj) : (J.points χ).symm (t.atIndex (k + N) hNk) e =
      ψ.hom.toRingHom (t.lift.toFun e) :=
    eq_of_heq ((heq_of_eq (t.atIndex_spec (k + N) hNk e)).trans
      ((cast_heq _ _).trans (congr_arg_heq
        (fun i ↦ (familyTestProj (A.tail N) i).toRingHom (t.lift.toFun e))
        (Nat.add_sub_cancel k N))))
  have he := points_comp_one J φ ψ χ hχ t.lift ((J.points χ).symm (t.atIndex (k + N) hNk)) hp s
  exact he.trans (DFunLike.congr_fun ((J.points χ).apply_symm_apply (t.atIndex (k + N) hNk)) _)

-- Over an H-algebra, the normalized coefficients generate the generic fibre.
private def genericTensor (P : C.Normalization) (R : Type u) [CommRing R]
    [Algebra (𝓞 H) R] [Algebra H R] [IsScalarTower (𝓞 H) H R] :
    (R ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[R] (R ⊗[H] C.P.V.unop.obj) :=
  (Algebra.TensorProduct.cancelBaseChange (𝓞 H) H R R P.P.V.unop.obj).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) P.generic)

private theorem genericTensor_tmul (P : C.Normalization) {R : Type u} [CommRing R]
    [Algebra (𝓞 H) R] [Algebra H R] [IsScalarTower (𝓞 H) H R]
    (b : R) (s : P.P.V.unop.obj) : genericTensor P R (b ⊗ₜ[𝓞 H] s) = b ⊗ₜ[H] P.ι s := by
  simp only [genericTensor, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    P.generic_spec]
  rfl

private theorem genericTensor_ringHom_ext (P : C.Normalization) {R S : Type u} [CommRing R] [CommRing S]
    [Algebra (𝓞 H) R] [Algebra H R] [IsScalarTower (𝓞 H) H R] {f g : (R ⊗[H] C.P.V.unop.obj) →+* S}
    (hR : ∀ b : R, f (algebraMap R _ b) = g (algebraMap R _ b))
    (hP : ∀ s : P.P.V.unop.obj, f (1 ⊗ₜ[H] P.ι s) = g (1 ⊗ₜ[H] P.ι s)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (genericTensor P R).surjective x
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b s =>
    have he : b ⊗ₜ[H] P.ι s = algebraMap R (R ⊗[H] C.P.V.unop.obj) b * (1 ⊗ₜ[H] P.ι s) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.algebraMap_self_apply, mul_one, one_mul]
    rw [genericTensor_tmul, he, map_mul, map_mul, hR, hP]

-- Agreement on integral generators determines the entire horizontal comparison.
private theorem generic_boundary (P : C.Normalization) {U : TestOverX M}
    [Algebra (𝓞 H) U.test.carrier] [Algebra H U.test.carrier] [IsScalarTower (𝓞 H) H U.test.carrier]
    (π : U ⟶ horizontalTestObj M)
    (hπ : ∀ b : H, π.hom.toRingHom (algebraMap H U.test.carrier b) = algebraMap H (HorizontalField H) b)
    (θ : (U.test.carrier ⊗[H] C.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj)
    (hgen : ∀ s : P.P.V.unop.obj, C.Y.cover.pullbackMap π (θ (1 ⊗ₜ[H] P.ι s)) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s))
    (b : U.test.carrier) (r : C.P.V.unop.obj) :
    C.Y.cover.pullbackMap π (θ (b ⊗ₜ[H] r)) = C.e.hom.toAlgHom (π.hom.toRingHom b ⊗ₜ[H] r) := by
  let R := U.test.carrier
  let πH : R →ₐ[H] HorizontalField H := { π.hom.toRingHom with commutes' := hπ }
  let f := (C.Y.cover.pullbackMap π).comp θ.toAlgHom.toRingHom
  let g := C.e.hom.toAlgHom.toRingHom.comp (Algebra.TensorProduct.map πH (AlgHom.id H _)).toRingHom
  have hg (b : R) (r : C.P.V.unop.obj) :
      g (b ⊗ₜ[H] r) = C.e.hom.toAlgHom (π.hom.toRingHom b ⊗ₜ[H] r) :=
    congrArg C.e.hom.toAlgHom (Algebra.TensorProduct.map_tmul πH (AlgHom.id H _) b r)
  have hfg : f = g := by
    refine genericTensor_ringHom_ext P (fun b ↦ ?_) (fun s ↦ ?_)
    · have hs : Algebra.TensorProduct.map πH (AlgHom.id H C.P.V.unop.obj) (algebraMap R _ b) =
          algebraMap (HorizontalField H) (HorizontalField H ⊗[H] C.P.V.unop.obj) (πH b) := by
        rw [Algebra.TensorProduct.algebraMap_apply b, Algebra.TensorProduct.algebraMap_apply (πH b),
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.algebraMap_self_apply,
          Algebra.algebraMap_self_apply]
      refine (congrArg (C.Y.cover.pullbackMap π) (θ.commutes b)).trans ?_
      refine (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap π) b).trans ?_
      exact ((congrArg C.e.hom.toAlgHom hs).trans
        (C.e.hom.toAlgHom.commutes (πH b : HorizontalField H))).symm
    · exact (hgen s).trans ((hg 1 (P.ι s)).trans (congrArg
        (fun a : HorizontalField H ↦ C.e.hom.toAlgHom (a ⊗ₜ[H] P.ι s)) (map_one πH))).symm
  exact (RingHom.congr_fun hfg (b ⊗ₜ[H] r)).trans (hg b r)

end

/-- Paper: Complete IV.1.5.1, p. 388. Apply (IV.1.3.2.1) and the
comparison on the invertible-log locus separately to one row. -/
theorem row (v : ChartPlace H) (W : InvertibleLogTest M v.w)
    (hW : RankOneFieldTest W.toTestOverX) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (t : P.Tail (pIterationFamily M v.w v.p v.prime v.above W ρ hρ hρ')) :
    ∀ᶠ j in cofinite, t.Agrees j := by
  let A := pIterationFamily M v.w v.p v.prime v.above W ρ hρ hρ'
  let N := t.start
  let R := (familyTestObj (A.tail N)).test.carrier
  let φ := tailTestHom A N
  let π := familyTestToHorizontalHom (A.tail N)
  let iH := pIterationFromH M v.w v.p v.prime v.above W ρ hρ hρ'
  let : Algebra H R := ((tailRingHom A N).comp iH).toAlgebra
  let : Algebra (𝓞 H) R := (familyTestObj (A.tail N)).test.algebraMapB.toAlgebra
  have htower : IsScalarTower (𝓞 H) H R := IsScalarTower.of_algebraMap_eq fun b ↦ by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact ((tail_proj A N k (iH (algebraMap (𝓞 H) H b))).trans
      (RingHom.congr_fun W.toLocalTestOverX.toH_comp_algebraMapB b)).symm
  let J := P.J (familyTestObj A)
  let θB := J.points φ t.lift
  let θ := (genericTensor P R).symm.trans θB
  have hgen (s : P.P.V.unop.obj) : θ (1 ⊗ₜ[H] P.ι s) = θB (1 ⊗ₜ[𝓞 H] s) :=
    congrArg θB ((genericTensor P R).symm_apply_eq.mpr (genericTensor_tmul P 1 s).symm)
  have hπ (b : H) : π.hom.toRingHom (algebraMap H R b) = algebraMap H (HorizontalField H) b :=
    (RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + N) _).2 (iH b)).trans
      (pIterationFromH_boundary M v.w v.p v.prime v.above W ρ hρ hρ' b)
  have hθ := generic_boundary P π hπ θ fun s ↦
    (congrArg (C.Y.cover.pullbackMap π) (hgen s)).trans (pullback_boundary t s)
  obtain ⟨K, hK⟩ := invertibleLogIso_spec M v.w v.p v.prime v.above C.Y C.P C.e W
    ρ hρ hρ' N θ hθ
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.mpr ⟨K + N, fun j hj ↦ ?_⟩
  have hjN : N ≤ j := (Nat.le_add_left N K).trans hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + N := ⟨j - N, (Nat.sub_add_cancel hjN).symm⟩
  have hNk : N ≤ k + N := Nat.le_add_left _ _
  have hk : K ≤ k := Nat.le_of_add_le_add_right hj
  let a := pUnit F v.p v.prime ^ (k + N)
  let ψ := familyTestProjHom (A.tail N) k
  let : Algebra (𝓞 H) (A.member (k + N)).test.carrier := W.test.algebraMapB.toAlgebra
  let : Algebra H W.test.carrier := W.instAlgebraH
  refine ⟨hNk, hW, tensorEquiv_ext fun s ↦ ?_⟩
  have hpull : C.Y.cover.pullbackMap ψ (θ (1 ⊗ₜ[H] P.ι s)) =
      t.atIndex (k + N) hNk (1 ⊗ₜ[𝓞 H] s) :=
    (congrArg (C.Y.cover.pullbackMap ψ) (hgen s)).trans (pullback_atIndex t k s)
  let sa := ((P.P.ρ a).asHom.unop).hom.hom s
  have hstep : C.Y.act a W.toTestOverX (C.Y.cover.pullbackMap ψ (θ (1 ⊗ₜ[H] P.ι s))) =
      invertibleLogIso M v.w v.p v.prime v.above C.Y C.P C.e W
        (ψ.hom.toRingHom 1 ⊗ₜ[H] ((C.P.ρ a).asHom.unop).hom.hom (P.ι s)) := hK k hk 1 (P.ι s)
  rw [map_one, hpull, ← P.equivariant] at hstep
  apply (C.Y.act a W.toTestOverX).injective
  exact hstep.trans ((P.prescribed_on_log v W hW sa).symm.trans
    (P.prescribed_equivariant W.toTestOverX hW a 1 s).symm)

end HorizontalComparison.Normalization.Tail

/-- Paper: Complete IV.1.5.1, p. 388. Finite exceptional pairs affect
only finitely many rows. -/
theorem cofinite_rows (ok : ℕ × ℕ → Prop) (h : ∀ᶠ k in cofinite, ok k) :
    ∀ᶠ i in cofinite, ∀ j, ok (i, j) := by
  classical
  filter_upwards [((eventually_cofinite.mp h).image Prod.fst).eventually_cofinite_notMem] with i hi
  exact fun j ↦ by
    by_contra hj
    exact hi ⟨(i, j), hj, rfl⟩

/-- Paper: Complete IV.1.5.1, p. 388. Propagate from large j to column zero. -/
theorem cofinite_column_zero (ok : ℕ × ℕ → Prop)
    (step : ∀ᶠ k in cofinite, ok (k.1, k.2 + 1) → ok k)
    (rows : ∀ i, ∀ᶠ j in cofinite, ok (i, j)) :
    ∀ᶠ i in cofinite, ok (i, 0) := by
  filter_upwards [cofinite_rows (fun k ↦ ok (k.1, k.2 + 1) → ok k) step] with i hi
  have hzero (j : ℕ) : ok (i, j) → ok (i, 0) := by
    induction j with
    | zero => exact id
    | succ j ih => exact ih ∘ hi j
  obtain ⟨j, hj⟩ := (rows i).exists
  exact hzero j hj

/-- Non-vacuity of the two cofinite reductions with nonempty exception sets. -/
theorem cofinite_array_example :
    ∃ ok : ℕ × ℕ → Prop, ¬ ok (0, 0) ∧
      (∀ᶠ k in cofinite, ok k) ∧ (∀ i, ∀ᶠ j in cofinite, ok (i, j)) ∧
      (∀ᶠ k in cofinite, ok (k.1, k.2 + 1) → ok k) := by
  have h : ∀ᶠ k : ℕ × ℕ in cofinite, k ≠ (0, 0) := eventually_cofinite_ne _
  refine ⟨fun k ↦ k ≠ (0, 0), fun hn ↦ hn rfl, h, fun i ↦ ?_, h.mono fun _ hk _ ↦ hk⟩
  exact (eventually_cofinite_ne (0 : ℕ)).mono fun j hj hEq ↦ hj (congrArg Prod.snd hEq)

end Masullo.PartIV.Chapter1
