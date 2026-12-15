module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2973, 3056–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5681, 5748–5773).

Labelled cochains for both enlargements. The calculation of the differential takes place
in the completed envelopes before passage to the colimit or specialization. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

section AlternatingSum

variable {R : Type} [CommRing R]

/-- The alternating coboundary of a coefficient times consecutive differences.
For all faces except the first, the initial vertex stays fixed. Removing it
leaves the same computation with the next row translated by its value at zero. -/
private theorem alternating_differences (n : ℕ) (Y : Fin (n+1) → Fin (n+2) → R) :
    (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val •
      (Y 0 (k.succAbove 0) * ∏ i : Fin n,
        (Y i.succ (k.succAbove i.succ) - Y i.succ (k.succAbove i.castSucc)))) =
      ∏ i : Fin (n+1), (Y i i.succ - Y i i.castSucc) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_one, Fin.prod_univ_one]
    simp only [Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, Nat.zero_add, pow_one, neg_smul, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, Fin.castSucc_zero, sub_eq_add_neg]
  | succ n ih =>
    have h := ih (fun i b => Y i.succ b.succ - Y i.succ 0)
    simp only [sub_sub_sub_cancel_right, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.castSucc_succ, ← mul_smul_comm] at h
    rw [Fin.sum_univ_succ]
    simp only [Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    simp only [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ,
      Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, ← mul_smul_comm, ← Finset.mul_sum]
    rw [h, ← sub_eq_add_neg, ← sub_mul]

private theorem clear_product (t : R) {n : ℕ} (u : Fin n → R) :
    t ^ n * (∏ i, u i) = ∏ i, (t * u i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Clear the denominators of all faces at once and cancel by regularity. -/
private theorem alternating_divided {n : ℕ} (t : R) (ht : IsLeftRegular t)
    (Y : Fin (n+1) → Fin (n+2) → R) (u : Fin (n+2) → Fin n → R) (v : Fin (n+1) → R)
    (hu : ∀ k i, t * u k i =
      Y i.succ (k.succAbove i.succ) - Y i.succ (k.succAbove i.castSucc))
    (hv : ∀ i, t * v i = Y i i.succ - Y i i.castSucc) :
    (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (Y 0 (k.succAbove 0) * ∏ i, u k i)) =
      t * ∏ i, v i := by
  refine IsLeftRegular.pow n ht ?_
  dsimp only
  rw [← mul_assoc (t ^ n) t, ← pow_succ, clear_product, Finset.mul_sum]
  simp only [mul_smul_comm, mul_left_comm (t ^ n), clear_product, hu, hv]
  exact alternating_differences n Y

private theorem alternating_symbol {B : Type} [CommRing B] {n : ℕ} {ι : Type}
    (δ : Fin (n+2) → B →+* R) (s : B) (t : R) (ht : IsLeftRegular t) (hδ : ∀ k, δ k s = t)
    (X : Fin (n+1) → ι → B) (Y : Fin (n+2) → ι → R)
    (hX : ∀ k b i, δ k (X b i) = Y (k.succAbove b) i)
    (j : Fin (n+1) → ι) (u : Fin n → B) (v : Fin (n+1) → R)
    (hu : ∀ i, s * u i = X i.succ (j i.succ) - X i.castSucc (j i.succ))
    (hv : ∀ i, t * v i = Y i.succ (j i) - Y i.castSucc (j i)) :
    (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • δ k (X 0 (j 0) * ∏ i, u i)) =
      t * ∏ i, v i := by
  simp only [map_mul, map_prod, hX]
  refine alternating_divided t ht (fun i b => Y b (j i)) (fun k i => δ k (u i)) v ?_ hv
  intro k i
  rw [← hδ k, ← map_mul, hu, map_sub, hX, hX]

end AlternatingSum

section Divisibility

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R]

private theorem ofPν_val (U : ToricPresentation r R) (ν : Enlargement) (x : P[r]) :
    (ofPν U ν x : Localization (commonDenominators r)) = algebraMap P[r] _ x :=
  (U.toCommon).commutes x

/-- Toric coordinates are raised to the order of the Adams operation. -/
private theorem adams_variable (U : ToricPresentation r R) (i : Fin r) {m : ℕ} (hm : m ≠ 0) :
    U.toAmbient.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact U.toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp hm
    rw [← U.toAmbient.special.adams_adams, hb hb₀, ← U.toAmbient.special.coe_adamsRingHom ha₀,
      map_pow, U.toAmbient.special.coe_adamsRingHom ha₀, ha ha₀, ← pow_mul]

private theorem toric_difference_dvd (U : ToricPresentation r R) (ν : Enlargement)
    {m : ℕ} (hm : 1 < m) {x y : P[r]} (hxy : y - x ∈ U.J)
    (hx : U.toAmbient.lambda.adams m x = x ^ m) (hy : U.toAmbient.lambda.adams m y = y ^ m)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    algebraMap S (U.enlarged ν) (cycl m) ∣
      ofPν U ν (y ^ e) - ofPν U ν (x ^ e) := by
  apply Ideal.mem_span_singleton.mp
  apply U.Jν_le ν hm
  refine Ideal.subset_span ⟨_, hxy, ?_⟩
  rw [Subalgebra.coe_sub, ofPν_val, ofPν_val]
  rcases he with ⟨rfl, h⟩ | ⟨rfl, hp, rfl⟩
  · refine Or.inl ⟨h, ?_⟩
    rw [map_sub, hy, hx, map_sub]
  · exact Or.inr ⟨fun h => hp (h.resolve_right (fun h' => nomatch h')),
      by rw [map_sub, pow_one, pow_one]⟩

private theorem map_difference {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {t y z : B} (h : t ∣ y - z) : ∃ u, f t * u = f y - f z := by
  obtain ⟨u, hu⟩ := h
  exact ⟨f u, by rw [← map_mul, ← hu, map_sub]⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. In either completed enlargement,
the difference of two copies of the same powered label admits division by `t_m`. -/
theorem labelPower_difference (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (b c : Fin (n+1)) (i : Fin V.val.card)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let U := (stage A V).blocks n
    ∃ u : (U.GνSystem ν).limit, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u =
      labelPower ν A V n e c i - labelPower ν A V n e b i := by
  intro U
  have hJ : MvPolynomial.X (finProdFinEquiv (c, i)) -
      MvPolynomial.X (finProdFinEquiv (b, i)) ∈ U.J := by
    apply RingHom.mem_ker.mpr
    change U.ε _ = 0
    rw [show U.ε = _ from (stage A V).blocks_eval n, map_sub, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, sub_self]
  have hm₀ := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)
  exact map_difference (U.GνSystem ν).of
    (toric_difference_dvd U ν hm hJ (adams_variable U _ hm₀) (adams_variable U _ hm₀) he)

open scoped TensorProduct

/-- The label for the unit agrees with the scalar one modulo the primitive divisor. -/
private theorem labelPower_one (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (i : Fin V.val.card) (hi : (V.val.equivFin.symm i).val = 1)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let U := (stage A V).blocks n
    ∃ u : (U.GνSystem ν).limit, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u =
      labelPower ν A V n e 0 i - 1 := by
  intro U
  have hJ : MvPolynomial.X (finProdFinEquiv ((0 : Fin (n+1)), i)) - 1 ∈ U.J := by
    apply RingHom.mem_ker.mpr
    change U.ε _ = 0
    rw [show U.ε = _ from (stage A V).blocks_eval n, map_sub, map_one,
      ToricPresentation.blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
      stage_eval, hi, Algebra.TensorProduct.one_def, sub_self]
  have hm₀ := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)
  have h1 : U.toAmbient.lambda.adams m 1 = 1 ^ m := by
    rw [← U.toAmbient.special.coe_adamsRingHom hm₀, map_one, one_pow]
  have hd := toric_difference_dvd U ν hm hJ h1 (adams_variable U _ hm₀) he
  have hone : ofPν U ν (1 ^ e) = 1 := by rw [one_pow, ofPν, map_one, map_one]
  rw [hone] at hd
  obtain ⟨u, hu⟩ := map_difference (U.GνSystem ν).of hd
  rw [map_one] at hu
  exact ⟨u, hu⟩

end Divisibility

section BlockMaps

open ToricPresentation

private theorem enlargedMap_ofPν {r s : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation r R} {W : ToricPresentation s R'}
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J)
    (ν : Enlargement) (x : P[r]) :
    enlargedMap g hg ν (ofPν U ν x) = ofPν W ν (g.toRingHom x) := by
  apply Subtype.ext
  change ToricPresentation.commonMap g (ofPν U ν x) = _
  rw [ofPν_val, ofPν_val]
  exact IsLocalization.map_eq (commonDenominators_le_comap g) x

private theorem envelope_map_power {r s : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation r R} {W : ToricPresentation s R'}
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J)
    (ν : Enlargement) (e : ℕ) (i : Fin r) (j : Fin s)
    (h : g.toRingHom (MvPolynomial.X i) = MvPolynomial.X j) :
    ((enlargedData ν).map g hg).hom ((U.GνSystem ν).of (ofPν U ν (MvPolynomial.X i ^ e))) =
      (W.GνSystem ν).of (ofPν W ν (MvPolynomial.X j ^ e)) := by
  refine ((U.GνSystem ν).map_of (W.GνSystem ν) (enlargedMap g hg ν) id monotone_id
    (enlargedMap_Gν g hg ν) _).trans ?_
  rw [enlargedMap_ofPν, map_pow, h]

private theorem envelope_scalar {r : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation r R) (ν : Enlargement) (c : S) :
    algebraMap Habiro (U.enlargedEnvelope ν) (algebraMap S Habiro c) =
      (U.GνSystem ν).of (algebraMap S (U.enlarged ν) c) :=
  habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ c

variable (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj) {n l : ℕ}

private def blockHom (f : Fin (n+1) → Fin (l+1)) :
    (((stage A V).blocks n).GνSystem ν).limit →+* (((stage A V).blocks l).GνSystem ν).limit :=
  enlargedEnvelopeRingHom (blockPresentationMap (stage A V) f)
    (blockPresentationMap_J (stage A V) f) ν

private theorem blockHom_scalar (f : Fin (n+1) → Fin (l+1)) (c : S) :
    blockHom ν A V f ((((stage A V).blocks n).GνSystem ν).of (algebraMap S _ c)) =
      (((stage A V).blocks l).GνSystem ν).of (algebraMap S _ c) := by
  have h := enlargedEnvelopeRingHom_commutes (blockPresentationMap (stage A V) f)
    (blockPresentationMap_J (stage A V) f) ν (algebraMap S Habiro c)
  rw [envelope_scalar, envelope_scalar] at h
  exact h

private theorem blockHom_labelPower (f : Fin (n+1) → Fin (l+1)) (e : ℕ)
    (b : Fin (n+1)) (i : Fin V.val.card) :
    blockHom ν A V f (labelPower ν A V n e b i) = labelPower ν A V l e (f b) i := by
  refine envelope_map_power (blockPresentationMap (stage A V) f)
    (blockPresentationMap_J (stage A V) f) ν e (finProdFinEquiv (b, i))
    (finProdFinEquiv (f b, i)) ?_
  rw [blockPresentationMap_toRingHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    blockIndex, Equiv.symm_apply_apply]

private theorem stageMap_labelPower {B : SmoothZ} (f : A ⟶ B) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (e : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    ((stageMap (enlargedData ν) f V W hw).app ⦋n⦌).hom (labelPower ν A V n e b i) =
      labelPower ν B W n e b (labelMap f V W hw i) := by
  obtain ⟨g, hg, hg', hφ⟩ := substitution_app (enlargedData ν) (stage A V) (stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) ⦋n⦌
  refine (ConcreteCategory.congr_hom hφ (labelPower ν A V n e b i)).trans ?_
  refine envelope_map_power g hg ν e (finProdFinEquiv (b, i))
    (finProdFinEquiv (b, labelMap f V W hw i)) ?_
  rw [hg']
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    Equiv.symm_apply_apply]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Enlarging the set of
labels preserves the scalars, powered coordinates and classes in the nerve. -/
theorem stageClass_enlarge (W : generatingSets A.obj) (h : V.val ⊆ W.val) (n : ℕ) :
    let U := (stage A V).blocks n
    let U' := (stage A W).blocks n
    let j := labelMap (𝟙 A) V W (fun _ hx => h hx)
    ∃ g : (U.GνSystem ν).limit →+* (U'.GνSystem ν).limit,
      (∀ c : S, g ((U.GνSystem ν).of (algebraMap S _ c)) =
        (U'.GνSystem ν).of (algebraMap S _ c)) ∧
      (∀ e b i, g (labelPower ν A V n e b i) = labelPower ν A W n e b (j i)) ∧
      ∀ z, stageClass ν A W n (g z) = stageClass ν A V n z := by
  intro U U' j
  let F := stages (enlargedData ν) A
  let u : V ⟶ W := homOfLE h
  let φ := (F.map u).app ⦋n⦌
  refine ⟨φ.hom.toRingHom, ?_, ?_, ?_⟩
  · intro c
    have hφ := φ.hom.commutes (algebraMap S Habiro c)
    exact (congrArg φ.hom (envelope_scalar U ν c).symm).trans
      (hφ.trans (envelope_scalar U' ν c))
  · exact fun e b i => stageMap_labelPower ν A V (𝟙 A) W (fun _ hx => h hx) e b i
  · intro z
    let ψ := ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
      (i := n) (i' := n) rfl).inv
    exact congrArg ψ.hom (congrArg (fun α : F.obj V ⟶ colimit F => (α.app ⦋n⦌).hom z)
      (colimit.w F u))

end BlockMaps

section StageDifferential

open AlgebraicTopology SimplexCategory

private theorem extend_d_inv {B : Type} [CommRing B] (K : CochainComplex (ModuleCat.{0} B) ℕ)
    (n : ℕ) (x : K.X n) :
    ((K.extend ComplexShape.embeddingUpNat).d n ((n+1 : ℕ) : ℤ)).hom
        ((K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv x) =
      (K.extendXIso ComplexShape.embeddingUpNat (i := n+1) (i' := (↑(n+1 : ℕ) : ℤ)) rfl).inv
        ((K.d n (n+1)).hom x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.extend_d_eq _
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
      (ComplexShape.embeddingUpNat_f (n+1)), Iso.inv_hom_id_assoc]
  rfl

private def forgetAlgebra : CommAlgCat.{0} Habiro ⥤ ModuleCat.{0} Habiro :=
  (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro))

private theorem alt_apply (X : CosimplicialObject (ModuleCat.{0} Habiro))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n+1)).hom x =
      ∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (X.δ k).hom x := by
  have hd : ((alternatingCofaceMapComplex _).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem alt_naturality {F G : SimplexCategory ⥤ CommAlgCat.{0} Habiro} (φ : F ⟶ G)
    (n : ℕ) (x : F.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj (G ⋙ forgetAlgebra)).d n (n+1)).hom
        ((φ.app ⦋n⦌).hom x) =
      (φ.app ⦋n+1⦌).hom (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (F.map (δ k)).hom x) := by
  refine (alt_apply (G ⋙ forgetAlgebra) n ((φ.app ⦋n⦌).hom x)).trans ?_
  change (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (G.map (δ k)).hom ((φ.app ⦋n⦌).hom x)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ) ^ k.val • ·) (ConcreteCategory.congr_hom (φ.naturality (δ k)).symm x)

private theorem stageClass_d (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (n : ℕ) (x : (((stage A V).blocks n).GνSystem ν).limit) :
    (E[ν,A].d n ((n+1 : ℕ) : ℤ)).hom (stageClass ν A V n x) =
      stageClass ν A V (n+1) (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val •
        blockHom ν A V k.succAbove x) := by
  let φ := colimit.ι (stages (enlargedData ν) A) V
  refine (extend_d_inv (totalComplex (enlargedData ν) A) n ((φ.app ⦋n⦌).hom x)).trans ?_
  exact congrArg ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n+1) (i' := (↑(n+1 : ℕ) : ℤ)) rfl).inv (alt_naturality φ n x)

private theorem map_scalar_mul {M N : CommAlgCat.{0} Habiro} (φ : M ⟶ N)
    {t : Habiro} {s : M} (hs : algebraMap Habiro M t = s) (x : M) :
    φ.hom (s * x) = t • φ.hom x := by
  rw [← hs, map_mul, AlgHom.commutes, Algebra.smul_def]

private theorem stageClass_scalar (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (n : ℕ) (c : S) (x : (((stage A V).blocks n).GνSystem ν).limit) :
    stageClass ν A V n ((((stage A V).blocks n).GνSystem ν).of (algebraMap S _ c) * x) =
      algebraMap S Habiro c • stageClass ν A V n x := by
  let φ := (colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌
  have hx : φ.hom ((((stage A V).blocks n).GνSystem ν).of (algebraMap S _ c) * x) =
      algebraMap S Habiro c • φ.hom x := by
    exact map_scalar_mul φ (envelope_scalar ((stage A V).blocks n) ν c) x
  let g := ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).inv
  exact (congrArg g.hom hx).trans (map_smul g.hom _ _)

private theorem stageClass_sub (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (n : ℕ) (x y : (((stage A V).blocks n).GνSystem ν).limit) :
    stageClass ν A V n (x - y) = stageClass ν A V n x - stageClass ν A V n y := by
  let φ := (colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌
  let g := ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).inv
  exact (congrArg g.hom (map_sub φ.hom x y)).trans (map_sub g.hom _ _)

end StageDifferential

section Symbols

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The differential of a
labelled cochain is exactly `t_m` times the product of the divided differences
of all its labels in the next degree, starting with the coefficient. -/
theorem stageClass_symbol_d (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ)
    (u : Fin n → (((stage A V).blocks n).GνSystem ν).limit)
    (v : Fin (n+1) → (((stage A V).blocks (n+1)).GνSystem ν).limit)
    (hu : ∀ i, (((stage A V).blocks n).GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
      labelPower ν A V n e i.succ (j i.succ) - labelPower ν A V n e i.castSucc (j i.succ))
    (hv : ∀ i, (((stage A V).blocks (n+1)).GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
      labelPower ν A V (n+1) e i.succ (j i) - labelPower ν A V (n+1) e i.castSucc (j i)) :
    (E[ν,A].d n ((n : ℤ) + 1)).hom
        (stageClass ν A V n (labelPower ν A V n e 0 (j 0) * ∏ i, u i)) =
      algebraMap S Habiro (cycl m) • stageClass ν A V (n+1) (∏ i, v i) := by
  refine (stageClass_d ν A V n _).trans ?_
  refine Eq.trans ?_ (stageClass_scalar ν A V (n+1) (cycl m) _)
  apply congrArg (stageClass ν A V (n+1))
  let U := (stage A V).blocks n
  let W := (stage A V).blocks (n+1)
  let s := (U.GνSystem ν).of (algebraMap S _ (cycl m))
  let t := (W.GνSystem ν).of (algebraMap S _ (cycl m))
  have ht : IsLeftRegular t := enlargedEnvelope_regular W ν hm (isCyclOrQInt_cycl m)
  exact alternating_symbol (n := n) (ι := Fin V.val.card)
    (B := (U.GνSystem ν).limit) (R := (W.GνSystem ν).limit)
    (fun k => blockHom ν A V (n := n) (l := n+1) k.succAbove) s t ht
    (fun k => blockHom_scalar ν A V (n := n) (l := n+1) k.succAbove (cycl m))
    (labelPower ν A V n e) (labelPower ν A V (n+1) e)
    (fun k => blockHom_labelPower ν A V (n := n) (l := n+1) k.succAbove e) j u v hu hv

/-- Paper: ADII Theorem 10.5.1 (proof), pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). Cochain witnesses for the last clause of `beta_normalization`,
before the identification with differential forms. -/
theorem beta_normalization_symbols (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m) :
    let t := algebraMap S Habiro (cycl m)
    ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ),
      ((e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) →
      let Y := labelPower ν A V n e
      let U := (stage A V).blocks n
      ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
        (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
          Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
        x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) := by
  intro t V n j e he Y U
  choose u hu using fun i : Fin n =>
    labelPower_difference ν A hm V n i.castSucc i.succ (j i.succ) he
  choose v hv using fun i : Fin (n+1) =>
    labelPower_difference ν A hm V (n+1) i.castSucc i.succ (j i) he
  refine ⟨u, ⟨_, ?_⟩, hu, rfl⟩
  exact (mem_decalageCycles_iff t E[ν,A] n _).mpr
    ⟨_, (stageClass_symbol_d ν A hm V n j e u v hu hv).symm⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. For any witnesses as in
`beta_normalization_symbols`, the divided differential has the positive product
representative. This product is a cocycle even before reduction modulo `t_m`. -/
theorem decalageD_symbol (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ)
    (u : Fin n → (((stage A V).blocks n).GνSystem ν).limit)
    (v : Fin (n+1) → (((stage A V).blocks (n+1)).GνSystem ν).limit)
    (hu : ∀ i, (((stage A V).blocks n).GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
      labelPower ν A V n e i.succ (j i.succ) - labelPower ν A V n e i.castSucc (j i.succ))
    (hv : ∀ i, (((stage A V).blocks (n+1)).GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
      labelPower ν A V (n+1) e i.succ (j i) - labelPower ν A V (n+1) e i.castSucc (j i))
    (x : decalageCycles (algebraMap S Habiro (cycl m)) E[ν,A] n)
    (hx : x.val = stageClass ν A V n (labelPower ν A V n e 0 (j 0) * ∏ i, u i)) :
    let t := algebraMap S Habiro (cycl m)
    let reg := nerve_regular ν A hm (isCyclOrQInt_cycl m)
    (decalageD t E[ν,A] reg n x).val = stageClass ν A V (n+1) (∏ i, v i) ∧
      (E[ν,A].d (n+1) (n+1+1)).hom (stageClass ν A V (n+1) (∏ i, v i)) = 0 := by
  intro t reg
  have h : decalageDiv t E[ν,A] reg n x = stageClass ν A V (n+1) (∏ i, v i) := by
    apply reg (n+1)
    exact (smul_decalageDiv t E[ν,A] reg n x).trans
      ((congrArg (E[ν,A].d n (n+1)).hom hx).trans (stageClass_symbol_d ν A hm V n j e u v hu hv))
  exact ⟨h, (congrArg (E[ν,A].d (n+1) (n+1+1)).hom h.symm).trans (d_decalageDiv t E[ν,A] reg n x)⟩

open scoped TensorProduct ChangeOfRings

private theorem specialized_bockstein_mk {R T : Type} [CommRing R] [CommRing T]
    (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (reg : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* T) (i : ℤ) (x : decalageCycles t K i) :
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t K reg
    ((G.obj W).d i (i+1)).hom
        ((1 : T) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t K i) x)) =
      (1 : T) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t K (i+1))
        (decalageD t K reg i x)) := by
  intro G W
  exact (ModuleCat.ExtendScalars.map_tmul f (W.d i (i+1)) 1 (Submodule.Quotient.mk x)).trans
    (congrArg ((ModuleCat.extendRestrictScalarsAdj f).unit.app (W.X (i+1)))
      (bockstein_d_mk t K reg i x))

/-- Paper: Complete Theorem I.3.1.3.1 and Example I.3.1.3.2, pp. 76, 78. In every
degree the Bockstein of a labelled symbol is represented by the ordered product
for `da₀ ∧ ⋯ ∧ daₙ`, both over Habiro's ring and after extension to `k_m`. -/
theorem beta_normalization_symbols_d (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card)
    (e : ℕ) (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let reg := nerve_regular ν A hm (isCyclOrQInt_cycl m)
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t E[ν,A] reg
    let Y := labelPower ν A V n e
    let Z := labelPower ν A V (n+1) e
    let U := (stage A V).blocks n
    let U' := (stage A V).blocks (n+1)
    ∀ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) →
      x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) →
      ∃ (v : Fin (n+1) → (U'.GνSystem ν).limit)
          (y : decalageCycles t E[ν,A] (↑(n+1 : ℕ) : ℤ)),
        (∀ i, (U'.GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
          Z i.succ (j i) - Z i.castSucc (j i)) ∧
        y.val = stageClass ν A V (n+1) (∏ i, v i) ∧
        (W.d n (↑(n+1 : ℕ) : ℤ)).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ∧
        ((G.obj W).d n (↑(n+1 : ℕ) : ℤ)).hom
            ((1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x)) =
          (1 : k) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] (↑(n+1 : ℕ) : ℤ)) y) := by
  intro k t reg G W Y Z U U' u x hu hx
  choose v hv using fun i : Fin (n+1) =>
    labelPower_difference ν A hm V (n+1) i.castSucc i.succ (j i) he
  exact ⟨v, decalageD t E[ν,A] reg n x, hv, (decalageD_symbol ν A hm V n j e u v hu hv x hx).1,
    bockstein_d_mk t E[ν,A] reg n x, specialized_bockstein_mk t E[ν,A] reg (zetaHom m) n x⟩

/-- Paper: ADII Example 10.5.1, pp. 38–39 (Complete, Example I.3.1.3.2,
p. 78). The degree-zero sign for any label. In particular at `m = e = 2`
the Bockstein of `[X²]` is `+[u₀₁]` for `t₂ u₀₁ = X₁² − X₀²`. -/
theorem bockstein_labelPower (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (i : Fin V.val.card) (e : ℕ)
    (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let t := algebraMap S Habiro (cycl m)
    let reg := nerve_regular ν A hm (isCyclOrQInt_cycl m)
    let U := (stage A V).blocks 1
    ∃ (x : decalageCycles t E[ν,A] 0) (u : (U.GνSystem ν).limit)
        (y : decalageCycles t E[ν,A] 1),
      x.val = stageClass ν A V 0 (labelPower ν A V 0 e 0 i) ∧
      (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u =
        labelPower ν A V 1 e 1 i - labelPower ν A V 1 e 0 i ∧
      y.val = stageClass ν A V 1 u ∧
      (E[ν,A].d 0 1).hom x.val = t • y.val ∧ (E[ν,A].d 1 2).hom y.val = 0 ∧
      bocksteinD t E[ν,A] reg 0 (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  intro t reg U
  obtain ⟨a, x, ha, hx⟩ := beta_normalization_symbols ν A hm V 0 (fun _ => i) e he
  obtain ⟨u, hu⟩ := labelPower_difference ν A hm V 1 0 1 i he
  have hv := decalageD_symbol ν A hm V 0 (fun _ => i) e a (fun _ => u) ha
    (fun j => by fin_cases j; exact hu) x hx
  refine ⟨x, u, decalageD t E[ν,A] reg 0 x, ?_, hu, ?_, ?_, d_decalageDiv t E[ν,A] reg 0 x, rfl⟩
  · simpa only [Fin.prod_univ_zero, mul_one] using hx
  · exact hv.1.trans (congrArg (stageClass ν A V 1) (Fin.prod_univ_one (fun _ => u)))
  · exact (smul_decalageDiv t E[ν,A] reg 0 x).symm

end Symbols

section UnitCoefficient

private theorem change_lift {R : Type} [CommRing R] (t : R)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (y : decalageCycles t K i)
    (z w : K.X i) (hw : t • w = z - y.val) :
    ∃ y' : decalageCycles t K i, y'.val = z ∧
      Submodule.Quotient.mk (p := bocksteinRel t K i) y = Submodule.Quotient.mk y' := by
  have hd : z - y.val ∈ decalageCycles t K i := by
    rw [← hw, mem_decalageCycles_iff]
    exact ⟨_, (map_smul (K.d i (i+1)).hom t w).symm⟩
  have hz := (decalageCycles t K i).add_mem hd y.property
  rw [sub_add_cancel] at hz
  refine ⟨⟨z, hz⟩, rfl, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
  exact Submodule.mem_comap.mpr (Submodule.mem_sup_left ⟨w, hw⟩)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Multiplication by the
labelled lift of one gives the same class as the scalar one, even though
these two lifts need only agree modulo `t_m`. -/
theorem stageClass_unit_coefficient (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (i : Fin V.val.card) (hi : (V.val.equivFin.symm i).val = 1)
    {e : ℕ} (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let t := algebraMap S Habiro (cycl m)
    ∀ (a : (((stage A V).blocks n).GνSystem ν).limit) (y : decalageCycles t E[ν,A] n),
      y.val = stageClass ν A V n a →
      ∃ y' : decalageCycles t E[ν,A] n,
        y'.val = stageClass ν A V n (labelPower ν A V n e 0 i * a) ∧
        Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) y = Submodule.Quotient.mk y' := by
  intro t a y hy
  obtain ⟨u, hu⟩ := labelPower_one ν A hm V n i hi he
  refine change_lift t E[ν,A] n y _ (stageClass ν A V n (u * a)) ?_
  refine (stageClass_scalar ν A V n (cycl m) _).symm.trans ?_
  rw [← mul_assoc, hu, sub_mul, one_mul, stageClass_sub, hy]

end UnitCoefficient

section DifferentialForms

open scoped TensorProduct ChangeOfRings

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The generating form
`a₀ da₁ ∧ ⋯ ∧ daₙ` in integer degree `n`, with each `aᵢ` given by a label. -/
@[expose] def labelForm (T : Type) [CommRing T] (A : SmoothZ) (V : generatingSets A.obj)
    (n : ℕ) (j : Fin (n+1) → Fin V.val.card) :
    ((deRhamComplexOver T A).extend ComplexShape.embeddingUpNat).X n :=
  let D := deRhamComplexOver T A
  let a := fun i => (1 : T) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
  let α : D.X n := a 0 • exteriorPower.ιMulti (T ⊗[ℤ] A.obj) n
    (fun i => KaehlerDifferential.D T (T ⊗[ℤ] A.obj) (a i.succ))
  (D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv α

/-- Adding a label for one gives a labelled expression for the exterior derivative. -/
private theorem labelForm_d (T : Type) [CommRing T] (A : SmoothZ) (V W : generatingSets A.obj)
    (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (j' : Fin (n+2) → Fin W.val.card)
    (h₀ : (W.val.equivFin.symm (j' 0)).val = 1)
    (hs : ∀ i, (W.val.equivFin.symm (j' i.succ)).val = (V.val.equivFin.symm (j i)).val) :
    (((deRhamComplexOver T A).extend ComplexShape.embeddingUpNat).d n (↑(n+1 : ℕ) : ℤ)).hom
      (labelForm T A V n j) = labelForm T A W (n+1) j' := by
  let D := KaehlerDifferential.deRhamComplex T (T ⊗[ℤ] A.obj)
  let a := fun i => (1 : T) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
  let b := fun i => (1 : T) ⊗ₜ[ℤ] (W.val.equivFin.symm (j' i)).val
  let α : D.X n := a 0 • exteriorPower.ιMulti (T ⊗[ℤ] A.obj) n
    (fun i => KaehlerDifferential.D T (T ⊗[ℤ] A.obj) (a i.succ))
  let β : D.X (n+1) := b 0 • exteriorPower.ιMulti (T ⊗[ℤ] A.obj) (n+1)
    (fun i => KaehlerDifferential.D T (T ⊗[ℤ] A.obj) (b i.succ))
  have hd : (D.d n (n+1)).hom α = β := by
    have hb : b 0 = 1 := by simp only [b, h₀, Algebra.TensorProduct.one_def]
    have hb' (i : Fin (n+1)) : b i.succ = a i := congrArg ((1 : T) ⊗ₜ[ℤ] ·) (hs i)
    dsimp only [D, β]
    rw [KaehlerDifferential.deRhamComplex_d, hb, one_smul]
    simp only [hb']
    exact KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := T) n a
  exact (extend_d_inv D n α).trans (congrArg (D.extendXIso ComplexShape.embeddingUpNat
    (i := n+1) (i' := (↑(n+1 : ℕ) : ℤ)) rfl).inv hd)

private theorem transfer_product (ν : Enlargement) (A : SmoothZ) {m : ℕ}
    (V W : generatingSets A.obj) (h : V.val ⊆ W.val) (n e : ℕ)
    (j : Fin n → Fin V.val.card) (u : Fin n → (((stage A V).blocks n).GνSystem ν).limit)
    (hu : ∀ i, (((stage A V).blocks n).GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
      labelPower ν A V n e i.succ (j i) - labelPower ν A V n e i.castSucc (j i)) :
    let l := labelMap (𝟙 A) V W (fun _ hx => h hx)
    let U := (stage A W).blocks n
    let Y := labelPower ν A W n e
    ∃ v : Fin n → (U.GνSystem ν).limit,
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
        Y i.succ (l (j i)) - Y i.castSucc (l (j i))) ∧
      stageClass ν A V n (∏ i, u i) = stageClass ν A W n (∏ i, v i) := by
  intro l U Y
  obtain ⟨g, hg, hY, hstage⟩ := stageClass_enlarge ν A V W h n
  refine ⟨fun i => g (u i), fun i => ?_, ?_⟩
  · have hi := congrArg g (hu i)
    rw [map_mul, hg, g.map_sub, hY, hY] at hi
    exact hi
  · exact (hstage _).symm.trans (congrArg (stageClass ν A W n) (map_prod g u Finset.univ))

/-- To express the derivative in the same convention, adjoin a label for one
and transport all the differences, in order, to the larger generating set. -/
private theorem unit_product_symbol (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    (V : generatingSets A.obj) (n : ℕ) (j : Fin n → Fin V.val.card)
    (e : ℕ) (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord))
    (u : Fin n → (((stage A V).blocks n).GνSystem ν).limit)
    (hu : ∀ i, (((stage A V).blocks n).GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
      labelPower ν A V n e i.succ (j i) - labelPower ν A V n e i.castSucc (j i)) :
    let t := algebraMap S Habiro (cycl m)
    ∀ y : decalageCycles t E[ν,A] n, y.val = stageClass ν A V n (∏ i, u i) →
      ∃ (W : generatingSets A.obj) (j' : Fin (n+1) → Fin W.val.card),
        V.val ⊆ W.val ∧ (W.val.equivFin.symm (j' 0)).val = 1 ∧
        (∀ i, (W.val.equivFin.symm (j' i.succ)).val = (V.val.equivFin.symm (j i)).val) ∧
        let Y := labelPower ν A W n e
        let U := (stage A W).blocks n
        ∃ (v : Fin n → (U.GνSystem ν).limit) (z : decalageCycles t E[ν,A] n),
          (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
            Y i.succ (j' i.succ) - Y i.castSucc (j' i.succ)) ∧
          z.val = stageClass ν A W n (Y 0 (j' 0) * ∏ i, v i) ∧
          Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) y = Submodule.Quotient.mk z := by
  classical
  intro t y hy
  have h : V.val ⊆ insert 1 V.val := Finset.subset_insert _ _
  let W : generatingSets A.obj := ⟨insert 1 V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono h))⟩
  let b := W.val.equivFin ⟨1, Finset.mem_insert_self _ _⟩
  let l := labelMap (𝟙 A) V W (fun _ hx => h hx)
  let j' : Fin (n+1) → Fin W.val.card := Fin.cons b (l ∘ j)
  have hb : (W.val.equivFin.symm b).val = 1 :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  obtain ⟨v, hv, hprod⟩ := transfer_product ν A V W h n e j u hu
  obtain ⟨z, hz, heq⟩ := stageClass_unit_coefficient ν A hm W n b hb he _ y (hy.trans hprod)
  refine ⟨W, j', h, ?_, ?_, v, z, ?_, ?_, heq⟩
  · simpa only [j', Fin.cons_zero] using hb
  · intro i
    simp only [j', Fin.cons_succ, Function.comp_apply, l, labelMap, Equiv.symm_apply_apply]
    rfl
  · simpa only [j', Fin.cons_succ, Function.comp_apply] using hv
  · simpa only [j', Fin.cons_zero] using hz

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76, lines 3062–3083.
The two differentials preserve the pairing of forms with labelled representatives.
For every pair in degree `n`, there is a common tuple of labels in an enlarged
generating set giving both the de Rham differential and the specialized Bockstein.
Its labels are `1, a₀, …, aₙ` in this order. This is a statement on representatives
and does not assume the existence of a comparison map. -/
theorem beta_normalization_symbols_compatible (ν : Enlargement) (A : SmoothZ)
    {m : ℕ} [NeZero m] (hm : 1 < m) (V : generatingSets A.obj) (n : ℕ)
    (j : Fin (n+1) → Fin V.val.card) (e : ℕ)
    (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let D := (deRhamComplexOver k A).extend ComplexShape.embeddingUpNat
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl m))
    let Y := labelPower ν A V n e
    let U := (stage A V).blocks n
    ∀ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) →
      x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) →
      ∃ (V' : generatingSets A.obj) (j' : Fin (n+2) → Fin V'.val.card),
        V.val ⊆ V'.val ∧ (V'.val.equivFin.symm (j' 0)).val = 1 ∧
        (∀ i, (V'.val.equivFin.symm (j' i.succ)).val = (V.val.equivFin.symm (j i)).val) ∧
        (D.d n (↑(n+1 : ℕ) : ℤ)).hom (labelForm k A V n j) = labelForm k A V' (n+1) j' ∧
        let Y' := labelPower ν A V' (n+1) e
        let U' := (stage A V').blocks (n+1)
        ∃ (v : Fin (n+1) → (U'.GνSystem ν).limit)
            (z : decalageCycles t E[ν,A] (↑(n+1 : ℕ) : ℤ)),
          (∀ i, (U'.GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
            Y' i.succ (j' i.succ) - Y' i.castSucc (j' i.succ)) ∧
          z.val = stageClass ν A V' (n+1) (Y' 0 (j' 0) * ∏ i, v i) ∧
          ((G.obj W).d n (↑(n+1 : ℕ) : ℤ)).hom
              ((1 : k) ⊗ₜ[Habiro,zetaHom m]
                (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x)) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] (↑(n+1 : ℕ) : ℤ)) z) := by
  intro k t D G W Y U u x hu hx
  obtain ⟨w, y, hw, hy, _, hd⟩ := beta_normalization_symbols_d ν A hm V n j e he u x hu hx
  obtain ⟨V', j', hsub, h₀, hs, v, z, hv, hz, heq⟩ :=
    unit_product_symbol ν A hm V (n+1) j e he w hw y hy
  refine ⟨V', j', hsub, h₀, hs, labelForm_d k A V V' n j j' h₀ hs, v, z, hv, hz, ?_⟩
  exact hd.trans (congrArg ((ModuleCat.extendRestrictScalarsAdj (zetaHom m)).unit.app
    (W.X (↑(n+1 : ℕ) : ℤ))) heq)

end DifferentialForms

end Masullo.ADII.Hab
