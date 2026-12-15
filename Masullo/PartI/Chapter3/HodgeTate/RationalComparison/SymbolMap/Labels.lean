module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Symbols

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

Lift every element of the algebra to a powered label in the common nerve.
The defining ideal controls all ring relations after power substitution. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "C[" ν "," A "," n "]" =>
  (Functor.obj (Masullo.ADII.Hab.common (enlargedData ν) A) ⦋n⦌ : CommAlgCat Habiro)
local notation "tₘ[" m "]" => (algebraMap S Habiro (cycl m))

local notation "P[" n "]" => MvPolynomial (Fin n) S

section Labels

private def exponent (ν : Enlargement) (m : ℕ) : ℕ := by
  classical
  exact if IsPrimePow m ∨ ν = .ad then m else 1

private theorem exponent_spec (ν : Enlargement) (m : ℕ) :
    (exponent ν m = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
    (exponent ν m = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord) := by
  unfold exponent
  split
  · exact Or.inl ⟨rfl, by assumption⟩
  · rename_i h
    exact Or.inr ⟨rfl, fun hp => h (.inl hp), by cases ν <;> simp_all⟩

variable (ν : Enlargement) (A : SmoothZ)

private theorem stage_exists (s : Finset A.obj) :
    ∃ V : generatingSets A.obj, s ⊆ V.val := by
  classical
  obtain ⟨W⟩ := (generatingSets_filtered A).nonempty
  exact ⟨⟨W.val ∪ s, top_unique (W.property.symm.trans_le
    (Algebra.adjoin_mono Finset.subset_union_left))⟩, Finset.subset_union_right⟩

private theorem has_label (a : A.obj) :
    ∃ V : generatingSets A.obj, ∃ i : Fin V.val.card, (V.val.equivFin.symm i).val = a := by
  obtain ⟨V, h⟩ := stage_exists A {a}
  exact ⟨V, V.val.equivFin ⟨a, h (Finset.mem_singleton_self a)⟩,
    congrArg Subtype.val (V.val.equivFin.symm_apply_apply _)⟩

private def inc (V : generatingSets A.obj) (n : ℕ) :
    (((stage A V).blocks n).GνSystem ν).limit →+* C[ν,A,n] :=
  ((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom.toRingHom

private theorem inc_enlarge (V W : generatingSets A.obj) (h : V.val ⊆ W.val) (n e : ℕ)
    (b : Fin (n+1)) (i : Fin V.val.card) :
    let j := labelMap (𝟙 A) V W (fun _ hx => h hx) i
    inc ν A V n (labelPower ν A V n e b i) = inc ν A W n (labelPower ν A W n e b j) := by
  intro j
  obtain ⟨g, _, hg, hstage⟩ := stageClass_enlarge ν A V W h n
  apply (ModuleCat.mono_iff_injective ((totalComplex (enlargedData ν) A).extendXIso
    ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv).mp inferInstance
  exact (hstage _).symm.trans (congrArg (stageClass ν A W n) (hg e b i))

private theorem inc_eq (V W : generatingSets A.obj) (n e : ℕ) (b : Fin (n+1))
    (i : Fin V.val.card) (j : Fin W.val.card)
    (h : (V.val.equivFin.symm i).val = (W.val.equivFin.symm j).val) :
    inc ν A V n (labelPower ν A V n e b i) = inc ν A W n (labelPower ν A W n e b j) := by
  classical
  obtain ⟨Z, hZ⟩ := stage_exists A (V.val ∪ W.val)
  have hV := Finset.Subset.trans Finset.subset_union_left hZ
  have hW := Finset.Subset.trans Finset.subset_union_right hZ
  have hl : labelMap (𝟙 A) V Z (fun _ hx => hV hx) i =
      labelMap (𝟙 A) W Z (fun _ hx => hW hx) j := by
    apply Z.val.equivFin.symm.injective
    apply Subtype.ext
    simp only [labelMap, Equiv.symm_apply_apply]
    exact h
  rw [inc_enlarge ν A V Z hV, inc_enlarge ν A W Z hW, hl]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The lift of a label
in vertex `b`, using any finite generating set containing it. -/
def symbolLift (m n : ℕ) (b : Fin (n+1)) (a : A.obj) : C[ν,A,n] :=
  let V := (has_label A a).choose
  inc ν A V n (labelPower ν A V n (exponent ν m) b (has_label A a).choose_spec.choose)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The powered label
is independent of the stage already as a cochain, in both exponent branches. -/
theorem symbolLift_label {m e : ℕ}
    (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord))
    (V : generatingSets A.obj) (n : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    symbolLift ν A m n b (V.val.equivFin.symm i).val =
      ((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom (labelPower ν A V n e b i) := by
  have heq : exponent ν m = e := by
    unfold exponent
    rcases he with ⟨rfl, h⟩ | ⟨rfl, h, rfl⟩
    · exact ite_eq_left h
    · exact ite_eq_right (fun hp => h (hp.resolve_right (fun hh => nomatch hh)))
  rw [symbolLift, heq]
  exact inc_eq ν A _ V n e b _ i (has_label A _).choose_spec.choose_spec

private theorem inc_scalar (V : generatingSets A.obj) (n : ℕ) (c : S)
    (x : (((stage A V).blocks n).GνSystem ν).limit) :
    let U := (stage A V).blocks n
    inc ν A V n ((U.GνSystem ν).of (algebraMap S _ c) * x) =
      algebraMap S Habiro c • inc ν A V n x := by
  intro U
  have hs : algebraMap Habiro (U.enlargedEnvelope ν) (algebraMap S Habiro c) =
      (U.GνSystem ν).of (algebraMap S _ c) :=
    habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ c
  rw [map_mul, Algebra.smul_def]
  refine congrArg (· * inc ν A V n x) ((congrArg (inc ν A V n) hs.symm).trans ?_)
  exact (((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom.commutes (algebraMap S Habiro c))

/-- The same label at any two vertices agrees modulo the primitive divisor. -/
theorem symbolLift_sub {m : ℕ} (hm : 1 < m) (n : ℕ) (b c : Fin (n+1)) (a : A.obj) :
    ∃ w, tₘ[m] • w = symbolLift ν A m n b a - symbolLift ν A m n c a := by
  obtain ⟨V, i, rfl⟩ := has_label A a
  have he := exponent_spec ν m
  obtain ⟨u, hu⟩ := labelPower_difference ν A hm V n c b i he
  refine ⟨inc ν A V n u, (inc_scalar ν A V n (cycl m) u).symm.trans ?_⟩
  rw [hu, RingHom.map_sub, symbolLift_label ν A he, symbolLift_label ν A he]
  rfl

end Labels

section Relations

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R]

private theorem adams_X (U : ToricPresentation r R) (i : Fin r) {m : ℕ} (hm : m ≠ 0) :
    U.toAmbient.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact U.toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp hm
    rw [← U.toAmbient.special.adams_adams, hb hb₀, ← U.toAmbient.special.coe_adamsRingHom ha₀,
      map_pow, U.toAmbient.special.coe_adamsRingHom ha₀, ha ha₀, ← pow_mul]

private theorem substitution_dvd (U : ToricPresentation r R) (ν : Enlargement)
    {m : ℕ} (hm : 1 < m) :
    ∃ g : P[r] →+* U.enlarged ν,
      (∀ i, g (MvPolynomial.X i) = ofPν U ν (MvPolynomial.X i ^ exponent ν m)) ∧
      ∀ x ∈ U.J, algebraMap S (U.enlarged ν) (cycl m) ∣ g x := by
  let f := (U.toEnlarged ν).comp (algebraMap P[r] (U.toAmbient.Bf U.J))
  have hf (x : P[r]) : (f x : Localization (commonDenominators r)) = algebraMap P[r] _ x :=
    U.toCommon.commutes x
  rcases exponent_spec ν m with ⟨he, h⟩ | ⟨he, h, rfl⟩
  · have hm₀ := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)
    refine ⟨f.comp (U.toAmbient.special.adamsRingHom hm₀), fun i => ?_, fun x hx => ?_⟩
    · rw [RingHom.comp_apply, U.toAmbient.special.coe_adamsRingHom, adams_X U i hm₀, he]
      rfl
    · exact Ideal.mem_span_singleton.mp
        (U.Jν_le ν hm (Ideal.subset_span ⟨x, hx, Or.inl ⟨h, by
          rw [RingHom.comp_apply, U.toAmbient.special.coe_adamsRingHom, hf]⟩⟩))
  · refine ⟨f, fun i => ?_, fun x hx => ?_⟩
    · rw [he, pow_one]
      rfl
    · exact Ideal.mem_span_singleton.mp (U.Jν_le .ord hm (Ideal.subset_span
        ⟨x, hx, Or.inr ⟨fun hp => h (hp.resolve_right (fun hh => nomatch hh)), hf x⟩⟩))

variable (ν : Enlargement) (A : SmoothZ)

/-- Realize finitely many lifts by one polynomial map that takes all relations
of the presentation to multiples of the primitive divisor. -/
private theorem simultaneous (s : Finset A.obj) {m : ℕ} (hm : 1 < m) (n : ℕ) :
    ∃ (B : Type) (_inst : CommRing B) (f : B →+* S ⊗[ℤ] A.obj) (g : B →+* C[ν,A,n]),
      (∀ a ∈ s, ∃ x, f x = (1 : S) ⊗ₜ[ℤ] a ∧ g x = symbolLift ν A m n 0 a) ∧
      ∀ x, f x = 0 → ∃ w, tₘ[m] • w = g x := by
  obtain ⟨V, hV⟩ := stage_exists A s
  let U := (stage A V).blocks n
  obtain ⟨g, hg, hd⟩ := substitution_dvd U ν hm
  let F := (inc ν A V n).comp (U.GνSystem ν).of
  refine ⟨_, inferInstance, U.ε.toRingHom, F.comp g, ?_, ?_⟩
  · intro a ha
    let i := V.val.equivFin ⟨a, hV ha⟩
    have hi : (V.val.equivFin.symm i).val = a :=
      congrArg Subtype.val (V.val.equivFin.symm_apply_apply _)
    refine ⟨MvPolynomial.X (finProdFinEquiv ((0 : Fin (n+1)), i)), ?_, ?_⟩
    · change U.ε _ = _
      rw [show U.ε = _ from (stage A V).blocks_eval n, ToricPresentation.blockEval,
        MvPolynomial.aeval_X, Equiv.symm_apply_apply, stage_eval, hi]
    · rw [RingHom.comp_apply, hg, ← hi, symbolLift_label ν A (exponent_spec ν m)]
      rfl
  · intro x hx
    obtain ⟨y, hy⟩ := hd x (RingHom.mem_ker.mpr hx)
    refine ⟨F y, ?_⟩
    rw [RingHom.comp_apply F g, hy, map_mul]
    exact (inc_scalar ν A V n (cycl m) ((U.GνSystem ν).of y)).symm.trans
      (map_mul (inc ν A V n) _ _)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The cochain lifts preserve
one, addition and multiplication modulo `t_m`. -/
theorem symbolLift_relations {m : ℕ} (hm : 1 < m) (n : ℕ) (a b : A.obj) :
    let Y := symbolLift ν A m n 0
    (∃ w, tₘ[m] • w = Y 1 - 1) ∧
    (∃ w, tₘ[m] • w = Y (a + b) - (Y a + Y b)) ∧
    (∃ w, tₘ[m] • w = Y (a * b) - Y a * Y b) := by
  classical
  intro Y
  obtain ⟨B, _, f, g, h, hd⟩ := simultaneous ν A {1, a, b, a + b, a * b} hm n
  obtain ⟨u, fu, gu⟩ := h 1 (by simp)
  obtain ⟨x, fx, gx⟩ := h a (by simp)
  obtain ⟨y, fy, gy⟩ := h b (by simp)
  obtain ⟨z, fz, gz⟩ := h (a + b) (by simp)
  obtain ⟨w, fw, gw⟩ := h (a * b) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have ht := hd (u - 1) (by rw [map_sub, fu, map_one, Algebra.TensorProduct.one_def, sub_self])
    rw [map_sub, gu, map_one] at ht
    exact ht
  · have ht := hd (z - (x + y)) (by
      rw [map_sub, fz, map_add, fx, fy, TensorProduct.tmul_add, sub_self])
    rw [map_sub, gz, map_add, gx, gy] at ht
    exact ht
  · have ht := hd (w - x * y) (by
      rw [map_sub, fw, map_mul, fx, fy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sub_self])
    rw [map_sub, gw, map_mul, gx, gy] at ht
    exact ht

end Relations

section Faces

open ToricPresentation SimplexCategory

private theorem map_ofP {r s : ℕ} {R : Type} [CommRing R] [Algebra S R]
    {U : ToricPresentation r R} {W : ToricPresentation s R}
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ W.J)
    (ν : Enlargement) (x : P[r]) :
    ((enlargedData ν).map g hg).hom ((U.GνSystem ν).of (ofPν U ν x)) =
      (W.GνSystem ν).of (ofPν W ν (g.toRingHom x)) := by
  refine ((U.GνSystem ν).map_of (W.GνSystem ν) (enlargedMap g hg ν) id monotone_id
    (enlargedMap_Gν g hg ν) _).trans (congrArg (W.GνSystem ν).of ?_)
  apply Subtype.ext
  change ToricPresentation.commonMap g (ofPν U ν x) = _
  exact (congrArg (ToricPresentation.commonMap g) (U.toCommon.commutes x)).trans
    ((IsLocalization.map_eq (commonDenominators_le_comap g) x).trans
      (W.toCommon.commutes _).symm)

/-- The cofaces reindex the lifted coordinates in the common nerve. -/
theorem symbolLift_face (ν : Enlargement) (A : SmoothZ) (m n : ℕ)
    (k : Fin (n+2)) (b : Fin (n+1)) (a : A.obj) :
    ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ k)).hom (symbolLift ν A m n b a) =
      symbolLift ν A m (n+1) (k.succAbove b) a := by
  obtain ⟨V, i, rfl⟩ := has_label A a
  rw [symbolLift_label ν A (exponent_spec ν m), symbolLift_label ν A (exponent_spec ν m)]
  let φ := colimit.ι (stages (enlargedData ν) A) V
  refine (ConcreteCategory.congr_hom (φ.naturality (δ k)).symm _).trans ?_
  apply congrArg (φ.app ⦋n+1⦌).hom
  refine (map_ofP (blockPresentationMap (stage A V) (a := n) (b := n+1) k.succAbove)
    (blockPresentationMap_J (stage A V) k.succAbove) ν
      (MvPolynomial.X (finProdFinEquiv (b, i)) ^ exponent ν m)).trans ?_
  rw [blockPresentationMap_toRingHom, map_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
    blockIndex, Equiv.symm_apply_apply]
  rfl

end Faces

end Masullo.ADII.Hab
