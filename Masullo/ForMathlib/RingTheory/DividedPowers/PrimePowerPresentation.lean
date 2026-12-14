module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import StacksFrontier.RingTheory.Koszul.Regular
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import StacksFrontier.RingTheory.Koszul.H1RegularRingEquiv
import StacksFrontier.RingTheory.Koszul.Functoriality
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Take
import StacksFrontier.RingTheory.Koszul.Localization
import Mathlib.RingTheory.Polynomial.Quotient

/-! Saturation and rational embeddings for successive p-th power divisions. -/

public section
noncomputable section
namespace Masullo.PrimePowerPresentation
universe u

section
open MvPolynomial

section
variable {A : Type*} [CommRing A] {n : ℕ}

-- The permutation and coordinate power arguments adapt the finite Koszul calculation
-- in StacksFrontier.RingTheory.Cech.KoszulResolution (Stacks Project, Tag 0G6L).
private theorem reg_permute (f : Fin n → A) (hf : Koszul.IsKoszulRegular f)
    (σ : Equiv.Perm (Fin n)) : Koszul.IsKoszulRegular (f ∘ σ) := by
  obtain ⟨e⟩ := Koszul.seqComplex_mulVec_iso f (σ.permMatrix A)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_permutation]
      exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom A)))
  rw [Matrix.permMatrix_mulVec] at e
  exact fun i hi => (hf i hi).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso e).symm

private theorem reg_power_at (f : Fin n → A) (hf : Koszul.IsKoszulRegular f)
    (i : Fin n) (m : ℕ) : Koszul.IsKoszulRegular (Function.update f i (f i ^ (m+1))) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ := Equiv.swap i (Fin.last n)
    let s := Fin.init (f ∘ σ)
    have he (a : A) : Fin.snoc s a = (Function.update f i a) ∘ σ := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [σ]
      · have hne : σ k.castSucc ≠ i := by
          intro h
          have := congrArg σ h
          simp [σ] at this
        simp [s, hne, Fin.init]
    have h (a : A) : Koszul.IsKoszulRegularOn (Fin.snoc s a) A ↔
        Koszul.IsKoszulRegular (Function.update f i a) := by
      rw [Koszul.isKoszulRegularOn_self_iff, he]
      exact ⟨fun hh => by simpa [Function.comp_def, σ] using reg_permute _ hh σ,
        fun hh => reg_permute _ hh σ⟩
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      rw [pow_succ]
      exact (h _).mp ((Koszul.isH1RegularOn_and_isKoszulRegularOn_snoc_mul s _ _).2
        ⟨(h _).mpr ih, (h _).mpr (by simpa using hf)⟩)

/-- Raising every entry of a finite Koszul-regular family to a positive power preserves
Koszul regularity. -/
theorem reg_powers (f : Fin n → A) (hf : Koszul.IsKoszulRegular f)
    (m : ℕ) (hm : 0 < m) : Koszul.IsKoszulRegular (fun i => f i ^ m) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh (s : Finset (Fin n)) :
      Koszul.IsKoszulRegular (fun i => if i ∈ s then f i ^ (k+1) else f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | insert i s hi ih =>
      let q := fun j => if j ∈ s then f j ^ (k+1) else f j
      have hq := reg_power_at q ih i k
      have he : Function.update q i (q i ^ (k+1)) =
          fun j => if j ∈ insert i s then f j ^ (k+1) else f j := by
        funext j
        by_cases hij : j = i <;> simp [q, hij, hi]
      rwa [he] at hq
  simpa using hh Finset.univ

end

section
variable {A : Type*} [CommRing A] {σ : Type*}
private theorem mem_power_variables (u : Set σ) (k : ℕ) (y : MvPolynomial σ A) :
    y ∈ Ideal.span ((fun i => (X i : MvPolynomial σ A) ^ k) '' u) ↔
      ∀ d ∈ y.support, ∃ i ∈ u, k ≤ d i := by
  classical
  have h := @mem_ideal_span_monomial_image σ A _ y ((fun i => Finsupp.single i k) '' u)
  rw [Set.image_image] at h
  simpa only [Function.comp_def, ← X_pow_eq_monomial, Set.exists_mem_image, Finsupp.single_le_iff] using h

private theorem power_variables_regular {m : ℕ} (v : Fin m ↪ σ) (k : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ A) (List.ofFn fun i => (X (v i) : MvPolynomial σ A) ^ k) := by
  classical
  refine ⟨fun j hj => ?_⟩
  have hj' : j < m := by simpa only [List.length_ofFn] using hj
  let s : Set σ := Set.range (fun l : Fin j => v (Fin.castLE hj'.le l))
  have he : Ideal.ofList ((List.ofFn fun i => (X (v i) : MvPolynomial σ A) ^ k).take j) =
      Ideal.span ((fun i => (X i : MvPolynomial σ A) ^ k) '' s) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hj'.le, Ideal.ofList]
    congr 1
    ext y
    simp [s, List.mem_ofFn]
  rw [he, List.getElem_ofFn, Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro y hy
  apply (mem_power_variables s k y).mpr
  intro d hd
  have h' := (mem_power_variables s k _).mp hy
  let i := v ⟨j, hj'⟩
  have hsupp : Finsupp.single i k + d ∈ ((X i : MvPolynomial σ A) ^ k * y).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hd
  obtain ⟨l, hl, hle⟩ := h' _ hsupp
  refine ⟨l, hl, ?_⟩
  have hne : l ≠ i := by
    obtain ⟨z, rfl⟩ := hl
    exact fun h => z.isLt.ne (congrArg Fin.val (v.injective h))
  simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add] using hle
end

section
variable {A : Type u} [CommRing A] {σ : Type}

private theorem coeff_and_variable_powers {n m : ℕ} (f : Fin n → A) (hf : Koszul.IsKoszulRegular f)
    (v : Fin m ↪ σ) (p : ℕ) (hp : 0 < p) :
    Koszul.IsH1Regular (Fin.append (fun i => (C (f i) : MvPolynomial σ A) ^ p)
      (fun i => (X (v i)) ^ p)) := by
  let b := fun i => f i ^ p
  let I := Ideal.span (Set.range b)
  let F := fun i => (C (f i) : MvPolynomial σ A) ^ p
  have hb : Koszul.IsH1Regular F := by
    simpa only [F, b, MvPolynomial.algebraMap_eq, map_pow] using
      (Koszul.isKoszulRegular_map_of_flat (S := MvPolynomial σ A) b (reg_powers f hf p hp)).isH1Regular
  apply Koszul.isH1Regular_append F _ hb
  have he : I.map (C : A →+* MvPolynomial σ A) = Ideal.span (Set.range F) := by
    rw [Ideal.map_span, ← Set.range_comp]
    simp only [F, b, Function.comp_def, map_pow]
  let e := (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans (Ideal.quotEquivOfEq he)
  have hX (i : σ) : e (X i) = Ideal.Quotient.mk _ (X i) := by
    change Ideal.quotEquivOfEq he ((quotientEquivQuotientMvPolynomial I) (X i)) = _
    have hv : quotientEquivQuotientMvPolynomial (σ := σ) I (X i) =
        Ideal.Quotient.mk (I.map C) (X i) := eval₂Hom_X' ..
    rw [hv, Ideal.quotEquivOfEq_mk]
  let W := MvPolynomial σ (A ⧸ I)
  let Y := fun i => (X (v i) : W) ^ p
  have hy : Koszul.IsH1Regular Y :=
    ((Koszul.isKoszulRegularOn_self_iff Y).mp
      ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := W)).1
        (power_variables_regular v p))).isH1Regular
  simpa only [Y, map_pow, hX] using isH1Regular_map_ringEquiv e Y hy

/-- Regularity of a scalar descends to a quotient by a family which is H₁-regular
after reduction modulo that scalar. -/
theorem cancel_mod_span {B : Type*} [CommRing B] {b : B} (hb : IsRegular b)
    {m : ℕ} (f : Fin m → B)
    (hf : Koszul.IsH1Regular (fun i => Ideal.Quotient.mk (Ideal.span {b}) (f i)))
    {y : B} (hy : b * y ∈ Ideal.span (Set.range f)) : y ∈ Ideal.span (Set.range f) := by
  have he := Koszul.inf_span_eq_smul_span (Ideal.span {b}) f hf
  have hmem : b*y ∈ Ideal.span {b} ⊓ Ideal.span (Set.range f) :=
    ⟨Ideal.mem_span_singleton.mpr ⟨y, rfl⟩, hy⟩
  obtain ⟨z, hz, he'⟩ := Ideal.mem_span_singleton_mul.mp (he ▸ hmem)
  exact hb.left he' ▸ hz

private def lowerRelation (p : ℕ) (x : A) (i : σ) : MvPolynomial σ A := C x ^ p - (p : MvPolynomial σ A) * X i
private def upperRelation (p : ℕ) (i j : σ) : MvPolynomial σ A := X i ^ p - (p : MvPolynomial σ A) * X j

private theorem cancel_prefix {p : ℕ} (hp : 0 < p) (hr : IsRegular (p : A)) {n m : ℕ}
    (x : Fin n → A) (hreg : Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p : A)}) (x i)))
    (z : Fin n → σ) (v : Fin m ↪ σ) (w : Fin m → σ) :
    let f := Fin.append (fun i => lowerRelation p (x i) (z i)) (fun j => upperRelation p (v j) (w j))
    ∀ y : MvPolynomial σ A, (p : MvPolynomial σ A) * y ∈ Ideal.span (Set.range f) →
      y ∈ Ideal.span (Set.range f) := by
  let I : Ideal A := Ideal.span {(p : A)}
  let W := MvPolynomial σ A
  let q := Ideal.Quotient.mk I
  let F := Fin.append (fun i => lowerRelation p (x i) (z i)) (fun j => upperRelation p (v j) (w j))
  have he : I.map (C : A →+* W) = Ideal.span {(p : W)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e := (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans (Ideal.quotEquivOfEq he)
  let π := Ideal.Quotient.mk (Ideal.span {(p : W)})
  let g := map (σ := σ) q
  have hcomp (a : W) : e (g a) = π a := by
    change Ideal.quotEquivOfEq he ((quotientEquivQuotientMvPolynomial I) ((map q) a)) = π a
    have hf : (quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.toRingHom.comp g =
        Ideal.Quotient.mk (I.map C) := by
      apply ringHom_ext'
      · apply RingHom.ext
        intro y
        change quotientEquivQuotientMvPolynomial I (map q (C y)) = _
        rw [map_C]
        exact eval₂Hom_C ..
      · intro i
        change quotientEquivQuotientMvPolynomial I ((map q) (X i)) = _
        rw [map_X]
        exact eval₂Hom_X' ..
    rw [show (quotientEquivQuotientMvPolynomial I) ((map q) a) = _ from RingHom.congr_fun hf a,
      Ideal.quotEquivOfEq_mk]
  have hp0 : (p : A ⧸ I) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hp0' : (p : MvPolynomial σ (A ⧸ I)) = 0 := by
    rw [← map_natCast (C : A ⧸ I →+* _), hp0, map_zero]
  have hF : (fun i => g (F i)) =
      Fin.append (fun i => (C (q (x i)) : MvPolynomial σ (A ⧸ I)) ^ p) (fun j => X (v j) ^ p) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [F, Fin.append_left, Fin.append_right, lowerRelation, upperRelation,
        g, map_sub, map_mul, map_natCast, map_pow, map_C, map_X, hp0', zero_mul, sub_zero]
  have hg := coeff_and_variable_powers (fun i => q (x i)) hreg v p hp
  rw [← hF] at hg
  have hF' := isH1Regular_map_ringEquiv e _ hg
  simp only [hcomp] at hF'
  have hpW : IsRegular (p : W) := by
    rw [← map_natCast (C : A →+* W), C_apply]
    exact hr.monomial
  exact fun y => cancel_mod_span hpW F hF'

end

section

private theorem finite_relation_support {A L V : Type*} [CommRing A] (lo : L → A) (hi : V → A)
    {x : A} (hx : x ∈ Ideal.span (Set.range lo ∪ Set.range hi)) :
    ∃ (F : Finset L) (G : Finset V), x ∈ Ideal.span (lo '' (F : Set L) ∪ hi '' (G : Set V)) := by
  classical
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨l, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨{l}, ∅, Ideal.subset_span (Or.inl ⟨l, Finset.mem_singleton_self _, rfl⟩)⟩
    · exact ⟨∅, {v}, Ideal.subset_span (Or.inr ⟨v, Finset.mem_singleton_self _, rfl⟩)⟩
  | zero => exact ⟨∅, ∅, Ideal.zero_mem _⟩
  | add a b ha hb ia ib =>
    obtain ⟨F, G, h₁⟩ := ia
    obtain ⟨F', G', h₂⟩ := ib
    refine ⟨F ∪ F', G ∪ G', Ideal.add_mem _ (Ideal.span_mono ?_ h₁) (Ideal.span_mono ?_ h₂)⟩
    · exact Set.union_subset_union (Set.image_mono Finset.subset_union_left)
        (Set.image_mono Finset.subset_union_left)
    · exact Set.union_subset_union (Set.image_mono Finset.subset_union_right)
        (Set.image_mono Finset.subset_union_right)
  | smul a b hb ih =>
    obtain ⟨F, G, h⟩ := ih
    exact ⟨F, G, Ideal.mul_mem_left _ _ h⟩

private theorem initial_bound (D : Set ℕ) (hlower : IsLowerSet D) (F : Finset D) :
    ∃ n : ℕ, (∀ i : Fin n, i.val ∈ D) ∧ ∀ l ∈ F, l.val < n := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨0, fun i => i.elim0, by simp⟩
  let b := F.max' hF
  exact ⟨b.val+1, fun i => hlower (Nat.le_of_lt_succ i.isLt) b.property,
    fun l hl => Nat.lt_succ_of_le (F.le_max' l hl)⟩

private theorem range_fin_append {A : Type*} {n m : ℕ} (f : Fin n → A) (g : Fin m → A) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨_, (Fin.append_left ..).symm⟩
    · exact Or.inr ⟨_, (Fin.append_right ..).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd n i, Fin.append_right ..⟩

/-- Relations successively adjoining elements whose p-fold multiples are p-th powers. -/
@[expose] def divisionIdeal {A : Type*} [CommRing A] {D : Set ℕ} (p : ℕ) (x : D → A) :
    Ideal (MvPolynomial (D × ℕ) A) :=
  Ideal.span (Set.range (fun s => C (x s) ^ p - (p : MvPolynomial (D × ℕ) A) * X (s, 0)) ∪
    Set.range (fun j : D × ℕ => X j ^ p - (p : MvPolynomial (D × ℕ) A) * X (j.1, j.2+1)))

/-- The ideal of division relations is saturated at p if p is regular and every
initial coefficient sequence is Koszul-regular modulo p. -/
theorem cancel_divisionIdeal {A : Type*} [CommRing A] {D : Set ℕ} (hl : IsLowerSet D)
    (p : ℕ) (hp : 0 < p) (hr : IsRegular (p : A)) (x : D → A)
    (hx : ∀ n (hn : ∀ i : Fin n, i.val ∈ D),
      Koszul.IsKoszulRegular (fun i : Fin n =>
        Ideal.Quotient.mk (Ideal.span {(p : A)}) (x ⟨i.val, hn i⟩)))
    (y : MvPolynomial (D × ℕ) A) (hy : (p : MvPolynomial (D × ℕ) A) * y ∈ divisionIdeal p x) :
    y ∈ divisionIdeal p x := by
  classical
  let lo := fun s => lowerRelation p (x s) (s, 0)
  let hi := fun j : D × ℕ => upperRelation (A := A) p j (j.1, j.2+1)
  obtain ⟨F, G, hFG⟩ := finite_relation_support lo hi hy
  obtain ⟨n, hn, hF⟩ := initial_bound D hl F
  let l (i : Fin n) : D := ⟨i.val, hn i⟩
  let v := (Fintype.equivFin G).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ G))
  let fs := Fin.append (lo ∘ l) (hi ∘ v)
  have hmem : (p : MvPolynomial (D × ℕ) A) * y ∈ Ideal.span (Set.range fs) := by
    apply Ideal.span_mono _ hFG
    rw [range_fin_append]
    apply Set.union_subset_union
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨⟨s.val, hF s hs⟩, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨Fintype.equivFin G ⟨j, hj⟩, congrArg hi (congrArg Subtype.val
        ((Fintype.equivFin G).symm_apply_apply ⟨j, hj⟩))⟩
  have hcan := cancel_prefix hp hr (x ∘ l) (hx n hn) (fun i => (l i, 0)) v
    (fun i => ((v i).1, (v i).2 + 1)) y hmem
  apply Ideal.span_mono _ hcan
  rw [range_fin_append]
  exact Set.union_subset_union (Set.range_comp_subset_range l lo) (Set.range_comp_subset_range v hi)

end

section
variable {A : Type u} [CommRing A] {D : Set ℕ}

/-- Multiplication by a power of p takes every class into the coefficient ring. -/
theorem clear_division_denominators (p : ℕ) (x : D → A) :
    let I := divisionIdeal p x
    let V := MvPolynomial (D × ℕ) A ⧸ I
    ∀ y : V, ∃ (m : ℕ) (a : A), (p : V) ^ m * y = Ideal.Quotient.mk I (C a) := by
  let W := MvPolynomial (D × ℕ) A
  let I := divisionIdeal p x
  let V := W ⧸ I
  let q := Ideal.Quotient.mk I
  let c := q.comp (C : A →+* W)
  let Cleared := fun z : V => ∃ (m : ℕ) (a : A), (p : V) ^ m * z = c a
  have step {u v : V} (hu : Cleared u) (he : u ^ p = (p : V) * v) : Cleared v := by
    obtain ⟨m, a, hm⟩ := hu
    refine ⟨m*p+1, a^p, ?_⟩
    rw [pow_succ, mul_assoc, ← he, pow_mul, ← mul_pow, hm, map_pow]
  have low (s : D) : c (x s) ^ p = (p : V) * q (X (s, 0)) := by
    have hm : lowerRelation p (x s) (s, 0) ∈ I := Ideal.subset_span (Or.inl ⟨s, rfl⟩)
    change q (C (x s)) ^ p = (p : V) * q (X (s, 0))
    simpa only [q, lowerRelation, map_sub, map_mul, map_pow, map_natCast, sub_eq_zero] using
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have high (s : D) (n : ℕ) : q (X (s, n)) ^ p = (p : V) * q (X (s, n+1)) := by
    have hm : upperRelation (A := A) p (s, n) (s, n+1) ∈ I :=
      Ideal.subset_span (Or.inr ⟨(s, n), rfl⟩)
    simpa only [upperRelation, map_sub, map_mul, map_pow, map_natCast, sub_eq_zero] using
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hc (a : A) : Cleared (c a) := ⟨0, a, by rw [pow_zero, one_mul]⟩
  have hx (s : D) (n : ℕ) : Cleared (q (X (s, n))) := by
    induction n with
    | zero => exact step (hc (x s)) (low s)
    | succ n ih => exact step ih (high s n)
  change ∀ z : V, Cleared z
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
  change Cleared (q y)
  induction y using MvPolynomial.induction_on with
  | C a => exact hc a
  | add f g hf hg =>
    obtain ⟨m, a, ha⟩ := hf
    obtain ⟨n, b, hb⟩ := hg
    refine ⟨m+n, (p:A)^n * a + (p:A)^m * b, ?_⟩
    simp only [pow_add, map_add, map_mul, map_pow, map_natCast, mul_add, ← ha, ← hb]
    ring
  | mul_X f j hf =>
    obtain ⟨m, a, ha⟩ := hf
    obtain ⟨n, b, hb⟩ := hx j.1 j.2
    refine ⟨m+n, a*b, ?_⟩
    rw [map_mul, map_mul, ← ha, ← hb, pow_add]
    ring

/-- The recursive generators give an injective presentation as soon as the
coefficient map embeds and the finite-prefix ideals are saturated at p. -/
theorem division_quotient_embedding {T Q : Type u} [CommRing T] [CommRing Q]
    (p : ℕ) (x : D → A) (c : A →+* T) (w : D → ℕ → T)
    (h₀ : ∀ s, c (x s) ^ p = (p : T) * w s 0)
    (hw : ∀ s n, w s n ^ p = (p : T) * w s (n+1))
    (hsurj : Function.Surjective (eval₂Hom c (fun k : D × ℕ => w k.1 k.2)))
    (k : T →+* Q) (hk : Function.Injective (k.comp c))
    (hsat : ∀ f : MvPolynomial (D × ℕ) A,
      (p : MvPolynomial (D × ℕ) A) * f ∈ divisionIdeal p x → f ∈ divisionIdeal p x) :
    let V := MvPolynomial (D × ℕ) A ⧸ divisionIdeal p x
    ∃ e : V ≃+* T, Function.Injective k ∧ ∀ f,
      e (Ideal.Quotient.mk _ f) = eval₂Hom c (fun j : D × ℕ => w j.1 j.2) f := by
  let W := MvPolynomial (D × ℕ) A
  let I := divisionIdeal p x
  let V := W ⧸ I
  let G := eval₂Hom c (fun j : D × ℕ => w j.1 j.2)
  have hI : I ≤ RingHom.ker G := by
    apply Ideal.span_le.mpr
    rintro _ (⟨s, rfl⟩ | ⟨j, rfl⟩)
    · change G (lowerRelation p (x s) (s, 0)) = 0
      rw [lowerRelation, map_sub, map_mul, map_natCast, map_pow,
        eval₂Hom_C, eval₂Hom_X', h₀, sub_self]
    · change G (upperRelation p j (j.1, j.2+1)) = 0
      rw [upperRelation, map_sub, map_mul, map_natCast, map_pow,
        eval₂Hom_X', eval₂Hom_X', hw, sub_self]
  let H : V →+* T := Ideal.Quotient.lift I G hI
  have hH : Function.Surjective H := fun y => by
    obtain ⟨f, hf⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk I f, hf⟩
  have hreg : IsRegular (p : V) := by
    apply isLeftRegular_iff_isRegular.mp
    intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    apply Ideal.Quotient.eq.mpr
    apply hsat
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_natCast, mul_sub, sub_eq_zero]
    exact hab
  have hinj : Function.Injective (k.comp H) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨m, a, ha⟩ := clear_division_denominators p x z
    have he : k (c a) = 0 := by
      rw [← MvPolynomial.eval₂Hom_C c (fun j : D × ℕ => w j.1 j.2) a]
      change (k.comp H) (Ideal.Quotient.mk I (C a)) = 0
      rw [← ha, map_mul, hz, mul_zero]
    have haz : a = 0 := hk (he.trans (map_zero (k.comp c)).symm)
    exact (hreg.pow m).left (by simpa only [haz, map_zero, mul_zero] using ha)
  have hki : Function.Injective k := by
    intro a b h
    obtain ⟨a, rfl⟩ := hH a
    obtain ⟨b, rfl⟩ := hH b
    exact congrArg H (hinj h)
  exact ⟨RingEquiv.ofBijective H ⟨fun _ _ hx => hinj (congrArg k hx), hH⟩, hki, fun _ => rfl⟩

end

end

end Masullo.PrimePowerPresentation
