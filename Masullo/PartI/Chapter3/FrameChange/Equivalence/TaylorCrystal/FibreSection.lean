module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RelativeFlat
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Normal
import Mathlib.Data.Nat.Pairing

/-! Complete I.3.5.7, p. 112. The actual closed fibre is a direct
summand of a free module even over a non-noetherian coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {d : ℕ} {A B : Type} {p : ℕ} [Fact p.Prime] [CommRing B] [DeltaRing p B] [CommRing A]
local notation "P(" L ")" => MvPolynomial (Fin d × ℕ) L
private def index (i : Fin d × ℕ) := Nat.pair i.1.val i.2

private theorem constants (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : Fin d → B) (a : B →+* A) (ha : a q = 1) (hpA : (p : A) = 0)
    (i j : Fin d × ℕ) (h : index i < index j) :
    probe A j (reduced hp q c a i) = Polynomial.C (reduced hp q c a i) := by
  let g := (probe A j).comp (MvPolynomial.map a)
  let K := (Polynomial.C : P(A) →+* _).range
  have hg : g (C q) = 1 := by rw [RingHom.comp_apply,map_C,ha,map_one,map_one]
  have hK : (p : Polynomial P(A)) = 0 := by
    rw [← map_natCast ((Polynomial.C : P(A) →+* _).comp C),hpA,map_zero]
  have hC (b) : g (C b) ∈ K := by
    rw [RingHom.comp_apply,map_C,probe_C]
    exact Set.mem_range_self _
  have hX (m) (hm : m ≤ i.2) : g (X (i.1,m)) ∈ K := by
    have hn : (i.1,m) ≠ j := by
      rintro rfl
      rcases hm.eq_or_lt with he | he
      · exact h.ne (by rw [he])
      · exact h.not_ge (Nat.pair_lt_pair_right _ he).le
    rw [RingHom.comp_apply,map_X,probe_other _ _ hn]
    exact Set.mem_range_self _
  have he : g (relation (Fin d) hp q c i.1 i.2) ∈ K := by
    cases ht : i.2 with
    | zero =>
      rw [relation_zero hp q c i.1 g hg hK]
      exact K.neg_mem (K.pow_mem (K.sub_mem (hX _ (Nat.zero_le _)) (hC _)) _)
    | succ n =>
      obtain ⟨u,hu,v,hv,hm⟩ := relation_succ hp q hq c i.1 n g hg hK K hC
        (fun m h => hX _ (by omega))
      rw [hm]
      exact K.add_mem (K.add_mem (K.pow_mem (hX _ ht.ge) _) (K.mul_mem hu (hX _ ht.ge))) hv
  obtain ⟨z,hz⟩ := he
  have heq : Polynomial.C z = probe A j (reduced hp q c a i) := hz
  have hv := eval_probe j (reduced hp q c a i)
  rw [← heq, Polynomial.eval_C] at hv
  rw [← heq,hv]

private theorem leading [Nontrivial P(A)] (hp : IsRegular (p : B)) (q : B)
    (hq : delta p q = 0) (c : Fin d → B) (a : B →+* A) (ha : a q = 1) (hpA : (p : A) = 0)
    (i : Fin d × ℕ) :
    ∃ f : Polynomial P(A), f.Monic ∧ 0 < f.degree ∧
      f ∣ probe A i (reduced hp q c a i) ∧ probe A i (reduced hp q c a i) ∣ f := by
  let g := (probe A i).comp (MvPolynomial.map a)
  let K := (Polynomial.C : P(A) →+* _).range
  have hg : g (C q) = 1 := by rw [RingHom.comp_apply,map_C,ha,map_one,map_one]
  have hK : (p : Polynomial P(A)) = 0 := by
    rw [← map_natCast ((Polynomial.C : P(A) →+* _).comp C),hpA,map_zero]
  have hC (b) : g (C b) ∈ K := by
    rw [RingHom.comp_apply,map_C,probe_C]
    exact Set.mem_range_self _
  have hX (m) (hm : m < i.2) : g (X (i.1,m)) ∈ K := by
    have hn : (i.1,m) ≠ i := fun he => hm.ne (congrArg Prod.snd he)
    rw [RingHom.comp_apply,map_X,probe_other _ _ hn]
    exact Set.mem_range_self _
  have he : g (X i) = Polynomial.X := by rw [RingHom.comp_apply,map_X,probe_self]
  change ∃ f : Polynomial P(A), f.Monic ∧ 0 < f.degree ∧
    f ∣ g (relation _ hp q c i.1 i.2) ∧ g (relation _ hp q c i.1 i.2) ∣ f
  rcases i with ⟨i,_|n⟩
  · obtain ⟨b,hb⟩ := hC (c i)
    rw [relation_zero hp q c i g hg hK, he, ← hb]
    have hm := Polynomial.monic_X_sub_C b
    refine ⟨_, hm.pow p, ?_, dvd_neg.mpr (dvd_refl _), neg_dvd.mpr (dvd_refl _)⟩
    rw [Polynomial.degree_eq_natDegree (hm.pow p).ne_zero, hm.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
    exact_mod_cast (Fact.out : p.Prime).pos
  · obtain ⟨_,⟨u,hu⟩,_,⟨v,hv⟩,hm⟩ := relation_succ hp q hq c i n g hg hK K hC
      (fun m h => hX m (Nat.lt_succ_of_le h))
    rw [hm,he,← hu,← hv,add_assoc]
    refine ⟨_, Polynomial.monic_X_pow_add ?_, ?_, dvd_refl _, dvd_refl _⟩
    · exact lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    · rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      · exact_mod_cast (Fact.out : p.Prime).pos
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- A linear representative modulo all equations simultaneously. -/
theorem fibre_section (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : Fin d → B) (a : B →+* A) (ha : a q = 1) (hpA : (p : A) = 0) :
    let L := Ideal.span (Set.range (reduced hp q c a))
    ∃ u : P(A) →ₗ[A] P(A), (∀ x ∈ L, u x = 0) ∧ ∀ x, u x - x ∈ L := by
  rcases subsingleton_or_nontrivial P(A) with h | h
  · exact ⟨0, fun _ _ => rfl, fun x => by rw [Subsingleton.elim (_ - x) 0]; exact Ideal.zero_mem _⟩
  refine split_triangular _ index ?_ (constants hp q hq c a ha hpA) (leading hp q hq c a ha hpA)
  intro i j h
  obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext h₁) h₂

end Masullo.ADII.Scholze.TaylorCrystal.Relative
