module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Shape
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Intersection
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Thickening
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete I.3.5.7, p. 112. The closed-fibre presentation for
adjoining a toric point is flat even after arbitrary base change. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {ι A B : Type} {p : ℕ} [Fact p.Prime] [CommRing B] [DeltaRing p B] [CommRing A]
local notation "P(" L ")" => MvPolynomial (ι × ℕ) L

/-- The δ-relations after changing coefficients. -/
@[expose] def reduced (hp : IsRegular (p : B)) (q : B) (c : ι → B)
    (a : B →+* A) (j : ι × ℕ) : P(A) :=
  MvPolynomial.map a (relation ι hp q c j.1 j.2)

private theorem previous {L : Type} [CommRing L] (hp : IsRegular (p : B))
    (q : B) (hq : delta p q = 0) (c : ι → B)
    (g : P(B) →+* L) (hg : g (C q) = 1) (hpL : (p : L) = 0)
    (K : Subring L) (hC : ∀ b, g (C b) ∈ K) (i : ι) (n : ℕ)
    (hX : ∀ m ≤ n, g (X (i,m)) ∈ K) :
    g (relation ι hp q c i n) ∈ K := by
  cases n with
  | zero =>
    rw [relation_zero hp q c i g hg hpL]
    exact K.neg_mem (K.pow_mem (K.sub_mem (hX _ le_rfl) (hC _)) _)
  | succ n =>
    obtain ⟨a,ha,b,hb,he⟩ := relation_succ hp q hq c i n g hg hpL K hC
      (fun m hm => hX _ (Nat.le_succ_of_le hm))
    rw [he]
    exact K.add_mem (K.add_mem (K.pow_mem (hX _ le_rfl) _) (K.mul_mem ha (hX _ le_rfl))) hb

private theorem current {L : Type} [CommRing L] (hp : IsRegular (p : B))
    (q : B) (hq : delta p q = 0) (c : ι → B)
    (g : P(B) →+* Polynomial L) (hg : g (C q) = 1) (hpL : (p : Polynomial L) = 0)
    (hC : ∀ b, g (C b) ∈ (Polynomial.C : L →+* _).range) (i : ι) (n : ℕ)
    (hX : ∀ m < n, g (X (i,m)) ∈ (Polynomial.C : L →+* _).range)
    (he : g (X (i,n)) = Polynomial.X) :
    IsRegular (g (relation ι hp q c i n)) := by
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := hC (c i)
    rw [relation_zero hp q c i g hg hpL, he, ← hb]
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    simp only [neg_mul, neg_inj] at h
    exact ((Polynomial.monic_X_sub_C b).pow p).isRegular.left h
  | succ n =>
    obtain ⟨a,⟨u,hu⟩,b,⟨v,hv⟩,hm⟩ := relation_succ hp q hq c i n g hg hpL _ hC
      (fun m h => hX m (Nat.lt_succ_of_le h))
    rw [hm, he, ← hu, ← hv, add_assoc]
    apply Polynomial.Monic.isRegular
    apply Polynomial.monic_X_pow_add
    exact lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem regular_after (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : ι → B) (a : B →+* A) (I : Ideal A) (ha : a q - 1 ∈ I) (hpA : (p : A) ∈ I)
    (s : Finset (ι × ℕ)) (i : ι × ℕ) (hi : i ∉ s)
    (hs : ∀ j ∈ s, j.2 ≤ i.2) :
    IsRegular (Ideal.Quotient.mk (I.map (algebraMap A P(A)) ⊔
      Ideal.span (reduced hp q c a '' (s : Set (ι × ℕ)))) (reduced hp q c a i)) := by
  let r := reduced hp q c a
  let J := I.map (algebraMap A P(A)) ⊔ Ideal.span (r '' (s : Set (ι × ℕ)))
  apply isRegular_of_variable_probe _ i
  intro T π g hc hx he hv
  let G := g.comp (MvPolynomial.map a)
  let K := (Polynomial.C : T →+* _).range
  have hz (b : A) (hb : b ∈ I) : g (C b) = 0 := by
    rw [hc, show π (C b) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap A P(A)) hb)), map_zero]
  have hG : G (C q) = 1 := by
    rw [RingHom.comp_apply, map_C]
    have heq := hz _ ha
    rw [map_sub, map_one, map_sub, map_one] at heq
    exact sub_eq_zero.mp heq
  have hK : (p : Polynomial T) = 0 := by
    simpa only [map_natCast] using hz _ hpA
  have hC (b) : G (C b) ∈ K := by
    rw [RingHom.comp_apply, map_C]
    exact ⟨_, (hc _).symm⟩
  have hX (j : ι × ℕ) (h : j ≠ i) : G (X j) ∈ K := by
    rw [RingHom.comp_apply, map_X]
    exact hx j h
  constructor
  · apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro b hb
      have h : π (C b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap A P(A)) hb))
      change g (C b) = 0
      rw [hc,h,map_zero]
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hprev := previous hp q hq c G hG hK K hC j.1 j.2
        (fun m hm => hX (j.1,m) (by
          intro hji
          have hj' : j = i := Prod.ext (show (j.1,m).1 = i.1 from congrArg Prod.fst hji)
            (le_antisymm (hs j hj) ((congrArg Prod.snd hji).symm.trans_le hm))
          exact hi (hj' ▸ hj)))
      obtain ⟨z,hz⟩ := hprev
      have hz' : Polynomial.C z = g (r j) := hz
      have h := hv (r j)
      rw [← hz', Polynomial.eval_C, show π (r j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.subset_span ⟨j,hj,rfl⟩))] at h
      change g (r j) = 0
      rw [← hz', h, map_zero]
  · exact current hp q hq c G hG hK hC i.1 i.2
      (fun m hm => hX (i.1,m) (fun h => Nat.ne_of_lt hm (congrArg Prod.snd h)))
      (by rw [RingHom.comp_apply, map_X]; exact he)

/-- The integral relations meet the ideal of the closed fibre in their product. -/
theorem intersection_closed (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : ι → B) :
    let I := Ideal.span {(p : B), q - 1}
    let L := Ideal.span (Set.range (reduced hp q c (RingHom.id B)))
    L ⊓ I.map C ≤ I.map C * L :=
  intersection_of_prefixes _ Prod.snd _ (regular_after hp q hq c (RingHom.id B) _
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (Ideal.subset_span (Set.mem_insert ..)))

/-- Flatness at every nilpotent precision, including the closed fibre. -/
theorem flat_thick (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : ι → B) (a : B →+* A) (hn : IsNilpotent (Ideal.span {(p : A), a q - 1})) :
    Module.Flat A (P(A) ⧸ Ideal.span (Set.range (reduced hp q c a))) := by
  refine flat_of_prefixes _ Prod.snd ?_
  intro J s i hi hs hL
  exact lift_regular _ (Submodule.fg_span ((Set.finite_singleton _).insert _)) hn _ hL _
    (fun K h => regular_after hp q hq c a K
      (h (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (h (Ideal.subset_span (Set.mem_insert ..))) s i hi hs) J

end Masullo.ADII.Scholze.TaylorCrystal.Relative
