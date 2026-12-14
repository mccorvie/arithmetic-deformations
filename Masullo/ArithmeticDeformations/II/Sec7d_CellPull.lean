module

public import Masullo.ArithmeticDeformations.II.Sec7d_CellChains
public import Masullo.ArithmeticDeformations.II.Sec7d_KoszulOrder

/-!
# Restricting the weights along finite injections

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
For the tensor powers of the resolution of the constant diagram on Δ,
`pull` keeps the simplices indexed by the injection and puts them in the
specified order. A discarded vertex contributes a factor of one. A discarded
positive-dimensional simplex kills the generator.

The boundary calculation treats each factor separately. At a retained factor
the Koszul sign intertwines the two prefix signs. At a discarded factor the
only faces that can survive come from an edge, whose endpoints restrict to
the same generator with opposite coefficients.

Use `pull_gen_of_supported` or `pull_gen_of_pos` when the support is known,
and `pull_gen_zero` in degree zero. For products, `supported_sumMap_iff` and
`koszul_pull_sumMap` split the support test and the sign by blocks.
-/

public section
noncomputable section

namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory SimplexCategory

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {b c : SimplexCategory} {n m : ℕ}

/-- All positive dimensions occur in the image of the embedding. -/
@[expose] def Supported (u : I ↪ J) (d : J → ℕ) : Prop :=
  ∀ j ∉ Set.range u, d j = 0

theorem supported_refl (d : I → ℕ) : Supported (.refl I) d :=
  fun i hi ↦ (hi ⟨i, rfl⟩).elim

/-- The support test for a composite is exactly the two successive tests. -/
theorem supported_trans_iff (u : I ↪ J) (v : J ↪ K) (d : K → ℕ) :
    Supported (u.trans v) d ↔ Supported v d ∧ Supported u (d ∘ v) := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ h k ?_, fun j hj ↦ h (v j) ?_⟩
    · rintro ⟨i, rfl⟩
      exact hk ⟨u i, rfl⟩
    · rintro ⟨i, hi⟩
      exact hj ⟨i, v.injective hi⟩
  · rintro ⟨hv, hu⟩ k hk
    by_cases h : k ∈ Set.range v
    · obtain ⟨j, rfl⟩ := h
      apply hu j
      rintro ⟨i, rfl⟩
      exact hk ⟨i, rfl⟩
    · exact hv k h

/-- Each factor of a degree-zero cell is a vertex. -/
theorem dim_zero (x : Cells J b 0) (j : J) : x.1.val j = 0 :=
  Finset.sum_eq_zero_iff.mp x.1.property j (Finset.mem_univ j)

theorem supported_zero (u : I ↪ J) (x : Cells J b 0) : Supported u x.1.val :=
  fun j _ ↦ dim_zero x j

/-- Restrict the tuple of simplices. The support hypothesis preserves its degree. -/
@[expose] def restrictCell (u : I ↪ J) (x : Cells J b n) (h : Supported u x.1.val) :
    Cells I b n :=
  ⟨⟨x.1.val ∘ u, (Fintype.sum_of_injective u u.injective _ _ h (fun _ ↦ rfl)).trans
    x.1.property⟩, fun i ↦ x.2 (u i)⟩

@[simp] theorem coord_restrictCell (u : I ↪ J) (x : Cells J b n) (h : Supported u x.1.val)
    (i : I) : coord (restrictCell u x h) i = coord x (u i) := rfl

@[simp] theorem dim_restrictCell (u : I ↪ J) (x : Cells J b n) (h : Supported u x.1.val) :
    (restrictCell u x h).1.val = x.1.val ∘ u := rfl

@[simp] theorem restrictCell_refl (x : Cells I b n) :
    restrictCell (.refl I) x (supported_refl _) = x := rfl

/-- Two restrictions retain precisely the simplices indexed by the composite. -/
theorem restrictCell_trans (u : I ↪ J) (v : J ↪ K) (x : Cells K b n)
    (hv : Supported v x.1.val) (hu : Supported u (restrictCell v x hv).1.val) :
    restrictCell u (restrictCell v x hv) hu =
      restrictCell (u.trans v) x ((supported_trans_iff u v _).mpr ⟨hv, hu⟩) := rfl

theorem restrictCell_post (u : I ↪ J) (g : b ⟶ c) (x : Cells J b n) (h : Supported u x.1.val) :
    restrictCell u (post g x) h = post g (restrictCell u x h) := rfl

/-- Deleting a vertex in a retained factor does not affect the support test. -/
theorem supported_face_iff (u : I ↪ J) (x : Cells J b (n + 1)) (i : I)
    (hi : x.1.val (u i) = m + 1) (a : Fin (m + 2)) :
    Supported u (face x (u i) hi a).1.val ↔ Supported u x.1.val := by
  have he (j : J) (hj : j ∉ Set.range u) :
      (face x (u i) hi a).1.val j = x.1.val j :=
    dim_face_ne x hi a (fun e ↦ hj ⟨i, e.symm⟩)
  exact ⟨fun h j hj ↦ (he j hj).symm.trans (h j hj),
    fun h j hj ↦ (he j hj).trans (h j hj)⟩

/-- Restriction commutes with every face in a retained factor. -/
theorem restrictCell_face (u : I ↪ J) (x : Cells J b (n + 1)) (h : Supported u x.1.val)
    (i : I) (hi : x.1.val (u i) = m + 1) (a : Fin (m + 2)) :
    restrictCell u (face x (u i) hi a) ((supported_face_iff u x i hi a).mpr h) =
      face (restrictCell u x h) i hi a := by
  apply cells_ext
  intro j
  rw [coord_restrictCell]
  by_cases e : j = i
  · subst j
    exact (coord_face_self x (u i) hi a).trans
      (coord_face_self (restrictCell u x h) i hi a).symm
  · exact (coord_face_ne x hi a (u.injective.ne e)).trans
      (coord_face_ne (restrictCell u x h) (i := i) hi a e).symm

section Restriction

variable (R : Type) [CommRing R] (r : LinearOrder I) (s : LinearOrder J)
  (t : LinearOrder K) (u : I ↪ J) (v : J ↪ K)

open scoped Classical in
/-- The component at a simplex in a fixed degree, extended linearly from cells. -/
def pullApp (n : ℕ) (b : SimplexCategory) :
    (modules R J n).obj b ⟶ (modules R I n).obj b :=
  ModuleCat.freeDesc (M := (modules R I n).obj b)
    (TypeCat.ofHom fun x : Cells J b n ↦
      if h : Supported u x.1.val then
        (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) • gen R (restrictCell u x h)
      else 0)

open scoped Classical in
theorem pullApp_gen (x : Cells J b n) :
    (pullApp R r s u n b).hom (gen R x) =
      if h : Supported u x.1.val then
        (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) • gen R (restrictCell u x h)
      else 0 := by
  unfold pullApp gen
  exact ModuleCat.freeDesc_apply _ x

/-- Postcomposition in Δ commutes with signed restriction. -/
theorem pullApp_naturality (n : ℕ) (g : b ⟶ c) :
    (modules R J n).map g ≫ pullApp R r s u n c =
      pullApp R r s u n b ≫ (modules R I n).map g := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    map_gen, pullApp_gen, pullApp_gen]
  by_cases h : Supported u x.1.val
  · rw [dite_eq_left (show Supported u (post g x).1.val from h), dite_eq_left h,
      map_smul, map_gen, restrictCell_post]
    rfl
  · rw [dite_eq_right (show ¬Supported u (post g x).1.val from h), dite_eq_right h, map_zero]

section Boundary

-- Move the change of order through a face and then restore the original prefix.
private theorem face_sign (x : Cells J b (n + 1)) (h : Supported u x.1.val)
    (i : I) (hi : x.1.val (u i) = m + 1) (a : Fin (m + 2)) :
    (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) *
        (-1 : R) ^ prefixDegree r (x.1.val ∘ u) i =
      (-1 : R) ^ prefixDegree s x.1.val (u i) *
        (koszul (restrictOrder u s) r ((face x (u i) hi a).1.val ∘ u) : R) := by
  have he := koszul_mul_prefixSign (restrictOrder u s) r
    (x.1.val ∘ u) ((face x (u i) hi a).1.val ∘ u) i
    (hi.trans (congrArg Nat.succ (dim_face_self x (u i) hi a).symm))
    (fun _ hj ↦ (dim_face_ne x hi a (u.injective.ne hj)).symm)
  rw [← prefixSign_restrict u s x.1.val h i] at he
  have hR := congrArg (fun z : ℤ ↦ (z : R)) he
  simp only [Int.cast_mul, prefixSign, Int.cast_pow, Int.cast_neg, Int.cast_one] at hR
  exact hR

-- One face of a retained factor, including both signs except for its vertex sign.
private theorem pullApp_face (x : Cells J b (n + 1)) (h : Supported u x.1.val)
    (i : I) (hi : x.1.val (u i) = m + 1) (a : Fin (m + 2)) :
    (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) •
        (-1 : R) ^ prefixDegree r (x.1.val ∘ u) i •
          gen R (face (restrictCell u x h) i hi a) =
      (-1 : R) ^ prefixDegree s x.1.val (u i) •
        (pullApp R r s u n b).hom (gen R (face x (u i) hi a)) := by
  rw [pullApp_gen, dite_eq_left ((supported_face_iff u x i hi a).mpr h),
    restrictCell_face, smul_smul, smul_smul, face_sign R r s u x h i hi a]

/-- The signed boundary in a retained factor commutes with restriction. -/
theorem pullApp_axis (i : I) (n : ℕ) (b : SimplexCategory) :
    pullApp R r s u (n + 1) b ≫ axis R r i n b =
      axis R s (u i) n b ≫ pullApp R r s u n b := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    pullApp_gen]
  cases hi : x.1.val (u i) with
  | zero =>
    rw [axis_gen_zero R s x (u i) hi, map_zero]
    split
    · rename_i h
      rw [map_smul, axis_gen_zero R r (restrictCell u x h) i hi, smul_zero]
    · exact map_zero _
  | succ m =>
    rw [axis_gen_succ R s x (u i) hi, map_smul, map_sum]
    split
    · rename_i h
      rw [map_smul, axis_gen_succ R r (restrictCell u x h) i hi, dim_restrictCell]
      simp only [Finset.smul_sum, map_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_comm _ ((-1 : R) ^ a.val), smul_comm _ ((-1 : R) ^ a.val),
        smul_comm ((-1 : R) ^ prefixDegree s x.1.val (u i)) ((-1 : R) ^ a.val)]
      exact congrArg (fun z ↦ (-1 : R) ^ a.val • z) (pullApp_face R r s u x h i hi a)
    · rename_i h
      have hz (a : Fin (m + 2)) : ¬Supported u (face x (u i) hi a).1.val :=
        mt (supported_face_iff u x i hi a).mp h
      simp only [map_zero, map_smul, pullApp_gen, dite_eq_right (hz _), smul_zero,
        Finset.sum_const_zero]

-- Even when a discarded factor has dimension one, so its faces might survive,
-- changing the deleted vertex cannot change the restricted cell or its sign.
private theorem pullApp_face_eq (x : Cells J b (n + 1)) (j : J) (hj : j ∉ Set.range u)
    (e : x.1.val j = m + 1) (a t : Fin (m + 2)) :
    (pullApp R r s u n b).hom (gen R (face x j e a)) =
      (pullApp R r s u n b).hom (gen R (face x j e t)) := by
  have hd : (face x j e a).1.val = (face x j e t).1.val := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [dim_face_self, dim_face_self]
    · rw [dim_face_ne x e a hk, dim_face_ne x e t hk]
  rw [pullApp_gen, pullApp_gen]
  by_cases h : Supported u (face x j e a).1.val
  · have ht : Supported u (face x j e t).1.val := hd ▸ h
    rw [dite_eq_left h, dite_eq_left ht]
    have hc : restrictCell u (face x j e a) h = restrictCell u (face x j e t) ht := by
      apply cells_ext
      intro i
      have ne : u i ≠ j := fun he ↦ hj ⟨i, he⟩
      rw [coord_restrictCell, coord_restrictCell, coord_face_ne x e a ne, coord_face_ne x e t ne]
    rw [hc, hd]
  · have ht : ¬Supported u (face x j e t).1.val := hd ▸ h
    rw [dite_eq_right h, dite_eq_right ht]

/-- Every boundary in a discarded factor maps to zero, including the two
endpoints of a discarded edge, which cancel after restriction. -/
theorem axis_pullApp_of_notMem (j : J) (hj : j ∉ Set.range u) (n : ℕ) (b : SimplexCategory) :
    axis R s j n b ≫ pullApp R r s u n b = 0 := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  cases e : x.1.val j with
  | zero => rw [axis_gen_zero R s x j e, map_zero]
  | succ m =>
    rw [axis_gen_succ R s x j e, map_smul, map_sum]
    cases m with
    | zero =>
      rw [Fin.sum_univ_two, map_smul, map_smul, pullApp_face_eq R r s u x j hj e 0 1]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_one_smul,
        add_neg_cancel, smul_zero]
    | succ k =>
      have hz (a : Fin (k + 1 + 2)) : ¬Supported u (face x j e a).1.val :=
        fun h ↦ Nat.succ_ne_zero k ((dim_face_self x j e a).symm.trans (h j hj))
      simp only [map_smul, pullApp_gen, dite_eq_right (hz _), smul_zero,
        Finset.sum_const_zero]

end Boundary

/-- Signed restriction in one degree, natural in the target simplex. -/
@[expose] def pullDegree (n : ℕ) : modules R J n ⟶ modules R I n where
  app := pullApp R r s u n
  naturality _ _ := pullApp_naturality R r s u n

/-- Restriction intertwines the total internal differentials. -/
theorem pullDegree_differential (n : ℕ) :
    pullDegree R r s u (n + 1) ≫ differential R r n =
      differential R s n ≫ pullDegree R r s u n := by
  apply NatTrans.ext
  funext b
  rw [NatTrans.comp_app, NatTrans.comp_app]
  unfold pullDegree differential
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  exact Fintype.sum_of_injective u u.injective _ _
    (fun j hj ↦ axis_pullApp_of_notMem R r s u j hj n b)
    (fun i ↦ pullApp_axis R r s u i n b)

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: contravariant restriction of the tensor powers of the
resolution along a finite injection, with the two orders chosen independently. -/
@[expose] def pull : chains R s ⟶ chains R r :=
  ChainComplex.ofHom (pullDegree R r s u) fun n ↦ by
    rw [chains_d, chains_d]
    exact pullDegree_differential R r s u n

theorem pull_f (n : ℕ) : (pull R r s u).f n = pullDegree R r s u n := rfl

theorem pull_f_app (n : ℕ) (b : SimplexCategory) :
    ((pull R r s u).f n).app b = pullApp R r s u n b := rfl

open scoped Classical in
/-- Formula on any generator, including the test for discarded positive dimensions. -/
theorem pull_gen (x : Cells J b n) :
    (((pull R r s u).f n).app b).hom (gen R x) =
      if h : Supported u x.1.val then
        (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) • gen R (restrictCell u x h)
      else 0 :=
  pullApp_gen R r s u x

/-- If every discarded simplex is a vertex, only the sign for reordering remains. -/
theorem pull_gen_of_supported (x : Cells J b n) (h : Supported u x.1.val) :
    (((pull R r s u).f n).app b).hom (gen R x) =
      (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) • gen R (restrictCell u x h) := by
  rw [pull_gen, dite_eq_left h]

theorem pull_gen_of_not_supported (x : Cells J b n) (h : ¬Supported u x.1.val) :
    (((pull R r s u).f n).app b).hom (gen R x) = 0 := by
  rw [pull_gen, dite_eq_right h]
  rfl

/-- A single positive dimension outside the image kills the generator. -/
theorem pull_gen_of_pos (x : Cells J b n) (j : J) (hj : j ∉ Set.range u)
    (h : 0 < x.1.val j) :
    (((pull R r s u).f n).app b).hom (gen R x) = 0 :=
  pull_gen_of_not_supported R r s u x (fun hs ↦ h.ne' (hs j hj))

/-- In degree zero the restriction simply selects the given vertices. -/
@[simp] theorem pull_gen_zero (x : Cells J b 0) :
    (((pull R r s u).f 0).app b).hom (gen R x) =
      gen R (restrictCell u x (supported_zero u x)) := by
  rw [pull_gen_of_supported R r s u x (supported_zero u x)]
  simp only [koszul, Function.comp_apply, dim_zero, Nat.zero_mul, pow_zero, ite_self,
    Finset.prod_const_one, Int.cast_one, one_smul]
  rfl

/-- Chain maps out of the cell complex agree if they agree on every generator. -/
theorem chains_hom_ext {C : ChainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℕ}
    {f g : chains R r ⟶ C}
    (h : ∀ (n : ℕ) (b : SimplexCategory) (x : Cells I b n),
      ((f.f n).app b).hom (gen R x) = ((g.f n).app b).hom (gen R x)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply NatTrans.ext
  funext b
  exact gen_ext R (I := I) (n := n) (b := b) (h n b)

/-- Restriction along the identity, with the order unchanged, fixes every cell. -/
@[simp] theorem pull_id : pull R r r (.refl I) = 𝟙 (chains R r) := by
  apply chains_hom_ext
  intro n b x
  have he : restrictOrder (.refl I) r = r := LinearOrder.ext_lt fun _ _ ↦ Iff.rfl
  rw [pull_gen_of_supported R r r _ x (supported_refl _), he, koszul_refl, Int.cast_one,
    one_smul, restrictCell_refl, HomologicalComplex.id_f, NatTrans.id_app, ModuleCat.hom_id]
  rfl

/-- The sign of a composite on the surviving cells is independent of the
intermediate order. The discarded dimensions in the intermediate tuple
vanish, so they contribute no crossings. -/
theorem koszul_pull_trans (d : K → ℕ) (hu : Supported u (d ∘ v)) :
    koszul (restrictOrder v t) s (d ∘ v) *
        koszul (restrictOrder u s) r ((d ∘ v) ∘ u) =
      koszul (restrictOrder (u.trans v) t) r (d ∘ u.trans v) := by
  rw [koszul_restrict u _ _ (d ∘ v) hu, koszul_cocycle]
  rfl

/-- Componentwise composition of signed restrictions. -/
theorem pullApp_comp (n : ℕ) (b : SimplexCategory) :
    pullApp R s t v n b ≫ pullApp R r s u n b = pullApp R r t (u.trans v) n b := by
  apply gen_ext R
  intro x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, pullApp_gen R s t, pullApp_gen R r t]
  by_cases hv : Supported v x.1.val
  · rw [dite_eq_left hv, map_smul, pullApp_gen]
    by_cases hu : Supported u (restrictCell v x hv).1.val
    · have h := (supported_trans_iff u v x.1.val).mpr ⟨hv, hu⟩
      rw [dite_eq_left hu, dite_eq_left h, restrictCell_trans, dim_restrictCell, smul_smul,
        ← Int.cast_mul, koszul_pull_trans r s t u v x.1.val hu]
    · have h : ¬Supported (u.trans v) x.1.val :=
        fun e ↦ hu ((supported_trans_iff u v _).mp e).2
      rw [dite_eq_right hu, smul_zero, dite_eq_right h]
  · have h : ¬Supported (u.trans v) x.1.val :=
      fun e ↦ hv ((supported_trans_iff u v _).mp e).1
    rw [dite_eq_right hv, map_zero, dite_eq_right h]

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: strict contravariant composition, with arbitrary orders
on the three finite index types, including empty types. -/
@[simp] theorem pull_comp :
    pull R s t v ≫ pull R r s u = pull R r t (u.trans v) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply NatTrans.ext
  funext b
  exact pullApp_comp R r s t u v n b

end Restriction

section Blocks

variable {L : Type} [Fintype L] (r : LinearOrder I) (s : LinearOrder J)
  (t : LinearOrder K) (q : LinearOrder L) (u : I ↪ J) (w : K ↪ L)

/-- For the external product, test the two blocks of dimensions independently. -/
theorem supported_sumMap_iff (d : J → ℕ) (e : L → ℕ) :
    Supported (u.sumMap w) (Sum.elim d e) ↔ Supported u d ∧ Supported w e := by
  constructor
  · intro h
    refine ⟨fun j hj ↦ h (.inl j) ?_, fun l hl ↦ h (.inr l) ?_⟩
    · rintro ⟨i | k, he⟩
      · exact hj ⟨i, Sum.inl.inj he⟩
      · cases he
    · rintro ⟨i | k, he⟩
      · cases he
      · exact hl ⟨k, Sum.inr.inj he⟩
  · rintro ⟨hu, hw⟩ (j | l) h
    · apply hu j
      rintro ⟨i, rfl⟩
      exact h ⟨.inl i, rfl⟩
    · apply hw l
      rintro ⟨k, rfl⟩
      exact h ⟨.inr k, rfl⟩

/-- Restriction of a block order retains the order of the two blocks. -/
theorem restrictOrder_sumMap :
    restrictOrder (u.sumMap w) (sumLexOrder s q) =
      sumLexOrder (restrictOrder u s) (restrictOrder w q) := by
  apply LinearOrder.ext_lt
  rintro (i | k) (i' | k') <;>
    simp only [restrictOrder_lt, Function.Embedding.coe_sumMap, Sum.map_inl,
      Sum.map_inr, sumLexOrder_lt, Sum.lex_inl_inl, Sum.lex_inr_inr, Sum.lex_inr_inl,
      Sum.Lex.sep]

/-- The sign for restricting a product of cells is the product of the
two restriction signs, with no extra crossings between blocks. -/
theorem koszul_pull_sumMap (d : J → ℕ) (e : L → ℕ) :
    koszul (restrictOrder (u.sumMap w) (sumLexOrder s q)) (sumLexOrder r t)
        (Sum.elim d e ∘ u.sumMap w) =
      koszul (restrictOrder u s) r (d ∘ u) * koszul (restrictOrder w q) t (e ∘ w) := by
  have hd : Sum.elim d e ∘ u.sumMap w = Sum.elim (d ∘ u) (e ∘ w) := by
    funext z
    cases z <;> rfl
  rw [restrictOrder_sumMap, hd, koszul_sumLexOrder]

end Blocks

end Masullo.ADII.Higher.Weighted.Cell
