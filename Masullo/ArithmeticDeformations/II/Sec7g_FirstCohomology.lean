module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive

/-!
# First possible cohomology of additive hypercover sections

Paper: ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).
For the additive part of the hypercover argument, the projection to the
zero simplices detects a class in degree `n` if all columns have vanishing
cohomology below `n`. We prove this edge property directly. Subtracting a
boundary clears the first remaining column and lowers the vertical degree.
The vertical differential in column `p` has sign `(-1)^p`.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Preadditive HomologicalComplex₂ HomologicalComplex
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ToricPresentation.affineTensorSigns

section Coordinates

variable {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C upN upN) [K.HasTotal upN]

private def proj (p q n : ℕ) (h : p + q = n) :
    (K.total upN).X n ⟶ (K.X p).X q :=
  K.totalDesc (c₁₂ := upN) fun r s k =>
    if e : r = p then
      eqToHom (by
        change r + s = n at k
        obtain rfl : s = q := by omega
        rw [e])
    else 0

private lemma ι_proj (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ proj K p q n h = 𝟙 _ := by
  rw [proj, ι_totalDesc, dite_eq_left rfl, eqToHom_refl]

private lemma ι_proj_ne {p q r s n : ℕ} {h : p + q = n} {k : r + s = n} (e : p ≠ r) :
    K.ιTotal upN p q n h ≫ proj K r s n k = 0 := by
  rw [proj, ι_totalDesc, dite_eq_right e]

-- A finite antidiagonal is a biproduct. We only need the sum of the projectors.
private lemma sum_proj_ι (n : ℕ) :
    (∑ i : Fin (n + 1), proj K i (n - i) n (by omega) ≫
      K.ιTotal upN i (n - i) n (show i.val + (n - i.val) = n by omega)) = 𝟙 _ := by
  apply total.hom_ext upN
  intro p q h
  change p + q = n at h
  rw [comp_sum, Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · dsimp only
    obtain rfl : q = n - p := by omega
    rw [← Category.assoc, ι_proj, Category.id_comp, Category.comp_id]
  · intro i _ hi
    rw [← Category.assoc, ι_proj_ne K (show p ≠ i.val from fun e => hi (Fin.ext e.symm)),
      zero_comp]
  · exact fun h => (h (Finset.mem_univ _)).elim

private lemma eq_zero_of_proj {A : C} {n : ℕ} (x : A ⟶ (K.total upN).X n)
    (hx : ∀ p q, ∀ h : p + q = n, x ≫ proj K p q n h = 0) : x = 0 := by
  rw [← Category.comp_id x, ← sum_proj_ι K n, comp_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hx, zero_comp]

private lemma ι_horizontal (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ K.D₁ upN n (n + 1) =
      (K.d p (p + 1)).f q ≫ K.ιTotal upN (p + 1) q (n + 1)
        (show p + 1 + q = n + 1 by omega) := by
  rw [ι_D₁, K.d₁_eq upN (show (upN).Rel p (p + 1) from rfl) q (n + 1)
    (show p + 1 + q = n + 1 by omega)]
  exact one_smul ℤˣ _

private lemma ι_vertical (p q n : ℕ) (h : p + q = n) :
    K.ιTotal upN p q n h ≫ K.D₂ upN n (n + 1) =
      (-1 : ℤ) ^ p • ((K.X p).d q (q + 1) ≫ K.ιTotal upN p (q + 1) (n + 1)
        (show p + (q + 1) = n + 1 by omega)) := by
  rw [ι_D₂, K.d₂_eq upN p (show (upN).Rel q (q + 1) from rfl) (n + 1)
    (show p + (q + 1) = n + 1 by omega)]
  change ((-1 : ℤˣ) ^ p).val • ((K.X p).d q (q + 1) ≫ K.ιTotal upN p (q + 1) (n + 1)
    (show p + (q + 1) = n + 1 by omega)) = _
  rw [Units.val_pow_eq_pow_val]
  rfl

private lemma horizontal_proj (p q n : ℕ) (h : p + q = n) :
    K.D₁ upN n (n + 1) ≫ proj K (p + 1) q (n + 1) (by omega) =
      proj K p q n h ≫ (K.d p (p + 1)).f q := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ι_horizontal, Category.assoc, ← Category.assoc (K.ιTotal ..)]
  by_cases e : r = p
  · subst r
    obtain rfl : s = q := by omega
    rw [ι_proj, ι_proj, Category.id_comp, Category.comp_id]
  · rw [ι_proj_ne K (by omega), ι_proj_ne K e, comp_zero, zero_comp]

private lemma vertical_proj (p q n : ℕ) (h : p + q = n) :
    K.D₂ upN n (n + 1) ≫ proj K p (q + 1) (n + 1) (by omega) =
      (-1 : ℤ) ^ p • (proj K p q n h ≫ (K.X p).d q (q + 1)) := by
  apply total.hom_ext upN
  intro r s k
  change r + s = n at k
  rw [← Category.assoc, ι_vertical, zsmul_comp, Category.assoc, comp_zsmul,
    ← Category.assoc (K.ιTotal ..)]
  by_cases e : r = p
  · subst r
    obtain rfl : s = q := by omega
    rw [ι_proj, ι_proj, Category.id_comp, Category.comp_id]
  · rw [ι_proj_ne K e, ι_proj_ne K e, comp_zero, zero_comp, smul_zero, smul_zero]

private lemma horizontal_proj_zero (n : ℕ) :
    K.D₁ upN n (n + 1) ≫ proj K 0 (n + 1) (n + 1) (Nat.zero_add _) = 0 := by
  apply total.hom_ext upN
  intro r s k
  rw [← Category.assoc, ι_horizontal, Category.assoc, ι_proj_ne K (Nat.succ_ne_zero _),
    comp_zero, comp_zero]

private def columnZero : K.total upN ⟶ K.X 0 :=
  CochainComplex.ofHom (fun n => proj K 0 n n (Nat.zero_add _)) fun n => by
    rw [total_d, add_comp, horizontal_proj_zero, zero_add, vertical_proj K 0 n n (Nat.zero_add _),
      pow_zero, one_smul]

end Coordinates

section Boundaries

variable {C : Type*} [Category* C] [Abelian C]
    (K : HomologicalComplex₂ C upN upN) [K.HasTotal upN]

private lemma prev_upN (n : ℕ) : (upN).prev n = n - 1 := by
  cases n with
  | zero => exact (upN).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i)
  | succ n => exact (upN).prev_eq' (show (upN).Rel n (n + 1) from rfl)

-- Once column p vanishes, the cycle equation in column p+1 is purely vertical.
private lemma next_closed {A : C} {p q n : ℕ} (h : p + 1 + q = n)
    (x : A ⟶ (K.total upN).X n) (hx : x ≫ (K.total upN).d n (n + 1) = 0)
    (hp : x ≫ proj K p (q + 1) n (by omega) = 0) :
    (x ≫ proj K (p + 1) q n h) ≫ (K.X (p + 1)).d q (q + 1) = 0 := by
  have e := congrArg (· ≫ proj K (p + 1) (q + 1) (n + 1) (by omega)) hx
  rw [Category.assoc, total_d, add_comp, horizontal_proj K p (q + 1) n (by omega),
    vertical_proj K (p + 1) q n h, comp_add, ← Category.assoc, hp, zero_comp, zero_add,
    comp_zsmul, ← Category.assoc, zero_comp] at e
  have ee := congrArg ((-1 : ℤ) ^ (p + 1) • ·) e
  rwa [smul_smul, ← pow_add, (Even.add_self _).neg_one_pow, one_smul, smul_zero] at ee

-- Subtract the total boundary of the signed primitive in bidegree (p,q).
-- Its horizontal component only affects column p+1.
private lemma clear_column {A : C} {p q m : ℕ} (h : p + (q + 1) = m + 1)
    (x : A ⟶ (K.total upN).X (m + 1))
    (hlo : ∀ r s, ∀ k : r + s = m + 1, r < p → x ≫ proj K r s (m + 1) k = 0)
    (y : A ⟶ (K.X p).X q)
    (hy : x ≫ proj K p (q + 1) (m + 1) h = y ≫ (K.X p).d q (q + 1)) :
    ∃ w : A ⟶ (K.total upN).X m, ∀ r s, ∀ k : r + s = m + 1, r < p + 1 →
      (x - w ≫ (K.total upN).d m (m + 1)) ≫ proj K r s (m + 1) k = 0 := by
  refine ⟨(-1 : ℤ) ^ p • (y ≫ K.ιTotal upN p q m (show p + q = m by omega)), ?_⟩
  intro r s k hr
  rw [sub_comp, zsmul_comp, zsmul_comp, total_d, Category.assoc y, comp_add,
    ι_horizontal, ι_vertical, Category.assoc y, add_comp, Category.assoc, ι_proj_ne K (by omega),
    comp_zero, zero_add, zsmul_comp, Category.assoc]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with lt | rfl
  · rw [ι_proj_ne K (by omega), comp_zero, smul_zero, comp_zero, smul_zero, hlo r s k lt,
      sub_zero]
  · obtain rfl : s = q + 1 := by omega
    rw [ι_proj, Category.comp_id, comp_zsmul, smul_smul, ← pow_add,
      (Even.add_self _).neg_one_pow, one_smul, hy, sub_self]

-- A refinement is an epimorphism of test objects. It allows the lifting
-- step to use exactness without choosing splittings of module maps.
private lemma boundary_of_leading {n : ℕ}
    (hex : ∀ p q : ℕ, 0 < p → p + q = n → (K.X p).ExactAt q)
    {A : C} (p q : ℕ) (h : p + q = n)
    (x : A ⟶ (K.total upN).X n) (hx : x ≫ (K.total upN).d n (n + 1) = 0)
    (hlo : ∀ r s, ∀ k : r + s = n, r < p → x ≫ proj K r s n k = 0)
    (y : A ⟶ (K.X p).X (q - 1))
    (hy : x ≫ proj K p q n h = y ≫ (K.X p).d (q - 1) q) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (w : A' ⟶ (K.total upN).X (n - 1)),
      π ≫ x = w ≫ (K.total upN).d (n - 1) n := by
  induction q generalizing p A with
  | zero =>
    refine ⟨A, 𝟙 _, inferInstance, 0, ?_⟩
    rw [Category.id_comp, zero_comp]
    apply eq_zero_of_proj K
    intro r s k
    by_cases hr : r < p
    · exact hlo r s k hr
    obtain rfl : p = r := by omega
    obtain rfl : s = 0 := by omega
    rwa [(K.X p).shape _ _ (Nat.succ_ne_zero _), comp_zero] at hy
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨w, hw⟩ := clear_column K h x hlo y hy
      let z := x - w ≫ (K.total upN).d m (m + 1)
      have hz : z ≫ (K.total upN).d (m + 1) (m + 1 + 1) = 0 := by
        dsimp only [z]
        rw [sub_comp, hx, Category.assoc, d_comp_d, comp_zero, sub_zero]
      have k : p + 1 + q = m + 1 := by omega
      have hclosed := next_closed K k z hz (hw p (q + 1) h (by omega))
      obtain ⟨A', π, hπ, y', hy'⟩ :=
        ((K.X (p + 1)).exactAt_iff_exact_up_to_refinements (q - 1) q (q + 1)
          (prev_upN q) ((upN).next_eq' rfl)).mp (hex _ _ (by omega) k) _ hclosed
      rw [Nat.add_sub_cancel] at ih ⊢
      obtain ⟨A'', ρ, hρ, v, hv⟩ := ih (p + 1) k (π ≫ z)
        (by rw [Category.assoc, hz, comp_zero])
        (fun r s e hr => by rw [Category.assoc, hw r s e hr, comp_zero]) y'
        (by rw [Category.assoc, hy'])
      refine ⟨A'', ρ ≫ π, inferInstance, v + (ρ ≫ π) ≫ w, ?_⟩
      rw [add_comp, ← hv, ← Category.assoc, Category.assoc (ρ ≫ π) w]
      dsimp only [z]
      rw [comp_sub, sub_add_cancel]

private lemma mono_columnZero (n : ℕ)
    (hex : ∀ p q : ℕ, 0 < p → p + q = n → (K.X p).ExactAt q) :
    Mono (homologyMap (columnZero K) n) := by
  rw [mono_homologyMap_iff_up_to_refinements _ (n - 1) n (n + 1) (prev_upN n)
    ((upN).next_eq' rfl)]
  intro A x hx y hy
  exact boundary_of_leading K hex 0 n (Nat.zero_add n) x hx
    (fun r _ _ hr => (Nat.not_lt_zero r hr).elim) y hy

end Boundaries

section Projection

variable {B : Type} [CommRing B]
    (K : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. Projection of the additive
hypercover complex to its column of zero simplices. -/
def totalProjection : (additiveTotal B).obj K ⟶ K.obj ⦋0⦌ :=
  columnZero (additiveBicomplex K)

/-- The projection restricts to the identity on the zeroth column. -/
theorem ιTotal_totalProjection_f (n : ℕ) :
    (additiveBicomplex K).ιTotal upN 0 n n (Nat.zero_add n) ≫
      (totalProjection K).f n = 𝟙 _ :=
  ι_proj (additiveBicomplex K) 0 n n (Nat.zero_add n)

/-- The projection kills every summand of positive hypercover degree. -/
theorem ιTotal_totalProjection_f_of_ne {p q n : ℕ} (h : p + q = n) (hp : p ≠ 0) :
    (additiveBicomplex K).ιTotal upN p q n h ≫ (totalProjection K).f n = 0 :=
  ι_proj_ne (additiveBicomplex K) (h := h) (k := Nat.zero_add n) hp

/-- Projecting after the augmentation evaluates it at the zero simplices. -/
theorem totalAugmentation_totalProjection {L : CochainComplex (ModuleCat.{0} B) ℕ}
    (a : (Functor.const SimplexCategory).obj L ⟶ K) :
    totalAugmentation a ≫ totalProjection K = a.app ⦋0⦌ := by
  apply HomologicalComplex.hom_ext
  intro n
  erw [comp_f, totalAugmentation_f, Category.assoc, ιTotal_totalProjection_f, Category.comp_id]

/-- Projection commutes with maps of cosimplicial complexes. -/
theorem totalProjection_naturality {L : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    (f : K ⟶ L) :
    (additiveTotal B).map f ≫ totalProjection L = totalProjection K ≫ f.app ⦋0⦌ := by
  let g : additiveBicomplex K ⟶ additiveBicomplex L :=
    (AlgebraicTopology.alternatingCofaceMapComplex _).map f
  apply HomologicalComplex.hom_ext
  intro n
  change (total.map g upN).f n ≫ (totalProjection L).f n =
    (totalProjection K).f n ≫ (f.app ⦋0⦌).f n
  apply total.hom_ext upN
  intro p q h
  change p + q = n at h
  erw [← Category.assoc, ιTotal_map, Category.assoc,
    ← Category.assoc ((additiveBicomplex K).ιTotal ..)]
  by_cases hp : p = 0
  · subst p
    obtain rfl : q = n := by omega
    erw [ιTotal_totalProjection_f, ιTotal_totalProjection_f, Category.id_comp, Category.comp_id]
    rfl
  · erw [ιTotal_totalProjection_f_of_ne L h hp, ιTotal_totalProjection_f_of_ne K h hp,
      comp_zero, zero_comp]

/-- For injectivity in degree `n` it suffices that the positive columns
be exact at the corresponding terms of the degree-`n` antidiagonal. -/
theorem mono_homologyMap_totalProjection_of_diagonal (n : ℕ)
    (hex : ∀ p q : ℕ, 0 < p → p + q = n → (K.obj ⦋p⦌).ExactAt q) :
    Mono (homologyMap (totalProjection K) n) :=
  mono_columnZero (additiveBicomplex K) n hex

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. In the first possible
nonvanishing degree, cohomology of the additive total complex injects
into cohomology on the zero simplices. -/
theorem mono_homologyMap_totalProjection (n : ℕ)
    (hvan : ∀ (p : SimplexCategory) (q : ℕ), q < n → IsZero ((K.obj p).homology q)) :
    Mono (homologyMap (totalProjection K) n) := by
  apply mono_homologyMap_totalProjection_of_diagonal
  intro p q hp h
  exact ((K.obj ⦋p⦌).exactAt_iff_isZero_homology q).mpr (hvan _ _ (by omega))

/-- If the augmentation computes the additive total complex, restriction
to the zero simplices detects the first possible cohomology of the source. -/
theorem mono_homologyMap_zero_of_quasiIso_totalAugmentation
    {L : CochainComplex (ModuleCat.{0} B) ℕ} (a : (Functor.const SimplexCategory).obj L ⟶ K)
    (ha : QuasiIso (totalAugmentation a)) (n : ℕ)
    (hvan : ∀ (p : SimplexCategory) (q : ℕ), q < n → IsZero ((K.obj p).homology q)) :
    Mono (homologyMap (a.app ⦋0⦌) n) := by
  rw [← totalAugmentation_totalProjection K a, homologyMap_comp]
  have := mono_homologyMap_totalProjection K n hvan
  exact mono_comp _ _

end Projection

section BoundedBelow

open ComplexShape

/-- Reindex columns starting at `a` by natural numbers, totalize, then
restore the original degrees. An entry in column `p` and degree `a + q`
has total degree `a + (p + q)`, with the same vertical sign as before.
For a cone of maps of nonnegative complexes one can take `a = -1`. -/
@[expose] def additiveTotalGE (B : Type) [CommRing B] (a : ℤ) :
    (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℤ) ⥤ CochainComplex (ModuleCat.{0} B) ℤ :=
  (Functor.whiskeringRight _ _ _).obj ((embeddingUpIntGE a).restrictionFunctor _) ⋙
    additiveTotal B ⋙ (embeddingUpIntGE a).extendFunctor _

variable {B : Type} [CommRing B] (a : ℤ)
    (K : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℤ)

/-- Column-zero projection in the original integer grading. The last map
identifies the truncated column with the original one when it starts at `a`. -/
@[expose] def totalProjectionGE : (additiveTotalGE B a).obj K ⟶ K.obj ⦋0⦌ :=
  extendMap (totalProjection (K ⋙ (embeddingUpIntGE a).restrictionFunctor _))
    (embeddingUpIntGE a) ≫ (K.obj ⦋0⦌).ιStupidTrunc (embeddingUpIntGE a)

/-- Projection in integer degrees is natural in the cosimplicial diagram. -/
theorem totalProjectionGE_naturality
    {L : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℤ} (f : K ⟶ L) :
    (additiveTotalGE B a).map f ≫ totalProjectionGE a L = totalProjectionGE a K ≫ f.app ⦋0⦌ := by
  let e := embeddingUpIntGE a
  let g := Functor.whiskerRight f (e.restrictionFunctor (ModuleCat.{0} B))
  change extendMap ((additiveTotal B).map g) e ≫
      extendMap (totalProjection (L ⋙ e.restrictionFunctor _)) e ≫ (L.obj ⦋0⦌).ιStupidTrunc e =
    (extendMap (totalProjection (K ⋙ e.restrictionFunctor _)) e ≫
      (K.obj ⦋0⦌).ιStupidTrunc e) ≫ f.app ⦋0⦌
  rw [← Category.assoc, ← extendMap_comp, totalProjection_naturality, extendMap_comp,
    Category.assoc, Category.assoc, ← ιStupidTrunc_naturality]
  rfl

private lemma mono_extendMap {X Y : CochainComplex (ModuleCat.{0} B) ℕ}
    (f : X ⟶ Y) (n : ℤ)
    (hf : ∀ i : ℕ, a + i = n → Mono (homologyMap f i)) :
    Mono (homologyMap (extendMap f (embeddingUpIntGE a)) n) := by
  by_cases h : ∃ i, (embeddingUpIntGE a).f i = n
  · obtain ⟨i, hi⟩ := h
    have := hf i hi
    exact mono_of_mono_fac (extendHomologyIso_hom_naturality f (embeddingUpIntGE a) hi)
  · exact (X.extend_exactAt (embeddingUpIntGE a) n
      (fun i hi => h ⟨i, hi⟩)).isZero_homology.mono _

private lemma restricted_vanishing (L : CochainComplex (ModuleCat.{0} B) ℤ)
    (hL : L.IsStrictlyGE a) (q : ℕ) (hq : IsZero (L.homology (a + q))) :
    IsZero ((L.restriction (embeddingUpIntGE a)).homology q) := by
  let e := embeddingUpIntGE a
  have hi : IsIso (L.ιStupidTrunc e) := (L.isIso_ιStupidTrunc_iff e).mpr hL
  exact hq.of_iso (((L.restriction e).extendHomologyIso e (j := q) rfl).symm ≪≫
    homologyMapIso (asIso (L.ιStupidTrunc e)) (a + q))

/-- In integer degrees the projection is monic on cohomology at the first
possible nonvanishing degree for columns with common lower bound `a`.
In particular this includes columns starting in degree `-1`. -/
theorem mono_homologyMap_totalProjectionGE (n : ℤ)
    (hK : ∀ p, (K.obj p).IsStrictlyGE a)
    (hvan : ∀ (p : SimplexCategory) (q : ℤ), a ≤ q → q < n → IsZero ((K.obj p).homology q)) :
    Mono (homologyMap (totalProjectionGE a K) n) := by
  let e := embeddingUpIntGE a
  let f := totalProjection (K ⋙ e.restrictionFunctor (ModuleCat.{0} B))
  have hi : IsIso ((K.obj ⦋0⦌).ιStupidTrunc e) :=
    ((K.obj ⦋0⦌).isIso_ιStupidTrunc_iff e).mpr (hK _)
  have hm : Mono (homologyMap (extendMap f e) n) := by
    apply mono_extendMap
    intro i he
    apply mono_homologyMap_totalProjection
    intro p q hq
    exact restricted_vanishing a (K.obj p) (hK p) q (hvan p _ (by omega) (by omega))
  erw [totalProjectionGE, homologyMap_comp]
  exact mono_comp (homologyMap (extendMap f e) n) (homologyMap ((K.obj ⦋0⦌).ιStupidTrunc e) n)

end BoundedBelow

end Masullo.ADII.Descent
