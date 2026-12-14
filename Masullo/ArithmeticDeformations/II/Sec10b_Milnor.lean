module

public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit

/-! A scalar test for the fibre of a map to a derived limit of principal quotients.
Applying Hom from a scalar-torsion test object commutes with the product in the
defining triangle. We solve the difference equation there, including the possible
derived-limit obstruction. -/

noncomputable section

namespace Masullo.ADII.Hab.Milnor

open CategoryTheory Limits Pretriangulated

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type*} [CommRing R] [Linear R D] [∀ n : ℤ, (shiftFunctor D n).Linear R]
  {F : ℕᵒᵖ ⥤ D} {X L : D} {a : ℕ → R}

/-- The quotient triangles with their maps for every interval of the tower. -/
public structure Quotients (F : ℕᵒᵖ ⥤ D) (X : D) (a : ℕ → R) where
  u : ∀ n : ℕ, X ⟶ F.obj ⟨n⟩
  w : ∀ n : ℕ, F.obj ⟨n⟩ ⟶ X⟦(1 : ℤ)⟧
  dist : ∀ n, Triangle.mk (a n • 𝟙 X) (u n) (w n) ∈ distTriang D
  compat : ∀ {n m : ℕ} (h : n ≤ m), u m ≫ F.map (homOfLE h).op = u n
  boundary : ∀ {n m : ℕ} (h : n ≤ m) (b : R), a m = a n * b →
    F.map (homOfLE h).op ≫ w n = b • w m

namespace Quotients

variable (Q : Quotients F X a) {z : R} {Z : D}

private theorem annihilate (hz : z • 𝟙 Z = 0) {b : R} (hb : z ∣ b)
    {Y : D} (f : Z ⟶ Y) : b • f = 0 := by
  obtain ⟨d, rfl⟩ := hb
  rw [mul_comm, mul_smul, ← Category.id_comp f, ← Linear.smul_comp, hz, zero_comp, smul_zero]

private theorem inj (hz : z • 𝟙 Z = 0) {n : ℕ} (hn : z ∣ a n) {f g : Z ⟶ X}
    (hfg : f ≫ Q.u n = g ≫ Q.u n) : f = g := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (Q.dist n) (f - g)
    (by rw [Preadditive.sub_comp, sub_eq_zero]; exact hfg)
  apply sub_eq_zero.mp
  rw [hk, Triangle.mk_mor₁, Linear.comp_smul, annihilate hz hn]

private theorem factor (hz : z • 𝟙 Z = 0) {n m : ℕ} (h : n ≤ m)
    (hb : ∃ b, a m = a n * b ∧ z ∣ b) (f : Z ⟶ F.obj ⟨m⟩) :
    ∃ g : Z ⟶ X, f ≫ F.map (homOfLE h).op = g ≫ Q.u n := by
  obtain ⟨b, he, hd⟩ := hb
  apply Triangle.coyoneda_exact₃ _ (Q.dist n)
  rw [Triangle.mk_mor₃, Category.assoc, Q.boundary h b he, Linear.comp_smul, annihilate hz hd]

variable [HasProductsOfShape ℕ D]

private def difference (F : ℕᵒᵖ ⥤ D) :
    (∏ᶜ fun n : ℕ => F.obj ⟨n⟩) ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩ :=
  Pi.lift fun n => Pi.π _ n - Pi.π _ (n+1) ≫ F.map (homOfLE (Nat.le_succ n)).op

private theorem component (y : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩) (n : ℕ) :
    (y ≫ difference F) ≫ Pi.π _ n =
      y ≫ Pi.π _ n - (y ≫ Pi.π _ (n+1)) ≫ F.map (homOfLE (Nat.le_succ n)).op := by
  rw [difference, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, Category.assoc]

private theorem compatible {y : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩} (hy : y ≫ difference F = 0)
    {n m : ℕ} (h : n ≤ m) : (y ≫ Pi.π _ m) ≫ F.map (homOfLE h).op = y ≫ Pi.π _ n := by
  induction h with
  | refl => rw [show (homOfLE (le_refl n)).op = 𝟙 _ from rfl, F.map_id, Category.comp_id]
  | @step m h ih =>
    have H := component y m
    rw [hy, zero_comp, eq_comm, sub_eq_zero] at H
    rw [show (homOfLE (Nat.le.step h)).op =
        (homOfLE (Nat.le_succ m)).op ≫ (homOfLE h).op from rfl,
      Functor.map_comp, ← Category.assoc, ← H, ih]

/-- After subtracting a difference, only the transition from distance c remains. -/
private theorem telescope (y : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩) (c : ℕ) :
    ∃ k : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩, ∀ n : ℕ,
      (y - k ≫ difference F) ≫ Pi.π _ n =
      (y ≫ Pi.π _ (n+c)) ≫ F.map (homOfLE (n.le_add_right c)).op := by
  induction c with
  | zero =>
    refine ⟨0, fun n => ?_⟩
    rw [zero_comp, sub_zero, show (homOfLE (n.le_add_right 0)).op = 𝟙 _ from rfl,
      F.map_id, Category.comp_id]
    rfl
  | succ c ih =>
    obtain ⟨k, hk⟩ := ih
    let d := y - k ≫ difference F
    refine ⟨k + d, fun n => ?_⟩
    rw [Preadditive.add_comp, ← sub_sub, Preadditive.sub_comp, component, sub_sub_cancel]
    rw [show d ≫ Pi.π _ (n+1) = _ from hk (n+1), Category.assoc (y ≫ _), ← Functor.map_comp]
    have aux (j l : ℕ) (e : j = l) (f : Opposite.op j ⟶ Opposite.op n)
        (g : Opposite.op l ⟶ Opposite.op n) :
        (y ≫ Pi.π _ j) ≫ F.map f = (y ≫ Pi.π _ l) ≫ F.map g := by
      subst l
      rw [Subsingleton.elim f g]
    exact aux _ _ (by omega) _ _

include Q in
/-- The long transition factors through the constant tower. Partial sums there
solve the remaining difference equation, eliminating the derived-limit term. -/
private theorem solve (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    (y : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩) :
    ∃ k, y = k ≫ difference F := by
  obtain ⟨k, hk⟩ := telescope y c
  choose g hg using fun n => Q.factor hz (n.le_add_right c) (hc n) (y ≫ Pi.π _ (n+c))
  let s (n : ℕ) := -∑ j ∈ Finset.range n, g j
  let r : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩ := Pi.lift fun n => s n ≫ Q.u n
  refine ⟨r + k, ?_⟩
  rw [Preadditive.add_comp, ← sub_eq_iff_eq_add]
  apply Pi.hom_ext
  intro n
  rw [hk, hg, component]
  dsimp only [r]
  rw [Pi.lift_comp_π, Pi.lift_comp_π, Category.assoc, Q.compat, ← Preadditive.sub_comp]
  simp only [s, Finset.sum_range_succ, neg_add_rev, sub_eq_add_neg, neg_neg, neg_add_cancel_left]

private theorem lift_family (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {y : Z ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩} (hy : y ≫ difference F = 0) :
    ∃ g : Z ⟶ X, y = g ≫ Pi.lift Q.u := by
  choose g hg using fun n => Q.factor hz (n.le_add_right c) (hc n) (y ≫ Pi.π _ (n+c))
  have h (n : ℕ) : y ≫ Pi.π _ n = g n ≫ Q.u n :=
    (compatible hy (n.le_add_right c)).symm.trans (hg n)
  have h' (i j : ℕ) (hij : i ≤ j) : g i ≫ Q.u i = g j ≫ Q.u i := by
    rw [← h, ← compatible hy hij, h, Category.assoc, Q.compat]
  obtain ⟨b, hb, hd⟩ := hc 0
  rw [zero_add] at hb
  have hzc : z ∣ a c := hb.symm ▸ dvd_mul_of_dvd_right hd _
  refine ⟨g c, ?_⟩
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, h, h' n (n+c) (n.le_add_right _),
    Q.inj hz hzc (h' c (n+c) (Nat.le_add_left _ _))]

private theorem shift_ann (hz : z • 𝟙 Z = 0) :
    z • 𝟙 (Z⟦(1 : ℤ)⟧) = 0 := by
  simpa only [Functor.map_smul, (shiftFunctor D (1 : ℤ)).map_id, Functor.map_zero] using
    congrArg (shiftFunctor D (1 : ℤ)).map hz

include Q in
private theorem projection_inj (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {p : L ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩} {δ : _ ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk p (difference F) δ ∈ distTriang D)
    (f : Z ⟶ L) (hf : f ≫ p = 0) : f = 0 := by
  let S := shiftFunctor D (1 : ℤ)
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ hd (S.map f)
    (by rw [Triangle.mk_mor₁, ← S.map_comp, hf, Functor.map_zero])
  obtain ⟨k, hk⟩ := Q.solve (shift_ann hz) hc y
  apply S.map_injective
  rw [hy, hk, Triangle.mk_mor₃, Category.assoc, Functor.map_zero]
  have h : difference F ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
  rw [h, comp_zero]

include Q in
private theorem cone_orthogonal (hz : z • 𝟙 Z = 0) {c : ℕ}
    (hc : ∀ n, ∃ b, a (n+c) = a n * b ∧ z ∣ b)
    {p : L ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩} {δ : _ ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk p (difference F) δ ∈ distTriang D)
    {η : X ⟶ L} (he : η ≫ p = Pi.lift Q.u)
    {W : D} {v : L ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧}
    (hw : Triangle.mk η v w ∈ distTriang D) (i : Z ⟶ W) : i = 0 := by
  have hi : i ≫ w = 0 := by
    obtain ⟨b, hb, hdv⟩ := hc 0
    rw [zero_add] at hb
    have hzc : z ∣ a c := hb.symm ▸ dvd_mul_of_dvd_right hdv _
    have h₁ : (i ≫ w) ≫ (Q.u c)⟦(1 : ℤ)⟧' = 0 := by
      have hu : Q.u c = η ≫ p ≫ Pi.π _ c := by
        rw [← Category.assoc, he, Pi.lift_comp_π]
      have h₀ : w ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hw
      rw [hu, Functor.map_comp, Category.assoc, ← Category.assoc w, h₀, zero_comp, comp_zero]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ (Q.dist c)) (i ≫ w) h₁
    rw [hk]
    change k ≫ (-(a c • 𝟙 X)⟦(1 : ℤ)⟧') = 0
    rw [Preadditive.comp_neg, Functor.map_smul, Linear.comp_smul, annihilate hz hzc, neg_zero]
  obtain ⟨j, hj⟩ := Triangle.coyoneda_exact₃ _ hw i hi
  have hp : p ≫ difference F = 0 := comp_distTriang_mor_zero₁₂ _ hd
  obtain ⟨g, hg⟩ := Q.lift_family hz hc (y := j ≫ p) (by rw [Category.assoc, hp, comp_zero])
  have hje : j = g ≫ η := sub_eq_zero.mp (Q.projection_inj hz hc hd _
    (by rw [Preadditive.sub_comp, hg, Category.assoc, he, sub_self]))
  have h₀ : η ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hw
  rw [hj, hje, Triangle.mk_mor₂, Category.assoc, h₀, comp_zero]

private theorem fibre_ann {W : D} (i : Z ⟶ W) (δ : W ⟶ Z⟦(1 : ℤ)⟧)
    (hd : Triangle.mk i (z • 𝟙 W) δ ∈ distTriang D) : z ^ 2 • 𝟙 Z = 0 := by
  let S := shiftFunctor D (1 : ℤ)
  have h : z • i = 0 := by
    have h₀ : i ≫ (z • 𝟙 W) = 0 := comp_distTriang_mor_zero₁₂ _ hd
    rwa [Linear.comp_smul, Category.comp_id] at h₀
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ _ hd (S.map (z • 𝟙 Z))
    (by rw [Triangle.mk_mor₁, ← S.map_comp, Linear.smul_comp, Category.id_comp, h, Functor.map_zero])
  have hδ : z • δ = 0 := by
    have h₀ : (z • 𝟙 W) ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
    rwa [Linear.smul_comp, Category.id_comp] at h₀
  apply S.map_injective
  rw [pow_two, mul_smul, Functor.map_smul, hk, Triangle.mk_mor₃, ← Linear.comp_smul,
    hδ, comp_zero, Functor.map_zero]

include Q in
/-- Lift all quotient maps to one map to the derived limit. A scalar is invertible
on its cone if the multipliers over sufficiently long intervals are divisible by
the square of that scalar. The square allows for a fibre in a linear triangulated
category to be annihilated only by the square. -/
public theorem exists_map (hL : IsDerivedLimit F L) :
    ∃ η : X ⟶ L, ∀ {W : D} {v : L ⟶ W} {w : W ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk η v w ∈ distTriang D → ∀ (r : R) (c : ℕ),
        (∀ n, ∃ b, a (n+c) = a n * b ∧ r ^ 2 ∣ b) → IsIso (r • 𝟙 W) := by
  obtain ⟨p, δ, hd⟩ := hL
  have hu : Pi.lift Q.u ≫ difference F = 0 := by
    apply Pi.hom_ext
    intro n
    rw [component, zero_comp, Pi.lift_comp_π, Pi.lift_comp_π, Q.compat, sub_self]
  obtain ⟨η, he⟩ := Triangle.coyoneda_exact₂ _ hd (Pi.lift Q.u) hu
  refine ⟨η, fun {W v w} hw r c hc => ?_⟩
  obtain ⟨Z, i, d, hi⟩ := distinguished_cocone_triangle₁ (r • 𝟙 W)
  have hzero := Q.cone_orthogonal (fibre_ann i d hi) hc hd he.symm hw i
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hi (𝟙 W) (by rw [Triangle.mk_mor₁, hzero, zero_comp])
  change 𝟙 W = (r • 𝟙 W) ≫ k at hk
  refine ⟨k, hk.symm, ?_⟩
  rw [Linear.comp_smul, Category.comp_id]
  rwa [Linear.smul_comp, Category.id_comp, eq_comm] at hk

end Quotients
end Masullo.ADII.Hab.Milnor
