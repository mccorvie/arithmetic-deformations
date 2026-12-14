module

public import Masullo.ArithmeticDeformations.II.Sec7g_TotalResolution_Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Masullo.ArithmeticDeformations.II.Sec7g_TotalResolution_Imports

/-!
# The projective resolution for simple cochains

ADII v1, Theorem 7.3.1, p. 16 (thm:descent). At a pair of simplices
`(a, b)`, contract horizontally by prepending the vertex zero of `a`.
On the horizontal degree-zero summand also project onto that vertex
and prepend the vertex zero of `b`. These maps need only be defined
after evaluation, since evaluation detects quasi-isomorphisms.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.TotalResolution

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod
local notation "J" => SimplexCategory × SimplexCategory
local notation "D" => ComplexShape.down ℕ

variable (R : Type) [CommRing R] (t : J)

/-- The generator of total degree `n` indexed by a pair of simplices in `t`. -/
@[expose] def gen {p q n : ℕ} (h : p + q = n) (x : ⦋p⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    ((complex R).X n).obj t :=
  (ι R p q n h).app t (basis R (x ×ₘ y))

section Evaluation

private def summands (n : ℕ) :
    Cofan (fun i : {i : ℕ × ℕ // i.1 + i.2 = n} =>
      (representable R (⦋i.val.1⦌, ⦋i.val.2⦌)).obj t) :=
  Cofan.mk (((complex R).X n).obj t) (fun i => (ι R _ _ _ i.property).app t)

private def summandsIsColimit (n : ℕ) : IsColimit (summands R t n) :=
  isColimitOfHasCoproductOfPreservesColimit ((evaluation _ _).obj t)
    ((bicomplex R).toGradedObject.mapObjFun (ComplexShape.π D D D) n)

variable {R t} {n : ℕ} {M : ModuleCat.{0} R}

/-- Linear maps out of an evaluated total degree agree if they agree on generators. -/
theorem gen_ext {f g : ((complex R).X n).obj t ⟶ M}
    (e : ∀ (p q : ℕ) (h : p + q = n) (x : ⦋p⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2),
      f (gen R t h x y) = g (gen R t h x y)) : f = g := by
  apply Cofan.IsColimit.hom_ext (summandsIsColimit R t n)
  rintro ⟨⟨p, q⟩, h⟩
  apply ModuleCat.free_hom_ext
  intro u
  exact e p q h u.1 u.2

/-- Extend arbitrary values on the pairs of simplices linearly in a total degree. -/
def genDesc (z : ∀ (p q : ℕ), p + q = n → (⦋p⦌ ⟶ t.1) → (⦋q⦌ ⟶ t.2) → M) :
    ((complex R).X n).obj t ⟶ M :=
  Cofan.IsColimit.desc (summandsIsColimit R t n) fun i =>
    ModuleCat.freeDesc (↾fun u => z _ _ i.property u.1 u.2)

@[simp] theorem genDesc_gen
    (z : ∀ (p q : ℕ), p + q = n → (⦋p⦌ ⟶ t.1) → (⦋q⦌ ⟶ t.2) → M)
    {p q : ℕ} (h : p + q = n) (x : ⦋p⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    genDesc z (gen R t h x y) = z p q h x y := by
  let f : ∀ i : {i : ℕ × ℕ // i.1 + i.2 = n},
      (representable R (⦋i.val.1⦌, ⦋i.val.2⦌)).obj t ⟶ M :=
    fun i => ModuleCat.freeDesc (↾fun u => z _ _ i.property u.1 u.2)
  have e : (ι R p q n h).app t ≫ genDesc z = f ⟨(p, q), h⟩ :=
    Cofan.IsColimit.fac (summandsIsColimit R t n) f ⟨(p, q), h⟩
  unfold gen
  rw [← ModuleCat.comp_apply, e]
  exact ModuleCat.freeDesc_apply _ _

end Evaluation

section Alternating

/-- An alternating sum, starting with the positive sign. -/
@[expose] def alt {M : Type} [AddCommGroup M] {n : ℕ} (f : Fin n → M) : M :=
  ∑ i, (-1 : ℤ) ^ i.val • f i

private theorem alt_succ {M : Type} [AddCommGroup M] {n : ℕ} (f : Fin (n + 1) → M) :
    alt f = f 0 - alt (fun i : Fin n => f i.succ) := by
  simp only [alt, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem alt_two {M : Type} [AddCommGroup M] (f : Fin 2 → M) :
    alt f = f 0 - f 1 := by
  simp only [alt, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    neg_smul, one_smul, sub_eq_add_neg]

private theorem map_alt {R : Type} [CommRing R] {M N : ModuleCat.{0} R}
    (u : M ⟶ N) {n : ℕ} (f : Fin n → M) :
    u (alt f) = alt (fun i => u (f i)) := by
  simp only [alt, map_sum, map_zsmul]

private def atBasis {A : J} {F : J ⥤ ModuleCat.{0} R} (u : A ⟶ t) :
    (representable R A ⟶ F) →+ F.obj t :=
  AddMonoidHom.mk' (fun f => f.app t (basis R u)) (fun _ _ => rfl)

private theorem alt_on_basis {A B : J} {k : ℕ} (f : Fin k → (A ⟶ B)) (u : B ⟶ t) :
    (∑ i, (-1 : ℤ) ^ i.val • precomp R (f i)).app t (basis R u) =
      alt (fun i => basis R (f i ≫ u)) := by
  change atBasis R t (F := representable R A) u (∑ i, (-1 : ℤ) ^ i.val • precomp R (f i)) = _
  rw [map_sum]
  simp only [map_zsmul, alt]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => (-1 : ℤ) ^ i.val • a)
    (precomp_basis R (f i) u)

end Alternating

section Differential

open SimplexCategory

private theorem horizontal_basis {p q n : ℕ} (h : p + q = n)
    (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    (horizontalD R p q ≫ ι R p q n h).app t (basis R (x ×ₘ y)) =
      alt (fun i : Fin (p + 2) => gen R t h (δ i ≫ x) y) := by
  rw [NatTrans.comp_app, ModuleCat.comp_apply, horizontal, alt_on_basis, map_alt]
  simp only [gen, prod_comp, Category.id_comp]

private theorem vertical_basis {p q n : ℕ} (h : p + q = n)
    (x : ⦋p⦌ ⟶ t.1) (y : ⦋q + 1⦌ ⟶ t.2) :
    (verticalD R p q ≫ ι R p q n h).app t (basis R (x ×ₘ y)) =
      alt (fun i : Fin (q + 2) => gen R t h x (δ i ≫ y)) := by
  rw [NatTrans.comp_app, ModuleCat.comp_apply, vertical, alt_on_basis, map_alt]
  simp only [gen, prod_comp, Category.id_comp]

theorem d_gen_horizontal {p : ℕ} (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋0⦌ ⟶ t.2) :
    ((complex R).d (p + 1) p).app t (gen R t (Nat.add_zero _) x y) =
      alt (fun i : Fin (p + 2) => gen R t (Nat.add_zero _) (δ i ≫ x) y) := by
  unfold gen
  rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, ι_d_horizontal]
  exact horizontal_basis R t (Nat.add_zero _) x y

theorem d_gen_vertical {q : ℕ} (x : ⦋0⦌ ⟶ t.1) (y : ⦋q + 1⦌ ⟶ t.2) :
    ((complex R).d (q + 1) q).app t (gen R t (Nat.zero_add _) x y) =
      alt (fun i : Fin (q + 2) => gen R t (Nat.zero_add _) x (δ i ≫ y)) := by
  unfold gen
  rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, ι_d_vertical]
  exact vertical_basis R t (Nat.zero_add _) x y

theorem d_gen {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1)
    (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋q + 1⦌ ⟶ t.2) :
    ((complex R).d (n + 1) n).app t (gen R t h x y) =
      alt (fun i : Fin (p + 2) => gen R t (n := n) (by omega) (δ i ≫ x) y) +
        (-1 : ℤ) ^ (p + 1) •
          alt (fun i : Fin (q + 2) => gen R t (n := n) (by omega) x (δ i ≫ y)) := by
  let u := x ×ₘ y
  change atBasis R t (F := (complex R).X n) u (ι R _ _ _ h ≫ (complex R).d _ _) = _
  rw [ι_d, map_add, map_zsmul]
  exact congrArg₂ (· + ·) (horizontal_basis R t (n := n) (by omega) x y)
    (congrArg (fun z => (-1 : ℤ) ^ (p + 1) • z) (vertical_basis R t (n := n) (by omega) x y))

theorem augmentation₀_gen (x : ⦋0⦌ ⟶ t.1) (y : ⦋0⦌ ⟶ t.2) :
    (augmentation₀ R).app t (gen R t rfl x y) = (1 : R) := by
  unfold gen
  rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, ι_augmentation₀]
  exact ε_basis R _

end Differential

section Contraction

open SimplexCategory SSet.Augmented.StandardSimplex

private def vertex (a : SimplexCategory) : ⦋0⦌ ⟶ a := SimplexCategory.const _ _ 0

private theorem face_zero_shift {a : SimplexCategory} {p : ℕ} (x : ⦋p⦌ ⟶ a) :
    δ 0 ≫ shift x = x := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  rfl

private theorem face_one_shift {a : SimplexCategory} (x : ⦋0⦌ ⟶ a) :
    δ 1 ≫ shift x = vertex a := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  fin_cases i
  rfl

private theorem face_succ_shift {a : SimplexCategory} {p : ℕ}
    (x : ⦋p + 1⦌ ⟶ a) (i : Fin (p + 2)) :
    δ i.succ ≫ shift x = shift (δ i ≫ x) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  change shiftFun x.toOrderHom (i.succ.succAbove j) =
    shiftFun (δ i ≫ x).toOrderHom j
  cases j using Fin.cases <;> simp
  rfl

/-- The alternating boundary of a cone consists of its base minus
the cone on the alternating boundary of that base. -/
private theorem alt_shift {a : SimplexCategory} {p : ℕ} {M : Type} [AddCommGroup M]
    (x : ⦋p + 1⦌ ⟶ a) (z : (⦋p + 1⦌ ⟶ a) → M) :
    alt (fun i : Fin (p + 3) => z (δ i ≫ shift x)) =
      z x - alt (fun i : Fin (p + 2) => z (shift (δ i ≫ x))) := by
  rw [alt_succ]
  simp only [face_zero_shift, face_succ_shift]

private def cone (n : ℕ) : ∀ (p q : ℕ), p + q = n → (⦋p⦌ ⟶ t.1) → (⦋q⦌ ⟶ t.2) →
    ((complex R).X (n + 1)).obj t
  | 0, q, h, x, y =>
    gen R t (by omega) (shift x) y + gen R t (by omega) (vertex t.1) (shift y)
  | p + 1, q, h, x, y => gen R t (by omega) (shift x) y

private def s (n : ℕ) : ((complex R).X n).obj t ⟶ ((complex R).X (n + 1)).obj t :=
  genDesc (cone R t n)

private theorem s_zero {q n : ℕ} (h : 0 + q = n) (x : ⦋0⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    s R t n (gen R t h x y) =
      gen R t (n := n + 1) (by omega) (shift x) y +
        gen R t (n := n + 1) (by omega) (vertex t.1) (shift y) := by
  rw [s, genDesc_gen]
  rfl

private theorem s_succ {p q n : ℕ} (h : p + 1 + q = n)
    (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    s R t n (gen R t h x y) = gen R t (n := n + 1) (by omega) (shift x) y := by
  rw [s, genDesc_gen]
  rfl

-- For horizontal degree one, the extra vertical terms in the images
-- of the two horizontal faces are equal and cancel.
private theorem s_horizontal {p q n : ℕ} (h : p + q = n)
    (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋q⦌ ⟶ t.2) :
    s R t n (alt (fun i : Fin (p + 2) => gen R t h (δ i ≫ x) y)) =
      alt (fun i : Fin (p + 2) => gen R t (n := n + 1) (by omega) (shift (δ i ≫ x)) y) := by
  cases p with
  | zero => simp only [alt_two, map_sub, s_zero, add_sub_add_right_eq_sub]
  | succ p => simp only [map_alt, s_succ]

private theorem contract_horizontal {p : ℕ} (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋0⦌ ⟶ t.2) :
    s R t p (((complex R).d (p + 1) p).app t (gen R t (Nat.add_zero _) x y)) +
        ((complex R).d (p + 2) (p + 1)).app t (s R t (p + 1) (gen R t (Nat.add_zero _) x y)) =
      gen R t (Nat.add_zero _) x y := by
  rw [d_gen_horizontal, s_horizontal, s_succ, d_gen_horizontal,
    alt_shift x (fun u => gen R t (Nat.add_zero _) u y)]
  abel

private theorem contract_interior {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1)
    (x : ⦋p + 1⦌ ⟶ t.1) (y : ⦋q + 1⦌ ⟶ t.2) :
    s R t n (((complex R).d (n + 1) n).app t (gen R t h x y)) +
        ((complex R).d (n + 2) (n + 1)).app t (s R t (n + 1) (gen R t h x y)) =
      gen R t h x y := by
  rw [d_gen, map_add, s_horizontal, map_zsmul, map_alt, s_succ, d_gen,
    alt_shift x (fun u => gen R t h u y)]
  simp only [s_succ, pow_succ, mul_neg_one, neg_smul]
  abel

private theorem alt_add {M : Type} [AddCommGroup M] {n : ℕ} (f g : Fin n → M) :
    alt (fun i => f i + g i) = alt f + alt g := by
  simp only [alt, smul_add, Finset.sum_add_distrib]

private theorem contract_vertical {q : ℕ} (x : ⦋0⦌ ⟶ t.1) (y : ⦋q + 1⦌ ⟶ t.2) :
    s R t q (((complex R).d (q + 1) q).app t (gen R t (Nat.zero_add _) x y)) +
        ((complex R).d (q + 2) (q + 1)).app t (s R t (q + 1) (gen R t (Nat.zero_add _) x y)) =
      gen R t (Nat.zero_add _) x y := by
  rw [d_gen_vertical, map_alt, s_zero, map_add, d_gen, d_gen_vertical,
    alt_shift y (fun v => gen R t (Nat.zero_add _) (vertex t.1) v)]
  simp only [s_zero, alt_add, alt_two, face_zero_shift, face_one_shift]
  abel

private theorem contract_zero (x : ⦋0⦌ ⟶ t.1) (y : ⦋0⦌ ⟶ t.2) :
    ((complex R).d 1 0).app t (s R t 0 (gen R t rfl x y)) +
        gen R t rfl (vertex t.1) (vertex t.2) = gen R t rfl x y := by
  rw [s_zero, map_add, d_gen_horizontal, d_gen_vertical, alt_two, alt_two,
    face_zero_shift, face_zero_shift, face_one_shift, face_one_shift]
  abel

private def section₀ : (constant R).obj t ⟶ ((complex R).X 0).obj t :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (gen R t rfl (vertex t.1) (vertex t.2)))

private theorem section₀_one :
    section₀ R t (1 : R) = gen R t rfl (vertex t.1) (vertex t.2) := by
  change (1 : R) • gen R t rfl (vertex t.1) (vertex t.2) = _
  exact one_smul _ _

private theorem section₀_comp :
    section₀ R t ≫ (augmentation₀ R).app t = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (augmentation₀ R).app t (section₀ R t (1 : R)) = (1 : R)
  rw [section₀_one, augmentation₀_gen]

private theorem contraction_zero :
    𝟙 (((complex R).X 0).obj t) =
      s R t 0 ≫ ((complex R).d 1 0).app t + (augmentation₀ R).app t ≫ section₀ R t := by
  apply gen_ext
  intro p q h x y
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
  change gen R t rfl x y = ((complex R).d 1 0).app t (s R t 0 (gen R t rfl x y)) +
    section₀ R t ((augmentation₀ R).app t (gen R t rfl x y))
  rw [augmentation₀_gen, section₀_one]
  exact (contract_zero R t x y).symm

private theorem contraction_succ (n : ℕ) :
    𝟙 (((complex R).X (n + 1)).obj t) =
      ((complex R).d (n + 1) n).app t ≫ s R t n +
        s R t (n + 1) ≫ ((complex R).d (n + 2) (n + 1)).app t := by
  apply gen_ext
  intro p q h x y
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      obtain rfl : q = n := by omega
      exact (contract_vertical R t x y).symm
  | succ p =>
    cases q with
    | zero =>
      obtain rfl : p = n := by omega
      exact (contract_horizontal R t x y).symm
    | succ q => exact (contract_interior R t h x y).symm

end Contraction

section Homotopy

-- Evaluation of a complex concentrated at zero need not use the
-- chosen zero objects of the target category.
private def equivOfContraction {V : Type*} [Category* V] [Preadditive V]
    {K L : ChainComplex V ℕ} (π : K ⟶ L) (hL : ∀ n : ℕ, IsZero (L.X (n + 1)))
    (σ : L.X 0 ⟶ K.X 0) (section_id : σ ≫ π.f 0 = 𝟙 _)
    (H : ∀ n : ℕ, K.X n ⟶ K.X (n + 1))
    (zero : 𝟙 (K.X 0) = H 0 ≫ K.d 1 0 + π.f 0 ≫ σ)
    (succ : ∀ n : ℕ, 𝟙 (K.X (n + 1)) = K.d (n + 1) n ≫ H n + H (n + 1) ≫ K.d (n + 2) (n + 1)) :
    HomotopyEquiv K L := by
  let i : L ⟶ K :=
    { f := fun | 0 => σ | _ + 1 => 0
      comm' := by
        intro a b hab
        obtain rfl : b + 1 = a := hab
        exact (hL b).eq_of_src _ _ }
  let hom : ∀ a b : ℕ, K.X a ⟶ K.X b := fun a b =>
    if h : a + 1 = b then H a ≫ eqToHom (congrArg K.X h) else 0
  have hom_succ (a : ℕ) : hom a (a + 1) = H a := by
    simp only [hom, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
  refine ⟨π, i, Homotopy.symm ?_, Homotopy.ofEq ?_⟩
  · refine ⟨hom, fun a b h => dite_eq_right h, ?_⟩
    intro a
    rw [Homotopy.prevD_chainComplex, hom_succ, HomologicalComplex.id_f,
      HomologicalComplex.comp_f]
    cases a with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add]
      exact zero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, hom_succ,
        (hL n).eq_of_tgt (π.f (n + 1)) 0, zero_comp, add_zero]
      exact succ n
  · ext n
    cases n with
    | zero => exact section_id
    | succ n => exact (hL n).eq_of_src _ _

end Homotopy

/-- The augmentation is a quasi-isomorphism, as witnessed by a contraction
after evaluation at every pair of simplices. -/
theorem quasiIso_augmentation : QuasiIso (augmentation R) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro a
  let E := (evaluation (J) (ModuleCat.{0} R)).obj a
  let π := (E.mapHomologicalComplex D).map (augmentation R)
  have hπ : π.f 0 = (augmentation₀ R).app a := by
    change ((augmentation R).f 0).app a = _
    rw [augmentation_f_zero]
  have hσ : section₀ R a ≫ π.f 0 = 𝟙 _ := by
    rw [hπ]
    exact section₀_comp R a
  have h₀ : 𝟙 (((complex R).X 0).obj a) =
      s R a 0 ≫ ((complex R).d 1 0).app a + ((augmentation R).f 0).app a ≫ section₀ R a := by
    rw [augmentation_f_zero]
    exact contraction_zero R a
  exact (equivOfContraction π (fun n => E.map_isZero
    (HomologicalComplex.isZero_single_obj_X D 0 (constant R) (n + 1) (Nat.succ_ne_zero n)))
    (section₀ R a) hσ (s R a) h₀ (contraction_succ R a)).quasiIso_hom

/-- Paper: ADII v1, Theorem 7.3.1, p. 16 (thm:descent). The simple complex
of free covariant representables resolves the constant diagram on Δ × Δ.
This is the double-complex side of the additive comparison of totalizations. -/
@[expose] def resolution : ProjectiveResolution (constant R) where
  complex := complex R
  projective := projective_X R
  π := augmentation R
  quasiIso := quasiIso_augmentation R

@[simp] theorem resolution_complex : (resolution R).complex = complex R := rfl

@[simp] theorem resolution_π : (resolution R).π = augmentation R := rfl

end Masullo.ADII.Descent.TotalResolution
