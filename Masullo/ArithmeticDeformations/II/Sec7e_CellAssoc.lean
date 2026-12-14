module

public import Masullo.ArithmeticDeformations.II.Sec7e_CellProducts

/-!
# Associativity of cell products

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
A joined generator can be transported from its block order directly to
the chosen order. The intermediate orders disappear, and the associator
of disjoint unions preserves the order of the three original blocks.
-/

public section
noncomputable section

namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

section Transport

variable (R : Type) [CommRing R] {I J : Type} [fi : Fintype I] [fj : Fintype J]
  {a : SimplexCategory} {n m k : ℕ}

/-- Express a generator in a second order and enumeration of the same set. -/
private def transportedGen (r r' : LinearOrder I) (f : Fintype I) (x : @Cells I fi a n) :
    ((@cellWeight I f R _ r').X (-(n : ℤ))).obj a :=
  ((@restrictWeight I I f fi R _ r' r (.refl I)).f (-(n : ℤ))).app a
    (@cellWeightGen I fi R _ n a r x)

private theorem transportedGen_self (r : LinearOrder I) (x : Cells I a n) :
    transportedGen R r r inferInstance x = cellWeightGen R r x := by
  rw [transportedGen, restrictWeight_id, HomologicalComplex.id_f, NatTrans.id_app]
  rfl

private theorem transportedGen_eq (r r' : LinearOrder I) (x : Cells I a n) :
    transportedGen R r r' inferInstance x =
      (koszul r r' x.1.val : R) • cellWeightGen R r' x := by
  have he : restrictOrder (.refl I) r = r := LinearOrder.ext_lt fun _ _ ↦ Iff.rfl
  have h := restrictWeight_gen R r' r (.refl I) x (supported_refl _)
  rw [he, restrictCell_refl] at h
  exact h

private theorem restrict_transportedGen (r r' : LinearOrder I) (s : LinearOrder J)
    (f : Fintype I) (u : J ↪ I) (x : @Cells I fi a n) :
    ((@restrictWeight J I fj f R _ s r' u).f (-(n : ℤ))).app a
        (transportedGen (fi := fi) R r r' f x) =
      ((@restrictWeight J I fj fi R _ s r u).f (-(n : ℤ))).app a
        (@cellWeightGen I fi R _ n a r x) := by
  rw [transportedGen, ← ModuleCat.comp_apply, ← NatTrans.comp_app, ← HomologicalComplex.comp_f,
    @restrictWeight_comp J I I fj f fi R _ s r' r u (.refl I)]
  rfl

/-- A restriction carrying one generator to another continues to do so
when the two presentations are changed independently. -/
private theorem restrict_transportedGen_eq (r r' : LinearOrder I) (s s' : LinearOrder J)
    (u : J ↪ I) (x : Cells I a n) (y : Cells J a n)
    (he : ((restrictWeight R s r u).f (-(n : ℤ))).app a (cellWeightGen R r x) =
      cellWeightGen R s y) (f : Fintype I) (g : Fintype J) :
    ((@restrictWeight J I g f R _ s' r' u).f (-(n : ℤ))).app a
        (transportedGen (fi := fi) R r r' f x) =
      transportedGen (fi := fj) R s s' g y := by
  rw [restrict_transportedGen (fi := fi) (fj := g) R r r' s' f u x, transportedGen, ← he,
    ← ModuleCat.comp_apply, ← NatTrans.comp_app, ← HomologicalComplex.comp_f,
    @restrictWeight_comp J J I g fj fi R _ s' s r (.refl J) u]
  rfl

private theorem pairing_gen (r : LinearOrder I) (s : LinearOrder J) (h : n + m = k)
    (x : Cells I a n) (y : Cells J a m) :
    (pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (cellWeightGen R r x) (cellWeightGen R s y) =
      cellWeightGen R (sumLexOrder r s) (join h x y) :=
  pairing_mulAt_gen R r s h x y

/-- Joining after two changes of presentation multiplies the two internal
signs. This is precisely the sign of the change in block order. -/
private theorem pairing_transportedGen (r r' : LinearOrder I) (s s' : LinearOrder J)
    (f : Fintype I) (g : Fintype J) (h : n + m = k)
    (x : @Cells I fi a n) (y : @Cells J fj a m) :
    (@pairing R _ I J f g r' s').mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (transportedGen (fi := fi) R r r' f x) (transportedGen (fi := fj) R s s' g y) =
      transportedGen (fi := @instFintypeSum I J fi fj) R (sumLexOrder r s) (sumLexOrder r' s')
        (@instFintypeSum I J f g) (@join I J fi fj a n m k h x y) := by
  have hf : f = fi := Subsingleton.elim _ _
  have hg : g = fj := Subsingleton.elim _ _
  subst f g
  erw [transportedGen_eq, transportedGen_eq, transportedGen_eq,
    map_smul _ (koszul r r' x.1.val : R), LinearMap.smul_apply, map_smul,
    pairing_gen R r' s' h, join_dims, koszul_sumLexOrder, Int.cast_mul, mul_smul]
  rfl

end Transport

section Products

variable (B : CommRingCat.{0}) (o : Orders)
  {I J : FintypeCat.{0}} {a : SimplexCategory} {n m k : ℕ}

/-- Postcomposition with the final order change absorbs both earlier ones. -/
private theorem products_mulAt_transportedGen (r : LinearOrder I) (s : LinearOrder J)
    [fi : Fintype I] [fj : Fintype J] (h : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    ((products B o).pair I J).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (transportedGen (fi := fi) B r (o I) (@FintypeCat.fintype I) x)
        (transportedGen (fi := fj) B s (o J) (@FintypeCat.fintype J) y) =
      transportedGen B (sumLexOrder r s) (o sumI(I,J)) (@FintypeCat.fintype sumI(I,J))
        (join h x y) := by
  dsimp only [products]
  erw [Pairing.post_mulAt,
    pairing_transportedGen B r (o I) s (o J) (@FintypeCat.fintype I) (@FintypeCat.fintype J) h]
  exact restrict_transportedGen (fj := @FintypeCat.fintype sumI(I,J)) B
    (sumLexOrder r s) (sumLexOrder (o I) (o J)) (o sumI(I,J))
    (@instFintypeSum I J FintypeCat.fintype FintypeCat.fintype) (.refl _) (join h x y)

end Products

section Blocks

variable (R : Type) [CommRing R] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (r : LinearOrder I) (s : LinearOrder J) (t : LinearOrder K)
  {a : SimplexCategory} {n m k : ℕ}

private theorem restrictOrder_assoc :
    restrictOrder (Equiv.sumAssoc I J K).toEmbedding (sumLexOrder r (sumLexOrder s t)) =
      sumLexOrder (sumLexOrder r s) t := by
  let _ := r
  let _ := s
  let _ := t
  exact LinearOrder.ext_lt fun _ _ ↦ (OrderIso.sumLexAssoc I J K).lt_iff_lt

/-- The associator keeps every simplex and its relative position. -/
private theorem restrict_join_assoc (x : Cells I a n) (y : Cells J a m) (z : Cells K a k) :
    ((restrictWeight R (sumLexOrder (sumLexOrder r s) t) (sumLexOrder r (sumLexOrder s t))
        (Equiv.sumAssoc I J K).toEmbedding).f (-((n + m + k : ℕ) : ℤ))).app a
        (cellWeightGen R (sumLexOrder r (sumLexOrder s t))
          (join (Nat.add_assoc n m k).symm x (join rfl y z))) =
      cellWeightGen R (sumLexOrder (sumLexOrder r s) t) (join rfl (join rfl x y) z) := by
  have hs : Supported (Equiv.sumAssoc I J K).toEmbedding
      (join (Nat.add_assoc n m k).symm x (join rfl y z)).1.val :=
    fun i hi ↦ (hi ((Equiv.sumAssoc I J K).surjective i)).elim
  have he := restrictWeight_gen R (sumLexOrder (sumLexOrder r s) t)
    (sumLexOrder r (sumLexOrder s t)) (Equiv.sumAssoc I J K).toEmbedding
    (join (Nat.add_assoc n m k).symm x (join rfl y z)) hs
  rw [restrictOrder_assoc, koszul_refl, Int.cast_one, one_smul] at he
  refine he.trans (congrArg (cellWeightGen R _) (cells_ext ?_))
  rintro ((i | j) | l) <;> rfl

end Blocks

section Associativity

variable (B : CommRingCat.{0}) (o : Orders)
  {I J K : FintypeCat.{0}} {a : SimplexCategory} {n m k : ℕ}

local notation "P(" I "," J ")" => WeightDiagram.Products.pair (products B o) I J
local notation "A(" I "," J "," K ")" =>
  WeightDiagram.pull (diagram B o) (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
    (Equiv.toEmbedding (Equiv.sumAssoc I J K))
local notation "deg(" n ")" => (-((n : ℕ) : ℤ))

/-- Evaluate both parenthesizations in degree `-(n + m + k)`. The middle
blocks keep the enumeration from the original inputs. -/
private theorem products_assoc_gen_at (x : Cells I a n) (y : Cells J a m) (z : Cells K a k) :
    ((A(I,J,K)).f deg(n + m + k)).app a
      ((P(I,sumI(J,K))).mulAt a deg(n) deg(m + k) deg(n + m + k) (by omega)
        (cellWeightGen B (o I) x)
        ((P(J,K)).mulAt a deg(m) deg(k) deg(m + k) (by omega)
          (cellWeightGen B (o J) y) (cellWeightGen B (o K) z))) =
    (P(sumI(I,J),K)).mulAt a deg(n + m) deg(k) deg(n + m + k) (by omega)
      ((P(I,J)).mulAt a deg(n) deg(m) deg(n + m) (by omega)
        (cellWeightGen B (o I) x) (cellWeightGen B (o J) y)) (cellWeightGen B (o K) z) := by
  rw [← transportedGen_self B (o I) x, ← transportedGen_self B (o J) y,
    ← transportedGen_self B (o K) z]
  rw [products_mulAt_transportedGen B o (o J) (o K) rfl,
    products_mulAt_transportedGen B o (o I) (o J) rfl]
  erw [products_mulAt_transportedGen B o (I := I) (J := sumI(J,K)) (fj := instFintypeSum J K)
      (o I) (sumLexOrder (o J) (o K)) (Nat.add_assoc n m k).symm,
    products_mulAt_transportedGen B o (I := sumI(I,J)) (J := K) (fi := instFintypeSum I J)
      (sumLexOrder (o I) (o J)) (o K) rfl]
  exact restrict_transportedGen_eq B _ (o sumI(I,sumI(J,K))) _ (o sumI(sumI(I,J),K))
    (Equiv.sumAssoc I J K).toEmbedding _ _ (restrict_join_assoc B (o I) (o J) (o K) x y z)
    (@FintypeCat.fintype sumI(I,sumI(J,K))) (@FintypeCat.fintype sumI(sumI(I,J),K))

/-- The intermediate degrees in the two expressions can be chosen
independently, with one common total degree. -/
private theorem assoc_of_mulAt {i j l p q d : ℤ}
    {u : (((diagram B o).K I).X i).obj a} {v : (((diagram B o).K J).X j).obj a}
    {w : (((diagram B o).K K).X l).obj a}
    (hp : i + j = p) (hq : j + l = q) (hd : i + q = d)
    (h : ((A(I,J,K)).f d).app a
        ((P(I,sumI(J,K))).mulAt a i q d hd u ((P(J,K)).mulAt a j l q hq v w)) =
      (P(sumI(I,J),K)).mulAt a p l d (by omega) ((P(I,J)).mulAt a i j p hp u v) w) :
    ((A(I,J,K)).f (i + (j + l))).app a
        ((P(I,sumI(J,K))).mul a i (j + l) u ((P(J,K)).mul a j l v w)) =
      (P(sumI(I,J),K)).mulAt a (i + j) l _ (add_assoc i j l) ((P(I,J)).mul a i j u v) w := by
  subst p q d
  simpa only [Pairing.mulAt_rfl] using h

/-- Each weight is generated linearly by the cells in nonpositive degrees. -/
private theorem weight_induction (I : FintypeCat.{0}) (a : SimplexCategory)
    {motive : ∀ i : ℤ, (((diagram B o).K I).X i).obj a → Prop}
    (i : ℤ) (u : (((diagram B o).K I).X i).obj a)
    (zero : ∀ i, motive i 0)
    (add : ∀ i u v, motive i u → motive i v → motive i (u + v))
    (smul : ∀ i (c : B) u, motive i u → motive i (c • u))
    (basis : ∀ n (x : Cells I a n), motive deg(n) (cellWeightGen B (o I) x)) :
    motive i u := by
  rcases lt_or_ge 0 i with hi | hi
  · have := diagram_bounded B o I
    have h := ((diagram B o).K I).isZero_of_isStrictlyLE 0 i hi
    have hz := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp h a)
    rw [hz.elim u 0]
    exact zero i
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hi
  let e := cellWeightXIsoApp B (o I) n a
  suffices ∀ f : Cells I a n →₀ B, motive deg(n) (e.inv f) by
    exact (e.hom_inv_id_apply u) ▸ this (e.hom u)
  intro f
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact zero _
  | add f g hf hg =>
    rw [map_add]
    exact add _ _ _ hf hg
  | single x c =>
    have hx : e.hom (cellWeightGen B (o I) x) = Finsupp.single x 1 :=
      cellWeightXIsoApp_gen B (o I) x
    have hc : Finsupp.single x c = c • Finsupp.single x (1 : B) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, ← hx, map_smul, e.hom_inv_id_apply]
    exact smul _ _ _ (basis _ x)

private theorem products_assoc_eq (I J K : FintypeCat.{0}) (a : SimplexCategory)
    (i j l : ℤ) (u : (((diagram B o).K I).X i).obj a) (v : (((diagram B o).K J).X j).obj a)
    (w : (((diagram B o).K K).X l).obj a) :
    ((A(I,J,K)).f (i + (j + l))).app a
        ((P(I,sumI(J,K))).mul a i (j + l) u ((P(J,K)).mul a j l v w)) =
      (P(sumI(I,J),K)).mulAt a (i + j) l _ (add_assoc i j l) ((P(I,J)).mul a i j u v) w := by
  induction i, u using weight_induction B o I a with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add _ _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | smul _ _ _ hu => simp only [map_smul, LinearMap.smul_apply, hu]
  | basis n x =>
    induction j, v using weight_induction B o J a with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add _ _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | smul _ _ _ hu => simp only [map_smul, LinearMap.smul_apply, hu]
    | basis m y =>
      induction l, w using weight_induction B o K a with
      | zero => simp only [map_zero]
      | add _ _ _ hu hv => simp only [map_add, hu, hv]
      | smul _ _ _ hu => simp only [map_smul, hu]
      | basis k z =>
        exact assoc_of_mulAt B o (p := deg(n + m)) (q := deg(m + k)) (d := deg(n + m + k))
          (by omega) (by omega) (by omega) (products_assoc_gen_at B o x y z)

end Associativity

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the two ways of multiplying three weights agree after
restriction along the associator of disjoint unions, for any choice of orders.
This is the defining equation of `WeightDiagram.Products.Associative`. -/
theorem products_associative (B : CommRingCat.{0}) (o : Orders) :
    ∀ (I J K : FintypeCat.{0}) (a : SimplexCategory) (i j k : ℤ)
    (u : (((diagram B o).K I).X i).obj a) (v : (((diagram B o).K J).X j).obj a)
    (w : (((diagram B o).K K).X k).obj a),
    HEq ((((diagram B o).pull (I := sumI(sumI(I,J),K)) (J := sumI(I,sumI(J,K)))
      (Equiv.sumAssoc I J K).toEmbedding).f _).app a
      (((products B o).pair I sumI(J,K)).mul a i (j+k) u
        (((products B o).pair J K).mul a j k v w)))
    (((products B o).pair sumI(I,J) K).mul a (i+j) k
      (((products B o).pair I J).mul a i j u v) w) := by
  intro I J K a i j k u v w
  rw [products_assoc_eq B o I J K a i j k u v w]
  exact ((products B o).pair sumI(I,J) K).mulAt_heq a _ _ _ (add_assoc i j k) _ _

end Masullo.ADII.Higher.Weighted.Cell
