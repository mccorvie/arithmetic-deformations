module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Homology
public import Mathlib.LinearAlgebra.Alternating.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Iterated cup products, with alternation for inputs with vanishing squares. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex Function
open scoped Simplicial

universe u

variable {S : Type u} [CommRing S] (E : CosimplicialObject (CommAlgCat.{u} S))
local notation "K" => Functor.obj (affineCochains S) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation:max "L" m:arg => cup E (Nat.add_comm 1 m)
local notation "sq" => cup E (rfl : 1+1 = 2)

variable (e : ((affineCochains S).obj E).homology 0)

/-- Ordered cup product of n one-classes, with final coefficient e in H⁰. -/
@[expose] def products : (n : ℕ) → (Fin n → H 1) → H n :=
  Nat.rec (motive := fun n => (Fin n → H 1) → H n)
    (fun _ => e) (fun n f v => L n (v 0) (f (Fin.tail v)))

theorem products_zero (v : Fin 0 → H 1) : products E e 0 v = e := rfl

theorem products_succ (n : ℕ) (v : Fin (n+1) → H 1) :
    products E e (n+1) v = L n (v 0) (products E e n (Fin.tail v)) := rfl

theorem products_natural {F : CosimplicialObject (CommAlgCat.{u} S)} (α : E ⟶ F)
    (n : ℕ) (v : Fin n → H 1) :
    homologyMap ((affineCochains S).map α) n (products E e n v) =
      products F (homologyMap ((affineCochains S).map α) 0 e) n
        (fun i => homologyMap ((affineCochains S).map α) 1 (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [products_succ, cup_natural, ih, products_succ]
    rfl

/-- Splitting a tuple at vertex i turns its ordered product into the cup of
the two shorter products when the terminal coefficient is a left unit. -/
theorem products_split {i j n : ℕ} (h : i+j = n) (hu : ∀ a : H j, cup E (Nat.zero_add j) e a = a)
    (v : Fin n → H 1) :
    products E e n v =
      cup E h (products E e i (fun k => v ⟨k.val, by omega⟩))
        (products E e j (fun k => v ⟨i + k.val, by omega⟩)) := by
  induction i generalizing n with
  | zero =>
    obtain rfl : j = n := by omega
    rw [products_zero, hu]
    simp only [Nat.zero_add, Fin.eta]
  | succ i ih =>
    obtain rfl : i+j+1 = n := by omega
    rw [products_succ, ih rfl, products_succ, cup_assoc E (Nat.add_comm 1 i) rfl h]
    have he : (fun k : Fin j => Fin.tail v ⟨i+k.val, by omega⟩) =
        (fun k : Fin j => v ⟨i+1+k.val, by omega⟩) := by
      funext k
      apply congrArg v
      apply Fin.ext
      change i+k.val+1 = i+1+k.val
      omega
    rw [he]
    rfl

section Edges

open SimplexCategory
local notation "T" m:arg => E.obj ⦋m⦌

/-- Multiply the one-cochains along the consecutive edges [k,k+1]. -/
@[expose] def edges (n : ℕ) (x : Fin n → T 1) : T n :=
  ∏ k : Fin n, (E.map (subinterval k.val 1 (by omega : k.val+1 ≤ n))).hom (x k)

private theorem shift_edge (n : ℕ) (k : Fin n) :
    subinterval k.val 1 (by omega : k.val+1 ≤ n) ≫
      subinterval 1 n (by omega : 1+n ≤ n+1) =
        subinterval k.succ.val 1 (by omega : k.succ.val+1 ≤ n+1) := by
  ext v : 3
  exact Fin.ext rfl

private theorem edges_succ (n : ℕ) (x : Fin (n+1) → T 1) :
    edges E (n+1) x = aw E (Nat.add_comm 1 n) (x 0) (edges E n (Fin.tail x)) := by
  rw [edges, Fin.prod_univ_succ, aw, edges, map_prod]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← shift_edge, CategoryTheory.Functor.map_comp]
  rfl

/-- When e is represented by 1, an ordered product is represented by the
product of the restrictions to consecutive edges. -/
theorem products_apply (he : ((K).homologyι 0).hom e = project E 0 1)
    (n : ℕ) (v : Fin n → H 1) (x : Fin n → T 1)
    (hx : ∀ i, ((K).homologyι 1).hom (v i) = project E 1 (x i)) :
    ((K).homologyι n).hom (products E e n v) = project E n (edges E n x) := by
  induction n with
  | zero => simpa only [products_zero, edges, Fin.prod_univ_zero] using he
  | succ n ih =>
    rw [products_succ, edges_succ]
    exact cup_apply E _ _ _ _ _ (hx 0) (ih (Fin.tail v) (Fin.tail x) (fun i => hx i.succ))

end Edges

section Repetitions

private theorem repeat_left (a : H 1) (ha : sq a a = 0) (n : ℕ)
    (v : Fin n → H 1) (i : Fin n) (hi : v i = a) :
    L n a (products E e n v) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [products_succ, ← cup_assoc E (rfl : 1+1 = 2) (Nat.add_comm 1 n)
      (Nat.add_comm 2 n)]
    cases i using Fin.cases with
    | zero => rw [hi, ha, map_zero, LinearMap.zero_apply]
    | succ i =>
      rw [eq_neg_of_add_eq_zero_left (cup_skew E a (v 0)), map_neg, LinearMap.neg_apply,
        cup_assoc E (rfl : 1+1 = 2) (Nat.add_comm 1 n) (Nat.add_comm 2 n),
        ih (Fin.tail v) i hi, map_zero, neg_zero]

/-- Alternation only needs a square-zero proof for the repeated factor.
Skew symmetry moves that factor next to its other occurrence. -/
theorem products_repeat (n : ℕ) (v : Fin n → H 1) (i j : Fin n)
    (he : v i = v j) (hne : i ≠ j) (hs : sq (v i) (v i) = 0) :
    products E e n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [products_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ j => exact repeat_left E e _ hs n (Fin.tail v) j he.symm
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [he] at hs
        exact repeat_left E e _ hs n (Fin.tail v) i he
      | succ j =>
        rw [ih (Fin.tail v) i j he (fun h => hne (congrArg Fin.succ h)) hs, map_zero]

end Repetitions

section Linearity

theorem products_add (n : ℕ) (v : Fin n → H 1) (i : Fin n) (a b : H 1) :
    products E e n (update v i (a+b)) =
      products E e n (update v i a) + products E e n (update v i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [products_succ, update_self, Fin.tail_update_zero, map_add, LinearMap.add_apply]
    | succ i =>
      simp only [products_succ, update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, map_add]

theorem products_action (t : ∀ n : ℕ, H n → H n)
    (hl : ∀ (n : ℕ) (a : H 1) (b : H n), L n (t 1 a) b = t (n+1) (L n a b))
    (hr : ∀ (n : ℕ) (a : H 1) (b : H n), L n a (t n b) = t (n+1) (L n a b))
    (n : ℕ) (v : Fin n → H 1) (i : Fin n) (a : H 1) :
    products E e n (update v i (t 1 a)) = t n (products E e n (update v i a)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [products_succ, update_self, Fin.tail_update_zero, hl]
    | succ i =>
      simp only [products_succ, update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, hr]

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- Bundle the products of the images of an additive map as an alternating
map over the ring acting on classes. The action may come from degree zero. -/
@[expose] def alternatingProducts (t : ∀ n : ℕ, R →+* Module.End S (H n))
    (hl : ∀ (n : ℕ) (c : R) (a : H 1) (b : H n), L n (t 1 c a) b = t (n+1) c (L n a b))
    (hr : ∀ (n : ℕ) (c : R) (a : H 1) (b : H n), L n a (t n c b) = t (n+1) c (L n a b))
    (f : M →+ H 1) (hf : ∀ (c : R) (x : M), f (c • x) = t 1 c (f x))
    (hs : ∀ x, sq (f x) (f x) = 0) (n : ℕ) :
    let := Module.compHom (H n) (t n)
    M [⋀^Fin n]→ₗ[R] (H n) := by
  let := Module.compHom (H n) (t n)
  refine ⟨MultilinearMap.mk' (fun v => products E e n (f ∘ v)) ?_ ?_, ?_⟩
  · intro v i x y
    rw [comp_update, comp_update, comp_update, map_add, products_add]
  · intro v i c x
    rw [comp_update, comp_update, hf]
    exact products_action E e (fun k => t k c) (fun k => hl k c) (fun k => hr k c) n _ i _
  · intro v i j he hne
    exact products_repeat E e n (f ∘ v) i j (congrArg f he) hne (hs _)

end Linearity

end Masullo.ADIV.PrimeComparison.HodgeTateCup
