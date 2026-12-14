module

public import Masullo.ArithmeticDeformations.II.Sec7d_CellJoin
public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedPairing

/-!
# Pairing of cell resolutions

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855)
uses a resolution of the constant diagram to model totalization.
Here the join in block order gives the universal pairing of two finite
tensor powers of simplex chains. Extension along `embeddingDownNat` places
chains of degree `n` in cochain degree `-n` and is zero in positive degrees.

Use `pairing_mulAt_gen` to multiply basis elements in a specified total
degree and `pairing_hom_mulAt` to compute in the original chain modules.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

variable (R : Type) [CommRing R] {I J : Type} [Fintype I] [Fintype J]
  (r : LinearOrder I) (s : LinearOrder J)

local notation "K(" t ")" => HomologicalComplex.extend (chains R t) ComplexShape.embeddingDownNat

section Transport

variable {a : SimplexCategory} {i j : ℤ} {n : ℕ}

/-- Keep the cochain degree arbitrary so the same formula handles a successor
differential and either parenthesization of a sum of degrees. -/
private def degreeIso (hi : -(n : ℤ) = i) : (K(r)).X i ≅ modules R I n :=
  (chains R r).extendXIso ComplexShape.embeddingDownNat hi

private theorem isZero_pos (a : SimplexCategory) (hi : 0 < i) :
    Limits.IsZero (((K(r)).X i).obj a) := by
  have hz := (chains R r).isZero_extend_X ComplexShape.embeddingDownNat i
    (fun n ↦ by rw [ComplexShape.embeddingDownNat_f]; omega)
  exact (Functor.isZero_iff _).mp hz a

private theorem pos_eq_zero (hi : 0 < i) (u : ((K(r)).X i).obj a) : u = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp (isZero_pos R r a hi)).elim u 0

private theorem zero_or_chain (u : ((K(r)).X i).obj a) :
    u = 0 ∨ ∃ (n : ℕ) (hi : -(n : ℤ) = i) (x : (modules R I n).obj a),
      u = (degreeIso R r hi).inv.app a x := by
  rcases lt_or_ge 0 i with hi | hi
  · exact Or.inl (pos_eq_zero R r hi u)
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hi
  exact Or.inr ⟨n, hn.symm, (degreeIso R r hn.symm).hom.app a u,
    (((degreeIso R r hn.symm).app a).hom_inv_id_apply u).symm⟩

private theorem d_inv (hi : -((n + 1 : ℕ) : ℤ) = i) (hj : -(n : ℤ) = j)
    (x : (modules R I (n + 1)).obj a) :
    ((K(r)).d i j).app a ((degreeIso R r hi).inv.app a x) =
      (degreeIso R r hj).inv.app a (((differential R r n).app a).hom x) := by
  rw [HomologicalComplex.extend_d_eq _ _ hi hj, chains_d]
  have hx := ((degreeIso R r hi).app a).inv_hom_id_apply x
  exact congrArg (fun z ↦ (degreeIso R r hj).inv.app a (((differential R r n).app a).hom z)) hx

end Transport

section Product

variable {a b : SimplexCategory} {i j t : ℤ} {n m k : ℕ}

private def productOf (a : SimplexCategory) (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j) :
    ((K(r)).X i).obj a →ₗ[R] ((K(s)).X j).obj a →ₗ[R] ((K(sumLexOrder r s)).X (i + j)).obj a :=
  ((joinLinear R I J a (n := n) (m := m) rfl).compl₁₂
    ((degreeIso R r hi).hom.app a).hom ((degreeIso R s hj).hom.app a).hom).compr₂
      ((degreeIso R (sumLexOrder r s) (n := n + m) (i := i + j) (by omega)).inv.app a).hom

private def product (a : SimplexCategory) (i j : ℤ) :
    ((K(r)).X i).obj a →ₗ[R] ((K(s)).X j).obj a →ₗ[R] ((K(sumLexOrder r s)).X (i + j)).obj a :=
  if h : i ≤ 0 ∧ j ≤ 0 then
    productOf R r s a (n := (-i).toNat) (m := (-j).toNat) (by omega) (by omega)
  else 0

private theorem product_eq (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j) :
    product R r s a i j = productOf R r s a hi hj := by
  rw [product, dite_eq_left (show i ≤ 0 ∧ j ≤ 0 by omega)]
  congr 1 <;> omega

private theorem product_inv (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j) (h : n + m = k)
    (x : (modules R I n).obj a) (y : (modules R J m).obj a) :
    product R r s a i j ((degreeIso R r hi).inv.app a x) ((degreeIso R s hj).inv.app a y) =
      (degreeIso R (sumLexOrder r s) (n := k) (i := i + j) (by omega)).inv.app a
        (joinLinear R I J a h x y) := by
  subst k
  rw [product_eq R r s hi hj]
  exact congrArg₂ (fun u v ↦
    (degreeIso R (sumLexOrder r s) (n := n + m) (i := i + j) (by omega)).inv.app a
      (joinLinear R I J a (n := n) (m := m) rfl u v))
    (((degreeIso R r hi).app a).inv_hom_id_apply x)
    (((degreeIso R s hj).app a).inv_hom_id_apply y)

private theorem product_inv_at (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j)
    (ht : i + j = t) (h : n + m = k)
    (x : (modules R I n).obj a) (y : (modules R J m).obj a) :
    ((K(sumLexOrder r s)).XIsoOfEq ht).hom.app a
      (product R r s a i j ((degreeIso R r hi).inv.app a x) ((degreeIso R s hj).inv.app a y)) =
        (degreeIso R (sumLexOrder r s) (n := k) (i := t) (by omega)).inv.app a
          (joinLinear R I J a h x y) := by
  subst t
  exact product_inv R r s hi hj h x y

private theorem product_natural (f : a ⟶ b) (i j : ℤ)
    (u : ((K(r)).X i).obj a) (v : ((K(s)).X j).obj a) :
    ((K(sumLexOrder r s)).X (i + j)).map f (product R r s a i j u v) =
      product R r s b i j (((K(r)).X i).map f u) (((K(s)).X j).map f v) := by
  rcases zero_or_chain R r u with rfl | ⟨n, hi, x, rfl⟩
  · simp only [map_zero, LinearMap.zero_apply]
  rcases zero_or_chain R s v with rfl | ⟨m, hj, y, rfl⟩
  · simp only [map_zero]
  rw [product_inv R r s hi hj rfl, ← (degreeIso R r hi).inv.naturality_apply,
    ← (degreeIso R s hj).inv.naturality_apply, product_inv R r s hi hj rfl,
    ← NatTrans.naturality_apply, joinLinear_naturality]

private theorem product_d_left (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j) (h : n + m = k + 1)
    (x : (modules R I n).obj a) (y : (modules R J m).obj a) :
    ((K(sumLexOrder r s)).XIsoOfEq (show i + 1 + j = i + j + 1 by omega)).hom.app a
      (product R r s a (i + 1) j
        (((K(r)).d i (i + 1)).app a ((degreeIso R r hi).inv.app a x))
        ((degreeIso R s hj).inv.app a y)) =
    (degreeIso R (sumLexOrder r s) (n := k) (i := i + j + 1) (by omega)).inv.app a
      (joinBoundaryLeft r R J a h x y) := by
  cases n with
  | zero =>
    rw [pos_eq_zero R r (by omega)
      (((K(r)).d i (i + 1)).app a ((degreeIso R r hi).inv.app a x)), joinBoundaryLeft_zero]
    simp only [map_zero, LinearMap.zero_apply]
  | succ n =>
    have hi' : -(n : ℤ) = i + 1 := by omega
    rw [d_inv R r hi hi', joinBoundaryLeft_succ]
    exact product_inv_at R r s hi' hj (by omega) (by omega) _ _

private theorem sign_smul (hi : -(n : ℤ) = i) {M : ModuleCat.{0} R} (x : M) :
    i.negOnePow • x = (-1 : R) ^ n • x := by
  rw [← hi, Int.negOnePow_neg, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
    Int.cast_negOnePow_natCast]

private theorem product_d_right (hi : -(n : ℤ) = i) (hj : -(m : ℤ) = j) (h : n + m = k + 1)
    (x : (modules R I n).obj a) (y : (modules R J m).obj a) :
    i.negOnePow • ((K(sumLexOrder r s)).XIsoOfEq
      (show i + (j + 1) = i + j + 1 by omega)).hom.app a
      (product R r s a i (j + 1) ((degreeIso R r hi).inv.app a x)
        (((K(s)).d j (j + 1)).app a ((degreeIso R s hj).inv.app a y))) =
    (degreeIso R (sumLexOrder r s) (n := k) (i := i + j + 1) (by omega)).inv.app a
      (joinBoundaryRight s R I a h x y) := by
  cases m with
  | zero =>
    rw [pos_eq_zero R s (by omega)
      (((K(s)).d j (j + 1)).app a ((degreeIso R s hj).inv.app a y)), joinBoundaryRight_zero]
    simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | succ m =>
    have hj' : -(m : ℤ) = j + 1 := by omega
    rw [d_inv R s hj hj', joinBoundaryRight_succ, map_smul, sign_smul R hi]
    exact congrArg ((-1 : R) ^ n • ·) (product_inv_at R r s hi hj' (by omega) (by omega) _ _)

end Product

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: concatenate the two blocks of simplex chains, placing the
first block before the second in the order for Koszul signs. -/
def pairing : Pairing (K(r)) (K(s)) (K(sumLexOrder r s)) where
  mul := product R r s
  natural := product_natural R r s
  leibniz a i j u v := by
    rcases zero_or_chain R r u with rfl | ⟨n, hi, x, rfl⟩
    · simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rcases zero_or_chain R s v with rfl | ⟨m, hj, y, rfl⟩
    · simp only [map_zero, smul_zero, add_zero]
    by_cases hz : n + m = 0
    · exact (ModuleCat.isZero_iff_subsingleton.mp
        (isZero_pos R (sumLexOrder r s) a (i := i + j + 1) (by omega))).elim _ _
    obtain ⟨k, h⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have ht : -((k + 1 : ℕ) : ℤ) = i + j := by omega
    have ht' : -(k : ℤ) = i + j + 1 := by omega
    rw [product_d_left R r s hi hj h, product_d_right R r s hi hj h,
      product_inv R r s hi hj h, d_inv R (sumLexOrder r s) ht ht',
      differential_join, map_add]

local notation "E(" t "," n ")" =>
  HomologicalComplex.extendXIso (chains R t) ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f n)

section Formulas

variable {a : SimplexCategory} {n m k : ℕ}

/-- In the coordinates of the extension isomorphisms, the product at a
specified total degree is the bilinear join. -/
theorem pairing_mulAt_inv (h : n + m = k)
    (x : (modules R I n).obj a) (y : (modules R J m).obj a) :
    (pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        ((E(r,n)).inv.app a x) ((E(s,m)).inv.app a y) =
      (E(sumLexOrder r s,k)).inv.app a (joinLinear R I J a h x y) :=
  product_inv_at R r s (n := n) (m := m) rfl rfl (by omega) h x y

/-- The product of transported generators is the generator of the joined cell. -/
theorem pairing_mulAt_gen (h : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    (pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        ((E(r,n)).inv.app a (gen R x)) ((E(s,m)).inv.app a (gen R y)) =
      (E(sumLexOrder r s,k)).inv.app a (gen R (join h x y)) := by
  rw [pairing_mulAt_inv R r s h, joinLinear_gen]

/-- Read the product back in the free module on cells of degree `k`. -/
theorem pairing_hom_mulAt (h : n + m = k)
    (u : ((K(r)).X (-(n : ℤ))).obj a) (v : ((K(s)).X (-(m : ℤ))).obj a) :
    (E(sumLexOrder r s,k)).hom.app a
        ((pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega) u v) =
      joinLinear R I J a h ((E(r,n)).hom.app a u) ((E(s,m)).hom.app a v) := by
  have e := pairing_mulAt_inv R r s h ((E(r,n)).hom.app a u) ((E(s,m)).hom.app a v)
  have hu : (E(r,n)).inv.app a ((E(r,n)).hom.app a u) = u :=
    ((E(r,n)).app a).hom_inv_id_apply u
  have hv : (E(s,m)).inv.app a ((E(s,m)).hom.app a v) = v :=
    ((E(s,m)).app a).hom_inv_id_apply v
  rw [hu, hv] at e
  rw [e]
  exact ((E(sumLexOrder r s,k)).app a).inv_hom_id_apply _

/-- Extract the joined basis vector by applying the output isomorphism. -/
theorem pairing_hom_mulAt_gen (h : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    (E(sumLexOrder r s,k)).hom.app a
        ((pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
          ((E(r,n)).inv.app a (gen R x)) ((E(s,m)).inv.app a (gen R y))) =
      gen R (join h x y) := by
  rw [pairing_mulAt_gen R r s h]
  exact ((E(sumLexOrder r s,k)).app a).inv_hom_id_apply _

/-- The untransported product also has a generator formula, using the
extension isomorphism directly at the sum of the two cochain degrees. -/
theorem pairing_mul_gen (h : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    (pairing R r s).mul a (-(n : ℤ)) (-(m : ℤ))
        ((E(r,n)).inv.app a (gen R x)) ((E(s,m)).inv.app a (gen R y)) =
      ((chains R (sumLexOrder r s)).extendXIso ComplexShape.embeddingDownNat
        (i := k) (i' := -(n : ℤ) + -(m : ℤ))
        (by rw [ComplexShape.embeddingDownNat_f]; omega)).inv.app a (gen R (join h x y)) := by
  rw [← joinLinear_gen]
  exact product_inv R r s (n := n) (m := m) rfl rfl h _ _

end Formulas

section Universal

variable (a : SimplexCategory) (t : ℤ) (T : ModuleCat.{0} R)

/-- First solve the extension problem on inputs in the image of the grading embedding. -/
private theorem lift_on_cells
    (f : ∀ i j : ℤ, i + j = t → ((K(r)).X i).obj a →ₗ[R] ((K(s)).X j).obj a →ₗ[R] T) :
    ∃ g : ((K(sumLexOrder r s)).X t).obj a ⟶ T,
      ∀ (n m : ℕ) (e : -(n : ℤ) + -(m : ℤ) = t)
        (x : (modules R I n).obj a) (y : (modules R J m).obj a),
        g ((pairing R r s).mulAt a _ _ t e ((E(r,n)).inv.app a x) ((E(s,m)).inv.app a y)) =
          f _ _ e ((E(r,n)).inv.app a x) ((E(s,m)).inv.app a y) := by
  rcases lt_or_ge 0 t with ht | ht
  · refine ⟨0, ?_⟩
    intro n m e
    omega
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat ht
  let F (n m : ℕ) (h : n + m = k) :
      (modules R I n).obj a →ₗ[R] (modules R J m).obj a →ₗ[R] T :=
    (f (-(n : ℤ)) (-(m : ℤ)) (by omega)).compl₁₂
      ((E(r,n)).inv.app a).hom ((E(s,m)).inv.app a).hom
  obtain ⟨g, hg, -⟩ := existsUnique_join R (I := I) (J := J) (b := a) (M := T) F
  refine ⟨(E(sumLexOrder r s,k)).hom.app a ≫ g, ?_⟩
  intro n m e x y
  have h : n + m = k := by omega
  rw [pairing_mulAt_inv R r s h]
  exact (congrArg (fun z ↦ g z) (((E(sumLexOrder r s,k)).app a).inv_hom_id_apply _)).trans
    (hg n m h x y)

private theorem exists_lift
    (f : ∀ i j : ℤ, i + j = t → ((K(r)).X i).obj a →ₗ[R] ((K(s)).X j).obj a →ₗ[R] T) :
    ∃ g : ((K(sumLexOrder r s)).X t).obj a ⟶ T,
      ∀ (i j : ℤ) (e : i + j = t) (u : ((K(r)).X i).obj a) (v : ((K(s)).X j).obj a),
        g ((pairing R r s).mulAt a i j t e u v) = f i j e u v := by
  obtain ⟨g, hg⟩ := lift_on_cells R r s a t T f
  refine ⟨g, ?_⟩
  intro i j e u v
  rcases zero_or_chain R r u with rfl | ⟨n, rfl, x, rfl⟩
  · simp only [map_zero, LinearMap.zero_apply]
  rcases zero_or_chain R s v with rfl | ⟨m, rfl, y, rfl⟩
  · simp only [map_zero]
  exact hg n m e x y

end Universal

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the block pairing represents bilinear maps on each entire
integer diagonal. This also covers either or both blocks empty. -/
def pairingUniversal : (pairing R r s).Universal where
  lift a t T f := (exists_lift R r s a t T f).choose
  lift_mulAt a t T f := (exists_lift R r s a t T f).choose_spec
  hom_ext {a t T g g'} h := by
    rcases lt_or_ge 0 t with ht | ht
    · exact (isZero_pos R (sumLexOrder r s) a ht).eq_of_src _ _
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat ht
    apply (cancel_epi ((E(sumLexOrder r s,k)).app a).inv).mp
    apply join_ext
    intro n m e x y
    have he := h (-(n : ℤ)) (-(m : ℤ)) (by omega)
      ((E(r,n)).inv.app a (gen R x)) ((E(s,m)).inv.app a (gen R y))
    rw [pairing_mulAt_gen R r s e] at he
    exact he

/-- The universal lift on the generator of a joined cell is the prescribed
bilinear map evaluated on the corresponding pair of generators. -/
theorem pairingUniversal_lift_gen {a : SimplexCategory} {n m k : ℕ} (h : n + m = k)
    (T : ModuleCat.{0} R)
    (f : ∀ i j : ℤ, i + j = -(k : ℤ) → ((K(r)).X i).obj a →ₗ[R] ((K(s)).X j).obj a →ₗ[R] T)
    (x : Cells I a n) (y : Cells J a m) :
    (pairingUniversal R r s).lift a (-(k : ℤ)) T f
        ((E(sumLexOrder r s,k)).inv.app a (gen R (join h x y))) =
      f (-(n : ℤ)) (-(m : ℤ)) (by omega)
        ((E(r,n)).inv.app a (gen R x)) ((E(s,m)).inv.app a (gen R y)) := by
  rw [← pairing_mulAt_gen R r s h, Pairing.Universal.lift_mulAt]

end Masullo.ADII.Higher.Weighted.Cell
