module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal

/-! Complete II.3.8.4.1, p. 211. Interchanging two cosimplicial directions
of descent in the presence of a third, coefficient cochain degree. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSwap

open CategoryTheory Limits AlgebraicTopology HomologicalComplex₂ Preadditive Generic
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
    (D : SimplexCategory ⥤ SimplexCategory ⥤ CochainComplex V ℕ)

private def incl (i j k n : ℕ) (h : i + (j + k) = n) :
    ((D.obj ⦋i⦌).obj ⦋j⦌).X k ⟶
      ((totalCochains V).obj (D ⋙ totalCochains V)).X n :=
  (doubleComplex (D.obj ⦋i⦌)).ιTotal upN j k (j+k) rfl ≫
    (doubleComplex (D ⋙ totalCochains V)).ιTotal upN i (j+k) n h

private theorem ext {n : ℕ} {A : V}
    {f g : ((totalCochains V).obj (D ⋙ totalCochains V)).X n ⟶ A}
    (e : ∀ i j k h, incl D i j k n h ≫ f = incl D i j k n h ≫ g) : f = g := by
  apply total.hom_ext (K := doubleComplex (D ⋙ totalCochains V)) upN
  intro i t h
  apply total.hom_ext (K := doubleComplex (D.obj ⦋i⦌)) (i₁₂ := t) upN
  intro j k hk
  obtain rfl : j + k = t := hk
  exact (Category.assoc _ _ _).symm.trans ((e i j k h).trans (Category.assoc _ _ _))

private theorem flip_degree (i j k n t : ℕ) (h : i + t = n) (e : j + k = t) :
    j + (i + k) = n := by rw [Nat.add_left_comm, e, h]

private def transposition (n : ℕ) :
    ((totalCochains V).obj (D ⋙ totalCochains V)).X n ⟶
      ((totalCochains V).obj (D.flip ⋙ totalCochains V)).X n :=
  (doubleComplex (D ⋙ totalCochains V)).totalDesc (c₁₂ := upN) (i₁₂ := n) fun i t h =>
    (doubleComplex (D.obj ⦋i⦌)).totalDesc (c₁₂ := upN) (i₁₂ := t) fun j k e =>
      (-1 : ℤˣ) ^ (i*j) • incl D.flip j i k n (flip_degree i j k n t h e)

private theorem incl_transposition (i j k n : ℕ) (h : i + (j + k) = n) :
    incl D i j k n h ≫ transposition D n =
      (-1 : ℤˣ) ^ (i*j) • incl D.flip j i k n ((Nat.add_left_comm j i k).trans h) := by
  unfold incl transposition
  erw [Category.assoc, ι_totalDesc, ι_totalDesc]
  rfl

private theorem involution (n : ℕ) :
    transposition D n ≫ transposition D.flip n = 𝟙 _ := by
  apply ext D
  intro i j k h
  rw [← Category.assoc, incl_transposition, Linear.units_smul_comp,
    incl_transposition, smul_smul, Nat.mul_comm j i, Int.units_mul_self, one_smul,
    Category.comp_id]
  rfl

private theorem coface (E : SimplexCategory ⥤ CochainComplex V ℕ) (i k : ℕ) :
    ((doubleComplex E).d i (i+1)).f k =
      ∑ a : Fin (i+2), (-1 : ℤ) ^ a.val • (E.map (SimplexCategory.δ a)).f k := by
  have hd : (doubleComplex E).d i (i+1) = AlternatingCofaceMapComplex.objD E i :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD E) i
  rw [hd, ← HomologicalComplex.eval_map]
  unfold AlternatingCofaceMapComplex.objD
  rw [Functor.map_sum]
  rfl

private theorem outer_d (i j k : ℕ) :
    (doubleComplex (D.obj ⦋i⦌)).ιTotal upN j k (j+k) rfl ≫
      ((doubleComplex (D ⋙ totalCochains V)).d i (i+1)).f (j+k) =
    ((doubleComplex (D.flip.obj ⦋j⦌)).d i (i+1)).f k ≫
      (doubleComplex (D.obj ⦋i+1⦌)).ιTotal upN j k (j+k) rfl := by
  erw [coface, coface, comp_sum, sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [comp_zsmul, zsmul_comp]
  exact congrArg ((-1 : ℤ) ^ a.val • ·) (ιTotal_map (doubleComplex (D.obj ⦋i⦌)) (doubleComplex (D.obj ⦋i+1⦌))
    ((alternatingCofaceMapComplex _).map (D.map (SimplexCategory.δ a))) upN j k (j+k) rfl)

private theorem bicomplex_d (B : HomologicalComplex₂ V upN upN) (i j n : ℕ)
    (h : i + j = n) :
    B.ιTotal upN i j n h ≫ (B.total upN).d n (n+1) =
      (B.d i (i+1)).f j ≫ B.ιTotal upN (i+1) j (n+1)
        (show i+1+j = n+1 by omega) +
      (-1 : ℤˣ)^i • ((B.X i).d j (j+1) ≫ B.ιTotal upN i (j+1) (n+1)
        (show i+(j+1) = n+1 by omega)) := by
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel i (i+1) from rfl) j (n+1) (show i+1+j = n+1 by omega),
    B.d₂_eq upN i (show (upN).Rel j (j+1) from rfl) (n+1) (show i+(j+1) = n+1 by omega)]
  exact congrArg (· + _) (one_smul ℤˣ _)

private theorem incl_eq (i j k t n : ℕ) (ht : j + k = t) (h : i + t = n) :
    (doubleComplex (D.obj ⦋i⦌)).ιTotal upN j k t ht ≫
      (doubleComplex (D ⋙ totalCochains V)).ιTotal upN i t n h =
        incl D i j k n (by omega) := by
  subst t
  rfl

private def rowD (E : SimplexCategory ⥤ CochainComplex V ℕ) (j k : ℕ) :
    (E.obj ⦋j⦌).X k ⟶ (E.obj ⦋j+1⦌).X k :=
  ((doubleComplex E).d j (j+1)).f k

private def columnD (i j k : ℕ) :
    ((D.obj ⦋i⦌).obj ⦋j⦌).X k ⟶ ((D.obj ⦋i+1⦌).obj ⦋j⦌).X k :=
  rowD (D.flip.obj ⦋j⦌) i k

-- The three contributions are signed by 1, (-1)^i and (-1)^(i+j).
private theorem incl_d (i j k n : ℕ) (h : i + (j + k) = n) :
    incl D i j k n h ≫ ((totalCochains V).obj (D ⋙ totalCochains V)).d n (n+1) =
      columnD D i j k ≫ incl D (i+1) j k (n+1) (by omega) +
      (-1 : ℤˣ)^i • (rowD (D.obj ⦋i⦌) j k ≫
        incl D i (j+1) k (n+1) (by omega) +
      (-1 : ℤˣ)^j • (((D.obj ⦋i⦌).obj ⦋j⦌).d k (k+1) ≫
        incl D i j (k+1) (n+1) (by omega))) := by
  let edge := (doubleComplex (D ⋙ totalCochains V)).ιTotal upN i (j+k+1) (n+1)
    (show i+(j+k+1) = n+1 by omega)
  unfold incl
  erw [Category.assoc, bicomplex_d (doubleComplex (D ⋙ totalCochains V)), comp_add,
    ← Category.assoc, outer_d, Category.assoc, Linear.comp_units_smul,
    ← Category.assoc _ ((doubleComplex (D ⋙ totalCochains V)).X i |>.d (j+k) (j+k+1)),
    bicomplex_d (doubleComplex (D.obj ⦋i⦌)), add_comp, Category.assoc _ _ edge, incl_eq D i (j+1) k,
    Linear.units_smul_comp, Category.assoc _ _ edge, incl_eq D i j (k+1)]
  rfl

private theorem signs {A B : V} (a b c : A ⟶ B) (i j : ℕ) :
    (-1 : ℤˣ)^(i*j) • (b + (-1 : ℤˣ)^j • (a + (-1 : ℤˣ)^i • c)) =
      (-1 : ℤˣ)^((i+1)*j) • a +
      (-1 : ℤˣ)^i • ((-1 : ℤˣ)^(i*(j+1)) • b +
        (-1 : ℤˣ)^j • ((-1 : ℤˣ)^(i*j) • c)) := by
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one, pow_add, smul_add, smul_smul]
  rw [mul_left_comm ((-1 : ℤˣ)^i) ((-1 : ℤˣ)^(i*j)), Int.units_mul_self, mul_one,
    add_left_comm]
  congr 2
  ac_rfl

private theorem comm (n : ℕ) :
    transposition D n ≫ ((totalCochains V).obj (D.flip ⋙ totalCochains V)).d n (n+1) =
      ((totalCochains V).obj (D ⋙ totalCochains V)).d n (n+1) ≫ transposition D (n+1) := by
  apply ext D
  intro i j k h
  rw [← Category.assoc, incl_transposition, Linear.units_smul_comp, incl_d,
    ← Category.assoc, incl_d]
  simp only [add_comp, Linear.units_smul_comp, Category.assoc, incl_transposition,
    Linear.comp_units_smul]
  exact signs _ _ _ i j

/-- Swapping the two cosimplicial directions of iterated total cochains.
The sign in bidegree $(i,j)$ is $(-1)^{ij}$. -/
public def swap :
    (totalCochains V).obj (D ⋙ totalCochains V) ≅
      (totalCochains V).obj (D.flip ⋙ totalCochains V) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ⟨transposition D n, transposition D.flip n, involution D n, involution D.flip n⟩)
    (by rintro i _ rfl; exact comm D i)

/-- The sign is trivial on the edge used for the outer augmentation. -/
public theorem ι_swap_zero (j k n : ℕ) (h : j + k = n) :
    (doubleComplex (D.obj ⦋0⦌)).ιTotal upN j k n h ≫
      (doubleComplex (D ⋙ totalCochains V)).ιTotal upN 0 n n (Nat.zero_add _) ≫
      (swap D).hom.f n =
    (doubleComplex (D.flip.obj ⦋j⦌)).ιTotal upN 0 k k (Nat.zero_add _) ≫
      (doubleComplex (D.flip ⋙ totalCochains V)).ιTotal upN j k n h := by
  erw [← Category.assoc, incl_eq, incl_eq D.flip]
  change incl D 0 j k n _ ≫ transposition D n = _
  rw [incl_transposition, Nat.zero_mul, pow_zero, one_smul]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSwap
