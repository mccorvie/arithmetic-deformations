module

public import Masullo.ArithmeticDeformations.II.Sec7d_DoubleHom_Components

/-!
# Signed interchange of two unbounded weighted Hom complexes

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`). For the underlying
complexes in the resolution approach, two natural inputs can be evaluated
in either order. The comparison is defined even for different weights and
without any bound on the three complexes. In degree `n` the target degree
is `i + j + n` and the sign uses the input degrees `i` and `j`.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Interchange

open CategoryTheory
variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
open CochainComplex HomComplex
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Wt" => CochainComplex (Δ ⥤ (ModuleCat R : Type 1)) ℤ

variable {K K' L L' : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ}
  {B B' : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

variable {n : ℤ}

theorem evaluate_add (z w : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) :
    evaluate (z + w) i j k h a b x y =
      evaluate z i j k h a b x y + evaluate w i j k h a b x y := by
  simp only [evaluate_v _ _ _ _ _ _ rfl]
  rfl

theorem evaluate_smul (r : R) (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) :
    evaluate (r • z) i j k h a b x y = r • evaluate z i j k h a b x y := by
  simp only [evaluate_v _ _ _ _ _ _ rfl]
  rfl

/-- Transpose all components and apply the Koszul sign of the inputs. -/
def swap (z : Cochain K (rows L B) n) : Cochain L (rows K B.flip) n :=
  assemble L K B.flip n fun j i k h =>
    (i * j).negOnePow • transpose _ _ _ (component z i j k (by omega))

theorem component_swap (z : Cochain K (rows L B) n) (j i k : ℤ) (h : j + i + n = k) :
    component (swap z) j i k h =
      (i * j).negOnePow • transpose _ _ _ (component z i j k (by omega)) := by
  unfold swap
  exact component_assemble (B := B.flip) _ j i k h

theorem evaluate_swap (z : Cochain K (rows L B) n) (j i k : ℤ) (h : j + i + n = k)
    (b a : Δ) (y : (L.X j).obj b) (x : (K.X i).obj a) :
    evaluate (swap z) j i k h b a y x =
      (i * j).negOnePow • evaluate z i j k (by omega) a b x y := by
  rw [evaluate_eq, component_swap, evaluate_eq]
  refine (value_sign (i * j).negOnePow
    (transpose _ _ _ (component z i j k (by omega))) b a y x).trans ?_
  exact congrArg ((i * j).negOnePow • ·) (value_transpose (component z i j k (by omega)) a b x y)

theorem swap_swap (z : Cochain K (rows L B) n) : swap (swap z) = z := by
  apply evaluate_ext
  intro i j k h a b x y
  rw [evaluate_swap, evaluate_swap, mul_comm j i, smul_smul, Int.units_mul_self, one_smul]

theorem swap_add (z w : Cochain K (rows L B) n) : swap (z + w) = swap z + swap w := by
  apply evaluate_ext
  intro i j k h a b x y
  rw [evaluate_swap, evaluate_add, evaluate_add, evaluate_swap, evaluate_swap, smul_add]

theorem swap_smul (r : R) (z : Cochain K (rows L B) n) : swap (r • z) = r • swap z := by
  apply evaluate_ext
  intro i j k h a b x y
  rw [evaluate_swap, evaluate_smul, evaluate_smul, evaluate_swap, smul_comm]

/-- The actual linear equivalence in every integral cochain degree. -/
def swapEquiv (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) (n : ℤ) :
    Cochain K (rows L B) n ≃ₗ[R] Cochain L (rows K B.flip) n where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  map_add' := swap_add
  map_smul' := swap_smul

theorem swapEquiv_apply (z : Cochain K (rows L B) n) :
    swapEquiv K L B n z = swap z := by rfl

theorem swapEquiv_symm_apply (z : Cochain L (rows K B.flip) n) :
    (swapEquiv K L B n).symm z = swap z := by rfl

section Differential

private theorem inner_δ (Q : Wt) {p q : ℤ} (hpq : p + 1 = q)
    (u : Cochain L Q p) (j k : ℤ) (h : j + q = k)
    (b : Δ) (y : (L.X j).obj b) :
    ((δ p q u).v j k h).app b y =
      (Q.d (k - 1) k).app b ((u.v j (k - 1) (by omega)).app b y) +
      q.negOnePow • ((u.v (j + 1) k (by omega)).app b ((L.d j (j + 1)).app b y)) := by
  rw [δ_v p q hpq u j k h (k - 1) (j + 1) rfl rfl]
  rfl

/-- Mathlib's iterated Hom differential consists of the coefficient
differential, the second input with sign `(-1)^(i+m)`, and the first
input with sign `(-1)^m`, where `m = n+1`. -/
theorem evaluate_δ {m : ℤ} (hm : n + 1 = m) (z : Cochain K (rows L B) n)
    (i j k : ℤ) (h : i + j + m = k) (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) :
    evaluate (δ n m z) i j k h a b x y =
      ((B.obj a).obj b).d (k - 1) k (evaluate z i j (k - 1) (by omega) a b x y) +
      (i + m).negOnePow • evaluate z i (j + 1) k (by omega) a b x ((L.d j (j + 1)).app b y) +
      m.negOnePow • evaluate z (i + 1) j k (by omega) a b ((K.d i (i + 1)).app a x) y := by
  rw [evaluate_v z (i + 1) j k _ (i + m) (by omega)]
  simp only [evaluate_v _ _ _ _ _ _ rfl]
  rw [δ_v n m hm z i (i + m) rfl (i + n) (i + 1) (by omega) rfl]
  exact congrArg (· + _) (inner_δ ((diagramComplex R).obj (B.obj a))
      (L := L) (p := i + n) (q := i + m) (by omega) ((z.v i (i + n) rfl).app a x)
      j k (by omega) b y)

private theorem interchange_sign {M : Type} [AddCommGroup M] (i j m : ℤ) (d u v : M) :
    (i * j).negOnePow • d +
        (j + m).negOnePow • ((i + 1) * j).negOnePow • u +
        m.negOnePow • (i * (j + 1)).negOnePow • v =
      (i * j).negOnePow • (d + (i + m).negOnePow • v + m.negOnePow • u) := by
  have hu : (j + m).negOnePow * ((i + 1) * j).negOnePow =
      (i * j).negOnePow * m.negOnePow := by
    rw [add_mul, one_mul, Int.negOnePow_add, Int.negOnePow_add,
      mul_comm (i * j).negOnePow j.negOnePow, mul_mul_mul_comm, Int.units_mul_self, one_mul,
      mul_comm]
  have hv : m.negOnePow * (i * (j + 1)).negOnePow =
      (i * j).negOnePow * (i + m).negOnePow := by
    rw [mul_add, mul_one, Int.negOnePow_add, Int.negOnePow_add, mul_comm m.negOnePow, mul_assoc]
  rw [smul_add, smul_add, smul_smul, smul_smul, hu, hv, smul_smul, smul_smul, add_right_comm]

private theorem map_sign {M N : ModuleCat.{0} R} (f : M ⟶ N) (r : ℤˣ) (x : M) :
    f (r • x) = r • f x := map_zsmul f.hom (r : ℤ) x

/-- The signed interchange commutes with Mathlib's Hom differential. -/
theorem δ_swap (m : ℤ) (z : Cochain K (rows L B) n) :
    δ n m (swap z) = swap (δ n m z) := by
  by_cases hm : n + 1 = m
  · apply evaluate_ext
    intro j i k h b a y x
    rw [evaluate_δ hm, evaluate_swap, evaluate_swap, evaluate_swap, evaluate_swap, evaluate_δ hm,
      map_sign]
    exact interchange_sign i j m _ _ _
  · rw [δ_shape _ _ hm, δ_shape _ _ hm]
    exact (map_zero (swapEquiv K L B m)).symm

end Differential

/-- Paper: Theorem 7.2.1, p. 14. Auxiliary interchange for the resolution
approach in ADII v1. With any two unbounded weights, taking the linear Hom
complexes in opposite orders gives canonically isomorphic complexes of modules. -/
def swapIso (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) :
    linearHomComplex R K (rows L B) ≅ linearHomComplex R L (rows K B.flip) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (swapEquiv K L B n).toModuleIso)
    fun _ m _ => ModuleCat.hom_ext (LinearMap.ext fun z => δ_swap m z)

theorem swapIso_hom_apply (z : Cochain K (rows L B) n) :
    (swapIso K L B).hom.f n z = swap z := by rfl

theorem swapIso_inv_apply (z : Cochain L (rows K B.flip) n) :
    (swapIso K L B).inv.f n z = swap z := by rfl

theorem evaluate_swapIso_hom (z : Cochain K (rows L B) n) (j i k : ℤ) (h : j + i + n = k)
    (b a : Δ) (y : (L.X j).obj b) (x : (K.X i).obj a) :
    evaluate ((swapIso K L B).hom.f n z) j i k h b a y x =
      (i * j).negOnePow • evaluate z i j k (by omega) a b x y := by
  rw [swapIso_hom_apply, evaluate_swap]

theorem swapIso_symm (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) :
    (swapIso K L B).symm = swapIso L K B.flip := by
  apply Iso.ext
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact (swapIso_inv_apply (K := K) (L := L) (B := B) (n := n) z).trans
    (swapIso_hom_apply (K := L) (L := K) (B := B.flip) (n := n) z).symm

/-- Evaluation of the chain map in the two weights and the target. -/
theorem evaluate_doubleMap (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B')
    (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (a b : Δ) (x : (K'.X i).obj a) (y : (L'.X j).obj b) :
    evaluate ((doubleMap f g t).f n z) i j k h a b x y =
      ((t.app a).app b).f k
        (evaluate z i j k h a b ((f.f i).app a x) ((g.f j).app b y)) := by
  rw [evaluate_eq, component_natural, value_mapInputs, evaluate_eq]
  rfl

theorem swap_natural (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B')
    (z : Cochain K (rows L B) n) :
    swap ((doubleMap f g t).f n z) =
      (doubleMap g f ((flipFunctor _ _ _).map t)).f n (swap z) := by
  apply evaluate_ext
  intro j i k h b a y x
  rw [evaluate_swap, evaluate_doubleMap, evaluate_doubleMap, evaluate_swap, map_sign]
  rfl

/-- Naturality for arbitrary chain maps in both weights and an arbitrary
morphism of bicosimplicial complexes. -/
theorem swapIso_natural (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B') :
    doubleMap f g t ≫ (swapIso K' L' B').hom =
      (swapIso K L B).hom ≫ doubleMap g f ((flipFunctor _ _ _).map t) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact swap_natural f g t (n := n) z

section Functoriality

variable {K'' L'' : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ}
  {B'' : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

theorem doubleMap_id (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) :
    doubleMap (𝟙 K) (𝟙 L) (𝟙 B) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  refine evaluate_ext (K := K) (L := L) (B := B) (n := n) fun i j k h a b x y => ?_
  exact evaluate_doubleMap (𝟙 K) (𝟙 L) (𝟙 B) (n := n) z i j k h a b x y

theorem doubleMap_comp (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B')
    (f' : K'' ⟶ K') (g' : L'' ⟶ L') (t' : B' ⟶ B'') :
    doubleMap f g t ≫ doubleMap f' g' t' = doubleMap (f' ≫ f) (g' ≫ g) (t ≫ t') := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  change (doubleMap f' g' t').f n ((doubleMap f g t).f n z) =
    (doubleMap (f' ≫ f) (g' ≫ g) (t ≫ t')).f n z
  apply evaluate_ext
  intros
  rw [evaluate_doubleMap, evaluate_doubleMap, evaluate_doubleMap]
  rfl

/-- The iterated Hom complex as a functor of the bicosimplicial coefficients. -/
@[expose] def doubleHom (K L : Wt) : (Δ ⥤ Δ ⥤ Ch) ⥤ Ch where
  obj B := linearHomComplex R K (rows L B)
  map t := doubleMap (𝟙 K) (𝟙 L) t
  map_id := doubleMap_id K L
  map_comp t t' := by rw [doubleMap_comp, Category.id_comp, Category.id_comp]

/-- The comparison is a natural isomorphism on all bicosimplicial complexes. -/
def swapNatIso (K L : Wt) :
    doubleHom K L ≅ flipFunctor _ _ _ ⋙ doubleHom L K :=
  NatIso.ofComponents (swapIso K L) (fun t => swapIso_natural (𝟙 K) (𝟙 L) t)

theorem swapNatIso_app (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) :
    (swapNatIso K L).app B = swapIso K L B := by rfl

end Functoriality

end Masullo.ADII.Higher.Weighted.Interchange
