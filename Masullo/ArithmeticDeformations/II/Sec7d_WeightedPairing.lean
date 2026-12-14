module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom

/-!
# External multiplication on weighted Hom complexes

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, lines 838–855), uses a
resolution of the constant diagram to compute totalization. We construct
the binary operation for such a model with general weights. The only
universal property needed is in individual weight degrees at each simplex.

Both pairings are on complexes of cosimplicial modules. For coefficients
we use `transpose`. Moving the second cochain past the first weight gives
the Koszul sign. The Hom differential then satisfies the Leibniz rule.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CochainComplex.HomComplex

variable {R : Type} [CommRing R]
variable {K L M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable {X Y Z : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

/-- A graded bilinear pairing of complexes of diagrams, compatible with
simplex maps and with the two differentials. -/
structure Pairing (K L M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ) where
  mul (a : SimplexCategory) (i j : ℤ) :
    (K.X i).obj a →ₗ[R] (L.X j).obj a →ₗ[R] (M.X (i + j)).obj a
  natural {a b : SimplexCategory} (f : a ⟶ b) (i j : ℤ)
      (u : (K.X i).obj a) (v : (L.X j).obj a) :
    (M.X (i + j)).map f (mul a i j u v) =
      mul b i j ((K.X i).map f u) ((L.X j).map f v)
  leibniz (a : SimplexCategory) (i j : ℤ) (u : (K.X i).obj a) (v : (L.X j).obj a) :
    (M.d (i + j) (i + j + 1)).app a (mul a i j u v) =
      (M.XIsoOfEq (show i + 1 + j = i + j + 1 by omega)).hom.app a
        (mul a (i + 1) j ((K.d i (i + 1)).app a u) v) +
      i.negOnePow • (M.XIsoOfEq (show i + (j + 1) = i + j + 1 by omega)).hom.app a
        (mul a i (j + 1) u ((L.d j (j + 1)).app a v))

namespace Pairing

variable (P : Pairing K L M)

/-- Evaluate the product in any specified degree equal to the sum. -/
@[expose] def mulAt (a : SimplexCategory) (i j n : ℤ) (h : i + j = n) :
    (K.X i).obj a →ₗ[R] (L.X j).obj a →ₗ[R] (M.X n).obj a :=
  (P.mul a i j).compr₂ ((M.XIsoOfEq h).hom.app a).hom

theorem mulAt_apply (a : SimplexCategory) (i j n : ℤ) (h : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    P.mulAt a i j n h u v = (M.XIsoOfEq h).hom.app a (P.mul a i j u v) := rfl

@[simp] theorem mulAt_rfl (a : SimplexCategory) (i j : ℤ) :
    P.mulAt a i j (i + j) rfl = P.mul a i j := by
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem mulAt_heq (a : SimplexCategory) (i j n : ℤ) (h : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    HEq (P.mulAt a i j n h u v) (P.mul a i j u v) := by
  subst n
  rw [mulAt_rfl]

/-- Rebracket either input degree of a nested product. -/
theorem mul_heq (a : SimplexCategory) {i i' j j' : ℤ} (hi : i = i') (hj : j = j')
    {u : (K.X i).obj a} {u' : (K.X i').obj a} {v : (L.X j).obj a} {v' : (L.X j').obj a}
    (hu : HEq u u') (hv : HEq v v') :
    HEq (P.mul a i j u v) (P.mul a i' j' u' v') := by
  subst i' j'
  rw [eq_of_heq hu, eq_of_heq hv]

theorem natural_mulAt {a b : SimplexCategory} (f : a ⟶ b) (i j n : ℤ) (h : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    (M.X n).map f (P.mulAt a i j n h u v) =
      P.mulAt b i j n h ((K.X i).map f u) ((L.X j).map f v) := by
  subst n
  rw [mulAt_rfl, mulAt_rfl, P.natural]

theorem d_mulAt (a : SimplexCategory) (i j n : ℤ) (h : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    (M.d n (n + 1)).app a (P.mulAt a i j n h u v) =
      P.mulAt a (i + 1) j (n + 1) (by omega) ((K.d i (i + 1)).app a u) v +
      i.negOnePow • P.mulAt a i (j + 1) (n + 1) (by omega) u ((L.d j (j + 1)).app a v) := by
  subst n
  rw [mulAt_rfl]
  exact P.leibniz a i j u v

/-- The degreewise tensor universal property. Each family on the entire
diagonal extends to a unique map, with no support or boundedness condition. -/
structure Universal where
  lift (a : SimplexCategory) (n : ℤ) (T : ModuleCat.{0} R)
    (f : ∀ i j : ℤ, i + j = n → (K.X i).obj a →ₗ[R] (L.X j).obj a →ₗ[R] T) :
    (M.X n).obj a ⟶ T
  lift_mulAt (a : SimplexCategory) (n : ℤ) (T : ModuleCat.{0} R)
    (f : ∀ i j : ℤ, i + j = n → (K.X i).obj a →ₗ[R] (L.X j).obj a →ₗ[R] T)
    (i j : ℤ) (h : i + j = n) (u : (K.X i).obj a) (v : (L.X j).obj a) :
    lift a n T f (P.mulAt a i j n h u v) = f i j h u v
  hom_ext {a : SimplexCategory} {n : ℤ} {T : ModuleCat.{0} R} {g g' : (M.X n).obj a ⟶ T}
    (h : ∀ (i j : ℤ) (e : i + j = n) (u : (K.X i).obj a) (v : (L.X j).obj a),
      g (P.mulAt a i j n e u v) = g' (P.mulAt a i j n e u v)) : g = g'

end Pairing

section Evaluation

/-- The integer sign used by external products agrees with the unit
acting in the Hom complex differential. -/
theorem negOnePow_smul_eq {A : Type*} [AddCommGroup A] (p : ℤ) (x : A) :
    p.negOnePow • x = (if Even p then (1 : ℤ) else -1) • x := by
  rw [Units.smul_def]
  by_cases h : Even p
  · rw [ite_eq_left h, Int.negOnePow_even p h, Units.val_one]
  · rw [ite_eq_right h, Int.negOnePow_odd p (Int.not_even_iff_odd.mp h),
      Units.val_neg, Units.val_one]

/-- Degree transport on a transposed diagram is pointwise transport. -/
theorem transpose_XIsoOfEq_app (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    {i j : ℤ} (h : i = j) (a : SimplexCategory) :
    (((transpose R).obj X).XIsoOfEq h).hom.app a = ((X.obj a).XIsoOfEq h).hom := by
  subst j
  rfl

theorem projection_naturality (p : ℤ) (x : ((total K).obj X).X p)
    (i r : ℤ) (hr : i + p = r) {a b : SimplexCategory} (f : a ⟶ b)
    (u : (K.X i).obj a) :
    projection K X p i r hr b x ((K.X i).map f u) =
      (X.map f).f r (projection K X p i r hr a x u) :=
  (Cochain.v x i r hr).naturality_apply f u

/-- The differential evaluated on a single homogeneous weight element. -/
theorem projection_d_apply (p : ℤ) (x : ((total K).obj X).X p)
    (i r : ℤ) (hr : i + p = r) (a : SimplexCategory) (u : (K.X i).obj a) :
    projection K X (p + 1) i (r + 1) (by omega) a (((total K).obj X).d p (p + 1) x) u =
      (X.obj a).d r (r + 1) (projection K X p i r hr a x u) +
      (p + 1).negOnePow • projection K X p (i + 1) (r + 1) (by omega) a x
        ((K.d i (i + 1)).app a u) := by
  rw [projection_d K X p x i r hr a]
  rfl

theorem projection_add_apply (p i r : ℤ) (hr : i + p = r) (a : SimplexCategory)
    (x y : ((total K).obj X).X p) (u : (K.X i).obj a) :
    projection K X p i r hr a (x + y) u =
      projection K X p i r hr a x u + projection K X p i r hr a y u := rfl

theorem projection_smul_apply (p i r : ℤ) (hr : i + p = r) (a : SimplexCategory)
    (c : R) (x : ((total K).obj X).X p) (u : (K.X i).obj a) :
    projection K X p i r hr a (c • x) u = c • projection K X p i r hr a x u := rfl

theorem projection_zsmul_apply (p i r : ℤ) (hr : i + p = r) (a : SimplexCategory)
    (c : ℤ) (x : ((total K).obj X).X p) (u : (K.X i).obj a) :
    projection K X p i r hr a (c • x) u = c • projection K X p i r hr a x u := by
  rw [map_zsmul]
  rfl

theorem projection_negOnePow_smul_apply (p i r : ℤ) (hr : i + p = r) (a : SimplexCategory)
    (n : ℤ) (x : ((total K).obj X).X p) (u : (K.X i).obj a) :
    projection K X p i r hr a (n.negOnePow • x) u =
      n.negOnePow • projection K X p i r hr a x u :=
  projection_zsmul_apply p i r hr a n.negOnePow x u

/-- Absorb transport of the cochain degree in the degree equation of a projection. -/
theorem projection_XIsoOfEq {p q : ℤ} (e : p = q) (x : ((total K).obj X).X p)
    (i r : ℤ) (hr : i + q = r) (a : SimplexCategory) :
    projection K X q i r hr a ((((total K).obj X).XIsoOfEq e).hom x) =
      projection K X p i r (by omega) a x := by
  subst q
  rfl

/-- Absorb transport of the weight degree in the degree equation of a projection. -/
theorem projection_weight_XIsoOfEq {i j : ℤ} (e : i = j)
    (p r : ℤ) (hr : j + p = r) (a : SimplexCategory) (x : ((total K).obj X).X p)
    (u : (K.X i).obj a) :
    projection K X p j r hr a x ((K.XIsoOfEq e).hom.app a u) =
      projection K X p i r (by omega) a x u := by
  subst j
  rfl

/-- Projection respects heterogeneous equality of cochains and weight elements. -/
theorem projection_heq {p q i j r s : ℤ} (ep : p = q) (ei : i = j)
    (hr : i + p = r) (hs : j + q = s) (a : SimplexCategory)
    {x : ((total K).obj X).X p} {y : ((total K).obj X).X q} (hx : HEq x y)
    {u : (K.X i).obj a} {v : (K.X j).obj a} (hu : HEq u v) :
    HEq (projection K X p i r hr a x u) (projection K X q j s hs a y v) := by
  subst q j r s
  rw [eq_of_heq hx, eq_of_heq hu]

/-- A homogeneous equality of evaluations can be checked in a more convenient
output degree. -/
theorem projection_eq_of_eq {p i r s : ℤ} (hr : i + p = r) (hs : i + p = s)
    (a : SimplexCategory) {x y : ((total K).obj X).X p} (u : (K.X i).obj a)
    (h : projection K X p i r hr a x u = projection K X p i r hr a y u) :
    projection K X p i s hs a x u = projection K X p i s hs a y u := by
  subst r s
  exact h

/-- Equality of total cochains can be checked one weight degree and simplex at a time. -/
theorem total_ext {p : ℤ} {x y : ((total K).obj X).X p}
    (h : ∀ (a : SimplexCategory) (i : ℤ) (u : (K.X i).obj a),
      projection K X p i (i + p) rfl a x u = projection K X p i (i + p) rfl a y u) :
    x = y := by
  refine Cochain.ext x y fun i r hr => ?_
  subst r
  exact NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext (h a i)))

theorem total_hext {p q : ℤ} (e : p = q) {x : ((total K).obj X).X p}
    {y : ((total K).obj X).X q}
    (h : ∀ (a : SimplexCategory) (i : ℤ) (u : (K.X i).obj a),
      HEq (projection K X p i (i + p) rfl a x u) (projection K X q i (i + q) rfl a y u)) :
    HEq x y := by
  subst q
  exact heq_of_eq (total_ext fun a i u => eq_of_heq (h a i u))

variable {P : Pairing K L M}

/-- Test equality on products of homogeneous elements of the two weights. -/
theorem Pairing.Universal.total_ext (U : P.Universal) {p : ℤ} {x y : ((total M).obj Z).X p}
    (h : ∀ (a : SimplexCategory) (i j : ℤ) (u : (K.X i).obj a) (v : (L.X j).obj a),
      projection M Z p (i + j) (i + j + p) rfl a x (P.mul a i j u v) =
      projection M Z p (i + j) (i + j + p) rfl a y (P.mul a i j u v)) :
    x = y := by
  apply Weighted.total_ext
  intro a n w
  refine ConcreteCategory.congr_hom (U.hom_ext ?_) w
  intro i j e u v
  subst n
  rw [Pairing.mulAt_rfl]
  exact h a i j u v

/-- The corresponding test for laws such as associativity with rebracketed degrees. -/
theorem Pairing.Universal.total_hext (U : P.Universal) {p q : ℤ} (e : p = q)
    {x : ((total M).obj Z).X p} {y : ((total M).obj Z).X q}
    (h : ∀ (a : SimplexCategory) (i j : ℤ) (u : (K.X i).obj a) (v : (L.X j).obj a),
      HEq (projection M Z p (i + j) (i + j + p) rfl a x (P.mul a i j u v))
        (projection M Z q (i + j) (i + j + q) rfl a y (P.mul a i j u v))) : HEq x y := by
  subst q
  exact heq_of_eq (U.total_ext fun a i j u v => eq_of_heq (h a i j u v))

/-- Test the associativity law after renaming to the right-associated target.
The two universal properties suffice to test on triples of homogeneous elements. -/
theorem Pairing.Universal.total_hext_three
    {N O : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
    {Q : Pairing N M O} (V : Q.Universal) (U : P.Universal)
    {p q : ℤ} (e : p = q) {x : ((total O).obj Z).X p} {y : ((total O).obj Z).X q}
    (h : ∀ (a : SimplexCategory) (k i j : ℤ) (w : (N.X k).obj a)
        (u : (K.X i).obj a) (v : (L.X j).obj a),
      HEq (projection O Z p (k + (i + j)) (k + (i + j) + p) rfl a x
        (Q.mul a k (i + j) w (P.mul a i j u v)))
        (projection O Z q (k + (i + j)) (k + (i + j) + q) rfl a y
          (Q.mul a k (i + j) w (P.mul a i j u v)))) : HEq x y := by
  subst q
  apply heq_of_eq
  apply V.total_ext
  intro a k n w z
  let f : (M.X n).obj a ⟶ (O.X (k + n)).obj a := ModuleCat.ofHom (Q.mul a k n w)
  refine ConcreteCategory.congr_hom (U.hom_ext
    (g := f ≫ projection O Z p (k + n) (k + n + p) rfl a x)
    (g' := f ≫ projection O Z p (k + n) (k + n + p) rfl a y) ?_) z
  intro i j en u v
  subst n
  rw [Pairing.mulAt_rfl]
  exact eq_of_heq (h a k i j w u v)

end Evaluation

variable {P : Pairing K L M} (U : P.Universal)
variable (C : Pairing ((transpose R).obj X) ((transpose R).obj Y) ((transpose R).obj Z))

section Construction

variable (p q : ℤ) (x : ((total K).obj X).X p) (y : ((total L).obj Y).X q)

/-- The family to be extended on each diagonal of the two weights. -/
private def onPairs (a : SimplexCategory) (n t : ℤ) (ht : n + (p + q) = t)
    (i j : ℤ) (e : i + j = n) :
    (K.X i).obj a →ₗ[R] (L.X j).obj a →ₗ[R] (((transpose R).obj Z).X t).obj a :=
  (q * i).negOnePow • (C.mulAt a (i + p) (j + q) t (by omega)).compl₁₂
    (projection K X p i (i + p) rfl a x).hom (projection L Y q j (j + q) rfl a y).hom

private theorem onPairs_apply (a : SimplexCategory) (n t : ℤ) (ht : n + (p + q) = t)
    (i j : ℤ) (e : i + j = n) (u : (K.X i).obj a) (v : (L.X j).obj a) :
    onPairs C p q x y a n t ht i j e u v =
      (q * i).negOnePow • C.mulAt a (i + p) (j + q) t (by omega)
        (projection K X p i (i + p) rfl a x u) (projection L Y q j (j + q) rfl a y v) := by
  rfl

private theorem onPairs_natural {a b : SimplexCategory} (f : a ⟶ b) (n t : ℤ)
    (ht : n + (p + q) = t) (i j : ℤ) (e : i + j = n)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    onPairs C p q x y b n t ht i j e ((K.X i).map f u) ((L.X j).map f v) =
      (Z.map f).f t (onPairs C p q x y a n t ht i j e u v) := by
  rw [onPairs_apply, onPairs_apply, projection_naturality, projection_naturality,
    Units.smul_def, Units.smul_def]
  erw [map_zsmul, ← C.natural_mulAt]
  rfl

private def mulCochain : ((total M).obj Z).X (p + q) :=
  Cochain.mk (F := M) (G := (transpose R).obj Z) (n := p + q) fun n t ht =>
    { app := fun a => U.lift a n ((((transpose R).obj Z).X t).obj a) (onPairs C p q x y a n t ht)
      naturality := by
        intro a b f
        apply U.hom_ext
        intro i j e u v
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply, P.natural_mulAt,
          U.lift_mulAt, U.lift_mulAt]
        exact onPairs_natural C p q x y f n t ht i j e u v }

private theorem projection_mulCochain (a : SimplexCategory) (i j n t : ℤ)
    (e : i + j = n) (ht : n + (p + q) = t) (u : (K.X i).obj a) (v : (L.X j).obj a) :
    projection M Z (p + q) n t ht a (mulCochain U C p q x y) (P.mulAt a i j n e u v) =
      (q * i).negOnePow • C.mulAt a (i + p) (j + q) t (by omega)
        (projection K X p i (i + p) rfl a x u) (projection L Y q j (j + q) rfl a y v) :=
  (U.lift_mulAt a n ((((transpose R).obj Z).X t).obj a) (onPairs C p q x y a n t ht) i j e u v).trans
    (onPairs_apply C p q x y a n t ht i j e u v)

private theorem projection_mulCochain_mul (a : SimplexCategory) (i j : ℤ)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    projection M Z (p + q) (i + j) (i + j + (p + q)) rfl a
        (mulCochain U C p q x y) (P.mul a i j u v) =
      (q * i).negOnePow • C.mulAt a (i + p) (j + q) (i + j + (p + q)) (by omega)
        (projection K X p i (i + p) rfl a x u) (projection L Y q j (j + q) rfl a y v) := by
  simpa only [Pairing.mulAt_rfl] using
    projection_mulCochain U C p q x y a i j _ _ rfl rfl u v

end Construction

/-- Paper: Theorem 7.2.1, p. 14. The external product on the weighted
total complexes. The target weight represents bilinear maps degreewise. -/
def totalMul (p q : ℤ) :
    ((total K).obj X).X p →ₗ[R] ((total L).obj Y).X q →ₗ[R] ((total M).obj Z).X (p + q) :=
  LinearMap.mk₂ R (mulCochain U C p q)
    (fun x x' y => by
      apply U.total_ext
      intro a i j u v
      rw [projection_add_apply, projection_mulCochain_mul, projection_mulCochain_mul,
        projection_mulCochain_mul, projection_add_apply]
      erw [map_add, LinearMap.add_apply, smul_add]
      rfl)
    (fun c x y => by
      apply U.total_ext
      intro a i j u v
      rw [projection_smul_apply, projection_mulCochain_mul, projection_mulCochain_mul,
        projection_smul_apply]
      erw [map_smul, LinearMap.smul_apply, Units.smul_def, smul_comm]
      rfl)
    (fun x y y' => by
      apply U.total_ext
      intro a i j u v
      rw [projection_add_apply, projection_mulCochain_mul, projection_mulCochain_mul,
        projection_mulCochain_mul, projection_add_apply]
      erw [map_add, smul_add]
      rfl)
    (fun c x y => by
      apply U.total_ext
      intro a i j u v
      rw [projection_smul_apply, projection_mulCochain_mul, projection_mulCochain_mul,
        projection_smul_apply]
      erw [map_smul, Units.smul_def, smul_comm]
      rfl)

section ProductEvaluation

variable (p q : ℤ) (x : ((total K).obj X).X p) (y : ((total L).obj Y).X q)

/-- Evaluation allowing all four component degrees to be specified independently.
This form also applies to products of differentials. -/
theorem projection_totalMul_at (a : SimplexCategory) (i j n r s t : ℤ)
    (e : i + j = n) (hr : i + p = r) (hs : j + q = s) (ht : n + (p + q) = t)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    projection M Z (p + q) n t ht a (totalMul U C p q x y) (P.mulAt a i j n e u v) =
      (q * i).negOnePow • C.mulAt a r s t (by omega)
        (projection K X p i r hr a x u) (projection L Y q j s hs a y v) := by
  subst r s
  exact projection_mulCochain U C p q x y a i j n t e ht u v

/-- Paper: Theorem 7.2.1, p. 14. On paired weight elements, the
total product is the coefficient pairing with sign `(-1)^(q*i)`. -/
theorem projection_totalMul (a : SimplexCategory) (i j : ℤ)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    projection M Z (p + q) (i + j) (i + p + (j + q)) (by omega) a
        (totalMul U C p q x y) (P.mul a i j u v) =
      (q * i).negOnePow • C.mul a (i + p) (j + q)
        (projection K X p i (i + p) rfl a x u) (projection L Y q j (j + q) rfl a y v) := by
  simpa only [Pairing.mulAt_rfl] using
    projection_totalMul_at U C p q x y a i j _ _ _ (i + p + (j + q)) rfl rfl rfl (by omega) u v

/-- Choose the intermediate degrees to evaluate inner products directly, even
when the outer result has a different bracketing. -/
theorem projection_totalMul_heq (a : SimplexCategory) (i j r s t : ℤ)
    (hr : i + p = r) (hs : j + q = s) (ht : i + j + (p + q) = t)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    HEq (projection M Z (p + q) (i + j) t ht a (totalMul U C p q x y) (P.mul a i j u v))
      ((q * i).negOnePow • C.mul a r s
        (projection K X p i r hr a x u) (projection L Y q j s hs a y v)) := by
  subst r s
  have et : i + p + (j + q) = t := by omega
  subst et
  exact heq_of_eq (projection_totalMul U C p q x y a i j u v)

end ProductEvaluation

section Leibniz

/-- Group the four contributions from the coefficient and weight differentials
by cochain. The two appearances of degree `q` in the third term cancel. -/
private theorem leibniz_signs {A : Type*} [AddCommGroup A] (p q i : ℤ) (a b c d : A) :
    (q * i).negOnePow • (a + (i + p).negOnePow • b) +
      (p + q + 1).negOnePow •
        ((q * (i + 1)).negOnePow • c + i.negOnePow • (q * i).negOnePow • d) =
    (q * i).negOnePow • (a + (p + 1).negOnePow • c) +
      p.negOnePow • ((q + 1) * i).negOnePow • (b + (q + 1).negOnePow • d) := by
  simp only [smul_add, smul_smul, ← Int.negOnePow_add, mul_add, add_mul, one_mul, mul_one]
  rw [show p + q + 1 + (q * i + q) = q * i + (p + 1) + 2 * q by omega,
    Int.negOnePow_add _ (2 * q), Int.negOnePow_two_mul, mul_one,
    show q * i + (i + p) = p + (q * i + i) by omega,
    show p + q + 1 + (i + q * i) = p + (q * i + i + (q + 1)) by omega]
  exact add_add_add_comm _ _ _ _

private theorem map_sign {A B : ModuleCat.{0} R} (f : A ⟶ B) (n : ℤ) (x : A) :
    f (n.negOnePow • x) = n.negOnePow • f x :=
  map_zsmul f.hom (n.negOnePow : ℤ) x

variable (p q : ℤ) (x : ((total K).obj X).X p) (y : ((total L).obj Y).X q)

/-- Leibniz rule in the sign convention of `projection_d`. -/
theorem d_totalMul :
    ((total M).obj Z).d (p + q) (p + q + 1) (totalMul U C p q x y) =
      (((total M).obj Z).XIsoOfEq (show p + 1 + q = p + q + 1 by omega)).hom
        (totalMul U C (p + 1) q (((total K).obj X).d p (p + 1) x) y) +
      p.negOnePow • (((total M).obj Z).XIsoOfEq (show p + (q + 1) = p + q + 1 by omega)).hom
        (totalMul U C p (q + 1) x (((total L).obj Y).d q (q + 1) y)) := by
  apply U.total_ext
  intro a i j u v
  refine projection_eq_of_eq (r := i + j + (p + q) + 1) (by omega) rfl a _ ?_
  rw [← P.mulAt_rfl a i j, projection_d_apply (p + q) _ (i + j) _ rfl, P.d_mulAt,
    map_add, map_sign, projection_add_apply, projection_negOnePow_smul_apply,
    projection_XIsoOfEq, projection_XIsoOfEq]
  rw [projection_totalMul_at U C p q x y a i j _ _ _ _ rfl rfl rfl,
    projection_totalMul_at U C p q x y a (i + 1) j _ (i + p + 1) (j + q) _ (by omega)
      (by omega) rfl,
    projection_totalMul_at U C p q x y a i (j + 1) _ (i + p) (j + q + 1) _ (by omega)
      rfl (by omega),
    projection_totalMul_at U C (p + 1) q _ y a i j _ (i + p + 1) (j + q) _ rfl
      (by omega) rfl,
    projection_totalMul_at U C p (q + 1) x _ a i j _ (i + p) (j + q + 1) _ rfl
      rfl (by omega)]
  rw [projection_d_apply p x i _ rfl, projection_d_apply q y j _ rfl]
  erw [map_sign, C.d_mulAt, map_add, LinearMap.add_apply, map_add]
  erw [Units.smul_def (p + 1).negOnePow, map_zsmul, LinearMap.smul_apply,
    Units.smul_def (q + 1).negOnePow, map_zsmul]
  exact leibniz_signs (A := (Z.obj a).X (i + j + (p + q) + 1)) p q i _ _ _ _

/-- Paper: Theorem 7.2.1, p. 14. The weighted external multiplication
satisfies the Leibniz rule in the form used by `ExternalProduct.Laws`. -/
theorem totalMul_leibniz :
    ((total M).obj Z).d (p + q) (p + q + 1) (totalMul U C p q x y) =
      (((total M).obj Z).XIsoOfEq (show p + 1 + q = p + q + 1 by omega)).hom
        (totalMul U C (p + 1) q (((total K).obj X).d p (p + 1) x) y) +
      (if Even p then (1 : ℤ) else -1) •
        (((total M).obj Z).XIsoOfEq (show p + (q + 1) = p + q + 1 by omega)).hom
          (totalMul U C p (q + 1) x (((total L).obj Y).d q (q + 1) y)) := by
  rw [d_totalMul, negOnePow_smul_eq]

end Leibniz

end Masullo.ADII.Higher.Weighted
end
end
