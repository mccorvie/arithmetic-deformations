module

public import Masullo.ArithmeticDeformations.II.Sec7e_ConstantAlgebra

/-! ADII v1, Theorem 7.2.1, pp. 14–15. Products on the totalization
of cosimplicial algebras from products on the simplex weights. -/

noncomputable section
public section
namespace Masullo.ADII.Higher.Weighted.WeightDiagram

open CategoryTheory

local notation "Δ" => SimplexCategory
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "coeff" => SimplexWeights.coefficients

variable {R : CommRingCat.{0}} (D : WeightDiagram R)

/-- At each disjoint union the weights represent the graded tensor product. -/
structure Products where
  pair (I J : FintypeCat.{0}) : Pairing (D.K I) (D.K J) (D.K sumI(I,J))
  rep (I J : FintypeCat.{0}) : (pair I J).Universal

namespace Products

variable {D} (W : D.Products)

/-- External multiplication from the weights and the given algebra multiplication. -/
@[expose] def mul (X : Δ ⥤ ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ) :
    ((D.toSimplexWeights.level I).obj X).X p →ₗ[R] ((D.toSimplexWeights.level J).obj X).X q →ₗ[R]
      ((D.toSimplexWeights.level sumI(I,J)).obj X).X (p + q) :=
  totalMul (X := X ⋙ coeff I) (Y := X ⋙ coeff J) (Z := X ⋙ coeff sumI(I,J))
    (W.rep I J) (coefficientPairing X I J) p q

theorem map_mul {X Y : Δ ⥤ ChainAlgebra R} (f : X ⟶ Y) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (y : ((D.toSimplexWeights.level J).obj X).X q) :
    ((D.toSimplexWeights.level sumI(I,J)).map f).f (p + q) (W.mul X I J p q x y) =
      W.mul Y I J p q (((D.toSimplexWeights.level I).map f).f p x)
        (((D.toSimplexWeights.level J).map f).f q y) := by
  apply (W.rep I J).total_ext (Z := Y ⋙ coeff sumI(I,J))
  intro a i j u v
  refine projection_eq_of_eq (r := i + p + (j + q)) (by omega) rfl a _ ?_
  change projection _ _ _ _ _ _ a (((total _).map (Functor.whiskerRight f (coeff sumI(I,J)))).f _
    (totalMul (W.rep I J) (coefficientPairing X I J) p q x y)) _ = projection _ _ _ _ _ _ a
    (totalMul (W.rep I J) (coefficientPairing Y I J) p q
      (((total _).map (Functor.whiskerRight f (coeff I))).f _ x)
      (((total _).map (Functor.whiskerRight f (coeff J))).f _ y)) _
  rw [projection_total_map, ModuleCat.comp_apply]
  erw [projection_totalMul (X := X ⋙ coeff I) (Y := X ⋙ coeff J) (Z := X ⋙ coeff sumI(I,J))
    (W.rep I J) (coefficientPairing X I J) p q x y a i j u v, projection_totalMul]
  erw [projection_total_map (D.K I) (Functor.whiskerRight f (coeff I)) p x,
    projection_total_map (D.K J) (Functor.whiskerRight f (coeff J)) q y, ModuleCat.comp_apply,
    ModuleCat.comp_apply, Units.smul_def, map_zsmul]
  exact congrArg (fun w => ((q * i).negOnePow : ℤ) • w)
    ((f.app a).mul I J _ _ _ _)

theorem mul_leibniz (X : Δ ⥤ ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (y : ((D.toSimplexWeights.level J).obj X).X q) :
    let T := D.toSimplexWeights.diagram X
    (T.level sumI(I,J)).d (p+q) (p+q+1) (W.mul X I J p q x y) =
      ((T.level sumI(I,J)).XIsoOfEq (show p+1+q = p+q+1 by omega)).hom
        (W.mul X I J (p+1) q ((T.level I).d p (p+1) x) y) +
      (if Even p then (1:ℤ) else -1) •
        ((T.level sumI(I,J)).XIsoOfEq (show p+(q+1) = p+q+1 by omega)).hom
          (W.mul X I J p (q+1) x ((T.level J).d q (q+1) y)) :=
  totalMul_leibniz (X := X ⋙ coeff I) (Y := X ⋙ coeff J) (Z := X ⋙ coeff sumI(I,J))
    (W.rep I J) (coefficientPairing X I J) p q x y


/-- Multiplicativity of the weight augmentation need only be tested on
pairs in degree zero when the weights have no positive degrees. -/
def Augmented : Prop :=
  ∀ (I J : FintypeCat.{0}) (a : Δ) (u : ((D.K I).X 0).obj a) (v : ((D.K J).X 0).obj a),
    (show R from ((D.ε sumI(I,J)).f 0).app a ((W.pair I J).mul a 0 0 u v)) =
      (show R from ((D.ε I).f 0).app a u) * (show R from ((D.ε J).f 0).app a v)

/-- The defining identity for use with an explicit family of pairings. -/
theorem augmented_iff : W.Augmented ↔
  ∀ (I J : FintypeCat.{0}) (a : Δ) (u : ((D.K I).X 0).obj a) (v : ((D.K J).X 0).obj a),
    (show R from ((D.ε sumI(I,J)).f 0).app a ((W.pair I J).mul a 0 0 u v)) =
      (show R from ((D.ε I).f 0).app a u) * (show R from ((D.ε J).f 0).app a v) := Iff.rfl

private theorem weight_pos (D : WeightDiagram R)
    (hK : ∀ I, (D.K I).IsStrictlyLE 0) (I : FintypeCat.{0})
    (a : Δ) (i : ℤ) (hi : 0 < i) (u : ((D.K I).X i).obj a) : u = 0 := by
  have := hK I
  have h := (D.K I).isZero_of_isStrictlyLE 0 i hi
  have e : 𝟙 ((D.K I).X i) = 0 := h.eq_of_src _ _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e a)) u

private theorem constant_ne (A : ChainAlgebra R) (I : FintypeCat.{0})
    (p i t : ℤ) (ht : i + p = t) (hi : i ≠ 0) (x : (A.level I).X p)
    (a : Δ) (u : ((D.K I).X i).obj a) :
    projection (D.K I) ((Functor.const Δ).obj A ⋙ coeff I) p i t ht a
      ((D.constantLevel A I).f p x) u = 0 := by
  have e := constComparison_app_f_ne (D.ε I) (A.level I) p x i t ht hi
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e a)) u

theorem constant_mul (hK : ∀ I, (D.K I).IsStrictlyLE 0) (ha : W.Augmented)
    (A : ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : (A.level I).X p) (y : (A.level J).X q) :
    (D.constantLevel A sumI(I,J)).f _ (A.mul I J p q x y) =
      W.mul ((Functor.const Δ).obj A) I J p q
        ((D.constantLevel A I).f p x) ((D.constantLevel A J).f q y) := by
  let X := (Functor.const Δ).obj A
  apply (W.rep I J).total_ext (Z := X ⋙ coeff sumI(I,J))
  intro a i j u v
  by_cases hi : 0 < i
  · rw [weight_pos D hK I a i hi u, map_zero, LinearMap.zero_apply, map_zero, map_zero]
  by_cases hj : 0 < j
  · rw [weight_pos D hK J a j hj v, map_zero, map_zero, map_zero]
  by_cases h : i + j = 0
  · have ei : i = 0 := by omega
    have ej : j = 0 := by omega
    subst i j
    refine projection_eq_of_eq (r := p + q) (by omega) rfl a _ ?_
    have e := projection_totalMul_at (X := X ⋙ coeff I) (Y := X ⋙ coeff J)
      (Z := X ⋙ coeff sumI(I,J)) (W.rep I J) (coefficientPairing X I J)
      p q ((D.constantLevel A I).f p x) ((D.constantLevel A J).f q y)
      a 0 0 (0 + 0) p q (p + q) rfl (zero_add _) (zero_add _) (by omega) u v
    rw [Pairing.mulAt_rfl, Pairing.mulAt_rfl, mul_zero, Int.negOnePow_zero, one_smul] at e
    refine Eq.trans ?_ e.symm
    have e₀ := constComparison_app_f_zero (D.ε sumI(I,J)) (A.level sumI(I,J)) (p + q)
      (A.mul I J p q x y) a ((W.pair I J).mul a 0 0 u v)
    refine Eq.trans e₀ ?_
    change _ = A.mul I J p q _ _
    erw [constComparison_app_f_zero (D.ε I) (A.level I) p x a u,
      constComparison_app_f_zero (D.ε J) (A.level J) q y a v]
    have he := ha I J a u v
    dsimp only at he ⊢
    erw [he, map_smul, map_smul, LinearMap.smul_apply, mul_smul]
    exact smul_comm _ _ _
  refine projection_eq_of_eq (r := i + p + (j + q)) (by omega) rfl a _ ?_
  rw [constant_ne A sumI(I,J) _ _ _ _ h]
  unfold mul
  erw [projection_totalMul]
  by_cases hi' : i = 0
  · erw [constant_ne A J _ _ _ _ (by omega : j ≠ 0), map_zero, smul_zero]
    rfl
  · erw [constant_ne A I _ _ _ _ hi', map_zero, LinearMap.zero_apply, smul_zero]
    rfl


/-- Pulling back a decomposable weight along a sum of injections amounts
to pulling its two factors back separately. -/
def Compatible : Prop :=
  ∀ {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) (a : Δ)
    (i j : ℤ) (w : ((D.K K).X i).obj a) (z : ((D.K L).X j).obj a),
    ((D.pull (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).f _).app a
      ((W.pair K L).mul a i j w z) =
    (W.pair I J).mul a i j (((D.pull u).f i).app a w) (((D.pull v).f j).app a z)

/-- The defining identity for use with an explicit family of pairings. -/
theorem compatible_iff : W.Compatible ↔
  ∀ {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) (a : Δ)
    (i j : ℤ) (w : ((D.K K).X i).obj a) (z : ((D.K L).X j).obj a),
    ((D.pull (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).f _).app a
      ((W.pair K L).mul a i j w z) =
    (W.pair I J).mul a i j (((D.pull u).f i).app a w) (((D.pull v).f j).app a z) := Iff.rfl

/-- Evaluation after renaming is the composite of the pullback on the
weight and the corresponding map of coefficients. -/
theorem projection_rename (D : WeightDiagram R) (X : Δ ⥤ ChainAlgebra R)
    {I J : FintypeCat.{0}} (u : I ↪ J) (a : Δ) (p i t : ℤ) (e : i + p = t)
    (x : ((D.toSimplexWeights.level I).obj X).X p) (w : ((D.K J).X i).obj a) :
    projection (D.K J) (X ⋙ coeff J) p i t e a
      (((D.toSimplexWeights.rename u).app X).f p x) w =
    ((X.obj a).rename u).f t
      (projection (D.K I) (X ⋙ coeff I) p i t e a x (((D.pull u).f i).app a w)) := by
  change projection (D.K J) (X ⋙ coeff J) p i t e a
    (((precomp (D.pull u)).app _).f p
      (((total (D.K I)).map (Functor.whiskerLeft X (SimplexWeights.changeIndex u))).f p x)) w = _
  erw [projection_precomp, ModuleCat.comp_apply, projection_total_map, ModuleCat.comp_apply]

/-- Naturality of the total product on pairs of injections. -/
theorem natural (hW : W.Compatible) (X : Δ ⥤ ChainAlgebra R)
    {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) (p q : ℤ)
    (x : ((D.toSimplexWeights.level I).obj X).X p)
    (y : ((D.toSimplexWeights.level J).obj X).X q) :
    ((D.toSimplexWeights.rename (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).app X).f _
      (W.mul X I J p q x y) =
    W.mul X K L p q (((D.toSimplexWeights.rename u).app X).f p x)
      (((D.toSimplexWeights.rename v).app X).f q y) := by
  apply (W.rep K L).total_ext (Z := X ⋙ coeff sumI(K,L))
  intro a i j w z
  refine projection_eq_of_eq (r := i + p + (j + q)) (by omega) rfl a _ ?_
  rw [projection_rename, hW]
  unfold mul
  erw [projection_totalMul, projection_totalMul, projection_rename, projection_rename]
  erw [Units.smul_def, map_zsmul]
  exact congrArg (fun t => ((q * i).negOnePow : ℤ) • t)
    ((X.obj a).laws.natural u v (i+p) (j+q) _ _)

end Products
end Masullo.ADII.Higher.Weighted.WeightDiagram
