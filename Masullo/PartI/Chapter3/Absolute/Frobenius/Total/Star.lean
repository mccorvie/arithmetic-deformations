module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Jackson
public import Masullo.PartI.Chapter3.Absolute.Frobenius.CechFrobenius

/-! Proposition I.3.5.2.2, p. 101. Frobenius in the distinguished
block of (I.1.7.1.3), with the exterior weight of Complete I.3.5.2.2. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine PrimeAction ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)

local notation "W(" b ")" => (Fin b ↪o Fin l)

open MvPolynomial

/-- The last block of a simplex with `a + 1` old blocks. -/
@[expose] public def star (a : ℕ) (l : ℕ) : Fin l ↪ Fin ((a+2)*l) where
  toFun i := finProdFinEquiv (Fin.last (a+1), i)
  inj' _ _ he := congrArg Prod.snd (finProdFinEquiv.injective he)

/-- Relabel all blocks, allowing folds, on the joint completions. -/
@[expose] public def blocksMap {a c : ℕ} (f : Fin (a+1) → Fin (c+1)) :
    PC(U.blocks a,p) →ₐ[Sh] PC(U.blocks c,p) :=
  primeCompletionMap p (toricMap (U.blocks a) (U.blocks c)
    ((U.blocks a).exists_rename (U.blocks c) (blockIndex f) (U.blockIndex_eval f)).choose)

/-- The unweighted action commutes with every map of the old labels. -/
public theorem blocksMap_phi {a c : ℕ} (f : Fin (a+1) → Fin (c+1)) (x : PC(U.blocks a,p)) :
    blocksMap p U f (toricOperation (U.blocks a) p x) =
      toricOperation (U.blocks c) p (blocksMap p U f x) :=
  (toricOperation_map _ _ _ _ x).symm

local notation "D(" a ")" => PC(U.blocks (a+1),p)

/-- Paper: Proposition I.3.5.2.2, p. 101. On the starred wedge J multiply the
Frobenius of the coefficient by the product of the Jackson factors in J. -/
@[expose] public def weighted (a : ℕ) {b : ℕ} (J : W(b)) :
    D(a) →ₛₗ[qPow (p : ℕ)] D(a) where
  toFun x := toricWeight (U.blocks (a+1)) p (star a l) J * toricOperation (U.blocks (a+1)) p x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' s x := by
    obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
    rw [Algebra.smul_def, map_mul, toricOperation_base _ p _ hu, mul_left_comm]
    exact (Algebra.smul_def _ _).symm

private theorem weighted_apply (a : ℕ) {b : ℕ} (J : W(b)) (x : D(a)) :
    weighted p U a J x =
      toricWeight (U.blocks (a+1)) p (star a l) J * toricOperation (U.blocks (a+1)) p x := rfl

private theorem weight_natural {k e b : ℕ} (V : ToricPresentation k R)
    (v : Fin l ↪ Fin k) (Z : ToricPresentation e R) (w : Fin l ↪ Fin e)
    (g : PresentationMap V.toAmbient V.J Z.toAmbient Z.J)
    (hg : ∀ i, g.toRingHom (X (v i)) = X (w i))
    (J : W(b)) (x : PC(V,p)) :
    primeCompletionMap p (toricMap V Z g) (toricWeight V p v J * toricOperation V p x) =
      toricWeight Z p w J * toricOperation Z p (primeCompletionMap p (toricMap V Z g) x) := by
  have he := toricFormAction_map V p v Z w g hg (fun _ => x) J
  rw [toricFormAction_apply, toricFormAction_apply] at he
  exact he

/-- In exterior degree zero the multiplier is one. -/
public theorem weighted_zero (a : ℕ) (J : W(0)) (x : D(a)) :
    weighted p U a J x = toricOperation (U.blocks (a+1)) p x := by
  exact (toricFormAction_apply (U.blocks (a+1)) p (star a l) (fun _ => x) J).symm.trans
    (toricFormAction_zero _ _ _ _ _)

/-- Paper: Equation I.3.5.2.3, p. 101. Differentiating in the omitted
direction recovers precisely the missing factor. -/
public theorem weighted_omit (a : ℕ) {b : ℕ} (J : W(b+1)) (j : Fin (b+1)) (x : D(a)) :
    toricDerivative (U.blocks (a+1)) p (star a l (J j))
      (weighted p U a (j.succAboveOrderEmb.trans J) x) =
    weighted p U a J (toricDerivative (U.blocks (a+1)) p (star a l (J j)) x) :=
  toricDerivative_omit (U.blocks (a+1)) p (star a l) J j x

/-- Paper: Equation (I.1.7.1.3), p. 47. All cofaces and codegeneracies in
the old variables preserve the weighted action on the last block. -/
public theorem weighted_map {a c : ℕ} (f : Fin (a+1) → Fin (c+1)) {b : ℕ}
    (J : W(b)) (x : D(a)) :
    blocksMap p U (keepStar f) (weighted p U a J x) =
      weighted p U c J (blocksMap p U (keepStar f) x) := by
  let V := U.blocks (a+1)
  let Z := U.blocks (c+1)
  let g := V.exists_rename Z (blockIndex (keepStar f)) (U.blockIndex_eval (keepStar f))
  have hg (i : Fin l) : g.choose.toRingHom (X (star a l i)) = X (star c l i) := by
    rw [g.choose_spec, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
    congr 1
    change blockIndex (keepStar f) (finProdFinEquiv (Fin.last (a+1), i)) =
      finProdFinEquiv (Fin.last (c+1), i)
    simp only [blockIndex, Equiv.symm_apply_apply, keepStar, Fin.lastCases_last]
  rw [weighted_apply, weighted_apply]
  exact weight_natural p V (star a l) Z (star c l) g.choose hg J x

/-- The old inclusion is equivariant in the empty wedge. -/
public theorem weighted_old (a : ℕ) (J : W(0)) (x : PC(U.blocks a,p)) :
    weighted p U a J (blocksMap p U Fin.castSucc x) =
      blocksMap p U Fin.castSucc (toricOperation (U.blocks a) p x) :=
  (weighted_zero p U a J _).trans (blocksMap_phi p U Fin.castSucc x).symm

/-- The section of the distinguished block preserves the full exterior
weight, in every degree. -/
public theorem weighted_star {b : ℕ} (J : W(b)) (x : PC(U,p)) :
    let g := (U.exists_rename (U.blocks (0+1)) (fun i => finProdFinEquiv (1, i)) U.starIndex_eval).choose
    let f := primeCompletionMap p (toricMap U (U.blocks (0+1)) g)
    f (toricWeight U p (Function.Embedding.refl _) J * toricOperation U p x) =
      weighted p U 0 J (f x) := by
  intro g f
  have hg (i : Fin l) : g.toRingHom (X i) = X (star 0 l i) := by
    have he := (U.exists_rename (U.blocks (0+1)) (fun i => finProdFinEquiv (1, i))
      U.starIndex_eval).choose_spec
    dsimp only [g]
    rw [he, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
    rfl
  have e := weight_natural p U (Function.Embedding.refl (Fin l)) (U.blocks (0+1))
    (star 0 l) g hg J x
  exact e.trans (weighted_apply p U 0 J (f x)).symm

end Masullo.ADII.Scholze.FrobeniusTotal
