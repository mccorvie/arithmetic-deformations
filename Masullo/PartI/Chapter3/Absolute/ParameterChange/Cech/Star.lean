module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Weights
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Last

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
The change of parameter in the distinguished variables of (I.1.7.1.3) is
compatible with every old simplex map and both coefficient inclusions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation SimplexCategory
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

section Rename

variable {k : ℕ} (V : ToricPresentation k R)

private theorem rename_X (f : Fin e → Fin k)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i)) (i : Fin e) :
    U.rename V f hf (U.polynomial (MvPolynomial.X i)) = V.polynomial (MvPolynomial.X (f i)) := by
  let g := U.exists_rename V f hf
  refine (localCompletedMap_polynomial U V g.choose (MvPolynomial.X i)).trans ?_
  exact congrArg V.polynomial ((RingHom.congr_fun g.choose_spec _).trans (MvPolynomial.rename_X f i))

private theorem rename_partial (f : Fin e → Fin k) (hi : Function.Injective f)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i))
    (i : Fin e) (x : U.coeff) :
    V.partialOp (f i) (U.rename V f hf x) = U.rename V f hf (U.partialOp i x) := by
  let g := U.exists_rename V f hf
  have hx (j) : g.choose.toRingHom (MvPolynomial.X j) = MvPolynomial.X (f j) :=
    (RingHom.congr_fun g.choose_spec _).trans (MvPolynomial.rename_X f j)
  have hind : ∀ j ≠ i, f i ∉ (g.choose.toRingHom (MvPolynomial.X j)).vars := by
    intro j hj hmem
    rw [hx, MvPolynomial.vars_X, Finset.mem_singleton] at hmem
    exact hj (hi hmem.symm)
  exact Presentation.jacksonCcD_natural U.toric V.toric g.choose i (f i) (hx i) hind x

end Rename

section Star

/-- The coordinate index in the last block of the a-th column. -/
@[expose] def starIndex (a : ℕ) (i : Fin e) : Fin ((a+2)*e) :=
  finProdFinEquiv (Fin.last (a+1), i)

theorem starIndex_injective (a : ℕ) : Function.Injective (starIndex (e := e) a) :=
  fun _ _ he => congrArg Prod.snd (finProdFinEquiv.injective he)

private theorem starShift_map {a c : SimplexCategory} (g : a ⟶ c) (i : Fin e)
    (x : (U.blocks (a.len+1)).coeff) :
    let f := U.blockMap (keepStar g.toOrderHom)
    shift (U.blocks (c.len+1)) (starIndex c.len i) (f x) =
      f (shift (U.blocks (a.len+1)) (starIndex a.len i) x) := by
  intro f
  have hx : f ((U.blocks (a.len+1)).polynomial (MvPolynomial.X (starIndex a.len i))) =
      (U.blocks (c.len+1)).polynomial (MvPolynomial.X (starIndex c.len i)) := by
    simp only [f, starIndex, U.blockMap_X, keepStar, Fin.lastCases_last]
  have hd : (U.blocks (c.len+1)).partialOp (starIndex c.len i) (f x) =
      f ((U.blocks (a.len+1)).partialOp (starIndex a.len i) x) := U.starPartial_map g i x
  rw [shift_apply, shift_apply, map_add, map_smul, map_mul, hx, hd]

private theorem includeStar_shift (i : Fin e) (x : U.coeff) :
    shift (U.blocks 1) (starIndex 0 i) (U.includeStar x) = U.includeStar (shift U i x) := by
  have hx : U.includeStar (U.polynomial (MvPolynomial.X i)) =
      (U.blocks 1).polynomial (MvPolynomial.X (starIndex 0 i)) :=
    rename_X U (U.blocks 1) _ U.starIndex_eval i
  have hd : (U.blocks 1).partialOp (starIndex 0 i) (U.includeStar x) =
      U.includeStar (U.partialOp i x) :=
    rename_partial U (U.blocks 1) (starIndex 0) (starIndex_injective 0) U.starIndex_eval i x
  rw [shift_apply, shift_apply, map_add, map_smul, map_mul, hx, hd]

variable (b : ℤ)

/-- An integer which is a unit on the presentation remains a unit on
every starred block via the inclusion of the distinguished factor. -/
theorem starUnit (hu : IsUnit (b : U.coeff)) (a : ℕ) :
    IsUnit (b : (U.blocks (a+1)).coeff) := by
  let f := U.rename (U.blocks (a+1)) (starIndex a) (fun i => by
    simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, starIndex, Equiv.symm_apply_apply])
  have he := hu.map f
  rwa [map_intCast] at he

theorem blockMap_natural {a c : ℕ} (f : Fin (a+1) → Fin (c+1))
    (u : IntegralOp (U.blocks a) (qPow b)) (v : IntegralOp (U.blocks c) (qPow b))
    (x : (U.blocks a).coeff) :
    v.s (U.blockMap f x) = U.blockMap f (u.s x) :=
  QPowerCech.rename (U.blocks a) b (U.blocks c) (blockIndex f) (U.blockIndex_eval f) u v x

variable (A : SmoothZ) (φ : red(R) ≃+* A.obj)

/-- Paper: Proposition I.3.5.2.2, p. 101. Act on one coefficient in column a,
applying inverse factors only in the starred variables belonging to J. -/
def starSymbol (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) : (U.blocks (a+1)).coeff →+ (U.blocks (a+1)).coeff :=
  (weight (U.blocks (a+1)) b (starUnit U b hu a) (starIndex a) J).toAddMonoidHom.comp
    (toric (U.blocks (a+1)) A φ b h₀ hb).s.toRingHom.toAddMonoidHom

theorem star_apply (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) (x : (U.blocks (a+1)).coeff) :
    starSymbol U b A φ h₀ hb hu a J x = weight (U.blocks (a+1)) b (starUnit U b hu a)
      (starIndex a) J ((toric (U.blocks (a+1)) A φ b h₀ hb).s x) := by rfl

private theorem weight_alg {k l n : ℕ} (V : ToricPresentation k R)
    (hU : IsUnit (b : U.coeff)) (hV : IsUnit (b : V.coeff)) (f : U.coeff →ₐ[S] V.coeff)
    (r : Fin l → Fin e) (r' : Fin l → Fin k)
    (hf : ∀ i x, shift V (r' i) (f x) = f (shift U (r i) x)) (J : Fin n ↪o Fin l)
    (x : U.coeff) :
    weight V b hV r' J (f x) = f (weight U b hU r J x) :=
  weight_map U V b hU hV f.toLinearMap r r' hf J x

private theorem starWeight_map (hu : IsUnit (b : U.coeff))
    {a c : SimplexCategory} (g : a ⟶ c) {n : ℕ} (J : Fin n ↪o Fin e) (x : (U.blocks (a.len+1)).coeff) :
    let f := U.blockMap (keepStar g.toOrderHom)
    weight (U.blocks (c.len+1)) b (starUnit U b hu c.len) (starIndex c.len) J (f x) =
      f (weight (U.blocks (a.len+1)) b (starUnit U b hu a.len) (starIndex a.len) J x) := by
  intro f
  exact weight_alg (U.blocks (a.len+1)) b (U.blocks (c.len+1))
    (starUnit U b hu a.len) (starUnit U b hu c.len) f (starIndex a.len) (starIndex c.len)
    (starShift_map U g) J x

/-- Paper: Proposition I.3.5.2.2, p. 101. Every old coface and codegeneracy
intertwines the corrected operator on each symbol. -/
theorem star_map (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    {a c : SimplexCategory} (g : a ⟶ c) {n : ℕ} (J : Fin n ↪o Fin e) (x : U.starred.obj a) :
    starSymbol U b A φ h₀ hb hu c.len J (U.starred.map g x) =
      U.starred.map g (starSymbol U b A φ h₀ hb hu a.len J x) := by
  let t (m : ℕ) := toric (U.blocks (m+1)) A φ b h₀ hb
  have he := blockMap_natural U b (keepStar g.toOrderHom) (t a.len) (t c.len) x
  refine (congrArg (weight (U.blocks (c.len+1)) b (starUnit U b hu c.len) (starIndex c.len) J)
    he).trans ?_
  exact starWeight_map U b hu g J ((t a.len).s x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The coefficient square on η for
every exterior symbol, using the actual inclusion of the starred block. -/
theorem star_includeStar (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    {n : ℕ} (J : Fin n ↪o Fin e) (x : U.coeff) :
    starSymbol U b A φ h₀ hb hu 0 J (U.includeStar x) =
      U.includeStar (weight U b hu id J ((toric U A φ b h₀ hb).s x)) := by
  rw [star_apply U b A φ h₀ hb hu 0 J]
  have he : (toric (U.blocks 1) A φ b h₀ hb).s (U.includeStar x) =
      U.includeStar ((toric U A φ b h₀ hb).s x) :=
    rename U b (U.blocks 1) _ U.starIndex_eval _ _ x
  have hv : IsUnit (b : (U.blocks 1).coeff) := by
    have h := hu.map U.includeStar
    rwa [map_intCast] at h
  erw [he]
  dsimp only [Nat.reduceAdd]
  exact weight_alg U b (U.blocks 1) hu hv U.includeStar
    id (starIndex 0) (includeStar_shift U) J ((toric U A φ b h₀ hb).s x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The coefficient square on ι has
empty exterior index, so it consists of old-block naturality alone. -/
theorem star_includeOld (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) (J : Fin 0 ↪o Fin e) (x : normalizedCoeff U.cech a) :
    starSymbol U b A φ h₀ hb hu a J (U.blockMap Fin.castSucc x.val) =
      U.blockMap Fin.castSucc (onCoeff U A φ b h₀ hb a x).val := by
  rw [star_apply U b A φ h₀ hb hu a J, weight_zero, one_apply_eq_self, onCoeff_val U A φ b h₀ hb a x]
  exact blockMap_natural U b (a := a) (c := a+1) Fin.castSucc
    (toric (U.blocks a) A φ b h₀ hb) (toric (U.blocks (a+1)) A φ b h₀ hb) x.val

end Star

end Masullo.ADII.Scholze.QPowerCech
