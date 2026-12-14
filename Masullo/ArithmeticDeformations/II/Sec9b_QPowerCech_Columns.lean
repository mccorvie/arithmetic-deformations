module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Star

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
The corrected operators descend to the normalized columns in (I.1.7.1.3). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation SimplexCategory
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}

section Horizontal

variable (D : SimplexCategory ⥤ CommAlgCat.{0} S)

private theorem maps_normalized (f : ∀ a : ℕ, D.obj ⦋a⦌ →+ D.obj ⦋a⦌)
    (hf : ∀ {a c : SimplexCategory} (g : a ⟶ c) (x : D.obj a),
      f c.len (D.map g x) = D.map g (f a.len x)) (a : ℕ) (x : normalizedCoeff D a) :
    f a x.val ∈ normalizedCoeff D a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    refine (mem_normalizedCoeff D a _).mpr fun i => ?_
    refine (hf (σ i) x.val).symm.trans ?_
    rw [(mem_normalizedCoeff D a _).mp x.property i, map_zero]

private theorem cofaceSum_comm (f : ∀ a : ℕ, D.obj ⦋a⦌ →+ D.obj ⦋a⦌)
    (hf : ∀ {a c : SimplexCategory} (g : a ⟶ c) (x : D.obj a),
      f c.len (D.map g x) = D.map g (f a.len x)) (a : ℕ) (x : D.obj ⦋a⦌) :
    f (a+1) (cofaceSum D a x) = cofaceSum D a (f a x) := by
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (((-1 : ℤ) ^ i.val) • ·) (hf (δ i) x)

end Horizontal

section Columns

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (b : ℤ) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

private def castEnd {X Y : CommAlgCat.{0} S} (h : X = Y) (f : Y →+ Y) : X →+ X :=
  h ▸ f

private def rawSymbol (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    {n : ℕ} (J : Fin n ↪o Fin e) (a : ℕ) :
    U.starred.obj ⦋a⦌ →+ U.starred.obj ⦋a⦌ :=
  castEnd (X := U.starred.obj ⦋a⦌) (Y := (U.blocks (a+1)).coeff) rfl
    (starSymbol U b A φ h₀ hb hu a J)

private theorem rawSymbol_map (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    {n : ℕ} (J : Fin n ↪o Fin e) {a c : SimplexCategory} (g : a ⟶ c) (x : U.starred.obj a) :
    rawSymbol U b A φ h₀ hb hu J c.len (U.starred.map g x) =
      U.starred.map g (rawSymbol U b A φ h₀ hb hu J a.len x) :=
  star_map U b A φ h₀ hb hu g J x

/-- Paper: Proposition I.3.5.2.2, p. 101. The product of the inverse factors
after substitution, on the normalized coefficients of each column. -/
def columnAction (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) : (U.column a).X n →+ (U.column a).X n where
  toFun x J := ⟨rawSymbol U b A φ h₀ hb hu J a (x J).val,
    maps_normalized U.starred (rawSymbol U b A φ h₀ hb hu J)
      (rawSymbol_map U b A φ h₀ hb hu J) a (x J)⟩
  map_zero' := funext fun J => Subtype.ext (map_zero (rawSymbol U b A φ h₀ hb hu J a))
  map_add' x y := funext fun J => Subtype.ext
    (map_add (rawSymbol U b A φ h₀ hb hu J a) (x J).val (y J).val)

theorem columnAction_val (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) (x : (U.column a).X n) (J : Fin n ↪o Fin e) :
    (columnAction U b A φ h₀ hb hu a n x J).val = starSymbol U b A φ h₀ hb hu a J (x J).val := by rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. Horizontal compatibility in (I.1.7.1.3),
including the signs of the alternating coface sum. -/
theorem columnAction_horizontal (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    (hu : IsUnit (b : U.coeff)) (a n : ℕ) (x : (U.column a).X n) :
    columnAction U b A φ h₀ hb hu (a+1) n ((U.columnStep a).f n x) =
      (U.columnStep a).f n (columnAction U b A φ h₀ hb hu a n x) := by
  funext J
  apply Subtype.ext
  have step (y : (U.column a).X n) :
      ((U.columnStep a).f n y) J = normalizedStep U.starred a (y J) :=
    (U.exists_columnStep a).exists.choose_spec n y J
  rw [columnAction_val, step, step]
  exact cofaceSum_comm U.starred (rawSymbol U b A φ h₀ hb hu J)
    (rawSymbol_map U b A φ h₀ hb hu J) a (x J).val

end Columns

end Masullo.ADII.Scholze.QPowerCech
