module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Columns
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Mixed

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
The differential in the exterior direction of the normalized affine total. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) (b : ℤ)

/-- Paper: Proposition I.3.5.2.2, p. 101. Leibniz correction on one omitted
index in an arbitrary injective family of toric variables. -/
theorem derivative_omit (s : IntegralOp U (qPow b)) (hu : IsUnit (b : U.coeff))
    {l n : ℕ} (r : Fin l → Fin e) (hr : Function.Injective r)
    (J : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) (x : U.coeff) :
    U.partialOp (r (J j)) (weight U b hu r (j.succAboveOrderEmb.trans J) (s.s x)) =
      weight U b hu r J (s.s (U.partialOp (r (J j)) x)) := by
  rw [← mul_apply_eq_comp, (partial_weight U b hu r hr J j).eq, mul_apply_eq_comp,
    chain_rule U _ b s hu, weight_omit U b hu r J j, mul_apply_eq_comp]

variable (A : SmoothZ) (φ : red(R) ≃+* A.obj)

private def symbol (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) :
    normalizedCoeff U.starred a →+ normalizedCoeff U.starred a where
  toFun x := columnAction U b A φ h₀ hb hu a n (fun _ => x) J
  map_zero' := by
    have he := map_zero (columnAction U b A φ h₀ hb hu a n)
    exact congrFun he J
  map_add' x y := congrFun (map_add (columnAction U b A φ h₀ hb hu a n)
    (fun _ => x) (fun _ => y)) J

private theorem symbol_val (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) (x : normalizedCoeff U.starred a) :
    (symbol U b A φ h₀ hb hu a J x).val = starSymbol U b A φ h₀ hb hu a J x.val :=
  columnAction_val U b A φ h₀ hb hu a n (fun _ => x) J

private theorem symbol_apply (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin n ↪o Fin e) (x : (U.column a).X n) :
    columnAction U b A φ h₀ hb hu a n x J = symbol U b A φ h₀ hb hu a J (x J) :=
  Subtype.ext ((columnAction_val U b A φ h₀ hb hu a n x J).trans
    (symbol_val U b A φ h₀ hb hu a J (x J)).symm)

private theorem symbol_partial (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a : ℕ) {n : ℕ} (J : Fin (n+1) ↪o Fin e) (j : Fin (n+1)) (x : normalizedCoeff U.starred a) :
    symbol U b A φ h₀ hb hu a J (U.normalizedPartial a (J j) x) =
      U.normalizedPartial a (J j) (symbol U b A φ h₀ hb hu a (j.succAboveOrderEmb.trans J) x) := by
  have hd (z) : (U.normalizedPartial a (J j) z).val = U.starPartial a (J j) z.val :=
    (U.exists_normalizedPartial a (J j)).exists.choose_spec z
  apply Subtype.ext
  rw [symbol_val, hd, hd, symbol_val, star_apply]
  erw [star_apply U b A φ h₀ hb hu a (j.succAboveOrderEmb.trans J) x.val]
  exact (derivative_omit (U.blocks (a+1)) b (toric (U.blocks (a+1)) A φ b h₀ hb)
    (starUnit U b hu a) (starIndex a) (starIndex_injective a) J j x.val).symm

private theorem differential_symbol (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) (x : (Fin n ↪o Fin e) → normalizedCoeff U.starred a) (J : Fin (n+1) ↪o Fin e) :
    symbol U b A φ h₀ hb hu a J (jacksonDifferential (U.normalizedPartial a) n x J) =
      jacksonDifferential (U.normalizedPartial a) n
        (fun I => symbol U b A φ h₀ hb hu a I (x I)) J := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symbol_partial]

/-- Paper: Proposition I.3.5.2.2, p. 101. The signed vertical differential
commutes with the change of parameter in every normalized column. -/
theorem columnAction_vertical (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) (hu : IsUnit (b : U.coeff))
    (a n : ℕ) (x : (U.column a).X n) :
    columnAction U b A φ h₀ hb hu a (n+1) ((U.column a).d n (n+1) x) =
      (U.column a).d n (n+1) (columnAction U b A φ h₀ hb hu a n x) := by
  have hd (z : (U.column a).X n) :
      (U.column a).d n (n+1) z = jacksonDifferential (U.normalizedPartial a) n z := by
    have he : (U.column a).d n (n+1) = ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial a) n) :=
      CochainComplex.of_d (fun l => ModuleCat.of S ((Fin l ↪o Fin e) → normalizedCoeff U.starred a))
        (fun l => ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial a) l)) n
    exact ConcreteCategory.congr_hom he z
  have he : columnAction U b A φ h₀ hb hu a n x =
      (fun I => symbol U b A φ h₀ hb hu a I (x I)) :=
    funext fun I => symbol_apply U b A φ h₀ hb hu a I x
  funext J
  rw [symbol_apply, hd x, hd (columnAction U b A φ h₀ hb hu a n x), he]
  exact differential_symbol U b A φ h₀ hb hu a n x J

end Masullo.ADII.Scholze.QPowerCech
