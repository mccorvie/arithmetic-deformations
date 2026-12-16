module

public import Masullo.AppendixB.CohomologyGeometry
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import StacksFrontier.AlgebraicGeometry.ConormalSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
import Masullo.AppendixB.CohomologyCMExample_Imports

/-! Complete (2026-12-13), Example B.4.2.3, p. 612, TeX lines 52799–52828.
The integral CM model, its named divisors and intersection numbers. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open Stacks.Chow
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. The CM elliptic curve `E : y^2 = x^3 - x`
over `ℤ`. -/
@[expose] def cmEllipticCurve : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -1, 0⟩

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. The discriminant of `y^2 = x^3 - x` is
`64`, and its `j`-invariant over `ℚ` is the integer `1728` (giving potential good reduction at
primes above `2`). -/
theorem cmEllipticCurve_discr_and_j :
    cmEllipticCurve.Δ = 64 ∧
    ∃ hE : (cmEllipticCurve.map (algebraMap ℤ ℚ)).IsElliptic,
      @WeierstrassCurve.j ℚ _ (cmEllipticCurve.map (algebraMap ℤ ℚ)) hE = 1728 := by
  have hΔ : cmEllipticCurve.Δ = 64 := by
    norm_num [cmEllipticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hc₄ : cmEllipticCurve.c₄ = 48 := by
    norm_num [cmEllipticCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hΔQ : (cmEllipticCurve.map (algebraMap ℤ ℚ)).Δ = 64 := by
    rw [WeierstrassCurve.map_Δ, hΔ, map_ofNat]
  have hE : (cmEllipticCurve.map (algebraMap ℤ ℚ)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by rw [hΔQ]; norm_num)⟩
  refine ⟨hΔ, hE, ?_⟩
  rw [@WeierstrassCurve.j_eq _ _ _ hE, hΔQ, WeierstrassCurve.map_c₄, hc₄, map_ofNat]
  norm_num

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. The number field `F = ℚ(i, E[3])` inside
`ℚ̄`, obtained by adjoining the square roots of `-1` and the affine coordinates of all `3`-torsion
points of `E : y^2 = x^3 - x`. -/
@[expose] def cmThreeTorsionField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  letI := Classical.decEq (AlgebraicClosure ℚ)
  let E := (cmEllipticCurve.map (algebraMap ℤ (AlgebraicClosure ℚ))).toAffine
  IntermediateField.adjoin ℚ
    { z : AlgebraicClosure ℚ |
      z ^ 2 = -1 ∨
      ∃ (x y : AlgebraicClosure ℚ) (h : E.Nonsingular x y),
        (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0 ∧ (z = x ∨ z = y) }

section ThreeTorsionCoordinates

open WeierstrassCurve WeierstrassCurve.Affine

/-- The doubling formula gives the quartic for the first coordinate of a nonzero
`3`-torsion point, and the curve equation gives the quadratic for the second. -/
private theorem cmThreeTorsion_coordinate_equations {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {x y : K} :
    let E := (cmEllipticCurve.map (algebraMap ℤ K)).toAffine
    ∀ h : E.Nonsingular x y, (3 : ℕ) • Point.some x y h = 0 →
      3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ∧ y ^ 2 = x ^ 3 - x := by
  intro E h hP
  let P : E.Point := Point.some x y h
  have hdouble : P + P = -P := by
    have hsum : (P + P) + P = 0 := by
      simpa only [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul] using hP
    exact eq_neg_of_add_eq_zero_left hsum
  have hy : y ≠ E.negY x y := by
    intro heq
    exact Point.some_ne_zero h (neg_eq_zero.mp (hdouble.symm.trans (Point.add_self_of_Y_eq heq)))
  have hy₀ : y ≠ 0 := by
    intro heq
    apply hy
    norm_num [E, Affine.negY, cmEllipticCurve, heq]
  have heq : y ^ 2 = x ^ 3 - x := by
    have hcurve := (E.equation_iff x y).mp h.1
    norm_num [E, cmEllipticCurve, sub_eq_add_neg] at hcurve ⊢
    exact hcurve
  have hb₂ : E.b₂ = 0 := by norm_num [E, WeierstrassCurve.b₂, cmEllipticCurve]
  have hb₄ : E.b₄ = -2 := by norm_num [E, WeierstrassCurve.b₄, cmEllipticCurve]
  have hb₆ : E.b₆ = 0 := by norm_num [E, WeierstrassCurve.b₆, cmEllipticCurve]
  have hb₈ : E.b₈ = -1 := by norm_num [E, WeierstrassCurve.b₈, cmEllipticCurve]
  have hx : (P + P).xRep 0 = (-P).xRep 0 := congrArg (fun Q : E.Point ↦ Q.xRep 0) hdouble
  dsimp only [P] at hx
  rw [Point.xRep_neg, Point.xRep_add_self_of_Y_ne h hy, Point.xRep_some] at hx
  simp only [Matrix.cons_val_zero, hb₂, hb₄, hb₆, hb₈, mul_zero, zero_mul, sub_zero,
    add_zero] at hx
  have hden : 4 * x ^ 3 + 2 * (-2) * x ≠ 0 := by
    have hn : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy₀)
    rw [heq] at hn
    convert hn using 1
    ring
  rw [div_eq_iff hden] at hx
  refine ⟨?_, heq⟩
  linear_combination -hx

end ThreeTorsionCoordinates

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. `F = ℚ(i, E[3])` is a number field. -/
theorem cmThreeTorsionField_numberField : NumberField cmThreeTorsionField := by
  classical
  let K := AlgebraicClosure ℚ
  let p : Polynomial K := Polynomial.C 3 * Polynomial.X ^ 4 -
    Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C 1
  let q (a : K) : Polynomial K := Polynomial.X ^ 2 - Polynomial.C a
  have hp : p ≠ 0 := by
    intro h
    have hcoeff : p.coeff 4 = 3 := by
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      norm_num
    rw [h, Polynomial.coeff_zero] at hcoeff
    norm_num at hcoeff
  have hq (a : K) : Set.Finite {z : K | (q a).IsRoot z} :=
    Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_sub_C a (by decide)).ne_zero
  let xs := {x : K | p.IsRoot x}
  have hxs : xs.Finite := Polynomial.finite_setOfPred_isRoot hp
  have hys : (⋃ x ∈ xs, {y : K | (q (x ^ 3 - x)).IsRoot y}).Finite :=
    hxs.biUnion fun x _ ↦ hq (x ^ 3 - x)
  have numberFieldOfFinite {S : Set K} (hS : S.Finite) :
      NumberField (IntermediateField.adjoin ℚ S) := by
    have : Finite S := hS.to_subtype
    exact NumberField.mk
  delta cmThreeTorsionField
  apply numberFieldOfFinite
  refine ((hq (-1)).union (hxs.union hys)).subset ?_
  rintro z (hz | ⟨x, y, h, hP, hz⟩)
  · exact Or.inl (by simpa only [Set.mem_ofPred_eq, q, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hz)
  · obtain ⟨hx, hy⟩ := cmThreeTorsion_coordinate_equations h hP
    have hxRoot : p.IsRoot x := by
      simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
    rcases hz with rfl | rfl
    · exact Or.inr (Or.inl hxRoot)
    · refine Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxRoot, ?_⟩))
      simpa only [Set.mem_ofPred_eq, q, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hy

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. `F = ℚ(i, E[3])` contains the CM
subfield `ℚ(i)`. -/
theorem cmThreeTorsionField_containsCMSubfield :
    haveI : NumberField cmThreeTorsionField := cmThreeTorsionField_numberField
    ContainsCMSubfield cmThreeTorsionField := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) zero_lt_two
  have hiMem : i ∈ cmThreeTorsionField := by
    delta cmThreeTorsionField
    exact IntermediateField.mem_adjoin_of_mem ℚ (Or.inl hi)
  let z : cmThreeTorsionField := ⟨i, hiMem⟩
  have hz : z ^ 2 = -1 := by
    apply Subtype.ext
    simpa only [IntermediateField.coe_pow, IntermediateField.coe_neg, IntermediateField.coe_one,
      z, Subtype.coe_mk] using hi
  have hz₄ : z ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz]
    norm_num
  have hz₁ : z ≠ 1 := by
    intro heq
    norm_num [heq] at hz
  have hprim : IsPrimitiveRoot z 4 := by
    refine IsPrimitiveRoot.mk_of_lt z (by decide) hz₄ ?_
    intro n hn hn'
    interval_cases n
    · simpa only [pow_one] using hz₁
    · rw [hz]
      norm_num
    · intro h₃
      apply hz₁
      calc
        z = z ^ 4 := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, h₃, one_mul]
        _ = 1 := hz₄
  let L := IntermediateField.adjoin ℚ {z}
  have : IsCyclotomicExtension {4} ℚ L := hprim.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact ⟨L.toSubfield, IsCyclotomicExtension.Rat.isCMField L (S := {4})
    ⟨4, Set.mem_singleton 4, by decide⟩⟩

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. The intersection matrix of the four
`F`-rational divisor classes `{0} × E`, `E × {0}`, `Γ_1`, and `Γ_i` on `E^2`: each has
self-intersection `0`, the graphs `Γ_1` and `Γ_i` meet in `deg(1 - i) = 2` points, and all other
pairwise intersection numbers are `1`. -/
@[expose] def cmSurfaceIntersectionMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1;
     1, 0, 1, 1;
     1, 1, 0, 2;
     1, 1, 2, 0]

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. The intersection matrix of the four
independent divisor classes on `E^2` has determinant `-4`. -/
theorem cmSurfaceIntersectionMatrix_det : cmSurfaceIntersectionMatrix.det = -4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

section CMGeometry

variable (F : Type) [Field F] [NumberField F]

open scoped MonObj in
/-- Paper: Complete Example B.4.2.3, p. 612. A good model of the specified CM elliptic
curve, with the affine Weierstrass chart, the origin, and its Gaussian-integer endomorphisms. -/
structure CMEllipticModel (E : SmoothProjectiveFullLambdaScheme F) where
  /-- Its group scheme structure over the ring of integers. -/
  group : GrpObj (E.scheme.asOver (specA F))
  /-- The group scheme is commutative. -/
  commutative : letI := group; IsCommMonObj (E.scheme.asOver (specA F))
  /-- The integral endomorphisms indexed by Gaussian integers. Multiplication here is composition. -/
  gaussian : letI := group; GaussianInt →* End (Grp.mk (E.scheme.asOver (specA F)))
  /-- Addition in the Gaussian integers is addition of maps in the commutative group scheme. -/
  gaussian_add : letI := group; letI := commutative
    ∀ a b, (gaussian (a + b)).asHom = (gaussian a).asHom * (gaussian b).asHom
  /-- Every ideal lift is induced by an integral Gaussian-integer endomorphism. -/
  lifts : ∀ a, ∃ z, (gaussian z).asHom.hom.hom = (E.lambda.psi a).asHom
  /-- The generic Weierstrass chart and its complementary origin, with the action of `i`
  given by `(x,y) ↦ (-x, iy)` on the chart. -/
  chart :
    let W := (cmEllipticCurve.map (algebraMap ℤ F)).toAffine
    let R := W.CoordinateRing
    let p := pullback.snd (E.scheme ↘ specA F) (specOmegaToSpecA F F)
    let iMap := (gaussian (⟨0, 1⟩ : GaussianInt)).asHom.hom.hom
    letI := group
    ∃ (j : Spec (CommRingCat.of R) ⟶ geomGenericFiber F F E.scheme)
      (o : specF F ⟶ geomGenericFiber F F E.scheme)
      (root : F) (γ : R →ₐ[F] R),
      IsOpenImmersion j ∧
      j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F R)) ∧
      o ≫ p = 𝟙 _ ∧
      o ≫ pullback.fst (E.scheme ↘ specA F) (specOmegaToSpecA F F) =
        specOmegaToSpecA F F ≫ (η[E.scheme.asOver (specA F)]).left ∧
      Set.range j.base = (Set.range o.base)ᶜ ∧
      root ^ 2 = -1 ∧ γ (WeierstrassCurve.Affine.CoordinateRing.XClass W 0) =
        -WeierstrassCurve.Affine.CoordinateRing.XClass W 0 ∧
      γ (WeierstrassCurve.Affine.CoordinateRing.YClass W 0) =
        root • WeierstrassCurve.Affine.CoordinateRing.YClass W 0 ∧
      j ≫ geomGenericFiberEndo F F (End.of iMap) = Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ j

open scoped MonObj in
/-- Paper: Complete Example B.4.2.3, p. 612. The two factors through the origin and the
graphs of the identity and of `i`, as maps to the product of the integral model with itself. -/
@[expose] def cmSquareDivisors {E : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E) :
    Fin 4 → (E.scheme.asOver (specA F) ⟶ (fullLambdaProduct F E.toFullLambdaScheme
      E.toFullLambdaScheme).scheme.asOver (specA F)) :=
  letI := M.group
  let p := E.scheme ↘ specA F
  let origin : specA F ⟶ E.scheme := (η[E.scheme.asOver (specA F)]).left
  let o := p ≫ origin
  let i : E.scheme.asOver (specA F) ⟶ E.scheme.asOver (specA F) :=
    (M.gaussian (⟨0, 1⟩ : GaussianInt)).asHom.hom.hom
  let ho : o ≫ p = p :=
    (Category.assoc p origin p).trans
      ((congrArg (p ≫ ·) (Over.w (η[E.scheme.asOver (specA F)]))).trans (Category.comp_id p))
  let incl (x y : E.scheme ⟶ E.scheme) (hx : x ≫ p = p) (hy : y ≫ p = p) :
      E.scheme.asOver (specA F) ⟶ (fullLambdaProduct F E.toFullLambdaScheme
        E.toFullLambdaScheme).scheme.asOver (specA F) :=
    let f : E.scheme ⟶ pullback p p := pullback.lift x y (hx.trans hy.symm)
    let hf : f ≫ (pullback.fst p p ≫ p) = p :=
      (Category.assoc f (pullback.fst p p) p).symm.trans
        ((congrArg (· ≫ p) (pullback.lift_fst x y (hx.trans hy.symm))).trans hx)
    Over.homMk f hf
  ![incl o (𝟙 _) ho (Category.id_comp _), incl (𝟙 _) o (Category.id_comp _) ho,
    incl (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _),
    incl (𝟙 _) i.left (Category.id_comp _) (Over.w i)]

variable (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

/-- Paper: Complete Example B.4.2.3, p. 612. The four specified divisor maps over the bottom
intermediate field, namely the ground field. -/
@[expose] def cmSquareDivisorsOverGround {E Y : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E)
    (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme)
    (a : Fin 4) :
    geomGenericFiber F (⊥ : IntermediateField F Ω) E.scheme ⟶
      geomGenericFiber F (⊥ : IntermediateField F Ω) Y.scheme := by
  let K : IntermediateField F Ω := ⊥
  let p := specOmegaToSpecA F K
  let d : E.scheme.asOver (specA F) ⟶ Y.scheme.asOver (specA F) :=
    cmSquareDivisors F M a ≫ eqToHom (congrArg (fun X : FullLambdaScheme F ↦
      X.scheme.asOver (specA F)) hY.symm)
  exact pullback.map (E.scheme ↘ specA F) p (Y.scheme ↘ specA F) p
    d.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Over.w d).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Example B.4.2.3, p. 612. The structure map of the scheme-theoretic
intersection of two of the named divisors over the ground field. -/
@[expose] def cmSquareIntersectionMap {E Y : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E)
    (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme)
    (a b : Fin 4) :=
  let D := cmSquareDivisorsOverGround F Ω M hY
  pullback.fst (D a) (D b) ≫ D a ≫
    pullback.snd (Y.scheme ↘ specA F) (specOmegaToSpecA F (⊥ : IntermediateField F Ω))

/-- Paper: Complete Example B.4.2.3, p. 612. For distinct divisors with finite intersection the
intersection number is the length over the ground field. The diagonal is zero by definition,
so the diagonal matrix equations are automatic. The trivial conormal line in
`CMSquareIntersectionNumbers` supplies the geometric self-intersection calculation. -/
@[expose] def cmSquareIntersectionNumber {E Y : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E)
    (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme)
    (a b : Fin 4) : ℤ :=
  let K : IntermediateField F Ω := ⊥
  let D := cmSquareDivisorsOverGround F Ω M hY
  let z := cmSquareIntersectionMap F Ω M hY a b
  letI : Algebra K Γ(pullback (D a) (D b), ⊤) :=
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ z.appTop).hom).toAlgebra
  if a = b then 0 else (Module.finrank K Γ(pullback (D a) (D b), ⊤) : ℤ)

/-- Paper: Complete Example B.4.2.3, p. 612. The named immersions are Cartier divisors
with trivial conormal line, and the off-diagonal intersections are finite over the ground field.
Their numerical intersections give the displayed matrix. -/
@[expose] def CMSquareIntersectionNumbers {E Y : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E)
    (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme)
    (hc : ∀ a, IsClosedImmersion (cmSquareDivisorsOverGround F Ω M hY a)) : Prop :=
  let D := cmSquareDivisorsOverGround F Ω M hY
  (∀ a, letI : IsClosedImmersion (D a) := hc a
    Stacks.Divisors.IsEffectiveCartierDivisor (D a).ker ∧
      Nonempty (Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSheaf (D a) ≅
        Stacks.RingedSpace.structureSheafModule _)) ∧
  (∀ a b, a ≠ b → IsFinite (cmSquareIntersectionMap F Ω M hY a b)) ∧
  ∀ a b, cmSquareIntersectionNumber F Ω M hY a b = cmSurfaceIntersectionMatrix a b

/-- Paper: Complete Example B.4.2.3, p. 612. The class of a named closed divisor in the
rationalized Chow group over the ground field, formed from its associated cycle. -/
@[expose] def cmSquareDivisorClass {E Y : SmoothProjectiveFullLambdaScheme F}
    (M : CMEllipticModel F E)
    (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme)
    (B : ChowFiber F Ω Y ⊥) (d : ℕ) (a : Fin 4)
    (ha : IsClosedImmersion (cmSquareDivisorsOverGround F Ω M hY a)) :
    ℚ ⊗[ℤ] chowGroup B.base B.map ((d : ℤ) - 1) :=
  let i := cmSquareDivisorsOverGround F Ω M hY a
  letI : IsClosedImmersion i := ha
  (1 : ℚ) ⊗ₜ[ℤ] QuotientAddGroup.mk
    (@cycleAssociatedToClosedSubscheme B.base _ _ B.map (inferInstanceAs (LocallyOfFiniteType B.map))
      i ha ((d : ℤ) - 1))

end CMGeometry

end Masullo.AppendixB
