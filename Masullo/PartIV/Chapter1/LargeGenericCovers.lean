module

public import Masullo.PartIV.Chapter1.GeometricGenericFibre
public import Masullo.PartIV.Chapter1.ParameterIteration
import Masullo.PartIV.Chapter1.LargeGenericCovers_Imports

/-! Complete IV.1.5.2 (2026-12-13), p. 390. The generic locus with integral structure retained.

Use the full subcategory of tests of IV.1.1.3. Arrows below are the original arrows
between the underlying tests, in the ring direction. No extension across a special
fibre is part of a cover on this locus. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- Paper: Complete IV.1.5.2 (iv:biggen), p. 390. A point of the punctured tower on
the larger generic locus. The test already maps B into A⁺ ⊆ A°. Only invertibility
in A is required of the images of nonzero b, with no bound on their inverses. -/
structure LargeGenericTest (M : IntegralModel c) extends TestOverX M where
  inverts : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (test.algebraMapB b)

namespace LargeGenericTest

/-- Paper: Complete IV.1.5.2, p. 390. The same discrete scalars act on the point,
leaving the coefficient map and the integral structure of the test unchanged. -/
@[instance_reducible, expose] def scalar (U : LargeGenericTest M) (a : Fˣ) : LargeGenericTest M where
  toTestOverX := ⟨U.test, a • U.pt⟩
  inverts := U.inverts

/-- A B-map factoring through H inverts the required constants. -/
theorem inverts_of_extends (U : TestOverX M) (j : H →+* U.test.carrier)
    (hj : j.comp (algebraMap (𝓞 H) H) = U.test.algebraMapB) (b : 𝓞 H) (hb : b ≠ 0) :
    IsUnit (U.test.algebraMapB b) := by
  rw [← hj, RingHom.comp_apply]
  exact (isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _
    (IsFractionRing.injective (𝓞 H) H) (mem_nonZeroDivisors_iff_ne_zero.mpr hb))).map j

/-- Paper: Complete IV.1.5.2, p. 390. Mixed characteristic tests over H_w belong
to the larger locus, with their original tower points, including logarithm zeros. -/
@[expose] def ofLocal {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w) :
    LargeGenericTest M where
  toTestOverX := W.toTestOverX
  inverts := inverts_of_extends W.toTestOverX W.toH W.toH_comp_algebraMapB

/-- Paper: Complete IV.1.5.2, p. 390. In particular the residue characteristic
is invertible on a mixed chart. In fact every rational prime is a unit on the locus. -/
theorem prime_isUnit (U : LargeGenericTest M) (p : ℕ) (hp : p.Prime) :
    IsUnit (p : U.test.carrier) := by
  simpa only [map_natCast] using U.inverts p (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- Paper: Complete IV.1.5.2, p. 390. The order point with the full bound on H
lies on the larger locus. This is the point used for restriction to 𝒳_H. -/
@[instance_reducible, expose] def horizontal (M : IntegralModel c) : LargeGenericTest M where
  toTestOverX := horizontalTestObj M
  inverts := inverts_of_extends (horizontalTestObj M) (algebraMap H (HorizontalField H)) rfl

/-- Paper: Complete IV.1.5.2, p. 390. Every nonzero constant of H has
absolute value one at the horizontal point. -/
theorem horizontal_constant {ϖ : (horizontalTest H).carrier} {ρ : ℝ}
    (x : RankOneSpectrum (horizontalTest H) ϖ ρ) (b : H) (hb : b ≠ 0) :
    x.seminorm (algebraMap H (HorizontalField H) b) = 1 := by
  let i : H →+* (horizontalTest H).carrier := algebraMap H (HorizontalField H)
  have h (a : H) : x.seminorm (i a) ≤ 1 :=
    x.le_one_on_plus _ ⟨PowerSeries.C a, trivial, rfl⟩
  refine le_antisymm (h b) ?_
  calc
    1 = x.seminorm (i b) * x.seminorm (i b⁻¹) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb, map_one, map_one]
    _ ≤ x.seminorm (i b) := mul_le_of_le_one_right (apply_nonneg _ _) (h b⁻¹)

end LargeGenericTest

/-- Paper: Complete IV.1.5.2 (iv:biggen), p. 390. A finite étale cover of 𝒳_η.
It assigns finite étale algebras to all the indicated tests, with cartesian
pullbacks and natural equivariance satisfying the unit and cocycle laws of
IV.1.1.3. The test indexing ranges over the larger locus alone. -/
structure LargeGenericCover (M : IntegralModel c) where
  alg : ∀ U : LargeGenericTest M, CommAlgCat.FiniteEtale.{u} U.test.carrier
  pull : ∀ {U V : LargeGenericTest M}, (U.toTestOverX ⟶ V.toTestOverX) →
    (alg U).obj →+* (alg V).obj
  over : ∀ {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX),
    (pull φ).comp (algebraMap U.test.carrier (alg U).obj) =
      (algebraMap V.test.carrier (alg V).obj).comp φ.hom.toRingHom
  pull_id : ∀ U : LargeGenericTest M, pull (𝟙 U.toTestOverX) = RingHom.id (alg U).obj
  pull_comp : ∀ {U V W : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (ψ : V.toTestOverX ⟶ W.toTestOverX), pull (φ ≫ ψ) = (pull ψ).comp (pull φ)
  cartesian : ∀ {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX),
    Function.Bijective (baseChangeHom M φ (pull φ) (over φ))
  act : ∀ (a : Fˣ) (U : LargeGenericTest M),
    (alg (U.scalar a)).obj ≃ₐ[U.test.carrier] (alg U).obj
  natural : ∀ (a : Fˣ) {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (e : (alg (U.scalar a)).obj),
    act a V (pull (U := U.scalar a) (V := V.scalar a) (scalarEndoMap M a φ) e) =
      pull φ (act a U e)
  act_one : ∀ (U : LargeGenericTest M) (e : (alg (U.scalar 1)).obj),
    act 1 U e = pull (U := U.scalar 1) (scalarEndoOneIso M U.toTestOverX).hom e
  act_mul : ∀ (a b : Fˣ) (U : LargeGenericTest M) (e : (alg (U.scalar (a * b))).obj),
    act (a * b) U e = act b U (act a (U.scalar b)
      (pull (U := U.scalar (a * b)) (V := (U.scalar b).scalar a)
        (scalarEndoMulIso M a b U.toTestOverX).hom e))

namespace LargeGenericCover

/-- Paper: Complete IV.1.5.2, p. 390. A map of covers is contravariant on
algebras and commutes with all pullbacks and all scalar identifications. -/
@[ext] structure Hom (Y Z : LargeGenericCover M) where
  app : ∀ U : LargeGenericTest M, (Z.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj
  naturality : ∀ {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (e : (Z.alg U).obj), app V (Z.pull φ e) = Y.pull φ (app U e)
  comm : ∀ (a : Fˣ) (U : LargeGenericTest M) (e : (Z.alg (U.scalar a)).obj),
    Y.act a U (app (U.scalar a) e) = app U (Z.act a U e)

instance instCategoryLargeGenericCover : Category (LargeGenericCover M) where
  Hom := Hom
  id Y := ⟨fun U ↦ AlgHom.id _ _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  comp {Y _ Z} f g :=
    { app := fun U ↦ (f.app U).comp (g.app U)
      naturality := fun {U V} φ e ↦ by
        change f.app V (g.app V (Z.pull φ e)) = Y.pull φ (f.app U (g.app U e))
        rw [g.naturality, f.naturality]
      comm := fun a U e ↦ by
        change Y.act a U (f.app _ (g.app _ e)) = f.app U (g.app U (Z.act a U e))
        rw [f.comm, g.comm] }
  id_comp _ := Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  comp_id _ := Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)

end LargeGenericCover

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. Restrict an integral cover
to the tests inverting nonzero constants, with the same descent data. -/
@[expose] def restrictIntegralToLarge (M : IntegralModel c) :
    EquivariantFiniteEtaleCover M ⥤ LargeGenericCover M where
  obj Y :=
    { alg := fun U ↦ Y.cover.alg U.toTestOverX
      pull := fun φ ↦ Y.cover.pullbackMap φ
      over := fun φ ↦ Y.cover.pullbackMap_algebraMap φ
      pull_id := fun U ↦ Y.cover.pullbackMap_id U.toTestOverX
      pull_comp := fun φ ψ ↦ Y.cover.pullbackMap_comp φ ψ
      cartesian := fun φ ↦ Y.cover.isBaseChange φ
      act := fun a U ↦ Y.act a U.toTestOverX
      natural := fun a {_ _} φ ↦ Y.act_natural a φ
      act_one := fun U ↦ Y.act_one U.toTestOverX
      act_mul := fun a b U ↦ Y.act_mul a b U.toTestOverX }
  map f :=
    { app := fun U ↦ f.toCoverHom.app U.toTestOverX
      naturality := fun φ ↦ f.toCoverHom.naturality φ
      comm := fun a U ↦ f.comm a U.toTestOverX }
  map_id _ := LargeGenericCover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := LargeGenericCover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)

namespace LargeGenericCover

variable (Y : LargeGenericCover M)

local notation "T" => LargeGenericTest.horizontal M

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. On the horizontal algebra
apply pullback along the scalar substitution, then the descent isomorphism. -/
@[expose] def horizontalAct (a : Fˣ) : (Y.alg T).obj →+* (Y.alg T).obj :=
  (Y.act a T).toRingHom.comp
    (Y.pull (U := T) (V := (T).scalar a) (horizontalActionTestHom M a))

theorem horizontalAct_over (a : Fˣ) (x : HorizontalField H) :
    let E : CommAlgCat.FiniteEtale.{u} (HorizontalField H) := Y.alg T
    Y.horizontalAct a (algebraMap (HorizontalField H) E.obj x) =
      algebraMap (HorizontalField H) E.obj (horizontalActionEquiv c a x) := by
  intro E
  have h := RingHom.congr_fun
    (Y.over (U := T) (V := (T).scalar a) (horizontalActionTestHom M a)) x
  rw [horizontalActionTestHom_hom,
    horizontalActionHom_toRingHom] at h
  exact (congrArg (Y.act a T) h).trans ((Y.act a T).commutes _)

theorem horizontalAct_one (e : (Y.alg T).obj) : Y.horizontalAct 1 e = e := by
  have h : (horizontalActionTestHom M 1) ≫ (scalarEndoOneIso M (T).toTestOverX).hom =
      𝟙 (T).toTestOverX := by
    apply TestOverX.Hom.ext
    change (horizontalActionTestHom M 1).hom ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, horizontalActionTestHom_hom]
    apply UniformTateTest.Hom.ext
    rw [horizontalActionHom_toRingHom, horizontalActionEquiv_one]
    rfl
  change Y.act 1 T (Y.pull (U := T) (V := (T).scalar 1) (horizontalActionTestHom M 1) e) = e
  rw [Y.act_one, ← RingHom.comp_apply, ← Y.pull_comp, h, Y.pull_id]
  rfl

theorem horizontalAct_mul (a b : Fˣ) (e : (Y.alg T).obj) :
    Y.horizontalAct (a * b) e = Y.horizontalAct b (Y.horizontalAct a e) := by
  have h : horizontalActionTestHom M (a * b) ≫ (scalarEndoMulIso M a b (T).toTestOverX).hom =
      horizontalActionTestHom M a ≫ scalarEndoMap M a (horizontalActionTestHom M b) := by
    apply TestOverX.Hom.ext
    change (horizontalActionTestHom M (a * b)).hom ≫ 𝟙 _ =
      (horizontalActionTestHom M a).hom ≫ (horizontalActionTestHom M b).hom
    rw [Category.comp_id, horizontalActionTestHom_hom, horizontalActionTestHom_hom,
      horizontalActionTestHom_hom]
    apply UniformTateTest.Hom.ext
    change (horizontalActionHom c (a * b)).toRingHom =
      (horizontalActionHom c b).toRingHom.comp (horizontalActionHom c a).toRingHom
    rw [horizontalActionHom_toRingHom, horizontalActionHom_toRingHom,
      horizontalActionHom_toRingHom, horizontalActionEquiv_mul]
    rfl
  change Y.act (a * b) T (Y.pull (U := T) (V := (T).scalar (a * b))
    (horizontalActionTestHom M (a * b)) e) =
      Y.act b T (Y.pull (U := T) (V := (T).scalar b) (horizontalActionTestHom M b)
        (Y.act a T (Y.pull (U := T) (V := (T).scalar a) (horizontalActionTestHom M a) e)))
  rw [Y.act_mul, ← RingHom.comp_apply, ← Y.pull_comp, h,
    Y.pull_comp (U := T) (V := (T).scalar a) (W := ((T).scalar b).scalar a),
    RingHom.comp_apply]
  exact congrArg (Y.act b T) (Y.natural a (U := T) (V := (T).scalar b)
    (horizontalActionTestHom M b) _)

theorem horizontalAct_bijective (a : Fˣ) : Function.Bijective (Y.horizontalAct a) := by
  have hinv (a : Fˣ) (e : (Y.alg T).obj) :
      Y.horizontalAct a⁻¹ (Y.horizontalAct a e) = e := by
    rw [← Y.horizontalAct_mul, mul_inv_cancel, Y.horizontalAct_one]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Y.horizontalAct a⁻¹, hinv a, fun e ↦ by
      rw [← Y.horizontalAct_mul, inv_mul_cancel, Y.horizontalAct_one]⟩

end LargeGenericCover

open LargeGenericTest in
/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. Restrict at the order in h,
remembering the semilinear scalar action on the algebra. -/
@[expose] def restrictLargeToHorizontal (M : IntegralModel c) :
    LargeGenericCover M ⥤ EquivariantHorizontalCover c where
  obj Y :=
    { alg := Y.alg (horizontal M)
      act := fun a ↦ RingEquiv.ofBijective _ (Y.horizontalAct_bijective a)
      act_algebraMap := Y.horizontalAct_over
      act_one := Y.horizontalAct_one
      act_mul := Y.horizontalAct_mul }
  map {Y Z} f :=
    { toAlgHom := f.app (horizontal M)
      comm := fun a e ↦ by
        let U := horizontal M
        change Y.act a U (Y.pull (U := U) (V := U.scalar a)
            (horizontalActionTestHom M a) (f.app U e)) =
          f.app U (Z.act a U (Z.pull (U := U) (V := U.scalar a) (horizontalActionTestHom M a) e))
        rw [← f.naturality, f.comm] }
  map_id _ := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp _ _ := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)

/-- Paper: Complete Corollary IV.1.5.2.1 (iv:largecor), p. 390. Restriction
to 𝒳_H in the z = ℓ(h) coordinate, using the same H-to-H base change as
`restrictIntegralToGeneric M H` in IV.1.2.5. -/
@[expose] def restrictLargeToGeneric (M : IntegralModel c) :
    LargeGenericCover M ⥤ EquivariantGenericCover F H :=
  restrictLargeToHorizontal M ⋙ horizontalToArithmeticGeneric c ⋙ genericCoverBaseChange F H H

/-- The restriction through 𝒳_η is the original restriction of IV.1.2.5. -/
theorem restrictIntegralToLarge_comp (M : IntegralModel c) :
    restrictIntegralToLarge M ⋙ restrictLargeToGeneric M = restrictIntegralToGeneric M H := by
  rfl

end Masullo.PartIV.Chapter1
