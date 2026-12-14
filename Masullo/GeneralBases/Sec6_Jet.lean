module

public import Masullo.GeneralBases.Sec6a
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! # First-order neighbourhoods and the two projections on the crystalline site -/

public section
noncomputable section
namespace Masullo.GlobalCris.FirstOrder

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
universe u
variable {H : Situation.{u}} [LocallyOfFiniteType H.f]

theorem objectFiniteType (X : Object H) : Algebra.FiniteType X.chart.A X.chart.base.R :=
  H.f.finiteType_appLE X.chart.V.2 X.chart.U.2 X.chart.over
attribute [local instance] objectFiniteType

private theorem span_d (T : Object H) :
    Submodule.span T.D.B (Set.range T.D.d) = ⊤ := by
  let X := T.D
  let p := Submodule.span X.B (Set.range X.d)
  have hq : p.mkQ = 0 := (X.d_universal (0 : Crystalline.DividedPowerDerivation T.chart.A X.B
      (algebraMap T.chart.A X.B) (X.Omega ⧸ p))).unique
    (fun b ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span ⟨b, rfl⟩))
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  have : p.mkQ ω = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero p).mp this

/-- The differential of a morphism on the crystalline basis. -/
def deriv {X Y : Object H} (f : X ⟶ Y) : Y.D.Omega →ₛₗ[f.ring] X.D.Omega :=
  (lift f).choose

private theorem deriv_id (X : Object H) (w : X.D.Omega) : deriv (𝟙 X) w = w := by
  have hw : w ∈ Submodule.span X.D.B (Set.range X.D.d) := span_d X ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x h => obtain ⟨x, rfl⟩ := h; exact (lift (𝟙 X)).choose_spec.choose_spec.1 x
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smulₛₗ, hx]; rfl

private theorem deriv_comp {X Y Z : Object H} (f : X ⟶ Y) (g : Y ⟶ Z) (w : Z.D.Omega) :
    deriv (f ≫ g) w = deriv f (deriv g w) := by
  have hw : w ∈ Submodule.span Z.D.B (Set.range Z.D.d) := span_d Z ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨x, rfl⟩ := h
    exact ((lift (f ≫ g)).choose_spec.choose_spec.1 x).trans
      (((lift f).choose_spec.choose_spec.1 (g.ring x)).symm.trans
        (congrArg (deriv f) ((lift g).choose_spec.choose_spec.1 x).symm))
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hx]; rfl

/-- Transport a first-order neighbourhood along a crystalline arrow. -/
@[expose] def transport {X Y : Object H} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  (lift f).choose_spec.choose

private theorem coords_transport {X Y : Object H} (f : X ⟶ Y) (y : (obj Y).D.B) :
    X.D.exists_principalParts_coordinates.choose ((transport f).ring y) =
      (f.ring (Y.D.exists_principalParts_coordinates.choose y).1,
        deriv f (Y.D.exists_principalParts_coordinates.choose y).2) :=
  (lift f).choose_spec.choose_spec.2.2 y

/-- First-order neighbourhoods over their original chart. -/
@[expose] def jet (H : Situation.{u}) [LocallyOfFiniteType H.f] : Object H ⥤ Object H where
  obj := fun X ↦ obj X
  map := fun {_ _} f ↦ transport f
  map_id X := by
    apply Hom.ext
    ext b
    apply X.D.exists_principalParts_coordinates.choose.injective
    exact (coords_transport (𝟙 X) b).trans (Prod.ext rfl (deriv_id X _))
  map_comp {X Y Z} f g := by
    apply Hom.ext
    ext b
    apply X.D.exists_principalParts_coordinates.choose.injective
    refine (coords_transport (f ≫ g) b).trans ?_
    rw [deriv_comp]
    exact ((coords_transport f ((transport g).ring b)).trans
      (congrArg (fun p : Y.D.B × Y.D.Omega ↦ (f.ring p.1, deriv f p.2)) (coords_transport g b))).symm

/-- Either of the two projections, natural in the affine thickening. -/
@[expose] def projection (H : Situation.{u}) [LocallyOfFiniteType H.f] (s : WalkingPair) :
    jet H ⟶ 𝟭 _ where
  app X := face X s
  naturality _ _ f := (lift f).choose_spec.choose_spec.2.1 s

theorem diagonal_natural {X Y : Object H} (f : X ⟶ Y) :
    diagonal X ≫ (jet H).map f = f ≫ diagonal Y := by
  apply Hom.ext
  ext b
  exact (diagonal_ring X _).trans ((congrArg Prod.fst (coords_transport f b)).trans
    (congrArg f.ring (diagonal_ring Y b).symm))

private theorem diagonal_surj (X : Object H) :
    Function.Surjective (PrimeSpectrum.comap (diagonal X).ring) := by
  let p := (diagonal X).ring
  let e := X.D.exists_principalParts_coordinates.choose
  have hp : Function.Surjective p := fun b ↦ ⟨(face X .right).ring b,
    (diagonal_ring X _).trans (congrArg Prod.fst (face_right X b))⟩
  intro z
  change z ∈ Set.range (PrimeSpectrum.comap p)
  rw [range_comap_of_surjective _ p hp]
  intro t ht
  have h : (e t).1 = 0 := (diagonal_ring X t).symm.trans (RingHom.mem_ker.mp ht)
  have hmul := X.D.exists_principalParts_coordinates.choose_spec.2.2.2.2
  have ht₂ : t * t = 0 := e.injective (by
    refine (hmul t t).trans ?_
    change ((e t).1 * (e t).1, (e t).1 • (e t).2 + (e t).1 • (e t).2) = e 0
    rw [h, zero_mul, zero_smul, add_zero, map_zero]; rfl)
  exact (z.isPrime.mem_or_mem (ht₂ ▸ z.asIdeal.zero_mem)).elim id id

theorem cocontinuous (H : Situation.{u}) [LocallyOfFiniteType H.f] :
    (jet H).IsCocontinuous (zariski H) (zariski H) :=
  ⟨fun {X s} hs ↦ cover (jet H) ⟨fun X ↦ diagonal X, fun _ _ f ↦ (diagonal_natural f).symm⟩
    (fun _ ↦ le_rfl) (fun T ↦ diagonal_surj T) X s hs⟩

private theorem coords_dpow (X : Object H) {b : (obj X).D.B}
    (hb : b ∈ (obj X).D.B.ideal) (k : ℕ) :
    let e := X.D.exists_principalParts_coordinates.choose
    e ((obj X).D.B.dividedPowers.dpow (k+1) b) =
      (X.D.B.dividedPowers.dpow (k+1) (e b).1, X.D.B.dividedPowers.dpow k (e b).1 • (e b).2) := by
  intro e
  have hx := (X.D.exists_principalParts_coordinates.choose_spec.2.2.2.1 b).mp hb
  have h := X.D.principalParts_dpow _ hx (e b).2 k
  change e ((obj X).D.B.dividedPowers.dpow (k+1) (e.symm (e b))) = _ at h
  erw [LinearEquiv.symm_apply_apply] at h
  exact h

/-- The universal PD derivation gives the vertical component of the
differential on the first-order neighbourhood. -/
theorem vertical (X : Object H) :
    ∃ v : (obj X).D.Omega →ₛₗ[(diagonal X).ring] X.D.Omega,
      ∀ b, v ((obj X).D.d b) = (X.D.exists_principalParts_coordinates.choose b).2 := by
  let p : X.D.firstOrder.B →+* X.D.B := (diagonal X).ring
  let : Module X.D.firstOrder.B X.D.Omega := Module.compHom _ p
  let e := X.D.exists_principalParts_coordinates.choose
  let l := (LinearMap.snd X.D.B X.D.B X.D.Omega).comp e.toLinearMap
  let D : DividedPowerDerivation X.chart.A X.D.firstOrder.B (algebraMap X.chart.A _) X.D.Omega :=
    { toDerivation := Derivation.mk' l.toAddMonoidHom.toIntLinearMap fun b c ↦ by
        exact (congrArg Prod.snd (X.D.exists_principalParts_coordinates.choose_spec.2.2.2.2 b c)).trans
          (congrArg₂ (· + ·) (congrArg (· • (e c).2) (diagonal_ring X b).symm)
            (congrArg (· • (e b).2) (diagonal_ring X c).symm))
      map_ringHom' := fun a ↦ by
        have ha : (face X .right).ring (algebraMap X.chart.A X.D.B a) =
            algebraMap X.chart.A X.D.firstOrder.B a :=
          (X.D.firstOrder_sections.choose_spec.2 .right).choose.hom.commutes a
        exact congrArg Prod.snd ((congrArg e ha.symm).trans (face_right X _))
      map_dpow' := fun n hn b hb ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        have h := (diagonal X).pd.dpow_comp (n := k) b hb
        exact (congrArg Prod.snd (coords_dpow X hb k)).trans (congrArg (· • (e b).2)
          ((congrArg (X.D.B.dividedPowers.dpow k) (diagonal_ring X b).symm).trans h)) }
  obtain ⟨v, hv, _⟩ := X.D.firstOrder.d_universal D
  exact ⟨{ __ := v : _ →ₛₗ[p] _ }, hv⟩

theorem deriv_d {X Y : Object H} (f : X ⟶ Y) (b : Y.D.B) :
    deriv f (Y.D.d b) = X.D.d (f.ring b) :=
  (lift f).choose_spec.choose_spec.1 b

theorem vertical_natural {X Y : Object H} (f : X ⟶ Y) (b : (obj Y).D.B) :
    (X.D.exists_principalParts_coordinates.choose (((jet H).map f).ring b)).2 =
      deriv f (Y.D.exists_principalParts_coordinates.choose b).2 :=
  congrArg Prod.snd (coords_transport f b)

end Masullo.GlobalCris.FirstOrder
