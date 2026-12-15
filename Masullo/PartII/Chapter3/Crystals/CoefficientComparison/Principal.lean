module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms

/-! Compare the principal parts in two presentations of a closed affine. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
universe u

section Parts

variable {A A' : DividedPowerRing.{u}} {S : CrisBase A} {S' : CrisBase A'}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType A' S'.R] {X : Cris S} {Y : Cris S'}

-- The square-zero coordinates used for the global restriction map in GB §6.
private theorem principalMap (φ : X.B →+* Y.B) (hpd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers φ)
    (τ : X.Omega →ₛₗ[φ] Y.Omega) :
    ∃ g : X.principalParts →+* Y.principalParts,
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (φ (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism Y.principalParts.dividedPowers g := by
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega :=
    φ.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (φ (e y).1, τ (e y).2) :=
    e'.apply_symm_apply _
  have he : e (1 : X.principalParts) = (1, 0) :=
    (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans (hsection 1)
  have he' : e' (1 : Y.principalParts) = (1, 0) :=
    (congrArg e' ((q'.comp (Y.inclusion .right)).map_one).symm).trans (hsection' 1)
  let g : X.principalParts →+* Y.principalParts :=
    { g₀ with
      map_one' := e'.injective (by
        show e' (g₀ 1) = e' 1
        rw [hg, he, he', map_one, map_zero])
      map_mul' := fun x y ↦ e'.injective (by
        show e' (g₀ (x * y)) = e' (g₀ x * g₀ y)
        rw [hg, hmul, hmul', hg, hg]
        exact Prod.ext (φ.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (φ (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (φ (e y).1),
        Y.B.dividedPowers.dpow k (φ (e y).1) • τ (e y).2) := by
    have hmem : φ (e y).1 ∈ Y.B.ideal :=
      hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
    have h := Y.principalParts_dpow (φ (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (φ (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (hpd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (hpd.dpow_comp _ ((hideal y).mp hy)))

private theorem principalProjection_coord {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (p : X.firstOrder ⟶ X)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (y : X.firstOrder.B) : p.hom y = (X.exists_principalParts_coordinates.choose y).1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (DFunLike.congr_fun hp z).trans (X.exists_principalParts_coordinates.choose_spec.1 z).symm

private theorem principalLeftCoordinates {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (b : X.B) :
    X.exists_principalParts_coordinates.choose
      (Ideal.Quotient.mk X.dividedSquare (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨h, hd⟩ := X.d_apply b
  let z : X.iOne.carrier := ⟨_, h⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  show e (q (X.inclusion .left b)) = _
  have hq : e (q z) = (0, X.d b) :=
    (X.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w ↦ ((0 : X.B), w)) hd.symm)
  have hr : e (q (X.inclusion .right b)) = (b, 0) :=
    X.exists_principalParts_coordinates.choose_spec.2.1 b
  rw [← hz, q.map_add, e.map_add, hq, hr]
  exact Prod.ext (zero_add _) (add_zero _)

private theorem coord (T : Cris S) (s : WalkingPair) (x : T.B) :
    T.exists_principalParts_coordinates.choose ((face T s).hom x) =
      (x, s.casesOn (T.d x) 0) := by
  refine (congrArg T.exists_principalParts_coordinates.choose
    (DFunLike.congr_fun (T.firstOrder_sections.choose_spec.2 s).choose_spec.1 x)).trans ?_
  cases s
  · exact principalLeftCoordinates T x
  · exact T.exists_principalParts_coordinates.choose_spec.2.1 x

private theorem aug (T : Cris S) (y : T.firstOrder.B) :
    T.firstOrder.augmentation y = T.augmentation (T.exists_principalParts_coordinates.choose y).1 :=
  (DFunLike.congr_fun T.firstOrder_sections.choose.over y).symm.trans
    (congrArg T.augmentation (principalProjection_coord T _ T.firstOrder_sections.choose_spec.1 y))

/-- The first-order comparison also respects the two splittings and
the augmentation. -/
theorem principal_equiv (p : S.R ≃+* S'.R) (q : X.B ≃+* Y.B)
    (hq : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers q.toRingHom)
    (ha : ∀ x, Y.augmentation (q x) = p (X.augmentation x))
    (τ : X.Omega →ₛₗ[q.toRingHom] Y.Omega) (ht : Function.Bijective τ)
    (hd : ∀ b, τ (X.d b) = Y.d (q b)) :
    ∃ g : X.firstOrder.B ≃+* Y.firstOrder.B,
      X.firstOrder.B.dividedPowers.IsDPMorphism Y.firstOrder.B.dividedPowers g.toRingHom ∧
      (∀ x, Y.firstOrder.augmentation (g x) = p (X.firstOrder.augmentation x)) ∧
      ∀ s b, g ((face X s).hom b) = (face Y s).hom (q b) := by
  obtain ⟨g, hg, hp⟩ := principalMap (X := X) (Y := Y) q.toRingHom hq τ
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  have hb : Function.Bijective g := by
    constructor
    · intro x y h
      have hh := (hg x).symm.trans ((congrArg e' h).trans (hg y))
      exact e.injective (Prod.ext (q.injective (congrArg Prod.fst hh)) (ht.1 (congrArg Prod.snd hh)))
    · intro y
      obtain ⟨a, ha⟩ := q.surjective (e' y).1
      obtain ⟨b, hb⟩ := ht.2 (e' y).2
      refine ⟨e.symm (a,b), e'.injective ((hg _).trans ?_)⟩
      change (q (e (e.symm (a,b))).1, τ (e (e.symm (a,b))).2) = e' y
      rw [e.apply_symm_apply]
      exact Prod.ext ha hb
  refine ⟨RingEquiv.ofBijective g hb, hp, ?_, ?_⟩
  · intro x
    exact (aug Y (g x)).trans ((congrArg Y.augmentation (congrArg Prod.fst (hg x))).trans
      ((ha _).trans (congrArg p (aug X x).symm)))
  · intro s b
    refine e'.injective ((hg _).trans (Eq.trans ?_ (coord Y s _).symm))
    rw [coord]
    cases s
    · exact Prod.ext rfl (hd b)
    · exact Prod.ext rfl τ.map_zero

end Parts
end Masullo.ADIV.FibreConnection
