module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Reduction
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-! Lemma I.1.6.4.2, p. 45. The comparison after reduction at h.
Polynomial lifts induce maps of the classical PD envelopes. A choice between
two such lifts in each block gives a cosimplicial homotopy. -/

noncomputable section
namespace Masullo.ADII.Affine.Comparison

open CategoryTheory SimplexCategory AlgebraicTopology
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']
variable (U : ToricPresentation e R) (V : ToricPresentation k R') (W : ToricPresentation l R'')

private def ev : P[e] →+* red(R) :=
  (Ideal.Quotient.mk _).comp U.ε.toRingHom

/-- Polynomial lift of a special fibre map. There is no Adams condition here. -/
private structure Lift (f : red(R) →+* red(R')) where
  hom : P[e] →ₐ[S] P[k]
  comm : ∀ p, f (ev U p) = ev V (hom p)

private def liftOfX (f : red(R) →+* red(R')) (g : P[e] →ₐ[S] P[k])
    (hg : ∀ i, f (ev U (MvPolynomial.X i)) = ev V (g (MvPolynomial.X i))) : Lift U V f where
  hom := g
  comm := by
    suffices he : f.comp (ev U) = (ev V).comp g.toRingHom from RingHom.congr_fun he
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · have hq (T : Type) [CommRing T] [Algebra S T] :
            Ideal.Quotient.mk (Ideal.span {algebraMap S T h}) (algebraMap S T Polynomial.X) = 1 := by
          apply sub_eq_zero.mp
          rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_one (algebraMap S T), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          ev, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hq, map_one]
    · exact hg

private def identityLift : Lift U U (RingHom.id _) := ⟨AlgHom.id S _, fun _ => rfl⟩

variable {U V W} {f : red(R) →+* red(R')} {g : red(R') →+* red(R'')}

private def compose (u : Lift U V f) (v : Lift V W g) : Lift U W (g.comp f) where
  hom := v.hom.comp u.hom
  comm p := (congrArg g (u.comm p)).trans (v.comm _)

section Envelopes
open Crystalline DividedPowers
variable (U V)

private def tower : System U.C := pdSystem U.specialEnvelope.object.dividedPowers

private theorem special_lift (T : DividedPowerRing.{0}) (p : P[e] →+* T)
    (hh : p (MvPolynomial.C h) = 0) (hp : ∀ x ∈ U.J, p x ∈ T.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ T, f.toRingHom.comp (algebraMap P[e] U.C) = p := by
  let A := trunc (CommAlgCat.of P[e] P[e]) 1
  have hker : level (parameter (CommAlgCat.of P[e] P[e])) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh
  let b : A →+* T := Ideal.Quotient.lift _ p hker
  have hb : b.comp (algebraMap P[e] A) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P[e] A)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    exact hp
  have hd : (botDPRing A).dividedPowers.IsDPMorphism T.dividedPowers b := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm <;> intro <;> simp
  let t := DPMorphism.mk' hd
  let E := U.specialEnvelope
  let y : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A)
      ((Ideal.map_bot (f := RingHom.id A)).le.trans (bot_le : ⊥ ≤ U.J.map (algebraMap P[e] A))))
      (IdealPair.Hom.ofDPMorphism t) :=
    ⟨IdealPair.Hom.ofRingHom b hc, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let f := ((E.homEquiv T t).symm y).val
  have hf : f.toRingHom.comp E.algebraMap.toRingHom = b := by
    have he := E.homEquiv_apply T t ((E.homEquiv T t).symm y)
    exact congrArg IdealPair.Hom.toRingHom (he.symm.trans
      (congrArg Subtype.val ((E.homEquiv T t).apply_symm_apply y)))
  exact ⟨f, (congrArg (fun u : A →+* T => u.comp (algebraMap P[e] A)) hf).trans hb⟩

private theorem special_parameter : algebraMap P[e] U.C (MvPolynomial.C h) = 0 := by
  let E := U.specialEnvelope
  change E.algebraMap.toRingHom (Ideal.Quotient.mk _ _) = 0
  apply (congrArg E.algebraMap.toRingHom _).trans (map_zero _)
  exact show (Ideal.Quotient.mk (level (parameter (CommAlgCat.of P[e] P[e])) 1) (MvPolynomial.C h)) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)

private theorem special_ideal (x : P[e]) (hx : x ∈ U.J) :
    algebraMap P[e] U.C x ∈ U.specialEnvelope.object.ideal :=
  U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))

private theorem specializedKernel {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {algebraMap S T h})).comp D.ε.toRingHom) =
      D.J ⊔ Ideal.span {algebraMap S P[n] h} := by
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  have hm : (Ideal.span {algebraMap S P[n] h}).map D.ε.toRingHom =
      Ideal.span {algebraMap S T h} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span ({x} : Set T)) (D.ε.commutes h)
  rw [← hm, Ideal.comap_map_of_surjective D.ε.toRingHom D.onto, sup_comm]
  rfl

private theorem envelope_lift (u : Lift U V f) :
    ∃ b : U.C →+* V.C, (∀ p, b (algebraMap P[e] U.C p) = algebraMap P[k] V.C (u.hom p)) ∧
      ∀ n, (tower U).level n ≤ ((tower V).level n).comap b := by
  let p := (algebraMap P[k] V.C).comp u.hom.toRingHom
  have hh : p (MvPolynomial.C h) = 0 := by
    change algebraMap P[k] V.C (u.hom (algebraMap S P[e] h)) = 0
    rw [u.hom.commutes]
    exact special_parameter V
  have hp (x : P[e]) (hx : x ∈ U.J) : p x ∈ V.specialEnvelope.object.ideal := by
    have hx' : ev U x = 0 :=
      (congrArg (Ideal.Quotient.mk _) (show U.ε x = 0 from RingHom.mem_ker.mp hx)).trans (map_zero _)
    have hv : u.hom x ∈ RingHom.ker (ev V) :=
      RingHom.mem_ker.mpr ((u.comm x).symm.trans (by rw [hx', map_zero]))
    rw [ev, specializedKernel V] at hv
    have hle : V.J ⊔ Ideal.span {algebraMap S P[k] h} ≤
        V.specialEnvelope.object.ideal.comap (algebraMap P[k] V.C) :=
      sup_le (special_ideal V) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        have hz : (0 : V.C) ∈ V.specialEnvelope.object.ideal := Ideal.zero_mem _
        exact (congrArg (fun z : V.C => z ∈ V.specialEnvelope.object.ideal)
          (special_parameter V)).mpr hz)))
    exact hle hv
  obtain ⟨b, hb⟩ := special_lift U V.specialEnvelope.object p hh hp
  exact ⟨b.toRingHom, RingHom.congr_fun hb, pd_le b.isDPMorphism⟩

private theorem integral_multiple {A : Type} [CommRing A] (x : ℚ ⊗[ℤ] A) :
    ∃ (n : ℕ), n ≠ 0 ∧ ∃ b : A, n • x = 1 ⊗ₜ[ℤ] b := by
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    refine ⟨t.den, t.den_nz, t.num • a, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 1
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm _ t, Rat.mul_den_eq_num]
  | add x y hx hy =>
    obtain ⟨n, hn, b, hb⟩ := hx
    obtain ⟨m, hm, c, hc⟩ := hy
    refine ⟨m*n, Nat.mul_ne_zero hm hn, m • b + n • c, ?_⟩
    rw [smul_add, mul_smul, hb, Nat.mul_comm m n, mul_smul, hc, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

private theorem fiber_multiple (x : U.C) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ p : P[e], n • x = algebraMap P[e] U.C p := by
  obtain ⟨ι, hi, hp⟩ := local_integral_fiber_embedding U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨n, hn, b, hb⟩ := integral_multiple (ι x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨n, hn, p, hi ((map_nsmul ι n x).trans (hb.trans (RingHom.congr_fun hp p).symm))⟩

private theorem fiber_torsionFree : IsAddTorsionFree U.C := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  refine ⟨fun n hn x y _ hxy => hi ?_⟩
  apply (smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0))
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg ι hxy

-- Clearing denominators in the rational polynomial fibre reduces this comparison to polynomials.
private theorem fiber_add_ext {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (f g : U.C →+ M) (hfg : ∀ p : P[e], f (algebraMap P[e] U.C p) = g (algebraMap P[e] U.C p))
    (x : U.C) : f x = g x := by
  obtain ⟨n, hn, p, hp⟩ := fiber_multiple U x
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  rw [← map_nsmul, ← map_nsmul, hp, hfg]

private theorem envelope_ext {b c : U.C →+* V.C}
    (he : ∀ p, b (algebraMap P[e] U.C p) = c (algebraMap P[e] U.C p)) : b = c := by
  let := fiber_torsionFree V
  exact RingHom.ext (fiber_add_ext U b.toAddMonoidHom c.toAddMonoidHom he)

end Envelopes

section Coordinates
variable (U V)

private def reduced : ModuleCat.{0} ℤ := specialize.obj (underlying.obj (coefficient U))

private def residueEquiv : (U.coeff ⧸ Ideal.span {algebraMap S U.coeff h}) ≃+* (tower U).limit :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  letI := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  (OrderRing.localD U.toPresentation poly).specialFiberEquiv.toRingEquiv

private def residue : U.coeff →+* (tower U).limit :=
  (residueEquiv U).toRingHom.comp (Ideal.Quotient.mk _)

private theorem baseMap (s : S) :
    (algebraMap Sh (coefficient U) (algebraMap S Sh s) : U.coeff) = algebraMap S U.coeff s := by
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S s) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ s).trans
      ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ s)))

private theorem smul_h (x : underlying.obj (coefficient U)) :
    (show U.coeff from (algebraMap S Sh h) • x) =
      algebraMap S U.coeff h * (show U.coeff from x) :=
  (Algebra.smul_def (algebraMap S Sh h) (show coefficient U from x)).trans
    (congrArg (fun z : U.coeff => z * (show U.coeff from x)) (baseMap U h))

/-- Paper: Theorem I.1.4.2.1, p. 39. Multiplication by h on a toric coefficient
ring is injective for the action of the completed base. -/
public theorem coefficient_regular (U : ToricPresentation e R) :
    IsSMulRegular (underlying.obj (coefficient U)) (algebraMap S Sh h) := by
  intro x y hxy
  exact (OrderRing.localD U.toPresentation poly).H_limit_regular
    ((smul_h U x).symm.trans (hxy.trans (smul_h U y)))

private theorem residue_zero (x : U.coeff) :
    residue U x = 0 ↔ ∃ y : U.coeff, algebraMap S U.coeff h * y = x := by
  change residueEquiv U (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (residueEquiv U).injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem exists_coordinates :
    ∃ E : reduced U ≃ₗ[ℤ] (tower U).limit, ∀ x : U.coeff,
      E (quotient (underlying.obj (coefficient U)) x) = residue U x := by
  let M := underlying.obj (coefficient U)
  let v : M →ₗ[ℤ] (tower U).limit := (residue U).toAddMonoidHom.toIntLinearMap
  let w := quotient M
  have he : LinearMap.ker v = LinearMap.ker w := by
    ext x
    change residue U x = 0 ↔ quotient M x = 0
    exact (residue_zero U x).trans ((exists_congr (fun y : M =>
      iff_of_eq (congrArg (fun z : M => z = x) (smul_h U y).symm))).trans ((quotient_exact M).2 x).symm)
  have hv : Function.Surjective (residue U) :=
    (residueEquiv U).surjective.comp Ideal.Quotient.mk_surjective
  have hv' : Function.Surjective v := hv
  let E := (w.quotKerEquivOfSurjective (quotient_exact M).1).symm.trans
    ((Submodule.quotEquivOfEq _ _ he.symm).trans (v.quotKerEquivOfSurjective hv'))
  refine ⟨E, fun x => ?_⟩
  change E (w x) = v x
  dsimp only [E, LinearEquiv.trans_apply]
  rw [w.quotKerEquivOfSurjective_symm_apply (quotient_exact M).1 x]
  rfl

private def coord : reduced U ≃ₗ[ℤ] (tower U).limit := (exists_coordinates U).choose

private theorem coord_quotient (x : U.coeff) :
    coord U (quotient (underlying.obj (coefficient U)) x) = residue U x :=
  (exists_coordinates U).choose_spec x

end Coordinates

section Action

private def action (u : Lift U V f) : reduced U ⟶ reduced V :=
  let b := (envelope_lift U V u).choose
  let hb := (envelope_lift U V u).choose_spec.2
  let B := (tower U).map (tower V) b id monotone_id hb
  ModuleCat.ofHom ((coord V).symm.toLinearMap.comp (B.toAddMonoidHom.toIntLinearMap.comp
    (coord U).toLinearMap))

private theorem action_map (u : Lift U V f) (b : U.C →+* V.C)
    (hb : ∀ p, b (algebraMap P[e] U.C p) = algebraMap P[k] V.C (u.hom p))
    (hl : ∀ n, (tower U).level n ≤ ((tower V).level n).comap b) (x : reduced U) :
    coord V (action u x) = (tower U).map (tower V) b id monotone_id hl (coord U x) := by
  have he := envelope_ext U V (b := b) (c := (envelope_lift U V u).choose)
    (fun p => (hb p).trans (((envelope_lift U V u).choose_spec.1 p).symm))
  subst b
  exact (coord V).apply_symm_apply _

private theorem action_level (u : Lift U V f) (n : ℕ) (x : reduced U) (p : U.C)
    (hp : (coord U x).val n = Ideal.Quotient.mk _ p) :
    (coord V (action u x)).val n = Ideal.Quotient.mk _ ((envelope_lift U V u).choose p) := by
  obtain ⟨hb, hl⟩ := (envelope_lift U V u).choose_spec
  rw [action_map u _ hb hl]
  change Ideal.quotientMap _ _ (hl n) ((coord U x).val n) = _
  rw [hp]
  rfl

private theorem action_comp {j : red(R) →+* red(R'')} (u : Lift U V f) (v : Lift V W g)
    (w : Lift U W j) (hcomp : v.hom.comp u.hom = w.hom) :
    action u ≫ action v = action w := by
  let a := (envelope_lift U V u).choose
  let b := (envelope_lift V W v).choose
  let c := (envelope_lift U W w).choose
  have he : b.comp a = c := by
    apply envelope_ext U W
    intro p
    have ha := (envelope_lift U V u).choose_spec.1 p
    have hb := (envelope_lift V W v).choose_spec.1 (u.hom p)
    have hc := (envelope_lift U W w).choose_spec.1 p
    exact (congrArg b ha).trans (hb.trans
      ((congrArg (algebraMap P[l] W.C) (DFunLike.congr_fun hcomp p)).trans hc.symm))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coord W).injective
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((coord U x).val n)
  exact (action_level v n _ _ (action_level u n x p hp.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun he p)).trans
      (action_level w n x p hp.symm).symm)

private theorem action_id (u : Lift U U (RingHom.id _)) (hu : u.hom = AlgHom.id S _) :
    action u = 𝟙 (reduced U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coord U).injective
  have he : (envelope_lift U U u).choose = RingHom.id U.C := by
    apply envelope_ext U U
    intro p
    exact ((envelope_lift U U u).choose_spec.1 p).trans
      (congrArg (algebraMap P[e] U.C) (DFunLike.congr_fun hu p))
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((coord U x).val n)
  exact (action_level u n x p hp.symm).trans
    ((congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun he p)).trans hp)

end Action

section Reduction
variable (U V)
attribute [local instance] jacksonBase

private theorem toric_rho_polynomial (p : P[e]) :
    let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
    Y.rho (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) = algebraMap P[e] U.C p := by
  intro Y
  obtain ⟨E, he⟩ := U.toPresentation.localRho_factors ⟨e, ⟨AlgEquiv.refl⟩⟩
  change U.toPresentation.localRho _ _ = _
  rw [he, RingHom.comp_apply]
  exact E.commutes p

private theorem rename_completed_polynomial
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom p) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p = toCompletion _
      (U.toAmbient.includeFraction U.J l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hl : (⟨g.localized l (algebraMap P[e] (U.toAmbient.Ef U.J l) p),
      g.maps_fraction l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)⟩ : V.toAmbient.Ef V.J l) =
      algebraMap P[k] _ (g.toRingHom p) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms l) (T := V.toAmbient.denoms l) (g.maps_denoms l) p
  rw [hp, g.completedMap_apply, hl, AlgHom.commutes, AlgHom.commutes]

/-- Naturality in Theorem I.1.4.2.1 determines the same map on the factorial limit as
the classical PD lift. Clearing denominators gives uniqueness on the envelope. -/
private theorem specialize_eq_action (u : Lift U V f) (φ : coefficient U ⟶ coefficient V)
    (a : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (ha : a.toRingHom = u.hom.toRingHom)
    (hφ : φ.hom.toRingHom = U.localCompletedMap V.toPresentation poly poly a) :
    specialize.map (underlying.map φ) = action u := by
  let c := CompletionPair.localPolynomial U.toPresentation poly
  let c' := CompletionPair.localPolynomial V.toPresentation poly
  let hg := U.local_map_H V.toPresentation poly poly a
  obtain ⟨b, hcomp, hl, hmap⟩ := c.specialFiberEquiv_natural c' a.completedMap hg
    (PresentationMap.completedMap_parameter _ _ _)
  have hb (p : P[e]) : b (algebraMap P[e] U.C p) = algebraMap P[k] V.C (u.hom p) := by
    let wp := algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p
    let ρ := (OrderRing.localD V.toPresentation poly).rho
    calc
      _ = b ((OrderRing.localD U.toPresentation poly).rho wp) :=
        congrArg b (toric_rho_polynomial U p).symm
      _ = ρ (a.completedMap wp) := RingHom.congr_fun hcomp wp
      _ = ρ (algebraMap P[k] _ (a.toRingHom p)) := congrArg ρ (rename_completed_polynomial U V a p)
      _ = algebraMap _ V.C (a.toRingHom p) := toric_rho_polynomial V _
      _ = _ := congrArg (algebraMap P[k] V.C) (RingHom.congr_fun ha p)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (quotient_exact (underlying.obj (coefficient U))).1 x
  apply (coord V).injective
  refine (congrArg (coord V) (quotient_natural (underlying.map φ) y)).trans ?_
  refine (coord_quotient V (φ y)).trans ?_
  refine (congrArg (residue V) (RingHom.congr_fun hφ y)).trans ?_
  refine (hmap y).symm.trans ?_
  exact (congrArg ((tower U).map (tower V) b id monotone_id hl)
    (coord_quotient U y).symm).trans (action_map u b hb hl _).symm

end Reduction

section Blocks

private def insertBlock {n : ℕ} (j : Fin (n+1)) : P[e] →ₐ[S] P[(n+1)*e] :=
  MvPolynomial.rename (fun i => finProdFinEquiv (j, i))

private theorem insertBlock_X {n : ℕ} (j : Fin (n+1)) (i : Fin e) :
    insertBlock j (MvPolynomial.X i) = MvPolynomial.X (finProdFinEquiv (j,i)) :=
  MvPolynomial.rename_X _ _

private theorem ev_insert (U : ToricPresentation e R) {n : ℕ} (j : Fin (n+1)) (p : P[e]) :
    ev (U.blocks n) (insertBlock j p) = ev U p := by
  have he : (U.blocks n).ε.comp (insertBlock j) = U.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, insertBlock_X, U.blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, Equiv.symm_apply_apply]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun he p)

private theorem block_ext {n m : ℕ} {a b : P[(n+1)*e] →ₐ[S] P[m]}
    (he : ∀ j : Fin (n+1), ∀ i : Fin e, a (MvPolynomial.X (finProdFinEquiv (j,i))) =
      b (MvPolynomial.X (finProdFinEquiv (j,i)))) : a = b := by
  apply MvPolynomial.algHom_ext
  intro x
  obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective x
  exact he j i

private def blocksLift {n : ℕ} (u : Fin (n+1) → Lift U V f) :
    Lift (U.blocks n) (V.blocks n) f :=
  liftOfX _ _ f (MvPolynomial.aeval (fun x =>
    let ji := finProdFinEquiv.symm x
    insertBlock ji.1 ((u ji.1).hom (MvPolynomial.X ji.2)))) (by
      intro x
      obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective x
      rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply, ev_insert,
        ← insertBlock_X, ev_insert, (u j).comm])

private theorem blocksLift_X {n : ℕ} (u : Fin (n+1) → Lift U V f) (j : Fin (n+1)) (i : Fin e) :
    (blocksLift u).hom (MvPolynomial.X (finProdFinEquiv (j,i))) =
      insertBlock j ((u j).hom (MvPolynomial.X i)) := by
  simp only [blocksLift, liftOfX, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

private theorem blocksLift_insert {n : ℕ} (u : Fin (n+1) → Lift U V f) (j : Fin (n+1)) (p : P[e]) :
    (blocksLift u).hom (insertBlock j p) = insertBlock j ((u j).hom p) := by
  have he : (blocksLift u).hom.comp (insertBlock j) = (insertBlock j).comp (u j).hom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, insertBlock_X, blocksLift_X, AlgHom.comp_apply]
  exact DFunLike.congr_fun he p

private def simplexLift (U : ToricPresentation e R) {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) :
    Lift (U.blocks n) (U.blocks m) (RingHom.id _) :=
  liftOfX _ _ _ (MvPolynomial.rename (ToricPresentation.blockIndex α)) (by
    intro i
    rw [MvPolynomial.rename_X]
    exact congrArg (Ideal.Quotient.mk _) (U.blockIndex_eval α i).symm)

private theorem simplexLift_X (U : ToricPresentation e R) {n m : ℕ} (α : Fin (n+1) → Fin (m+1))
    (j : Fin (n+1)) (i : Fin e) :
    (simplexLift U α).hom (MvPolynomial.X (finProdFinEquiv (j,i))) =
      MvPolynomial.X (finProdFinEquiv (α j,i)) := by
  simp only [simplexLift, liftOfX, MvPolynomial.rename_X, ToricPresentation.blockIndex,
    Equiv.symm_apply_apply]

private theorem simplexLift_insert (U : ToricPresentation e R) {n m : ℕ}
    (α : Fin (n+1) → Fin (m+1)) (j : Fin (n+1)) (p : P[e]) :
    (simplexLift U α).hom (insertBlock j p) = insertBlock (α j) p := by
  have he : (simplexLift U α).hom.comp (insertBlock j) = insertBlock (α j) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, insertBlock_X, simplexLift_X, insertBlock_X]
  exact DFunLike.congr_fun he p

end Blocks

section Homotopy

open Opposite SSet

private def diagram (U : ToricPresentation e R) : CosimplicialObject (ModuleCat.{0} ℤ) :=
  (finiteCech U ⋙ underlying) ⋙ specialize

private theorem diagram_map (U : ToricPresentation e R) {n m : SimplexCategory} (α : n ⟶ m) :
    (diagram U).map α = action (simplexLift U α.toOrderHom) := by
  let a := (U.blocks n.len).exists_rename (U.blocks m.len)
    (ToricPresentation.blockIndex α.toOrderHom) (U.blockIndex_eval α.toOrderHom)
  exact specialize_eq_action _ _ (simplexLift U α.toOrderHom) ((finiteCech U).map α)
    a.choose a.choose_spec rfl

/-- Each block can choose its own polynomial lift. Under any simplex map
the list of choices pulls back by ordinary precomposition. -/
private theorem action_natural {n m : SimplexCategory} (α : n ⟶ m)
    (u : Fin (m.len+1) → Lift U V f) :
    (diagram U).map α ≫ action (blocksLift u) =
      action (blocksLift (u ∘ α.toOrderHom)) ≫ (diagram V).map α := by
  rw [diagram_map, diagram_map]
  let w := compose (simplexLift U α.toOrderHom) (blocksLift u)
  refine (action_comp _ _ w rfl).trans (action_comp _ _ w ?_).symm
  apply block_ext
  intro j i
  change (simplexLift V α.toOrderHom).hom ((blocksLift _).hom _) =
    (blocksLift u).hom ((simplexLift U α.toOrderHom).hom _)
  rw [blocksLift_X, simplexLift_insert, simplexLift_X, blocksLift_X]
  rfl

private def onDiagram (u : Lift U V f) : diagram U ⟶ diagram V where
  app n := action (blocksLift (fun _ : Fin (n.len+1) => u))
  naturality {_ _} α := action_natural α (fun _ => u)

private def roundTrip {g : red(R') →+* red(R)} (u : Lift U V f) (v : Lift V U g)
    (hgf : Function.LeftInverse g f) : Lift U U (RingHom.id _) where
  hom := v.hom.comp u.hom
  comm p := (hgf _).symm.trans ((compose u v).comm p)

private theorem roundTrip_app {g : red(R') →+* red(R)} (u : Lift U V f) (v : Lift V U g)
    (hgf : Function.LeftInverse g f) (n : SimplexCategory) :
    (onDiagram (roundTrip u v hgf)).app n = (onDiagram u ≫ onDiagram v).app n := by
  symm
  apply action_comp
  apply block_ext
  intro j i
  rw [AlgHom.comp_apply, blocksLift_X, blocksLift_insert, blocksLift_X]
  rfl

private theorem identity_app (U : ToricPresentation e R) (n : SimplexCategory) :
    (onDiagram (identityLift U)).app n = 𝟙 ((diagram U).obj n) := by
  apply action_id
  apply block_ext
  intro j i
  rw [blocksLift_X]
  exact insertBlock_X j i

/-- The simplex assigns a vertex to each block. Use the composite lift
at vertex zero and the identity lift at vertex one. Both cover the identity
on the special fibre, so this mixed substitution extends to the PD envelope. -/
private def interpolate (w : Lift U U (RingHom.id _)) (n : SimplexCategory)
    (a : (Δ[1] : SSet.{0}).obj (op n)) : (diagram U).obj n ⟶ (diagram U).obj n :=
  action (blocksLift (fun j : Fin (n.len+1) =>
    if (stdSimplex.objEquiv a).toOrderHom j = 0 then w else identityLift U))

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat ℤ)

private theorem homotopy {g : red(R') →+* red(R)} (u : Lift U V f) (v : Lift V U g)
    (hgf : Function.LeftInverse g f) :
    Nonempty (Homotopy ((Alt).map (onDiagram u) ≫ (Alt).map (onDiagram v)) (𝟙 _)) := by
  let w := roundTrip u v hgf
  rw [← Functor.map_comp, ← (Alt).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨interpolate w, ?_, ?_, ?_⟩
  · intro n m α a
    exact action_natural α (fun j : Fin (m.len+1) =>
      if (stdSimplex.objEquiv a).toOrderHom j = 0 then w else identityLift U)
  · intro n
    refine Eq.trans ?_ (roundTrip_app u v hgf n)
    change action (blocksLift (fun _ : Fin (n.len+1) =>
      if (0 : Fin 2) = 0 then w else identityLift U)) = _
    rfl
  · intro n
    refine Eq.trans ?_ (identity_app U n)
    change action (blocksLift (fun _ : Fin (n.len+1) =>
      if (1 : Fin 2) = 0 then w else identityLift U)) = _
    simp only [ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
    rfl

private theorem exists_lift (U : ToricPresentation e R) (V : ToricPresentation k R')
    (f : red(R) →+* red(R')) : Nonempty (Lift U V f) := by
  have hs : Function.Surjective (ev V) := Ideal.Quotient.mk_surjective.comp V.onto
  choose p hp using fun i : Fin e => hs (f (ev U (MvPolynomial.X i)))
  refine ⟨liftOfX U V f (MvPolynomial.aeval p) (fun i => ?_)⟩
  rw [MvPolynomial.aeval_X, hp]

private theorem quasiIso_onDiagram (u : Lift U V f) (hf : Function.Bijective f) :
    QuasiIso ((Alt).map (onDiagram u)) := by
  let φ := RingEquiv.ofBijective f hf
  obtain ⟨v⟩ := exists_lift V U φ.symm.toRingHom
  obtain ⟨h₁⟩ := homotopy u v φ.symm_apply_apply
  obtain ⟨h₂⟩ := homotopy v u φ.apply_symm_apply
  let E : HomotopyEquiv _ _ :=
    ⟨(Alt).map (onDiagram u), (Alt).map (onDiagram v), h₁, h₂⟩
  exact E.quasiIso_hom

private theorem reduction_substitution (U : ToricPresentation e R) (V : ToricPresentation k R')
    (u : Lift U V f) (v : Fin e → Fin k) (hu : u.hom = MvPolynomial.rename v)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    Functor.whiskerRight (Functor.whiskerRight (substitution U V f v hv) underlying) specialize =
      onDiagram u := by
  apply NatTrans.ext
  funext n
  obtain ⟨a, ha, hφ⟩ := substitution_spec U V f v hv n
  apply specialize_eq_action _ _ (blocksLift (fun _ : Fin (n.len+1) => u))
    ((substitution U V f v hv).app n) a _ hφ
  refine ha.trans (congrArg AlgHom.toRingHom ?_)
  apply block_ext
  intro j i
  rw [blocksLift_X, hu, MvPolynomial.rename_X, MvPolynomial.rename_X, insertBlock_X,
    Equiv.symm_apply_apply]

/-- Paper: Lemma I.1.6.4.2, p. 45. After reduction at h, a substitution
covering an isomorphism is a quasi-isomorphism on the alternating complexes.
A polynomial lift of the inverse suffices, even for repeated labels. -/
public theorem quasiIso_reduced_substitution (U : ToricPresentation e R) (V : ToricPresentation k R')
    (f : red(R) →+* red(R')) (hf : Function.Bijective f) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    QuasiIso ((Alt).map (Functor.whiskerRight
      (Functor.whiskerRight (substitution U V f v hv) underlying) specialize)) := by
  let u := liftOfX U V f (MvPolynomial.rename v) (fun i => by
    rw [MvPolynomial.rename_X]
    exact hv i)
  rw [reduction_substitution U V u v rfl hv]
  exact quasiIso_onDiagram u hf

end Homotopy

end Masullo.ADII.Affine.Comparison
