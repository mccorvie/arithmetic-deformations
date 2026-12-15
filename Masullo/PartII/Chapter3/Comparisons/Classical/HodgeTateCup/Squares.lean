module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.DeltaRing.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The marking acts through degree zero. At 2 the delta structure on the
integral diagram supplies a primitive for the square of a divided difference. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation:max "ι" n:arg => ModuleCat.Hom.hom (homologyι (K) n)
local notation "sq" => cup E (rfl : 1+1 = 2)

section Action

private theorem mark_map {i j : ℕ} (θ : ⦋i⦌ ⟶ ⦋j⦌) (y : Y) :
    ((E).map θ).hom ((m i) y) = (m j) y := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective ((m i) y)
  rw [← hx]
  exact ((D.compatible θ).2 y x hx.symm).symm

private theorem interval_id (n : ℕ) :
    SimplexCategory.subinterval 0 n (Nat.zero_add n).le = 𝟙 ⦋n⦌ := by
  ext v : 3
  exact Fin.ext rfl

theorem structure_cup (n : ℕ) (y : Y) (a : H n) :
    cup E (Nat.zero_add n) (structureMap D y) a = markedAction D n y a := by
  obtain ⟨x,hx⟩ := representative E n a
  have h := cup_apply E (Nat.zero_add n) (structureMap D y) a ((m 0) y) x
    (structureMap_apply D y) hx
  unfold aw at h
  erw [mark_map, interval_id, CategoryTheory.Functor.map_id] at h
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  exact h.trans (markedAction_apply D n y a x hx).symm

theorem cup_structure (n : ℕ) (a : H n) (y : Y) :
    cup E (Nat.add_zero n) a (structureMap D y) = markedAction D n y a := by
  obtain ⟨x,hx⟩ := representative E n a
  have h := cup_apply E (Nat.add_zero n) a (structureMap D y) x ((m 0) y) hx
    (structureMap_apply D y)
  unfold aw at h
  erw [mark_map, interval_id, CategoryTheory.Functor.map_id, mul_comm] at h
  apply (ModuleCat.mono_iff_injective ((K).homologyι n)).mp inferInstance
  exact h.trans (markedAction_apply D n y a x hx).symm

theorem cup_action_left {i j n : ℕ} (h : i+j = n) (y : Y) (a : H i) (b : H j) :
    cup E h (markedAction D i y a) b = markedAction D n y (cup E h a b) := by
  rw [← structure_cup, cup_assoc E (Nat.zero_add i) h h, structure_cup]

theorem cup_action_right {i j n : ℕ} (h : i+j = n) (y : Y) (a : H i) (b : H j) :
    cup E h a (markedAction D j y b) = markedAction D n y (cup E h a b) := by
  rw [← structure_cup, ← cup_assoc E (Nat.add_zero i) (Nat.zero_add j) h,
    cup_structure, cup_action_left]

end Action

section Square

open TauCeti

/-- At 2 apply the delta addition formula to the two short edges, whose
sum is the long edge. This computation is made before reducing modulo J. -/
theorem delta_primitive (hp : p.val = 2) (b : U 1)
    (hb : diagonalDifferential D.algebras 1 b = 0) :
    diagonalDifferential D.algebras 1 ((D.point ⦋1⦌).delta.delta b) =
      aw D.algebras (rfl : 1+1 = 2) b b := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := (D.point ⦋2⦌).delta
  have e (i : Fin 3) :
      (D.algebras.map (SimplexCategory.δ i)).hom ((D.point ⦋1⦌).delta.delta b) =
        DeltaRing.delta p.val ((D.algebras.map (SimplexCategory.δ i)).hom b) :=
    (D.compatible (SimplexCategory.δ i)).1 b
  rw [differential_one, e, e, e, cocycle_one D.algebras b hb, DeltaRing.delta_add,
    show DeltaRing.addCorrection p.val = @DeltaRing.addCorrection 2 (U 2) _ by rw [hp],
    DeltaRing.addCorrection_two, aw_edges]
  ring

variable (G p) in
private theorem two_unit (hp : p.val ≠ 2) : IsUnit (2 : C) := by
  let L := Ideal.span {(p.val : A)} ⊔ G.I
  let T := AdicCompletion L A
  let f := algebraMap A T
  have : IsAdicComplete (L.map f) T :=
    (IsAdicComplete.map_algebraMap_iff L T).mpr (AdicCompletion.isAdicComplete
      ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg))
  have hm : (p.val : T) ∈ L.map f := by
    rw [← map_natCast f]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hu := TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson
    (IsAdicComplete.le_jacobson (L.map f) hm) ((Nat.coprime_primes p.property Nat.prime_two).mpr hp)
  simpa only [map_natCast, Nat.cast_ofNat, map_ofNat] using
    (hu.map (completedBaseEquiv G p).symm).map (Ideal.Quotient.mk J)

private theorem odd_square (hp : p.val ≠ 2) (a : H 1) : sq a a = 0 := by
  apply (two_unit G p hp).smul_eq_zero.mp
  rw [two_smul, cup_skew]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The Bockstein of any function has
square zero on every marked diagram, also at the prime two. -/
theorem beta_square (y : Y) : sq (beta D y) (beta D y) = 0 := by
  by_cases hp : p.val = 2
  · obtain ⟨_,b,_,_,hb,h⟩ := divided_lift J D.algebras _ (equation N p)
      (markedGenerator_regular D) 0 (structureMap D y)
    have hi : Function.Injective (ι 2) := (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hi
    rw [beta_eq, fibre_cup_apply J D.algebras _ _ _ b b h h, map_zero, fibreProjection_apply,
      ← delta_primitive D hp b hb]
    exact (fibreClass_eq_zero_iff J D.algebras 1 _).mpr ⟨_, rfl⟩
  exact odd_square D hp _

end Square

section Completion

private def squareMap : H 1 →+ H 2 where
  toFun a := sq a a
  map_zero' := by rw [map_zero]
  map_add' a b := by
    simp only [map_add, LinearMap.add_apply]
    have e := cup_skew E a b
    rw [eq_neg_of_add_eq_zero_left e]
    abel

private theorem square_smul (s : C) (a : H 1) :
    squareMap D (s • a) = s • s • squareMap D a := by
  change sq (s • a) (s • a) = s • s • sq a a
  simp only [map_smul, LinearMap.smul_apply]

private theorem square_symbol (t x : R) :
    squareMap D (markedAction D 1 (pullbackCoordinate G R p t)
      (beta D (pullbackCoordinate G R p x))) = 0 := by
  change sq _ _ = 0
  rw [cup_action_left, cup_action_right, beta_square, map_zero, map_zero]

local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion P (C ⊗[A₀] Ω)

private theorem square_algebraic :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ z : C ⊗[A₀] Ω, squareMap D (oriented D (AdicCompletion.of P _ z)) = 0 := by
  let := (completedResidue G p).toAlgebra
  let f := (oriented D).comp (AdicCompletion.of P (C ⊗[A₀] Ω))
  refine algebraic_ext (fun c w => c • c • w) ((squareMap D).comp f.toAddMonoidHom) 0
    (fun c w => ?_) (fun c w => ?_) (fun t x => ?_)
  · change squareMap D (f (c • w)) = c • c • squareMap D (f w)
    rw [map_smul, square_smul]
  · simp only [AddMonoidHom.zero_apply, smul_zero]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, f,
      LinearMap.comp_apply, oriented_apply, square_symbol, AddMonoidHom.zero_apply]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The square vanishes on the image of
completed one-forms. At 2 the square is additive and killed by 2, so a
single approximation modulo 2 suffices without any separation of H². -/
theorem oriented_square :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ w : W, sq (oriented D w) (oriented D w) = 0 := by
  let := (completedResidue G p).toAlgebra
  intro w
  by_cases hp : p.val = 2
  · obtain ⟨z,v,hv⟩ := approximate (p.val : C) w 1
    rw [pow_one] at hv
    have htwo (a : H 1) : (p.val : C) • squareMap D a = 0 := by
      rw [show (p.val : C) = 2 by rw [hp, Nat.cast_ofNat], two_smul]
      exact cup_skew E a a
    change squareMap D (oriented D w) = 0
    rw [sub_eq_iff_eq_add'.mp hv, map_add, map_add, square_algebraic, zero_add,
      map_smul, square_smul, htwo, smul_zero]
  exact odd_square D hp _

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. On an Adams diagonal, degree one
is spanned by the completed comparison, hence every one-class squares
to zero, even over the residue ring at 2. -/
theorem cup_square (hD : D.IsAdamsDiagonal) (a : H 1) : sq a a = 0 := by
  let := (completedResidue G p).toAlgebra
  have hs := (comparison_iff D).2.mp (comparison_bijective D hD).2
  obtain ⟨w,rfl⟩ := hs a
  exact oriented_square D w

end Completion

end Masullo.ADIV.PrimeComparison.HodgeTateCup
