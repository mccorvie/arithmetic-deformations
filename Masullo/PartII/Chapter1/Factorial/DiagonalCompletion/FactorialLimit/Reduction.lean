module

public import Masullo.Foundations.Completion.Colon
public import Mathlib.Data.PNat.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.Foundations.Completion.Cofinal
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Passing reduction through the factorial limit

Complete (2026-12-13), II.1.5.3.1, pp. 153–154, `2:prop:new-h`.
The inverse limits are compatible families. We apply the colon criterion from
`Masullo.System` at the explicit deeper level r+s. The zero ideal is handled
independently, without a regularity or colon condition on zero.
-/

public section
noncomputable section

namespace Masullo.ADIV.FactorialLimit

section Powers
variable {F : Type*} [CommRing F] (J : ℕ+ → Ideal F)

/-- Positive levels, with the family coordinate n representing the quotient at n+1. -/
@[expose] def system (hJ : Antitone J) : Masullo.System F where
  level n := J n.succPNat
  anti := hJ.comp_monotone Nat.succPNat_mono

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. Iterate the cost of one order
per division to obtain (II.1.5.3.1) at all positive exponents. -/
theorem colon_powers (h : F) (hc : ∀ r : ℕ+, ∀ x : F, h * x ∈ J (r + 1) → x ∈ J r)
    (r s : ℕ+) (x : F) (hx : h ^ s.val * x ∈ J (r + s)) : x ∈ J r := by
  induction s with
  | one => exact hc r x (by simpa only [PNat.val_ofNat, pow_one] using hx)
  | succ s ih =>
    apply ih
    apply hc (r + s)
    rw [← mul_assoc, ← pow_succ', add_assoc]
    exact hx

/-- The exact shift of the manuscript implies the cofinal colon criterion
for the scalar hˢ. No inclusion of a whole level in hˢF is needed. -/
theorem power_shrinks (hJ : Antitone J) (h : F) (s : ℕ+)
    (hc : ∀ r : ℕ+, ∀ x : F, h ^ s.val * x ∈ J (r + s) → x ∈ J r) :
    (system J hJ).ColonShrinks (h ^ s.val) := by
  intro n
  refine ⟨n + s.val, Nat.le_add_right _ _, fun x hx => hc n.succPNat x ?_⟩
  have he : n.succPNat + s = (n + s.val).succPNat := PNat.eq (Nat.succ_add _ _)
  rw [he]
  exact hx

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The one-step bound alone implies
that h is regular on the inverse limit, even without assuming regularity on F. -/
theorem regular (hJ : Antitone J) (h : F)
    (hc : ∀ r : ℕ+, ∀ x : F, h * x ∈ J (r + 1) → x ∈ J r) :
    IsLeftRegular ((system J hJ).of h) :=
  (system J hJ).regular_of_colonShrinks h fun n => ⟨n + 1, Nat.le_succ n, hc n.succPNat⟩

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The ring isomorphism in
(II.1.5.3.2) for a fixed positive exponent and an element of F. -/
def powerEquiv (hJ : Antitone J) (h : F) (s : ℕ+)
    (hc : ∀ r : ℕ+, ∀ x : F, h ^ s.val * x ∈ J (r + s) → x ∈ J r) :
    (system J hJ).limit ⧸ Ideal.span {(system J hJ).of h ^ s.val} ≃+*
      ((system J hJ).addIdeal (Ideal.span {h ^ s.val})).limit :=
  (Ideal.quotEquivOfEq (by rw [map_pow (system J hJ).of h s.val] :
    Ideal.span {(system J hJ).of h ^ s.val} = Ideal.span {(system J hJ).of (h ^ s.val)})).trans
      ((system J hJ).quotientAddIdealEquiv _ (power_shrinks J hJ h s hc))

/-- The class of any compatible family, at every order, is reduced by
the quotient homomorphism at that same order. -/
theorem powerEquiv_apply (hJ : Antitone J) (h : F) (s : ℕ+)
    (hc : ∀ r : ℕ+, ∀ x : F, h ^ s.val * x ∈ J (r + s) → x ∈ J r)
    (x : (system J hJ).limit) (n : ℕ) :
    (powerEquiv J hJ h s hc (Ideal.Quotient.mk _ x)).val n =
      Ideal.Quotient.factor (show J n.succPNat ≤ J n.succPNat ⊔ Ideal.span {h ^ s.val}
        from le_sup_left) (x.val n) := by
  rw [powerEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    Masullo.System.quotientAddIdealEquiv_mk]
  exact (system J hJ).addIdealMap_apply _ x n

end Powers

section Ideals
variable {F : Type*} [CommRing F] (T : Masullo.System F)

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. For I = 0 the kernel of levelwise
reduction is zero for every system, with no assumption on its levels. -/
theorem ker_zero : RingHom.ker (T.addIdealMap ⊥) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Ideal.mem_bot]
  apply Subtype.ext
  funext n
  have h : (T.addIdealMap ⊥ x).val n = 0 :=
    congrArg (fun y : (T.addIdeal ⊥).limit => y.val n) (RingHom.mem_ker.mp hx)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [T.addIdealMap_apply, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Masullo.System.addIdeal_level, sup_bot_eq] at h
  exact hb.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- The natural reduction isomorphism for a zero or principal ideal, using
the extended ideal in the limit. -/
def idealEquiv (L : Ideal F) (hL : L = ⊥ ∨ ∃ c, L = Ideal.span {c} ∧ T.ColonShrinks c) :
    T.limit ⧸ L.map T.of ≃+* (T.addIdeal L).limit := by
  have he : L.map T.of = RingHom.ker (T.addIdealMap L) := by
    rcases hL with rfl | ⟨c, rfl, hc⟩
    · rw [Ideal.map_bot, ker_zero]
    · rw [Ideal.map_span, Set.image_singleton, T.ker_addIdealMap_span c hc]
  exact (Ideal.quotEquivOfEq he).trans
    (RingHom.quotientKerEquivOfSurjective (T.addIdealMap_surjective L))

/-- The underlying map of the quotient comparison is the reduction of families. -/
theorem idealEquiv_mk (L : Ideal F) (hL : L = ⊥ ∨ ∃ c, L = Ideal.span {c} ∧ T.ColonShrinks c)
    (x : T.limit) : idealEquiv T L hL (Ideal.Quotient.mk _ x) = T.addIdealMap L x := by
  rw [idealEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. Reduction at zero still gives the
defining limit, here written with level ideals Gᵣ + 0. -/
def zeroEquiv : T.limit ⧸ (⊥ : Ideal T.limit) ≃+* (T.addIdeal ⊥).limit :=
  (Ideal.quotEquivOfEq (show (⊥ : Ideal F).map T.of = ⊥ from Ideal.map_bot).symm).trans
    (idealEquiv T ⊥ (.inl rfl))

/-- Projection formula at zero, independent of any generator. -/
theorem zeroEquiv_apply (x : T.limit) (n : ℕ) :
    (zeroEquiv T (Ideal.Quotient.mk _ x)).val n =
      Ideal.Quotient.factor (show T.level n ≤ T.level n ⊔ ⊥ from le_sup_left) (x.val n) := by
  rw [zeroEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, idealEquiv_mk]
  exact T.addIdealMap_apply _ x n

end Ideals

section Scalars

open CategoryTheory CochainComplex.DerivedExtensionScalars
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A F : Type u} [CommRing A] [CommRing F] [Algebra A F]
  (T : Masullo.System F) (I : Ideal A)
local notation "L" => I.map (algebraMap A F)
local notation "D" => T.limit
local notation "B" => Masullo.System.limit (T.addIdeal L)

/-- The two base cases for reduction. In the regular case only a colon
bound in F is imposed. The kernel on the inverse limit is a conclusion. -/
@[expose] def ReductionHypotheses : Prop :=
  I = ⊥ ∨ ∃ c : A, IsLeftRegular c ∧ I = Ideal.span {c} ∧ T.ColonShrinks (algebraMap A F c)

/-- A fixed power of a regular base element satisfies the hypotheses
as soon as the corresponding shift bound holds in F. -/
theorem hypotheses_power (J : ℕ+ → Ideal F) (hJ : Antitone J) (h : A)
    (hh : IsLeftRegular h) (s : ℕ+)
    (hc : ∀ r : ℕ+, ∀ x : F, algebraMap A F h ^ s.val * x ∈ J (r + s) → x ∈ J r) :
    ReductionHypotheses (system J hJ) (Ideal.span {h ^ s.val}) :=
  Or.inr ⟨h ^ s.val, hh.pow _, rfl, by rw [map_pow]; exact power_shrinks J hJ _ s hc⟩

/-- Scalar action through the constant residues on the original tower. -/
@[expose, instance_reducible] def limitAlgebra (A : Type u) [CommRing A] [Algebra A F] : Algebra A D :=
  (T.of.comp (algebraMap A F)).toAlgebra

/-- The action of A/I on the limit of the reduced levels is via constant residues. -/
@[expose, instance_reducible] def reducedAlgebra : Algebra (A ⧸ I) B :=
  (Ideal.Quotient.lift I ((T.addIdeal L).of.comp (algebraMap A F)) fun a ha => by
    apply Subtype.ext
    funext n
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha))).toAlgebra

section
private theorem mapped_hypotheses (hi : ReductionHypotheses T I) :
    L = ⊥ ∨ ∃ c, L = Ideal.span {c} ∧ T.ColonShrinks c := by
  rcases hi with rfl | ⟨c, _, rfl, hc⟩
  · exact Or.inl Ideal.map_bot
  · exact Or.inr ⟨_, by rw [Ideal.map_span, Set.image_singleton], hc⟩
end

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The quotient comparison as an
A/I-algebra isomorphism. Here I may itself be a positive power. -/
def quotientEquiv (hi : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T I
    (D ⧸ I.map (algebraMap A D)) ≃ₐ[A ⧸ I] B := by
  letI := limitAlgebra T A
  letI := reducedAlgebra T I
  have he : I.map (algebraMap A D) = (L).map T.of := (Ideal.map_map _ _).symm
  refine AlgEquiv.ofCommutes ((Ideal.quotEquivOfEq he).trans
    (idealEquiv T L (mapped_hypotheses T I hi))) ?_
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change idealEquiv T L (mapped_hypotheses T I hi) (Ideal.quotEquivOfEq he
    (Ideal.Quotient.mk _ (T.of (algebraMap A F a)))) = (T.addIdeal L).of (algebraMap A F a)
  rw [Ideal.quotEquivOfEq_mk, idealEquiv_mk, Masullo.System.addIdealMap_of]

/-- Coordinate formula for the A/I-algebra comparison. -/
theorem quotientEquiv_apply (hi : ReductionHypotheses T I) (x : D) (n : ℕ) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T I
    (quotientEquiv T I hi (Ideal.Quotient.mk _ x)).val n =
      Ideal.Quotient.factor (show T.level n ≤ T.level n ⊔ L from le_sup_left) (x.val n) := by
  let := limitAlgebra T A
  let := reducedAlgebra T I
  have he : I.map (algebraMap A D) = (L).map T.of := (Ideal.map_map _ _).symm
  change (idealEquiv T L (mapped_hypotheses T I hi)
    (Ideal.quotEquivOfEq he (Ideal.Quotient.mk _ x))).val n = _
  rw [Ideal.quotEquivOfEq_mk, idealEquiv_mk]
  exact T.addIdealMap_apply _ x n

/-- Ordinary base change to the limit of the reduced levels. -/
def tensorEquiv (hi : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T I
    ((A ⧸ I) ⊗[A] D) ≃ₐ[A ⧸ I] B :=
  letI := limitAlgebra T A
  letI := reducedAlgebra T I
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I).symm.trans (quotientEquiv T I hi)

/-- The comparison on 1 ⊗ x at each order reduces x at that order. -/
theorem tensorEquiv_apply (hi : ReductionHypotheses T I) (x : D) (n : ℕ) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T I
    (tensorEquiv T I hi (1 ⊗ₜ[A] x)).val n =
      Ideal.Quotient.factor (show T.level n ≤ T.level n ⊔ L from le_sup_left) (x.val n) := by
  let := limitAlgebra T A
  let := reducedAlgebra T I
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I
  exact (congrArg (fun y => (quotientEquiv T I hi y).val n)
    (e.symm_apply_apply (Ideal.Quotient.mk _ x))).trans (quotientEquiv_apply T I hi x n)

section

private theorem single_regular (M : ModuleCat.{u} A)
    {c : A} (hc : IsSMulRegular M c) (i : ℤ) :
    IsSMulRegular (((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M).X i) c := by
  by_cases hi : i = 0
  · subst i
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
    exact (e.toLinearEquiv.isSMulRegular_congr c).mpr hc
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem comparison_zero (hI : I = ⊥) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app K) := by
  have hf : (Ideal.Quotient.mk I).Flat := RingHom.Flat.of_bijective
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
      Ideal.Quotient.mk_surjective⟩
  let q := Ideal.Quotient.mk I
  let W := totalDerivedExtensionScalars.{u,u,0} q
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{u,u,u} q).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have : (ModuleCat.extendScalars.{u,u,u} q).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} q) := by
    intro Y Z g hg
    have : QuasiIso g := hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars q))
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts W.functor W.comparison hinv
  exact NatIso.isIso_app_of_isIso _ _

end

/-- Paper: Complete Proposition II.1.5.3.1, pp. 153–154. The canonical comparison from
derived to ordinary base change of the inverse limit is invertible, including
the zero ideal and every regular power satisfying the colon criterion. -/
theorem derived_discrete (hi : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D))) := by
  let := limitAlgebra T A
  rcases hi with hI | ⟨c, hc, hI, hcol⟩
  · exact comparison_zero I hI _
  · have hreg : IsSMulRegular D c := by
      intro x y hxy
      apply T.regular_of_colonShrinks _ hcol
      simp only [Algebra.smul_def] at hxy
      exact hxy
    exact PrimeComparison.isIso_quotientComparison_of_regular I c hI
      (isLeftRegular_iff_isRegular.mp hc) _ (single_regular (ModuleCat.of A D) hreg)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The derived object is the limit of
the ordinary reduced levels in degree zero. The isomorphism uses the canonical
comparison and the algebra map computed by `tensorEquiv_apply`. -/
def derivedEquiv (hi : ReductionHypotheses T I) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T I
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj (ModuleCat.of (A ⧸ I) B) := by
  letI := limitAlgebra T A
  letI := reducedAlgebra T I
  let W := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  let M := ModuleCat.of A D
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  let U := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
  have : IsIso (W.comparison.app K) := derived_discrete T I hi
  let d : U.obj M ≅ ModuleCat.of (A ⧸ I) B :=
    (tensorEquiv T I hi).toLinearEquiv.toModuleIso
  let i := (HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.up ℤ) 0).app M
  exact asIso (W.comparison.app K) ≪≫ DerivedCategory.Q.mapIso i ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ I)) 0).mapIso d

section Naturality
variable {F' : Type u} [CommRing F'] [Algebra A F'] (U : Masullo.System F')
  (φ : F →ₐ[A] F')
local notation "L'" => I.map (algebraMap A F')
local notation "B'" => Masullo.System.limit (U.addIdeal L')

/-- A level-preserving algebra map acts on compatible families by the
induced maps on quotients. -/
def limitMap (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    D →ₐ[A] U.limit :=
  letI := limitAlgebra T A
  letI := limitAlgebra U A
  { T.map U φ.toRingHom id monotone_id hφ with
    commutes' := fun a => (T.map_of U φ.toRingHom id monotone_id hφ (algebraMap A F a)).trans
      (congrArg U.of (φ.commutes a)) }

/-- The substitution is computed on the given coordinate. -/
theorem limitMap_apply (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom)
    (x : D) (n : ℕ) :
    (limitMap T U φ hφ x).val n = Ideal.quotientMap _ φ.toRingHom (hφ n) (x.val n) := by rfl

/-- A substitution respects the levels after adding an extended ideal. -/
theorem map_level_sup (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom) (n : ℕ) :
    (T.addIdeal L).level n ≤ ((U.addIdeal L').level n).comap φ.toRingHom := by
  rw [Ideal.map_le_iff_le_comap.symm, Masullo.System.addIdeal_level,
    Masullo.System.addIdeal_level, Ideal.map_sup, Ideal.map_map,
    show φ.toRingHom.comp (algebraMap A F) = algebraMap A F' from φ.comp_algebraMap]
  exact sup_le_sup (Ideal.map_le_iff_le_comap.mpr (hφ n)) le_rfl

/-- The levelwise map after reduction, over the quotient base. -/
def reducedMap (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom) :
    letI := reducedAlgebra T I
    letI := reducedAlgebra U I
    B →ₐ[A ⧸ I] B' := by
  letI := reducedAlgebra T I
  letI := reducedAlgebra U I
  let h := map_level_sup T I U φ hφ
  refine { (T.addIdeal L).map (U.addIdeal L') φ.toRingHom id monotone_id h with
    commutes' := ?_ }
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ((T.addIdeal L).map_of (U.addIdeal L') φ.toRingHom id monotone_id h
    (algebraMap A F a)).trans (congrArg (U.addIdeal L').of (φ.commutes a))

/-- The reduced substitution uses precisely the maps of the reduced levels. -/
theorem reducedMap_apply (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom)
    (x : B) (n : ℕ) :
    (reducedMap T I U φ hφ x).val n =
      Ideal.quotientMap _ φ.toRingHom (map_level_sup T I U φ hφ n) (x.val n) := by rfl

/-- Naturality of the reduction isomorphism, evaluated on quotient classes. -/
theorem quotientEquiv_natural (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom)
    (ht : ReductionHypotheses T I) (hu : ReductionHypotheses U I) (x : D) :
    quotientEquiv U I hu (Ideal.Quotient.mk _ (limitMap T U φ hφ x)) =
      reducedMap T I U φ hφ (quotientEquiv T I ht (Ideal.Quotient.mk _ x)) := by
  apply Subtype.ext
  funext n
  rw [quotientEquiv_apply, limitMap_apply, reducedMap_apply, quotientEquiv_apply]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hb]
  rfl

section

private theorem tensor_square (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom)
    (ht : ReductionHypotheses T I) (hu : ReductionHypotheses U I) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    letI := reducedAlgebra T I
    letI := reducedAlgebra U I
    let E := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
    let k : E.obj (ModuleCat.of A D) ⟶ ModuleCat.of (A ⧸ I) B :=
      (tensorEquiv T I ht).toLinearEquiv.toModuleIso.hom
    let k' : E.obj (ModuleCat.of A U.limit) ⟶ ModuleCat.of (A ⧸ I) B' :=
      (tensorEquiv U I hu).toLinearEquiv.toModuleIso.hom
    E.map (ModuleCat.ofHom (limitMap T U φ hφ).toLinearMap) ≫ k' =
      k ≫ ModuleCat.ofHom (reducedMap T I U φ hφ).toLinearMap := by
  let := limitAlgebra T A
  let := limitAlgebra U A
  let := reducedAlgebra T I
  let := reducedAlgebra U I
  intro E k k'
  apply ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).homEquiv
    (ModuleCat.of A D) (ModuleCat.of (A ⧸ I) B')).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  ext x
  change tensorEquiv U I hu (1 ⊗ₜ[A] limitMap T U φ hφ x) =
    reducedMap T I U φ hφ (tensorEquiv T I ht (1 ⊗ₜ[A] x))
  apply Subtype.ext
  funext n
  rw [tensorEquiv_apply, limitMap_apply, reducedMap_apply, tensorEquiv_apply]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hb]
  rfl

end

/-- The derived identification with the reduced tower in degree zero
commutes with extension of scalars of every level-preserving substitution. -/
theorem derivedEquiv_natural (hφ : ∀ n, T.level n ≤ (U.level n).comap φ.toRingHom)
    (ht : ReductionHypotheses T I) (hu : ReductionHypotheses U I) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    letI := reducedAlgebra T I
    letI := reducedAlgebra U I
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ I)) 0
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).functor.map
      (S.map (ModuleCat.ofHom (limitMap T U φ hφ).toLinearMap)) ≫ (derivedEquiv U I hu).hom =
      (derivedEquiv T I ht).hom ≫ S'.map (ModuleCat.ofHom (reducedMap T I U φ hφ).toLinearMap) := by
  let := limitAlgebra T A
  let := limitAlgebra U A
  let := reducedAlgebra T I
  let := reducedAlgebra U I
  intro S S'
  let W := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  let E := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
  let i := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom
  let α : S ⋙ W.functor ⟶ E ⋙ S' :=
    Functor.whiskerLeft (CochainComplex.singleFunctor (ModuleCat.{u} A) 0) W.comparison ≫
      Functor.whiskerRight i DerivedCategory.Q
  let m := ModuleCat.ofHom (limitMap T U φ hφ).toLinearMap
  let m' := ModuleCat.ofHom (reducedMap T I U φ hφ).toLinearMap
  let k : E.obj (ModuleCat.of A D) ⟶ ModuleCat.of (A ⧸ I) B :=
    (tensorEquiv T I ht).toLinearEquiv.toModuleIso.hom
  let k' : E.obj (ModuleCat.of A U.limit) ⟶ ModuleCat.of (A ⧸ I) B' :=
    (tensorEquiv U I hu).toLinearEquiv.toModuleIso.hom
  have hα : W.functor.map (S.map m) ≫ α.app _ = α.app _ ≫ S'.map (E.map m) := α.naturality m
  have he : (derivedEquiv T I ht).hom = α.app _ ≫ S'.map k := (Category.assoc _ _ _).symm
  have he' : (derivedEquiv U I hu).hom = α.app _ ≫ S'.map k' := (Category.assoc _ _ _).symm
  have hs : E.map m ≫ k' = k ≫ m' := tensor_square T I U φ hφ ht hu
  change W.functor.map (S.map m) ≫ _ = _ ≫ S'.map m'
  rw [he, he', ← Category.assoc, hα, Category.assoc, Category.assoc,
    ← S'.map_comp, ← S'.map_comp, hs]

end Naturality
end Scalars

end Masullo.ADIV.FactorialLimit
