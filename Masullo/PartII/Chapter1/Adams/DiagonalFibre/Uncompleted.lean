module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre
import Masullo.PartII.Chapter1.Adams.DiagonalFibre.Uncompleted.Truncation
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The special fibre of the prime-power Adams algebra before completion

Complete (2026-12-13), Lemma II.1.3.3.1, pp. 145–146, `2:lem:diag-discrete`.
We use the diagonal presentations (II.1.3.1.1) with ADIV v1's `Normalization`
on an I-adically complete base (compare Complete, Example II.1.2.2.2, p. 141).
In the notation of Definition II.1.3.1.1, p. 142, F is `Normalization.fractions` for the polynomial lambda structure
and the full kernel. E is its I-adic completion from ADIV v1, Definition 3.1.1.
The results concern the prime-power algebra and make no identification with F⁺.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline
open scoped TensorProduct AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (C : DiagonalChart f) (a : ℕ)
  (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "ι" => Fin (a + 1) × {v // v ∈ C.V}
local notation "P" => MvPolynomial ι A
local notation "P₀" => MvPolynomial ι A₀
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "IF" => N.fractionIdeal (C.polynomialLambda a N) (C.kernel a)
local notation "E" => C.envelope a N
local notation "jet" r => ℚ ⊗[ℤ] (P ⧸ (C.kernel a) ^ (r : ℕ))
local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "ρP" => RingHom.comp
  (IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (pdEnvelope C a)))
  (MvPolynomial.map (Ideal.Quotient.mk G.I) : P →+* P₀)

/-- Two maps out of F agreeing on P agree everywhere if the denominators have
regular images. This also applies to maps to rational jets and their quotients. -/
theorem fraction_ext {T : Type*} [CommRing T] {φ ψ : F →+* T}
    (h : φ.comp (algebraMap P F) = ψ.comp (algebraMap P F))
    (hu : ∀ s : N.allDenoms P, IsLeftRegular (ψ (algebraMap P F s.val))) : φ = ψ := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (N.allDenoms P)
    (x : Localization (N.allDenoms P))
  have hx : x * algebraMap P F s.val = algebraMap P F b := Subtype.ext hb
  apply hu s
  show ψ (algebraMap P F s.val) * φ x = ψ (algebraMap P F s.val) * ψ x
  calc
    _ = φ (algebraMap P F s.val) * φ x :=
      congrArg (· * φ x) (RingHom.congr_fun h s.val).symm
    _ = φ (algebraMap P F b) := by rw [mul_comm, ← map_mul, hx]
    _ = ψ (algebraMap P F b) := RingHom.congr_fun h b
    _ = _ := by rw [mul_comm, ← map_mul, hx]

/-- The canonical map `Normalization.toEnvelope` from F into the chart's I-adic
completion, with the target viewed as an A-algebra as in ADIV v1, Definition 3.1.1. -/
@[expose] def fractionCompletion : F →+* E :=
  let c := N.toEnvelope (C.polynomialLambda a N) (C.kernel a)
  c.toRingHom

local notation "toE" => C.fractionCompletion a N

/-- The completion map takes the structural polynomials of F to those of E. -/
theorem fractionCompletion_comp :
    (toE).comp (algebraMap P F) = C.polynomialMap a N :=
  (N.toEnvelope (C.polynomialLambda a N) (C.kernel a)).comp_algebraMap

section

private theorem jet_kills_base (r : ℕ+) :
    (G.I.map (algebraMap A P)) ^ r.val ≤ RingHom.ker (C.polynomialJet a r) := by
  have h : G.I.map (algebraMap A P) ≤ C.kernel a := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, kernel, RingHom.mem_ker, evaluation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  intro x hx
  rw [RingHom.mem_ker, polynomialJet, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono h r.val hx), map_zero]

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Every denominator of the common localization
is a unit in the rational jet ring of (II.1.3.3.1), since the image of I is nilpotent. -/
theorem polynomialJet_denominator_isUnit (r : ℕ+) (s : N.allDenoms P) :
    IsUnit (C.polynomialJet a r s.val) := by
  let τ := C.polynomialJet a r
  have hint (k : ℤ) (hk : k ≠ 0) : IsUnit (k : jet r) := by
    rw [← map_intCast (algebraMap ℚ (jet r))]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  have h : N.denoms ≤ (IsUnit.submonoid (jet r)).comap
      (τ.comp (algebraMap A P)).toMonoidHom := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨k, hk, rfl⟩
      show IsUnit ((τ.comp (algebraMap A P)) (k : A))
      rw [map_intCast]
      exact hint k (mem_nonZeroDivisors_iff_ne_zero.mp hk)
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      let g := τ.comp (algebraMap A P)
      have he : N.denom p j - (p.val : A) ∈ G.I := by
        rw [Normalization.denom]
        induction j with
        | zero =>
          exact Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
        | succ j ih =>
          rw [Function.iterate_succ_apply', ← map_natCast (G.phi p), ← map_sub]
          exact Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) ih
      have hn : IsNilpotent (g (N.denom p j - (p.val : A))) := by
        refine ⟨r.val, ?_⟩
        rw [← map_pow, RingHom.comp_apply, map_pow]
        exact jet_kills_base C a r (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ he) _)
      have hu : IsUnit (p.val : jet r) := by
        simpa only [Int.cast_natCast] using hint (p.val : ℤ)
          (Int.ofNat_ne_zero.mpr p.property.ne_zero)
      have hunit := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
      rw [map_sub, map_natCast, add_sub_cancel] at hunit
      exact hunit
  obtain ⟨x, hx, he⟩ := s.property
  rw [← he]
  exact h hx

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The map τᵣ of (II.1.3.3.1) evaluates actual
fractions by restricting the localization map to the prime-power algebra F. -/
@[expose] def fractionJet (r : ℕ+) : F →+* jet r :=
  (IsLocalization.lift (M := N.allDenoms P) (C.polynomialJet_denominator_isUnit a N r)).comp
    (F).val.toRingHom

/-- On P, the uncompleted rational jet is the quotient by Kʳ followed by rationalization. -/
theorem fractionJet_comp (r : ℕ+) :
    (C.fractionJet a N r).comp (algebraMap P F) = C.polynomialJet a r :=
  RingHom.ext (IsLocalization.lift_eq (S := Localization (N.allDenoms P))
    (C.polynomialJet_denominator_isUnit a N r))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Evaluation of fractions agrees with the
restriction of ADIV v1's jet on the I-adic completion. -/
theorem fractionJet_eq (r : ℕ+) :
    C.fractionJet a N r = (C.rationalJet a N r).comp toE := by
  symm
  apply C.fraction_ext a N
  · rw [RingHom.comp_assoc, C.fractionCompletion_comp, C.fractionJet_comp a N r]
    exact (C.jet_exists a N r).exists.choose_spec
  · intro s
    have h := RingHom.congr_fun (C.fractionJet_comp a N r) s.val
    exact h.symm ▸ (C.polynomialJet_denominator_isUnit a N r s).isRegular.left

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The unweighted ideal Mᵣ in F is the kernel
of the rational jet (II.1.3.3.1), also used in (II.1.4.1.2) on p. 146. -/
@[expose] def fractionOrderIdeal (r : ℕ+) : Ideal F :=
  RingHom.ker (C.fractionJet a N r)

/-- The order ideal in F is the preimage of the order ideal in E. -/
theorem fractionOrderIdeal_eq_comap (r : ℕ+) :
    C.fractionOrderIdeal a N r = (C.orderIdeal a N r).comap toE := by
  rw [fractionOrderIdeal, C.fractionJet_eq, ← RingHom.comap_ker]
  rfl

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Reduction ρ on F is the composite of the
canonical completion map with the actual reduction of ADIV v1, Lemma 3.1.2. -/
@[expose] def fractionReduction [Smooth f] : F →+* D :=
  (C.reduction a N).comp toE

/-- Reduction on the presenting polynomials first reduces the coefficients modulo I
and then takes the canonical map into the ordinary PD envelope. -/
theorem fractionReduction_comp [Smooth f] :
    (C.fractionReduction a N).comp (algebraMap P F) = ρP := by
  rw [fractionReduction, RingHom.comp_assoc, C.fractionCompletion_comp]
  exact (C.reduction_exists a N).exists.choose_spec

section

private theorem reduced_kernel_le :
    (C.kernel a).map ρP ≤ (C.pdEnvelope a).object.ideal := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  apply (C.pdEnvelope a).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
    (fun i : ι => i.2.val) (openScalars f C.U) x).trans hx

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. For the uncompleted prime-power Adams algebra
of a smooth diagonal chart, ρ(Mᵣ) is contained in the ordinary divided power
filtration J^[r], as in (II.1.3.3.2). The map on the rational jet is induced by
reduction on polynomials, then passage to the quotient by J^[r]. -/
theorem fractionReduction_upper [Smooth f] (r : ℕ+) :
    (C.fractionOrderIdeal a N r).map (C.fractionReduction a N) ≤
      (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val := by
  let Q := C.pdEnvelope a
  let H := Q.object.dividedPowers.pdFiltration r.val
  let B := D ⧸ H
  let q := Ideal.Quotient.mk H
  let e : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  have : Module.Flat ℤ B := C.pdTruncation_flat a N r.val
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  -- Modulo H, polynomial reduction kills Kʳ, so it descends to the jet.
  have hk : (C.kernel a) ^ r.val ≤ RingHom.ker (q.comp ρP) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (reduced_kernel_le C a) _).trans
      (Q.object.dividedPowers.pow_le_pdFiltration _)
  let b := Ideal.Quotient.lift _ (q.comp ρP) hk
  let j := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  have hj : j.comp (C.polynomialJet a r) = e.comp (q.comp ρP) := by
    apply RingHom.ext
    intro x
    change (1 : ℚ) ⊗ₜ[ℤ] b (Ideal.Quotient.mk _ x) = _
    rfl
  -- Equality on P suffices since every denominator maps to a unit.
  have heq : (e.comp q).comp (C.fractionReduction a N) = j.comp (C.fractionJet a N r) := by
    apply C.fraction_ext a N
    · exact (congrArg (e.comp q).comp (C.fractionReduction_comp a N)).trans
        (hj.symm.trans (congrArg j.comp (C.fractionJet_comp a N r)).symm)
    · intro s
      have hs := RingHom.congr_fun (C.fractionJet_comp a N r) s.val
      exact ((congrArg j hs).symm ▸
        ((C.polynomialJet_denominator_isUnit a N r s).map j).isRegular.left)
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  show C.fractionReduction a N x ∈ H
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  exact (RingHom.congr_fun heq x).trans ((congrArg j (RingHom.mem_ker.mp hx)).trans
    ((map_zero j).trans (map_zero e).symm))

section

private theorem fractionIdeal_base :
    IF = G.I.map (algebraMap A F) := by
  rw [Normalization.fractionIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq A P F]

private theorem fractionIdeal_completion :
    (IF).map toE = G.I.map (algebraMap A E) := by
  rw [Normalization.fractionIdeal, Ideal.map_map (algebraMap P F), C.fractionCompletion_comp,
    Ideal.map_map]
  rfl

private theorem fractionIdeal_fg : Ideal.FG IF :=
  (G.locallyPrincipal.fg.map (algebraMap A P)).map (algebraMap P F)

end

/-- The canonical completion map gives an isomorphism modulo I on the actual
algebra of fractions. This needs only finite generation of the extended ideal. -/
theorem fractionCompletion_mod :
    ∃ e : (F ⧸ G.I.map (algebraMap A F)) ≃+* (E ⧸ G.I.map (algebraMap A E)),
      e.toRingHom.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp toE := by
  let q := Ideal.quotientMap ((IF).map toE) toE Ideal.le_comap_map
  have hq : Function.Bijective q :=
    AdicCompletion.quotientMap_algebraMap_bijective_one (fractionIdeal_fg C a N)
  let e := (Ideal.quotEquivOfEq (fractionIdeal_base C a N).symm).trans
    ((RingEquiv.ofBijective q hq).trans (Ideal.quotEquivOfEq (fractionIdeal_completion C a N)))
  exact ⟨e, RingHom.ext fun _ => rfl⟩

/-- The restriction of ρ to A is the residue map followed by the PD structure map. -/
theorem fractionReduction_base [Smooth f] :
    (C.fractionReduction a N).comp (algebraMap A F) =
      (C.pdEnvelope a).structureMap.toRingHom.comp (Ideal.Quotient.mk G.I) := by
  rw [IsScalarTower.algebraMap_eq A P F, ← RingHom.comp_assoc, C.fractionReduction_comp]
  apply RingHom.ext
  intro x
  exact (congrArg (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map_C _ _)).trans
    (RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp _)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The special fibre F/IF is D as an A₀-algebra.
The comparison carries each fraction modulo I to its reduction ρ. -/
theorem fraction_discrete_fibre [Smooth f] :
    letI : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
    ∃ e : (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A₀] D,
      e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _) = C.fractionReduction a N := by
  let : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := C.fractionCompletion_mod a N
  obtain ⟨d, hd⟩ := C.discrete_fibre a N
  have h : (e.trans d).toRingHom.comp (Ideal.Quotient.mk _) = C.fractionReduction a N :=
    (congrArg d.toRingHom.comp he).trans
      (congrArg (fun k => RingHom.comp k toE) hd)
  refine ⟨AlgEquiv.ofCommutes (e.trans d) ?_, h⟩
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (RingHom.congr_fun h (algebraMap A F y)).trans
    (RingHom.congr_fun (C.fractionReduction_base a N) y)

/-- At fixed order r, a single uncompleted fraction realizes both the jet and the
special fibre of any element of E. Approximation modulo Iʳ suffices for both maps. -/
theorem exists_fraction_jet_reduction [Smooth f] (r : ℕ+) (x : E) :
    ∃ y : F, C.fractionJet a N r y = C.rationalJet a N r x ∧
      C.fractionReduction a N y = C.reduction a N x := by
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (fractionIdeal_fg C a N) r.val x
  have hm : x - (toE) y ∈ ((IF) ^ r.val).map toE := hy
  have ht : ((IF) ^ r.val).map toE ≤ RingHom.ker (C.rationalJet a N r) := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← C.fractionJet_eq,
      Normalization.fractionIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
      RingHom.comap_ker, C.fractionJet_comp]
    exact jet_kills_base C a r
  have hd : ((IF) ^ r.val).map toE ≤ RingHom.ker (C.reduction a N) := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    refine (Ideal.pow_le_self (I := IF) r.pos.ne').trans ?_
    change IF ≤ RingHom.ker (C.fractionReduction a N)
    rw [fractionIdeal_base, Ideal.map_le_iff_le_comap, RingHom.comap_ker, C.fractionReduction_base]
    intro z hz
    exact (congrArg (C.pdEnvelope a).structureMap.toRingHom
      (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero _)
  refine ⟨y, ?_, ?_⟩
  · rw [C.fractionJet_eq, RingHom.comp_apply]
    exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (RingHom.mem_ker.mp (ht hm)))).symm
  · exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (RingHom.mem_ker.mp (hd hm)))).symm

/-- The ideals of given rational order have exactly the same image in D before
and after I-adic completion. -/
theorem fractionOrderIdeal_map_reduction [Smooth f] (r : ℕ+) :
    (C.fractionOrderIdeal a N r).map (C.fractionReduction a N) =
      (C.orderIdeal a N r).map (C.reduction a N) := by
  apply le_antisymm
  · rw [C.fractionOrderIdeal_eq_comap, fractionReduction, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y, ht, hd⟩ := C.exists_fraction_jet_reduction a N r x
    rw [Ideal.mem_comap, ← hd]
    apply Ideal.mem_map_of_mem
    exact RingHom.mem_ker.mpr (ht.trans (RingHom.mem_ker.mp hx))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Transporting (II.1.3.3.2) to E yields the
unweighted step of the ADIV v1 proof on p. 15, before multiplication by bᵣ. -/
theorem orderIdeal_reduction_le [Smooth f] (r : ℕ+) :
    (C.orderIdeal a N r).map (C.reduction a N) ≤
      (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val := by
  rw [← C.fractionOrderIdeal_map_reduction]
  exact C.fractionReduction_upper a N r

section Derived

open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

private theorem comparison_of_flat {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Flat) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} φ
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  let : (ModuleCat.extendScalars.{u,u,u} φ).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} φ).Additive :=
    (ModuleCat.extendRestrictScalarsAdj φ).left_adjoint_additive
  have : (ModuleCat.extendScalars.{u,u,u} φ).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} φ) := by
    intro Y Z g hg
    have : QuasiIso g := hg
    change IsIso (DerivedCategory.Q.map
      ((ModuleCat.extendScalars.{u,u,u} φ).mapHomologicalComplex (ComplexShape.up ℤ) |>.map g))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars φ))
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts L.functor L.comparison hinv
  exact NatIso.isIso_app_of_isIso _ _

private theorem single_regular {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {h : R} (hm : IsSMulRegular M h) (i : ℤ) :
    IsSMulRegular (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).X i) h := by
  by_cases hi : i = 0
  · subst i
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
    exact (e.toLinearEquiv.isSMulRegular_congr h).mpr hm
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem fractions_regular {h : A} (hh : IsLeftRegular h) : IsSMulRegular F h := by
  let S := Localization (N.allDenoms P)
  have : Module.Flat A S := inferInstanceAs (Module.Flat A (Localization (N.allDenoms P)))
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := S) (isLeftRegular_iff_isRegular.mp hh)
  intro x y hxy
  exact Subtype.ext (hs (congrArg Subtype.val hxy))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The canonical comparison from derived to
ordinary reduction of F is invertible. When I = (h) with h regular, multiplication
by h stays injective in the ambient localization and hence on F (p. 146). -/
theorem fraction_discrete_derived : Toric.reductionDiscrete G F := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · have hf : (Ideal.Quotient.mk G.I).Flat := RingHom.Flat.of_bijective
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
        Ideal.Quotient.mk_surjective⟩
    exact comparison_of_flat _ hf _
  · exact PrimeComparison.isIso_quotientComparison_of_regular G.I h hI
      (isLeftRegular_iff_isRegular.mp hh) _
      (single_regular (ModuleCat.of A F) (fractions_regular C a N hh))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The ordinary tensor product A₀ ⊗[A] F is D
via the canonical identification with the quotient by IF. -/
def fractionTensorEquiv [Smooth f] :
    letI : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
    (A₀ ⊗[A] F) ≃ₐ[A₀] D :=
  letI : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor F G.I).symm.trans
    (C.fraction_discrete_fibre a N).choose

/-- The tensor comparison sends 1 ⊗ x to the reduction of x. -/
theorem fractionTensorEquiv_one_tmul [Smooth f] (x : F) :
    C.fractionTensorEquiv a N (1 ⊗ₜ[A] x) = C.fractionReduction a N x := by
  let : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  let i := Algebra.TensorProduct.quotIdealMapEquivQuotTensor F G.I
  let e := (C.fraction_discrete_fibre a N).choose
  exact (congrArg e (i.symm_apply_apply (Ideal.Quotient.mk _ x))).trans
    (RingHom.congr_fun (C.fraction_discrete_fibre a N).choose_spec x)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Derived extension of scalars along A → A₀
takes the underlying module of F in degree zero to D in degree zero. The isomorphism
uses the canonical comparison and the A₀-algebra identification of F/IF. -/
@[expose] def fractionDerivedFibre [Smooth f] :
    letI : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A F)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).obj (ModuleCat.of A₀ D) := by
  let : Algebra A₀ D := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  let L := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)
  let M := ModuleCat.of A F
  let K := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M
  let T := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)
  have : IsIso (L.comparison.app K) := C.fraction_discrete_derived a N
  let d : T.obj M ≅ ModuleCat.of A₀ D :=
    (C.fractionTensorEquiv a N).toLinearEquiv.toModuleIso
  let i := (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).app M
  exact asIso (L.comparison.app K) ≪≫ DerivedCategory.Q.mapIso i ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).mapIso d

end Derived

end Masullo.ADIV.DiagonalChart
