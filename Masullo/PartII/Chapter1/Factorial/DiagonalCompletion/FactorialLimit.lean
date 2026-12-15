module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre.Uncompleted.Naturality
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Base
import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit.Kernel
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Reduction of the factorial completion of the prime-power Adams algebra

Complete (2026-12-13), Proposition II.1.5.3.1, pp. 153–154, `2:prop:new-h`.
We work on ADIV v1's diagonal charts and with its normalization. In Complete,
Example II.1.2.2.2, p. 141, these complete bases have unit ideals at mixed
orders. The levels in F are the prime-power factorial ideal times the kernel
of the rational jet, as in (II.1.4.1.2).
ADIV v1, Theorem 3.2.3, p. 17, instead starts with the I-adic completion E
and adds IʳE at level r. We use the special fibre of E to check torsion-freeness.
Neither I-crystallinity nor a comparison of the two factorial limits is assumed.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory FactorialLimit
open scoped AlgebraicGeometry TensorProduct
universe u

section

/-- Clearing positive integer denominators tests vanishing in the rational jet. -/
private theorem rational_zero_iff {B : Type*} [CommRing B] (K : Ideal B) (p : B) :
    (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk K p = 0 ↔
      ∃ n : ℤ, 0 < n ∧ (n : B) * p ∈ K := by
  let Q := B ⧸ K
  let W := ℚ ⊗[ℤ] Q
  let M := Algebra.algebraMapSubmonoid Q (Submonoid.pos ℤ)
  let : Algebra Q W := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M W := IsLocalization.tensorRight _ _
  change algebraMap Q W (Ideal.Quotient.mk K p) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff M]
  constructor
  · rintro ⟨⟨_, n, hn, rfl⟩, he⟩
    refine ⟨n, hn, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_intCast]
    exact he
  · rintro ⟨n, hn, he⟩
    refine ⟨⟨_, n, hn, rfl⟩, ?_⟩
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, map_intCast] at hm
    exact hm

end

section AtChart

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (C : DiagonalChart f) (a : ℕ)
  (N : Normalization G)

local notation "ι" => Fin (a + 1) × {v // v ∈ C.V}
local notation "P" => MvPolynomial ι A
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "ordF" r:max => C.fractionOrderIdeal a N r
local notation "W" r:max => Ideal.map (algebraMap A F) (factorialIdeal G (PNat.val r)) * ordF r

section

private theorem evaluation_onto : Function.Surjective (C.evaluation a) := by
  intro y
  obtain ⟨z, hz⟩ := C.generates y
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  refine ⟨MvPolynomial.rename (fun v : C.V => ((0 : Fin (a + 1)), v)) p, ?_⟩
  rw [evaluation, MvPolynomial.eval₂Hom_rename, ← hz, MvPolynomial.eval₂Hom_map_hom]
  rfl

include N in
private theorem kernel_power_colon [Smooth f] (h : A) (hh : IsLeftRegular h)
    (hi : G.I = Ideal.span {h}) (r : ℕ) (p : P)
    (hp : algebraMap A P h * p ∈ C.kernel a ^ (r + 1)) :
    p ∈ C.kernel a ^ r := by
  let := (openScalars f C.U).toAlgebra
  have := N.noetherian
  have hs : (openScalars f C.U).Smooth :=
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  have : Algebra.Smooth (A ⧸ G.I) Γ(X, C.U) := hs.toAlgebra
  exact polynomial_colon (I := G.I) (C.evaluation a) (evaluation_onto C a)
    (fun b => MvPolynomial.eval₂Hom_C _ _ b) h hh hi r p hp

private theorem order_iff_numerator (r : ℕ+) (x : F) (p : P) (s : N.allDenoms P)
    (he : x * algebraMap P F s.val = algebraMap P F p) :
    x ∈ ordF r ↔ ∃ n : ℤ, 0 < n ∧ (n : P) * p ∈ C.kernel a ^ r.val := by
  have ht (b : P) : C.fractionJet a N r (algebraMap P F b) = C.polynomialJet a r b :=
    RingHom.congr_fun (C.fractionJet_comp a N r) b
  rw [fractionOrderIdeal, RingHom.mem_ker, ← rational_zero_iff]
  change _ ↔ C.polynomialJet a r p = 0
  rw [← ht, ← he, map_mul, ht]
  exact (C.polynomialJet_denominator_isUnit a N r s).mul_left_eq_zero.symm

end

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. Multiplication by h can raise
the rational order of an actual fraction by at most one. -/
theorem fractionOrderIdeal_colon [Smooth f] (h : A) (hh : IsLeftRegular h)
    (hi : G.I = Ideal.span {h}) (r : ℕ+) (x : F)
    (hx : algebraMap A F h * x ∈ ordF (r + 1)) :
    x ∈ ordF r := by
  obtain ⟨⟨p, s⟩, he⟩ := IsLocalization.surj (N.allDenoms P)
    (x : Localization (N.allDenoms P))
  have hp : x * algebraMap P F s.val = algebraMap P F p := Subtype.ext he
  have hhp : algebraMap A F h * x * algebraMap P F s.val =
      algebraMap P F (algebraMap A P h * p) := by
    rw [mul_assoc, hp, map_mul, IsScalarTower.algebraMap_apply A P F]
  obtain ⟨n, hn, hn'⟩ := (order_iff_numerator C a N _ _ _ s hhp).mp hx
  apply (order_iff_numerator C a N _ _ _ s hp).mpr
  refine ⟨n, hn, kernel_power_colon C a N h hh hi r.val _ ?_⟩
  rw [mul_left_comm]
  exact hn'

/-- The regular element of the base acts injectively on the prime-power
algebra since it does so on the ambient localization. -/
theorem fraction_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap A F h) := by
  let S := Localization (N.allDenoms P)
  have : Module.Flat A S := inferInstanceAs (Module.Flat A (Localization (N.allDenoms P)))
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := S) (isLeftRegular_iff_isRegular.mp hh)
  have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
  intro x y hxy
  apply hf
  simpa only [Algebra.smul_def] using hxy

section

/-- Transport the flat special fibre of E along the comparison modulo I.
No flatness of F over the whole base is used. -/
private theorem fraction_fibre_flat [Smooth f] :
    Module.Flat (A ⧸ G.I) (F ⧸ G.I.map (algebraMap A F)) := by
  let E := C.envelope a N
  have : Module.Flat A E := C.envelope_flat a N
  have hf : Module.Flat (A ⧸ G.I) (E ⧸ G.I.map (algebraMap A E)) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor E G.I).toLinearEquiv
  obtain ⟨e, he⟩ := C.fractionCompletion_mod a N
  let d : (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] (E ⧸ G.I.map (algebraMap A E)) :=
    AlgEquiv.ofCommutes e fun x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact RingHom.congr_fun he (algebraMap A F b)
  exact Module.Flat.of_linearEquiv d.toLinearEquiv

private theorem factorial_regular_mod (n : ℕ) :
    IsRegular (Ideal.Quotient.mk G.I (N.factorialGenerator n)) := by
  have hmem : (n.factorial : A ⧸ G.I) ∈
      Ideal.span {Ideal.Quotient.mk G.I (N.factorialGenerator n)} := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← factorialIdeal_eq_span N,
      factorialIdeal_specialFibre N]
    exact Ideal.subset_span rfl
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hreg : IsRegular (n.factorial : A ⧸ G.I) := by
    apply isRegular_natCast.mpr
    exact fun x y hxy => N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
      (Nat.factorial_ne_zero n) (AddCommute.all x y) hxy
  rw [hy] at hreg
  exact hreg.of_mul_left

private theorem cancel_factorial_mod [Smooth f] (n : ℕ) (w : F)
    (hw : algebraMap A F (N.factorialGenerator n) * w ∈ G.I.map (algebraMap A F)) :
    w ∈ G.I.map (algebraMap A F) := by
  let Q := F ⧸ G.I.map (algebraMap A F)
  have := fraction_fibre_flat C a N
  have hc := Module.Flat.isSMulRegular_of_isRegular (M := Q) (factorial_regular_mod N n)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hc
  simp only [Algebra.smul_def, mul_zero]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul] at hw
  exact hw

private theorem weighted_step [Smooth f] (h : A) (hh : IsLeftRegular h)
    (hi : G.I = Ideal.span {h}) (r : ℕ+) (x : F)
    (hx : algebraMap A F h * x ∈ W (r + 1)) : x ∈ W r := by
  let b := N.factorialGenerator (r + 1).val
  rw [factorialIdeal_eq_span N, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton_mul] at hx
  obtain ⟨w, hw, he⟩ := hx
  have hm : w ∈ G.I.map (algebraMap A F) := by
    apply cancel_factorial_mod C a N (r + 1).val
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hi.symm ▸ Ideal.subset_span rfl))
  rw [hi, Ideal.map_span, Set.image_singleton] at hm
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hxy : x = algebraMap A F b * y := by
    apply C.fraction_regular a N h hh
    exact he.symm.trans (mul_left_comm _ _ _)
  have hb : b ∈ factorialIdeal G r.val := by
    apply factorialIdeal_antitone N (Nat.le_succ r.val)
    rw [factorialIdeal_eq_span N]
    exact Ideal.subset_span rfl
  rw [hxy]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb)
    (C.fractionOrderIdeal_colon a N h hh hi r y hw)

end

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The bound (II.1.5.3.1) holds
for the weighted ideals of F on every smooth chart and at every exponent. -/
theorem fractionFactorial_colon [Smooth f] (h : A) (hh : IsLeftRegular h)
    (hi : G.I = Ideal.span {h}) (r s : ℕ+) (x : F)
    (hx : algebraMap A F h ^ s.val * x ∈ W (r + s)) : x ∈ W r :=
  colon_powers (fun k => W k) _ (weighted_step C a N h hh hi) r s x hx

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The weighted ideals form a decreasing system. -/
theorem fractionFactorial_antitone : Antitone (fun r : ℕ+ => W r) := by
  intro r s hrs
  have h := fractionOrderIdeal_map N (refines_refl C) (𝟙 (SimplexCategory.mk a)) hrs
  rw [fractionMap_id] at h
  change (ordF s).map (RingHom.id _) ≤ ordF r at h
  rw [Ideal.map_id] at h
  exact Ideal.mul_mono (Ideal.map_mono (factorialIdeal_antitone N hrs)) h

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The tower on actual
prime-power fractions, starting at r = 1. Its limit is D(P,K). -/
@[expose] def fractionFactorialSystem : Masullo.System F :=
  system (fun r => W r) (C.fractionFactorial_antitone a N)

local notation "T" => C.fractionFactorialSystem a N
local notation "D" => Masullo.System.limit T
local notation "L" s:max => Ideal.map (algebraMap A F) (G.I ^ PNat.val s)
local notation "B" s:max => Masullo.System.limit (Masullo.System.addIdeal T (L s))

/-- The coordinate numbered n in the inverse limit has exactly the printed
weight and order at r = n+1. -/
theorem fractionFactorialSystem_level (n : ℕ) :
    (T).level n = (factorialIdeal G n.succ).map (algebraMap A F) *
      C.fractionOrderIdeal a N n.succPNat := rfl

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. A regular generator acts
injectively on the h-factorial completion D of F. -/
theorem fractionFactorial_regular [Smooth f] (h : A) (hh : IsLeftRegular h)
    (hi : G.I = Ideal.span {h}) :
    letI := limitAlgebra T A
    IsLeftRegular (algebraMap A D h) :=
  regular _ (C.fractionFactorial_antitone a N) _ (weighted_step C a N h hh hi)

/-- The uniform hypotheses for all reductions are consequences of
normalization, smoothness and the proved weighted colon calculation. -/
theorem fractionFactorial_hypotheses [Smooth f] (s : ℕ+) :
    ReductionHypotheses T (G.I ^ s.val) := by
  rcases N.principal with hI | ⟨h, hh, hi⟩
  · exact Or.inl (by rw [hI, Ideal.bot_pow s.ne_zero])
  · rw [hi, Ideal.span_singleton_pow]
    exact hypotheses_power _ (C.fractionFactorial_antitone a N) h hh s
      (fun r => C.fractionFactorial_colon a N h hh hi r s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The natural reduction map of
(II.1.5.3.2) is an A/Iˢ-algebra isomorphism on the prime-power presentation.
This includes I = 0. -/
def fractionFactorialReduction [Smooth f] (s : ℕ+) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T (G.I ^ s.val)
    letI : SMul (A ⧸ G.I ^ s.val) (D ⧸ (G.I ^ s.val).map (algebraMap A D)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    (D ⧸ (G.I ^ s.val).map (algebraMap A D)) ≃ₐ[A ⧸ G.I ^ s.val] B s :=
  quotientEquiv T _ (C.fractionFactorial_hypotheses a N s)

/-- The projection at order n+1 of the image of any quotient class is the
image of its n+1 coordinate modulo IˢF plus the weighted ideal. -/
theorem fractionFactorialReduction_apply [Smooth f] (s : ℕ+) (x : D) (n : ℕ) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T (G.I ^ s.val)
    (C.fractionFactorialReduction a N s (Ideal.Quotient.mk _ x)).val n =
      Ideal.Quotient.factor (show W n.succPNat ≤ W n.succPNat ⊔ L s
        from le_sup_left) (x.val n) :=
  quotientEquiv_apply T _ (C.fractionFactorial_hypotheses a N s) x n

section Derived
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. The canonical derived reduction
of the h-factorial limit on the chart agrees with ordinary reduction. -/
theorem fractionFactorial_discrete [Smooth f] (s : ℕ+) :
    letI := limitAlgebra T A
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D))) :=
  derived_discrete T _ (C.fractionFactorial_hypotheses a N s)

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. Derived base change of D to A/Iˢ
is the limit of the ordinary reduced levels concentrated in degree zero. -/
def fractionFactorialDerived [Smooth f] (s : ℕ+) :
    letI := limitAlgebra T A
    letI := reducedAlgebra T (G.I ^ s.val)
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A D)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0).obj
        (ModuleCat.of (A ⧸ G.I ^ s.val) (B s)) :=
  derivedEquiv T _ (C.fractionFactorial_hypotheses a N s)

end Derived

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. A scalar of order r belongs to
the kernel of the rational jet at r. This gives the levelwise map from H_A. -/
theorem fractionFactorial_coefficients (n : ℕ) :
    (coefficientSystem N).level n ≤ ((T).level n).comap (Algebra.ofId A F).toRingHom := by
  change G.I ^ (n + 1) * factorialIdeal G (n + 1) ≤ ((T).level n).comap (algebraMap A F)
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul, mul_comm, fractionFactorialSystem_level]
  apply Ideal.mul_mono le_rfl
  rw [IsScalarTower.algebraMap_eq A P F, ← Ideal.map_map, Ideal.map_le_iff_le_comap,
    fractionOrderIdeal, RingHom.comap_ker, fractionJet_comp, Ideal.map_pow]
  have h : G.I.map (algebraMap A P) ≤ C.kernel a := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, kernel, RingHom.mem_ker, evaluation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  intro p hp
  rw [RingHom.mem_ker, polynomialJet, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono h n.succPNat.val hp), map_zero]

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The coefficient homomorphism H_A → D
applies the structure map of F at each level. -/
def fractionFactorialScalars :
    letI := limitAlgebra (coefficientSystem N) A
    letI := limitAlgebra T A
    (coefficientSystem N).limit →ₐ[A] D :=
  limitMap _ T (Algebra.ofId A F) (C.fractionFactorial_coefficients a N)

/-- Projection of the structure map H_A → D. -/
theorem fractionFactorialScalars_apply (x : (coefficientSystem N).limit) (n : ℕ) :
    (C.fractionFactorialScalars a N x).val n =
      Ideal.quotientMap _ (Algebra.ofId A F).toRingHom
        (C.fractionFactorial_coefficients a N n) (x.val n) :=
  limitMap_apply _ T _ (C.fractionFactorial_coefficients a N) x n

end AtChart

section Naturality
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {C C' : DiagonalChart f}
  {a b : SimplexCategory} (N : Normalization G)
local notation "T" => C.fractionFactorialSystem a.len N
local notation "T'" => C'.fractionFactorialSystem b.len N

/-- Paper: Complete Equation (II.1.5.1.1), pp. 152–153. A chart refinement and a
simplicial substitution preserve the weighted levels of the prime-power algebra. -/
theorem fractionFactorialSystem_map (g : C.Refines C') (θ : a ⟶ b) (n : ℕ) :
    (T).level n ≤ ((T').level n).comap (fractionMap N g θ).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, fractionFactorialSystem_level,
    fractionFactorialSystem_level, Ideal.map_mul, Ideal.map_map]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  exact Ideal.mul_mono le_rfl (fractionOrderIdeal_map N g θ le_rfl)

/-- The natural reduction of a substituted family is the substituted
reduction, at every power of I and for every map of simplex degrees. -/
theorem fractionFactorialReduction_natural [Smooth f] (g : C.Refines C')
    (θ : a ⟶ b) (s : ℕ+) (x : (T).limit) :
    let h := fractionFactorialSystem_map N g θ
    C'.fractionFactorialReduction b.len N s
        (Ideal.Quotient.mk _ (limitMap T T' (fractionMap N g θ) h x)) =
      reducedMap T (G.I ^ s.val) T' (fractionMap N g θ) h
        (C.fractionFactorialReduction a.len N s (Ideal.Quotient.mk _ x)) :=
  quotientEquiv_natural T _ T' _ (fractionFactorialSystem_map N g θ)
    (C.fractionFactorial_hypotheses a.len N s) (C'.fractionFactorial_hypotheses b.len N s) x

open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

/-- The same naturality square in the derived category of A/Iˢ-modules. -/
theorem fractionFactorialDerived_natural [Smooth f] (g : C.Refines C') (θ : a ⟶ b) (s : ℕ+) :
    letI := limitAlgebra T A
    letI := limitAlgebra T' A
    letI := reducedAlgebra T (G.I ^ s.val)
    letI := reducedAlgebra T' (G.I ^ s.val)
    let h := fractionFactorialSystem_map N g θ
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let S' := DerivedCategory.singleFunctor (ModuleCat.{u} (A ⧸ G.I ^ s.val)) 0
    (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).functor.map
      (S.map (ModuleCat.ofHom (limitMap T T' (fractionMap N g θ) h).toLinearMap)) ≫
        (C'.fractionFactorialDerived b.len N s).hom =
      (C.fractionFactorialDerived a.len N s).hom ≫ S'.map
        (ModuleCat.ofHom (reducedMap T (G.I ^ s.val) T' (fractionMap N g θ) h).toLinearMap) :=
  derivedEquiv_natural T _ T' _ (fractionFactorialSystem_map N g θ)
    (C.fractionFactorial_hypotheses a.len N s) (C'.fractionFactorial_hypotheses b.len N s)

end Naturality

end Masullo.ADIV.DiagonalChart
