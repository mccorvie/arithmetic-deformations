module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Masullo.PartII.Chapter3.Comparisons.Interpolation_Imports
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEdges

/-! Complete, Part II, Chapter 3.

ADIV v1, pp. 29–34. The remaining primewise comparisons on formal affine
charts, the common crystalline specialization, and cyclotomic interpolation. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison TauCeti
open scoped AlgebraicGeometry TensorProduct Pointwise Simplicial
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard HasExt.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
variable (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "pComp" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)

section Cyclotomic
local notation "Zq" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : Zq)

section

private theorem normalized_cyclotomic_base :
    ∃ (G : GlobalPrism Zq) (N : Normalization G), G.I = Ideal.span {h} ∧ G.IsICrystalline ∧
      ∀ ℓ, N.d ℓ = QCrys.qInteger (1 + h) ℓ.val ∧
        ∀ a : Zq, G.phi ℓ a = PowerSeries.subst ((1 + h) ^ ℓ.val - 1) a := by
  obtain ⟨G, N, _, _, _, hI, hc, hφ, _⟩ := cyclotomicPresentation_witness
  exact ⟨G, N, hI, hc, hφ⟩

private theorem cyclotomic_completed_equiv (G : GlobalPrism Zq) (hI : G.I = Ideal.span {h})
    (p : Nat.Primes) [Fact p.val.Prime] :
    ∃ b : CompletedBase G p ≃+* PowerSeries (PadicInt p.val),
      ∀ x, b (toCompletedBase G p x) = PowerSeries.map (Int.castRingHom _) x := by
  let m := Ideal.span {(p.val : Zq)} ⊔ G.I
  have hm : m = Ideal.span {(p.val : Zq), h} := by
    dsimp only [m]
    rw [hI, ← Ideal.span_union]
    rfl
  have hex : ∃ e : AdicCompletion m Zq ≃+* PowerSeries (PadicInt p.val),
      ∀ x, e (algebraMap Zq (AdicCompletion m Zq) x) = PowerSeries.map (Int.castRingHom _) x := by
    rw [hm]
    exact cyclotomic_completion p
  obtain ⟨e, he⟩ := hex
  let c := completedBaseEquiv G p
  exact ⟨c.toRingEquiv.trans e, fun x => (congrArg e (c.commutes x)).trans (he x)⟩

private theorem completed_frobenius_on_coefficients (N : Normalization G) (p : Nat.Primes)
    [Fact p.val.Prime] (a : A) :
    completedFrobenius p N (toCompletedBase G p a) = toCompletedBase G p (G.phi p a) := by
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  apply e.injective
  show e (e.symm (DeltaRing.frobenius p.val _ (e (algebraMap A _ a)))) =
    e (algebraMap A _ (G.phi p a))
  rw [e.apply_symm_apply, e.commutes, e.commutes, DeltaRing.frobenius_apply,
    G.completedDeltaRing_apply p (N.bounded p) a]
  simp only [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p a,
    map_add, map_pow, map_mul, map_natCast]

private theorem cyclotomic_adams_q (G : GlobalPrism Zq) (p : Nat.Primes)
    (hφ : ∀ x : Zq, G.phi p x = PowerSeries.subst ((1 + h) ^ p.val - 1) x) :
    G.phi p (1 + h) = (1 + h) ^ p.val := by
  let a := (1 + h) ^ p.val - 1
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    simp only [a, map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero,
      one_pow, sub_self])
  rw [map_add, map_one, hφ h, PowerSeries.subst_X ha, add_comm, sub_add_cancel]

private theorem cyclotomic_zmod_residue (p : Nat.Primes) [Fact p.val.Prime]
    (G : GlobalPrism Zq) (N : Normalization G) (hd : N.d p = QCrys.qInteger (1 + h) p.val)
    (b : CompletedBase G p ≃+* PowerSeries (PadicInt p.val))
    (hb : ∀ x, b (toCompletedBase G p x) = PowerSeries.map (Int.castRingHom _) x) :
    let J := (G.J p).map (toCompletedBase G p)
    ∃ ρ : (CompletedBase G p ⧸ J) →+* ZMod p.val,
      ρ (Ideal.Quotient.mk J (toCompletedBase G p (1 + h)) - 1) = 0 := by
  intro J
  let red := (PadicInt.toZMod (p := p.val)).comp (PowerSeries.constantCoeff.comp b.toRingHom)
  have hq : red (toCompletedBase G p (1 + h)) = 1 := by
    show PadicInt.toZMod (PowerSeries.constantCoeff (b (toCompletedBase G p (1 + h)))) = 1
    rw [hb]
    simp only [map_add, map_one, PowerSeries.map_X, PowerSeries.constantCoeff_X, add_zero]
  have hJ : J ≤ RingHom.ker red := by
    show (G.J p).map (toCompletedBase G p) ≤ RingHom.ker red
    rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.span_le,
      Set.singleton_subset_iff]
    show red (toCompletedBase G p (N.d p)) = 0
    rw [hd, QCrys.map_qInteger, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, ZMod.natCast_self]
  let ρ := Ideal.Quotient.lift J red hJ
  have hρ : ρ (Ideal.Quotient.mk J (toCompletedBase G p (1 + h))) = 1 := hq
  exact ⟨ρ, by rw [map_sub, map_one, hρ, sub_self]⟩

private theorem cyclotomic_primitive (p : Nat.Primes) [Fact p.val.Prime]
    {C : Type*} [CommRing C] (c : C ≃+* AdjoinRoot (Polynomial.cyclotomic p.val (PadicInt p.val)))
    (q : C) (he : QCrys.qInteger q p.val = 0) : IsPrimitiveRoot q p.val := by
  have hpow : q ^ p.val = 1 := by
    apply sub_eq_zero.mp
    rw [← QCrys.qInteger_mul_sub_one, he, zero_mul]
  have hne : q ≠ 1 := by
    intro hz
    rw [hz, QCrys.qInteger_one_left] at he
    let F := Polynomial.cyclotomic p.val (PadicInt p.val)
    have hdeg : F.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero _ _),
        Polynomial.natDegree_cyclotomic, Nat.totient_prime p.property]
      exact_mod_cast (Nat.sub_ne_zero_of_lt p.property.one_lt)
    apply (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : PadicInt p.val) ≠ 0)
    apply AdjoinRoot.of.injective_of_degree_ne_zero hdeg
    simpa only [map_natCast, map_zero] using congrArg c he
  have hord := orderOf_eq_prime hpow hne
  exact hord ▸ IsPrimitiveRoot.orderOf q

private def constantCoeffQuotientEquiv (O : Type*) [CommRing O] :
    (PowerSeries O ⧸ Ideal.span {(PowerSeries.X : PowerSeries O)}) ≃+* O := by
  let e : PowerSeries O →+* O := PowerSeries.constantCoeff
  have hk : Ideal.span {(PowerSeries.X : PowerSeries O)} = RingHom.ker e := by
    ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact PowerSeries.X_dvd_iff
  exact (Ideal.quotEquivOfEq hk).trans
    (e.quotientKerEquivOfSurjective (PowerSeries.constantCoeff_surj (R := O)))

private theorem principal_cotangent_injective {R : Type*} [CommRing R] (J : Ideal R) (e : J)
    (hJ : J = Ideal.span {e.val}) (hreg : IsLeftRegular e.val) :
    Function.Injective (fun a : R ⧸ J => a • J.toCotangent e) := by
  intro a b hab
  change a • J.toCotangent e = b • J.toCotangent e at hab
  apply sub_eq_zero.mp
  have hz : (a - b) • J.toCotangent e = 0 := by rw [sub_smul, hab, sub_self]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (a - b)
  have hz' : J.toCotangent (c • e) = 0 := by
    rw [map_smul]
    show (Ideal.Quotient.mk J c) • J.toCotangent e = 0
    rwa [hc]
  have hmem : c * e.val ∈ (Ideal.span {e.val}) ^ 2 :=
    Ideal.pow_right_mono hJ.le 2 ((Ideal.toCotangent_eq_zero _ _).mp hz')
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at hmem
  obtain ⟨d, hd⟩ := hmem
  have hcd : c = e.val * d := hreg (by
    have heq : c * e.val = (e.val * e.val) * d := hd
    rw [mul_comm c, mul_assoc] at heq
    exact heq)
  rw [← hc, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
  exact ⟨d, hcd⟩

private theorem spans_principal_cotangent {R : Type*} [CommRing R] (J : Ideal R) (e : J)
    (hJ : J = Ideal.span {e.val}) (z : J.Cotangent) :
    ∃ a : R ⧸ J, z = a • J.toCotangent e := by
  obtain ⟨x, rfl⟩ := J.toCotangent_surjective z
  have hx := Ideal.mem_span_singleton.mp (hJ.le x.property)
  obtain ⟨a, ha⟩ := hx
  have he : x = a • e := Subtype.ext (ha.trans (mul_comm _ _))
  exact ⟨Ideal.Quotient.mk J a, by rw [he]; exact map_smul _ _ _⟩

private theorem tensor_cotangent_image {R U : Type*} [CommRing R] [CommRing U]
    (I : Ideal R) [Algebra (R ⧸ I) U] (x : I) (hI : I = Ideal.span {x.val})
    {M : Type*} [AddCommGroup M] [Module U M] (g : U ⊗[R ⧸ I] I.Cotangent →ₗ[U] M)
    (v : M) (d : U) (hd : g (1 ⊗ₜ[R ⧸ I] I.toCotangent x) = d • v)
    (z : U ⊗[R ⧸ I] I.Cotangent) : ∃ a : U, g z = d • (a • v) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hw
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul, smul_add]⟩
  | tmul a y =>
    obtain ⟨b, hb⟩ := spans_principal_cotangent I x hI y
    let c := a * algebraMap (R ⧸ I) U b
    have ht : a ⊗ₜ[R ⧸ I] y = c • (1 ⊗ₜ[R ⧸ I] I.toCotangent x) := by
      rw [hb, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
        smul_eq_mul, mul_one, mul_comm]
    exact ⟨c, by rw [ht, map_smul, hd, smul_comm c d]⟩

end

/-- Paper: Complete Equation (II.3.8.1.1), p. 206. In the h and [p]q bases the
Adams-conormal map has matrix ζₚ−1. The target generator survives and
the comparison fails to be surjective. -/
theorem cyclotomic_conormal (p : Nat.Primes) :
    ∃ (G : GlobalPrism Zq) (N : Normalization G),
      G.I = Ideal.span {h} ∧ G.IsICrystalline ∧ Module.Invertible Zq G.I ∧
      (∀ ℓ, N.d ℓ = QCrys.qInteger (1+h) ℓ.val) ∧
      let J := (G.J p).map (toCompletedBase G p)
      let C := CompletedBase G p ⧸ J
      letI : Algebra (Zq ⧸ G.I) C := (completedResidue G p).toAlgebra
      let g := (adamsConormal_existsUnique (G := G) p).exists.choose
      let ζ := Ideal.Quotient.mk J (toCompletedBase G p (1+h))
      ∃ (x : G.I) (e : J), x.val = h ∧ e.val = toCompletedBase G p (N.d p) ∧
        J.toCotangent e ≠ 0 ∧ ¬ IsUnit (ζ - 1) ∧ ¬ Function.Surjective g ∧
        g (1 ⊗ₜ[Zq ⧸ G.I] G.I.toCotangent x) = (ζ - 1) • J.toCotangent e := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨G, N, hI, hc, hd⟩ := normalized_cyclotomic_base
  let x : G.I := ⟨h, hI ▸ Ideal.mem_span_singleton_self _⟩
  have hi : G.I = Ideal.span {x.val} := hI
  let μ := LinearMap.toSpanSingleton Zq Zq h
  have hμ : Function.Injective μ := by
    intro a b hab
    exact mul_right_cancel₀ PowerSeries.X_ne_zero hab
  have hInv : Module.Invertible Zq G.I := Module.Invertible.congr
    (LinearEquiv.ofInjective μ hμ ≪≫ₗ
      LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton h).trans hI.symm))
  refine ⟨G, N, hI, hc, hInv, fun ℓ => (hd ℓ).1, ?_⟩
  let J := (G.J p).map (toCompletedBase G p)
  let e : J := ⟨toCompletedBase G p (N.d p),
    Ideal.mem_map_of_mem _ (N.generates p ▸ Ideal.mem_span_singleton_self _)⟩
  have hJ : J = Ideal.span {e.val} := by
    dsimp only [J, e]
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  let π := Ideal.Quotient.mk J
  let ζ := π (toCompletedBase G p (1 + h))
  let : Algebra (Zq ⧸ G.I) (CompletedBase G p ⧸ J) := (completedResidue G p).toAlgebra
  let g := (adamsConormal_existsUnique (G := G) p).exists.choose
  obtain ⟨b, hb⟩ := cyclotomic_completed_equiv G hI p
  obtain ⟨red, hred⟩ := cyclotomic_zmod_residue p G N (hd p).1 b hb
  let : Nontrivial (CompletedBase G p ⧸ J) := red.domain_nontrivial
  have hbe : b e.val ≠ 0 := by
    intro hz
    have hat := congrArg PowerSeries.constantCoeff hz
    dsimp only [e] at hat
    rw [hb, (hd p).1, QCrys.map_qInteger, QCrys.map_qInteger] at hat
    simp only [map_add, map_one, PowerSeries.map_X, PowerSeries.constantCoeff_X, add_zero,
      QCrys.qInteger_one_left, map_zero] at hat
    exact Nat.cast_ne_zero.mpr p.property.ne_zero hat
  have heReg : IsLeftRegular e.val := fun a c heq => b.injective
    (mul_left_cancel₀ hbe (by simpa only [map_mul] using congrArg b heq))
  have heInj := principal_cotangent_injective J e hJ heReg
  have heNonzero : J.toCotangent e ≠ 0 := by
    intro hz
    have hz' : (1 : CompletedBase G p ⧸ J) • J.toCotangent e =
        (0 : CompletedBase G p ⧸ J) • J.toCotangent e := by
      rw [one_smul, zero_smul, hz]
    exact one_ne_zero (heInj hz')
  have hformula : g (1 ⊗ₜ[Zq ⧸ G.I] G.I.toCotangent x) = (ζ - 1) • J.toCotangent e := by
    obtain ⟨y, hy, hgy⟩ := (adamsConormal_existsUnique (G := G) p).exists.choose_spec x
    have hx : G.phi p h = h * N.d p := by
      rw [← add_sub_cancel_left 1 h, map_sub, map_one, cyclotomic_adams_q G p (hd p).2,
        ← QCrys.qInteger_mul_sub_one, add_sub_cancel_left, mul_comm, (hd p).1]
    have hval : y = (toCompletedBase G p h) • e := by
      apply Subtype.ext
      rw [hy]
      exact (congrArg (toCompletedBase G p) hx).trans (map_mul _ _ _)
    have hz : ζ - 1 = π (toCompletedBase G p h) := by
      dsimp only [ζ]
      rw [map_add, map_one, map_add, map_one, add_sub_cancel_left]
    rw [hgy, hval, hz]
    exact map_smul _ _ _
  refine ⟨x, e, rfl, rfl, heNonzero, fun hu => not_isUnit_zero (hred ▸ hu.map red), ?_, hformula⟩
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (J.toCotangent e)
  obtain ⟨a, ha⟩ := tensor_cotangent_image G.I x hi g _ _ hformula v
  have hsmul : ((ζ - 1) * a) • J.toCotangent e = (1 : CompletedBase G p ⧸ J) • J.toCotangent e := by
    rw [mul_smul, ← ha, hv, one_smul]
  have hu := heInj hsmul
  have hz := congrArg red hu
  rw [map_mul, hred, zero_mul, map_one] at hz
  exact zero_ne_one hz

end Cyclotomic

/-- Paper: Complete Equation (II.3.8.2.4), p. 208. On a smooth affine one can apply
the coefficient Frobenius to the prismatic cohomology of the ordinary
fibre or take prismatic cohomology of its geometric Frobenius pullback.
The latter computes the indicated specialization of the Adams diagonal. -/
theorem crystalline_frobenius_pullback {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) (D : MarkedDiagram N V p) (_hD : D.IsAdamsDiagonal) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let q := Ideal.Quotient.mk IB
    let k := S ⧸ Ideal.span {(p.val : S)}
    let ρ := (Ideal.Quotient.mk (Ideal.span {(p.val : S)})).comp
      (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
    let ordinary : CommAlgCat.{u} k := letI := ρ.toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ Fk : k →+* k, (∀ x, Fk x = x ^ p.val) ∧
    let twisted : CommAlgCat.{u} k := letI := (Fk.comp ρ).toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ δ : DeltaRing p.val S, letI := δ
    let φ := DeltaRing.frobenius p.val S
    (∀ b, φ (q b) = q (completedFrobenius p N b)) ∧
      ∃ (E : RelativeCech p ordinary) (F : RelativeCech p twisted),
        Nonempty ((pComp S).obj ((scalarExtension φ).obj (affineComplex E.rings)) ≅
          affineComplex F.rings) ∧
        Nonempty (affineComplex F.rings ≅ (scalarExtension q).obj (affineComplex D.algebras)) := by sorry

section TorusWeights

private theorem torus_weight_differential (j : ℤ) :
    torusLogDifferential ℤ (LaurentPolynomial.T j) = j • LaurentPolynomial.T j := by
  have h : AddMonoidAlgebra.coeffLinearEquiv ℤ (LaurentPolynomial.T j : LaurentPolynomial ℤ) =
      Finsupp.single j (1 : ℤ) := rfl
  simp only [torusLogDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    smul_eq_mul, mul_one, Int.cast_smul_eq_zsmul]

private def torusWeightCoeff (j : ℤ) : LaurentPolynomial ℤ →ₗ[ℤ] ℤ :=
  (Finsupp.lapply j).comp (AddMonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private theorem torus_weight_detected (p : Nat.Primes) (j : ℤ) (hj : (j : ZMod p.val) = 0) :
    let m := Ideal.span {(p.val : ℤ)}
    let d := AdicCompletion.map m (torusLogDifferential ℤ)
    (LinearMap.range d).mkQ (AdicCompletion.of m _ (LaurentPolynomial.T j)) ≠ 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  intro m d hz
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  let c := torusWeightCoeff j
  have hc : c ∘ₗ torusLogDifferential ℤ = j • c := by
    apply AddMonoidAlgebra.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    show c (torusLogDifferential ℤ (LaurentPolynomial.T i)) = j • c (LaurentPolynomial.T i)
    rw [torus_weight_differential, map_zsmul]
    by_cases h : i = j
    · rw [h]
    · have hi : c (LaurentPolynomial.T i) = 0 := by
        show (Finsupp.single i (1 : ℤ)) j = 0
        exact Finsupp.single_eq_of_ne (Ne.symm h)
      rw [hi, smul_zero, smul_zero]
  let red := (Int.quotientSpanNatEquivZMod p.val).toRingHom.comp
    (AdicCompletion.evalOneₐ m).toRingHom
  have he := congrArg (fun z => red (AdicCompletion.map m c z)) hx
  have hjc : c (LaurentPolynomial.T j) = 1 := Finsupp.single_eq_same
  have hcomp : AdicCompletion.map m c (d x) = j • AdicCompletion.map m c x := by
    rw [AdicCompletion.map_comp_apply, hc, map_zsmul]
    rfl
  rw [hcomp, map_zsmul, zsmul_eq_mul, hj, zero_mul, AdicCompletion.map_of, hjc] at he
  have hone : red (AdicCompletion.of m ℤ 1) = 1 := map_one red
  exact zero_ne_one (he.trans hone)

private theorem torus_two_unit (p : Nat.Primes) (hp : p.val ≠ 2) :
    IsUnit (2 : AdicCompletion (Ideal.span {(p.val : ℤ)}) ℤ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let m : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  let e := AdicCompletion.evalOneₐ m
  have hm : m.FG := Submodule.fg_span_singleton _
  have : IsAdicComplete (m.map (algebraMap ℤ (AdicCompletion m ℤ))) (AdicCompletion m ℤ) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hm)
  have hker : RingHom.ker e.toRingHom ≤ Ring.jacobson (AdicCompletion m ℤ) := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map m hm]
    exact IsAdicComplete.le_jacobson _
  let : IsLocalHom e.toRingHom :=
    (RingHom.isLocalHom_iff_ker_le_jacobson (AdicCompletion.evalOneₐ_surjective m)).mpr hker
  apply isUnit_of_map_unit e.toRingHom
  let b := Int.quotientSpanNatEquivZMod p.val
  have hu : IsUnit (2 : ZMod p.val) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hd : p.val ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p.val).mp h
    exact hp (le_antisymm (Nat.le_of_dvd (by decide) hd) p.property.two_le)
  simpa only [map_ofNat] using hu.map b.symm.toRingHom

private theorem torus_weight_substitution (p : ℕ) :
    let ψ := (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (p • AddMonoidHom.id ℤ)).toLinearMap
    (∀ j : ℤ, ψ (LaurentPolynomial.T j) = LaurentPolynomial.T (p • j)) ∧
    torusLogDifferential ℤ ∘ₗ ψ = (p • ψ) ∘ₗ torusLogDifferential ℤ := by
  intro ψ
  have hψ (j : ℤ) : ψ (LaurentPolynomial.T j) = LaurentPolynomial.T (p • j) :=
    AddMonoidAlgebra.mapDomain_single
  refine ⟨hψ, ?_⟩
  apply AddMonoidAlgebra.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  show torusLogDifferential ℤ (ψ (LaurentPolynomial.T j)) =
    p • ψ (torusLogDifferential ℤ (LaurentPolynomial.T j))
  rw [hψ, torus_weight_differential, torus_weight_differential, map_zsmul, hψ, smul_assoc]

end TorusWeights

/-- Paper: Complete Example II.3.8.2.2, p. 208. In the completed logarithmic de Rham
complex of the torus, the constant logarithmic form survives. Weight two
has order two at p = 2 and primitive t²/2 at every odd prime. -/
theorem torus_completed_weights :
    let m := Ideal.span {(p.val : ℤ)}
    let T := fun j : ℤ => AdicCompletion.of m (LaurentPolynomial ℤ) (LaurentPolynomial.T j)
    let d := AdicCompletion.map m (torusLogDifferential ℤ)
    let cls := (LinearMap.range d).mkQ
    (∀ j : ℤ, d (T j) = j • T j) ∧ cls (T 0) ≠ 0 ∧
      (p.val = 2 → addOrderOf (cls (T 2)) = 2) ∧
      (p.val ≠ 2 → ∃ a, 2 • a = T 2 ∧ d a = T 2) ∧
      let subst := AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (p.val • AddMonoidHom.id ℤ)
      let φ := AdicCompletion.map m subst.toLinearMap
      ∃ F : (AdicCompletion m (LaurentPolynomial ℤ) ⧸ LinearMap.range d) →ₗ[AdicCompletion m ℤ]
          (AdicCompletion m (LaurentPolynomial ℤ) ⧸ LinearMap.range d),
        (∀ x, F (cls x) = cls (p.val • φ x)) ∧ F (cls (T 0)) = p.val • cls (T 0) := by
  intro m T d cls
  have hd (j : ℤ) : d (T j) = j • T j := by
    dsimp only [d, T]
    rw [AdicCompletion.map_of, torus_weight_differential, map_zsmul]
  refine ⟨hd, torus_weight_detected p 0 (Int.cast_zero), ?_, ?_, ?_⟩
  · intro hp
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have htwo : d (T 2) = 2 • T 2 := hd 2
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← htwo]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    · apply torus_weight_detected p 2
      rw [hp]
      decide
  · intro hp
    obtain ⟨v, hv⟩ := torus_two_unit p hp
    have hmul (x : AdicCompletion m (LaurentPolynomial ℤ)) :
        2 • ((↑v⁻¹ : AdicCompletion m ℤ) • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul (R := AdicCompletion m ℤ)]
      show (2 : AdicCompletion m ℤ) • ((↑v⁻¹ : AdicCompletion m ℤ) • x) = x
      rw [← hv, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    refine ⟨(↑v⁻¹ : AdicCompletion m ℤ) • T 2, hmul _, ?_⟩
    have htwo : d (T 2) = 2 • T 2 := hd 2
    rw [map_smul, htwo, ← smul_comm (2 : ℕ), hmul]
  · intro subst φ
    obtain ⟨hsubst, hcomm⟩ := torus_weight_substitution p.val
    have hφ : d ∘ₗ φ = (p.val • φ) ∘ₗ d := by
      dsimp only [d, φ]
      rw [AdicCompletion.map_comp, ← map_nsmul, AdicCompletion.map_comp, hcomm]
    let F := (LinearMap.range d).mapQ (LinearMap.range d) (p.val • φ) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨φ y, LinearMap.congr_fun hφ y⟩)
    have hF (x : AdicCompletion m (LaurentPolynomial ℤ)) :
        F (cls x) = cls (p.val • φ x) := rfl
    have hzero : φ (T 0) = T 0 := by
      dsimp only [φ, T]
      rw [AdicCompletion.map_of, hsubst, nsmul_zero]
    exact ⟨F, hF, by rw [hF, hzero, map_nsmul]⟩

section Forms

variable {T : Type u} [CommRing T] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of T))
/-- Paper: Complete §II.3.8.3. The coefficient sheaf of the relative de Rham
complex is the inverse image of the structure sheaf of the base. -/
@[expose] def formBaseRing : TopCat.Sheaf RingCat.{u} Y.carrier :=
  AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf)

/-- Paper: Complete §II.3.9.4. Evaluation of inverse-image base modules on the
whole scheme, with scalars restricted along the structural map from T. -/
def formSections : (_root_.SheafOfModules.{u} (formBaseRing g)) ⥤ ModuleCat.{u} T :=
  let F := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app
    (Spec (CommRingCat.of T)).sheaf
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  let ρ := ((F.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom
  _root_.SheafOfModules.evaluation (formBaseRing g) (op ⊤) ⋙ ModuleCat.restrictScalars ρ

/-- Paper: Complete §II.3.9.4. Sections take zero morphisms to zero. -/
theorem formSections_zero : (formSections g).PreservesZeroMorphisms := by
  constructor
  intro M N
  rfl

/-- Paper: Complete §II.3.9.4. A bounded-below resolution by injectives exists
for the relative de Rham complex and for each individual sheaf of forms. -/
theorem formResolution (K : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ) :
    ∃ L : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ, (∀ j, Injective (L.X j)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let : EnoughInjectives (_root_.SheafOfModules.{u} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hinj, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let : L.IsStrictlyGE 0 := hL
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor (_root_.SheafOfModules.{u} (formBaseRing g))
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, fun j => hinj (j : ℤ), k,
    (HomologicalComplex.quasiIso_extendMap_iff k e).mp ?_⟩
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

/-- Paper: Complete §II.3.9.4. Hypercohomology over the indicated affine base,
computed by taking global sections of a bounded-below injective model. -/
def formHypercohomology (K : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ) : DerivedCategory (ModuleCat.{u} T) :=
  letI := formSections_zero g
  let L := (formResolution g K).choose
  DerivedCategory.Q.obj (((formSections g).mapHomologicalComplex _).obj
    (L.extend ComplexShape.embeddingUpNat))

end Forms

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. With the conormal oriented by dₚ, a
decomposable differential symbol is the Čech cup product of its degree-one
Bocksteins. Boundaries are the alternating cofaces. The image in cochains
modulo boundaries is precisely the closed classes. -/
theorem hodgeTate_symbols {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) (D : MarkedDiagram N V p) (_hD : D.IsAdamsDiagonal) (j : ℕ) :
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let n := j+1
    let Ω := ⋀[R]^n (KaehlerDifferential A₀ R)
    let W := C ⊗[A₀] Ω
    let m := Ideal.span {(p.val : C)}
    let Jq := fun a : SimplexCategory => J.map (algebraMap B (D.algebras.obj a))
    let red := fun a : SimplexCategory => Ideal.Quotient.mk (Jq a)
    let d := fun a : ℕ => ∑ i : Fin (a+2), ((-1 : ℤ) ^ i.val) •
      (D.algebras.map (SimplexCategory.δ i)).hom.toRingHom.toAddMonoidHom
    let boundaries := ((red ⦋n⦌).toAddMonoidHom.comp (d j)).range
    let q := QuotientAddGroup.mk' boundaries
    let edge := fun i : Fin n => SimplexCategory.intervalEdge i.val 1 i.isLt
    ∃ symb : AdicCompletion m W →+ ((D.algebras.obj ⦋n⦌ ⧸ Jq ⦋n⦌) ⧸ boundaries),
      Function.Injective symb ∧
      (∀ z, q (red ⦋n⦌ z) ∈ symb.range ↔ red ⦋n+1⦌ (d n z) = 0) ∧
      ∀ (x : Fin n → R) (w : Fin n → D.algebras.obj ⦋0⦌),
        (∀ i, red ⦋0⦌ (w i) = (D.point ⦋0⦌).mark (pullbackCoordinate G R p (x i))) →
        ∃ b : Fin n → D.algebras.obj ⦋1⦌,
          (∀ i, d 0 (w i) = algebraMap B _ (toCompletedBase G p (N.d p)) * b i) ∧
          ∀ r : R, let form := r • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (x i))
            let coeff : (D.algebras.obj ⦋n⦌) ⧸ Jq ⦋n⦌ := (D.point ⦋n⦌).mark (pullbackCoordinate G R p r)
            symb (AdicCompletion.of m W (1 ⊗ₜ[A₀] form)) =
              q (coeff * red ⦋n⦌ (∏ i, (D.algebras.map (edge i)).hom (b i))) := by
  exact hodgeTate_symbols_of_bijective N p V D _hD j
    (HodgeTateCup.comparison_bijective p D _hD (j+1))

/-- Paper: Complete Equation (II.3.8.3.3), p. 210. The first-quadrant Hodge–Tate
spectral sequence on the Adams pullback. Étale cohomology of continuous
forms is computed on its algebraic model by derived p-completion of the
cohomology complex of the coherent sheaf of forms. The filtration of each
abutment is finite, with its displayed stable page as associated graded.
Twisting by weight n gives conormal weight n−j in bidegree (i,j). -/
theorem hodgeTate_spectralSequence [Smooth f] (n : ℤ) :
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let Ω := relativeDeRhamComplex g
    let L := ModuleCat.of C J.Cotangent
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
    let Kbar := (scalarExtension (Ideal.Quotient.mk J)).obj K
    let target := fun d : ℕ => ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (d : ℤ)).obj Kbar)
      ⊗[C] linePower L n
    ∃ E : SpectralSequence (ModuleCat.{u} C) (fun r => ComplexShape.spectralSequenceNat (r,1-r)) 2,
      (∀ i j : ℕ, let forms := (CochainComplex.single₀ _).obj (Ω.X j)
        let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (i : ℤ)).obj
          ((pComp C).obj (formHypercohomology g forms))
        Nonempty ((E.page 2).X (i,j) ≅ ModuleCat.of C (H ⊗[C] linePower L (n-j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule C (target d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d →
          Nonempty ((E.page (d+2)).X (i,j) ≅
            ModuleCat.of C (F i ⧸ (F (i+1)).comap (F i).subtype)) := by sorry

/-- Paper: Complete Example II.3.8.3.3, p. 210. On the multiplicative group dlog t is
represented by t⁻¹ times the Bockstein of t. In a generator e of J, divide
the first alternating coface of a lift of t by e before reduction. The
result is defined up to a boundary. Cohomology above degree one vanishes. -/
theorem torus_hodgeTate :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let R := LaurentPolynomial A₀
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    let e := toCompletedBase G p (N.d p)
    let T : CommAlgCat.{u} C := adamsPullback G R p
    ∃ (V : Chart G R) (D : MarkedDiagram N V p), D.IsAdamsDiagonal ∧
      let K := (scalarExtension (Ideal.Quotient.mk J)).obj (affineComplex D.algebras)
      let H := fun i : ℤ => (DerivedCategory.homologyFunctor (ModuleCat.{u} C) i).obj K
      let t := pullbackCoordinate G R p (LaurentPolynomial.T 1)
      let ti := pullbackCoordinate G R p (LaurentPolynomial.T (-1))
      let red := fun (a : SimplexCategory) => Ideal.Quotient.mk (J.map (algebraMap B (D.algebras.obj a)))
      let J₁ : Ideal (D.algebras.obj ⦋1⦌) := J.map (algebraMap B (D.algebras.obj ⦋1⦌))
      let inverse : (D.algebras.obj ⦋1⦌) ⧸ J₁ := (D.point ⦋1⦌).mark ti
      let d := fun x : D.algebras.obj ⦋0⦌ =>
        (D.algebras.map (SimplexCategory.δ 0)).hom x - (D.algebras.map (SimplexCategory.δ 1)).hom x
      Nonempty (H 0 ≃ₗ[C] T) ∧ Nonempty (H 1 ≃ₗ[C] T) ∧ (∀ i : ℕ, IsZero (H (i+2))) ∧
        ∀ w : D.algebras.obj ⦋0⦌, red ⦋0⦌ w = (D.point ⦋0⦌).mark t →
          ∃ b : D.algebras.obj ⦋1⦌, d w = algebraMap B _ e * b ∧
            let logClass := inverse * (Ideal.Quotient.mk J₁ b)
            (Nontrivial C → ∀ z, logClass ≠ red ⦋1⦌ (d z)) ∧
              ∀ u : Bˣ, ∃ b', d w = algebraMap B _ ((u : B) * e) * b' ∧
                inverse * (Ideal.Quotient.mk J₁ b') =
                  red ⦋1⦌ (algebraMap B _ (↑u⁻¹ : B)) * logClass := by sorry

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The Laurent coefficients of a
relative Čech–Alexander presentation on a smooth formal affine over
a perfect prism, including after passage to an étale chart. Both the
localization maps and Frobenius commute with every substitution. -/
structure RelativeLaurent {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T]
    [δ : DeltaRing p.val T] {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
    (D : RelativeCech p R) (e : T) where
  rings : CosimplicialObject CommRingCat.{u}
  loc (a : SimplexCategory) : D.rings.obj a →+* rings.obj a
  localizes (a : SimplexCategory) :
    letI := (loc a).toAlgebra
    IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      algebraMap T (D.rings.obj a) ((DeltaRing.frobenius p.val T)^[n] e)))) (rings.obj a)
  natural {a b : SimplexCategory} (θ : a ⟶ b) (x : D.rings.obj a) :
    (rings.map θ).hom (loc a x) = loc b ((D.rings.map θ).hom x)
  frob : rings ⟶ rings
  frob_loc (a : SimplexCategory) (x : D.rings.obj a) :
    (frob.app a).hom (loc a x) = loc a (@DeltaRing.frobenius p.val _ _ _ (D.point a).delta x)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The derived sections of nearby cycles
on the smooth formal-affine basis over the perfect target. A smooth
algebraic affine model can be replaced by any étale affine over it. On
the generic side one inverts p after completing the chosen affine. The
transition squares compare the towers used for continuous ℤₚ-coefficients. -/
theorem nearbyCycles_affineBasis {T : Type u} [CommRing T] (p : Nat.Primes) [Fact p.val.Prime]
    [δ : DeltaRing p.val T] (P : Prism p.val T) (_hb : P.IsBounded)
    (_perf : Function.Bijective (DeltaRing.frobenius p.val T)) (e : T)
    (_he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (_smooth : Algebra.Smooth (T ⧸ P.ideal) R) :
    (∃ D : RelativeCech p R, Nonempty (RelativeLaurent D e)) ∧
    ∀ (D : RelativeCech p R) (E : RelativeLaurent D e),
      let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
      let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
      let m := fun r : ℕ => p.val ^ (r+1)
      let Z := fun r => AddCommGrpCat.of (ULift.{u+1} (ZMod (m r)))
      let constant := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}
      let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
      let alt := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
      let K := (alt.obj (E.rings ⋙ U)).extend ComplexShape.embeddingUpNat
      let φ := HomologicalComplex.extendMap (alt.map (Functor.whiskerRight E.frob U)) ComplexShape.embeddingUpNat
      let fibre := (CochainComplex.mappingCone (𝟙 _ - φ))⟦(-1 : ℤ)⟧
      let mult := fun r => m r • 𝟙 fibre
      let lift := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
      ∃ (I : ∀ r, InjectiveResolution (constant.obj (Z r))) (O : Y.Etale), Nonempty (IsTerminal O) ∧
        let sections := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op O)
        let glob := sections.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
        let ext := ComplexShape.embeddingUpNat
        ∃ cmp : ∀ r, glob.obj ((I r).cocomplex.extend ext) ≅ lift.obj (CochainComplex.mappingCone (mult r)),
          (∀ r, Nonempty (lift.obj (CochainComplex.mappingCone (mult r)) ≅
            lift.obj (finiteFixedPoints K φ (m r)))) ∧
          ∀ r, ∃ (π : Z (r+1) ⟶ Z r) (α : (I (r+1)).cocomplex ⟶ (I r).cocomplex)
            (sq : mult (r+1) ≫ 𝟙 fibre = (p.val • 𝟙 fibre) ≫ mult r),
            (∀ x : ZMod (m (r+1)), (π (ULift.up x)).down =
              ZMod.castHom (show m r ∣ m (r+1) from pow_dvd_pow _ (Nat.le_succ _)) _ x) ∧
            (I (r+1)).ι ≫ α = (CochainComplex.single₀ _).map (constant.map π) ≫ (I r).ι ∧
            glob.map (HomologicalComplex.extendMap α ext) ≫ (cmp r).hom =
              (cmp (r+1)).hom ≫ lift.map (CochainComplex.mappingCone.map _ _ _ _ sq) := by sorry

-- TODO(later): needs the formal small étale site and the adic nearby-cycles
-- morphism to assemble (5.5.1) as a single equivalence of derived sheaves.

section CrystallinePoint

private def emptyRelativeCech (p : Nat.Primes) [Fact p.val.Prime]
    {T : Type u} [CommRing T] [δ : DeltaRing p.val T] (P : Prism p.val T) (hP : P.IsBounded)
    (m : Ideal T) (hm : P.ideal = m) : RelativeCech p (CommAlgCat.of (T ⧸ m) (T ⧸ m)) := by
  let k := T ⧸ m
  let U := CommAlgCat.of T T
  have hmap : m.map (algebraMap T U) = m := by rw [Algebra.algebraMap_self, Ideal.map_id]
  let em := Ideal.quotEquivOfEq hmap.symm
  have hem (x : T) : em (Ideal.Quotient.mk m x) = Ideal.Quotient.mk _ x :=
    Ideal.quotEquivOfEq_mk hmap.symm x
  let Z : RelativeMark p (CommAlgCat.of k k) U :=
    { delta := δ
      prism := P
      bounded := hP
      ideal_eq := hm.trans hmap.symm
      delta_base := fun x => by rw [Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
      mark := em.toRingHom
      over_base := hem }
  refine
    { generators := ∅
      generates := ?_
      rings := (Functor.const _).obj U
      point := fun _ => Z
      lifts := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      residue := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      substitution := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      natural_delta := fun _ _ => rfl
      universal := ?_ }
  · rw [Finset.coe_empty, Algebra.adjoin_empty]
    exact top_unique fun x _ => (⊥ : Subalgebra k k).algebraMap_mem x
  · intro a Q W v hv
    let g : U ⟶ Q := CommAlgCat.ofHom (Algebra.ofId T Q)
    refine ⟨g, ⟨fun x => (W.delta_base x).symm,
      fun i => (Finset.notMem_empty i.2.val i.2.property).elim, ?_⟩, ?_⟩
    · intro x y hxy
      have hx : x = Ideal.Quotient.mk m y := em.injective (hxy.trans (hem y).symm)
      rw [hx]
      exact W.over_base y
    · intro q _
      apply CommAlgCat.hom_ext
      exact AlgHom.ext fun x => q.hom.commutes x

private theorem empty_relative_laurent (p : Nat.Primes) [Fact p.val.Prime]
    {T : Type u} [CommRing T] [DeltaRing p.val T] (P : Prism p.val T) (hP : P.IsBounded)
    (m : Ideal T) (hm : P.ideal = m) (e : T)
    (hφ : DeltaRing.frobenius p.val T = RingHom.id T) :
    Nonempty (RelativeLaurent (emptyRelativeCech p P hP m hm) e) := by
  let L := Localization.Away e
  refine ⟨{
    rings := (Functor.const _).obj (CommRingCat.of L)
    loc := fun _ => algebraMap T L
    localizes := ?_
    natural := fun _ _ => rfl
    frob := 𝟙 _
    frob_loc := ?_ }⟩
  · intro a
    show @IsLocalization T _ (Submonoid.closure (Set.range (fun n : ℕ =>
      algebraMap T T ((DeltaRing.frobenius p.val T)^[n] e)))) L _ (algebraMap T L).toAlgebra
    rw [toAlgebra_algebraMap]
    simp only [hφ, RingHom.coe_id, Function.iterate_id, id_eq, Algebra.algebraMap_self_apply,
      Set.range_const, ← Submonoid.powers_eq_closure]
    infer_instance
  · intro a x
    show algebraMap T L x = algebraMap T L (DeltaRing.frobenius p.val T x)
    rw [hφ]
    rfl

private theorem constant_coface_degree_zero {D : Type*} [Category D] [Abelian D] (U : D) :
    Nonempty (DerivedCategory.Q.obj
        ((AlgebraicTopology.constantAlternatingCofaceMapComplex U).extend ComplexShape.embeddingUpNat) ≅
      (DerivedCategory.singleFunctor D 0).obj U) := by
  let K := AlgebraicTopology.constantAlternatingCofaceMapComplex U
  have hd : K.d 0 1 = 0 := AlgebraicTopology.constantAlternatingCofaceMapComplex_d_zero_one U
  let i : U ⟶ K.X 0 := 𝟙 U
  have hi : i ≫ K.d 0 1 = 0 := by rw [hd, comp_zero]
  let t := (CochainComplex.fromSingle₀Equiv K U).symm ⟨i, hi⟩
  have ht : QuasiIso t := by
    constructor
    intro j
    rcases j with _ | j
    · rw [CochainComplex.quasiIsoAt₀_iff]
      let q := (HomologicalComplex.shortComplexFunctor' D (.up ℕ) 0 0 1).map t
      let hq := ShortComplex.LeftHomologyMapData.ofZeros q
        (HomologicalComplex.single_obj_d (.up ℕ) 0 U 0 0)
        (HomologicalComplex.single_obj_d (.up ℕ) 0 U 0 1)
        (K.shape 0 0 (by simp)) hd
      apply hq.quasiIso_iff.mpr
      show IsIso q.τ₂
      show IsIso (t.f 0)
      rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      exact inferInstanceAs (IsIso (𝟙 U))
    · apply (quasiIsoAt_iff_exactAt t _
        (HomologicalComplex.exactAt_single_obj _ _ U _ (Nat.succ_ne_zero _))).mpr
      exact AlgebraicTopology.constantAlternatingCofaceMapComplex_exactAt U _ (Nat.succ_pos _)
  let e := ComplexShape.embeddingUpNat
  have : QuasiIso (HomologicalComplex.extendMap t e) :=
    (HomologicalComplex.quasiIso_extendMap_iff t e).mpr ht
  exact ⟨(asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap t e))).symm ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso e U 0 0 rfl)⟩

end CrystallinePoint

/-- Paper: Complete Equation (II.3.8.2.4), p. 208. At the point of the crystalline prism
(ℤₚ,p), the empty presentation computes ℤₚ in degree zero and the
coefficient Frobenius fixes every scalar. -/
theorem crystalline_point_chart (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let T := PadicInt p.val
    let k := T ⧸ Ideal.span {(p.val : T)}
    ∃ δ : DeltaRing p.val T, letI := δ
    ∃ (P : Prism p.val T) (E : RelativeCech p (CommAlgCat.of k k)),
      P.ideal = Ideal.span {(p.val : T)} ∧ P.IsBounded ∧
        (∀ t : T, DeltaRing.frobenius p.val T t = t) ∧ E.generators = ∅ ∧ Nonempty (RelativeLaurent E (p.val : T)) ∧
        Nonempty (affineComplex E.rings ≅ (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of T T)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  intro T k
  let m : Ideal T := Ideal.span {(p.val : T)}
  have hreg : IsRegular (p.val : T) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hLift : DeltaRing.IsFrobeniusLift p.val (RingHom.id T) := by
    apply (DeltaRing.isFrobeniusLift_iff _).mpr
    intro x
    change (p.val : PadicInt p.val) ∣ x - x ^ p.val
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  let δ := DeltaRing.ofFrobeniusLift hreg _ hLift
  let : DeltaRing p.val T := δ
  have hφ : DeltaRing.frobenius p.val T = RingHom.id T := DeltaRing.frobenius_ofFrobeniusLift _ _ hLift
  have : IsAdicComplete m T := by
    show IsAdicComplete (Ideal.span {(p.val : PadicInt p.val)}) (PadicInt p.val)
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hcomp : TauCeti.IsDerivedComplete m T := TauCeti.IsDerivedComplete.of_isAdicComplete
  let P := Prism.ofIsDistinguished hreg
    (DeltaRing.isDistinguished_natCast_self (IsAdicComplete.le_jacobson m (Ideal.mem_span_singleton_self _)))
    (by rw [sup_idem]; exact hcomp)
  have hP : P.ideal = m := Prism.ofIsDistinguished_ideal _ _ _
  have hb := P.isBounded_of_natCast_mem (hP ▸ Ideal.mem_span_singleton_self (p.val : T))
  let E := emptyRelativeCech p P hb m hP
  refine ⟨δ, P, E, hP, hb, fun x => RingHom.congr_fun hφ x, rfl,
    empty_relative_laurent p P hb m hP (p.val : T) hφ, ?_⟩
  exact constant_coface_degree_zero (ModuleCat.of T T)

/-- Paper: Complete Example II.3.9.4.1, p. 217. The coefficient presheaf of units takes
an étale scheme to its invertible global functions, written additively. -/
@[expose] def unitsPresheaf (Y : Scheme.{u}) : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  (Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}

/-- Paper: Complete Example II.3.9.4.1, p. 217. The étale multiplicative group is the
associated abelian sheaf of invertible regular functions. -/
@[expose] def etaleUnits (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} :=
  (presheafToSheaf Y.smallEtaleTopology _).obj (unitsPresheaf Y)

/-- Paper: Complete §II.3.8.4. The étale inverse Tate line in the projective
bundle description. On every étale object the relative H² of P¹ with
constant coefficients is the dual of μ at that precision. Duality is an
isomorphism of sheaves, expressed on sections and their restrictions. -/
theorem projectiveLine_etaleTwist (R : Type u) [CommRing R] (p : Nat.Primes)
    (_hp : IsUnit (p.val : R)) (r : ℕ+) :
    let Y := Spec (CommRingCat.of R)
    let π := projectiveLineMap R
    let X := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)
    let m := p.val ^ r.val
    let coeff := fun Z : Scheme.{u} => (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))
    let Gm := etaleUnits Y
    let μ := kernel (m • 𝟙 Gm)
    let μnext := kernel ((m * p.val) • 𝟙 Gm)
    let direct := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
      (Functor.whiskeringLeft _ _ _).obj (Stacks.EtaleCohomology.smallEtaleBaseChange π).op
    (∃ transition : μnext ⟶ μ, Epi transition ∧
      transition ≫ kernel.ι (m • 𝟙 Gm) = kernel.ι ((m * p.val) • 𝟙 Gm) ≫ (p.val • 𝟙 Gm)) ∧
    ∃ I : InjectiveResolution (coeff X),
      let C := (direct.mapHomologicalComplex _).obj I.cocomplex
      let H := (presheafToSheaf Y.smallEtaleTopology _).obj (C.homology 2)
      ∃ d : ∀ V : Y.Etale, H.obj.obj (op V) ≃+
          ((Over.forget V).op ⋙ μ.obj ⟶ (Over.forget V).op ⋙ (coeff Y).obj),
        ∀ {V W : Y.Etale} (f : W ⟶ V) (x : H.obj.obj (op V)) (U : Over W),
          (d W (H.obj.map f.op x)).app (op U) = (d V x).app (op ((Over.map f).obj U)) := by sorry

section Cyclotomic
local notation "Zq" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : Zq)

/-- Paper: Complete Example II.3.8.4.2, p. 211. Fontaine's prism and the empty chart of
the point realize the perfect-target hypotheses jointly. The image of q is
the Teichmüller representative of a compatible system above a primitive
p-th root. The image of [p]q generates the kernel of θ. -/
theorem cyclotomic_perfect_point (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let O := ↥(PadicComplexInt p.val)
    ∃ hn : Fact (¬ IsUnit (p.val : O)), letI := hn
    ∃ hc : IsAdicComplete (Ideal.span {(p.val : O)}) O, letI := hc
    let tilt := _root_.PreTilt O p.val
    let W := _root_.WittVector p.val tilt
    let θ := _root_.WittVector.fontaineTheta O p.val
    ∃ (v : tilt) (G : GlobalPrism Zq) (N : Normalization G),
      G.I = Ideal.span {h} ∧ G.IsICrystalline ∧
      (∀ ℓ, N.d ℓ = QCrys.qInteger (1+h) ℓ.val) ∧
      IsPrimitiveRoot (_root_.PreTilt.untilt v) p.val ∧
      ∃ b : CompletedBase G p →+* W, letI := b.toAlgebra
      let B' := CommAlgCat.of (CompletedBase G p) W
      ∃ (P : PerfectTarget p N B') (V : Chart G (Zq ⧸ G.I)) (D : MarkedDiagram N V p),
        V.generators = ∅ ∧ D.IsCechAlexander ∧ Nonempty (LaurentChart P D) ∧
        b (toCompletedBase G p (1+h)) = _root_.WittVector.teichmuller p.val v ∧
        P.e = b (toCompletedBase G p (N.d p)) ∧
        RingHom.ker θ = Ideal.span {(P.e : W)} ∧ Function.Surjective θ ∧
        let red := Ideal.Quotient.mk (Ideal.span {(p.val : W)})
        ∃ e₀ : (W ⧸ Ideal.span {(p.val : W)}) ≃+* tilt,
          (∀ z : W, e₀ (red z) = z.coeff 0) ∧ e₀ (red P.e) = (v - 1) ^ (p.val - 1) ∧
          ∃ dom : IsDomain tilt, letI := dom
          Nonempty (Localization.Away (red P.e) ≃+* FractionRing tilt) ∧ IsAlgClosed (FractionRing tilt) := by sorry

end Cyclotomic

/-- Paper: Complete Example II.3.8.4.2, p. 211. On the tilt field at the geometric
cyclotomic point the map in degrees 0 and 1 is 1 − Frobenius.
Over an algebraically closed characteristic-p field its kernel consists of
the prime field and it is surjective. -/
theorem geometricPoint_artinSchreier (K : Type u) [Field K] [CharP K p.val] [IsAlgClosed K] :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let d := (AddMonoidHom.id K) - (frobenius K p.val).toAddMonoidHom
    d.ker = (ZMod.castHom (dvd_refl p.val) K).toAddMonoidHom.range ∧ Function.Surjective d := by
  classical
  let : Fact p.val.Prime := ⟨p.property⟩
  intro d
  let ι := ZMod.castHom (dvd_refl p.val) K
  have hι (a : ZMod p.val) : ι a ^ p.val = ι a := by
    rw [← map_pow, ZMod.pow_card]
  let P : Polynomial K := Polynomial.X ^ p.val - Polynomial.X
  have hdeg : P.degree = p.val := by
    dsimp only [P]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact_mod_cast p.property.one_lt
  have hP : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  let primeField := Finset.univ.map (⟨ι, ZMod.castHom_injective K⟩ : ZMod p.val ↪ K)
  have hroots : P.roots = primeField.val := by
    apply Polynomial.roots_eq_of_degree_le_card_of_ne_zero _ _ hP
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      simpa only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero,
        Function.Embedding.coeFn_mk]
        using hι a
    · rw [hdeg]
      simp only [primeField, Finset.card_map, Finset.card_univ, ZMod.card, le_refl]
  have heval (x : K) : d x = x - x ^ p.val := rfl
  constructor
  · ext x
    constructor
    · intro hx
      have hx' : P.eval x = 0 := by
        have h := sub_eq_zero.mp (heval x ▸ (AddMonoidHom.mem_ker.mp hx))
        simpa only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
          using h.symm
      have hm := (Polynomial.mem_roots hP).mpr hx'
      rw [hroots] at hm
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hm)
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      show d (ι a) = 0
      rw [heval, hι, sub_self]
  · intro y
    have hd : (P + Polynomial.C y).degree = p.val := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt, hdeg]
      rw [hdeg]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast p.property.pos)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P + Polynomial.C y) (by
      rw [hd]
      exact_mod_cast p.property.ne_zero)
    refine ⟨x, ?_⟩
    have hx' : x ^ p.val - x + y = 0 := by
      simpa only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
    rw [heval]
    linear_combination -hx'

/-- Paper: Complete Equation (II.3.9.3.1), p. 214. The completion of the de Rham
specialization over A₀ is the underlying A₀-complex of the single scalar
extension to S along the ordinary quotient map. The comparison commutes
with the unit map via the completed comparison of Theorem 3.2.4. -/
theorem common_deRham [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
    let M := PrismaticOpen.RGamma f N
    let u := PrismaticOpen.unitClass f N
    let unit := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A)
    let F := derivedReduction G ⋙ pComp A₀
    let Q := scalarExtension (ρ.comp (Ideal.Quotient.mk G.I)) ⋙ (ModuleCat.restrictScalars ρ).mapDerivedCategory
    let cmp := (pComp A₀).map ((deRhamComparison f N hc).hom.app (op ⊤))
    ∃ (e : (pComp A₀).obj ((deRhamSections f).obj (op ⊤)) ≅ Q.obj M)
      (one : F.obj unit ≅ Q.obj unit), F.map u ≫ cmp ≫ e.hom = one.hom ≫ Q.map u := by sorry

/-- Paper: Complete Equation (II.3.9.3.1), p. 214. Extending the global complex M to B and
taking derived p-completion gives Kₚ. Its underlying A-complex is the derived
p-completion of M, and its derived reduction modulo IB agrees with the
derived scalar extension of M from A to S. -/
theorem common_primewise [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    let M := PrismaticOpen.RGamma f N
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj M)
    Nonempty ((ModuleCat.restrictScalars (toCompletedBase G p)).mapDerivedCategory.obj K ≅ (pComp A).obj M) ∧
      Nonempty ((scalarExtension (Ideal.Quotient.mk IB)).obj K ≅
        (scalarExtension ((Ideal.Quotient.mk IB).comp (toCompletedBase G p))).obj M) := by sorry

/-- Paper: Complete §II.3.9.3. A later factorial transition factors through pⁿ
on the earlier level. Both the index inequality and the factorial ratio
are expressed without division of natural numbers. -/
theorem factorial_diagonal_transition {D : Type u} [CommRing D] {H : Ideal D}
    (γ : DividedPowers H) (n r : ℕ+) :
    ∃ s ≥ r.val, ∃ k : ℕ, s.factorial = r.val.factorial * p.val ^ n.val * k ∧
      (pdSystem γ).level s ≤ ((p.val : D) ^ n.val) • (pdSystem γ).level r.val := by
  let s := r.val.factorial * p.val ^ n.val
  have hp : 0 < p.val ^ n.val := pow_pos p.property.pos _
  have hrs : r.val ≤ s :=
    (Nat.self_le_factorial _).trans (Nat.le_mul_of_pos_right _ hp)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.factorial_pos _) hp) (le_refl s)
  refine ⟨s, hrs, k, hk, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(r.val.factorial : D) • ((k : D) * y), ?_, ?_⟩
  · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (γ.pdFiltration r.val).mul_mem_left _ (γ.pdFiltration_antitone hrs hy), rfl⟩
  · have hs : s.factorial = r.val.factorial * p.val ^ n.val * k := hk
    simp only [smul_eq_mul, hs, Nat.cast_mul, Nat.cast_pow]
    ac_rfl

section FactorialReduction

open MonoidalCategory Stacks.Tor CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

private theorem factorial_regular_quotient_tor {R : Type u} [CommRing R]
    (I : Ideal R) (h : R) (hI : I = Ideal.span {h}) (hreg : IsLeftRegular h)
    (M : ModuleCat.{u} R) (hM : IsSMulRegular M h) (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (R ⧸ I))).obj M) := by
  let U := ModuleCat.of R R
  let Q := ModuleCat.of R (R ⧸ I)
  let f : U ⟶ U := ModuleCat.ofHom (LinearMap.mulLeft R h)
  let q : U ⟶ Q := ModuleCat.ofHom I.mkQ
  have hfq : f ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show Ideal.Quotient.mk I (h * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
  let Target := ShortComplex.mk f q hfq
  have hS : Target.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      show Ideal.Quotient.mk I x = 0 ↔ ∃ y, h * y = x
      rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
      exact exists_congr (fun _ => eq_comm)
    · exact hreg
    · exact Submodule.mkQ_surjective I
  have hT : IsZero (((Tor' (ModuleCat.{u} R) n).obj Q).obj M) := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have hten : Mono (f ▷ M) := by
          let e := (TensorProduct.lid R M).toModuleIso
          have he : (f ▷ M) ≫ e.hom = e.hom ≫ ModuleCat.ofHom (h • LinearMap.id) := by
            apply ModuleCat.hom_ext
            apply TensorProduct.ext'
            intro y x
            show TensorProduct.lid R M ((h * y) ⊗ₜ[R] x) = h • TensorProduct.lid R M (y ⊗ₜ[R] x)
            rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, mul_smul]
          have : Mono (ModuleCat.ofHom (h • (LinearMap.id : M →ₗ[R] M))) :=
            (ModuleCat.mono_iff_injective _).mpr hM
          have : Mono ((f ▷ M) ≫ e.hom) := he.symm ▸ inferInstance
          exact mono_of_mono _ e.hom
        let conn := Tor'δFirstZero hS M
        have hmc : Mono conn := mono_Tor'δFirstZero hS M
          (isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M 0)
        have hzero : conn = 0 := (cancel_mono (f ▷ M)).mp
          (((Tor'_composableArrows_exact_first_zero hS M).toIsComplex.zero 2).trans (by rw [zero_comp]))
        let : Mono (0 : ((Tor' (ModuleCat.{u} R) 1).obj Q).obj M ⟶ U ⊗ M) := hzero ▸ hmc
        exact IsZero.of_mono_zero _ (U ⊗ M)
      | succ k =>
        let conn := Tor'δFirst hS M (k + 1)
        have hex := Tor'_composableArrows_exact_first hS M (k + 1)
        have hprev := isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M (k + 1)
        have hx := isZero_Tor'_succ_of_projective (ModuleCat.{u} R) U M k
        let hmono : Mono conn := (hex.exact' 1 2 3).mono_g (hprev.eq_zero_of_src _)
        exact (IsZero.iff_id_eq_zero _).mpr (by
          apply (cancel_mono conn).mp
          rw [Category.id_comp, zero_comp]
          exact hx.eq_zero_of_tgt _)
  exact hT.of_iso (((Tor_iso_Tor' R n).app Q).app M)


private theorem factorial_comparison_of_tor {R Target : Type u} [CommRing R] [CommRing Target]
    (f : R →+* Target) (M : ModuleCat.{u} R)
    (htor : ∀ n : ℕ, 0 < n → IsZero
      (((Tor (ModuleCat.{u} R) n).obj ((ModuleCat.restrictScalars f).obj (ModuleCat.of Target Target))).obj M)) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} f).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) := by
  let ℛ := ModuleCat.restrictScalars.{u} f
  let E := ModuleCat.extendScalars.{u,u,u} f
  let P := projectiveResolution M
  let T := tensorLeft (ℛ.obj (ModuleCat.of Target Target))
  have eT : E ⋙ ℛ ≅ T := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let cn := ComplexShape.down ℕ
  have hq : QuasiIso ((T.mapHomologicalComplex cn).map P.π) :=
    RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor _ _ P htor
  have hπn : QuasiIso ((E.mapHomologicalComplex cn).map P.π) := by
    let e := (Functor.mapHomologicalComplexCompIso eT cn)
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ ℛ).mp
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality P.π).symm)).mpr hq
  let emb := ComplexShape.embeddingDownNat
  let cz := ComplexShape.up ℤ
  have hExt : QuasiIso ((E.mapHomologicalComplex cz).map (HomologicalComplex.extendMap P.π emb)) := by
    let e := fun K => HomologicalComplex.mapHomologicalComplexExtendIso E K emb
    apply (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e _).symm (e _).symm
        (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E _ P.π emb).symm)).mpr
    exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hπn
  have hQ : QuasiIso ((E.mapHomologicalComplex cz).map P.π') := by
    show QuasiIso ((E.mapHomologicalComplex cz).map (HomologicalComplex.extendMap P.π emb ≫ _))
    rw [Functor.map_comp]
    infer_instance
  let D := totalDerivedExtensionScalars.{u,u,0} f
  let : IsIso (D.comparison.app P.cochainComplex) :=
    D.comparison_isIso_of_projective P.cochainComplex 0
  have hn := D.comparison.naturality P.π'
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map P.π') := by
    dsimp only [Functor.comp_map]
    infer_instance
  have : IsIso (D.comparison.app P.cochainComplex ≫
      (E.mapHomologicalComplex cz ⋙ DerivedCategory.Q).map P.π') := by
    dsimp only [Functor.comp_map]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (D.comparison_isIso_of_projective P.cochainComplex 0)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hQ)
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map P.π' ≫
      D.comparison.app ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) :=
    hn.symm ▸ ‹_›
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map P.π') _


private theorem extendScalars_system_of_iso {D : Type u} [CommRing D]
    (F : System D) (a : D) (ha : IsLeftRegular a) (hs : F.Shrinks a) :
    letI := F.of.toAlgebra
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {a}))).map
      (ModuleCat.ofHom (Algebra.linearMap D F.limit))) := by
  let : Algebra D F.limit := F.of.toAlgebra
  let m : Ideal D := Ideal.span {a}
  let q := Ideal.Quotient.mk m
  let ι := ModuleCat.ofHom (Algebra.linearMap D F.limit)
  let E := ModuleCat.extendScalars.{u, u, u} q
  let m' := m.map (algebraMap D F.limit)
  let s := Ideal.quotEquivOfEq (show m' = Ideal.span {F.of a} by
    dsimp only [m', m]
    rw [Ideal.map_span, Set.image_singleton]
    rfl)
  let φ := Algebra.linearMap (D ⧸ m) (F.limit ⧸ m')
  have hφ : s ∘ φ = F.reduce a := by
    funext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  have hb : Function.Bijective φ := by
    apply (s.bijective.of_comp_iff' _).mp
    rw [hφ]
    exact ⟨F.reduce_injective a hs, F.reduce_surjective a ha hs⟩
  let u := ModuleCat.ExtendScalars.objSelfIso q
  let e : E.obj (ModuleCat.of D F.limit) ≅ ModuleCat.of (D ⧸ m) (F.limit ⧸ m') :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor F.limit m).symm.toLinearEquiv.toModuleIso
  have hc : E.map ι ≫ e.hom = u.hom ≫ ModuleCat.ofHom φ := by
    apply ModuleCat.ExtendScalars.hom_ext_one_tmul q
    intro x
    show e.hom (E.map ι ((1 : D ⧸ m) ⊗ₜ[D,q] x)) = φ (u.hom ((1 : D ⧸ m) ⊗ₜ[D,q] x))
    have hx := ModuleCat.ExtendScalars.map_tmul q ι 1 x
    have hu := ModuleCat.ExtendScalars.objSelfIso_hom_tmul q 1 x
    rw [hx, hu, one_mul]
    exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor F.limit m).symm_apply_apply
      (Ideal.Quotient.mk m' (F.of x))
  have : IsIso (ModuleCat.ofHom φ) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have : IsIso (E.map ι ≫ e.hom) := hc.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ e.hom

end FactorialReduction

/-- Paper: Complete §II.3.9.3. For a p-torsion-free diagonal envelope the map
D → lim D/(s! H^[s]) induces an equivalence after derived reduction modulo
pⁿ. The ordinary quotient is the resulting complex in degree zero. -/
theorem factorial_diagonal_reduction {D : Type u} [CommRing D] {H : Ideal D}
    (γ : DividedPowers H) (_hp : IsLeftRegular (p.val : D)) (n : ℕ+) :
    let F := pdSystem γ
    letI := F.of.toAlgebra
    let m := Ideal.span {((p.val : D) ^ n.val)}
    let q := scalarExtension (Ideal.Quotient.mk m)
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} D) 0
    let inclusion := ModuleCat.ofHom (Algebra.linearMap D F.limit)
    IsIso (q.map (single.map inclusion)) ∧
      Nonempty (q.obj (single.obj (ModuleCat.of D F.limit)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of (D ⧸ m) (D ⧸ m))) := by
  intro F m q single inclusion
  let : Algebra D F.limit := F.of.toAlgebra
  let a : D := (p.val : D) ^ n.val
  have ha : IsLeftRegular a := _hp.pow _
  have hs : F.Shrinks a := by
    show (pdSystem γ).Shrinks ((p.val : D) ^ n.val)
    rw [← Nat.cast_pow]
    exact System.factorial_shrinks ⟨γ.pdFiltration, γ.pdFiltration_antitone⟩
      (p.val ^ n.val) (pow_pos p.property.pos _)
  let E := ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk m)
  let S₀ := CochainComplex.singleFunctor (ModuleCat.{u} D) 0
  let S₁ := CochainComplex.singleFunctor (ModuleCat.{u} (D ⧸ m)) 0
  let U := ModuleCat.of D D
  let V := ModuleCat.of D F.limit
  let t := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk m)).comparison
  have hX : ∀ (M : ModuleCat.{u} D), IsSMulRegular M a → IsIso (t.app (S₀.obj M)) := by
    intro M hM
    exact factorial_comparison_of_tor (Ideal.Quotient.mk m) M fun i hi =>
      factorial_regular_quotient_tor m a rfl ha M hM i hi
  have hU : IsIso (t.app (S₀.obj U)) := hX U ha
  have hV : IsIso (t.app (S₀.obj V)) := hX V (F.regular a ha hs)
  let c := HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0
  have hE : IsIso (E.map inclusion) := extendScalars_system_of_iso F a ha hs
  have hc := c.hom.naturality inclusion
  let : IsIso ((E.mapHomologicalComplex (.up ℤ)).map (S₀.map inclusion)) := by
    change IsIso ((S₀ ⋙ E.mapHomologicalComplex (.up ℤ)).map inclusion)
    have hIso : IsIso (c.hom.app U ≫ (E ⋙ S₁).map inclusion) := by
      dsimp only [Functor.comp_map]
      infer_instance
    have hIso' : IsIso ((S₀ ⋙ E.mapHomologicalComplex (.up ℤ)).map inclusion ≫ c.hom.app V) :=
      hc.symm ▸ hIso
    exact IsIso.of_isIso_comp_right _ (c.hom.app V)
  have ht := t.naturality (S₀.map inclusion)
  have hmap : IsIso (q.map (single.map inclusion)) := by
    have hQ : IsIso ((E.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).map
        (S₀.map inclusion)) := by dsimp only [Functor.comp_map]; infer_instance
    have hIso := IsIso.comp_isIso' hU hQ
    have hIso' : IsIso (q.map (single.map inclusion) ≫ t.app (S₀.obj V)) := ht.symm ▸ hIso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hV hIso'
  let := hmap
  exact ⟨hmap, ⟨(asIso (q.map (single.map inclusion))).symm ≪≫ @asIso _ _ _ _ _ hU ≪≫
    DerivedCategory.Q.mapIso (c.app U ≪≫ S₁.mapIso (ModuleCat.ExtendScalars.objSelfIso
      (Ideal.Quotient.mk m)))⟩⟩

section Cyclotomic
local notation "Zq" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : Zq)

/-- Paper: Complete §II.3.9.4. On the cyclotomic base the quotient sends q to a
primitive p-th root, whereas the quotient following Frobenius sends q to
one. In the same quotient ζₚ − 1 is a nonunit. The equation for σₚ is
tested on every integral coefficient. -/
theorem cyclotomic_coefficients (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ (G : GlobalPrism Zq) (N : Normalization G),
      G.I = Ideal.span {h} ∧ G.IsICrystalline ∧
      (∀ ℓ, N.d ℓ = QCrys.qInteger (1+h) ℓ.val) ∧
      let Bp := CompletedBase G p
      let Jp := (G.J p).map (algebraMap Zq Bp)
      let π := Ideal.Quotient.mk Jp
      let q := algebraMap Zq Bp (1+h)
      IsPrimitiveRoot (π q) p.val ∧ ¬ IsUnit (π q - 1) ∧
        π (completedFrobenius p N q) = 1 ∧
        (∀ x : Zq, completedResidue G p (Ideal.Quotient.mk G.I x) = (PowerSeries.constantCoeff x : ℤ)) ∧
        let Zp := PadicInt p.val
        let cycl := Polynomial.cyclotomic p.val Zp
        let Ib := G.I.map (toCompletedBase G p)
        ∃ (b : Bp ≃+* PowerSeries Zp) (c : (Bp ⧸ Jp) ≃+* AdjoinRoot cycl) (s : (Bp ⧸ Ib) ≃+* Zp),
          (∀ x : Zq, b (toCompletedBase G p x) = PowerSeries.map (Int.castRingHom Zp) x) ∧
          c (π q) = AdjoinRoot.root cycl ∧
          (∀ x, s (Ideal.Quotient.mk Ib x) = PowerSeries.constantCoeff (b x)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨G, N, hI, hc, hd⟩ := normalized_cyclotomic_base
  let bq := toCompletedBase G p
  let J := (G.J p).map bq
  let π := Ideal.Quotient.mk J
  let q := bq (1 + h)
  let O := PadicInt p.val
  let q' : PowerSeries O := 1 + PowerSeries.X
  let J' := Ideal.span {QCrys.qInteger q' p.val}
  obtain ⟨b, hb⟩ := cyclotomic_completed_equiv G hI p
  have hq : b q = q' := by
    simp only [q, bq, q', hb, map_add, map_one, PowerSeries.map_X]
  have hJ : J' = J.map b.toRingHom := by
    dsimp only [J, J']
    rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, (hd p).1, QCrys.map_qInteger, QCrys.map_qInteger]
    exact congrArg (fun x => Ideal.span {QCrys.qInteger x p.val}) hq.symm
  obtain ⟨c', hc', hcoeff⟩ := cyclotomic_cartierQuotient p
  let e := Ideal.quotientEquiv J J' b hJ
  let c := e.trans c'.toRingEquiv
  have hcmk (x : CompletedBase G p) : c (π x) = c' (Ideal.Quotient.mk J' (b x)) := rfl
  have hcq : c (π q) = AdjoinRoot.root (Polynomial.cyclotomic p.val O) := by
    rw [hcmk, hq]
    exact hc'
  have he : QCrys.qInteger (π q) p.val = 0 := by
    rw [← QCrys.map_qInteger, ← QCrys.map_qInteger, ← (hd p).1]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ (N.generates p ▸ Ideal.mem_span_singleton_self _)
  have hprim := cyclotomic_primitive p c (π q) he
  obtain ⟨red, hred⟩ := cyclotomic_zmod_residue p G N (hd p).1 b hb
  have hnunit : ¬ IsUnit (π q - 1) := fun hu => not_isUnit_zero (hred ▸ hu.map red)
  have hfrob : π (completedFrobenius p N q) = 1 := by
    rw [completed_frobenius_on_coefficients, cyclotomic_adams_q G p (hd p).2, map_pow, map_pow]
    exact hprim.pow_eq_one
  have hσ (x : Zq) : completedResidue G p (Ideal.Quotient.mk G.I x) =
      (PowerSeries.constantCoeff x : ℤ) := by
    apply c.injective
    rw [completedResidue_mk, (hd p).2]
    show c (π (toCompletedBase G p _)) = _
    rw [hcmk, hb]
    exact (hcoeff x).trans (map_intCast c _).symm
  let I' : Ideal (PowerSeries O) := Ideal.span {PowerSeries.X}
  have hI' : I' = (G.I.map bq).map b.toRingHom := by
    rw [hI, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    show I' = Ideal.span {b (toCompletedBase G p h)}
    rw [hb, PowerSeries.map_X]
  let s := (Ideal.quotientEquiv (G.I.map bq) I' b hI').trans (constantCoeffQuotientEquiv O)
  refine ⟨G, N, hI, hc, fun ℓ => (hd ℓ).1, ?_⟩
  refine ⟨hprim, hnunit, hfrob, hσ, b, c, s, hb, hcq, ?_⟩
  intro x
  exact RingHom.quotientKerEquivOfSurjective_apply_mk PowerSeries.constantCoeff_surj (b x)

/-- Paper: Complete Figure II.3.1, p. 216. The point over ℤ jointly realizes the proper
and crystalline hypotheses. Its common specialization has nonzero unit
in degree zero at every prime. -/
theorem common_point_witness (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ (G : GlobalPrism Zq) (N : Normalization G), G.I = Ideal.span {h} ∧ G.IsICrystalline ∧
      (∀ ℓ, N.d ℓ = QCrys.qInteger (1+h) ℓ.val) ∧ Nontrivial (tateLine N 1) ∧
      let Bp := CompletedBase G p
      let Ib := G.I.map (algebraMap Zq Bp)
      let Sp := Bp ⧸ Ib
      let f := 𝟙 (Spec (CommRingCat.of (Zq ⧸ G.I)))
      Smooth f ∧ IsProper f ∧ Nontrivial Sp ∧
        Nonempty ((scalarExtension ((Ideal.Quotient.mk Ib).comp (algebraMap Zq Bp))).obj
          (PrismaticOpen.RGamma f N) ≅
          (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of Sp Sp)) ∧
        ∃ (V : Chart G (Zq ⧸ G.I)) (F D : MarkedDiagram N V p), V.generators = ∅ ∧
          F.IsCechAlexander ∧ D.IsAdamsDiagonal ∧
          ∃ δ : DeltaRing p.val Sp, letI := δ
          ∃ P : Prism p.val Sp, P.IsBounded ∧ P.ideal = Ideal.span {(p.val : Sp)} ∧
            (G.J p).map ((Ideal.Quotient.mk Ib).comp (toCompletedBase G p)) = P.ideal ∧
            (∀ b, DeltaRing.frobenius p.val Sp (Ideal.Quotient.mk Ib b) =
              Ideal.Quotient.mk Ib (completedFrobenius p N b)) ∧
            Nonempty (DividedPowers (Ideal.span {(p.val : Sp)})) := by sorry

end Cyclotomic

/-- Paper: Complete Equation (II.3.9.4.1), p. 217. Finite constant coefficients on the
small étale site. The Ext description computes sheaf cohomology. -/
@[expose] def finiteEtaleGroup (Y : Scheme.{u}) (m i : ℕ) : AddCommGrpCat :=
  let F := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))
  AddCommGrpCat.of (Sheaf.H F i)

/-- Paper: Complete Equation (II.3.9.4.1), p. 217. Extension of algebraically closed
fields preserves the finite-coefficient groups on the geometric generic
fibre of the smooth proper integral scheme. -/
theorem generic_extension {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℤ))
    [Smooth g] [IsProper g] (ℓ : Nat.Primes) [Fact ℓ.val.Prime]
    (ι : AlgebraicClosure ℚ →+* PadicComplex ℓ.val) (r : ℕ+) (i : ℕ) :
    let η := Int.castRingHom (AlgebraicClosure ℚ)
    let Yη := pullback g (Spec.map (CommRingCat.ofHom η))
    let Yℓ := pullback g (Spec.map (CommRingCat.ofHom (ι.comp η)))
    ∃ t : Yℓ ⟶ Yη,
      t ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ι) ∧
      let base := Stacks.EtaleCohomology.smallEtaleBaseChange t
      let A := AddCommGrpCat.{1}
      let P := sheafToPresheaf Yη.smallEtaleTopology A ⋙ base.op.lan ⋙ presheafToSheaf Yℓ.smallEtaleTopology A
      let coeff := (constantSheaf Yη.smallEtaleTopology A).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ.val ^ r.val))))
      ∃ add : P.Additive, letI := add
      ∃ left : PreservesFiniteLimits P, letI := left
      ∃ right : PreservesFiniteColimits P, letI := right
      Nonempty (constantSheaf Yη.smallEtaleTopology A ⋙ P ≅ constantSheaf Yℓ.smallEtaleTopology A) ∧
        Function.Bijective (fun x : Sheaf.H coeff i => x.mapExactFunctor P) ∧
        Nonempty (finiteEtaleGroup Yη (ℓ.val ^ r.val) i ≅ finiteEtaleGroup Yℓ (ℓ.val ^ r.val) i) := by sorry

/-- Paper: Complete Equation (II.3.9.4.1), p. 217. Smooth proper specialization from the
geometric fibre in characteristic p to the geometric generic fibre gives
isomorphic groups at the distinct coefficient prime ℓ. -/
theorem offDiagonal_specialization {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℤ))
    [Smooth g] [IsProper g] (p ℓ : Nat.Primes) [Fact p.val.Prime] (_hne : p ≠ ℓ) (r : ℕ+) (i : ℕ) :
    let s := Int.castRingHom (AlgebraicClosure (ZMod p.val))
    let η := Int.castRingHom (AlgebraicClosure ℚ)
    let Ys := pullback g (Spec.map (CommRingCat.ofHom s))
    let Yη := pullback g (Spec.map (CommRingCat.ofHom η))
    let origin := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom s))
    let generic := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom η))
    let pull := Stacks.EtaleCohomology.smallEtaleBaseChange g
    let sections := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{1} ⋙
      (Functor.whiskeringLeft _ _ _).obj pull.op
    let F := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ.val ^ r.val))))
    Nonempty (origin.fiber ⟶ generic.fiber) ∧
      ∀ sp : origin.fiber ⟶ generic.fiber, ∃ I : InjectiveResolution F,
        let P := ((sections.mapHomologicalComplex _).obj I.cocomplex).homology i
        ∃ e : origin.presheafFiber.obj P ≅ generic.presheafFiber.obj P,
          (∀ U x, origin.toPresheafFiber U x P ≫ e.hom =
            generic.toPresheafFiber U (sp.app U x) P) ∧
          Nonempty (((origin.presheafFiber (A := AddCommGrpCat.{1})).obj P : AddCommGrpCat) ≃+ (finiteEtaleGroup Ys (ℓ.val ^ r.val) i)) ∧
          Nonempty (((generic.presheafFiber (A := AddCommGrpCat.{1})).obj P : AddCommGrpCat) ≃+ (finiteEtaleGroup Yη (ℓ.val ^ r.val) i)) := by sorry

/-- Paper: Complete §II.3.9.4. Classical complex points with their analytic
topology. Each affine chart has the topology of pointwise evaluation of
regular functions in ℂ, and the affine charts give the final topology. -/
@[expose] def complexPoints (Y : Scheme.{0}) : TopCat.{0} :=
  let P := Spec (CommRingCat.of ℂ) ⟶ Y
  letI : TopologicalSpace P := ⨆ U : Y.affineOpens,
    TopologicalSpace.coinduced
      (fun χ : Γ(Y, U.1) →+* ℂ => Spec.map (CommRingCat.ofHom χ) ≫ U.2.fromSpec)
      (TopologicalSpace.induced (fun χ : Γ(Y, U.1) →+* ℂ => (χ : Γ(Y, U.1) → ℂ)) inferInstance)
  TopCat.of P

/-- Paper: Complete §II.3.9.4. On the cyclotomic base the composite q ↦ 1 into ℂ
identifies global cohomology with the singular cochain complex of X(ℂ).
The intermediate de Rham specialization uses the integral comparison of §3. -/
theorem complex_specialization {G : GlobalPrism (PowerSeries ℤ)} (N : Normalization G)
    (hI : G.I = Ideal.span {PowerSeries.X}) (_hc : G.IsICrystalline)
    {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of (PowerSeries ℤ ⧸ G.I)))
    [Smooth f] [IsProper f] :
    let ev := (Int.castRingHom ℂ).comp PowerSeries.constantCoeff
    let chains := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
      (ModuleCat.of ℂ ℂ)).obj (complexPoints Y)
    let sing := (chains.linearYonedaObj ℂ (ModuleCat.of ℂ ℂ)).extend ComplexShape.embeddingUpNat
    let ρ := Ideal.Quotient.lift G.I ev (by
      intro x hx
      rw [hI, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      simp [ev])
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom ρ))
    let deR := formHypercohomology g (relativeDeRhamComplex g)
    Nonempty ((scalarExtension ev).obj (PrismaticOpen.RGamma f N) ≅ deR) ∧
      Nonempty (deR ≅ DerivedCategory.Q.obj sing) := by sorry

section InterpolationPoint

open TopologicalSpace

private theorem onePoint_isSheaf {X : TopCat} [Subsingleton X] {A : Type*} [Category A]
    (P : (Opens X)ᵒᵖ ⥤ A) (hP : IsTerminal (P.obj (op ⊥))) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) P := by
  intro E U Sv hS
  by_cases hU : U = ⊥
  · subst hU
    intro x _
    refine ⟨hP.from E, fun V f _ => ?_, fun t _ => hP.hom_ext _ _⟩
    obtain rfl : V = ⊥ := le_bot_iff.mp (leOfHom f)
    exact hP.hom_ext _ _
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ U := by
      by_contra h
      push Not at h
      exact hU (Opens.ext (Set.eq_empty_iff_forall_notMem.mpr h))
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    have hVU : V = U := le_antisymm (leOfHom f) fun y _ => by
      rw [Subsingleton.elim y x]; exact hxV
    subst hVU
    have hS' : Sv = ⊤ := by
      rw [← Sieve.id_mem_iff_eq_top]
      rwa [Subsingleton.elim f (𝟙 V)] at hf
    subst hS'
    exact Presieve.isSheafFor_top _

private theorem sheafOfModules_bot_isZero {X : TopCat} {R : TopCat.Sheaf RingCat X}
    (N : SheafOfModules R) : IsZero (N.val.obj (op ⊥)) := by
  have h := TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf R).obj N)
  have : Subsingleton (N.val.obj (op ⊥)) := AddCommGrpCat.subsingleton_of_isZero
    (IsZero.of_iso (isZero_zero _) (h.uniqueUpToIso HasZeroObject.zeroIsTerminal))
  exact ModuleCat.isZero_of_subsingleton _

private theorem onePoint_epi_app {X : TopCat} [Subsingleton X] {R : TopCat.Sheaf RingCat X}
    {M N : SheafOfModules R} (f : M ⟶ N) [Epi f] : Epi (f.val.app (op ⊤)) := by
  let c := cokernel f.val
  have hc0 : IsZero (c.obj (op ⊥)) := by
    have : Epi ((cokernel.π f.val).app (op ⊥)) :=
      (PresheafOfModules.evaluation R.obj (op ⊥)).map_epi (cokernel.π f.val)
    exact IsZero.of_epi ((cokernel.π f.val).app (op ⊥)) (sheafOfModules_bot_isZero N)
  have hc : Presheaf.IsSheaf (Opens.grothendieckTopology X) c.presheaf :=
    onePoint_isSheaf _ (Functor.map_isZero (forget₂ (ModuleCat _) AddCommGrpCat) hc0).isTerminal
  let C : SheafOfModules R := ⟨c, hc⟩
  let π : N ⟶ C := ⟨cokernel.π f.val⟩
  have hπ : π = 0 := by
    rw [← cancel_epi f]
    ext1
    exact cokernel.condition f.val
  have hπ' : (cokernel.π f.val).app (op ⊤) = 0 := by
    change (π.val).app (op ⊤) = 0
    rw [hπ]; rfl
  have hcol := CokernelCofork.isColimitMapCoconeEquiv _ (PresheafOfModules.evaluation R.obj (op ⊤))
    (isColimitOfPreserves (PresheafOfModules.evaluation R.obj (op ⊤)) (cokernelIsCokernel f.val))
  refine Preadditive.epi_of_cancel_zero _ fun {Z} g hg => ?_
  obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' hcol g (hg.trans zero_comp.symm)
  rw [← hl]
  change (cokernel.π f.val).app (op ⊤) ≫ l = 0
  rw [hπ']
  exact zero_comp

private theorem onePoint_preservesHomology {X : TopCat.{u}} [Subsingleton X]
    {R : TopCat.Sheaf RingCat.{u} X} {T : Type u} [Ring T] (ρ : T →+* R.obj.obj (op ⊤)) :
    ((SheafOfModules.evaluation R (op ⊤) : SheafOfModules.{u} R ⥤ _) ⋙
      ModuleCat.restrictScalars ρ).PreservesHomology := by
  let E : SheafOfModules.{u} R ⥤ _ := SheafOfModules.evaluation R (op ⊤)
  have : E.PreservesEpimorphisms := ⟨fun f _ => onePoint_epi_app f⟩
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation _ _))
  have : (E ⋙ ModuleCat.restrictScalars ρ).PreservesEpimorphisms := inferInstance
  have : PreservesFiniteLimits (E ⋙ ModuleCat.restrictScalars ρ) := inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels (E ⋙ ModuleCat.restrictScalars ρ)

private theorem id_adjoint_surjective {Y : Scheme.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y)
    (U : (Opens Y.carrier)ᵒᵖ) :
    Function.Surjective ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      g.base).homEquiv Y.sheaf Y.sheaf).symm ⟨g.c⟩).hom.app U) := by
  subst hg
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (𝟙 Y : Y ⟶ Y).base
  let φ := (adj.homEquiv Y.sheaf Y.sheaf).symm ⟨(𝟙 Y : Y ⟶ Y).c⟩
  have h2 : adj.unit.app Y.sheaf ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} (𝟙 Y : Y ⟶ Y).base).map φ = ⟨(𝟙 Y : Y ⟶ Y).c⟩ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have h3 : (((TopCat.Sheaf.pushforward CommRingCat.{u} (𝟙 Y : Y ⟶ Y).base).map φ).hom.app U).hom.comp
      ((adj.unit.app Y.sheaf).hom.app U).hom =
      ((𝟙 Y : Y ⟶ Y).c.app U).hom :=
    congrArg (fun k => (k.hom.app U).hom) h2
  have hiso : Function.Bijective ((𝟙 Y : Y ⟶ Y).c.app U).hom := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  have := hiso.2
  rw [← h3] at this
  exact Function.Surjective.of_comp
    (f := (((TopCat.Sheaf.pushforward CommRingCat.{u} (𝟙 Y : Y ⟶ Y).base).map φ).hom.app U).hom)
    (g := ((adj.unit.app Y.sheaf).hom.app U).hom) this

private theorem id_deRham_isZero {Y : Scheme.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y) (p : ℕ) :
    IsZero ((relativeDeRhamComplex g).X (p + 1)) := by
  let 𝔅 := deRhamAlgebras g
  refine IsZero.of_iso ?_ (AlgebraicGeometry.SheafOfModules.deRhamTermIso 𝔅 (p + 1)).symm
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply (PresheafOfModules.sheafificationHomEquiv _).injective
  refine IsZero.eq_of_src ?_ _ _
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext U x
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      g.base).homEquiv Y.sheaf Y.sheaf).symm ⟨g.c⟩
  let := (φ.hom.app U).hom.toAlgebra
  let M := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom
  have hΩ : Subsingleton (M.obj U) :=
    KaehlerDifferential.subsingleton_of_surjective _ _ (id_adjoint_surjective g hg U)
  have hS : Subsingleton ((PresheafOfModules.sectionwiseForms φ.hom (p + 1)).obj U) :=
    @Equiv.subsingleton _ _ (PresheafOfModules.extPowSections (p + 1) M U).toEquiv
      (exteriorPower.subsingleton_of_span_eq_top_of_card_lt (ι := Fin 0) Fin.elim0
        (Subsingleton.elim _ _) (p + 1) (by simp))
  exact Subsingleton.elim _ _

private theorem id_unit_bijective {Y : Scheme.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y) :
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
    let F := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj Y.sheaf
    let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
    let φ := (adj.homEquiv Y.sheaf Y.sheaf).symm ⟨g.c⟩
    Function.Bijective ((φ.hom.app (op ⊤)).hom.comp ((F.presheaf.map (homOfLE h).op).hom.comp
      (((TopCat.Sheaf.forget CommRingCat.{u} _).map (adj.unit.app Y.sheaf)).app (op ⊤)).hom)) := by
  intro adj F h φ
  have h2 : adj.unit.app Y.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} g.base).map φ = ⟨g.c⟩ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have h3 : (((TopCat.Sheaf.pushforward CommRingCat.{u} g.base).map φ).hom.app (op ⊤)).hom.comp
      ((adj.unit.app Y.sheaf).hom.app (op ⊤)).hom = (g.c.app (op ⊤)).hom :=
    congrArg (fun k => (k.hom.app (op ⊤)).hom) h2
  have hnat := congrArg CommRingCat.Hom.hom (φ.hom.naturality (homOfLE h).op)
  have key : (φ.hom.app (op ⊤)).hom.comp ((F.presheaf.map (homOfLE h).op).hom.comp
      (((TopCat.Sheaf.forget CommRingCat.{u} _).map (adj.unit.app Y.sheaf)).app (op ⊤)).hom) =
      (Y.presheaf.map (homOfLE h).op).hom.comp (g.c.app (op ⊤)).hom := by
    rw [← h3]
    ext x
    exact congrArg (fun k => k (((adj.unit.app Y.sheaf).hom.app (op ⊤)).hom x)) hnat
  rw [key]
  subst hg
  have h1 : Function.Bijective (Y.presheaf.map (homOfLE h).op).hom := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    have : IsIso (homOfLE h).op :=
      ⟨⟨(homOfLE le_top).op, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    infer_instance
  have h2 : Function.Bijective ((𝟙 Y : Y ⟶ Y).c.app (op ⊤)).hom := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  exact h1.comp h2


private theorem restrictScalars_self_iso {R₁ R₂ : Type u} [Ring R₁] [Ring R₂] (ψ : R₁ →+* R₂)
    (hψ : Function.Bijective ψ) :
    Nonempty ((ModuleCat.restrictScalars ψ).obj (ModuleCat.of R₂ R₂) ≅ ModuleCat.of R₁ R₁) := by
  let e := RingEquiv.ofBijective ψ hψ
  let l : (ModuleCat.restrictScalars ψ).obj (ModuleCat.of R₂ R₂) ≃ₗ[R₁] R₁ :=
    { toFun := fun x => e.symm x
      invFun := fun a => e a
      map_add' := fun x y => map_add e.symm x y
      map_smul' := fun a x => by
        change e.symm (ψ a * (show R₂ from x)) = a * e.symm (show R₂ from x)
        rw [show ψ a = e a from rfl, map_mul, e.symm_apply_apply]
      left_inv := fun x => e.apply_symm_apply x
      right_inv := fun a => e.symm_apply_apply a }
  exact ⟨l.toModuleIso⟩

private theorem id_deRham_zero {T : Type u} [CommRing T]
    (g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T)) (hg : g = 𝟙 _) :
    Nonempty ((formSections g).obj ((relativeDeRhamComplex g).X 0) ≅ ModuleCat.of T T) := by
  let 𝔅 := deRhamAlgebras g
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).homEquiv
    (Spec (CommRingCat.of T)).sheaf (Spec (CommRingCat.of T)).sheaf).symm ⟨g.c⟩
  let e1 := (SheafOfModules.restrictScalars
    (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := φ))).mapIso 𝔅.exteriorPieceIso_zero
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
  let F := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf
  let h : (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ :=
    fun _ _ => trivial
  let ρ := ((F.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map (adj.unit.app _)).app (op ⊤)).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom
  let ψ := (φ.hom.app (op ⊤)).hom.comp ρ
  have hΓ : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  have hψ : Function.Bijective ψ := (id_unit_bijective g hg).comp hΓ
  obtain ⟨i⟩ := restrictScalars_self_iso ψ hψ
  exact ⟨(formSections g).mapIso e1 ≪≫ i⟩

private theorem id_hypercohomology {T : Type u} [Field T]
    (g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T)) (hg : g = 𝟙 _) :
    Nonempty (formHypercohomology g (relativeDeRhamComplex g) ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of T T)) := by
  let K : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ := relativeDeRhamComplex g
  have : (formSections g).PreservesZeroMorphisms := formSections_zero g
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
  let FF := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf
  let h : (⊤ : (Spec (CommRingCat.of T)).Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ :=
    fun _ _ => trivial
  let ρ := ((FF.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map (adj.unit.app _)).app (op ⊤)).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom
  have : (formSections g).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (formSections g).PreservesHomology :=
    onePoint_preservesHomology (X := (Spec (CommRingCat.of T)).carrier) (R := formBaseRing g) ρ
  obtain ⟨_, t, ht⟩ := (formResolution g K).choose_spec
  let L := (formResolution g K).choose
  let e := ComplexShape.embeddingUpNat
  have q1 : QuasiIso (HomologicalComplex.extendMap t e) :=
    (HomologicalComplex.quasiIso_extendMap_iff t e).2 ht
  have q2 : QuasiIso (((formSections g).mapHomologicalComplex _).map (HomologicalComplex.extendMap t e)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (HomologicalComplex.extendMap t e) (formSections g)
  have : IsIso (DerivedCategory.Q.map (((formSections g).mapHomologicalComplex _).map
      (HomologicalComplex.extendMap t e))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 q2
  let i1 := asIso (DerivedCategory.Q.map (((formSections g).mapHomologicalComplex _).map
      (HomologicalComplex.extendMap t e)))
  let i2 := (HomologicalComplex.mapHomologicalComplexExtendIso (formSections g) K e).symm
  let M := (formSections g).obj (K.X 0)
  let f3 := (CochainComplex.toSingle₀Equiv (((formSections g).mapHomologicalComplex _).obj K) M).symm (𝟙 M)
  have : IsIso f3 := by
    have : ∀ n, IsIso (f3.f n) := fun n => by
      cases n with
      | zero => exact (inferInstance : IsIso (𝟙 M))
      | succ n =>
        have hz : IsZero ((formSections g).obj (K.X (n + 1))) :=
          Functor.map_isZero (formSections g) (id_deRham_isZero g hg n)
        exact ⟨⟨0, hz.eq_of_src _ _,
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _⟩⟩
    exact HomologicalComplex.Hom.isIso_of_components f3
  let i3 := asIso f3
  let i4 := HomologicalComplex.extendSingleIso e M 0 0 rfl
  let i5 := ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} T) 0).app M).symm
  obtain ⟨i6⟩ := id_deRham_zero g hg
  exact ⟨i1.symm ≪≫ DerivedCategory.Q.mapIso (i2 ≪≫ (e.extendFunctor _).mapIso i3 ≪≫ i4) ≪≫ i5 ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso i6⟩

section SepClosedPoint

private theorem etale_mem_iff {Z : Scheme.{u}} {W : Z.Etale} (Sv : Sieve W) :
    Sv ∈ Z.smallEtaleTopology W ↔
      ∀ w : W.left, ∃ (V : Z.Etale) (g : V ⟶ W), Sv.arrows g ∧ w ∈ Set.range g.left := by
  classical
  let ι : Type (u + 1) := Σ V : Z.Etale, {g : V ⟶ W // Sv.arrows g}
  let obj : ι → Z.Etale := fun i => i.1
  let arr : ∀ i : ι, obj i ⟶ W := fun i => i.2.val
  have hS : Sieve.ofArrows obj arr = Sv :=
    le_antisymm (by rw [Sieve.ofArrows, Sieve.generate_le_iff]; rintro V g ⟨i⟩; exact i.2.property)
      fun V g hg => Sieve.ofArrows_mk obj arr ⟨V, ⟨g, hg⟩⟩
  have key := Scheme.ofArrows_mem_smallEtaleTopology_iff arr
  rw [hS] at key
  rw [key]
  constructor
  · intro h w
    have hw : w ∈ ⋃ i, Set.range (arr i).left := by rw [h]; exact Set.mem_univ w
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    exact ⟨i.1, i.2.val, i.2.property, hi⟩
  · intro h
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨V, g, hg, hw⟩ := h w
    exact ⟨⟨V, ⟨g, hg⟩⟩, hw⟩

variable (k : Type u) [Field k] [IsSepClosed k]

private noncomputable def sepClosed_terminal :
    IsTerminal (Scheme.Etale.mk (𝟙 (Spec (.of k)))) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    (fun _ a => MorphismProperty.Over.Hom.ext
      ((Category.comp_id a.left).symm.trans (MorphismProperty.Over.w a)))

private theorem sepClosed_cover (U : (Spec (.of k)).Etale) :
    Sieve.coverByImage (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))) U ∈
      (Spec (.of k)).smallEtaleTopology U := by
  rw [etale_mem_iff]
  intro x
  obtain ⟨l, hl, hlx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
    (𝟙 (Spec (.of k))) x (Subsingleton.elim (α := Spec (.of k)) _ _)
  let g : Scheme.Etale.mk (𝟙 (Spec (.of k))) ⟶ U := MorphismProperty.Over.homMk l hl trivial
  exact ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), g,
    Presieve.in_coverByImage (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k)))))
      (Y := ⟨⟨⟩⟩) g,
    ⟨(default : Spec (.of k)), hlx⟩⟩

private theorem sepClosed_denseSubsite :
    (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))).IsDenseSubsite
      (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (Spec (.of k)).smallEtaleTopology := by
  let T : (Spec (.of k)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of k)))
  have hT : IsTerminal T := sepClosed_terminal k
  have : (Functor.fromPUnit.{0} T).Full :=
    ⟨fun {X Y} f ↦ ⟨eqToHom (Subsingleton.elim X Y), hT.hom_ext _ _⟩⟩
  have : (Functor.fromPUnit.{0} T).Faithful :=
    ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have : (Functor.fromPUnit.{0} T).IsCoverDense (Spec (.of k)).smallEtaleTopology :=
    ⟨sepClosed_cover k⟩
  refine { functorPushforward_mem_iff := fun {X Sv} ↦ ?_ }
  rw [GrothendieckTopology.bot_covering]
  constructor
  · intro hS
    by_contra hne
    have hbot : Sv = ⊥ := by
      ext Y f
      simp only [Sieve.bot_apply, iff_false]
      intro hf
      obtain rfl : Y = X := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact hne (Sieve.id_mem_iff_eq_top.mp hf)
    subst hbot
    rw [Sieve.functorPushforward_bot, etale_mem_iff] at hS
    obtain ⟨_, _, h, _⟩ := hS (show Spec (.of k) from default)
    exact h
  · rintro rfl
    rw [Sieve.functorPushforward_top]
    exact GrothendieckTopology.top_mem _ _

private theorem sepClosed_sections_equivalence
    (A : Type*) [Category* A] [HasLimitsOfSize.{0, u} A] :
    ((sheafSections (Spec (.of k)).smallEtaleTopology A).obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))).IsEquivalence := by
  have := sepClosed_denseSubsite k
  let G := Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))
  let E : ((Discrete PUnit.{1})ᵒᵖ ⥤ A) ≌ A :=
    (Discrete.opposite PUnit.{1}).congrLeft.trans Functor.equiv
  let e : G.sheafPushforwardContinuous A ⊥ (Spec (.of k)).smallEtaleTopology ⋙
      (sheafBotEquivalence A).functor ⋙ E.functor ≅
      (sheafSections (Spec (.of k)).smallEtaleTopology A).obj
        (op (Scheme.Etale.mk (𝟙 (Spec (.of k))))) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact Functor.isEquivalence_of_iso e

private theorem sepClosed_H0 (m : ℕ) :
    Nonempty ((finiteEtaleGroup (Spec (.of k)) m 0 : AddCommGrpCat) ≃+ ZMod m) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let T : (Spec (.of k)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of k)))
  let hT : IsTerminal T := sepClosed_terminal k
  let M := AddCommGrpCat.of (ULift.{u + 1} (ZMod m))
  let F := (constantSheaf J AddCommGrpCat.{u + 1}).obj M
  have : HasTerminal (Spec (.of k)).Etale := hT.hasTerminal
  let E := (sheafSections J AddCommGrpCat.{u + 1}).obj (op T)
  have : E.IsEquivalence := sepClosed_sections_equivalence k AddCommGrpCat.{u + 1}
  let adj1 := (constantSheafΓAdj J AddCommGrpCat.{u + 1}).ofNatIsoRight
    (Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u + 1} hT)
  let adj2 := E.asEquivalence.symm.toAdjunction
  let i := Adjunction.leftAdjointUniq adj1 adj2
  let j : E.obj F ≅ M := E.mapIso (i.app M) ≪≫ E.asEquivalence.counitIso.app M
  exact ⟨(Sheaf.H.equiv₀ F hT).trans (j.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)⟩

end SepClosedPoint

end InterpolationPoint

/-- Paper: Complete Figure II.3.1, p. 216. The integral point supplies a smooth proper
example at the complex and geometric finite places. Its space of complex
points is a singleton and the degree-zero finite group has its full order. -/
theorem interpolation_point (p ℓ : Nat.Primes) [Fact p.val.Prime] (r : ℕ+) :
    let Z := Spec (CommRingCat.of ℤ)
    let k := AlgebraicClosure (ZMod p.val)
    let η := 𝟙 (Spec (CommRingCat.of ℂ))
    (Smooth (𝟙 Z) ∧ IsProper (𝟙 Z)) ∧ Nonempty (Unique (complexPoints Z)) ∧
      Nonempty (formHypercohomology η (relativeDeRhamComplex η) ≅
        (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℂ ℂ)) ∧
      Nonempty ((finiteEtaleGroup (Spec (CommRingCat.of k)) (ℓ.val^r.val) 0 : AddCommGrpCat) ≃+
        ZMod (ℓ.val^r.val)) := by
  intro Z k η
  exact ⟨⟨inferInstance, inferInstance⟩,
    ⟨{ default := specZIsTerminal.from _, uniq := fun _ => specZIsTerminal.hom_ext _ _ }⟩,
    id_hypercohomology η rfl, sepClosed_H0 k _⟩

-- TODO(later): Once crystallineSections is functorial, identify the action
-- on crystalline H² with the pullback computed on the two-chart lift below.
/-- Paper: Complete Example II.3.9.4.1, p. 217. In the two-chart de Rham calculation of
H² of the projective line, dlog t is the class of the weight-zero Laurent
monomial. Restrictions of regular one-forms from the two charts span the
nonzero weights. On the lift, pullback sends x(t) dlog t to p x(tᵖ) dlog t
for every Laurent polynomial x, so it multiplies the class of dlog t by p. -/
theorem hyperplane_diagonal (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let T := PadicInt p.val
    let I := Ideal.span {(p.val : T)}
    let k := T ⧸ I
    let gr := fun (R : Type) [CommRing R] =>
      Submodule.span R (Set.range (fun i : {j : ℤ // j ≠ 0} => (LaurentPolynomial.T i.val : LaurentPolynomial R)))
    let form := fun (R : Type) [CommRing R] (j : ℤ) => (gr R).mkQ (LaurentPolynomial.T j)
    let dR := formHypercohomology (projectiveLineMap ℤ) (relativeDeRhamComplex (projectiveLineMap ℤ))
    let subst := AddMonoidAlgebra.mapDomainAlgHom T T (p.val • AddMonoidHom.id ℤ)
    ∃ (alg : Algebra (DividedPowers.IntegersAtPrime p.val) T), letI := alg
    ∃ γ : DividedPowers I,
      let crys := crystallineSections p γ (projectiveLineMap k) (Ideal.mem_span_singleton_self _)
      let H := (DerivedCategory.homologyFunctor (ModuleCat.{1} T) 2).obj crys
      (∀ n x, (n.factorial : T) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
        Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 2).obj dR) ≃ₗ[ℤ]
          (LaurentPolynomial ℤ ⧸ gr ℤ)) ∧
        ∃ (e : H ≃ₗ[T] (LaurentPolynomial T ⧸ gr T)) (coord : H ≃ₗ[T] T),
          coord (e.symm (form T 0)) = 1 ∧
          ∃ Φ : (LaurentPolynomial T ⧸ gr T) →ₗ[T] (LaurentPolynomial T ⧸ gr T),
            (∀ x, Φ ((gr T).mkQ x) = (gr T).mkQ (p.val • subst x)) ∧
              Φ (form T 0) = p.val • form T 0 := by sorry

/-- Paper: Complete Example II.3.9.4.1, p. 217. The frame torsor of O(1) in the Ext
description of H¹ of the multiplicative group. Its two frames over D₊(X₀)
and D₊(X₁) lift the constant one and differ by X₁/X₀ on the overlap. -/
@[expose] def HasHyperplaneTransition (k : Type) [CommRing k]
    (c : Sheaf.H (etaleUnits (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k))) 1) : Prop :=
  let gr := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let Y := Proj gr
  let x := fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) k)
  let U := fun i => Proj.basicOpen gr (x i)
  let W := U 0 ⊓ U 1
  let wl : W ≤ U 0 := inf_le_left
  let wr : W ≤ U 1 := inf_le_right
  let point : Y.Opens → Y.Etale := fun V => Scheme.Etale.mk V.ι
  let incl : ∀ {V U : Y.Opens}, V ≤ U → (point V ⟶ point U) := fun {V U} v =>
    MorphismProperty.Over.homMk (A := point V) («B» := point U) (Y.homOfLE v) (Y.homOfLE_ι v)
  let ratio := HomogeneousLocalization.Away.mk gr (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) 1
    (x 1) (by
      dsimp only [gr, x]
      rw [one_smul, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_X k (1 : Fin 2))
  let t := W.topIso.inv ((Y.presheaf.map (homOfLE wl).op) ((Proj.awayToSection gr (x 0)) ratio))
  let J := Y.smallEtaleTopology
  let ints := (Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  let Z := (presheafToSheaf J _).obj ints
  ∃ (E : Sheaf J AddCommGrpCat.{1}) (j : etaleUnits Y ⟶ E) (d : E ⟶ Z)
    (h : j ≫ d = 0) (hs : (ShortComplex.mk j d h).ShortExact),
    c = hs.extClass ∧ ∃ (v : (Γ((point W).left, ⊤))ˣ) (s : ∀ i, E.obj.obj (op (point (U i)))),
      (v : Γ((point W).left, ⊤)) = t ∧
      (∀ i, d.hom.app _ (s i) = (toSheafify J ints).app _ (ULift.up (1 : ℤ))) ∧
      E.obj.map (incl wr).op (s 1) - E.obj.map (incl wl).op (s 0) =
        j.hom.app (op (point W)) ((toSheafify J (unitsPresheaf Y)).app (op (point W)) (ULift.up (Additive.ofMul v)))

/-- Paper: Complete Example II.3.9.4.1, p. 217. The Kummer boundary sends a generator
with transition X₁/X₀ to one in H² with μ-coefficients under the trace.
With constant coefficients H² is the additive dual of the roots of unity. -/
theorem hyperplane_kummer (p ℓ : Nat.Primes) [Fact p.val.Prime] (_hne : p ≠ ℓ) (r : ℕ+) :
    let k := AlgebraicClosure (ZMod p.val)
    let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    let m := ℓ.val ^ r.val
    let Gm := etaleUnits Y
    let power := m • 𝟙 Gm
    let seq := ShortComplex.mk (kernel.ι power) power (kernel.condition power)
    ∃ exact : seq.ShortExact, ∃ (degree : Sheaf.H Gm 1 ≃+ ℤ)
      (trace : Sheaf.H (kernel power) 2 ≃+ ZMod m),
      (∃ c, HasHyperplaneTransition (Localization.Away (ℓ.val : ℤ)) c) ∧
      (∃ c, HasHyperplaneTransition k c ∧ degree c = 1) ∧
      (∀ c, trace (c.comp exact.extClass (show 1 + 1 = 2 from rfl)) = (degree c : ZMod m)) ∧
        Nonempty ((finiteEtaleGroup Y m 2 : AddCommGrpCat) ≃+
          (Additive (rootsOfUnity m k) →+ ZMod m)) := by sorry

end Masullo.ADIV.Interpolation
