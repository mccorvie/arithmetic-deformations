module

public import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction
public import Masullo.Bridges.Stacks.Envelope
public import StacksFrontier.RingTheory.Koszul.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Masullo.PartI.Chapter1.Envelopes.LocalEquations_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §§2.1–2.2. The ordinary tensor product, its completion, and the
coefficient maps used to specify the special-fibre identifications. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct
local notation "S" => Polynomial ℤ

universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The coproduct of the underlying commutative
P-algebras, equivalently the filtered colimit of their finite tensor products. -/
@[expose] def Setup.B (U : Setup P R) : CommAlgCat.{u} P :=
  ∐ fun p : Nat.Primes => CommAlgCat.of P (U.E p)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. B is the colimit of the diagram indexed by
finite sets of primes, with transitions given by the algebra inclusions. -/
def Setup.finiteTensorColimit (U : Setup P R) :
    U.B ≅ colimit (CoproductsFromFiniteFiltered.liftToFinsetObj
      (Discrete.functor fun p : Nat.Primes => CommAlgCat.of P (U.E p))) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone _).isColimit

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Every element comes from a finite tensor product
by the coproduct map whose components are the indicated prime inclusions. -/
theorem Setup.finite_tensor (U : Setup P R) (b : U.B) :
    ∃ F : Finset Nat.Primes,
      let family := fun p : Nat.Primes => CommAlgCat.of P (U.E p)
      ∃ t : (∐ fun p : F => family p.val : CommAlgCat P),
        (Sigma.desc (f := fun p : F => family p.val) (fun p => Sigma.ι family p.val)).hom t = b := by
  classical
  let family := fun p : Nat.Primes => CommAlgCat.of P (U.E p)
  let c := CoproductsFromFiniteFiltered.finiteSubcoproductsCocone family
  have : IsConnected (Finset (Discrete Nat.Primes)) := IsFiltered.isConnected _
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget CommRingCat.{u})
  have hc : IsColimit c := CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone family
  obtain ⟨I, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget CommRingCat.{u})
      (isColimitOfPreserves (Under.forget (CommRingCat.of P))
        (isColimitOfPreserves (commAlgCatEquivUnder (CommRingCat.of P)).functor hc))) b
  let F := I.map (discreteEquiv (α := Nat.Primes)).toEmbedding
  let liftIndex (i : I) : F := ⟨i.val.as, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  let factors := fun i : I => family i.val.as
  let f : (∐ factors) ⟶ ∐ fun p : F => family p.val :=
    Sigma.desc (f := factors) fun i => Sigma.ι (fun p : F => family p.val) (liftIndex i)
  let g : (∐ fun p : F => family p.val) ⟶ U.B :=
    Sigma.desc fun p : F => Sigma.ι family p.val
  have hfg : f ≫ g = c.ι.app I := by
    refine Sigma.hom_ext (f := factors) _ _ fun i => ?_
    have h₁ := Sigma.ι_comp_desc_assoc (f := factors)
      (fun s => Sigma.ι (fun p : F => family p.val) (liftIndex s)) i g
    have h₂ := Sigma.ι_comp_desc (f := fun p : F => family p.val)
      (fun p => Sigma.ι family p.val) (liftIndex i)
    have h₃ := Sigma.ι_comp_desc (f := factors) (fun s => Sigma.ι family s.val.as) i
    exact h₁.trans (h₂.trans h₃.symm)
  exact ⟨F, f.hom y, (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hfg) y).trans hy⟩

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The a-th ideal in the principal adic tower. -/
@[expose] def level {A : Type*} [CommRing A] (t : A) (a : ℕ) : Ideal A := Ideal.span {t} ^ a

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Reduction of a P-algebra at h-adic precision a. -/
@[expose] def trunc (T : CommAlgCat.{u} P) (a : ℕ) : CommAlgCat.{u} P :=
  CommAlgCat.of P (T ⧸ level (algebraMap P T (algebraMap S P h)) a)

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The presentation map on the special fibres
sends the residue class of x to the residue class of ε(x). -/
@[expose] def Presentation.reducedEpsilon (U : Presentation P R) :
    trunc (CommAlgCat.of P P) 1 →+* R ⧸ level (algebraMap S R h) 1 :=
  Ideal.quotientMap _ U.ε.toRingHom (Ideal.map_le_iff_le_comap.mp (by
    simp only [level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, le_refl]))

section

private theorem reducedEpsilon_algebraMap (U : Presentation P R) (x : P) :
    U.reducedEpsilon (algebraMap P (trunc (CommAlgCat.of P P) 1) x) =
      Ideal.Quotient.mk _ (U.ε x) :=
  Ideal.quotientMap_mk

end

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The image of J in P₀ is the kernel of
the induced presentation P₀ → R₀. -/
theorem Presentation.map_J_eq_ker_reducedEpsilon (U : Presentation P R) :
    U.J.map (algebraMap P (trunc (CommAlgCat.of P P) 1)) =
      RingHom.ker U.reducedEpsilon := by
  let q := algebraMap P (trunc (CommAlgCat.of P P) 1)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro x hx
    have hx₀ : U.ε x = 0 := RingHom.mem_ker.mp hx
    exact RingHom.mem_ker.mpr (by rw [reducedEpsilon_algebraMap, hx₀, map_zero])
  · intro z hz
    obtain ⟨x, rfl⟩ := hq z
    have hx := RingHom.mem_ker.mp hz
    rw [reducedEpsilon_algebraMap, Ideal.Quotient.eq_zero_iff_mem, level, pow_one] at hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨y, hy⟩ := U.onto r
    refine Ideal.mem_map_iff_of_surjective q hq |>.mpr ⟨x - algebraMap S P h * y, ?_, ?_⟩
    · apply RingHom.mem_ker.mpr
      change U.ε (x - algebraMap S P h * y) = 0
      rw [map_sub, map_mul, AlgHom.commutes, hy, ← hr, sub_self]
    · have hh : q (algebraMap S P h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (by simpa only [level, pow_one, Algebra.algebraMap_self_apply] using
          Ideal.mem_span_singleton_self (algebraMap S P h))
      simp only [map_sub, map_mul, hh, zero_mul, sub_zero]

open scoped Pointwise in
/-- Paper: Complete Definition I.1.2.1.1, p. 30. Reduction sends the class of x in J/hJ
to its image in P₀, identifying J/hJ with the reduced ideal J₀. -/
theorem Presentation.quotientJ_equiv_reduced (U : Presentation P R) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ e : QuotSMulTop (algebraMap S P h) U.J ≃ₗ[P] (U.J.map (algebraMap P P₀)),
      ∀ x : U.J, (e (Submodule.Quotient.mk x) : P₀) = algebraMap P P₀ x := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let q := algebraMap P P₀
  let f : U.J →ₗ[P] U.J.map q := ((Algebra.linearMap P P₀).comp U.J.subtype).codRestrict
    ((U.J.map q).restrictScalars P) fun x => Ideal.mem_map_of_mem q x.property
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx, he⟩ :=
      (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp z.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hker : (algebraMap S P h) • (⊤ : Submodule P U.J) = LinearMap.ker f := by
    ext x
    have hzero : f x = 0 ↔ (x : P) ∈ Ideal.span {algebraMap S P h} := by
      rw [← Subtype.val_inj]
      change Ideal.Quotient.mk (level (algebraMap S P h) 1) (x : P) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker, hzero]
    have hx := x.property
    constructor
    · rintro ⟨y, _, hxy⟩
      exact Ideal.mem_span_singleton.mpr ⟨y, (congrArg Subtype.val hxy).symm⟩
    · intro hh
      have hx' : (x : P) ∈ Ideal.span {algebraMap S P h} * U.J :=
        ker_inf_h U ▸ (show (x : P) ∈ U.J ⊓ Ideal.span {algebraMap S P h} from ⟨hx, hh⟩)
      obtain ⟨y, hy, hxy⟩ := Ideal.mem_span_singleton_mul.mp hx'
      exact ⟨⟨y, hy⟩, Submodule.mem_top, Subtype.ext hxy⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf), ?_⟩
  intro x
  exact congrArg Subtype.val (f.quotKerEquivOfSurjective_apply_mk hf x)

section

open Algebra.TensorProduct
open RingTheory.Sequence

@[instance_reducible] private def algebraEvalOne : Algebra S ℤ := (Polynomial.evalRingHom 1).toAlgebra

section

attribute [local instance] algebraEvalOne

private theorem ker_evalOne : RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) = Ideal.span {h} := by
  rw [Polynomial.ker_evalRingHom, map_one, h]

private def evalOneQuotientEquiv : (S ⧸ Ideal.span {h}) ≃ₐ[S] ℤ := by
  have ht : Function.Surjective (Polynomial.evalRingHom (1 : ℤ)) :=
    fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩
  let e := RingHom.quotientKerEquivOfSurjective ht
  refine AlgEquiv.ofCommutes (R := S) ((Ideal.quotEquivOfEq ker_evalOne.symm).trans e) ?_
  intro s
  change e (Ideal.quotEquivOfEq ker_evalOne.symm (Ideal.Quotient.mk _ s)) =
    (Polynomial.evalRingHom (1 : ℤ)) s
  rw [Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk ht s

private theorem trunc_ideal_eq_map :
    level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1 =
      (Ideal.span {h}).map (algebraMap S P) := by
  rw [level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton]

private def specialTensorEquiv : ↑(trunc (CommAlgCat.of P P) 1) ≃ₐ[ℤ] ℤ ⊗[S] P :=
  ((Ideal.quotEquivOfEq (trunc_ideal_eq_map (P := P))).trans
    ((quotIdealMapEquivQuotTensor P (Ideal.span {h})).toRingEquiv.trans
      (Algebra.TensorProduct.congr evalOneQuotientEquiv
        (AlgEquiv.refl : P ≃ₐ[S] P)).toRingEquiv)).toIntAlgEquiv

private theorem specialTensorEquiv_algebraMap (x : P) :
    specialTensorEquiv (algebraMap P (trunc (CommAlgCat.of P P) 1) x) = (1 : ℤ) ⊗ₜ[S] x := by
  let e := Algebra.TensorProduct.congr evalOneQuotientEquiv (AlgEquiv.refl : P ≃ₐ[S] P)
  let e' := quotIdealMapEquivQuotTensor P (Ideal.span {h})
  change e (e' (Ideal.quotEquivOfEq (trunc_ideal_eq_map (P := P)) (Ideal.Quotient.mk _ x))) = _
  rw [Ideal.quotEquivOfEq_mk]
  change e (1 ⊗ₜ[S] x) = _
  simp only [e, Algebra.TensorProduct.congr_apply, map_tmul, AlgEquiv.coe_toAlgHom, map_one,
    AlgEquiv.coe_refl, id_eq]

end

/-- Use the integer action by repeated addition when forming the tensor product over ℤ. -/
@[instance_reducible] private def intAlgebraResidueField (p : Ideal ℤ) [p.IsPrime] :
    Algebra ℤ p.ResidueField := Ring.toIntAlgebra _

attribute [local instance] intAlgebraResidueField

/-- Evaluation at one identifies each residue-field fibre of the specialization with
the corresponding fibre of the original polynomial-base algebra. -/
private theorem weaklyRegular_specialFiber (U : Setup P R) (n : ℕ)
    (hn : ∀ i : Fin n, i.val ∈ U.indices) (p : Ideal ℤ) [p.IsPrime] :
    let P₀ := trunc (CommAlgCat.of P P) 1
    IsWeaklyRegular (p.ResidueField ⊗[ℤ] P₀) (List.ofFn fun i : Fin n =>
      (1 : p.ResidueField) ⊗ₜ[ℤ] algebraMap P P₀ (U.x ⟨i.val, hn i⟩)) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let : Algebra S ℤ := algebraEvalOne
  let ev : S →+* ℤ := Polynomial.evalRingHom 1
  let p' := p.comap ev
  have : p'.IsPrime := Ideal.comap_isPrime _ _
  let a : Algebra S p.ResidueField := ((algebraMap ℤ p.ResidueField).comp ev).toAlgebra
  let : Module S p.ResidueField := a.toModule
  let : SMul S p.ResidueField := a.toSMul
  have : IsScalarTower S ℤ p.ResidueField :=
    IsScalarTower.of_algebraMap_eq' (show algebraMap S p.ResidueField =
      (algebraMap ℤ p.ResidueField).comp (algebraMap S ℤ) from rfl)
  have hev : ev.SurjectiveOnStalks := RingHom.surjectiveOnStalks_of_surjective
    (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
  have heint : (IsLocalRing.ResidueField.algebra (Localization.AtPrime p)).algebraMap =
      Int.castRingHom p.ResidueField := RingHom.ext_int _ _
  let eκ : p'.ResidueField ≃ₐ[S] p.ResidueField := AlgEquiv.ofBijective
    { __ := Ideal.ResidueField.map p' p ev rfl
      commutes' := fun x => (Ideal.ResidueField.map_algebraMap p' p ev rfl x).trans
        (DFunLike.congr_fun heint (ev x)) }
    (hev.residueFieldMap_bijective p' p rfl)
  have : IsScalarTower S S p.ResidueField := by
    refine ⟨fun x y z => ?_⟩
    change a.algebraMap (x * y) * z = a.algebraMap x * (a.algebraMap y * z)
    rw [map_mul, mul_assoc]
  let e₁ : p'.Fiber P ≃ₐ[S] p.ResidueField ⊗[S] P :=
    Algebra.TensorProduct.congr eκ (AlgEquiv.refl : P ≃ₐ[S] P)
  let e₂ := Algebra.TensorProduct.congr (AlgEquiv.refl : p.ResidueField ≃ₐ[ℤ] p.ResidueField)
    (specialTensorEquiv (P := P)).symm
  let e := e₁.toRingEquiv.trans ((cancelBaseChange S ℤ ℤ p.ResidueField P).symm.trans e₂).toRingEquiv
  have he (x : P) : e ((1 : p'.ResidueField) ⊗ₜ[S] x) =
      (1 : p.ResidueField) ⊗ₜ[ℤ] algebraMap P P₀ x := by
    have he₁ : e₁ ((1 : p'.ResidueField) ⊗ₜ[S] x) = (1 : p.ResidueField) ⊗ₜ[S] x := by
      simp only [e₁, Algebra.TensorProduct.congr_apply, map_tmul, AlgEquiv.coe_toAlgHom,
        map_one, AlgEquiv.coe_refl, id_eq]
    change e₂ ((cancelBaseChange S ℤ ℤ p.ResidueField P).symm
      (e₁ ((1 : p'.ResidueField) ⊗ₜ[S] x))) = _
    rw [he₁, cancelBaseChange_symm_tmul]
    change (1 : p.ResidueField) ⊗ₜ[ℤ] (specialTensorEquiv (P := P)).symm (1 ⊗ₜ[S] x) = _
    rw [← specialTensorEquiv_algebraMap x, AlgEquiv.symm_apply_apply]
  have hreg := (U.regular n hn).2 ⟨p', inferInstance⟩
  have hresult := (Koszul.isWeaklyRegular_ringEquiv e _).mp hreg
  rw [List.map_map, List.map_ofFn] at hresult
  have hm : ((⇑e ∘ ⇑(includeRight (R := S) (A := p'.ResidueField) (B := P))) ∘
      (fun i : Fin n => U.x ⟨i.val, hn i⟩)) =
      (fun i : Fin n => (1 : p.ResidueField) ⊗ₜ[ℤ] algebraMap P P₀ (U.x ⟨i.val, hn i⟩)) :=
    funext fun i => he (U.x ⟨i.val, hn i⟩)
  rw [hm] at hresult
  exact hresult

private theorem weaklyRegular_specialFiberPrime (U : Setup P R) (p : Nat.Primes) (n : ℕ)
    (hn : ∀ i : Fin n, i.val ∈ U.indices) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    IsWeaklyRegular (P₀ ⧸ Ideal.span {(p.val : P₀)})
      (List.ofFn fun i : Fin n => Ideal.Quotient.mk (Ideal.span {(p.val : P₀)})
        (algebraMap P P₀ (U.x ⟨i.val, hn i⟩))) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let I : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hp' : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have : I.IsMaximal := hp'.isMaximal_of_ne_bot (by
    exact Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  let eκ := (RingEquiv.ofBijective (algebraMap (ℤ ⧸ I) I.ResidueField)
    I.bijective_algebraMap_quotient_residueField).toIntAlgEquiv
  have hI : Ideal.span {(p.val : P₀)} = I.map (algebraMap ℤ P₀) := by
    let m := p.val
    change Ideal.span {(m : P₀)} = (Ideal.span {(m : ℤ)}).map (algebraMap ℤ P₀)
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e := (Ideal.quotEquivOfEq hI).trans
    ((quotIdealMapEquivQuotTensor P₀ I).toRingEquiv.trans
      (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : P₀ ≃ₐ[ℤ] P₀)).toRingEquiv)
  have he (x : P₀) : e (Ideal.Quotient.mk _ x) = (1 : I.ResidueField) ⊗ₜ[ℤ] x := by
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : P₀ ≃ₐ[ℤ] P₀))
      (quotIdealMapEquivQuotTensor P₀ I (Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ x))) = _
    rw [Ideal.quotEquivOfEq_mk]
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : P₀ ≃ₐ[ℤ] P₀)) (1 ⊗ₜ[ℤ] x) = _
    simp only [Algebra.TensorProduct.congr_apply, map_tmul, AlgEquiv.coe_toAlgHom, map_one,
      AlgEquiv.coe_refl, id_eq]
  apply (Koszul.isWeaklyRegular_ringEquiv e _).mpr
  rw [List.map_ofFn]
  have hm : (⇑e ∘ fun i : Fin n => Ideal.Quotient.mk (Ideal.span {(p.val : P₀)})
      (algebraMap P P₀ (U.x ⟨i.val, hn i⟩))) =
      (fun i : Fin n => (1 : I.ResidueField) ⊗ₜ[ℤ] algebraMap P P₀ (U.x ⟨i.val, hn i⟩)) :=
    funext fun i => he _
  rw [hm]
  exact weaklyRegular_specialFiber U n hn I

private theorem flatInt_special (U : Setup P R) : Module.Flat ℤ (trunc (CommAlgCat.of P P) 1) := by
  let : Algebra S ℤ := algebraEvalOne
  have : Module.Flat S P := U.flat
  have : Module.Flat ℤ (ℤ ⊗[S] P) := by
    convert Module.Flat.baseChange S ℤ P using 1
    exact Subsingleton.elim _ _
  exact Module.Flat.of_linearEquiv (specialTensorEquiv (P := P)).toLinearEquiv

private theorem faithfulSMul_genericResidueField :
    FaithfulSMul ℤ (⊥ : Ideal ℤ).ResidueField := by
  apply (faithfulSMul_iff_algebraMap_injective ℤ (⊥ : Ideal ℤ).ResidueField).mpr
  have he : algebraMap ℤ (⊥ : Ideal ℤ).ResidueField =
      (IsLocalRing.ResidueField.algebra (Localization.AtPrime (⊥ : Ideal ℤ))).algebraMap :=
    RingHom.ext_int _ _
  rw [he, RingHom.injective_iff_ker_eq_bot]
  exact Ideal.ker_algebraMap_residueField ⊥

end

section

open Algebra.TensorProduct RingTheory.Sequence
open scoped Pointwise

private theorem weaklyRegular_cons_quotient {A : Type*} [CommRing A] (a : A) (xs : List A) :
    IsWeaklyRegular A (a :: xs) ↔ IsSMulRegular A a ∧
      IsWeaklyRegular (A ⧸ Ideal.span {a}) (xs.map (Ideal.Quotient.mk (Ideal.span {a}))) := by
  rw [isWeaklyRegular_cons_iff]
  refine and_congr_right' ?_
  have hI : a • (⊤ : Submodule A A) = Ideal.span {a} := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Ideal.mul_top _
  exact ((Submodule.quotEquivOfEq _ _ hI).isWeaklyRegular_congr xs).trans
    (isWeaklyRegular_map_algebraMap_iff (A ⧸ Ideal.span {a}) (A ⧸ Ideal.span {a}) xs).symm

/-- If a prime multiple belongs to the principal ideal, regularity modulo that prime
makes its coefficient divisible by the prime, so cancellation descends to the quotient. -/
private theorem flatInt_quotient_of_regular_mod_prime {A : Type*} [CommRing A] [Module.Flat ℤ A]
    (a : A) (ha : ∀ p : Nat.Primes, IsSMulRegular (A ⧸ Ideal.span {(p.val : A)})
      (Ideal.Quotient.mk (Ideal.span {(p.val : A)}) a)) :
    Module.Flat ℤ (A ⧸ Ideal.span {a}) := by
  let Q := A ⧸ Ideal.span {a}
  have hA : HasUniqueDiv A := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have hprime (p : Nat.Primes) : IsSMulRegular Q p.val := by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : (p.val : A) * x ∈ Ideal.span {a} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [nsmul_eq_mul] at hx
      rwa [map_mul, map_natCast]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
    let q := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
    have hp : q (p.val : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hy' : q a • q y = 0 := by
      rw [smul_eq_mul, ← map_mul, ← hy, map_mul, hp, zero_mul]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      ((ha p).right_eq_zero_of_smul hy'))
    have hcancel : (p.val : A) * x = (p.val : A) * (a * z) := by
      rw [hy, hz, mul_left_comm]
    have he : x = a * z := hA.nsmul_right_injective p.property.ne_zero
      (by simpa only [nsmul_eq_mul] using hcancel)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z, he⟩)
  have : Module.IsTorsionFree ℤ Q := Module.isTorsionFree_int_iff_hasUniqueDiv.mpr
    (hasUniqueDiv_iff_isSMulRegular.mpr (induction_on_primes
      (motive := fun m => m ≠ 0 → IsSMulRegular Q m) (by simp)
      (fun _ x y hxy => by simpa only [one_smul] using hxy)
      (fun p m hp ih hpm => by
        intro x y hxy
        simp only [mul_smul] at hxy
        exact ih (right_ne_zero_of_mul hpm) ((hprime ⟨p, hp⟩) hxy))))
  infer_instance

private theorem weaklyRegular_generic_quotient {A K : Type*} [CommRing A] [CommRing K]
    (a : A) (xs : List A) :
    let f := includeRight (R := ℤ) (A := K) (B := A)
    let q := Ideal.Quotient.mk (Ideal.span {a})
    let g := includeRight (R := ℤ) (A := K) (B := A ⧸ Ideal.span {a})
    IsWeaklyRegular ((K ⊗[ℤ] A) ⧸ Ideal.span {f a})
      ((xs.map f).map (Ideal.Quotient.mk (Ideal.span {f a}))) →
    IsWeaklyRegular (K ⊗[ℤ] (A ⧸ Ideal.span {a})) ((xs.map q).map g) := by
  intro f q g hs
  have hmap : (Ideal.span {a}).map f = Ideal.span {f a} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e := (tensorQuotientEquiv K A K (Ideal.span {a})).toRingEquiv.trans (Ideal.quotEquivOfEq hmap)
  have he (x : A) : e (g (q x)) = Ideal.Quotient.mk (Ideal.span {f a}) (f x) := by
    change Ideal.quotEquivOfEq hmap (Ideal.Quotient.mk _ (f x)) = _
    exact Ideal.quotEquivOfEq_mk hmap (f x)
  apply (Koszul.isWeaklyRegular_ringEquiv e _).mpr
  simp only [List.map_map] at hs ⊢
  rw [show (⇑e ∘ ⇑g ∘ ⇑q) = ⇑(Ideal.Quotient.mk (Ideal.span {f a})) ∘ ⇑f from funext he]
  exact hs

private theorem weaklyRegular_prime_quotient {A : Type*} [CommRing A] (p : ℕ)
    (a : A) (xs : List A) :
    let qa := Ideal.Quotient.mk (Ideal.span {a})
    let qp := Ideal.Quotient.mk (Ideal.span {(p : A)})
    let qad := Ideal.Quotient.mk (Ideal.span {(p : A ⧸ Ideal.span {a})})
    let qpd := Ideal.Quotient.mk (Ideal.span {qp a})
    IsWeaklyRegular ((A ⧸ Ideal.span {(p : A)}) ⧸ Ideal.span {qp a}) ((xs.map qp).map qpd) →
    IsWeaklyRegular ((A ⧸ Ideal.span {a}) ⧸ Ideal.span {(p : A ⧸ Ideal.span {a})})
      ((xs.map qa).map qad) := by
  intro qa qp qad qpd hs
  let I := Ideal.span {a}
  let J := Ideal.span {(p : A)}
  have hJ : J.map qa = Ideal.span {(p : A ⧸ I)} := by
    change (Ideal.span {(p : A)}).map (Ideal.Quotient.mk I) = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hI : I.map qp = Ideal.span {qp a} := by
    change (Ideal.span {a}).map qp = _
    rw [Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq hJ.symm).trans
    ((DoubleQuot.quotQuotEquivComm I J).trans (Ideal.quotEquivOfEq hI))
  have he (x : A) : e (qad (qa x)) = qpd (qp x) := by
    change Ideal.quotEquivOfEq hI
      (DoubleQuot.quotQuotEquivComm I J (Ideal.quotEquivOfEq hJ.symm (qad (qa x)))) = _
    rw [Ideal.quotEquivOfEq_mk]
    exact (congrArg (Ideal.quotEquivOfEq hI) (DoubleQuot.quotQuotEquivComm_quotQuotMk I J x)).trans
      (Ideal.quotEquivOfEq_mk hI (qp x))
  apply (Koszul.isWeaklyRegular_ringEquiv e _).mpr
  simp only [List.map_map] at hs ⊢
  rw [show (⇑e ∘ ⇑qad ∘ ⇑qa) = ⇑qpd ∘ ⇑qp from funext he]
  exact hs

/-- The generic fibre detects injectivity at each step. The prime fibres keep the
successive quotients flat over ℤ so the generic-fibre maps stay injective. -/
private theorem weaklyRegular_of_generic_of_mod_primes (K : Type*) [CommRing K]
    [FaithfulSMul ℤ K] {A : Type*} [CommRing A] [Module.Flat ℤ A] (xs : List A)
    (hgen : IsWeaklyRegular (K ⊗[ℤ] A)
      (xs.map (includeRight (R := ℤ) (A := K) (B := A))))
    (hprime : ∀ p : Nat.Primes, IsWeaklyRegular (A ⧸ Ideal.span {(p.val : A)})
      (xs.map (Ideal.Quotient.mk (Ideal.span {(p.val : A)})))) :
    IsWeaklyRegular A xs := by
  generalize hlen : xs.length = n
  induction n generalizing A with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    exact IsWeaklyRegular.nil _ _
  | succ n ih =>
    obtain _ | ⟨a, xs⟩ := xs
    · simp at hlen
    let f := includeRight (R := ℤ) (A := K) (B := A)
    have hinj : Function.Injective f := Module.Flat.tensorProduct_mk_injective ℤ A K
    obtain ⟨ha, hs⟩ := (weaklyRegular_cons_quotient (f a) _).mp hgen
    have hp (p : Nat.Primes) := (weaklyRegular_cons_quotient _ _).mp (hprime p)
    have : Module.Flat ℤ (A ⧸ Ideal.span {a}) :=
      flatInt_quotient_of_regular_mod_prime a fun p => (hp p).1
    refine (weaklyRegular_cons_quotient a xs).mpr ⟨?_, ?_⟩
    · apply IsSMulRegular.of_right_eq_zero_of_smul
      intro x hx
      apply hinj
      rw [map_zero]
      apply ha.right_eq_zero_of_smul
      simpa only [smul_eq_mul, map_mul, map_zero] using congrArg f hx
    · refine ih (xs.map (Ideal.Quotient.mk (Ideal.span {a}))) ?_ ?_ ?_
      · exact weaklyRegular_generic_quotient a xs hs
      · intro p
        exact weaklyRegular_prime_quotient p.val a xs (hp p).2
      · simpa only [List.length_map] using Nat.succ.inj hlen

end

/-- Paper: Complete Definition I.1.2.1.1, p. 30. Every finite prefix specializes to a
Koszul-regular family in P₀. -/
theorem Setup.koszul_mod_h (U : Setup P R) (n : ℕ) (hn : ∀ i : Fin n, i.val ∈ U.indices) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    Koszul.IsKoszulRegular (fun i : Fin n => algebraMap P P₀ (U.x ⟨i.val, hn i⟩)) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let f := fun i : Fin n => algebraMap P P₀ (U.x ⟨i.val, hn i⟩)
  let K := (⊥ : Ideal ℤ).ResidueField
  have : Module.Flat ℤ P₀ := flatInt_special U
  have : FaithfulSMul ℤ K := faithfulSMul_genericResidueField
  apply (Koszul.isKoszulRegularOn_self_iff f).mp
  apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := P₀)).1
  apply weaklyRegular_of_generic_of_mod_primes K (List.ofFn f)
  · rw [List.map_ofFn]
    exact weaklyRegular_specialFiber U n hn ⊥
  · intro p
    rw [List.map_ofFn]
    exact weaklyRegular_specialFiberPrime U p n hn

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The same prefix remains Koszul-regular
in P₀/p for each rational prime. -/
theorem Setup.koszul_mod_h_prime (U : Setup P R) (p : Nat.Primes) (n : ℕ)
    (hn : ∀ i : Fin n, i.val ∈ U.indices) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    Koszul.IsKoszulRegular (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {(p.val : P₀)})
      (algebraMap P P₀ (U.x ⟨i.val, hn i⟩))) := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let A := P₀ ⧸ Ideal.span {(p.val : P₀)}
  apply (Koszul.isKoszulRegularOn_self_iff _).mp
  exact (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := A)).1
    (weaklyRegular_specialFiberPrime U p n hn)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The projection onto a finite h-adic quotient. -/
@[expose] def reduction (T : CommAlgCat.{u} P) (a : ℕ) : T →+* trunc T a :=
  Ideal.Quotient.mk (level (algebraMap P T (algebraMap S P h)) a)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The quotient map induced by a P-algebra map. -/
@[expose] def truncMap {T T' : CommAlgCat.{u} P} (f : T →ₐ[P] T') (a : ℕ) :
    trunc T a →ₐ[P] trunc T' a :=
  Ideal.quotientMapₐ _ f (Ideal.map_le_iff_le_comap.mp (by
    simp only [level, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
      AlgHom.commutes, le_refl]))

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The inverse limit of the h-adic quotient rings. -/
@[expose] def completed (T : CommAlgCat.{u} P) : CommAlgCat.{u} P :=
  CommAlgCat.of P (AdicCompletion (Ideal.span {algebraMap P T (algebraMap S P h)}) T)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The coefficient map into the inverse limit. -/
@[expose] def toCompletion (T : CommAlgCat.{u} P) : T →ₐ[P] completed T :=
  IsScalarTower.toAlgHom P T (AdicCompletion (Ideal.span {algebraMap P T (algebraMap S P h)}) T)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. D is the h-adic completion of B. -/
@[expose] def Setup.D (U : Setup P R) : CommAlgCat.{u} P := completed U.B

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Canonical map from a prime factor to D. -/
@[expose] def Setup.factorToD (U : Setup P R) (p : Nat.Primes) : U.E p →ₐ[P] U.D :=
  (toCompletion U.B).comp ((Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P (U.E l)) p).hom)

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. The ordinary PD envelope of the reduced kernel,
with trivial base PD ideal. Its structure map is the canonical map from P₀. -/
@[expose] def Presentation.specialEnvelope (U : Presentation P R) :=
  ordinaryEnvelope (Crystalline.botDPRing (trunc (CommAlgCat.of P P) 1)) (RingHom.id _)
    (U.J.map (algebraMap P (trunc (CommAlgCat.of P P) 1))) (by
      exact (Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. The ring C, with its P-algebra structure through P₀. -/
@[expose] def Presentation.C (U : Presentation P R) : CommAlgCat.{u} P :=
  let E := U.specialEnvelope
  letI := (E.algebraMap.toRingHom.comp (algebraMap P (trunc (CommAlgCat.of P P) 1))).toAlgebra
  CommAlgCat.of P E.object.carrier

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. Invert the integer coefficients outside (p), even
when the ring being localized has many prime ideals above p. -/
@[expose] def primeDenoms (p : Nat.Primes) (A : Type*) [CommRing A] : Submonoid A :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI := RingHom.ker_isPrime (Int.castRingHom (ZMod p.val))
  (RingHom.ker (Int.castRingHom (ZMod p.val))).primeCompl.map (Int.castRingHom A).toMonoidHom

/-- Paper: Complete Lemma I.1.2.3.1, p. 32. The canonical localization of a coefficient map at p. -/
@[expose] def atPrimeMap {A A' : Type*} [CommRing A] [CommRing A'] (p : Nat.Primes) (f : A →+* A') :
    Localization (primeDenoms p A) →+* Localization (primeDenoms p A') :=
  IsLocalization.map (M := primeDenoms p A) (T := primeDenoms p A') _ f (by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hn, (map_intCast f n).symm⟩)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Rational extension of a ring map. -/
@[expose] def rationalMap {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') :
    ℚ ⊗[ℤ] A →ₐ[ℚ] ℚ ⊗[ℤ] A' :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f.toIntAlgHom

section

private theorem specialAug_factorization (U : Presentation P R) :
    ∃ g : U.C →+* R ⧸ level (algebraMap S R h) 1,
      g.comp (algebraMap P U.C) = (Ideal.Quotient.mk _).comp U.ε.toRingHom ∧
      RingHom.ker g = U.specialEnvelope.object.ideal ∧
      ∀ g' : U.C →+* R ⧸ level (algebraMap S R h) 1,
        g'.comp (algebraMap P U.C) = (Ideal.Quotient.mk _).comp U.ε.toRingHom →
        U.specialEnvelope.object.ideal ≤ RingHom.ker g' → g' = g := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let I := U.J.map (algebraMap P P₀)
  let E := U.specialEnvelope
  have hsurj : Function.Surjective U.reducedEpsilon := Ideal.quotientMap_surjective U.onto
  have hI : I = RingHom.ker U.reducedEpsilon := U.map_J_eq_ker_reducedEpsilon
  let e := (Ideal.quotEquivOfEq hI).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have he (x : P₀) : e (Ideal.Quotient.mk I x) = U.reducedEpsilon x := by
    exact (congrArg (RingHom.quotientKerEquivOfSurjective hsurj)
      (Ideal.quotEquivOfEq_mk hI x)).trans (RingHom.quotientKerEquivOfSurjective_apply_mk hsurj x)
  obtain ⟨_, g, hg, _, _, hker, huniq⟩ := dividedPowerEnvelope_factorization _ _ _ _ E
  refine ⟨e.toRingHom.comp g, ?_,
    (RingHom.ker_comp_of_injective g (f := e.toRingHom) e.injective).trans hker, ?_⟩
  · apply RingHom.ext
    intro x
    have hmap := DFunLike.congr_fun hg (algebraMap P P₀ x)
    exact (congrArg e hmap).trans ((he _).trans (reducedEpsilon_algebraMap U x))
  · intro g' hg' hkill
    have hh : (e.symm.toRingHom.comp g').comp E.algebraMap.toRingHom = Ideal.Quotient.mk I := by
      apply RingHom.ext
      intro x
      obtain ⟨y, rfl⟩ : ∃ y : P, algebraMap P P₀ y = x := Ideal.Quotient.mk_surjective x
      apply e.injective
      change e (e.symm (g' (algebraMap P U.C y))) = e (Ideal.Quotient.mk I (algebraMap P P₀ y))
      rw [RingEquiv.apply_symm_apply, he, reducedEpsilon_algebraMap]
      exact DFunLike.congr_fun hg' y
    have hker' : E.object.ideal ≤ RingHom.ker (e.symm.toRingHom.comp g') :=
      (RingHom.ker_comp_of_injective g' (f := e.symm.toRingHom) e.symm.injective).symm ▸ hkill
    have h' := huniq _ hh hker'
    exact RingHom.ext fun x => (e.apply_symm_apply (g' x)).symm.trans
      (congrArg e (DFunLike.congr_fun h' x))

end

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The augmentation C → R₀ extends ε reduced
modulo h and kills the distinguished divided power ideal. -/
theorem Presentation.exists_specialAug (U : Presentation P R) :
    ∃! g : U.C →+* R ⧸ level (algebraMap S R h) 1,
      g.comp (algebraMap P U.C) = (Ideal.Quotient.mk _).comp U.ε.toRingHom ∧
      U.specialEnvelope.object.ideal ≤ RingHom.ker g := by
  obtain ⟨g, hcoeff, hker, huniq⟩ := specialAug_factorization U
  exact ⟨g, ⟨hcoeff, hker.ge⟩, fun g' hg' => huniq g' hg'.1 hg'.2⟩

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The canonical augmentation of the ordinary envelope. -/
def Presentation.specialAug (U : Presentation P R) :
    U.C →+* R ⧸ level (algebraMap S R h) 1 := U.exists_specialAug.exists.choose

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The augmentation extends the reduced
presentation and its kernel contains the distinguished PD ideal. -/
theorem Presentation.specialAug_spec (U : Presentation P R) :
    U.specialAug.comp (algebraMap P U.C) = (Ideal.Quotient.mk _).comp U.ε.toRingHom ∧
      U.specialEnvelope.object.ideal ≤ RingHom.ker U.specialAug :=
  U.exists_specialAug.exists.choose_spec

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The kernel of C → R₀ is the distinguished
divided power ideal of the ordinary envelope. -/
theorem Presentation.ker_specialAug (U : Presentation P R) :
    RingHom.ker U.specialAug = U.specialEnvelope.object.ideal := by
  obtain ⟨g, _, hker, huniq⟩ := specialAug_factorization U
  rw [huniq U.specialAug U.specialAug_spec.1 U.specialAug_spec.2]
  exact hker

end Masullo.ADII
