module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap.Action

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

Degree zero has no incoming boundaries. Its Bockstein quotient is the
equalizer of the two cofaces modulo the primitive divisor. This description
retains the algebra structure before and after specialization. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct Simplicial ChangeOfRings

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "C[" ν "," A "," n "]" =>
  (Functor.obj (Masullo.ADII.Hab.common (enlargedData ν) A) ⦋n⦌ : CommAlgCat Habiro)
local notation "tₘ[" m "]" => (algebraMap S Habiro (cycl m))
local notation "kₘ[" m "]" => (CyclotomicField m ℚ)

local notation "W[" ν "," A "," hm "]" =>
  (bockstein (algebraMap S Habiro (cycl _)) E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl _)))
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "H[" ν "," A "," m "," hm "]" => (Functor.obj G[m] W[ν,A,hm] :
  CochainComplex (ModuleCat kₘ[m]) ℤ)

section Equalizer

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
  (t : R)

local notation "I[" T "]" => (Ideal.span {algebraMap R T t})

private def reduceFace (f : B →ₐ[R] C) : B ⧸ I[B] →ₐ[R] C ⧸ I[C] :=
  Ideal.quotientMapₐ I[C] f (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    change f (algebraMap R B t) ∈ I[C]
    rw [AlgHom.commutes]
    exact Ideal.subset_span rfl)))

/-- Equalizer of the two cofaces after reduction modulo a scalar. -/
private def symbolEqualizer (f g : B →ₐ[R] C) : Subalgebra R (B ⧸ I[B]) :=
  AlgHom.equalizer (reduceFace t f) (reduceFace t g)

private theorem mod_iff (x y : B) :
    Ideal.Quotient.mk I[B] x = Ideal.Quotient.mk I[B] y ↔ ∃ w, t • w = x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact exists_congr fun w => by rw [Algebra.smul_def, eq_comm]

private theorem equalizer_mk (f g : B →ₐ[R] C) (x : B) :
    Ideal.Quotient.mk I[B] x ∈ symbolEqualizer t f g ↔ ∃ w, t • w = f x - g x :=
  mod_iff t _ _

variable (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (e : B ≃ₗ[R] K.X 0) (e' : C ≃ₗ[R] K.X 1) (f g : B →ₐ[R] C)

private theorem cycle_iff (hd : ∀ x, (K.d 0 1).hom (e x) = e' (f x - g x)) (x : B) :
    e x ∈ decalageCycles t K 0 ↔ Ideal.Quotient.mk I[B] x ∈ symbolEqualizer t f g := by
  rw [mem_decalageCycles_iff, equalizer_mk]
  change (∃ y : K.X 1, t • y = (K.d 0 1).hom (e x)) ↔ _
  rw [hd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e'.symm y, by rw [← map_smul, hy, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨w, hw⟩
    exact ⟨e' w, by rw [← map_smul, hw]⟩

private def cycleMap (hd : ∀ x, (K.d 0 1).hom (e x) = e' (f x - g x)) :
    decalageCycles t K 0 →ₗ[R] symbolEqualizer t f g :=
  ((Ideal.Quotient.mkₐ R I[B]).toLinearMap.comp
    (e.symm.toLinearMap.comp (decalageCycles t K 0).subtype)).codRestrict
      (symbolEqualizer t f g).toSubmodule fun x => by
        apply (cycle_iff t K e e' f g hd (e.symm x.val)).mp
        rw [LinearEquiv.apply_symm_apply]
        exact x.property

private theorem cycleMap_surj (hd : ∀ x, (K.d 0 1).hom (e x) = e' (f x - g x)) :
    Function.Surjective (cycleMap t K e e' f g hd) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨⟨e x, (cycle_iff t K e e' f g hd x).mpr hy⟩, Subtype.ext ?_⟩
  exact congrArg (Ideal.Quotient.mk I[B]) (e.symm_apply_apply x)

private theorem no_boundaries (hn : Subsingleton (K.X (-1))) :
    (⨆ j, LinearMap.range (K.d j 0).hom) = ⊥ := by
  refine bot_unique (iSup_le fun j => ?_)
  rintro _ ⟨x, rfl⟩
  by_cases hj : j + 1 = 0
  · have : j = -1 := by omega
    subst j
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  · rw [K.shape j 0 hj]
    exact Submodule.zero_mem _

private theorem cycleMap_ker (hd : ∀ x, (K.d 0 1).hom (e x) = e' (f x - g x))
    (hn : Subsingleton (K.X (-1))) :
    bocksteinRel t K 0 = LinearMap.ker (cycleMap t K e e' f g hd) := by
  ext x
  rw [bocksteinRel, no_boundaries K hn, sup_bot_eq, Submodule.mem_comap,
    LinearMap.mem_ker, Subtype.ext_iff]
  change (∃ y : K.X 0, t • y = x.val) ↔ Ideal.Quotient.mk I[B] (e.symm x.val) = 0
  rw [← (Ideal.Quotient.mk I[B]).map_zero, mod_iff, sub_zero]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, by rw [← map_smul, hy]⟩
  · rintro ⟨w, hw⟩
    exact ⟨e w, by rw [← map_smul, hw, LinearEquiv.apply_symm_apply]⟩

private def equalizerEquiv (hd : ∀ x, (K.d 0 1).hom (e x) = e' (f x - g x))
    (hn : Subsingleton (K.X (-1))) :
    (decalageCycles t K 0 ⧸ bocksteinRel t K 0) ≃ₗ[R] symbolEqualizer t f g :=
  (Submodule.quotEquivOfEq _ _ (cycleMap_ker t K e e' f g hd hn)).trans
    ((cycleMap t K e e' f g hd).quotKerEquivOfSurjective (cycleMap_surj t K e e' f g hd))

end Equalizer

section Integral

open SimplexCategory

local notation "I₀[" ν "," A "," m "]" =>
  (Ideal.span {algebraMap Habiro C[ν,A,0] tₘ[m]})

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ}

private def face (i : Fin 2) : C[ν,A,0] →ₐ[Habiro] C[ν,A,1] :=
  ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ i)).hom

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Degree-zero
cohomology modulo the primitive divisor, as an algebra of functions. -/
def symbolFunctions (m : ℕ) :
    Subalgebra Habiro (C[ν,A,0] ⧸ I₀[ν,A,m]) :=
  symbolEqualizer tₘ[m] (face ν A 0) (face ν A 1)

/-- Membership in the degree-zero equalizer is exactly divisibility of
the difference of the two cofaces. -/
theorem mem_symbolFunctions_mk (m : ℕ) (x : C[ν,A,0]) :
    Ideal.Quotient.mk I₀[ν,A,m] x ∈ symbolFunctions ν A m ↔
      ∃ w, tₘ[m] • w =
        ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ (0 : Fin 2))).hom x -
        ((Masullo.ADII.Hab.common (enlargedData ν) A).map (δ (1 : Fin 2))).hom x :=
  equalizer_mk tₘ[m] (face ν A 0) (face ν A 1) x

private theorem degreeZero_d (x : C[ν,A,0]) :
    (E[ν,A].d 0 1).hom (symbolCochainEquiv ν A 0 x) =
      symbolCochainEquiv ν A 1 (face ν A 0 x - face ν A 1 x) := by
  refine (symbolCochainEquiv_d ν A 0 x).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, pow_zero, pow_one, one_smul, neg_smul,
    sub_eq_add_neg]
  rfl

/-- Sending a class to the reduction of its representative identifies the
Bockstein term with the equalizer of the reduced cofaces. -/
def symbolFunctionsEquiv (hm : 1 < m) :
    (W[ν,A,hm].X 0) ≃ₗ[Habiro] symbolFunctions ν A m :=
  equalizerEquiv tₘ[m] E[ν,A] (symbolCochainEquiv ν A 0) (symbolCochainEquiv ν A 1)
    (face ν A 0) (face ν A 1) (degreeZero_d ν A)
    (ModuleCat.subsingleton_of_isZero ((totalComplex (enlargedData ν) A).isZero_extend_X
      ComplexShape.embeddingUpNat (-1) (fun n hn => by
        rw [ComplexShape.embeddingUpNat_f] at hn
        omega)))

/-- The underlying function is the reduction of the cochain. -/
theorem symbolFunctionsEquiv_mk (hm : 1 < m) (x : decalageCycles tₘ[m] E[ν,A] 0) :
    (symbolFunctionsEquiv ν A hm (Submodule.Quotient.mk x)).val =
      Ideal.Quotient.mk I₀[ν,A,m] ((symbolCochainEquiv ν A 0).symm x.val) := by rfl

private def functionOfLabel (hm : 1 < m) (a : A.obj) : symbolFunctions ν A m :=
  ⟨Ideal.Quotient.mk I₀[ν,A,m] (symbolLift ν A m 0 0 a), by
    apply (mem_symbolFunctions_mk ν A m _).mpr
    rw [symbolLift_face, symbolLift_face]
    exact symbolLift_sub ν A hm _ _ _ _⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The map on functions
before passing to the cyclotomic field. -/
def symbolFunctionsHom (hm : 1 < m) : A.obj →+* symbolFunctions ν A m where
  toFun := functionOfLabel ν A hm
  map_one' := Subtype.ext (((mod_iff tₘ[m] _ _).mpr
    (symbolLift_relations ν A hm 0 1 1).1).trans (map_one (Ideal.Quotient.mk I₀[ν,A,m])))
  map_add' a b := Subtype.ext (((mod_iff tₘ[m] _ _).mpr
    (symbolLift_relations ν A hm 0 a b).2.1).trans (map_add (Ideal.Quotient.mk I₀[ν,A,m]) _ _))
  map_mul' a b := Subtype.ext (((mod_iff tₘ[m] _ _).mpr
    (symbolLift_relations ν A hm 0 a b).2.2).trans (map_mul (Ideal.Quotient.mk I₀[ν,A,m]) _ _))
  map_zero' := by
    apply Subtype.ext
    obtain ⟨w, hw⟩ := (symbolLift_relations ν A hm 0 0 0).2.1
    rw [zero_add (0 : A.obj), sub_add_cancel_left] at hw
    refine ((mod_iff tₘ[m] (symbolLift ν A m 0 0 0) 0).mpr ⟨-w, ?_⟩).trans
      (map_zero (Ideal.Quotient.mk I₀[ν,A,m]))
    rw [smul_neg, hw, neg_neg, sub_zero]

/-- The value on a label before extension of scalars. -/
theorem symbolFunctionsHom_apply (hm : 1 < m) (a : A.obj) :
    (symbolFunctionsHom ν A hm a).val =
      Ideal.Quotient.mk I₀[ν,A,m] (symbolLift ν A m 0 0 a) := by rfl

end Integral

section Field

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- The algebra of functions after extension of scalars along `zetaHom`.
Its underlying vector space is identified with the target in degree zero by
`symbolH0Equiv`. -/
@[expose] def symbolH0 (m : ℕ) [NeZero m] : CommAlgCat.{0} kₘ[m] :=
  letI := (zetaHom m).toAlgebra
  CommAlgCat.of kₘ[m] (kₘ[m] ⊗[Habiro] (symbolFunctions ν A m))

/-- The linear identification from the specialized degree-zero Bockstein
quotient to its model as a commutative algebra. -/
def symbolH0Equiv (hm : 1 < m) : H[ν,A,m,hm].X 0 ≃ₗ[kₘ[m]] symbolH0 ν A m :=
  letI := (zetaHom m).toAlgebra
  LinearEquiv.baseChange Habiro kₘ[m] _ _ (symbolFunctionsEquiv ν A hm)

/-- Representative formula after extension of scalars. -/
theorem symbolH0Equiv_mk (hm : 1 < m) (c : kₘ[m]) (x : decalageCycles tₘ[m] E[ν,A] 0) :
    symbolH0Equiv ν A hm
      (c ⊗ₜ[Habiro,zetaHom m] (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] 0) x)) =
      c ⊗ₜ[Habiro,zetaHom m] (symbolFunctionsEquiv ν A hm (Submodule.Quotient.mk x)) := by
  rfl

private def includeFunctions (hm : 1 < m) : A.obj →+* symbolH0 ν A m :=
  letI := (zetaHom m).toAlgebra
  (Algebra.TensorProduct.includeRight (A := kₘ[m]) (R := Habiro)).toRingHom.comp
    (symbolFunctionsHom ν A hm)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The degree-zero
comparison as a homomorphism of cyclotomic field algebras. -/
def symbolMapZeroAlg (hm : 1 < m) : kₘ[m] ⊗[ℤ] A.obj →ₐ[kₘ[m]] symbolH0 ν A m :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (includeFunctions ν A hm).toIntAlgHom
    (fun _ _ => Commute.all _ _)

/-- A label maps to its reduced powered coordinate with coefficient one. -/
theorem symbolMapZeroAlg_label (hm : 1 < m) (a : A.obj) :
    symbolMapZeroAlg ν A hm ((1 : kₘ[m]) ⊗ₜ[ℤ] a) =
      (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m] (symbolFunctionsHom ν A hm a) := by
  change algebraMap kₘ[m] (symbolH0 ν A m) 1 * includeFunctions ν A hm a = _
  rw [map_one, one_mul]
  rfl

end Field

end Masullo.ADII.Hab
