module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Constant lifts at nilpotent precision

For the coefficients of ADII v1, equation (9.3.1), p. 27
(Complete, equation (I.3.5.5.2), p. 108), scalar extension along
a map killing a power of `h` identifies the tensor product of the constants
with the base change of the completed module.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h

namespace Precision

section Units

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat.{0} A)

/-- The generator `1 ⊗ x`, keeping track of the map defining scalar extension. -/
@[expose] def gen : M →+ (ModuleCat.extendScalars f).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom.toAddMonoidHom

/-- The canonical generators depend semilinearly on the input. -/
theorem gen_smul (a : A) (x : M) :
    gen f M (a • x) = f a • gen f M x :=
  map_smul ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom a x

/-- Extension of a morphism sends generators to generators. -/
theorem map_gen {M N : ModuleCat.{0} A} (u : M ⟶ N) (x : M) :
    (ModuleCat.extendScalars f).map u (gen f M x) = gen f N (u x) := by rfl

/-- Scalar extension commutes with the finite products indexing exterior symbols. -/
def array (ι : Type) [Fintype ι] :
    (ModuleCat.extendScalars f).obj (ModuleCat.of A (ι → M)) ≃ₗ[B]
      (ι → (ModuleCat.extendScalars f).obj M) :=
  letI := Classical.typeDecidableEq ι
  letI := f.toAlgebra
  TensorProduct.piRight A B B (fun _ : ι => M)

/-- The array of a generator is obtained by taking generators entry by entry. -/
theorem array_gen {ι : Type} [Fintype ι] (x : ι → M) :
    array f M ι (gen f (ModuleCat.of A (ι → M)) x) = fun i => gen f M (x i) := by rfl

/-- Induction on scalar multiples of the generators of an extended module. -/
theorem gen_induction (P : (ModuleCat.extendScalars f).obj M → Prop)
    (ht : ∀ b : B, ∀ x : M, P (b • gen f M x))
    (ha : ∀ x y, P x → P y → P (x + y)) (v : (ModuleCat.extendScalars f).obj M) : P v := by
  let := f.toAlgebra
  have he (b : B) (x : M) : P (b ⊗ₜ[A] x) := by
    have ht' : b • gen f M x = b ⊗ₜ[A] x := by
      change (b * 1) ⊗ₜ[A] x = b ⊗ₜ[A] x
      rw [mul_one]
    exact (congrArg P ht').mp (ht b x)
  induction v using TensorProduct.inductionOn with
  | tmul b x => exact he b x
  | add _ _ hx hy => exact ha _ _ hx hy

private theorem lift_gen (N : ModuleCat.{0} B) (g : M →+ N)
    (hg : ∀ a : A, ∀ x : M, g (a • x) = f a • g x) :
    ∃ u : (ModuleCat.extendScalars f).obj M ⟶ N, ∀ x, u (gen f M x) = g x := by
  let g' : M → (ModuleCat.restrictScalars f).obj N := fun x => g x
  let l : M ⟶ (ModuleCat.restrictScalars f).obj N :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars f).obj N)
      ({ toFun := g'
         map_add' := fun x y => map_add g x y
         map_smul' := fun r x => hg r x } : M →ₗ[A] (ModuleCat.restrictScalars f).obj N)
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv M N
  exact ⟨e.symm l, fun x => ConcreteCategory.congr_hom (e.apply_symm_apply l) x⟩

end Units

section Lift

variable {A B : Type} [CommRing A] [CommRing B]

/-- Polynomial evaluation modulo the nilpotence index gives a map out of the completion. -/
private theorem evaluate (g : A →+* B) (t : B) (m : ℕ) (ht : t ^ m = 0) :
    ∃ b : Ah(A) →+* B, b H(A) = t ∧ ∀ x, b (constIncl A x) = g x := by
  let P := S ⊗[ℤ] A
  let p : P →+* B := (Algebra.TensorProduct.lift (Polynomial.aeval (1 + t)) g.toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
  have hp : p (algebraMap S P h) = t := by
    change Algebra.TensorProduct.lift _ _ _ ((h : S) ⊗ₜ[ℤ] (1 : A)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, h, map_sub, map_one,
      Polynomial.aeval_X, add_sub_cancel_left]
  let I := hIdeal(P)
  have hk : I ^ m ≤ RingHom.ker p := by
    rw [show I = Ideal.span {algebraMap S P h} from rfl, Ideal.span_singleton_pow,
      Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow, hp, ht]
  let b := (Ideal.Quotient.lift _ p (fun _ hx => hk hx)).comp (AdicCompletion.evalₐ I m).toRingHom
  refine ⟨b, ?_, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S P Ah(A)]
    exact hp
  · change Algebra.TensorProduct.lift (Polynomial.aeval (1 + t)) g.toIntAlgHom
      (fun _ _ => Commute.all _ _) ((1 : S) ⊗ₜ[ℤ] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

private theorem hom_ext (f g : Ah(A) →+* B) (m : ℕ) (hf : f H(A) ^ m = 0)
    (hh : f H(A) = g H(A)) (hc : ∀ x, f (constIncl A x) = g (constIncl A x)) :
    f = g := by
  have aux (n : ℕ) (x : Ah(A)) :
      ∃ y : B, f x - g x = f H(A) ^ n * y := by
    induction n generalizing x with
    | zero => exact ⟨f x - g x, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := constAug_decomposition A x
      obtain ⟨y, hy⟩ := ih a
      refine ⟨y, ?_⟩
      conv_lhs => rw [ha]
      rw [map_add, map_add, map_mul, map_mul, hc, add_sub_add_left_eq_sub, ← hh,
        ← mul_sub, hy, pow_succ', mul_assoc]
  ext x
  obtain ⟨y, hy⟩ := aux m x
  exact sub_eq_zero.mp (by rw [hy, hf, zero_mul])

end Lift

section Coefficients

variable {R : Type} [CommRing R] (E : Type) [CommRing E] [Algebra R E]
    {B : Type} [CommRing B] (f : Ah(R) →+* B)
local notation "c" => f.comp (constIncl R)
local notation "X₀" => ModuleCat.of R E
local notation "Y₀" => relCoeff R E
local notation "X₁" => Functor.obj (ModuleCat.extendScalars (c)) X₀
local notation "Y₁" => Functor.obj (ModuleCat.extendScalars f) Y₀

private theorem lift_constants :
    ∃ u : X₁ ⟶ Y₁, ∀ x : E, u (gen (c) X₀ x) = gen f Y₀ (constIncl E x) := by
  let g : E →+ ↥(Y₁) := (gen f Y₀).comp (constIncl E).toAddMonoidHom
  refine lift_gen (c) X₀ Y₁ g ?_
  intro r x
  let z : E := x
  change gen f Y₀ (constIncl E (r • z)) = f (constIncl R r) • gen f Y₀ (constIncl E z)
  rw [Algebra.smul_def, map_mul, ← baseMap_constIncl]
  exact gen_smul f Y₀ (constIncl R r) (constIncl E z)

private theorem lift_evaluation (m : ℕ) (hf : f H(R) ^ m = 0) :
    ∃ v : Y₁ ⟶ X₁, ∀ x : E, v (gen f Y₀ (constIncl E x)) = gen (c) X₀ x := by
  let := (c).toAlgebra
  let g := (Algebra.TensorProduct.includeRight : E →ₐ[R] B ⊗[R] E)
  let a := algebraMap B (B ⊗[R] E)
  have ht : a (f H(R)) ^ m = 0 := by rw [← map_pow, hf, map_zero]
  obtain ⟨b, bh, bc⟩ := evaluate g.toRingHom _ m ht
  have hb : b.comp (baseMap R E).toRingHom = a.comp f := by
    apply hom_ext _ _ m
    · change b (baseMap R E H(R)) ^ m = 0
      rw [AlgHom.commutes, bh, ht]
    · change b (baseMap R E H(R)) = _
      rw [AlgHom.commutes, bh]
      rfl
    · intro r
      change b (baseMap R E (constIncl R r)) = _
      rw [baseMap_constIncl, bc]
      exact g.commutes r
  have hlin (r : Ah(R)) (x : Y₀) :
      b (r • x) = f r • b x := by
    let z : Ah(E) := x
    rw [Algebra.smul_def (f r)]
    change b (baseMap R E r * z) = a (f r) * b z
    rw [map_mul, show b (baseMap R E r) = a (f r) from RingHom.congr_fun hb r]
  obtain ⟨v, hv⟩ := lift_gen f Y₀ X₁ b.toAddMonoidHom hlin
  exact ⟨v, fun x => (hv _).trans (bc x)⟩

/-- Equality of maps out of the scalar extension can be tested on constants. -/
theorem constants_ext (m : ℕ) (hf : f H(R) ^ m = 0)
    {N : ModuleCat.{0} B} {u v : Y₁ ⟶ N}
    (hc : ∀ x : E, u (gen f Y₀ (constIncl E x)) = v (gen f Y₀ (constIncl E x))) :
    u = v := by
  have aux (n : ℕ) (x : Y₀) :
      ∃ y : N, u (gen f Y₀ x) - v (gen f Y₀ x) = f H(R) ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨u (gen f Y₀ x) - v (gen f Y₀ x), by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := constAug_decomposition E x
      obtain ⟨y, hy⟩ := ih a
      let a' : Y₀ := a
      let x' : Ah(E) := x
      let z : Y₀ := constIncl E (constAug E x)
      have hx : x = z + H(R) • a' := by
        change x' = constIncl E (constAug E x') + baseMap R E H(R) * a
        rw [AlgHom.commutes]
        exact ha
      refine ⟨y, ?_⟩
      rw [hx, map_add, gen_smul, map_add, map_add, show u (gen f Y₀ z) = v (gen f Y₀ z) from hc _,
        add_sub_add_left_eq_sub, map_smul, map_smul, ← smul_sub, hy, pow_succ', mul_smul]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  obtain ⟨y, hy⟩ := aux m x
  exact sub_eq_zero.mp (hy.trans (by rw [hf, zero_smul]))

/-- Paper: Complete equation (I.3.5.5.2), p. 108. At any nilpotent precision,
extension of the completed coefficient module is extension of the constants. -/
def constantsIso (m : ℕ) (hf : f H(R) ^ m = 0) : X₁ ≅ Y₁ := by
  let u := (lift_constants E f).choose
  let v := (lift_evaluation E f m hf).choose
  have hu := (lift_constants E f).choose_spec
  have hv := (lift_evaluation E f m hf).choose_spec
  refine ⟨u, v, ?_, ?_⟩
  · apply ModuleCat.ExtendScalars.hom_ext
    intro x
    exact (congrArg v (hu x)).trans (hv x)
  · apply constants_ext E f m hf
    intro x
    exact (congrArg u (hv x)).trans (hu x)

/-- On generators the coefficient isomorphism is constant inclusion. -/
theorem constantsIso_gen (m : ℕ) (hf : f H(R) ^ m = 0) (x : E) :
    (constantsIso E f m hf).hom (gen (c) X₀ x) = gen f Y₀ (constIncl E x) :=
  (lift_constants E f).choose_spec x

end Coefficients
end Precision

end Masullo.ADII.Scholze.RelFrame
