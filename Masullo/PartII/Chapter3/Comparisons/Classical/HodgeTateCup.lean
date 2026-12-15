module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Wedge

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The affine Hodge–Tate morphism on completed, twisted exterior powers.
The computation of its values takes place in the actual quotient complex.
Bijectivity in degrees above one is a separate question. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Tensor

variable {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    (l : M ≃ₗ[S] S) (n : ℕ)

private def evaluate : TensorPower S n M →ₗ[S] S :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra S (Fin n) S).compLinearMap
    (fun _ => l.toLinearMap))

private theorem evaluate_tprod (v : Fin n → M) :
    evaluate l n (PiTensorProduct.tprod S v) = ∏ i, l (v i) := by
  unfold evaluate
  rw [PiTensorProduct.lift.tprod]
  rfl

private theorem evaluate_bijective : Function.Bijective (evaluate l n) := by
  let v : Fin n → M := fun _ => l.symm 1
  let b := PiTensorProduct.tprod S v
  have hb : evaluate l n b = 1 := by
    simp only [b, evaluate_tprod, v, LinearEquiv.apply_symm_apply, Finset.prod_const_one]
  have h (x : TensorPower S n M) : evaluate l n x • b = x := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      have he (i : Fin n) : l (x i) • v i = x i := by
        apply l.injective
        rw [map_smul, show v i = l.symm 1 from rfl, LinearEquiv.apply_symm_apply,
          smul_eq_mul, mul_one]
      rw [map_smul, evaluate_tprod, smul_assoc]
      have e := (PiTensorProduct.tprod S (s := fun _ : Fin n => M)).map_smul_univ
        (fun i => l (x i)) v
      simp only [he, RingHom.id_apply] at e
      exact congrArg (c • ·) e.symm
    | add x y hx hy => rw [map_add, add_smul, hx, hy]
  exact ⟨fun x y he => (h x).symm.trans ((congrArg (· • b) he).trans (h y)),
    fun c => ⟨c • b, by rw [map_smul, hb, smul_eq_mul, mul_one]⟩⟩

end Tensor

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
local notation "π" => Ideal.Quotient.mk J
local notation "r" => pullbackCoordinate G R p
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => KaehlerDifferential A₀ R
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n Ω))
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "dual" => Module.Dual C (Ideal.Cotangent J)

section Bockstein

local notation:max "β" n:arg =>
  fibreBockstein J D.algebras (algebraMap A B (N.d p)) (equation N p) (markedGenerator_regular D) n

/-- Prepending a function cups with its Bockstein on the left. -/
theorem symbol_cons (n : ℕ) (x : Y) (v : Fin n → Y) :
    symbol D (n+1) (Fin.cons x v) = cup E (Nat.add_comm 1 n) (beta D x) (symbol D n v) := by
  rw [symbol_apply, products_succ, symbol_apply]
  have e : Fin.tail (fun i => beta D ((Fin.cons x v : Fin (n+1) → Y) i)) = (fun i => beta D (v i)) := by
    funext i
    simp only [Fin.tail_def, Fin.cons_succ]
  rw [e, Fin.cons_zero]

/-- Pure symbols are closed under the oriented Bockstein. -/
theorem bockstein_symbol (n : ℕ) (v : Fin n → Y) : β n (symbol D n v) = 0 := by
  induction n with
  | zero =>
    rw [symbol_apply, products_zero, ← beta_eq]
    have h := beta_leibniz D 1 1
    rw [one_mul, map_one (markedAction D 1)] at h
    change beta D 1 = beta D 1 + beta D 1 at h
    exact add_left_cancel (h.symm.trans (add_zero (beta D 1)).symm)
  | succ n ih =>
    erw [← Fin.cons_self_tail v, symbol_cons, beta_eq,
      bockstein_leibniz, fibreBockstein_square, ih, map_zero, LinearMap.zero_apply,
      map_zero, smul_zero, add_zero]

/-- On a function times a symbol, the Bockstein differentiates the
coefficient and places its differential first. -/
theorem bockstein_weighted_symbol (n : ℕ) (x : Y) (v : Fin n → Y) :
    β n (markedAction D n x (symbol D n v)) = symbol D (n+1) (Fin.cons x v) := by
  erw [← structure_cup, bockstein_leibniz, bockstein_symbol, map_zero, smul_zero,
    add_zero, symbol_cons, beta_eq]

end Bockstein

section Conormal

variable (N p)

/-- Contract each dual conormal factor against the class of the normalized
generator. In degree zero this is the identity on the coefficient ring. -/
def contractPower (n : ℕ) : L n ≃ₗ[C] C := by
  cases n with
  | zero => exact LinearEquiv.refl C C
  | succ n =>
    let l : dual ≃ₗ[C] C := (conormal N p).dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf _ _ _
    exact LinearEquiv.ofBijective _ (evaluate_bijective l (n+1))

variable (G) in
/-- A pure tensor of dual conormal factors, including the empty tensor. -/
def dualTensor (n : ℕ) (v : Fin n → dual) : L n := by
  cases n with
  | zero => exact (1 : C)
  | succ n => exact PiTensorProduct.tprod C v

theorem contractPower_apply (n : ℕ) (v : Fin n → dual) :
    contractPower N p n (dualTensor G p n v) =
      ∏ i, v i ((J).toCotangent (generator N p)) := by
  cases n with
  | zero => rw [Fin.prod_univ_zero]; rfl
  | succ n =>
    let l : dual ≃ₗ[C] C := (conormal N p).dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf _ _ _
    rw [← conormal_one]
    exact evaluate_tprod l (n+1) v

theorem contractPower_one : contractPower N p 1 = contract N p := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change contractPower N p 1 (dualTensor G p 1 v) = contract N p (PiTensorProduct.tprod C v)
  rw [contractPower_apply, Fin.prod_univ_one]
  erw [contract_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]

end Conormal

section Comparison

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The morphism on completed relative
forms with negative conormal power into derived Cartier-fibre cohomology.
It is constructed here without the claim of higher bijectivity. -/
def comparison (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (W n ⊗[C] L n) →ₗ[C] ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (n : ℤ)).obj
      ((scalarExtension π).obj (affineComplex D.algebras)) : ModuleCat.{u} C) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  let e := TensorProduct.congr (LinearEquiv.refl C (W n)) (contractPower N p n) ≪≫ₗ
    TensorProduct.rid C (W n)
  let f : (H n) →ₗ[C] ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (n : ℤ)).obj
      ((scalarExtension π).obj (affineComplex D.algebras)) : ModuleCat.{u} C) :=
    (diagonalFibreHomologyIso D n).inv.hom
  f.comp ((continuous D hD n).comp e.toLinearMap)

/-- Evaluation after identifying the derived fibre with quotient cohomology. -/
theorem comparison_tmul (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W n) (l : L n), (diagonalFibreHomologyIso D n).hom
      (comparison D hD n (x ⊗ₜ[C] l)) = contractPower N p n l • continuous D hD n x := by
  let := (completedResidue G p).toAlgebra
  intro x l
  let e := (diagonalFibreHomologyIso D n).toLinearEquiv
  change e (e.symm (continuous D hD n (contractPower N p n l • x))) = _
  exact (e.apply_symm_apply _).trans ((continuous D hD n).map_smul _ _)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. For t dx₁ ∧ ⋯ ∧ dxₙ and any pure
dual tensor the comparison contracts one dual factor per Bockstein
and multiplies the classes in the specified order. -/
theorem comparison_symbol (hD : D.IsAdamsDiagonal) (n : ℕ) (t : R) (v : Fin n → R)
    (l : Fin n → dual) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (diagonalFibreHomologyIso D n).hom (comparison D hD n
      (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i)))) ⊗ₜ[C]
          dualTensor G p n l)) =
      (∏ i, l i ((J).toCotangent (generator N p))) •
        markedAction D n (r t) (products E (structureMap D 1) n (fun i => beta D (r (v i)))) := by
  let := (completedResidue G p).toAlgebra
  rw [comparison_tmul, contractPower_apply, continuous_apply, symbol_apply]
  rfl

local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)

/-- The comparison in the normalized dual basis, evaluated in cochains
modulo boundaries using any integral lifts of the functions. -/
theorem comparison_edges (hD : D.IsAdamsDiagonal) (n : ℕ) (t : R) (v : Fin n → R)
    (w : Fin n → U 0) (b : Fin n → U 1)
    (hw : ∀ i, red 0 (w i) = (D.point ⦋0⦌).mark (r (v i)))
    (hb : ∀ i, diagonalDifferential D.algebras 0 (w i) =
      algebraMap B (U 1) (algebraMap A B (N.d p)) * b i) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (K).homologyι n ((diagonalFibreHomologyIso D n).hom (comparison D hD n
      (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i)))) ⊗ₜ[C]
        (contractPower N p n).symm 1))) =
      (K).pOpcycles n (@Mul.mul ((E).obj ⦋n⦌) _ ((D.point ⦋n⦌).mark (r t))
        (edges E n (fun i => red 1 (b i)))) := by
  let := (completedResidue G p).toAlgebra
  rw [comparison_tmul, LinearEquiv.apply_symm_apply, one_smul, continuous_apply]
  exact markedAction_apply D n _ _ _ (symbol_edges D n (r ∘ v) w b hw hb)

/-- In degree one this is exactly the existing twisted comparison, including
on completed inputs which do not come from algebraic forms. -/
theorem comparison_one (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    comparison D hD 1 = HodgeTateForms.comparison D := by
  let := (completedResidue G p).toAlgebra
  apply TensorProduct.ext'
  intro x l
  apply (diagonalFibreHomologyIso D 1).toLinearEquiv.injective
  exact (comparison_tmul D hD 1 x l).trans (by
    rw [contractPower_one, continuous_one]
    exact (HodgeTateForms.comparison_tmul D x l).symm)

end Comparison

section Multiplication

variable (R N p) in
/-- Remove the conormal power using the normalized equation. -/
def untwist (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (W n ⊗[C] L n) ≃ₗ[C] (W n) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  TensorProduct.congr (LinearEquiv.refl C (W n)) (contractPower N p n) ≪≫ₗ
    TensorProduct.rid C (W n)

theorem comparison_untwist (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W n ⊗[C] L n, (diagonalFibreHomologyIso D n).hom (comparison D hD n x) =
      continuous D hD n (untwist R N p n x) := by
  let := (completedResidue G p).toAlgebra
  intro x
  exact (diagonalFibreHomologyIso D n).toLinearEquiv.apply_symm_apply _

variable (R N p) in
/-- Wedge product with the conormal factors retained. Its value on pure
tensors concatenates the two lists of dual factors. -/
def twistedWedge (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (W i ⊗[C] L i) →ₗ[C] (W j ⊗[C] L j) →ₗ[C] (W (i+j) ⊗[C] L (i+j)) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  ((completedWedge A₀ R (p.val : C) i j).compl₁₂ (untwist R N p i).toLinearMap
    (untwist R N p j).toLinearMap).compr₂ (untwist R N p (i+j)).symm.toLinearMap

variable (R N p) in
private theorem untwist_tmul (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W n) (l : Fin n → dual),
      untwist R N p n (x ⊗ₜ[C] dualTensor G p n l) =
        (∏ k, l k ((J).toCotangent (generator N p))) • x := by
  let := (completedResidue G p).toAlgebra
  intro x l
  rw [← contractPower_apply]
  rfl

variable (R N p) in
theorem twistedWedge_tmul {i j : ℕ} (v : Fin i → dual) (w : Fin j → dual) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W i) (y : W j),
      twistedWedge R N p i j (x ⊗ₜ[C] dualTensor G p i v) (y ⊗ₜ[C] dualTensor G p j w) =
        completedWedge A₀ R (p.val : C) i j x y ⊗ₜ[C] dualTensor G p (i+j) (Fin.append v w) := by
  let := (completedResidue G p).toAlgebra
  intro x y
  change (untwist R N p (i+j)).symm
    (completedWedge A₀ R (p.val : C) i j
      (untwist R N p i (x ⊗ₜ[C] dualTensor G p i v))
      (untwist R N p j (y ⊗ₜ[C] dualTensor G p j w))) = _
  rw [LinearEquiv.symm_apply_eq]
  rw [untwist_tmul, untwist_tmul, untwist_tmul, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_smul, LinearMap.smul_apply, mul_smul]
  rw [smul_comm]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Multiplicativity on all twisted
completed forms, computing the target product on quotient cochains. -/
theorem comparison_mul (hD : D.IsAdamsDiagonal) (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W i ⊗[C] L i) (y : W j ⊗[C] L j),
      (diagonalFibreHomologyIso D (i+j)).hom
        (comparison D hD (i+j) (twistedWedge R N p i j x y)) =
      cup E (rfl : i+j = i+j) ((diagonalFibreHomologyIso D i).hom (comparison D hD i x))
        ((diagonalFibreHomologyIso D j).hom (comparison D hD j y)) := by
  let := (completedResidue G p).toAlgebra
  intro x y
  rw [comparison_untwist, comparison_untwist, comparison_untwist]
  have he : untwist R N p (i+j) (twistedWedge R N p i j x y) =
      completedWedge A₀ R (p.val : C) i j (untwist R N p i x) (untwist R N p j y) :=
    (untwist R N p (i+j)).apply_symm_apply _
  rw [he, continuous_wedge]

end Multiplication

section Naturality

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
    (D' : MarkedDiagram N V' p) (ρ : R →ₐ[A ⧸ G.I] R')

/-- The twisted comparison commutes with restrictions of Adams diagonals. -/
theorem comparison_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p) (hD : D.IsAdamsDiagonal) (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W n ⊗[C] L n, homologyMap
      ((affineCochains C).map (Functor.whiskerRight f (cartierFibre J))) n
      ((diagonalFibreHomologyIso D n).hom (comparison D hD n x)) =
      (diagonalFibreHomologyIso D' n).hom
        (comparison D' hD' n ((restrict ρ n P).rTensor (L n) x)) := by
  let := (completedResidue G p).toAlgebra
  intro x
  let g := (affineCochains C).map (Functor.whiskerRight f (cartierFibre J))
  let u := (homologyMap g n).hom.toAddMonoidHom.comp
    ((diagonalFibreHomologyIso D n).hom.hom.toAddMonoidHom.comp
      (comparison D hD n).toAddMonoidHom)
  let b := (diagonalFibreHomologyIso D' n).hom.hom.toAddMonoidHom.comp
    ((comparison D' hD' n).toAddMonoidHom.comp
      ((restrict ρ n P).rTensor (L n)).toAddMonoidHom)
  induction x using TensorProduct.inductionOn with
  | tmul w l =>
    rw [LinearMap.rTensor_tmul, comparison_tmul, comparison_tmul, map_smul,
      continuous_natural D D' ρ f a hD hD' hρ hf]
  | add x y hx hy =>
    exact (u.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (b.map_add x y).symm)

end Naturality

end Masullo.ADIV.PrimeComparison.HodgeTateCup
