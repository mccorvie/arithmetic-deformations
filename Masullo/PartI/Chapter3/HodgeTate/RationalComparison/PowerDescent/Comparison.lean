module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Stage
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Local

/-!
ADII v1, Theorem 10.5.1, p. 37, lines 2938–2967.
Complete, Theorem I.3.1.3.1, pp. 76–77, lines 5638–5675.

For the actual constant stage, the image of the localized enlargement equals
the power cover. The comparison commutes with the actual substitutions,
including noninjective block maps.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open scoped TensorProduct

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "T[" r "]" => MvPolynomial (Fin r) K
local notation "Q[" r "]" => Localization (commonDenominators r)
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "U[" A "," W "," n "]" => (ToricPresentation.blocks (stage A W) n)
local notation "D[" A "," W "," m "]" => (chart V[m] A W (algebraMap S K (cycl m)))
local notation "Branch[" ν "," m "," e "]" =>
  ((e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
    (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))

variable {r e m : ℕ} [NeZero m] {R : Type} [CommRing R] [Algebra S R]

private theorem adams_X (U : ToricPresentation r R) (i : Fin r) (he : e ≠ 0) :
    U.toAmbient.lambda.adams e (X i) = X i ^ e := by
  induction e using Nat.recOnMul with
  | zero => exact absurd rfl he
  | one => rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact U.toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp he
    rw [← U.toAmbient.special.adams_adams, hb hb₀, ← U.toAmbient.special.coe_adamsRingHom ha₀,
      map_pow, U.toAmbient.special.coe_adamsRingHom ha₀, ha ha₀, ← pow_mul]

/-- An integral relation has no coefficient deformation under Adams. -/
theorem integral_frac (U : ToricPresentation r R) (hm : 1 < m) (he : e ≠ 0)
    (x : MvPolynomial (Fin r) ℤ) :
    realize r (frac (U.toAmbient.lambda.adams e (MvPolynomial.map (algebraMap ℤ S) x)) hm) =
      expand e (divided (algebraMap S K (cycl m)) x) := by
  rw [realize_frac, divided, map_mul, expand_C]
  apply congrArg (C (algebraMap S K (cycl m))⁻¹ * ·)
  rw [← U.toAmbient.special.coe_adamsRingHom he]
  induction x using MvPolynomial.induction_on with
  | C z =>
    rw [show (C z : MvPolynomial (Fin r) ℤ) = (z : MvPolynomial (Fin r) ℤ) from
      by simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* MvPolynomial (Fin r) ℤ) z)]
    simp only [map_intCast]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X x i hx =>
    have hxi : U.toAmbient.special.adamsRingHom he (X i) = X i ^ e :=
      (congrFun (U.toAmbient.special.coe_adamsRingHom he) _).trans (adams_X U i he)
    simp only [map_mul, map_X, hx, expand_X, hxi, map_pow]

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Equality of fractional
algebras after localizing the actual stage, for both exponent branches. -/
theorem localMap_range (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ) :
    (localMap U[A,W,n] ν m).range = (D[A,W,m].upstairs e).ring n := by
  have he₀ : e ≠ 0 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rw [upstairs_ring]
  apply le_antisymm
  · refine localMap_span_le _ _ hm he _ (fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
      _ (blocks_J A W n) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [integral_frac _ hm he₀]
    exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  · apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, localMap_X U[A,W,n] ν m i⟩
    have hx' : MvPolynomial.map (algebraMap ℤ S) x ∈ U[A,W,n].J := by
      rw [blocks_J]
      exact Ideal.subset_span ⟨x, hx, rfl⟩
    let z : U[A,W,n].enlarged ν := ⟨_, selected_frac_mem _ ν hm he _ hx'⟩
    refine ⟨1 ⊗ₜ[S] z, ?_⟩
    change localMap U[A,W,n] ν m (1 ⊗ₜ[S] z) = _
    rw [localMap_tmul, one_smul]
    exact integral_frac _ hm he₀ x

/-- The actual algebra isomorphism in arbitrary degree, over the local base. -/
def chartEquiv (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ) :
    V[m] ⊗[S] U[A,W,n].enlarged ν ≃ₐ[V[m]] (D[A,W,m].upstairs e).ring n :=
  (AlgEquiv.ofInjective _ (localMap_injective U[A,W,n] ν m)).trans
    (Subalgebra.equivOfEq _ _ (localMap_range ν A W hm he n))

/-- The isomorphism is induced by the original embedding of fractions. -/
theorem chartEquiv_val (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (x : V[m] ⊗[S] U[A,W,n].enlarged ν) :
    (chartEquiv ν A W hm he n x).val = localMap U[A,W,n] ν m x := by rfl

section Naturality

variable {n l : ℕ}

private theorem realize_common (U : ToricPresentation r R) (f : Fin (n+1) → Fin (l+1))
    (x : Q[(n+1)*r]) :
    realize _ (ToricPresentation.commonMap (blockPresentationMap U f) x) =
      rename (blockIndex f) (realize _ x) := by
  let g := blockPresentationMap U f
  have he : (realize _).comp (ToricPresentation.commonMap g) =
      (rename (blockIndex f)).toRingHom.comp (realize ((n+1)*r)) := by
    apply IsLocalization.ringHom_ext (commonDenominators ((n+1)*r))
    apply RingHom.ext
    intro a
    have hg : ToricPresentation.commonMap g (algebraMap _ _ a) =
        algebraMap _ _ (g.toRingHom a) := IsLocalization.map_eq _ a
    rw [RingHom.comp_apply, RingHom.comp_apply, hg, realize_poly, RingHom.comp_apply,
      RingHom.comp_apply, realize_poly, show g = blockPresentationMap U f from rfl,
      blockPresentationMap_toRingHom]
    exact map_rename _ _ _
  exact RingHom.congr_fun he x

private def blockAlg (U : ToricPresentation r R) (f : Fin (n+1) → Fin (l+1)) :
    (U.blocks n).enlarged ν →ₐ[S] (U.blocks l).enlarged ν where
  toRingHom := ToricPresentation.enlargedMap (blockPresentationMap U f)
    (blockPresentationMap_J U f) ν
  commutes' s := by
    apply Subtype.ext
    let g := blockPresentationMap U f
    change ToricPresentation.commonMap g (algebraMap S _ s) = algebraMap S _ s
    rw [IsScalarTower.algebraMap_apply S P[(n+1)*r] Q[(n+1)*r],
      IsScalarTower.algebraMap_apply S P[(l+1)*r] Q[(l+1)*r]]
    exact (IsLocalization.map_eq (ToricPresentation.commonDenominators_le_comap g) _).trans
      (congrArg _ (g.over s))

/-- The simplex maps of the localized enlargement, using `Sec10e.enlargedMap`. -/
def tensorBlock (U : ToricPresentation r R) (m : ℕ) [NeZero m] (f : Fin (n+1) → Fin (l+1)) :
    V[m] ⊗[S] (U.blocks n).enlarged ν →ₐ[V[m]] V[m] ⊗[S] (U.blocks l).enlarged ν :=
  Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) (blockAlg ν U f)

/-- On a pure tensor the map fixes the left factor and applies the actual
enlargement map on the right factor. -/
theorem tensorBlock_tmul (U : ToricPresentation r R) (f : Fin (n+1) → Fin (l+1))
    (v : V[m]) (x : (U.blocks n).enlarged ν) :
    tensorBlock ν U m f (v ⊗ₜ[S] x) = v ⊗ₜ[S] ToricPresentation.enlargedMap
      (blockPresentationMap U f) (blockPresentationMap_J U f) ν x := by rfl

/-- The ambient embeddings intertwine every vertex map. -/
theorem localMap_tensorBlock (U : ToricPresentation r R) (f : Fin (n+1) → Fin (l+1))
    (x : V[m] ⊗[S] (U.blocks n).enlarged ν) :
    localMap (U.blocks l) ν m (tensorBlock ν U m f x) =
      rename (blockIndex f) (localMap (U.blocks n) ν m x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v x =>
    rw [tensorBlock_tmul, localMap_tmul, localMap_tmul]
    exact (congrArg (v • ·) (realize_common U f x.val)).trans
      (map_smul ((rename (blockIndex f)).restrictScalars V[m]) v _).symm

/-- Naturality of the algebra isomorphism, including codegeneracies. -/
theorem chartEquiv_natural (hm : 1 < m) (he : Branch[ν,m,e]) (f : Fin (n+1) → Fin (l+1))
    (x : V[m] ⊗[S] U[A,W,n].enlarged ν) :
    chartEquiv ν A W hm he l (tensorBlock ν (stage A W) m f x) =
      (D[A,W,m].upstairs e).subst f (chartEquiv ν A W hm he n x) := by
  apply Subtype.ext
  rw [PolynomialNerve.subst_val, chartEquiv_val, chartEquiv_val, localMap_tensorBlock]

end Naturality
end Masullo.ADII.Hab.PowerDescent
