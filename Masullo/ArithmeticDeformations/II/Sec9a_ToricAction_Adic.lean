module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.Regular.Pair

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete, Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

For a single toric presentation the canonical map from the p-adic to
the (p,h)-adic completion is an isomorphism of algebras over the completed base.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open Masullo.ADII.Affine RingTheory.Sequence
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)
local notation "ip(" U "," p ")" => Ideal.span {((p : ℕ) : coefficient U)}
local notation "padic(" U "," p ")" => AdicCompletion ip(U,p) (coefficient U)
local notation "j(" U "," p ")" => algebraMap (coefficient U) padic(U,p)

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R') (p : Nat.Primes)

section Comparison

/-- The h-completeness of the coefficient ring, expressed using its own
parameter ideal. This uses the two orders of completion in §I.3.3.1. -/
public theorem toric_complete :
    IsAdicComplete (Ideal.span {parameter (coefficient U)}) (coefficient U) := by
  let X := OrderRing.localB U.toPresentation poly
  let Y := OrderRing.localD U.toPresentation poly
  let c : CompletionPair X Y := CompletionPair.localPolynomial U.toPresentation poly
  let I := Ideal.span {parameter X.HLimit}
  let T := AdicCompletion I X.HLimit
  let E : Y.HLimit ≃ₐ[P[e]] T := c.mixedEquiv.trans X.iteratedEquiv
  have ht : E (parameter Y.HLimit) = algebraMap X.HLimit T (parameter X.HLimit) :=
    (E.commutes (algebraMap S P[e] h)).trans
      (IsScalarTower.algebraMap_apply P[e] X.HLimit T _).symm
  rw [parameter, toric_scalar]
  change IsAdicComplete (Ideal.span {parameter Y.HLimit}) Y.HLimit
  apply (IsAdicComplete.congr_ringEquiv _ E.toRingEquiv).mp
  have hmap : Ideal.map E.toRingEquiv (Ideal.span {parameter Y.HLimit}) =
      I.map (algebraMap X.HLimit T) := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span {x}) ht
  rw [hmap]
  exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)

private theorem joint_bijective {B : Type} [CommRing B] (a t : B)
    (hr : IsWeaklyRegular B [t, a]) (hc : IsAdicComplete (Ideal.span {t}) B)
    (K : Ideal B) (hK : K = Ideal.span {a, t})
    (f : AdicCompletion (Ideal.span {a}) B →ₐ[B] AdicCompletion K B) :
    Function.Bijective f := by
  rw [Ideal.span_insert] at hK
  subst K
  let I := Ideal.span {a}
  let J := Ideal.span {t}
  let i := AdicCompletion.ofLinearEquiv J B
  let g := (AdicCompletion.congr I i).restrictScalars B
  have ha (n : ℕ) : IsSMulRegular (B ⧸ (J ^ n • ⊤ : Submodule B B)) a := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1
  let E := g.trans (AdicCompletion.iteratedEquivSup B ha)
  have he (x : B) : E (algebraMap B _ x) = algebraMap B _ x := by
    rw [LinearEquiv.trans_apply, AdicCompletion.iteratedEquivSup_apply]
    have hg : g (algebraMap B _ x) = AdicCompletion.of I _ (AdicCompletion.of J B x) :=
      AdicCompletion.map_of I i.toLinearMap x
    rw [hg]
    exact AdicCompletion.iteratedToSup_of_of I J B x
  have heq (x : AdicCompletion I B) : f x = E x := by
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨b, hb⟩ := approx I (Submodule.fg_span_singleton _) x n
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hb
    obtain ⟨z, hz⟩ := hb
    have hx : x = a ^ n • z + algebraMap B _ b := by
      rw [Algebra.smul_def, ← hz, sub_add_cancel]
    have hz' : Ideal.Quotient.mk ((I ⊔ J) ^ n) (a ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)) n)
    rw [hx, map_add f, map_smul f, f.commutes, map_add E, map_smul E, he,
      map_add, map_smul, map_add, map_smul]
    dsimp only [I, J] at hz' ⊢
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hz', zero_mul]
  exact (show (f : AdicCompletion I B → _) = E from funext heq).symm ▸ E.bijective

private theorem toric_pair : IsWeaklyRegular (coefficient U)
    [parameter (coefficient U), (p.val : coefficient U)] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff]
  refine ⟨toric_regular U, fun x y he => ?_⟩
  obtain ⟨z, hz⟩ := cancel_mod U p x y he.symm
  exact ⟨z, Submodule.mem_top, hz.symm⟩

/-- Paper: Proposition I.3.5.2.2, p. 101. The canonical comparison from ordinary
p-adic completion to joint completion for the individual toric coefficients. -/
public def toricPadicEquiv : padic(U,p) ≃ₐ[Sh] PC(U,p) :=
  let B := coefficient U
  let F : padic(U,p) →ₐ[B] AdicCompletion (primeIdeal p B) B :=
    AdicCompletion.mapₐ (AlgHom.id B B) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.id_apply]
      exact Ideal.subset_span (Set.mem_insert _ _))
  (AlgEquiv.ofBijective F (joint_bijective _ _ (toric_pair U p) (toric_complete U) _
    rfl F)).restrictScalars Sh

/-- The comparison preserves the completion units. -/
public theorem toricPadicEquiv_of (x : coefficient U) :
    toricPadicEquiv U p (j(U,p) x) = toricUnit U p x := by
  exact AdicCompletion.mapₐ_of (AlgHom.id (coefficient U) (coefficient U))
    (I := ip(U,p)) (I' := primeIdeal p (coefficient U))
    (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.id_apply]
      exact Ideal.subset_span (Set.mem_insert _ _)) x

end Comparison

section Action

/-- The map induced by the completed presentation map on ordinary p-adic completions. -/
public def toricPadicMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    padic(U,p) →ₐ[Sh] padic(V,p) :=
  AdicCompletion.mapₐ (toricMap U V g) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

/-- The underlying map on the original coefficients is the local completed map. -/
public theorem toricPadicMap_of (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : coefficient U) :
    toricPadicMap U V p g (j(U,p) x) =
      j(V,p) (U.localCompletedMap V.toPresentation poly poly g x) :=
  AdicCompletion.mapₐ_of (toricMap U V g) (I := ip(U,p)) (I' := ip(V,p))
    (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact Ideal.mem_span_singleton_self _) x

private theorem comparison_apply (x : padic(U,p)) :
    toricPadicEquiv U p x =
      AdicCompletion.mapₐ (AlgHom.id Sh (coefficient U))
        (I := ip(U,p)) (I' := primeIdeal p (coefficient U)) (by
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.id_apply]
          exact Ideal.subset_span (Set.mem_insert _ _)) x := by
  unfold toricPadicEquiv
  exact AdicCompletion.mapₐ_congr (f₁ := AlgHom.id (coefficient U) (coefficient U))
    (hf₁ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.id_apply]
      exact Ideal.subset_span (Set.mem_insert _ _))
    (f₂ := AlgHom.id Sh (coefficient U)) (hf₂ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, AlgHom.id_apply]
      exact Ideal.subset_span (Set.mem_insert _ _)) (fun _ => rfl) x

/-- The two completions compare naturally for arbitrary presentation maps. -/
public theorem toricPadicEquiv_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : padic(U,p)) :
    toricPadicEquiv V p (toricPadicMap U V p g x) =
      primeCompletionMap p (toricMap U V g) (toricPadicEquiv U p x) := by
  rw [comparison_apply, comparison_apply]
  unfold toricPadicMap primeCompletionMap
  symm
  apply AdicCompletion.mapₐ_comm
  exact fun _ => rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The same toric action expressed as
a ring endomorphism of the ordinary p-adic completion. -/
public def toricPadicOperation : padic(U,p) →+* padic(U,p) :=
  let E := (toricPadicEquiv U p).toRingEquiv
  E.symm.toRingHom.comp ((toricOperation U p).comp E.toRingHom)

/-- The joint and ordinary p-adic descriptions give the same Frobenius. -/
public theorem toricPadicEquiv_operation (x : padic(U,p)) :
    toricPadicEquiv U p (toricPadicOperation U p x) =
      toricOperation U p (toricPadicEquiv U p x) :=
  (toricPadicEquiv U p).apply_symm_apply _

/-- Paper: Proposition I.3.5.2.2, p. 101. On the actual p-component this is the
fractional Frobenius. -/
public theorem toricPadicOperation_includeAt (x : U.Ef U.J p) :
    toricPadicOperation U p (j(U,p) (includeAt U p x)) =
      j(U,p) (includeAt U p (action U.toAmbient U.J p x)) := by
  apply (toricPadicEquiv U p).injective
  rw [toricPadicEquiv_operation, toricPadicEquiv_of, toricPadicEquiv_of,
    toricOperation_includeAt]

/-- Paper: Proposition I.3.5.2.2, p. 101. Naturality on ordinary p-adic completions. -/
public theorem toricPadicOperation_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : padic(U,p)) :
    toricPadicOperation V p (toricPadicMap U V p g x) =
      toricPadicMap U V p g (toricPadicOperation U p x) := by
  apply (toricPadicEquiv V p).injective
  rw [toricPadicEquiv_operation, toricPadicEquiv_map, toricPadicEquiv_map,
    toricPadicEquiv_operation, toricOperation_map]

/-- Paper: Proposition I.3.5.2.2, p. 101. Semilinearity over the h-completed base. -/
public theorem toricPadicOperation_base (σ : Sh →+* Sh)
    (hσ : σ (algebraMap S Sh Polynomial.X) = (algebraMap S Sh Polynomial.X) ^ p.val)
    (s : Sh) : toricPadicOperation U p (algebraMap Sh _ s) = algebraMap Sh _ (σ s) := by
  apply (toricPadicEquiv U p).injective
  rw [toricPadicEquiv_operation, AlgEquiv.commutes, AlgEquiv.commutes,
    toricOperation_base U p σ hσ]

/-- The ordinary p-adic action sends q to its p-th power. -/
public theorem toricPadicOperation_q :
    let q := algebraMap Sh padic(U,p) (algebraMap S Sh Polynomial.X)
    toricPadicOperation U p q = q ^ p.val := by
  intro q
  rw [toricPadicOperation_base U p _ (toricBase_q p), toricBase_q, map_pow]

/-- The scalar multiplication law on the ordinary p-adic completion. -/
public theorem toricPadicOperation_smul (s : Sh) (x : padic(U,p)) :
    toricPadicOperation U p (s • x) = toricBase p s • toricPadicOperation U p x := by
  rw [Algebra.smul_def, map_mul, toricPadicOperation_base U p _ (toricBase_q p), Algebra.smul_def]

/-- Paper: Proposition I.3.5.2.2, p. 101. The ordinary p-adic action lifts
the p-th power on the quotient modulo p. -/
public theorem toricPadicOperation_lift (x : padic(U,p)) :
    toricPadicOperation U p x - x ^ p.val ∈ Ideal.span {(p.val : padic(U,p))} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (toricOperation_lift U p (toricPadicEquiv U p x))
  refine Ideal.mem_span_singleton.mpr ⟨(toricPadicEquiv U p).symm y, ?_⟩
  apply (toricPadicEquiv U p).injective
  rw [map_sub, toricPadicEquiv_operation, map_pow, map_mul, map_natCast,
    AlgEquiv.apply_symm_apply, hy]

end Action

end Masullo.ADII.Scholze.PrimeAction
