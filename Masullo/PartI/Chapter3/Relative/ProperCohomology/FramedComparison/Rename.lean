module

public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations
import Masullo.PartI.Chapter1.DoubleComplex.Augmentations_Imports

/-! Complete I.3.5.5.1. Renaming at finite Taylor stages. Adapt the
polynomial density and substitution calculations of ADII Sec6c to
arbitrary selected subsets of a starred block. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory ToricPresentation
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

section
open scoped TensorProduct
attribute [local instance] jacksonBase
variable {k : ℕ} (V : ToricPresentation k R)
local notation "DU" => completed (U.toAmbient.Bf U.J)
local notation "DV" => completed (V.toAmbient.Bf V.J)

private theorem polynomial_dense_linear (f : DU →ₗ[S] DV)
    (hf : ∀ b : P[e], f (algebraMap P[e] DU b) = 0) (x : DU) : f x = 0 := by
  apply (CompletionPair.localPolynomial V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩).rationalResidues_injective
  funext m
  let L := DU
  let K := DV
  let J := level (parameter L) m
  let I := level (parameter K) m
  have hmem (y : L) (hy : y ∈ J) : f y ∈ I := by
    change y ∈ level (algebraMap S L h) m at hy
    change f y ∈ level (algebraMap S K h) m
    rw [level, Ideal.span_singleton_pow, ← map_pow] at hy ⊢
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Ideal.mem_span_singleton.mpr ⟨f z,
      by rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]⟩
  let fm : trunc L m →ₗ[ℤ] trunc K m :=
    (J.restrictScalars ℤ).mapQ (I.restrictScalars ℤ) f.toAddMonoidHom.toIntLinearMap hmem
  let F := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) fm
  let q := (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := L) (Algebra.ofId _ _) m).toRingHom
  have hsurj := (local_rational_trunc U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ (m.val - 1)).surjective
  rw [Nat.sub_add_cancel m.pos] at hsurj
  have hF (r : ℚ ⊗[ℤ] trunc (CommAlgCat.of P[e] P[e]) m) : F (rationalMap q r) = 0 := by
    induction r using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul t b =>
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (parameter (CommAlgCat.of P[e] P[e])) m) b
      change t ⊗ₜ[ℤ] (reduction K m (f (algebraMap P[e] L b))) = 0
      rw [hf, map_zero, TensorProduct.tmul_zero]
  obtain ⟨r, hr⟩ := hsurj (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (reduction L m x))
  have hz := hF r
  change rationalMap q r = _ at hr
  rw [hr] at hz
  change (1 : ℚ) ⊗ₜ[ℤ] (reduction K m (f x)) = 0 at hz
  change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (reduction K m (f x)) =
    Algebra.TensorProduct.includeRight (reduction K m 0)
  rw [map_zero, map_zero]
  exact hz

private theorem renamed_polynomial_partial {j : Fin k} (g : Fin e → Fin k)
    (hj : ∀ i, g i ≠ j) (b : P[e]) : jacksonPolynomial j (MvPolynomial.rename g b) = 0 := by
  have hs : (jacksonShift j).comp (MvPolynomial.rename g (R := S)) = MvPolynomial.rename g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (hj i)]
  have hd := jacksonPolynomial_difference j (MvPolynomial.rename g b)
  rw [show jacksonShift j (MvPolynomial.rename g b) = MvPolynomial.rename g b from
    DFunLike.congr_fun hs b, sub_self, mul_eq_zero] at hd
  exact hd.resolve_left (mul_ne_zero
    (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ))))
    (MvPolynomial.X_ne_zero _))

private theorem rename_completed_polynomial {k : ℕ} (V : ToricPresentation k R)
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom p) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) p = toCompletion _
      (U.toAmbient.includeFraction U.J l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hl : (⟨g.localized l (algebraMap P[e] (U.toAmbient.Ef U.J l) p),
      g.maps_fraction l (algebraMap P[e] (U.toAmbient.Ef U.J l) p)⟩ : V.toAmbient.Ef V.J l) =
      algebraMap P[k] _ (g.toRingHom p) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms l) (T := V.toAmbient.denoms l) (g.maps_denoms l) p
  rw [hp, g.completedMap_apply, hl, AlgHom.commutes, AlgHom.commutes]

/-- A coordinate absent from the substitution differentiates its image to zero. -/
theorem rename_partial_zero (g : Fin e → Fin k) (j : Fin k) (hj : ∀ i, g i ≠ j)
    (hg : ∀ i, V.ε (MvPolynomial.X (g i)) = U.ε (MvPolynomial.X i)) (x : U.coeff) :
    V.partialOp j (U.rename V g hg x) = 0 := by
  let α := (exists_rename V g hg).choose
  have hα : α.toRingHom = (MvPolynomial.rename g (R := S)).toRingHom := (exists_rename V g hg).choose_spec
  have hcoeff (p : P[e]) : α.completedMap (algebraMap P[e] DU p) =
      algebraMap P[k] DV (MvPolynomial.rename g p) :=
    (rename_completed_polynomial U V α p).trans (congrArg (algebraMap P[k] DV) (RingHom.congr_fun hα p))
  let F : DU →ₐ[S] DV := { α.completedMap with
    commutes' := fun s => by
      change α.completedMap (algebraMap P[e] _ (algebraMap S P[e] s)) = _
      rw [hcoeff, AlgHom.commutes]
      rfl }
  let c := (CompletionPair.localPolynomial V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩)
  have hd (y : DU) : c.jacksonD V.toric j (α.completedMap y) = 0 :=
    polynomial_dense_linear U V ((c.jacksonD V.toric j).comp F.toLinearMap) (fun b => by
      change c.jacksonD V.toric j (α.completedMap _) = 0
      rw [hcoeff, CompletionPair.jacksonD_coeff, renamed_polynomial_partial g hj, map_zero]) y
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (r+1)))
  have hmap : (U.rename V g hg x).val (3 * (r+1)) = Ideal.Quotient.mk _ (α.completedMap y) := by
    change Ideal.quotientMap _ α.completedMap _ (x.val _) = _
    rw [← hy]
    rfl
  exact (c.exists_jacksonCcD V.toric j).exists.choose_spec _ r _ hmap |>.trans
    (congrArg (Ideal.Quotient.mk _) (hd y) |>.trans (map_zero _))

end

section
variable {k l : ℕ} (V : ToricPresentation k R) (W : ToricPresentation l R)
theorem presentationMap_eq {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  have hpre : f.toPreLambdaHom = g.toPreLambdaHom :=
    TauCeti.PreLambdaHom.ext fun x => DFunLike.congr_fun hfg x
  cases f
  cases g
  congr

theorem rename_comp (f : Fin e → Fin k) (g : Fin k → Fin l)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i))
    (hg : ∀ i, W.ε (MvPolynomial.X (g i)) = V.ε (MvPolynomial.X i))
    (x : U.coeff) :
    V.rename W g hg (U.rename V f hf x) =
      U.rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i)) x := by
  let α := (exists_rename V f hf).choose
  let β := (exists_rename W g hg).choose
  let γ := (exists_rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i))).choose
  have hc : γ = β.comp α := by
    apply presentationMap_eq U W
    have hα := (exists_rename V f hf).choose_spec
    have hβ := (exists_rename W g hg).choose_spec
    have hγ := (exists_rename W (g ∘ f) (fun i => (hg (f i)).trans (hf i))).choose_spec
    change α.toRingHom = _ at hα
    change β.toRingHom = _ at hβ
    change γ.toRingHom = _ at hγ
    have he : (β.comp α).toRingHom = β.toRingHom.comp α.toRingHom := by
      apply RingHom.ext
      intro z
      change (β.toPreLambdaHom.comp α.toPreLambdaHom).toRingHom z = _
      simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply,
        RingHom.comp_apply]
    rw [he, hα, hβ, hγ]
    exact congrArg AlgHom.toRingHom (MvPolynomial.rename_comp_rename f g).symm
  have hc' : γ.completedMap = β.completedMap.comp α.completedMap :=
    (congrArg PresentationMap.completedMap hc).trans (completedMap_comp β α)
  let D := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let E := OrderRing.localD V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩
  let F := OrderRing.localD W.toPresentation ⟨l, ⟨AlgEquiv.refl⟩⟩
  let z : D.HLimit := x
  apply Subtype.ext
  funext n
  let zn : completed (U.toAmbient.Bf U.J) ⧸ D.H n := z.val n
  have hαn : D.H n ≤ (E.H n).comap α.completedMap :=
    U.local_map_H V.toPresentation _ _ α n
  have hβn : E.H n ≤ (F.H n).comap β.completedMap :=
    V.local_map_H W.toPresentation _ _ β n
  have hγn : D.H n ≤ (F.H n).comap γ.completedMap :=
    U.local_map_H W.toPresentation _ _ γ n
  change Ideal.quotientMap (F.H n) β.completedMap hβn
    (Ideal.quotientMap (E.H n) α.completedMap hαn zn) =
      Ideal.quotientMap (F.H n) γ.completedMap hγn zn
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective zn
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    hc', RingHom.comp_apply]

end

theorem rename_self (z : U.coeff) : U.rename U id (fun _ => rfl) z = z := by
  let g := (exists_rename U (id : Fin e → _) (fun _ => rfl)).choose
  have hg : g = PresentationMap.id U.toAmbient U.J := by
    apply presentationMap_eq U U
    rw [(exists_rename U id (fun _ => rfl)).choose_spec, MvPolynomial.rename_id]
    apply RingHom.ext
    intro x
    change x = TauCeti.PreLambdaHom.id U.toAmbient.lambda x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  have hc := (congrArg PresentationMap.completedMap hg).trans (completedMap_id _ _)
  apply Subtype.ext
  funext r
  change Ideal.quotientMap _ g.completedMap _ (z.val r) = z.val r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val r)
  rw [← hy]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hc y)

section
variable {k : ℕ} (V : ToricPresentation k R)

/-- The chain rule for a coordinate with a single preimage. -/
theorem rename_one (v : Fin e → Fin k)
    (hv : ∀ i, V.ε (MvPolynomial.X (v i)) = U.ε (MvPolynomial.X i))
    (i : Fin e) (j : Fin k) (h : ∀ t, v t = j ↔ t = i) (x : U.coeff) :
    V.partialOp j (U.rename V v hv x) = U.rename V v hv (U.partialOp i x) := by
  let g := (exists_rename V v hv).choose
  have hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom :=
    (exists_rename V v hv).choose_spec
  refine Presentation.jacksonCcD_natural U.toric V.toric g i j ?_ ?_ x
  · rw [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X, (h i).mpr rfl]
  · intro t ht
    rw [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      MvPolynomial.vars_X, Finset.mem_singleton]
    exact fun h' => ht ((h t).mp h'.symm)

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
