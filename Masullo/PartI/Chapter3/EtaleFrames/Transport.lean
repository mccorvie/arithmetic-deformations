module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common

/-! §I.1.6.4. Transport of the two augmentations of the §I.1.7.1 double complex. -/

noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory ToricPresentation
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
attribute [local instance] ToricPresentation.affineTensorSigns

section
variable {R T Z : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
  [CommRing Z] [Algebra S Z] {e k l : ℕ}
  {U : ToricPresentation e R} {V : ToricPresentation k T} {W : ToricPresentation l Z}

-- Record the presentation map, since agreement just on polynomial generators
-- would not by itself imply agreement on the completed coefficient algebra.
private def Realizes (U : ToricPresentation e R) (V : ToricPresentation k T)
    (v : Fin e → Fin k) (m : U.coeff → V.coeff) : Prop :=
  ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J,
    g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom ∧
    ∀ x, m x = U.localCompletedMap V.toPresentation poly poly g x

private theorem Realizes.unique {v w : Fin e → Fin k} {m n : U.coeff → V.coeff}
    (hm : Realizes U V v m) (hn : Realizes U V w n) (hvw : ∀ i, v i = w i)
    (x : U.coeff) : m x = n x := by
  obtain ⟨f, hf, fm⟩ := hm
  obtain ⟨g, hg, gn⟩ := hn
  have he : f.toRingHom = g.toRingHom := by rw [hf, hg, funext hvw]
  have hfg : f = g := by
    have hp : f.toPreLambdaHom = g.toPreLambdaHom :=
      TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
    cases f
    cases g
    congr
  rw [fm, gn, hfg]

private theorem Realizes.comp {v : Fin e → Fin k} {w : Fin k → Fin l}
    {m : U.coeff → V.coeff} {n : V.coeff → W.coeff}
    (hn : Realizes V W w n) (hm : Realizes U V v m) :
    Realizes U W (w ∘ v) (n ∘ m) := by
  obtain ⟨f, hf, fm⟩ := hm
  obtain ⟨g, hg, gn⟩ := hn
  refine ⟨g.comp f, ?_, fun x => ?_⟩
  · have he : (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom := by
      apply RingHom.ext
      intro x
      change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
      simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply,
        RingHom.comp_apply]
    rw [he, hg, hf]
    exact congrArg AlgHom.toRingHom (MvPolynomial.rename_comp_rename v w)
  · rw [Function.comp_apply, gn, fm]
    apply Subtype.ext
    funext r
    change Ideal.quotientMap _ g.completedMap _
      (Ideal.quotientMap _ f.completedMap _ (x.val r)) =
      Ideal.quotientMap _ (g.comp f).completedMap _ (x.val r)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val r)
    rw [← hy]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (completedMap_comp g f) y).symm

private theorem realizes_rename (U : ToricPresentation e R) (V : ToricPresentation k R)
    (v : Fin e → Fin k) (hv : ∀ i, V.ε (MvPolynomial.X (v i)) = U.ε (MvPolynomial.X i)) :
    Realizes U V v (U.rename V v hv) :=
  ⟨(U.exists_rename V v hv).choose, (U.exists_rename V v hv).choose_spec, fun _ => rfl⟩

private def across (v : Fin e → Fin k) (a : ℕ) (t : Fin ((a+1)*e)) : Fin ((a+1)*k) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)

private theorem realizes_substitution (U : ToricPresentation e R) (V : ToricPresentation k T)
    (f : red(R) →+* red(T)) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : ℕ) :
    Realizes (U.blocks a) (V.blocks a) (across v a)
      (fun x => (substitution U V f v hv).app ⦋a⦌ x) := by
  obtain ⟨g, hg, he⟩ := substitution_spec U V f v hv ⦋a⦌
  exact ⟨g, hg, RingHom.congr_fun he⟩

/-- Paper: Lemma I.1.6.4.2, p. 45. Substitutions compose on the completed
cosimplicial algebras whenever the composite has the indicated label map. -/
public theorem substitution_comp_of_labels (U : ToricPresentation e R)
    (V : ToricPresentation k T) (W : ToricPresentation l Z)
    (f : red(R) →+* red(T)) (g : red(T) →+* red(Z)) (p : red(R) →+* red(Z))
    (v : Fin e → Fin k) (w : Fin k → Fin l) (u : Fin e → Fin l)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i))))
    (hw : ∀ i, g (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (w i))))
    (hu : ∀ i, p (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (u i))))
    (he : ∀ i, w (v i) = u i) :
    substitution U V f v hv ≫ substitution V W g w hw = substitution U W p u hu := by
  apply NatTrans.ext
  funext a
  ext x
  exact ((realizes_substitution V W g w hw a.len).comp
    (realizes_substitution U V f v hv a.len)).unique (realizes_substitution U W p u hu a.len)
    (fun t => by simp only [Function.comp_apply, across, Equiv.symm_apply_apply, he]) x

end

section
variable {R : Type} [CommRing R] [Algebra S R] {e k : ℕ}
    (U : ToricPresentation e R) (V : ToricPresentation k R)

-- Obtain a single-block relabelling from degree zero, even when the labels
-- agree only modulo h. This lets the old and starred labels vary separately.
private theorem exists_relabel (v : Fin e → Fin k)
    (hv : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    ∃ m : U.coeff →ₐ[S] V.coeff, Realizes U V v m := by
  have hi := realizes_rename U (U.blocks 0) (fun i => finProdFinEquiv (0, i))
    (fun i => by simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply])
  have hp := realizes_rename (V.blocks 0) V (fun t => (finProdFinEquiv.symm t).2)
    (fun t => by rw [blocks_eval, blockEval, MvPolynomial.aeval_X])
  have hm := hp.comp ((realizes_substitution U V (RingHom.id _) v hv 0).comp hi)
  obtain ⟨g, hg, -⟩ := hm
  refine ⟨{ U.localCompletedMap V.toPresentation poly poly g with
    commutes' := U.completedMap_over V g }, g, ?_, fun _ => rfl⟩
  simpa only [Function.comp_def, across, Equiv.symm_apply_apply] using hg

private theorem Realizes.partial_eq {v : Fin e → Fin k} {m : U.coeff → V.coeff}
    (hm : Realizes U V v m) (i : Fin e) (j : Fin k) (hij : ∀ t, v t = j ↔ t = i)
    (x : U.coeff) : V.partialOp j (m x) = m (U.partialOp i x) := by
  obtain ⟨g, hg, he⟩ := hm
  rw [he, he]
  refine Presentation.jacksonCcD_natural U.toric V.toric g i j ?_ ?_ x
  · rw [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      (hij i).mpr rfl]
  · intro t ht
    simp only [hg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      MvPolynomial.vars_X, Finset.mem_singleton]
    exact fun h => ht ((hij t).mp h.symm)

-- Extend vanishing in a missing variable from polynomial coefficients via
-- the rational truncations and the factorial residue formula.
section
open scoped TensorProduct
attribute [local instance] jacksonBase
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

private theorem rename_completed_polynomial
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

private theorem Realizes.partial_zero {v : Fin e → Fin k} {m : U.coeff → V.coeff}
    (hm : Realizes U V v m) (j : Fin k) (hj : ∀ i, v i ≠ j) (x : U.coeff) :
    V.partialOp j (m x) = 0 := by
  obtain ⟨α, hα, he⟩ := hm
  rw [he]
  have hcoeff (p : P[e]) : α.completedMap (algebraMap P[e] DU p) =
      algebraMap P[k] DV (MvPolynomial.rename v p) :=
    (rename_completed_polynomial U V α p).trans (congrArg (algebraMap P[k] DV) (RingHom.congr_fun hα p))
  let F : DU →ₐ[S] DV := { α.completedMap with
    commutes' := fun s => by
      change α.completedMap (algebraMap P[e] _ (algebraMap S P[e] s)) = _
      rw [hcoeff, AlgHom.commutes]
      rfl }
  let c := CompletionPair.localPolynomial V.toPresentation poly
  have hd (y : DU) : c.jacksonD V.toric j (α.completedMap y) = 0 :=
    polynomial_dense_linear U V ((c.jacksonD V.toric j).comp F.toLinearMap) (fun b => by
      change c.jacksonD V.toric j (α.completedMap _) = 0
      rw [hcoeff, CompletionPair.jacksonD_coeff, renamed_polynomial_partial v hj, map_zero]) y
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (r+1)))
  have hmap : (U.localCompletedMap V.toPresentation poly poly α x).val (3 * (r+1)) =
      Ideal.Quotient.mk _ (α.completedMap y) := by
    change Ideal.quotientMap _ α.completedMap _ (x.val _) = _
    rw [← hy]
    rfl
  exact (c.exists_jacksonCcD V.toric j).exists.choose_spec _ r _ hmap |>.trans
    (congrArg (Ideal.Quotient.mk _) (hd y) |>.trans (map_zero _))

end
end

section Wedges

variable {e k b : ℕ} {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (s : Fin e ↪o Fin k) (m : M →ₗ[S] N)

private def wedges (b : ℕ) : ((Fin b ↪o Fin e) → M) →ₗ[S] ((Fin b ↪o Fin k) → N) := by
  classical
  exact LinearMap.pi fun J =>
    if hJ : ∃ I : Fin b ↪o Fin e, I.trans s = J then m.comp (LinearMap.proj hJ.choose) else 0

private theorem wedges_in (x : (Fin b ↪o Fin e) → M) (I : Fin b ↪o Fin e) :
    wedges s m b x (I.trans s) = m (x I) := by
  classical
  have hi : ∃ I' : Fin b ↪o Fin e, I'.trans s = I.trans s := ⟨I, rfl⟩
  have he : hi.choose = I := by
    ext j
    exact congrArg Fin.val (s.injective (DFunLike.congr_fun hi.choose_spec j))
  simp only [wedges, LinearMap.pi_apply, dite_eq_left hi, he, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem wedges_out (x : (Fin b ↪o Fin e) → M) (J : Fin b ↪o Fin k)
    (hj : ¬ ∃ I : Fin b ↪o Fin e, I.trans s = J) : wedges s m b x J = 0 := by
  classical
  simp only [wedges, LinearMap.pi_apply, dite_eq_right hj, LinearMap.zero_apply]

private theorem wedges_step (u : Fin e → M →ₗ[S] M) (v : Fin k → N →ₗ[S] N)
    (hm : ∀ i x, v (s i) (m x) = m (u i x)) (hz : ∀ j, (∀ i, s i ≠ j) → ∀ x, v j (m x) = 0)
    (x : (Fin b ↪o Fin e) → M) :
    wedges s m (b+1) (jacksonDifferential u b x) = jacksonDifferential v b (wedges s m b x) := by
  classical
  funext J
  by_cases hj : ∃ I : Fin (b+1) ↪o Fin e, I.trans s = J
  · obtain ⟨I, rfl⟩ := hj
    rw [wedges_in]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = _ • v (s (I j)) (wedges s m b x ((j.succAboveOrderEmb.trans I).trans s))
    rw [wedges_in, hm]
  · rw [wedges_out _ _ _ _ hj]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : ∃ I : Fin b ↪o Fin e, I.trans s = j.succAboveOrderEmb.trans J
    · obtain ⟨I, hi⟩ := hi
      have hmiss : ∀ i, s i ≠ J j := by
        intro i h
        apply hj
        have hex (t) : ∃ r, s r = J t := by
          by_cases ht : t = j
          · exact ⟨i, ht.symm ▸ h⟩
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq ht
          exact ⟨I r, (DFunLike.congr_fun hi r).trans (congrArg J hr)⟩
        choose g hg using hex
        have hmono : StrictMono g := fun a b hab => s.lt_iff_lt.mp
          (by rw [hg, hg]; exact J.strictMono hab)
        exact ⟨OrderEmbedding.ofStrictMono g hmono, DFunLike.ext _ _ hg⟩
      rw [← hi, wedges_in, hz _ hmiss, smul_zero]
    · rw [wedges_out _ _ _ _ hi, map_zero, smul_zero]

private def wedgeMap (u : Fin e → M →ₗ[S] M) (v : Fin k → N →ₗ[S] N)
    (hu : ∀ i j, Function.Commute (u i) (u j)) (hv : ∀ i j, Function.Commute (v i) (v j))
    (hm : ∀ i x, v (s i) (m x) = m (u i x)) (hz : ∀ j, (∀ i, s i ≠ j) → ∀ x, v j (m x) = 0) :
    jacksonComplex u hu ⟶ jacksonComplex v hv :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (wedges s m n)) fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [jacksonComplex, CochainComplex.of_d]
    exact wedges_step s m u v hm hz x

end Wedges

section Normalization

variable {D E : SimplexCategory ⥤ CommAlgCat.{0} S} (f : D ⟶ E)

private theorem natural_apply {a b : SimplexCategory} (g : a ⟶ b) (x : D.obj a) :
    E.map g (f.app a x) = f.app b (D.map g x) :=
  congrArg (fun t : D.obj a ⟶ E.obj b => t x) (f.naturality g).symm

private def onNorm (a : ℕ) : normalizedCoeff D a →ₗ[S] normalizedCoeff E a :=
  ((f.app ⦋a⦌).hom.toLinearMap.comp (normalizedCoeff D a).subtype).codRestrict _ fun x => by
    cases a with
    | zero => exact Submodule.mem_top
    | succ a =>
      apply (mem_normalizedCoeff E a _).mpr
      intro i
      change E.map _ (f.app _ x.val) = 0
      rw [natural_apply, (mem_normalizedCoeff D a _).mp x.property i, map_zero]

private theorem onNorm_step (a : ℕ) (x : normalizedCoeff D a) :
    onNorm f (a+1) (normalizedStep D a x) = normalizedStep E a (onNorm f a x) := by
  apply Subtype.ext
  change (f.app ⦋a+1⦌).hom (cofaceSum D a x.val) = cofaceSum E a (f.app ⦋a⦌ x.val)
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl (fun i _ => congrArg ((-1 : ℤ) ^ i.val • ·)
    (natural_apply f (SimplexCategory.δ i) x.val).symm)

private def onCochains : normalizedCochains D ⟶ normalizedCochains E :=
  CochainComplex.ofHom (fun a => ModuleCat.ofHom (onNorm f a)) fun a => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [normalizedCochains, CochainComplex.of_d]
    exact onNorm_step f a x

end Normalization

section Transport

variable {R : Type} [CommRing R] [Algebra S R] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R}

-- For the framed inclusion both label maps coincide. For repeated labels
-- we will keep the entire starred presentation fixed.
private structure Transport (U : ToricPresentation e R) (V : ToricPresentation k R) where
  v : Fin e → Fin k
  hv : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.X i)) =
    Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))
  s : Fin e ↪o Fin k
  hs : ∀ i, V.ε (MvPolynomial.X (s i)) = U.ε (MvPolynomial.X i)

namespace Transport

variable (t : Transport U V)

private theorem realizes_blockMap (U : ToricPresentation e R) {a b : ℕ}
    (f : Fin (a+1) → Fin (b+1)) :
    Realizes (U.blocks a) (U.blocks b) (blockIndex f) (U.blockMap f) :=
  realizes_rename _ _ _ _

private def oldAt (a : ℕ) : (U.blocks a).coeff →ₐ[S] (V.blocks a).coeff :=
  (exists_relabel (U.blocks a) (V.blocks a) (across t.v a) fun j => by
    simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, across, Equiv.symm_apply_apply, t.hv]).choose

private theorem oldAt_spec (a : ℕ) :
    Realizes (U.blocks a) (V.blocks a) (across t.v a) (t.oldAt a) :=
  (exists_relabel (U.blocks a) (V.blocks a) (across t.v a) fun j => by
    simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, across, Equiv.symm_apply_apply, t.hv]).choose_spec

private def old : U.cech ⟶ V.cech where
  app a := CommAlgCat.ofHom (X := U.cech.obj a) (Y := V.cech.obj a) (t.oldAt a.len)
  naturality {a b} f := by
    ext x
    exact ((t.oldAt_spec b.len).comp (realizes_blockMap U f.toOrderHom)).unique
      ((realizes_blockMap V f.toOrderHom).comp (t.oldAt_spec a.len))
      (fun i => by simp only [Function.comp_apply, across, blockIndex, Equiv.symm_apply_apply]) x

private def mixedIndex (a : ℕ) (i : Fin ((a+2)*e)) : Fin ((a+2)*k) :=
  let ji := finProdFinEquiv.symm i
  finProdFinEquiv (ji.1, if ji.1 = Fin.last (a+1) then t.s ji.2 else t.v ji.2)

private theorem mixed_eval (a : ℕ) (i : Fin ((a+2)*e)) :
    Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) ((U.blocks (a+1)).ε (MvPolynomial.X i)) =
    Ideal.Quotient.mk _ ((V.blocks (a+1)).ε (MvPolynomial.X (t.mixedIndex a i))) := by
  simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, mixedIndex, Equiv.symm_apply_apply]
  split
  · rw [t.hs]
  · exact t.hv _

private def mixedAt (a : ℕ) : (U.blocks (a+1)).coeff →ₐ[S] (V.blocks (a+1)).coeff :=
  (exists_relabel _ _ _ (t.mixed_eval a)).choose

private theorem mixedAt_spec (a : ℕ) :
    Realizes (U.blocks (a+1)) (V.blocks (a+1)) (t.mixedIndex a) (t.mixedAt a) :=
  (exists_relabel _ _ _ (t.mixed_eval a)).choose_spec

private theorem keepStar_last {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (i : Fin (a+2)) :
    keepStar f i = Fin.last (b+1) ↔ i = Fin.last (a+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [keepStar, Fin.lastCases_last]
  · simp only [keepStar, Fin.lastCases_castSucc, Fin.castSucc_ne_last]

private def mixed : U.starred ⟶ V.starred where
  app a := CommAlgCat.ofHom (X := U.starred.obj a) (Y := V.starred.obj a) (t.mixedAt a.len)
  naturality {a b} f := by
    ext x
    exact ((t.mixedAt_spec b.len).comp (realizes_blockMap U (keepStar f.toOrderHom))).unique
      ((realizes_blockMap V (keepStar f.toOrderHom)).comp (t.mixedAt_spec a.len))
      (fun i => by simp only [Function.comp_apply, mixedIndex, blockIndex, Equiv.symm_apply_apply,
        keepStar_last]) x

private theorem mixedIndex_star (a : ℕ) (j : Fin k) (i : Fin ((a+2)*e)) :
    t.mixedIndex a i = finProdFinEquiv (Fin.last (a+1), j) ↔
      (finProdFinEquiv.symm i).1 = Fin.last (a+1) ∧ t.s (finProdFinEquiv.symm i).2 = j := by
  simp only [mixedIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  exact and_congr_right fun h => by rw [ite_eq_left h]

private theorem norm_partial (a : ℕ) (i : Fin e) (x : normalizedCoeff U.starred a) :
    V.normalizedPartial a (t.s i) (onNorm t.mixed a x) =
      onNorm t.mixed a (U.normalizedPartial a i x) := by
  apply Subtype.ext
  erw [(V.exists_normalizedPartial a (t.s i)).exists.choose_spec]
  change _ = t.mixedAt a (U.normalizedPartial a i x).val
  erw [(U.exists_normalizedPartial a i).exists.choose_spec]
  refine Realizes.partial_eq _ _ (t.mixedAt_spec a) _ _ (fun j => ?_) x.val
  rw [t.mixedIndex_star, t.s.injective.eq_iff, ← Equiv.symm_apply_eq, Prod.ext_iff]

private theorem norm_zero (a : ℕ) (j : Fin k) (hj : ∀ i, t.s i ≠ j)
    (x : normalizedCoeff U.starred a) :
    V.normalizedPartial a j (onNorm t.mixed a x) = 0 := by
  let inc : (V.blocks (a+1)).coeff ⟶ V.starred.obj ⦋a⦌ := eqToHom rfl
  have hp := (V.exists_normalizedPartial a j).exists.choose_spec (onNorm t.mixed a x)
  apply Subtype.ext
  refine hp.trans (Eq.trans (congrArg inc.hom ?_) (map_zero inc.hom))
  change V.starPartial a j (t.mixedAt a x.val) = 0
  exact Realizes.partial_zero (U.blocks (a+1)) (V.blocks (a+1)) (t.mixedAt_spec a)
    (finProdFinEquiv (Fin.last (a+1), j)) (fun i h => hj _ ((t.mixedIndex_star a j i).mp h).2) x.val

private def columnMap (a : ℕ) : U.column a ⟶ V.column a :=
  wedgeMap t.s (onNorm t.mixed a) _ _ (U.normalizedPartial_commute a)
    (V.normalizedPartial_commute a) (t.norm_partial a) (t.norm_zero a)

private theorem step_val (U : ToricPresentation e R) (a b : ℕ) (x : (U.column a).X b)
    (I : Fin b ↪o Fin e) :
    (U.columnStep a).f b x I = normalizedStep U.starred a (x I) :=
  (U.exists_columnStep a).exists.choose_spec b x I

private theorem horizontal (a : ℕ) :
    U.columnStep a ≫ t.columnMap (a+1) = t.columnMap a ≫ V.columnStep a := by
  ext b x : 3
  funext J
  change wedges t.s (onNorm t.mixed (a+1)) b ((U.columnStep a).f b x) J =
    (V.columnStep a).f b ((t.columnMap a).f b x) J
  rw [step_val]
  change _ = normalizedStep V.starred a (wedges t.s (onNorm t.mixed a) b x J)
  by_cases hj : ∃ I : Fin b ↪o Fin e, I.trans t.s = J
  · obtain ⟨I, rfl⟩ := hj
    erw [wedges_in, wedges_in, step_val, onNorm_step]
  · erw [wedges_out _ _ _ _ hj, wedges_out _ _ _ _ hj, map_zero]

private def bicomplexMap : U.bicomplex ⟶ V.bicomplex :=
  CochainComplex.ofHom t.columnMap fun a => by
    simp only [bicomplex, ofColumns, CochainComplex.of_d]
    exact t.horizontal a

private def totalMap : U.affineTotal ⟶ V.affineTotal :=
  HomologicalComplex₂.total.map t.bicomplexMap (.up ℕ)

private theorem totalMap_apply (a b n : ℕ) (h : a + b = n) (x : (U.column a).X b) :
    t.totalMap.f n (U.bicomplex.ιTotal (.up ℕ) a b n h x) =
      V.bicomplex.ιTotal (.up ℕ) a b n h (wedges t.s (onNorm t.mixed a) b x) := by
  have he := HomologicalComplex₂.ιTotal_map (K := U.bicomplex) (L := V.bicomplex)
    (φ := t.bicomplexMap) (c₁₂ := .up ℕ) a b n h
  exact congrArg (fun f : (U.bicomplex.X a).X b ⟶ V.affineTotal.X n => f x) he

private def oldInclusion (U : ToricPresentation e R) (a : ℕ) :
    U.cech.obj ⦋a⦌ → U.starred.obj ⦋a⦌ := fun z => U.blockMap Fin.castSucc z

private theorem oldInclusion_spec (U : ToricPresentation e R) (a : ℕ) :
    Realizes (U.blocks a) (U.blocks (a+1)) (blockIndex Fin.castSucc) (oldInclusion U a) :=
  realizes_blockMap U Fin.castSucc

private theorem old_square (a : ℕ) (x : U.cech.obj ⦋a⦌) :
    t.mixed.app ⦋a⦌ (oldInclusion U a x) = oldInclusion V a (t.old.app ⦋a⦌ x) := by
  have h₁ : Realizes (U.blocks a) (V.blocks a) (across t.v a)
      (fun z => t.old.app ⦋a⦌ z) := t.oldAt_spec a
  have h₂ : Realizes (U.blocks (a+1)) (V.blocks (a+1)) (t.mixedIndex a)
      (fun z => t.mixed.app ⦋a⦌ z) := t.mixedAt_spec a
  exact (h₂.comp (oldInclusion_spec U a)).unique ((oldInclusion_spec V a).comp h₁)
    (fun i => by simp only [Function.comp_apply, mixedIndex, across, blockIndex,
      Equiv.symm_apply_apply, Fin.castSucc_ne_last, ite_false]) x

private theorem wedges_empty {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (s : Fin e ↪o Fin k) (m : M →ₗ[S] N) (x : M) (y : N) (h : m x = y) :
    wedges s m 0 (fun _ => x) = fun _ => y := by
  funext J
  let I : Fin 0 ↪o Fin e := OrderEmbedding.ofIsEmpty
  rw [show J = I.trans s from DFunLike.ext _ _ (fun j => Fin.elim0 j), wedges_in, h]

private def includeOld (U : ToricPresentation e R) (a : ℕ) (x : normalizedCoeff U.cech a) :
    normalizedCoeff U.starred a :=
  ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩

private theorem iota_entry (a : ℕ) (x : normalizedCoeff U.cech a) :
    onNorm t.mixed a (includeOld U a x) = includeOld V a (onNorm t.old a x) :=
  Subtype.ext (t.old_square a x.val)

private theorem iota_component (a : ℕ) (x : normalizedCoeff U.cech a) :
    wedges t.s (onNorm t.mixed a) 0 (fun _ => includeOld U a x) =
      fun _ => includeOld V a (onNorm t.old a x) :=
  wedges_empty t.s _ _ _ (t.iota_entry a x)

private theorem iota_square :
    U.iota ≫ t.totalMap = onCochains t.old ≫ V.iota := by
  ext a x : 3
  let y : normalizedCoeff U.cech a := x
  change t.totalMap.f a (U.iota.f a y) = V.iota.f a (onNorm t.old a y)
  rw [U.iota_apply, V.iota_apply]
  refine (t.totalMap_apply a 0 a rfl _).trans ?_
  exact congrArg (fun z : (V.column a).X 0 =>
    V.bicomplex.ιTotal (.up ℕ) a 0 a (Nat.add_zero a) z) (t.iota_component a y)

private def fullMap : U.K ⟶ V.K :=
  let m := U.rename V t.s t.hs
  let hm := realizes_rename U V t.s t.hs
  wedgeMap t.s m.toLinearMap U.partialOp V.partialOp
    ((CompletionPair.localPolynomial U.toPresentation poly).jacksonCcD_commute U.toric)
    ((CompletionPair.localPolynomial V.toPresentation poly).jacksonCcD_commute V.toric)
    (fun i => Realizes.partial_eq U V hm i (t.s i) (fun _ => t.s.injective.eq_iff))
    (Realizes.partial_zero U V hm)

private theorem star_square (x : U.coeff) :
    t.mixedAt 0 (U.includeStar x) = V.includeStar (U.rename V t.s t.hs x) :=
  ((t.mixedAt_spec 0).comp (realizes_rename U (U.blocks 1) _ U.starIndex_eval)).unique
    ((realizes_rename V (V.blocks 1) _ V.starIndex_eval).comp (realizes_rename U V t.s t.hs))
    (fun i => by simp only [Function.comp_apply, mixedIndex, Equiv.symm_apply_apply]; rfl) x

private theorem eta_square :
    U.eta ≫ t.totalMap = t.fullMap ≫ V.eta := by
  ext b x : 3
  change t.totalMap.f b (U.eta.f b x) = V.eta.f b (t.fullMap.f b x)
  erw [eta_apply, eta_apply, totalMap_apply]
  apply congrArg
  funext J
  apply Subtype.ext
  change _ = V.includeStar (wedges t.s (U.rename V t.s t.hs).toLinearMap b x J)
  by_cases hj : ∃ I : Fin b ↪o Fin e, I.trans t.s = J
  · obtain ⟨I, rfl⟩ := hj
    erw [wedges_in, wedges_in]
    exact t.star_square (x I)
  · erw [wedges_out _ _ _ _ hj, wedges_out _ _ _ _ hj, map_zero]
    rfl

private theorem old_spec (a : ℕ) (x : normalizedCoeff U.cech a) :
    ((onCochains t.old).f a x).val =
      (substitution U V (RingHom.id _) t.v t.hv).app ⦋a⦌ x.val :=
  (t.oldAt_spec a).unique (realizes_substitution U V (RingHom.id _) t.v t.hv a)
    (fun _ => rfl) x.val

end Transport
end Transport

section Sections
variable {R : Type} [CommRing R] [Algebra S R] {d k l : ℕ}
    (F : FramedPresentation d k R) (G : FramedPresentation d l R)

-- The image of (h,J) is separated on the completed coefficient ring.
-- Each mixed residue annihilates some power, by the continuity in §I.3.2.3.
private theorem separated_coeff :
    (⨅ n : ℕ, (F.presentation.a.map F.presentation.polynomial) ^ n) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro z hz
  apply Ideal.mem_bot.mpr
  let U := F.presentation
  let c := CompletionPair.localPolynomial U.toPresentation poly
  let X := OrderRing.localB U.toPresentation poly
  let B := U.toAmbient.Bf U.J
  apply c.mixedEquiv.injective
  erw [map_zero]
  apply Subtype.ext
  funext ar
  let q : U.coeff →+* B ⧸ X.mixedIdeal ar :=
    ((Pi.evalRingHom _ ar).comp X.mixedLimit.val.toRingHom).comp c.mixedEquiv.toRingEquiv.toRingHom
  obtain ⟨m, hm⟩ := F.exists_fromAdic.exists.choose_spec.2 ar
  have hker : (U.a.map U.polynomial)^m ≤ RingHom.ker q := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro p hp
    change U.polynomial p ∈ RingHom.ker q
    apply RingHom.mem_ker.mpr
    erw [← F.exists_fromAdic.exists.choose_spec.1 p]
    apply hm
    exact (AdicCompletion.evalₐ_of _ _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  exact RingHom.mem_ker.mp (hker ((Ideal.mem_iInf.mp hz) m))

private theorem section_mod {T : Type} [CommRing T] (m : F.presentation.coeff →+* T)
    (I : Ideal T) (hm : ∀ p ∈ F.presentation.a, m (F.presentation.polynomial p) ∈ I)
    (p : P[d+k]) :
    Ideal.Quotient.mk I (m (F.fromAdic (F.sectionMap (F.presentation.ε p)))) =
      Ideal.Quotient.mk I (m (F.presentation.polynomial p)) := by
  let U := F.presentation
  let A := AdicCompletion U.a P[d+k]
  let f := m.comp F.fromAdic.toRingHom
  have hle : U.a.map (algebraMap P[d+k] A) ≤ I.comap f := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change m (F.fromAdic (algebraMap P[d+k] A b)) ∈ I
    erw [F.exists_fromAdic.exists.choose_spec.1]
    exact hm b hb
  have hx : F.sectionMap (U.ε p) - algebraMap P[d+k] A p ∈
      RingHom.ker (AdicCompletion.evalOneₐ U.a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((F.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map U.a U.a.fg_of_isNoetherianRing] at hx
  erw [← F.exists_fromAdic.exists.choose_spec.1 p, Ideal.Quotient.eq, ← map_sub, ← map_sub]
  exact hle hx

private theorem rename_poly {e k : ℕ} {U : ToricPresentation e R} {V : ToricPresentation k R}
    (v : Fin e → Fin k) (hv : ∀ i, V.ε (MvPolynomial.X (v i)) = U.ε (MvPolynomial.X i))
    (p : P[e]) :
    U.rename V v hv (U.polynomial p) = V.polynomial (MvPolynomial.rename v p) := by
  let g := (U.exists_rename V v hv).choose
  have hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom :=
    (U.exists_rename V v hv).choose_spec
  let X := OrderRing.localD U.toPresentation poly
  let Y := OrderRing.localD V.toPresentation poly
  refine (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation poly poly g) _).trans (congrArg Y.HSystem.of ?_)
  exact (rename_completed_polynomial U V g p).trans
    (congrArg (algebraMap P[k] _) (RingHom.congr_fun hg p))

private theorem section_natural (hg : F.toEtaleFrame = G.toEtaleFrame)
    (s : Fin (d+k) ↪o Fin (d+l))
    (hs : ∀ i, G.presentation.ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i))
    (hc : ∀ i, s (Fin.castAdd k i) = Fin.castAdd l i) :
    (F.presentation.rename G.presentation s hs).comp F.sectionQ = G.sectionQ := by
  let m := F.presentation.rename G.presentation s hs
  let u := m.comp (F.fromAdic.comp F.sectionMap)
  let v := G.fromAdic.comp G.sectionMap
  have hcoord : u.comp F.g = v.comp F.g := by
    apply MvPolynomial.algHom_ext
    intro i
    have hgi : F.g (MvPolynomial.X i) = G.g (MvPolynomial.X i) :=
      congrArg (fun E : EtaleFrame d R => E.g (MvPolynomial.X i)) hg
    change m (F.fromAdic (F.sectionMap (F.g (MvPolynomial.X i)))) =
      G.fromAdic (G.sectionMap (F.g (MvPolynomial.X i)))
    erw [F.exists_section.exists.choose_spec.1, hgi, G.exists_section.exists.choose_spec.1,
      F.exists_fromAdic.exists.choose_spec.1, G.exists_fromAdic.exists.choose_spec.1,
      rename_poly, MvPolynomial.rename_X, hc]
  let I := G.presentation.a.map G.presentation.polynomial
  have hmod (r : R) : Ideal.Quotient.mk I (u r) = Ideal.Quotient.mk I (v r) := by
    obtain ⟨p, rfl⟩ := F.presentation.onto r
    have he : G.presentation.ε.comp (MvPolynomial.rename s) = F.presentation.ε := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, hs]
    have hm (b : P[d+k]) (hb : b ∈ F.presentation.a) : m (F.presentation.polynomial b) ∈ I := by
      erw [rename_poly]
      apply Ideal.mem_map_of_mem
      have h := (F.presentation.exists_rename G.presentation s hs).choose.carries hb
      rw [(F.presentation.exists_rename G.presentation s hs).choose_spec] at h
      exact h
    refine (section_mod F m.toRingHom I hm p).trans ?_
    change Ideal.Quotient.mk I (m (F.presentation.polynomial p)) = _
    erw [rename_poly, ← AlgHom.congr_fun he p]
    exact (section_mod G (RingHom.id _) I (fun b hb => Ideal.mem_map_of_mem _ hb)
      (MvPolynomial.rename s p)).symm
  have huv : u = v := by
    let : Algebra P[d] R := F.g.toRingHom.toAlgebra
    let : Algebra P[d] G.presentation.coeff := (v.comp F.g).toRingHom.toAlgebra
    let : Algebra.Etale P[d] R := F.etale
    let u' : R →ₐ[P[d]] G.presentation.coeff :=
      { u.toRingHom with commutes' := AlgHom.congr_fun hcoord }
    let v' : R →ₐ[P[d]] G.presentation.coeff :=
      { v.toRingHom with commutes' := fun _ => rfl }
    have he := Algebra.FormallyUnramified.ext_of_iInf I (separated_coeff G)
      (g₁ := u') (g₂ := v') hmod
    exact AlgHom.ext fun x => AlgHom.congr_fun he x
  refine G.exists_sectionQ.unique ?_ G.exists_sectionQ.exists.choose_spec
  intro r
  exact (congrArg m (F.exists_sectionQ.exists.choose_spec r)).trans (AlgHom.congr_fun huv r)

private theorem comparison_square (hg : F.toEtaleFrame = G.toEtaleFrame)
    (t : Transport F.presentation G.presentation)
    (hc : ∀ i, t.s (Fin.castAdd k i) = Fin.castAdd l i) :
    F.comparison ≫ t.fullMap = eqToHom (congrArg EtaleFrame.L hg) ≫ G.comparison := by
  have hm := section_natural F G hg t.s t.hs hc
  cases F with
  | mk E U hU =>
    cases G with
    | mk E' V hV =>
      cases hg
      let F : FramedPresentation d k R := ⟨E, U, hU⟩
      let G : FramedPresentation d l R := ⟨E, V, hV⟩
      rw [eqToHom_refl, Category.id_comp]
      refine G.exists_comparison.unique ?_ (fun b x => ⟨G.comparison_coord b x, G.comparison_aux b x⟩)
      intro b x
      let m := U.rename V t.s t.hs
      change (∀ I : Fin b ↪o Fin d, wedges t.s m.toLinearMap b (F.comparison.f b x)
          (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d l))) = G.sectionQ (x I)) ∧
        ∀ J : Fin b ↪o Fin (d+l), (∃ i, d ≤ (J i).val) →
          wedges t.s m.toLinearMap b (F.comparison.f b x) J = 0
      constructor
      · intro I
        have hI : I.trans (Fin.castLEOrderEmb (Nat.le_add_right d l)) =
            (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))).trans t.s :=
          DFunLike.ext _ _ fun i => (hc (I i)).symm
        erw [hI, wedges_in, F.comparison_coord]
        exact AlgHom.congr_fun hm (x I)
      · rintro J ⟨i, hi⟩
        by_cases hj : ∃ I : Fin b ↪o Fin (d+k), I.trans t.s = J
        · obtain ⟨I, rfl⟩ := hj
          have hI : d ≤ (I i).val := by
            by_contra! hlt
            let j : Fin d := ⟨(I i).val, hlt⟩
            have he : I i = Fin.castAdd k j := Fin.ext rfl
            change d ≤ (t.s (I i)).val at hi
            rw [he, hc] at hi
            exact j.isLt.not_ge hi
          erw [wedges_in, F.comparison_aux b _ I ⟨i, hI⟩, map_zero]
        · exact wedges_out _ _ _ _ hj

/-- Paper: Theorem I.3.2.4.1, p. 88. A parameter-preserving inclusion acts on
the full Jackson complex, the total and the normalized Čech complex, making
all three comparison squares commute before any derived inverse is taken. -/
public theorem exists_framed_transport (hg : F.toEtaleFrame = G.toEtaleFrame)
    (s : Fin (d+k) ↪o Fin (d+l))
    (hs : ∀ i, G.presentation.ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i))
    (hc : ∀ i, s (Fin.castAdd k i) = Fin.castAdd l i) :
    ∃ (j : F.presentation.K ⟶ G.presentation.K)
      (m : F.presentation.affineTotal ⟶ G.presentation.affineTotal)
      (n : normalizedCochains F.presentation.cech ⟶ normalizedCochains G.presentation.cech),
      F.comparison ≫ j = eqToHom (congrArg EtaleFrame.L hg) ≫ G.comparison ∧
      F.presentation.eta ≫ m = j ≫ G.presentation.eta ∧
      F.presentation.iota ≫ m = n ≫ G.presentation.iota ∧
      ∀ a (x : normalizedCoeff F.presentation.cech a),
        (n.f a x).val = (substitution F.presentation G.presentation (RingHom.id _) s
          (fun i => congrArg (Ideal.Quotient.mk _) (hs i).symm)).app ⦋a⦌ x.val := by
  let t : Transport F.presentation G.presentation :=
    ⟨s, fun i => congrArg (Ideal.Quotient.mk _) (hs i).symm, s, hs⟩
  exact ⟨t.fullMap, t.totalMap, onCochains t.old, comparison_square F G hg t hc,
    t.eta_square, t.iota_square, t.old_spec⟩

end Sections

section Repetitions

variable {R : Type} [CommRing R] [Algebra S R] {e : ℕ} (U : ToricPresentation e R)

private theorem realizes_id : Realizes U U id id := by
  refine ⟨PresentationMap.id _ _, ?_, fun x => ?_⟩
  · rw [MvPolynomial.rename_id]
    apply RingHom.ext
    intro p
    change TauCeti.PreLambdaHom.id _ p = p
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  · apply Subtype.ext
    funext r
    change x.val r = Ideal.quotientMap _ (PresentationMap.id _ _).completedMap _ (x.val r)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val r)
    rw [← ha]
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (completedMap_id _ _) a).symm

private theorem fullMap_fixed (t : Transport U U) (hs : t.s = OrderEmbedding.id _) :
    t.fullMap = 𝟙 _ := by
  ext b x : 3
  funext J
  let m := U.rename U t.s t.hs
  change wedges t.s m.toLinearMap b x J = x J
  have hJ : J.trans t.s = J := by rw [hs]; rfl
  have hm : m (x J) = x J :=
    (realizes_rename U U t.s t.hs).unique (realizes_id U) (fun i => by rw [hs]; rfl) _
  have hw := wedges_in t.s m.toLinearMap (b := b) x J
  rw [hJ] at hw
  exact hw.trans hm

/-- Paper: Lemma I.1.6.4.2, p. 45. Relabelling the old factors over the
identity of the special fibre, with the starred factor fixed, acts through
a map of totals fixing η. This includes noninjective relabellings. -/
public theorem exists_fixed_star_transport (v : Fin e → Fin e)
    (hv : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (v i)))) :
    ∃ (m : U.affineTotal ⟶ U.affineTotal)
      (n : normalizedCochains U.cech ⟶ normalizedCochains U.cech),
      U.eta ≫ m = U.eta ∧ U.iota ≫ m = n ≫ U.iota ∧
      ∀ a (x : normalizedCoeff U.cech a),
        (n.f a x).val = (substitution U U (RingHom.id _) v hv).app ⦋a⦌ x.val := by
  let t : Transport U U := ⟨v, hv, OrderEmbedding.id _, fun _ => rfl⟩
  refine ⟨t.totalMap, onCochains t.old, ?_, t.iota_square, t.old_spec⟩
  rw [t.eta_square, fullMap_fixed U t rfl, Category.id_comp]

end Repetitions
end Masullo.ADII.Affine
