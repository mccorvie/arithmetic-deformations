module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Beta
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2951–2954, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5660–5664, 5754–5773).

Naturality of the normalized comparison for the two enlargements at a primitive
divisor. We compare the maps on labelled forms before cancelling the source
isomorphism, so the conclusion applies to arbitrary Bockstein representatives.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "kₘ[" m "]" => (CyclotomicField m ℚ)
local notation "tₘ[" m "]" => (algebraMap S Habiro (cycl m))

namespace BetaSquare

section Quotient

variable {R : Type} [CommRing R] (t : R) {K L : CochainComplex (ModuleCat.{0} R) ℤ}

/-- A map of cochains carries lifts of cycles modulo `t` to lifts of cycles. -/
private def onCycles (u : K ⟶ L) (i : ℤ) :
    decalageCycles t K i →ₗ[R] decalageCycles t L i :=
  (u.f i).hom.restrict fun x hx => by
    obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t K i x).mp hx
    refine (mem_decalageCycles_iff t L i _).mpr ⟨(u.f (i+1)).hom y, ?_⟩
    rw [← map_smul, hy, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, u.comm]

private theorem onRel (u : K ⟶ L) (i : ℤ) :
    bocksteinRel t K i ≤ (bocksteinRel t L i).comap (onCycles t u i) := by
  let B (M : CochainComplex (ModuleCat.{0} R) ℤ) :=
    LinearMap.range (LinearMap.lsmul R (M.X i) t) ⊔ ⨆ j : ℤ, LinearMap.range (M.d j i).hom
  suffices h : B K ≤ (B L).comap (u.f i).hom from fun _ hx => h hx
  refine sup_le ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_left ⟨(u.f i).hom z, (map_smul (u.f i).hom t z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
      ⟨(u.f j).hom z, ConcreteCategory.congr_hom (u.comm j i) z⟩)

private theorem onCycles_d (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (u : K ⟶ L) (i : ℤ) (x : decalageCycles t K i) :
    decalageD t L hL i (onCycles t u i x) = onCycles t u (i+1) (decalageD t K hK i x) := by
  apply Subtype.ext
  apply hL (i+1)
  change t • decalageDiv t L hL i (onCycles t u i x) = t • (u.f (i+1)).hom (decalageDiv t K hK i x)
  rw [smul_decalageDiv, ← map_smul, smul_decalageDiv]
  exact ConcreteCategory.congr_hom (u.comm i (i+1)) x.val

/-- Division of the differential commutes with `u` by regularity in the target. -/
private def onBockstein (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (u : K ⟶ L) :
    bockstein t K hK ⟶ bockstein t L hL where
  f i := ModuleCat.ofHom ((bocksteinRel t K i).mapQ _ (onCycles t u i) (onRel t u i))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [bockstein_d, bockstein_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) q
    exact congrArg (Submodule.Quotient.mk (p := bocksteinRel t L (i+1)))
      (onCycles_d t hK hL u i x)

private theorem onBockstein_tmul {k : Type} [CommRing k] (p : R →+* k)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hL : ∀ i, IsSMulRegular (L.X i) t)
    (u : K ⟶ L) (i : ℤ) (x : decalageCycles t K i) (y : decalageCycles t L i)
    (hy : y.val = u.f i x.val) :
    let G := (ModuleCat.extendScalars p).mapHomologicalComplex (ComplexShape.up ℤ)
    (G.map (onBockstein t hK hL u)).f i
        ((1 : k) ⊗ₜ[R,p] (Submodule.Quotient.mk (p := bocksteinRel t K i) x)) =
      (1 : k) ⊗ₜ[R,p] (Submodule.Quotient.mk (p := bocksteinRel t L i) y) := by
  have h : y = onCycles t u i x := Subtype.ext hy
  subst y
  exact ModuleCat.ExtendScalars.map_tmul p ((onBockstein t hK hL u).f i) 1
    (Submodule.Quotient.mk x)

end Quotient

private theorem extend_inv {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℕ}
    (u : K ⟶ L) (n : ℕ) (x : K.X n) :
    (HomologicalComplex.extendMap u ComplexShape.embeddingUpNat).f n
        ((K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv x) =
      (L.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv (u.f n x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.extendMap_f u ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n), Iso.inv_hom_id_assoc]
  rfl

section Substitution

open ToricPresentation

private theorem map_polynomial {r s : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation r R} {T : ToricPresentation s R'}
    (g : PresentationMap U.toAmbient U.J T.toAmbient T.J)
    (hg : ∀ x ∈ U.J, g.toRingHom x ∈ T.J) (ν : Enlargement) (p : MvPolynomial (Fin r) S) :
    ((enlargedData ν).map g hg).hom ((U.GνSystem ν).of (ofPν U ν p)) =
      (T.GνSystem ν).of (ofPν T ν (g.toRingHom p)) := by
  refine ((U.GνSystem ν).map_of (T.GνSystem ν) (enlargedMap g hg ν) id monotone_id
    (enlargedMap_Gν g hg ν) _).trans (congrArg (T.GνSystem ν).of (Subtype.ext ?_))
  exact (congrArg (ToricPresentation.commonMap g) (U.toCommon.commutes p)).trans
    ((IsLocalization.map_eq (commonDenominators_le_comap g) p).trans
      (T.toCommon.commutes (g.toRingHom p)).symm)

private theorem envelope_scalar {r : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation r R) (ν : Enlargement) (c : S) :
    algebraMap Habiro (U.enlargedEnvelope ν) (algebraMap S Habiro c) =
      (U.GνSystem ν).of (algebraMap S (U.enlarged ν) c) :=
  habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ c

variable (ν : Enlargement) {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)

private theorem map_labelPower (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (n e : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    ((stageMap (enlargedData ν) f V W hw).app ⦋n⦌).hom (labelPower ν A V n e b i) =
      labelPower ν B W n e b (labelMap f V W hw i) := by
  obtain ⟨g, hg, hrename, hφ⟩ := substitution_app (enlargedData ν) (stage A V) (stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) ⦋n⦌
  refine (ConcreteCategory.congr_hom hφ (labelPower ν A V n e b i)).trans
    ((map_polynomial g hg ν (MvPolynomial.X (finProdFinEquiv (b, i)) ^ e)).trans ?_)
  rw [hrename]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.rename_X,
    Equiv.symm_apply_apply]
  rfl

/-- The stage map realizes the nerve arrow, with the same scalar and relabelling
on every block. The target stage only has to contain the images of the labels. -/
private theorem map_stage (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (n : ℕ) :
    let U := (stage A V).blocks n
    let T := (stage B W).blocks n
    ∃ g : (U.GνSystem ν).limit →+* (T.GνSystem ν).limit,
      (∀ c : S, g ((U.GνSystem ν).of (algebraMap S _ c)) =
        (T.GνSystem ν).of (algebraMap S _ c)) ∧
      (∀ e b i, g (labelPower ν A V n e b i) =
        labelPower ν B W n e b (labelMap f V W hw i)) ∧
      ∀ z, (nerveArrow ν f).f n (stageClass ν A V n z) = stageClass ν B W n (g z) := by
  intro U T
  let φ := (stageMap (enlargedData ν) f V W hw).app ⦋n⦌
  refine ⟨φ.hom.toRingHom, ?_, map_labelPower ν f V W hw n, ?_⟩
  · intro c
    exact (congrArg φ.hom (envelope_scalar U ν c).symm).trans
      ((φ.hom.commutes (algebraMap S Habiro c)).trans (envelope_scalar T ν c))
  · intro z
    have h := NatTrans.congr_app (Hab.ι_commonMap (enlargedData ν) f V W hw) ⦋n⦌
    let ψ := ((totalComplex (enlargedData ν) B).extendXIso ComplexShape.embeddingUpNat
      (i := n) (i' := n) rfl).inv
    unfold nerveArrow stageClass
    exact (extend_inv _ n _).trans (congrArg ψ.hom (ConcreteCategory.congr_hom h z))

/-- Regularity at the target identifies the images of all the chosen quotients
of consecutive differences. This gives equality of cochains before reduction. -/
private theorem map_product (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    {m : ℕ} (hm : 1 < m) (n e : ℕ) (j : Fin (n+1) → Fin V.val.card) :
    let j' := labelMap f V W hw ∘ j
    let U := (stage A V).blocks n
    let T := (stage B W).blocks n
    let Y := labelPower ν A V n e
    let Z := labelPower ν B W n e
    ∀ (u : Fin n → (U.GνSystem ν).limit) (v : Fin n → (T.GνSystem ν).limit),
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) →
      (∀ i, (T.GνSystem ν).of (algebraMap S _ (cycl m)) * v i =
        Z i.succ (j' i.succ) - Z i.castSucc (j' i.succ)) →
      (nerveArrow ν f).f n (stageClass ν A V n (Y 0 (j 0) * ∏ i, u i)) =
        stageClass ν B W n (Z 0 (j' 0) * ∏ i, v i) := by
  intro j' U T Y Z u v hu hv
  obtain ⟨g, hg, hY, hstage⟩ := map_stage ν f V W hw n
  have ht : IsLeftRegular ((T.GνSystem ν).of (algebraMap S _ (cycl m))) :=
    enlargedEnvelope_regular T ν hm (isCyclOrQInt_cycl m)
  have huv (i) : g (u i) = v i := by
    have hi := congrArg g (hu i)
    rw [map_mul, hg, g.map_sub, hY, hY] at hi
    exact ht (hi.trans (hv i).symm)
  rw [hstage, map_mul, map_prod, hY]
  exact congrArg (fun w => stageClass ν B W n (Z 0 (j' 0) * w))
    (Finset.prod_congr rfl fun i _ => huv i)

end Substitution

section Forms

variable {A B : SmoothZ}

/-- The elementary pullback rule applied to the labels at a pair of stages. -/
private theorem map_form (k : Type) [CommRing k] (f : A ⟶ B)
    (v : deRhamComplexOver k A ⟶ deRhamComplexOver k B)
    (hv : let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
          ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
                (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i))))
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) :
    (HomologicalComplex.extendMap v ComplexShape.embeddingUpNat).f n (labelForm k A V n j) =
      labelForm k B W n (labelMap f V W hw ∘ j) := by
  let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
  let a := fun i => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
  let b := fun i => (1 : k) ⊗ₜ[ℤ] (W.val.equivFin.symm (labelMap f V W hw (j i))).val
  have hab (i) : g (a i) = b i := by
    have h : (W.val.equivFin.symm (labelMap f V W hw (j i))).val =
        f.hom.hom (V.val.equivFin.symm (j i)).val :=
      congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
    dsimp only [g, a, b]
    rw [Algebra.TensorProduct.map_tmul, h]
    rfl
  unfold labelForm
  refine (extend_inv v n _).trans (congrArg
    ((deRhamComplexOver k B).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv ?_)
  refine (hv n (a 0) (fun i => a i.succ)).trans ?_
  exact congrArg (fun c : Fin (n+1) → k ⊗[ℤ] B.obj =>
    c 0 • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
      (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (c i.succ))) (funext hab)

end Forms

section Naturality

variable (ν : Enlargement) {A B : SmoothZ} {m : ℕ} [NeZero m]

/-- The two maps out of the extended de Rham complex agree on the labelled
forms. The normalization at each end is the one chosen by `beta_normalization`. -/
private theorem square (hm : 1 < m) (f : A ⟶ B)
    (v : deRhamComplexOver kₘ[m] A ⟶ deRhamComplexOver kₘ[m] B)
    (hv : ∀ (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (n : ℕ) (j : Fin (n+1) → Fin V.val.card),
      (HomologicalComplex.extendMap v ComplexShape.embeddingUpNat).f n (labelForm kₘ[m] A V n j) =
        labelForm kₘ[m] B W n (labelMap f V W hw ∘ j)) :
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let u := onBockstein tₘ[m] (nerve_regular ν A hm (isCyclOrQInt_cycl m))
      (nerve_regular ν B hm (isCyclOrQInt_cycl m)) (nerveArrow ν f)
    (beta_normalization ν A hm).choose.hom ≫ G.map u =
      HomologicalComplex.extendMap v ComplexShape.embeddingUpNat ≫
        (beta_normalization ν B hm).choose.hom := by
  intro G u
  refine labelForm_ext kₘ[m] A fun V n j => ?_
  obtain ⟨W, hw⟩ := exists_targetStage f V
  let j' := labelMap f V W hw ∘ j
  let e := PowerDescent.exponent ν m
  have he := PowerDescent.exponent_spec ν m
  obtain ⟨a, x, ha, hx, hA⟩ := (beta_normalization ν A hm).choose_spec.2.2 V n j e he
  obtain ⟨b, y, hb, hy, hB⟩ := (beta_normalization ν B hm).choose_spec.2.2 W n j' e he
  have hxy : y.val = (nerveArrow ν f).f n x.val := by
    rw [hx, hy]
    exact (map_product ν f V W hw hm n e j a b ha hb).symm
  refine (congrArg ((G.map u).f n) hA).trans ?_
  refine (onBockstein_tmul tₘ[m] (zetaHom m) (nerve_regular ν A hm (isCyclOrQInt_cycl m))
    (nerve_regular ν B hm (isCyclOrQInt_cycl m)) (nerveArrow ν f) n x y hxy).trans ?_
  exact hB.symm.trans (congrArg ((beta_normalization ν B hm).choose.hom.f n)
    (hv V W hw n j).symm)

end Naturality

end BetaSquare

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76, lines 3077–3084.
Complete, Theorem I.3.1.3.1, p. 78, lines 5765–5773. For either enlargement and
`m > 1`, transporting pullback on forms through the chosen normalizations sends
each specialized Bockstein class to the class of its image under the nerve map. -/
theorem beta_normalization_natural (ν : Enlargement) {m : ℕ} [NeZero m] (hm : 1 < m)
    {A B : SmoothZ} (f : A ⟶ B)
    (v : deRhamComplexOver kₘ[m] A ⟶ deRhamComplexOver kₘ[m] B)
    (hv : let k := kₘ[m]
          let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
          ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
                (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i))))
    (n : ℕ) (x : decalageCycles tₘ[m] E[ν,A] n) (y : decalageCycles tₘ[m] E[ν,B] n)
    (hy : y.val = (nerveArrow ν f).f n x.val) :
    let θA := (beta_normalization ν A hm).choose
    let θB := (beta_normalization ν B hm).choose
    (θA.inv ≫ HomologicalComplex.extendMap v ComplexShape.embeddingUpNat ≫ θB.hom).f n
        ((1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x)) =
      (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,B] n) y) := by
  intro θA θB
  rw [← BetaSquare.square ν hm f v (BetaSquare.map_form kₘ[m] f v hv), Iso.inv_hom_id_assoc]
  exact BetaSquare.onBockstein_tmul tₘ[m] (zetaHom m)
    (nerve_regular ν A hm (isCyclOrQInt_cycl m)) (nerve_regular ν B hm (isCyclOrQInt_cycl m))
    (nerveArrow ν f) n x y hy

end Masullo.ADII.Hab
