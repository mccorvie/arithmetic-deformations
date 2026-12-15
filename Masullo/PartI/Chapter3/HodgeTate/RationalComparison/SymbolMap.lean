module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap.Zero
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap.Forms
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

The comparison from de Rham forms to the specialized Bockstein complex.
Its value on every labelled form is the ordered product of divided differences
with the coefficient at the first vertex. No bijectivity is used to define it. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "tₘ[" m "]" => (algebraMap S Habiro (cycl m))
local notation "kₘ[" m "]" => (CyclotomicField m ℚ)

local notation "W[" ν "," A "," hm "]" =>
  (bockstein (algebraMap S Habiro (cycl _)) E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl _)))
local notation "G[" m "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars (zetaHom m)) (ComplexShape.up ℤ))
local notation "H[" ν "," A "," m "," hm "]" => (Functor.obj G[m] W[ν,A,hm] :
  CochainComplex (ModuleCat kₘ[m]) ℤ)

local notation "B[" m "," R "]" => (kₘ[m] ⊗[ℤ] R)

section Comparison

open KaehlerDifferential

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

private theorem symbolMaps (hm : 1 < m) :
    ∃ θ : ∀ n : ℕ, ⋀[B[m,A.obj]]^n Ω[B[m,A.obj]⁄kₘ[m]] →ₗ[kₘ[m]] H[ν,A,m,hm].X n,
      (∀ n (a : B[m,A.obj]) x, θ n (a • x) = symbolAction ν A hm n a (θ n x)) ∧
      (∀ v : Fin 0 → Ω[B[m,A.obj]⁄kₘ[m]],
        θ 0 (exteriorPower.ιMulti B[m,A.obj] 0 v) = symbolUnit ν A hm) ∧
      ∀ (n : ℕ) x, (H[ν,A,m,hm].d n (↑(n+1 : ℕ) : ℤ)).hom (θ n x) =
        θ (n+1) (deRhamDifferential (A := kₘ[m]) n x) := by
  let K := H[ν,A,m,hm]
  refine SymbolMap.exists_form_maps (M := fun n => K.X n)
    (symbolAction ν A hm) (fun n => (K.d n (↑(n+1 : ℕ) : ℤ)).hom)
    (symbolAction_firstOrder ν A hm) ?_ (symbolUnit ν A hm) (symbolUnit_d ν A hm)
  intro n x
  exact ConcreteCategory.congr_hom (K.d_comp_d n (↑(n+1 : ℕ) : ℤ) (↑(n+1+1 : ℕ) : ℤ)) x

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The comparison on
`n`-forms over the actual cyclotomic base change of the smooth algebra. -/
def symbolFormMap (hm : 1 < m) (n : ℕ) :
    ⋀[B[m,A.obj]]^n Ω[B[m,A.obj]⁄kₘ[m]] →ₗ[kₘ[m]] H[ν,A,m,hm].X n :=
  (symbolMaps ν A hm).choose n

/-- The degreewise comparison respects multiplication by arbitrary coefficients. -/
theorem symbolFormMap_smul (hm : 1 < m) (n : ℕ) (a : B[m,A.obj])
    (x : ⋀[B[m,A.obj]]^n Ω[B[m,A.obj]⁄kₘ[m]]) :
    symbolFormMap ν A hm n (a • x) =
      symbolAction ν A hm n a (symbolFormMap ν A hm n x) :=
  (symbolMaps ν A hm).choose_spec.1 n a x

/-- The comparison sends the empty wedge to the unit. -/
theorem symbolFormMap_empty (hm : 1 < m) (v : Fin 0 → Ω[B[m,A.obj]⁄kₘ[m]]) :
    symbolFormMap ν A hm 0 (exteriorPower.ιMulti B[m,A.obj] 0 v) = symbolUnit ν A hm :=
  (symbolMaps ν A hm).choose_spec.2.1 v

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The Bockstein corresponds
to the de Rham differential in all degrees. -/
theorem symbolFormMap_d (hm : 1 < m) (n : ℕ) (x : ⋀[B[m,A.obj]]^n Ω[B[m,A.obj]⁄kₘ[m]]) :
    (H[ν,A,m,hm].d n (↑(n+1 : ℕ) : ℤ)).hom (symbolFormMap ν A hm n x) =
      symbolFormMap ν A hm (n+1) (deRhamDifferential (A := kₘ[m]) n x) :=
  (symbolMaps ν A hm).choose_spec.2.2 n x

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The comparison on functions
is evaluation of the coefficient action at the class of one. -/
def symbolMapZero (hm : 1 < m) : B[m,A.obj] →ₗ[kₘ[m]] H[ν,A,m,hm].X 0 :=
  (LinearMap.applyₗ (R := kₘ[m]) (symbolUnit ν A hm)).comp (symbolAction ν A hm 0).toLinearMap

/-- The image of a product is the action of the first factor on the class
of the second, in degree-zero cohomology. -/
theorem symbolMapZero_mul (hm : 1 < m) (a b : B[m,A.obj]) :
    symbolMapZero ν A hm (a*b) = symbolAction ν A hm 0 a (symbolMapZero ν A hm b) := by
  change symbolAction ν A hm 0 (a*b) (symbolUnit ν A hm) = _
  rw [map_mul]
  rfl

/-- The degree-zero map preserves one. -/
theorem symbolMapZero_one (hm : 1 < m) : symbolMapZero ν A hm 1 = symbolUnit ν A hm := by
  change symbolAction ν A hm 0 1 (symbolUnit ν A hm) = _
  rw [map_one]
  rfl

/-- The degree-zero exterior power comparison on a function. -/
theorem symbolFormMap_zero (hm : 1 < m) (a : B[m,A.obj]) (v : Fin 0 → Ω[B[m,A.obj]⁄kₘ[m]]) :
    symbolFormMap ν A hm 0 (a • exteriorPower.ιMulti B[m,A.obj] 0 v) =
      symbolMapZero ν A hm a := by
  rw [symbolFormMap_smul, symbolFormMap_empty]
  rfl

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The comparison on the
module of Kähler differentials, expressed using the one-fold wedge. -/
def symbolMapOne (hm : 1 < m) : Ω[B[m,A.obj]⁄kₘ[m]] →ₗ[kₘ[m]] H[ν,A,m,hm].X 1 :=
  (symbolFormMap ν A hm 1).comp
    ((exteriorPower.oneEquiv B[m,A.obj] Ω[B[m,A.obj]⁄kₘ[m]]).symm.toLinearMap.restrictScalars kₘ[m])

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The image of `da` is the
positive Bockstein of the image of `a`, for arbitrary functions. -/
theorem symbolMapOne_D (hm : 1 < m) (a : B[m,A.obj]) :
    symbolMapOne ν A hm (D kₘ[m] B[m,A.obj] a) =
      (H[ν,A,m,hm].d 0 1).hom (symbolMapZero ν A hm a) := by
  let v := fun _ : Fin 1 => a
  have h := symbolFormMap_d ν A hm 0 (v 0 • exteriorPower.ιMulti B[m,A.obj] 0
    (fun i => D kₘ[m] B[m,A.obj] (v i.succ)))
  rw [symbolFormMap_zero, deRhamDifferential_smul_ιMulti_D] at h
  refine Eq.trans ?_ h.symm
  apply congrArg (symbolFormMap ν A hm 1)
  exact (LinearEquiv.symm_apply_eq _).mpr
    (exteriorPower.oneEquiv_ιMulti (fun i => D kₘ[m] B[m,A.obj] (v i))).symm

end Comparison

section Extension

variable {k : Type} [CommRing k] (D : CochainComplex (ModuleCat.{0} k) ℕ)
    (K : CochainComplex (ModuleCat.{0} k) ℤ) (θ : ∀ n : ℕ, D.X n →ₗ[k] K.X n)

private def component : ∀ i : ℤ, (D.extend ComplexShape.embeddingUpNat).X i ⟶ K.X i
  | .ofNat n => (D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).hom ≫
      ModuleCat.ofHom (θ n)
  | .negSucc _ => 0

private def extendForms
    (hd : ∀ (n : ℕ) x, (K.d n (↑(n+1 : ℕ) : ℤ)).hom (θ n x) =
      θ (n+1) ((D.d n (n+1)).hom x)) :
    D.extend ComplexShape.embeddingUpNat ⟶ K where
  f := component D K θ
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    cases i with
    | negSucc n =>
      exact (D.isZero_extend_X ComplexShape.embeddingUpNat (Int.negSucc n)
        (fun l hl => by rw [ComplexShape.embeddingUpNat_f] at hl; omega)).eq_of_src _ _
    | ofNat n =>
      have h : ModuleCat.ofHom (θ n) ≫ K.d n (↑(n+1 : ℕ) : ℤ) =
          D.d n (n+1) ≫ ModuleCat.ofHom (θ (n+1)) :=
        ModuleCat.hom_ext (LinearMap.ext (hd n))
      let e := D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl
      let e' := D.extendXIso ComplexShape.embeddingUpNat (i := n+1) (i' := (↑(n+1 : ℕ) : ℤ)) rfl
      change (e.hom ≫ ModuleCat.ofHom (θ n)) ≫ K.d n (↑(n+1 : ℕ) : ℤ) =
        (D.extend ComplexShape.embeddingUpNat).d n (↑(n+1 : ℕ) : ℤ) ≫
          e'.hom ≫ ModuleCat.ofHom (θ (n+1))
      rw [Category.assoc, h, HomologicalComplex.extend_d_eq _
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
          (ComplexShape.embeddingUpNat_f (n+1)), Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc]

private theorem extendForms_apply
    (hd : ∀ (n : ℕ) x, (K.d n (↑(n+1 : ℕ) : ℤ)).hom (θ n x) =
      θ (n+1) ((D.d n (n+1)).hom x)) (n : ℕ) (x : D.X n) :
    (extendForms D K θ hd).f n
        ((D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv x) =
      θ n x := by
  let e := D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc e (ModuleCat.ofHom (θ n))) x

end Extension

section Nerve

open KaehlerDifferential
variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

private theorem symbolFormMap_comm (hm : 1 < m) (n : ℕ) (x : (deRhamComplexOver kₘ[m] A).X n) :
    (H[ν,A,m,hm].d n (↑(n+1 : ℕ) : ℤ)).hom (symbolFormMap ν A hm n x) =
      symbolFormMap ν A hm (n+1) (((deRhamComplexOver kₘ[m] A).d n (n+1)).hom x) := by
  have hd : (deRhamComplexOver kₘ[m] A).d n (n+1) =
      ModuleCat.ofHom (deRhamDifferential (A := kₘ[m]) (B := B[m,A.obj]) n) :=
    deRhamComplex_d n
  rw [hd]
  exact symbolFormMap_d ν A hm n x

/-- Paper: ADII Theorem 10.5.1 (proof), pp. 37–38, and Complete,
Theorem I.3.1.3.1, pp. 76–78. The chain map underlying the comparison
`θ` of `beta_normalization`. -/
def symbolMap (hm : 1 < m) :
    (deRhamComplexOver kₘ[m] A).extend ComplexShape.embeddingUpNat ⟶ H[ν,A,m,hm] :=
  extendForms _ _ (symbolFormMap ν A hm) (symbolFormMap_comm ν A hm)

/-- On the nonnegative terms the comparison is the map on forms. -/
theorem symbolMap_f (hm : 1 < m) (n : ℕ) (x : (deRhamComplexOver kₘ[m] A).X n) :
    (symbolMap ν A hm).f n (((deRhamComplexOver kₘ[m] A).extendXIso
      ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv x) = symbolFormMap ν A hm n x :=
  extendForms_apply (deRhamComplexOver kₘ[m] A) H[ν,A,m,hm]
    (symbolFormMap ν A hm) (symbolFormMap_comm ν A hm) n x

/-- The divided differences alone represent a wedge of exact forms.
At the induction step insert the first coefficient at vertex zero, then
apply the already computed differential of that symbol. -/
private theorem symbolFormMap_pure (hm : 1 < m) (V : generatingSets A.obj)
    (e : ℕ) (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) (n : ℕ) (j : Fin n → Fin V.val.card) :
    let a := fun i => (1 : kₘ[m]) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
    let Y := labelPower ν A V n e
    let U := (stage A V).blocks n
    ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles tₘ[m] E[ν,A] n),
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i) - Y i.castSucc (j i)) ∧
      x.val = stageClass ν A V n (∏ i, u i) ∧
      symbolFormMap ν A hm n (exteriorPower.ιMulti B[m,A.obj] n
        (fun i => D kₘ[m] B[m,A.obj] (a i))) =
        (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x) := by
  induction n with
  | zero =>
    intro a Y U
    obtain ⟨x, hx, hu⟩ := symbolUnit_mk ν A hm V
    refine ⟨Fin.elim0, x, fun i => Fin.elim0 i, ?_, ?_⟩
    · rw [Fin.prod_univ_zero]
      exact hx
    · exact (symbolFormMap_empty ν A hm _).trans hu
  | succ n ih =>
    intro a Y U
    obtain ⟨u, x, hu, hx, hθ⟩ := ih (fun i => j i.succ)
    obtain ⟨y, hy, hcoeff⟩ := symbolAction_mk ν A hm V n (j 0) he _ x hx
    obtain ⟨v, z, hv, hz, _, hd⟩ :=
      beta_normalization_symbols_d ν A hm V n j e he u y hu hy
    refine ⟨v, z, hv, hz, ?_⟩
    rw [← deRhamDifferential_smul_ιMulti_D, ← symbolFormMap_d, symbolFormMap_smul]
    have hθ' : symbolFormMap ν A hm n
        (exteriorPower.ιMulti B[m,A.obj] n (fun i => D kₘ[m] B[m,A.obj] (a i.succ))) =
        (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x) := hθ
    rw [hθ']
    exact (congrArg (H[ν,A,m,hm].d n (↑(n+1 : ℕ) : ℤ)).hom hcoeff).trans hd

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The comparison
evaluates on every labelled form as in the last clause of `beta_normalization`,
including the exponent-one ordinary branch and the positive Bockstein sign. -/
theorem symbolMap_label (hm : 1 < m) (V : generatingSets A.obj) (n : ℕ)
    (j : Fin (n+1) → Fin V.val.card) (e : ℕ)
    (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let Y := labelPower ν A V n e
    let U := (stage A V).blocks n
    ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles tₘ[m] E[ν,A] n),
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
      x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) ∧
      (symbolMap ν A hm).f n (labelForm kₘ[m] A V n j) =
        (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
          (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x) := by
  intro Y U
  obtain ⟨u, x, hu, hx, hθ⟩ := symbolFormMap_pure ν A hm V e he n (fun i => j i.succ)
  obtain ⟨y, hy, hcoeff⟩ := symbolAction_mk ν A hm V n (j 0) he _ x hx
  refine ⟨u, y, hu, hy, ?_⟩
  let a := fun i => (1 : kₘ[m]) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
  let α := exteriorPower.ιMulti B[m,A.obj] n (fun i => D kₘ[m] B[m,A.obj] (a i.succ))
  exact (symbolMap_f ν A hm n (a 0 • α)).trans
    ((symbolFormMap_smul ν A hm n (a 0) α).trans
      ((congrArg (symbolAction ν A hm n (a 0)) hθ).trans hcoeff))

end Nerve

section LowDegrees

open KaehlerDifferential
variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Linearity of the comparison on Kähler differentials over the source algebra. -/
theorem symbolMapOne_smul (hm : 1 < m) (a : B[m,A.obj]) (x : Ω[B[m,A.obj]⁄kₘ[m]]) :
    symbolMapOne ν A hm (a • x) = symbolAction ν A hm 1 a (symbolMapOne ν A hm x) := by
  let e := (exteriorPower.oneEquiv B[m,A.obj] Ω[B[m,A.obj]⁄kₘ[m]]).symm
  exact (congrArg (symbolFormMap ν A hm 1) (map_smul e a x)).trans
    (symbolFormMap_smul ν A hm 1 a (e x))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The Bockstein on the
images of functions is a derivation over the cyclotomic field. -/
theorem symbolMapZero_leibniz (hm : 1 < m) (a b : B[m,A.obj]) :
    let β := (H[ν,A,m,hm].d 0 1).hom
    β (symbolMapZero ν A hm (a*b)) =
      symbolAction ν A hm 1 a (β (symbolMapZero ν A hm b)) +
        symbolAction ν A hm 1 b (β (symbolMapZero ν A hm a)) := by
  intro β
  dsimp only [β]
  rw [← symbolMapOne_D, ← symbolMapOne_D, ← symbolMapOne_D, Derivation.leibniz, map_add,
    symbolMapOne_smul, symbolMapOne_smul]

/-- Scalar multiplication on the Bockstein terms via the coefficient action.
Use locally to view the target in a fixed degree as a module over the source algebra. -/
@[expose, instance_reducible] def symbolModule (hm : 1 < m) (n : ℕ) : Module B[m,A.obj] (H[ν,A,m,hm].X n) :=
  Module.compHom _ (symbolAction ν A hm n).toRingHom

/-- The coefficient action extends scalar multiplication by the cyclotomic field. -/
theorem symbolModule_tower (hm : 1 < m) (n : ℕ) :
    letI := symbolModule ν A hm n
    IsScalarTower kₘ[m] B[m,A.obj] (H[ν,A,m,hm].X n) := by
  let := symbolModule ν A hm n
  refine IsScalarTower.of_algebraMap_smul fun c x => ?_
  change symbolAction ν A hm n (algebraMap kₘ[m] B[m,A.obj] c) x = c • x
  rw [AlgHom.commutes]
  rfl

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The Bockstein derivation
on the source algebra, with values in the specialized degree-one quotient. -/
def symbolDerivation (hm : 1 < m) :
    letI := symbolModule ν A hm 1
    Derivation kₘ[m] B[m,A.obj] (H[ν,A,m,hm].X 1) :=
  letI := symbolModule ν A hm 1
  Derivation.mk' ((H[ν,A,m,hm].d 0 1).hom.comp (symbolMapZero ν A hm))
    (symbolMapZero_leibniz ν A hm)

/-- The derivation is the composite with the actual specialized Bockstein. -/
theorem symbolDerivation_apply (hm : 1 < m) (a : B[m,A.obj]) :
    letI := symbolModule ν A hm 1
    symbolDerivation ν A hm a = (H[ν,A,m,hm].d 0 1).hom (symbolMapZero ν A hm a) := by
  rfl

/-- The map on one-forms is the Kähler lift of the Bockstein derivation. -/
theorem symbolMapOne_lift (hm : 1 < m) (x : Ω[B[m,A.obj]⁄kₘ[m]]) :
    letI := symbolModule ν A hm 1
    letI := symbolModule_tower ν A hm 1
    symbolMapOne ν A hm x = (symbolDerivation ν A hm).liftKaehlerDifferential x := by
  let := symbolModule ν A hm 1
  let := symbolModule_tower ν A hm 1
  let f : Ω[B[m,A.obj]⁄kₘ[m]] →ₗ[B[m,A.obj]] H[ν,A,m,hm].X 1 :=
    { toFun := symbolMapOne ν A hm
      map_add' := map_add _
      map_smul' := symbolMapOne_smul ν A hm }
  suffices h : f = (symbolDerivation ν A hm).liftKaehlerDifferential from DFunLike.congr_fun h x
  apply Derivation.liftKaehlerDifferential_unique (R := kₘ[m])
  rw [Derivation.liftKaehlerDifferential_comp]
  exact Derivation.ext (symbolMapOne_D ν A hm)

/-- Paper: Complete Theorem I.3.1.3.1 and Example I.3.1.3.2, pp. 76, 78. Explicit
simultaneous representatives of a function and its Kähler differential.
The same identities hold for every choice of stage containing that label. -/
theorem symbolMap_label_pair (hm : 1 < m) (V : generatingSets A.obj)
    (i : Fin V.val.card) (e : ℕ)
    (he : (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) :
    let a := (1 : kₘ[m]) ⊗ₜ[ℤ] (V.val.equivFin.symm i).val
    let U := (stage A V).blocks 1
    ∃ (x : decalageCycles tₘ[m] E[ν,A] 0) (u : (U.GνSystem ν).limit)
        (y : decalageCycles tₘ[m] E[ν,A] 1),
      x.val = stageClass ν A V 0 (labelPower ν A V 0 e 0 i) ∧
      (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u =
        labelPower ν A V 1 e 1 i - labelPower ν A V 1 e 0 i ∧
      y.val = stageClass ν A V 1 u ∧
      symbolMapZero ν A hm a = (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] 0) x) ∧
      symbolMapOne ν A hm (D kₘ[m] B[m,A.obj] a) = (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
        (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] 1) y) := by
  intro a U
  obtain ⟨x, u, y, hx, hu, hy, _, _, hd⟩ := bockstein_labelPower ν A hm V i e he
  obtain ⟨z, hz, h1⟩ := symbolUnit_mk ν A hm V
  obtain ⟨x', hx', hc⟩ := symbolAction_mk ν A hm V 0 i he _ z hz
  rw [mul_one] at hx'
  have hxx : x' = x := Subtype.ext (hx'.trans hx.symm)
  subst x'
  have h0 := (congrArg (symbolAction ν A hm 0 a) h1).trans hc
  refine ⟨x, u, y, hx, hu, hy, h0, ?_⟩
  rw [symbolMapOne_D]
  refine (congrArg (H[ν,A,m,hm].d 0 1).hom h0).trans ?_
  let η := (ModuleCat.extendRestrictScalarsAdj (zetaHom m)).unit.app (W[ν,A,hm].X 1)
  refine congrArg η.hom ?_
  exact (bockstein_d_mk tₘ[m] E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl m)) 0 x).trans hd

end LowDegrees

section Extensionality

open KaehlerDifferential

variable {k R : Type} [CommRing k] [CommRing R]

private theorem span_D_labels :
    Submodule.span (k ⊗[ℤ] R) (Set.range (fun a : R =>
      D k (k ⊗[ℤ] R) ((1 : k) ⊗ₜ[ℤ] a))) = ⊤ := by
  rw [← span_range_derivation k (k ⊗[ℤ] R)]
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.mpr fun a => ⟨_, rfl⟩)
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun z => ?_)
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[ℤ] a = c • ((1 : k) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, Derivation.map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem tensor_form_ext {M : Type} [AddCommGroup M] [Module k M] (n : ℕ)
    (f g : ⋀[(k ⊗[ℤ] R)]^n Ω[(k ⊗[ℤ] R)⁄k] →ₗ[k] M)
    (h : ∀ b : Fin (n+1) → R,
      let a := fun i => (1 : k) ⊗ₜ[ℤ] b i
      let ω := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] R) n (fun i => D k (k ⊗[ℤ] R) (a i.succ))
      f ω = g ω) : f = g := by
  apply LinearMap.ext
  intro x
  suffices hh : ∀ a : (k ⊗[ℤ] R), f (a • x) = g (a • x) by
    simpa only [one_smul] using hh 1
  have mem : x ∈ Submodule.span (k ⊗[ℤ] R) (exteriorPower.ιMulti (k ⊗[ℤ] R) n ''
      {v : Fin n → Ω[(k ⊗[ℤ] R)⁄k] | Set.range v ⊆
        Set.range (fun a : R => D k (k ⊗[ℤ] R) ((1 : k) ⊗ₜ[ℤ] a))}) := by
    rw [exteriorPower.ιMulti_span_of_span _ n _ span_D_labels]
    trivial
  induction mem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    choose b hb using fun i => hv (Set.mem_range_self i)
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have h1 : f (((1 : k) ⊗ₜ[ℤ] a) • exteriorPower.ιMulti (k ⊗[ℤ] R) n v) =
          g (((1 : k) ⊗ₜ[ℤ] a) • exteriorPower.ιMulti (k ⊗[ℤ] R) n v) := by
        simpa only [Fin.cons_zero, Fin.cons_succ, hb] using h (Fin.cons a b)
      have he : c ⊗ₜ[ℤ] a = c • ((1 : k) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, smul_assoc, map_smul f c, map_smul g c, h1]
    | add _ _ hx hy => rw [add_smul, map_add, map_add, hx, hy]
  | zero => intro a; rw [smul_zero, map_zero, map_zero]
  | add _ _ _ _ hx hy => intro a; rw [smul_add, map_add, map_add, hx, hy]
  | smul b _ _ hx => intro a; rw [← mul_smul, hx]

private theorem realize_labels (A : SmoothZ) (n : ℕ) (b : Fin (n+1) → A.obj) :
    ∃ (V : generatingSets A.obj) (j : Fin (n+1) → Fin V.val.card),
      ∀ i, (V.val.equivFin.symm (j i)).val = b i := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let W : generatingSets A.obj := ⟨V.val ∪ Finset.univ.image b,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  have hw (i) : b i ∈ W.val :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨W, fun i => W.val.equivFin ⟨b i, hw i⟩,
    fun _ => congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩

/-- Labelled forms jointly determine a chain map out of the extended de Rham
complex. A common finite stage suffices for each tuple of algebra elements. -/
theorem labelForm_ext (k : Type) [CommRing k] (A : SmoothZ)
    {K : CochainComplex (ModuleCat.{0} k) ℤ}
    {f g : (deRhamComplexOver k A).extend ComplexShape.embeddingUpNat ⟶ K}
    (h : ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card),
      f.f n (labelForm k A V n j) = g.f n (labelForm k A V n j)) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    exact ((deRhamComplexOver k A).isZero_extend_X ComplexShape.embeddingUpNat (Int.negSucc n)
      (fun l hl => by rw [ComplexShape.embeddingUpNat_f] at hl; omega)).eq_of_src _ _
  | ofNat n =>
    let e := (deRhamComplexOver k A).extendXIso ComplexShape.embeddingUpNat
      (i := n) (i' := n) rfl
    apply (cancel_epi e.inv).mp
    apply ModuleCat.hom_ext
    refine tensor_form_ext (k := k) (R := A.obj) n (e.inv ≫ f.f n).hom (e.inv ≫ g.f n).hom ?_
    intro b
    obtain ⟨V, j, hj⟩ := realize_labels A n b
    have he : b = fun i => (V.val.equivFin.symm (j i)).val := (funext hj).symm
    rw [he]
    exact h V n j

end Extensionality

section Isomorphism

private theorem extend_subsingleton {R k : Type} [CommRing R] [CommRing k]
    (f : R →+* k) (M : ModuleCat.{0} R) [Subsingleton M] :
    Subsingleton ((ModuleCat.extendScalars f).obj M) :=
  inferInstanceAs (Subsingleton (TensorProduct R
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k)) M))

private theorem negative_term {R k : Type} [CommRing R] [CommRing k] (f : R →+* k)
    (t : R) (K : CochainComplex (ModuleCat.{0} R) ℕ)
    (reg : ∀ i, IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) t)
    (n : ℕ) :
    let W := bockstein t (K.extend ComplexShape.embeddingUpNat) reg
    Subsingleton (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      W |>.X (Int.negSucc n)) := by
  intro W
  let E := K.extend ComplexShape.embeddingUpNat
  have hz : Subsingleton (E.X (Int.negSucc n)) :=
    ModuleCat.subsingleton_of_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat
      (Int.negSucc n) (fun l hl => by rw [ComplexShape.embeddingUpNat_f] at hl; omega))
  have : Subsingleton (W.X (Int.negSucc n)) :=
    (Submodule.Quotient.mk_surjective (bocksteinRel t E (Int.negSucc n))).subsingleton
  exact extend_subsingleton f (W.X (Int.negSucc n))

variable (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]

/-- Negative degrees are automatically isomorphisms. In the nonnegative
degrees the outstanding condition is bijectivity on the exterior powers. -/
theorem symbolMap_isIso_iff (hm : 1 < m) :
    IsIso (symbolMap ν A hm) ↔ ∀ n : ℕ, Function.Bijective (symbolFormMap ν A hm n) := by
  let D := deRhamComplexOver kₘ[m] A
  have iff_n (n : ℕ) : IsIso ((symbolMap ν A hm).f n) ↔
      Function.Bijective (symbolFormMap ν A hm n) := by
    let e := D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl
    rw [← isIso_comp_left_iff e.inv, ConcreteCategory.isIso_iff_bijective]
    have he : (e.inv ≫ (symbolMap ν A hm).f n).hom = symbolFormMap ν A hm n :=
      LinearMap.ext (symbolMap_f ν A hm n)
    exact iff_of_eq (congrArg (fun f : D.X n →ₗ[kₘ[m]] H[ν,A,m,hm].X n =>
      Function.Bijective f) he)
  constructor
  · intro h n
    exact (iff_n n).mp inferInstance
  · intro h
    have all : ∀ i, IsIso ((symbolMap ν A hm).f i) := by
      intro i
      cases i with
      | ofNat n => exact (iff_n n).mpr (h n)
      | negSucc n =>
        have hD := ModuleCat.subsingleton_of_isZero (D.isZero_extend_X ComplexShape.embeddingUpNat
          (Int.negSucc n) (fun l hl => by rw [ComplexShape.embeddingUpNat_f] at hl; omega))
        have hK : Subsingleton (H[ν,A,m,hm].X (Int.negSucc n)) :=
          negative_term (zetaHom m) tₘ[m] (totalComplex (enlargedData ν) A)
            (nerve_regular ν A hm (isCyclOrQInt_cycl m)) n
        exact (ConcreteCategory.isIso_iff_bijective _).mpr (Function.bijective_of_subsingleton' _)
    exact HomologicalComplex.Hom.isIso_of_components _

end Isomorphism

section Normalization

private theorem exponent_exists (ν : Enlargement) (m : ℕ) :
    ∃ e, (e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨
      (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord) := by
  by_cases h : IsPrimePow m ∨ ν = .ad
  · exact ⟨m, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, fun hp => h (.inl hp), by
      cases ν with
      | ord => rfl
      | ad => exact (h (.inr rfl)).elim⟩⟩

private theorem symbolMapZeroAlg_tmul (ν : Enlargement) (A : SmoothZ) {m : ℕ}
    [NeZero m] (hm : 1 < m) (a : A.obj) :
    symbolH0Equiv ν A hm (symbolMapZero ν A hm ((1 : kₘ[m]) ⊗ₜ[ℤ] a)) =
      symbolMapZeroAlg ν A hm ((1 : kₘ[m]) ⊗ₜ[ℤ] a) := by
  obtain ⟨V, j, hj⟩ := realize_labels A 0 (fun _ => a)
  obtain ⟨e, he⟩ := exponent_exists ν m
  obtain ⟨x, _, _, hx, _, _, h0, _⟩ := symbolMap_label_pair ν A hm V (j 0) e he
  rw [← hj 0]
  refine (congrArg (symbolH0Equiv ν A hm) h0).trans
    ((symbolH0Equiv_mk ν A hm 1 x).trans (Eq.trans ?_ (symbolMapZeroAlg_label ν A hm _).symm))
  refine congrArg (fun y : symbolFunctions ν A m => (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m] y) ?_
  apply Subtype.ext
  refine (symbolFunctionsEquiv_mk ν A hm x).trans
    (Eq.trans ?_ (symbolFunctionsHom_apply ν A hm _).symm)
  rw [symbolLift_label ν A he]
  exact congrArg (Ideal.Quotient.mk _) ((LinearEquiv.symm_apply_eq _).mpr hx)

/-- The map to the specialized Bockstein quotient is the underlying linear
map of the comparison of algebras under the explicit degree-zero identification. -/
theorem symbolMapZeroAlg_eq (ν : Enlargement) (A : SmoothZ) {m : ℕ}
    [NeZero m] (hm : 1 < m) (a : B[m,A.obj]) :
    symbolH0Equiv ν A hm (symbolMapZero ν A hm a) = symbolMapZeroAlg ν A hm a := by
  induction a using TensorProduct.inductionOn with
  | tmul c b =>
    have he : c ⊗ₜ[ℤ] b = c • ((1 : kₘ[m]) ⊗ₜ[ℤ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, symbolMapZeroAlg_tmul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Products of degree-zero images are products of functions in the equalizer,
for all coefficients and for both choices of the enlargement. -/
theorem symbolMapZero_product (ν : Enlargement) (A : SmoothZ) {m : ℕ}
    [NeZero m] (hm : 1 < m) (a b : B[m,A.obj]) :
    symbolH0Equiv ν A hm (symbolMapZero ν A hm (a*b)) =
      symbolH0Equiv ν A hm (symbolMapZero ν A hm a) *
        symbolH0Equiv ν A hm (symbolMapZero ν A hm b) := by
  rw [symbolMapZeroAlg_eq, symbolMapZeroAlg_eq, symbolMapZeroAlg_eq, map_mul]

/-- The printed normalization determines the comparison uniquely, even among
chain maps without an inverse. Regularity first determines each divided
difference, then the labelled forms determine the map. -/
theorem symbolMap_unique (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m] (hm : 1 < m)
    (θ : (deRhamComplexOver kₘ[m] A).extend ComplexShape.embeddingUpNat ⟶ H[ν,A,m,hm])
    (h : ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ),
      ((e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) →
      let Y := labelPower ν A V n e
      let U := (stage A V).blocks n
      ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles tₘ[m] E[ν,A] n),
        (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
          Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
        x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) ∧
        θ.f n (labelForm kₘ[m] A V n j) =
          (1 : kₘ[m]) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel tₘ[m] E[ν,A] n) x)) :
    θ = symbolMap ν A hm := by
  obtain ⟨e, he⟩ := exponent_exists ν m
  refine labelForm_ext kₘ[m] A fun V n j => ?_
  obtain ⟨u, x, hu, hx, hθ⟩ := h V n j e he
  obtain ⟨v, y, hv, hy, hφ⟩ := symbolMap_label ν A hm V n j e he
  let U := (stage A V).blocks n
  have ht : IsLeftRegular ((U.GνSystem ν).of (algebraMap S _ (cycl m))) :=
    enlargedEnvelope_regular U ν hm (isCyclOrQInt_cycl m)
  have huv : u = v := funext fun i => ht ((hu i).trans (hv i).symm)
  subst v
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  exact hθ.trans hφ.symm

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Theorem 10.5.1, pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). The exact statement of `beta_normalization` is equivalent to
degreewise bijectivity of the constructed comparison on nonnegative terms.
The raw fibre and representative identifications are supplied independently. -/
theorem beta_normalization_iff_symbolFormMap_bijective (ν : Enlargement) (A : SmoothZ)
    {m : ℕ} [NeZero m] (hm : 1 < m) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let D := deRhamComplexOver k A
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl m))
    let R := G.obj E[ν,A]
    (∃ θ : D.extend ComplexShape.embeddingUpNat ≅ G.obj W,
      (∀ C, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
        Nonempty (DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C)) ∧
      (∀ i, ∃ ρ : (G.obj W).X i ≅ R.homology i,
        ∀ x : decalageCycles t E[ν,A] i, ∃ z : R.cycles i,
          R.iCycles i z = (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
          ρ.hom ((1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] i) x)) =
            R.homologyπ i z) ∧
      ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ),
        ((e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) →
        let a := fun i => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
        let α : D.X n := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
          (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (a i.succ))
        let Y := labelPower ν A V n e
        let U := (stage A V).blocks n
        ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
          (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
            Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
          x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) ∧
          θ.hom.f n ((D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv α) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x)) ↔
      ∀ n : ℕ, Function.Bijective (symbolFormMap ν A hm n) := by
  intro k t D G W R
  rw [← symbolMap_isIso_iff]
  constructor
  · rintro ⟨θ, _, _, hθ⟩
    rw [← symbolMap_unique ν A hm θ.hom hθ]
    infer_instance
  · intro hi
    exact ⟨asIso (symbolMap ν A hm), beta_normalization_raw ν A hm,
      beta_normalization_rho ν A hm, symbolMap_label ν A hm⟩

end Normalization

end Masullo.ADII.Hab
