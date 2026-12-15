module

public import Masullo.AppendixA.SmallEtale.OverlapDiagrams
import Masullo.AppendixA.SmallEtale.AugmentedRoofs_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Augmentation on affine étale objects and common comparison roofs. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite Limits CochainComplex
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)

/-- Paper: Complete Proposition A.3.5.3, p. 498. Comparison of the framed complex with
ordinary sections of its sheaf model on the whole affine chart. -/
@[expose] def GlobalComparison (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) :=
  ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex) ≅
    (eval (Scheme.Etale.mk (𝟙 (fibre X)))).obj object.left

/-- Paper: Complete Proposition A.3.5.3, p. 498. Local identifications on the affine basis
with the cochain complexes of the marked formal lifts. -/
@[expose] def AffineComparisons (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)),
    ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj T.complex) ≅
      (eval ((Scheme.AffineEtale.Spec _).obj V)).obj object.left

/-- Paper: Complete Proposition A.3.5.3, p. 498. Restriction of global polynomial coefficients
agrees with the marked affine map on each exterior component. -/
@[expose] def AgreesOnRestrictions (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex)
    (atGlobal : GlobalComparison X object) (affine : AffineComparisons X object) : Prop :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V))
      (v : (Scheme.AffineEtale.Spec _).obj V ⟶ Scheme.Etale.mk (𝟙 (fibre X)))
      (r : ℕ) (J : Fin r ↪o Fin X.dim) (b : X.ring),
    (object.left.X r).obj.map v.op (atGlobal.hom.f r (AdicCompletion.of Ih (X.chart.complex.X r)
      (fun K ↦ if K = J then algebraMap X.ring _ b else 0))) =
      (affine V T).hom.f r (AdicCompletion.of Ih (T.complex.X r) (fun K ↦ if K = J then T.fromRing b else 0))

/-- Paper: Complete Definition A.3.6.7, p. 503. On the affine basis the specified map to
ordinary forms reduces the coefficient and differentiates the residual parameters. -/
@[expose] def ReducesToForms (X : AffineChart) {Ω : OrdinaryForms (fibre X)} (object : Over Ω.complex) (affine : AffineComparisons X object) : Prop :=
  ∀ (V : (fibre X).AffineEtale) (T : FormalLift X ((Scheme.AffineEtale.Spec _).obj V)),
    ∃ e : (T.A ⧸ hIdeal T.A) ≃+* V.left.unop,
      Spec.map (CommRingCat.ofHom e.toRingHom) = T.mark.hom ∧
      ∀ r (J : Fin r ↪o Fin X.dim) (b : T.A),
        let red := fun x ↦ e (Ideal.Quotient.mk (hIdeal T.A) x)
        let a := (affine V T).hom ≫ (eval ((Scheme.AffineEtale.Spec _).obj V)).map object.hom ≫
          (Ω.atAffine V).hom
        a.f r (AdicCompletion.of Ih (T.complex.X r) (fun K ↦ if K = J then b else 0)) =
          red b • exteriorPower.ιMulti V.left.unop r (fun j ↦ KaehlerDifferential.D ℤ V.left.unop
            (red (T.fromRing (X.chart.map (MvPolynomial.X (J j))))))

/-- Paper: Complete Definition A.3.6.7, p. 503. The chart sheaf with its ordinary de Rham
augmentation. On the affine basis the cochain comparison uses the actual étale lift.
Restriction sends b dx_J to its residue times the wedge of the ordinary differentials
of the residual parameters. The marked ring identification comes from the same lift. -/
structure AugmentedChart (X : AffineChart) (Ω : OrdinaryForms (fibre X)) where
  object : Over Ω.complex
  atGlobal : GlobalComparison X object
  affine : AffineComparisons X object
  restricts : AgreesOnRestrictions X object atGlobal affine
  reduces : ReducesToForms X object affine

/-- Paper: Complete Definition A.3.6.7, p. 503. The local augmentation formulas glue on the
small étale site. -/
theorem augmentedChart_nonempty (X : AffineChart) (Ω : OrdinaryForms (fibre X)) :
    Nonempty (AugmentedChart X Ω) := by sorry

/-- Paper: Complete Proposition A.3.5.3, p. 498. The h endomorphism of a sheaf complex acts
by q−1 on every section in every degree. -/
@[expose] def IsHAction {Z : Scheme.{0}} (K : CochainComplex (Sheaf Z.smallEtaleTopology
    (ModuleCat.{0} (AdicCompletion Ih S))) ℤ) (u : K ⟶ K) : Prop :=
  ∀ r (V : Z.Etale) x, ((u.f r).hom.app (op V)) x = algebraMap S (AdicCompletion Ih S) h • x

/-- Paper: Complete Proposition A.3.5.3, p. 498. On the small site the chart object is derived
h-complete, expressed by right orthogonality to complexes on which h is invertible.
The cone of h maps quasi-isomorphically to ordinary forms on this same site, and the
canonical map into that cone gives the de Rham augmentation. -/
theorem sheaf_derived_fibre (X : AffineChart) (Ω : OrdinaryForms (fibre X)) :
    let emb := ComplexShape.embeddingUpNat
    let Q := DerivedCategory.Q (C := Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} (AdicCompletion Ih S)))
    ∃ L : AugmentedChart X Ω,
      let K := L.object.left.extend emb
      (∀ (E : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} (AdicCompletion Ih S))) ℤ)
        (t : E ⟶ E), IsHAction E t → IsIso (Q.map t) → ∀ f : Q.obj E ⟶ Q.obj K, f = 0) ∧
      ∃ (t : K ⟶ K) (p : mappingCone t ⟶ Ω.complex.extend emb),
        IsHAction K t ∧ QuasiIso p ∧ mappingCone.inr t ≫ p = HomologicalComplex.extendMap L.object.hom emb := by sorry

/-- Paper: Complete Proposition A.3.6.9, p. 503. On an affine carrying three frames there is
a common augmented sheaf complex. Its three arrows are quasi-isomorphisms. On global
sections they give precisely the affine frame changes, fixing the orientation of all
three comparisons before cancellation in the augmented localization. -/
theorem overlap_roofs (R : CommAlgCat.{0} S) (d : Fin 3 → ℕ)
    (g : ∀ i, Chart S R (d i)) :
    let X := fun i ↦ (⟨R,d i,g i⟩ : AffineChart)
    let Z := fibre (X 0)
    let global := eval (Scheme.Etale.mk (𝟙 Z))
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} (AdicCompletion Ih S)) ⋙ DerivedCategory.Q
    ∃ (Ω : OrdinaryForms Z) (L : ∀ i, AugmentedChart (X i) Ω) (B : Over Ω.complex)
      (b : ∀ i, (L i).object ⟶ B),
      (∀ i, augmentedEquivalences Ω (b i)) ∧
      (∀ i j, AffineChart.change (g i) (g j) ≫ Q.map (L j).atGlobal.hom ≫ Q.map (global.map (b j).left) =
          Q.map (L i).atGlobal.hom ≫ Q.map (global.map (b i).left)) ∧
      ∃ T : ∀ i j, (localize Ω).obj (L i).object ≅ (localize Ω).obj (L j).object,
        (∀ i j, (T i j).hom ≫ (localize Ω).map (b j) = (localize Ω).map (b i)) ∧
        ∀ i j k, (T i j).hom ≫ (T j k).hom = (T i k).hom := by sorry

section LineWitnessHelpers

private theorem translate_bijective :
    Function.Bijective (MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) S))) := by
  let f := MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) S))
  let g := MvPolynomial.aeval (R := S) (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) S))
  have hfg : f.comp g = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [Fin.isValue, Subsingleton.elim i 0, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      map_sub, map_one, add_sub_cancel_right, AlgHom.coe_id, id_eq, f, g]
  have hgf : g.comp f = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [Fin.isValue, Subsingleton.elim i 0, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
      map_add, map_one, sub_add_cancel, AlgHom.coe_id, id_eq, g, f]
  refine Function.bijective_iff_has_inverse.mpr ⟨g, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg (fun φ : MvPolynomial (Fin 1) S →ₐ[S] _ ↦ φ x) hgf
  · exact congrArg (fun φ : MvPolynomial (Fin 1) S →ₐ[S] _ ↦ φ x) hfg

private def translateChart : Chart S (CommAlgCat.of S (MvPolynomial (Fin 1) S)) 1 where
  tower := inferInstance
  flatBase := inferInstance
  smooth := inferInstanceAs (Algebra.Smooth S (MvPolynomial (Fin 1) S))
  map := MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)
  etale := RingHom.Etale.of_bijective translate_bijective

private theorem hIdeal_line_ne_top : hIdeal (MvPolynomial (Fin 1) S) ≠ ⊤ := by
  let ψ : MvPolynomial (Fin 1) S →+* ℤ :=
    (Polynomial.evalRingHom 1).comp (MvPolynomial.eval (fun _ ↦ 0))
  have hle : hIdeal (MvPolynomial (Fin 1) S) ≤ RingHom.ker ψ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [MvPolynomial.eval_zero', MvPolynomial.algebraMap_eq, h, RingHom.coe_comp,
      Polynomial.coe_evalRingHom, Function.comp_apply, map_sub, MvPolynomial.constantCoeff_C, map_one,
      Polynomial.eval_X, sub_self, ψ]
  intro htop
  rw [htop, top_le_iff] at hle
  exact RingHom.ker_ne_top ψ hle

private theorem ιMulti_zero_ne {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] (f : Fin 0 → M) : exteriorPower.ιMulti R 0 f ≠ 0 := by
  intro hf
  have := congrArg Subtype.val hf
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply] at this
  exact one_ne_zero this

end LineWitnessHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. On the line the sheaf carrying the translated
frame has a nonzero augmentation, and its affine de Rham differential is nonzero. -/
theorem augmented_line_witness :
    let A := MvPolynomial (Fin 1) S
    let R := CommAlgCat.of S A
    ∃ (g : Chart S R 1) (Ω : OrdinaryForms (fibre ⟨R,1,g⟩)) (L : AugmentedChart ⟨R,1,g⟩ Ω),
      g.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧ L.object.hom ≠ 0 ∧ Ω.complex.d 0 1 ≠ 0 :=
  by
  intro A R
  obtain ⟨Ω, hd, -⟩ := ordinary_line_witness
  let X : AffineChart := ⟨R, 1, translateChart⟩
  obtain ⟨L⟩ := augmentedChart_nonempty X Ω
  refine ⟨translateChart, Ω, L, by simp only [translateChart, Fin.isValue, MvPolynomial.aeval_X], ?_, hd⟩
  intro h0
  have : AlgebraicGeometry.Etale (𝟙 (fibre X)) := inferInstance
  let V : (fibre X).AffineEtale :=
    @Scheme.AffineEtale.mk _ (CommRingCat.of (X.ring ⧸ hIdeal X.ring)) (𝟙 (fibre X)) this
  obtain ⟨T⟩ := exists_formalLift X V
  obtain ⟨e, -, he⟩ := L.reduces V T
  have := he 0 ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩ 1
  have hnt : Nontrivial ↑(unop V.left) := Ideal.Quotient.nontrivial_iff.mpr hIdeal_line_ne_top
  have hz : (eval ((Scheme.AffineEtale.Spec (fibre X)).obj V)).map L.object.hom = 0 := by
    ext r : 1
    simp only [eval, Functor.mapHomologicalComplex_obj_X, Functor.flip_obj_obj, ObjectProperty.ι_obj, h0,
      Functor.map_zero, HomologicalComplex.zero_f]
    rfl
  simp only [hz, Limits.zero_comp, Limits.comp_zero, HomologicalComplex.zero_f, map_one, one_smul] at this
  exact ιMulti_zero_ne _ (this.symm.trans rfl)

end Masullo.ADI.EtaleSite
