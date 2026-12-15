module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePerfect
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeTorAmplitude

/-!
ADIV v1, Theorem 5.3.1, pp. 30–31, and Complete, Theorem II.3.8.2.1, p. 208.
The ordinary PD diagram of charts and simplices, and the comparison on
each chart with finite scalar extension of the completed source.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
local notation "Pairs" => DiagonalChart f × SimplexCategory
local notation:max "PD" i:arg => DiagonalChart.pdEnvelope (Prod.fst i) (SimplexCategory.len (Prod.snd i))

section Ordinary

variable {C D F : DiagonalChart f} {a b c : SimplexCategory}

/-- The ordinary PD morphism extending renaming by a chart refinement and
a simplex map, before any completion or change of coefficients. -/
@[expose] public def ordinaryPDMap (g : C.Refines D) (θ : a ⟶ b) :
    (C.pdEnvelope a.len).object →+* (D.pdEnvelope b.len).object :=
  (DiagonalChart.pdMap_exists g θ).exists.choose

/-- Each substitution preserves divided powers. -/
public theorem ordinaryPDMap_dp (g : C.Refines D) (θ : a ⟶ b) :
    (C.pdEnvelope a.len).object.dividedPowers.IsDPMorphism
      (D.pdEnvelope b.len).object.dividedPowers (ordinaryPDMap g θ) :=
  (DiagonalChart.pdMap_exists g θ).exists.choose_spec.1

/-- On polynomial variables the map restricts sections and relabels slots. -/
public theorem ordinaryPDMap_X (g : C.Refines D) (θ : a ⟶ b) (i : Fin (a.len + 1) × C.V) :
    ordinaryPDMap g θ ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X i)) =
      (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1,
        ⟨X.presheaf.map (homOfLE g.subset).op i.2.val, g.members _ i.2.property⟩)) :=
  (RingHom.congr_fun (DiagonalChart.pdMap_exists g θ).exists.choose_spec.2
    (MvPolynomial.X i)).trans
      (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_X _ _))

/-- Substitution fixes the ordinary coefficients in A/I. -/
public theorem ordinaryPDMap_scalar (g : C.Refines D) (θ : a ⟶ b) (x : A₀) :
    ordinaryPDMap g θ ((C.pdEnvelope a.len).structureMap.toRingHom x) =
      (D.pdEnvelope b.len).structureMap.toRingHom x := by
  rw [← (C.pdEnvelope a.len).algebraMap_comp, ← (D.pdEnvelope b.len).algebraMap_comp]
  exact (RingHom.congr_fun (DiagonalChart.pdMap_exists g θ).exists.choose_spec.2
    (MvPolynomial.C x)).trans
      (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_C _ _))

/-- The identity refinement acts trivially. -/
public theorem ordinaryPDMap_id (g : C.Refines C) (a : SimplexCategory) :
    ordinaryPDMap g (𝟙 a) = RingHom.id _ := by
  have h := DiagonalChart.pdMap_exists g (𝟙 a)
  refine h.unique h.exists.choose_spec ⟨(DividedPowers.DPMorphism.id _).isDPMorphism, ?_⟩
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact (congrArg (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.rename_C _ r)).symm
  · refine Eq.trans ?_
      (congrArg (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.rename_X _ i)).symm
    refine congrArg (fun j => (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X j)) ?_
    refine Prod.ext rfl (Subtype.ext ?_)
    change i.2.val = X.presheaf.map (𝟙 (Opposite.op C.U)) i.2.val
    rw [CategoryTheory.Functor.map_id]
    rfl

/-- Composing chart and simplex arrows composes the PD maps. -/
public theorem ordinaryPDMap_comp (g : C.Refines D) (k : D.Refines F)
    (θ : a ⟶ b) (τ : b ⟶ c) :
    ordinaryPDMap (g.trans k) (θ ≫ τ) = (ordinaryPDMap k τ).comp (ordinaryPDMap g θ) := by
  have h := DiagonalChart.pdMap_exists (g.trans k) (θ ≫ τ)
  refine h.unique h.exists.choose_spec ⟨(ordinaryPDMap_dp k τ).comp _ (ordinaryPDMap_dp g θ), ?_⟩
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · refine Eq.trans ?_
      (congrArg (F.pdEnvelope c.len).algebraMap.toRingHom (MvPolynomial.rename_C _ r)).symm
    change ordinaryPDMap k τ (ordinaryPDMap g θ
      (((C.pdEnvelope a.len).algebraMap.toRingHom.comp MvPolynomial.C) r)) =
        ((F.pdEnvelope c.len).algebraMap.toRingHom.comp MvPolynomial.C) r
    rw [(C.pdEnvelope a.len).algebraMap_comp, (F.pdEnvelope c.len).algebraMap_comp]
    exact (congrArg (ordinaryPDMap k τ) (ordinaryPDMap_scalar g θ r)).trans
      (ordinaryPDMap_scalar k τ r)
  · refine Eq.trans ?_
      (congrArg (F.pdEnvelope c.len).algebraMap.toRingHom (MvPolynomial.rename_X _ i)).symm
    change ordinaryPDMap k τ (ordinaryPDMap g θ
      ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X i))) = _
    rw [ordinaryPDMap_X, ordinaryPDMap_X]
    refine congrArg (fun j => (F.pdEnvelope c.len).algebraMap.toRingHom (MvPolynomial.X j)) ?_
    refine Prod.ext rfl (Subtype.ext ?_)
    change X.presheaf.map (homOfLE k.subset).op (X.presheaf.map (homOfLE g.subset).op i.2.val) =
      X.presheaf.map (homOfLE (g.trans k).subset).op i.2.val
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp]
    rfl

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The uncompleted diagonal PD envelope over A/I. -/
@[expose] public def ordinaryPDAlgebra (C : DiagonalChart f) (a : ℕ) : CommAlgCat.{u} A₀ :=
  letI : Algebra A₀ (C.pdEnvelope a).object := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  CommAlgCat.of A₀ (C.pdEnvelope a).object

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The ordinary PD algebras on the same pairs
of charts and simplices as the completed source. -/
@[expose] public def ordinaryPDAlgebras (f : X ⟶ Spec (CommRingCat.of A₀)) :
    (DiagonalChart f × SimplexCategory) ⥤ CommAlgCat.{u} A₀ where
  obj i := ordinaryPDAlgebra i.1 i.2.len
  map {i j} g :=
    let k : ordinaryPDAlgebra i.1 i.2.len →ₐ[A₀] ordinaryPDAlgebra j.1 j.2.len :=
      { ordinaryPDMap (leOfHom g.1) g.2 with commutes' := ordinaryPDMap_scalar (leOfHom g.1) g.2 }
    CommAlgCat.ofHom (X := ordinaryPDAlgebra i.1 i.2.len)
      (Y := ordinaryPDAlgebra j.1 j.2.len) k
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (ordinaryPDMap_id (leOfHom (𝟙 i.1)) i.2) x)
  map_comp g k := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (ordinaryPDMap_comp (leOfHom g.1) (leOfHom k.1) g.2 k.2) x)

/-- The underlying A/I-module diagram of the ordinary PD algebras. -/
@[expose] public def ordinaryPDDiagram (f : X ⟶ Spec (CommRingCat.of A₀)) :
    (DiagonalChart f × SimplexCategory) ⥤ ModuleCat.{u} A₀ :=
  ordinaryPDAlgebras f ⋙ forget₂ (CommAlgCat A₀) (AlgCat A₀) ⋙ forget₂ _ (ModuleCat A₀)

/-- On elements the diagram maps are the unique divided power morphisms. -/
public theorem ordinaryPDDiagram_map {i j : Pairs} (g : i ⟶ j) (x : (PD i).object) :
    (ordinaryPDDiagram f).map g x = ordinaryPDMap (leOfHom g.1) g.2 x := rfl

end Ordinary

section Reduction

variable (N : Normalization G) (C : DiagonalChart f) (a : ℕ) [Smooth f]
local notation "E" => C.envelope a N
local notation "D" => ordinaryPDAlgebra C a
local notation "q" => Ideal.Quotient.mk G.I

private theorem reduction_scalar (x : A) :
    C.reduction a N (algebraMap A E x) = algebraMap A₀ D (q x) :=
  (RingHom.congr_fun (C.reduction_exists a N).exists.choose_spec (MvPolynomial.C x)).trans
    ((congrArg (C.pdEnvelope a).algebraMap.toRingHom (MvPolynomial.map_C q x)).trans
      (RingHom.congr_fun (C.pdEnvelope a).algebraMap_comp (q x)))

private theorem reduction_iso_exists :
    ∃ e : (ModuleCat.extendScalars q).obj (ModuleCat.of A E) ≅ ModuleCat.of A₀ D,
      ∀ x : E, e.hom ((1 : A₀) ⊗ₜ[A,q] x) = C.reduction a N x := by
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  let t := Algebra.TensorProduct.quotIdealMapEquivQuotTensor E G.I
  let v : (E ⧸ G.I.map (algebraMap A E)) ≃ₐ[A₀] D :=
    AlgEquiv.ofCommutes e (by
      intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (RingHom.congr_fun he (algebraMap A E x)).trans (reduction_scalar N C a x))
  refine ⟨(t.symm.trans v).toLinearEquiv.toModuleIso, fun x => ?_⟩
  let y := Ideal.Quotient.mk (G.I.map (algebraMap A E)) x
  exact (congrArg v (t.symm_apply_apply y)).trans (RingHom.congr_fun he x)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Ordinary extension to A/I of the uncompleted
Adams envelope is the PD envelope, with its structural A/I-action. -/
public def ordinaryPDReductionIso :
    (ModuleCat.extendScalars q).obj (ModuleCat.of A E) ≅ ModuleCat.of A₀ D :=
  (reduction_iso_exists N C a).choose

/-- The chart isomorphism is induced by ordinary reduction. -/
public theorem ordinaryPDReductionIso_apply (x : E) :
    (ordinaryPDReductionIso N C a).hom ((1 : A₀) ⊗ₜ[A,q] x) = C.reduction a N x :=
  (reduction_iso_exists N C a).choose_spec x

end Reduction

section Discrete

-- The two vertical maps of the naturality square are the comparison
-- on a flat chart and the comparison on its factorial completion.
private theorem ordinary_of_discrete {R T : Type u} [CommRing R] [CommRing T]
    (r : R →+* T) {M L : ModuleCat.{u} R} (g : M ⟶ L) (hM : Module.Flat R M)
    (hg : IsIso ((scalarExtension r).map ((DerivedCategory.singleFunctor _ 0).map g)))
    (hL : IsIso ((totalDerivedExtensionScalars.{u,u,0} r).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj L))) :
    IsIso ((ModuleCat.extendScalars r).map g) := by
  let D := totalDerivedExtensionScalars.{u,u,0} r
  let H := ModuleCat.extendScalars.{u,u,u} r
  let s := CochainComplex.singleFunctor (ModuleCat.{u} R) 0
  let Q := DerivedCategory.Q (C := ModuleCat.{u} T)
  let j := HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0
  have h : IsIso (D.comparison.app (s.obj M)) := D.comparison_isIso_of_kFlat _
    (AlgebraicGeometry.BaseChangeTorAmplitude.single_kFlat_of_flat M hM)
  have hi : IsIso (D.comparison.app (s.obj M) ≫
      Q.map ((H.mapHomologicalComplex (.up ℤ)).map (s.map g))) := by
    erw [← D.comparison.naturality (s.map g)]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg hL
  have hj : IsIso (Q.map ((H.mapHomologicalComplex (.up ℤ)).map (s.map g))) :=
    IsIso.of_isIso_comp_left (D.comparison.app (s.obj M)) _
  have ht : IsIso ((DerivedCategory.singleFunctor (ModuleCat.{u} T) 0).map (H.map g)) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight j Q) g).mp hj
  exact isIso_of_reflects_iso (H.map g) (DerivedCategory.singleFunctor _ 0)

end Discrete

variable (p : Nat.Primes) (N : Normalization G)
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation "ρ" => Ideal.quotientMap IB aB (Ideal.le_comap_map (I := G.I))
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pIdeal S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pIdeal S ^ m)
local notation:max "aRed" m:arg => RingHom.comp (red m) (RingHom.comp π aB)
local notation:max "pdRed" m:arg => RingHom.comp (red m) ρ

section Charts

variable (C : DiagonalChart f) (a : ℕ) [Smooth f]
local notation "E" => C.envelope a N
local notation "Ê" => C.completedEnvelope a N
local notation "D" => ordinaryPDAlgebra C a
local notation "q" => Ideal.Quotient.mk G.I

/-- The canonical class of an ordinary PD element at precision pᵐ. -/
@[expose] public def finitePDClass (m : ℕ) (x : (C.pdEnvelope a).object) :
    (ModuleCat.extendScalars (pdRed m)).obj (ModuleCat.of A₀ D) :=
  let y : D := x
  (1 : R m) ⊗ₜ[A₀,pdRed m] y

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Ordinary extension to S/pᵐ inverts the
actual completion map, by discreteness on both sides. -/
public theorem crystallineSourceMod_chartMap_ordinary_isIso (m : ℕ) :
    IsIso ((ModuleCat.extendScalars (aRed m)).map (crystallineChartMap N C a)) :=
  ordinary_of_discrete _ _ (C.envelope_flat a N)
    (crystallineSourceMod_chartMap_isIso p N C a m)
    (crystallineSourceMod_chart_comparison p N C a m)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At finite precision one may remove the
factorial completion, then reduce the Adams envelope over A/I. -/
public def finitePDChartIso (m : ℕ) :
    (ModuleCat.extendScalars (aRed m)).obj (ModuleCat.of A Ê) ≅
      (ModuleCat.extendScalars (pdRed m)).obj (ModuleCat.of A₀ D) :=
  letI := crystallineSourceMod_chartMap_ordinary_isIso p N C a m
  (asIso ((ModuleCat.extendScalars (aRed m)).map (crystallineChartMap N C a))).symm ≪≫
    (ModuleCat.extendScalarsComp q (pdRed m)).app (ModuleCat.of A E) ≪≫
    (ModuleCat.extendScalars (pdRed m)).mapIso (ordinaryPDReductionIso N C a)

/-- A representative from the Adams envelope is sent to its PD reduction.
This formula specifies the comparison on a generating set. -/
public theorem finitePDChartIso_apply (m : ℕ) (x : E) :
    (finitePDChartIso p N C a m).hom ((1 : R m) ⊗ₜ[A,aRed m] (crystallineChartMap N C a x)) =
      finitePDClass p C a m (C.reduction a N x) := by
  have := crystallineSourceMod_chartMap_ordinary_isIso p N C a m
  let e := asIso ((ModuleCat.extendScalars (aRed m)).map (crystallineChartMap N C a))
  let j := (ModuleCat.extendScalarsComp q (pdRed m)).app (ModuleCat.of A E)
  let k := (ModuleCat.extendScalars (pdRed m)).map (ordinaryPDReductionIso N C a).hom
  change k (j.hom (e.inv (e.hom ((1 : R m) ⊗ₜ[A,aRed m] x)))) = _
  refine (congrArg (fun z => k (j.hom z)) (Iso.hom_inv_id_apply e _)).trans ?_
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul q (pdRed m) (ModuleCat.of A E) x
  refine (congrArg k h).trans ?_
  exact congrArg (fun y : D => (1 : R m) ⊗ₜ[A₀,pdRed m] y) (ordinaryPDReductionIso_apply N C a x)

end Charts

end Masullo.ADIV.PrimeComparison
