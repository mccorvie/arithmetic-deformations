module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaOne
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AtOneNormalization
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.FormsBaseChange
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalForms
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveNormalization
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.Descent
import StacksFrontier.Homology.ExtendScalars.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! Complete, Part I, Chapter 3.

ADII, Theorem 10.5.1. At order one the original complex computes décalage.
Its specialization is the scalar extension of the integral nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.FirstPoint

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine AlgebraicTopology
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "k₁" => CyclotomicField 1 ℚ
local notation "B[" g "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars g) (ComplexShape.up ℕ))

/-- The alternating nerve complex before the change of scalars at order one. -/
@[expose] def nerve (ν : Enlargement) : SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  commonFunctor (enlargedData ν) ⋙ (Functor.whiskeringRight _ _ _).obj
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
     forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)) ⋙
    alternatingCofaceMapComplex (ModuleCat.{0} Habiro)

private theorem pasting {C : Type*} [Category* C] {X Y A B U V : C}
    (ρ : X ≅ A) (σ : Y ≅ B) (g : X ⟶ Y) (f : A ⟶ B) (u : U ⟶ V)
    (a : A ⟶ U) (b : B ⟶ V)
    (hρ : f ≫ σ.inv = ρ.inv ≫ g) (ha : a ≫ u = f ≫ b) :
    g ≫ σ.hom ≫ b = (ρ.hom ≫ a) ≫ u := by
  rw [Category.assoc, ha, ← cancel_epi ρ.inv, Iso.inv_hom_id_assoc,
    ← Category.assoc ρ.inv, ← hρ, Category.assoc, Iso.inv_hom_id_assoc]

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The extended scalar change of the ordinary
nerve identifies naturally with the specialization of its décalage at one. -/
theorem specialize (ν : Enlargement) :
    let t := algebraMap S Habiro (qInt 1)
    let G := (ModuleCat.extendScalars (zetaHom 1)).mapHomologicalComplex (ComplexShape.up ℤ)
    let reg := NaturalEta.regular ν 1 (c := qInt 1) (Or.inl rfl)
    let K := nerve ν ⋙ B[zetaHom 1]
    ∃ κ : ∀ A, (K.obj A).extend upN ≅ G.obj (decalage t E[ν,A] (reg A)),
      ∀ {A B : SmoothZ} (f : A ⟶ B),
        ∃ u : decalage t E[ν,A] (reg A) ⟶ decalage t E[ν,B] (reg B),
          (∀ i (x : decalageCycles t E[ν,A] i),
            ((u.f i).hom x : decalageCycles t E[ν,B] i).val = (nerveArrow ν f).f i x.val) ∧
          extendMap (K.map f) upN ≫ (κ B).hom = (κ A).hom ≫ G.map u := by
  intro t G reg K
  have ht : t = 1 := by simp only [t, qInt_one, map_one]
  let e A := NaturalEta.oneIso ht (reg A)
  let ρ A := mapHomologicalComplexExtendIso (ModuleCat.extendScalars (zetaHom 1))
    ((nerve ν).obj A) upN
  refine ⟨fun A => ρ A ≪≫ G.mapIso (e A).symm, ?_⟩
  intro A B f
  let u := NaturalEta.lift t (reg A) (reg B) (nerveArrow ν f)
  refine ⟨u, NaturalEta.lift_val t (reg A) (reg B) (nerveArrow ν f), ?_⟩
  have h : (e A).inv ≫ u = nerveArrow ν f ≫ (e B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← cancel_mono (e B).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact NaturalEta.oneIso_naturality ht (reg A) (reg B) (nerveArrow ν f)
  have hρ : G.map (nerveArrow ν f) ≫ (ρ B).inv = (ρ A).inv ≫ extendMap (K.map f) upN :=
    mapHomologicalComplexExtendIso_inv_naturality _ _ ((nerve ν).map f) upN
  change extendMap (K.map f) upN ≫ (ρ B).hom ≫ G.map (e B).inv =
    ((ρ A).hom ≫ G.map (e A).inv) ≫ G.map u
  have hh := congrArg G.map h
  rw [Functor.map_comp, Functor.map_comp] at hh
  exact pasting (ρ A) (ρ B) (extendMap (K.map f) upN) (G.map (nerveArrow ν f))
    (G.map u) (G.map (e A).inv) (G.map (e B).inv) hρ hh

local notation "c₁" => algebraMap ℤ k₁
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

private theorem zeta_one : zetaHom 1 = (algebraMap ℤ k₁).comp TaylorNerve.aug := by
  apply RingHom.ext
  intro x
  have h : x - (TaylorNerve.aug x : ℤ) ∈ RingHom.ker (zetaHom 1) := by
    rw [zetaHom_one_ker, ← TaylorNerve.aug_quotient.2, RingHom.mem_ker,
      map_sub, map_intCast, Int.cast_id, sub_self]
  rw [RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at h
  exact h.trans (map_intCast (algebraMap ℤ k₁) _).symm

private def coefficientChange : B[zetaHom 1] ≅ B[TaylorNerve.aug] ⋙ B[c₁] := by
  rw [zeta_one]
  exact (Functor.mapHomologicalComplexCompIso
    (ModuleCat.extendScalarsComp TaylorNerve.aug (algebraMap ℤ k₁)).symm (.up ℕ)).symm

private def alternate {R : Type} [CommRing R]
    (F : SmoothZ ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)
    (g : R →+* ℤ) :
    (F ⋙ (Functor.whiskeringRight _ _ _).obj
      (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) ⋙
    alternatingCofaceMapComplex (ModuleCat.{0} R)) ⋙ B[g] ≅
      (F ⋙ TaylorNerve.specializeNerve g) ⋙ alternatingCofaceMapComplex (ModuleCat.{0} ℤ) :=
  Functor.isoWhiskerLeft
    (F ⋙ (Functor.whiskeringRight _ _ _).obj
      (forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)))
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.extendScalars g))

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. On the order-one fibre Taylor reduction
intertwines the two alternating cochain diagrams, naturally in the algebra. -/
def nerveIso (ν : Enlargement) :
    nerve ν ⋙ B[zetaHom 1] ≅
    ((Affine.commonFunctor ⋙ Descent.alternatingModuleCochains) ⋙ B[completedBaseAug]) ⋙ B[c₁] :=
  Functor.isoWhiskerLeft (nerve ν) coefficientChange ≪≫
    Functor.isoWhiskerRight
      (alternate (commonFunctor (enlargedData ν)) TaylorNerve.aug ≪≫
       Functor.isoWhiskerRight (TaylorNerve.nerveIso ν)
         (alternatingCofaceMapComplex (ModuleCat.{0} ℤ)) ≪≫
       (alternate Affine.commonFunctor completedBaseAug).symm) B[c₁]

private theorem map_quasi {C : Type*} [Category* C]
    {F W : C ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : F ⟶ W) (hi : ∀ A, QuasiIso (i.app A)) (A : C) :
    QuasiIso ((Functor.whiskerRight i B[c₁]).app A) := by
  have hflat : (algebraMap ℤ k₁).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits (ModuleCat.extendScalars c₁) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : (ModuleCat.extendScalars c₁).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := hi A
  exact quasiIso_map_of_preservesHomology (i.app A) (ModuleCat.extendScalars c₁)

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. At order one the integral comparison of
Theorem 7.2.2 gives the desired zigzag after extension of scalars. -/
theorem affine (ν : Enlargement) :
    let K := nerve ν ⋙ B[zetaHom 1]
    ∃ (D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k₁) ℕ)
      (ω : ∀ A, D.obj A ≅ deRhamComplexOver k₁ A) (l : K ⟶ W) (r : D ⟶ W),
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k₁ k₁) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∀ n (b : k₁ ⊗[ℤ] A.obj) (x : Fin n → k₁ ⊗[ℤ] A.obj),
          v.f n (b • exteriorPower.ιMulti (k₁ ⊗[ℤ] A.obj) n
            (fun i => KaehlerDifferential.D k₁ (k₁ ⊗[ℤ] A.obj) (x i))) =
            g b • exteriorPower.ιMulti (k₁ ⊗[ℤ] B.obj) n
              (fun i => KaehlerDifferential.D k₁ (k₁ ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) := by
  intro K
  obtain ⟨D, ω, hω⟩ := NaturalForms.exists_D k₁
  let e := NaturalForms.baseChangeNatIso k₁ D ω hω
  obtain ⟨W, i, j, hi, hj⟩ := atOne_reduction_as_diagrams
  refine ⟨D, W ⋙ B[c₁], ω, (nerveIso ν).hom ≫ Functor.whiskerRight i B[c₁],
    e.inv ≫ Functor.whiskerRight j B[c₁], hω, fun A => ?_⟩
  exact ⟨quasiIso_comp (hφ' := map_quasi i hi A) ((nerveIso ν).hom.app A) _,
    quasiIso_comp (hφ' := map_quasi j hj A) (e.inv.app A) _⟩

end Masullo.ADII.Hab.FirstPoint
