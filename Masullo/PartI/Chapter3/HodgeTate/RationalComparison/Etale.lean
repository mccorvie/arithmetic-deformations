module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Derived
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.Adjunction

/-! Complete, Part I, Chapter 3.

ADII, Theorem 10.5.1. Descent of the natural comparison on smooth algebras
to étale hypercohomology, using the affine étale basis of Theorem 7.3.1. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine HomologicalComplex
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
attribute [local instance] HasDerivedCategory.standard

section

/-- The affine resolution becomes a resolution on the full site after
sheafification and transport across the equivalence of sites. -/
private theorem resolution_on_site {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful]
    (a₀ : L ⊣ R) (e : D ≌ E) [e.functor.Additive] [e.inverse.Additive]
    (P : CochainComplex C ℕ) (I : CochainComplex E ℕ)
    (f : P ⟶ (R.mapHomologicalComplex upN).obj
      ((e.inverse.mapHomologicalComplex upN).obj I))
    (hf : QuasiIso ((L.mapHomologicalComplex upN).map f)) :
    ∃ j : (e.functor.mapHomologicalComplex upN).obj
      ((L.mapHomologicalComplex upN).obj P) ⟶ I, QuasiIso j := by
  let a := a₀.mapHomologicalComplexAdjunction upN
  let u := e.toAdjunction.mapHomologicalComplexAdjunction upN
  let T := (e.inverse.mapHomologicalComplex upN).obj I
  let g := (a.homEquiv P T).symm f
  have : QuasiIso g := by
    dsimp only [g]
    rw [a.homEquiv_counit, quasiIso_iff_comp_right]
    exact hf
  refine ⟨(u.homEquiv _ I).symm g, ?_⟩
  rw [u.homEquiv_counit, quasiIso_iff_comp_right]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology g e.functor

private theorem basis_additive {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : e.functor.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

variable (Y : smoothSchemes.FullSubcategory) {B : Type} [CommRing B]
    {F G : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}

private def chartComparison (i : F ⟶ G) : chartComplex Y F ⟶ chartComplex Y G where
  f n := Functor.whiskerLeft (chartRings Y) (Functor.whiskerRight i (eval _ _ n))
  comm' n m _ := by
    apply NatTrans.ext
    funext X
    exact (i.app ((chartRings Y).obj X)).comm n m

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. A natural objectwise quasi-isomorphism
on smooth algebras induces isomorphic étale hypercohomology on every smooth scheme. -/
theorem etaleSections_of_quasiIso (i : F ⟶ G) (hi : ∀ A, QuasiIso (i.app A)) :
    Nonempty (etaleSections Y F ≅ etaleSections Y G) := by
  obtain ⟨I, f, hI, hf, ⟨eF⟩⟩ := exists_chart_resolution Y F
  obtain ⟨J, g, hJ, hg, ⟨eG⟩⟩ := exists_chart_resolution Y G
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)
  have : E.functor.Additive := basis_additive E
  have : E.inverse.Additive := basis_additive E.symm
  let a := sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} B)
  obtain ⟨j, hj⟩ := resolution_on_site a E (chartComplex Y F) I f hf
  obtain ⟨k, hk⟩ := resolution_on_site a E (chartComplex Y G) J g hg
  have : QuasiIso (chartComparison Y i) :=
    (quasiIso_iff_evaluation _).mpr (fun X => hi ((chartRings Y).obj X))
  let p := (E.functor.mapHomologicalComplex upN).map
    (((presheafToSheaf (Scheme.AffineEtale.topology Y.obj)
      (ModuleCat.{0} B)).mapHomologicalComplex upN).map (chartComparison Y i))
  have : QuasiIso p := by
    unfold p
    infer_instance
  have : QuasiIso (extendMap j extN) := (quasiIso_extendMap_iff _ _).mpr hj
  have : QuasiIso (extendMap k extN) := (quasiIso_extendMap_iff _ _).mpr hk
  have : QuasiIso (extendMap p extN) := (quasiIso_extendMap_iff _ _).mpr inferInstance
  let e := (asIso (DerivedCategory.Q.map (extendMap j extN))).symm ≪≫
    asIso (DerivedCategory.Q.map (extendMap p extN)) ≪≫
    asIso (DerivedCategory.Q.map (extendMap k extN))
  let Yid : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let Γ := sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (evaluation _ _).obj (op Yid)
  obtain ⟨ε⟩ := eval_injective_iso Γ e
  exact ⟨eF ≪≫ ε ≪≫ eG.symm⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The two legs of the affine comparison
give the asserted isomorphism of derived sections, with no chosen resolution data. -/
theorem etaleSections_of_zigzag
    {W : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    (l : F ⟶ W) (r : G ⟶ W)
    (h : ∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) :
    Nonempty (etaleSections Y F ≅ etaleSections Y G) := by
  obtain ⟨e⟩ := etaleSections_of_quasiIso Y l (fun A => (h A).1)
  obtain ⟨f⟩ := etaleSections_of_quasiIso Y r (fun A => (h A).2)
  exact ⟨e ≪≫ f.symm⟩

end

end Masullo.ADII.Descent
