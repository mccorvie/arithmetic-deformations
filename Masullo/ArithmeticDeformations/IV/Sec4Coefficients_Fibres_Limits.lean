module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Derived limits over the charts inside each open

The indices over an open W are the objects of the structured arrow category
for W and the chart projection. The corresponding subcategory is closed
under refinement. We use this to restrict a global injective resolution.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (π : C ⥤ D)

/-- The limit at W ranges over all indices i equipped with an arrow
W ⟶ π(i). In the opposite poset of opens this says π(i) lies inside W.
On an inclusion we restrict the limiting cone along the induced functor. -/
@[expose] def openLimits (A : Type u) [CommRing A] :
    (C ⥤ ModuleCat.{u} A) ⥤ D ⥤ ModuleCat.{u} A where
  obj M :=
    { obj W := limit (StructuredArrow.proj W π ⋙ M)
      map {W W'} g := limit.pre (StructuredArrow.proj W π ⋙ M) (StructuredArrow.map g)
      map_id W := by
        apply limit.hom_ext
        intro i
        erw [limit.pre_π, Category.id_comp]
        exact (limit.w (StructuredArrow.proj W π ⋙ M)
          (StructuredArrow.homMk (𝟙 i.right) (by simp) :
            i ⟶ (StructuredArrow.map (𝟙 W)).obj i)).symm.trans (by simp; rfl)
      map_comp {W W' W''} g h := by
        apply limit.hom_ext
        intro i
        erw [Category.assoc, limit.pre_π, limit.pre_π, limit.pre_π]
        exact (limit.w (StructuredArrow.proj W π ⋙ M) (StructuredArrow.homMk (𝟙 i.right) (by simp) :
          (StructuredArrow.map h ⋙ StructuredArrow.map g).obj i ⟶
            (StructuredArrow.map (g ≫ h)).obj i)).symm.trans (by simp) }
  map α :=
    { app W := lim.map (Functor.whiskerLeft (StructuredArrow.proj W π) α)
      naturality := fun {W W'} g =>
        (limit.map_pre (Functor.whiskerLeft (StructuredArrow.proj W π) α) (StructuredArrow.map g)).symm }
  map_id M := by
    ext W : 2
    exact lim.map_id _
  map_comp α β := by
    ext W : 2
    exact lim.map_comp (Functor.whiskerLeft (StructuredArrow.proj W π) α)
      (Functor.whiskerLeft (StructuredArrow.proj W π) β)

/-- The pointwise limit calculation is natural in the diagram and in W. -/
def ranIsoOpenLimits (A : Type u) [CommRing A] : π.ran ≅ openLimits π A :=
  NatIso.ofComponents (fun M =>
    NatIso.ofComponents (π.ranObjObjIsoLimit M) (by
      intro W W' g
      apply limit.hom_ext
      intro i
      change ((π.ran.obj M).map g ≫ (π.ranObjObjIsoLimit M W').hom) ≫ _ =
        ((π.ranObjObjIsoLimit M W).hom ≫ limit.pre _ (StructuredArrow.map g)) ≫ _
      erw [Category.assoc, π.ranObjObjIsoLimit_hom_π, Category.assoc, limit.pre_π,
        π.ranObjObjIsoLimit_hom_π]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (π.ranCounit.app M).app i.right) ((π.ran.obj M).map_comp g i.hom).symm)))
    (by
      intro M M' α
      ext W : 2
      apply limit.hom_ext
      intro i
      change ((π.ran.map α).app W ≫ (π.ranObjObjIsoLimit M' W).hom) ≫ _ =
        ((π.ranObjObjIsoLimit M W).hom ≫ lim.map (Functor.whiskerLeft _ α)) ≫ _
      erw [Category.assoc, π.ranObjObjIsoLimit_hom_π, Category.assoc, limit.map_π,
        π.ranObjObjIsoLimit_hom_π_assoc]
      rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
      exact _ ≫= NatTrans.congr_app (π.ranCounit.naturality α) i.right)

/-- Each limit projection is the counit after restriction to the indicated index. -/
theorem ranIsoOpenLimits_π {A : Type u} [CommRing A] (M : C ⥤ ModuleCat.{u} A) (W : D)
    (i : StructuredArrow W π) :
    ((ranIsoOpenLimits π A).hom.app M).app W ≫ limit.π (StructuredArrow.proj W π ⋙ M) i =
      (π.ran.obj M).map i.hom ≫ (π.ranCounit.app M).app i.right :=
  π.ranObjObjIsoLimit_hom_π M W i

/-- Taking limits over charts is additive. -/
theorem openLimits_additive (A : Type u) [CommRing A] : (openLimits π A).Additive :=
  (π.ranAdjunction (ModuleCat.{u} A) |>.ofNatIsoRight (ranIsoOpenLimits π A)).right_adjoint_additive

end

section
variable {A : Type u} [CommRing A] {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Extension by zero along a full inclusion closed under outgoing arrows
preserves monomorphisms. Outside the image the defining colimit is empty. -/
private theorem lan_mono_of_closed (L : C ⥤ D) [L.Full] [L.Faithful]
    (h : ∀ {i : C} {j : D}, (L.obj i ⟶ j) → ∃ k, L.obj k = j) :
    (L.lan (H := ModuleCat.{u} A)).PreservesMonomorphisms := by
  constructor
  intro M M' a ha
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  by_cases t : Nonempty (CostructuredArrow L j)
  · obtain ⟨g⟩ := t
    obtain ⟨i, rfl⟩ := h g.hom
    have e := congr_app (L.lanUnit.naturality a) i
    change a.app i ≫ (L.lanUnit.app M').app i =
      (L.lanUnit.app M).app i ≫ (L.lan.map a).app (L.obj i) at e
    rw [← IsIso.inv_comp_eq] at e
    rw [← e]
    infer_instance
  · have hz : IsZero ((L.lan.obj M).obj j) := by
      rw [IsZero.iff_id_eq_zero]
      apply (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit M j).hom_ext
      intro g
      exact (t ⟨g⟩).elim
    exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩

variable (π : C ⥤ D) (W : D)

/-- Restriction of a diagram to the indices over W. -/
@[expose] def overOpen (A : Type u) [CommRing A] :
    (C ⥤ ModuleCat.{u} A) ⥤ StructuredArrow W π ⥤ ModuleCat.{u} A :=
  (Functor.whiskeringLeft _ _ _).obj (StructuredArrow.proj W π)

/-- Restriction is objectwise additive. -/
theorem overOpen_additive (A : Type u) [CommRing A] : (overOpen π W A).Additive :=
  ⟨by intros; rfl⟩

attribute [local instance] overOpen_additive openLimits_additive

variable [Quiver.IsThin D]

/-- Restriction preserves injective diagrams over a poset. The projection
is full by thinness and every arrow of indices restricts to the same open. -/
theorem overOpen_injectives (A : Type u) [CommRing A] :
    (overOpen π W A).PreservesInjectiveObjects := by
  let L := StructuredArrow.proj W π
  have : L.Full := ⟨fun g => ⟨StructuredArrow.homMk g (Subsingleton.elim _ _), rfl⟩⟩
  have : (L.lan (H := ModuleCat.{u} A)).PreservesMonomorphisms :=
    lan_mono_of_closed L (fun {i j} g => ⟨StructuredArrow.mk (i.hom ≫ π.map g), rfl⟩)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (L.lanAdjunction (ModuleCat.{u} A))

attribute [local instance] overOpen_injectives

variable {M : C ⥤ ModuleCat.{u} A} (I : InjectiveResolution M)

/-- One global injective resolution gives an injective resolution over
each open by precomposition. -/
@[expose] def openResolution : InjectiveResolution (StructuredArrow.proj W π ⋙ M) := by
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (StructuredArrow.proj W π)
  have : L.PreservesInjectiveObjects := overOpen_injectives π W A
  exact L.mapInjectiveResolution I

/-- No choices of injective embeddings are made after restriction. -/
theorem openResolution_cocomplex :
    (openResolution π W I).cocomplex =
      ((overOpen π W A).mapHomologicalComplex (.up ℕ)).obj I.cocomplex := by
  rfl

/-- The restricted augmentation at each index is the global one. -/
theorem openResolution_zero (i : StructuredArrow W π) :
    ((openResolution π W I).ι.f 0).app i = (I.ι.f 0).app i.right := by
  simp only [openResolution, Functor.mapInjectiveResolution, comp_f,
    singleMapHomologicalComplex_inv_app_self, CochainComplex.single₀ObjXSelf,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  rfl

end

section
attribute [local instance] overOpen_additive openLimits_additive
variable {A : Type u} [CommRing A] {C D : Type u} [SmallCategory C] [SmallCategory D]
  (π : C ⥤ D) {M : C ⥤ ModuleCat.{u} A} (I : InjectiveResolution M)

/-- The complex of limits on every open, with the restriction maps
induced by the one global resolution. -/
@[expose] def limitCochains : D ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (((openLimits π A).mapHomologicalComplex (.up ℤ)).obj
    (I.cocomplex.extend ComplexShape.embeddingUpNat)).asFunctor

/-- The restriction maps are exactly precomposition of cones. -/
theorem limitCochains_map {W W' : D} (g : W ⟶ W') (n : ℤ) :
    ((limitCochains π I).map g).f n =
      limit.pre (StructuredArrow.proj W π ⋙ (I.cocomplex.extend ComplexShape.embeddingUpNat).X n)
        (StructuredArrow.map g) := rfl

/-- Evaluation at W is the ordinary limit applied to an injective
resolution of the diagram over W, hence computes its derived limit. -/
def limitCochains_obj [Quiver.IsThin D] (W : D) :
    (limitCochains π I).obj W ≅
      (lim.mapHomologicalComplex (.up ℤ)).obj
        ((openResolution π W I).cocomplex.extend ComplexShape.embeddingUpNat) := by
  rw [openResolution_cocomplex]
  exact (lim.mapHomologicalComplex (.up ℤ)).mapIso
    (mapExtendIso (overOpen π W A) I.cocomplex ComplexShape.embeddingUpNat)

/-- A diagram category over a small index admits injective resolutions. -/
theorem diagram_injectives (P : Type u) [SmallCategory P] (A : Type u) [CommRing A] :
    EnoughInjectives (P ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (P ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (P ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence P).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (P ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

/-- Cohomology of the openwise complex computes the usual right derived
functors of the limit on the diagram category over that open. -/
def limitCochains_rightDerived [Quiver.IsThin D] (W : D) (n : ℕ) :
    letI := diagram_injectives (StructuredArrow W π) A
    let L := lim (J := StructuredArrow W π) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    ((limitCochains π I).obj W).homology (n : ℤ) ≅
      (L.rightDerived n).obj (StructuredArrow.proj W π ⋙ M) := by
  letI := diagram_injectives (StructuredArrow W π) A
  let L := lim (J := StructuredArrow W π) (C := ModuleCat.{u} A)
  letI : L.Additive := Functor.additive_of_preserves_binary_products _
  let J := openResolution π W I
  let e := limitCochains_obj π I W ≪≫ mapExtendIso L J.cocomplex ComplexShape.embeddingUpNat
  exact (homologyFunctor _ (.up ℤ) (n : ℤ)).mapIso e ≪≫
    (((L.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl) ≪≫ (J.isoRightDerivedObj L n).symm

/-- Any two global resolutions give naturally isomorphic derived limits.
A single homotopy equivalence of diagrams compares all opens. -/
theorem limitCochains_compare (I' : InjectiveResolution M) :
    Nonempty (limitCochains π I ⋙ DerivedCategory.Q ≅ limitCochains π I' ⋙ DerivedCategory.Q) := by
  let h := I.homotopyEquiv I'
  obtain ⟨e, _⟩ := (homotopyEquivalences_extendMap_iff h.hom ComplexShape.embeddingUpNat).mpr ⟨h, rfl⟩
  let k := (openLimits π A).mapHomotopyEquiv e
  let t := Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map k.hom) DerivedCategory.Q
  have : IsIso t := by
    apply (NatTrans.isIso_iff_isIso_app t).mpr
    intro W
    have hW := (quasiIso_iff_evaluation k.hom).mp k.quasiIso_hom W
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hW
  let e' := asIso t
  exact ⟨e'⟩

end
end Masullo.ADIV.CoefficientReduction
