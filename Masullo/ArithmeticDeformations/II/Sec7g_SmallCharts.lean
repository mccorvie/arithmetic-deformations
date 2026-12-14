module

public import Masullo.ArithmeticDeformations.II.Sec7a
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! ADII v1, §7.3, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955).

The affine diagrams in the proof use smooth ℤ-algebras and all ring maps.
To index these diagrams in `Type`, we choose a small model of the opposite
category. The inverse equivalence selects representatives functorially.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII.Affine

local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ

/-- A smooth ℤ-algebra is finitely presented, hence of finite type over
the single base ring ℤ. This bounds the isomorphism classes in universe zero. -/
instance essentiallySmall_smoothRings : ObjectProperty.EssentiallySmall.{0} smoothRings := by
  refine CommRingCat.essentiallySmall_of_finiteType (Q := .singleton (CommRingCat.of ℤ)) ?_
  intro A hA
  have : Algebra.Smooth ℤ A := hA
  exact ⟨CommRingCat.of ℤ, ⟨()⟩, CommRingCat.ofHom (algebraMap ℤ A),
    RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ A)⟩

/-- A small category of smooth affine charts over ℤ. -/
def C : Type := SmallModel.{0} Aff

instance smallCategory : SmallCategory C :=
  inferInstanceAs (SmallCategory (SmallModel.{0} Aff))

/-- Identify charts with the opposite of the full category of smooth ℤ-algebras. -/
def equiv : C ≌ Aff := (equivSmallModel.{0} Aff).symm

/-- Paper: Theorem 7.3.1, p. 16. Realize a chart by the spectrum of its
smooth ℤ-algebra and a chart morphism by the corresponding map of spectra. -/
@[expose] def U : C ⥤ Scheme.{0} :=
  equiv.functor ⋙ smoothRings.ι.op ⋙ Scheme.Spec

/-- Every scheme map between realized charts comes from a unique chart morphism. -/
def fullyFaithfulU : U.FullyFaithful :=
  equiv.fullyFaithfulFunctor.comp (smoothRings.fullyFaithfulι.op.comp Spec.fullyFaithful)

instance fullU : U.Full := fullyFaithfulU.full
instance faithfulU : U.Faithful := fullyFaithfulU.faithful

/-- The counit identifies the realization of the chosen representatives
with the original spectrum functor on the whole affine diagram. -/
def factorIso : equiv.inverse ⋙ U ≅ smoothRings.ι.op ⋙ Scheme.Spec :=
  Functor.isoWhiskerRight equiv.counitIso (smoothRings.ι.op ⋙ Scheme.Spec)

/-- The chosen chart for a smooth ℤ-algebra realizes its spectrum. -/
@[expose] def specIso (A : Sm) : U.obj (equiv.inverse.obj (op A)) ≅ Scheme.Spec.obj (op A.obj) :=
  factorIso.app (op A)

/-- The chosen identifications commute with the map of spectra of any ring map. -/
@[reassoc]
theorem specIso_hom_naturality {A B : Sm} (f : A ⟶ B) :
    U.map (equiv.inverse.map f.op) ≫ (specIso A).hom =
      (specIso B).hom ≫ Scheme.Spec.map f.hom.op :=
  factorIso.hom.naturality f.op

/-- The inverse identifications also commute with every map of spectra. -/
@[reassoc]
theorem specIso_inv_naturality {A B : Sm} (f : A ⟶ B) :
    Scheme.Spec.map f.hom.op ≫ (specIso A).inv =
      (specIso B).inv ≫ U.map (equiv.inverse.map f.op) :=
  factorIso.inv.naturality f.op

section

private theorem smooth_iff_of_spec_iso {A : CommRingCat.{0}} {X : Scheme.{0}}
    (e : Scheme.Spec.obj (op A) ≅ X) :
    Smooth (specZIsTerminal.from X) ↔ smoothRings A := by
  have : MorphismProperty.RespectsIso @Smooth.{0} :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ (_ : IsIso _) => inferInstance
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth.{0} e.hom (specZIsTerminal.from X),
    show e.hom ≫ specZIsTerminal.from X = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))
      from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  rfl

end

instance isAffine_U (c : C) : IsAffine (U.obj c) :=
  inferInstanceAs (IsAffine (Scheme.Spec.obj (op (equiv.functor.obj c).unop.obj)))

instance smooth_U (c : C) : Smooth (specZIsTerminal.from (U.obj c)) :=
  (smooth_iff_of_spec_iso (A := (equiv.functor.obj c).unop.obj) (Iso.refl _)).mpr
    (equiv.functor.obj c).unop.property

/-- Paper: Theorem 7.3.1, p. 16. The schemes isomorphic to realizations
of small charts are exactly the affine schemes smooth over ℤ. -/
theorem essImage_U_iff {X : Scheme.{0}} :
    U.essImage X ↔ IsAffine X ∧ Smooth (specZIsTerminal.from X) := by
  constructor
  · rintro ⟨c, ⟨e⟩⟩
    exact ⟨IsAffine.of_isIso e.inv,
      (smooth_iff_of_spec_iso e).mpr (equiv.functor.obj c).unop.property⟩
  · rintro ⟨hX, h⟩
    let A : Sm := ⟨Γ(X, ⊤), (smooth_iff_of_spec_iso X.isoSpec.symm).mp h⟩
    exact ⟨equiv.inverse.obj (op A), ⟨specIso A ≪≫ X.isoSpec.symm⟩⟩

end Masullo.ADII.Descent.SmallCharts
