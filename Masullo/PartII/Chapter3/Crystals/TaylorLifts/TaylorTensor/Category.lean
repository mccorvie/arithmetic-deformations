module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Coherence
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Descent
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Closed

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

The source objects here are just bundles with connection, without any
Taylor identification in their data. The choice of a Taylor identification
for each object is a parameter of the functor. Descent of the whole first
adic level proves essential surjectivity for any such choices.
-/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris TaylorIdentification
open scoped MonoidalCategory TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Sp" => specialFibreSituation B
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Strat" => ObjectProperty.FullSubcategory
  (FiniteCartesian (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings))

variable (B) in
/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The special-fibre connection category
with the same bundle and coordinate tests as `taylorFibre_exists`. -/
structure TaylorBundle where
  sheaf : (Sp).X.Modules
  conn : ZariskiConnection (H := Sp) sheaf
  qc : sheaf.IsQuasicoherent
  integrable : Integrable conn
  quasiNilpotent : QuasiNilpotent sheaf conn
  finite (C : DiagonalChart B.toBase) :
    let c := specialFibreChart B C
    Module.Finite c.base.R (c.sections sheaf) ∧ Module.Projective c.base.R (c.sections sheaf)

/-- Morphisms of bundles are exactly the horizontal sheaf maps. -/
instance TaylorBundle.instCategory : Category (TaylorBundle B) where
  Hom X Y := { f : X.sheaf ⟶ Y.sheaf // IsHorizontal X.conn Y.conn f }
  id X := ⟨𝟙 X.sheaf, fun _ _ => LinearMap.rTensor_id_apply ..⟩
  comp f g := ⟨f.val ≫ g.val, f.property.comp g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

variable (D) in
/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Choose a Taylor transport for each
bundle with its two identifications. No choices on morphisms or products
are required. -/
structure TaylorModel where
  diagram (X : TaylorBundle B) : PresheafOfModulesOfCommRing.{u} (R)
  identification (X : TaylorBundle B) : TaylorIdentification D X.sheaf X.conn (diagram X)

/-- The existing Taylor existence theorem supplies the choices of objects. -/
theorem taylorModel_exists (D : AdicCharts B) (hc : B.prism.IsICrystalline) :
    Nonempty (TaylorModel D) := by
  choose T hT using fun X : TaylorBundle B =>
    taylorFibre_exists D hc X.sheaf X.conn X.qc X.integrable X.quasiNilpotent X.finite
  exact ⟨⟨T, fun X => ((isTaylorFibre_iff_nonempty_identification D _ _ _).mp (hT X)).some⟩⟩

namespace TaylorModel
variable (F : TaylorModel D)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Taylor transport on horizontal maps,
with values in the actual category of finite cartesian PD diagrams. -/
@[expose] def functor : TaylorBundle B ⥤ Strat where
  obj X := ⟨F.diagram X, (F.identification X).finite⟩
  map {X Y} f := ObjectProperty.homMk
    ((F.identification X).homEquiv (F.identification Y) f)
  map_id X := ObjectProperty.hom_ext _ (F.identification X).homEquiv_id
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _
    ((F.identification X).homEquiv_comp (F.identification Y) (F.identification Z) f g)

/-- The choice of Taylor fibres always gives a fully faithful functor. -/
def fullyFaithful : F.functor.FullyFaithful where
  preimage {X Y} f := ((F.identification X).homEquiv (F.identification Y)).symm f.hom
  map_preimage {X Y} f := ObjectProperty.hom_ext _
    (((F.identification X).homEquiv (F.identification Y)).apply_symm_apply f.hom)
  preimage_map {X Y} f :=
    ((F.identification X).homEquiv (F.identification Y)).symm_apply_apply f

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Descent and uniqueness give essential
surjectivity onto all finite cartesian completed diagrams. -/
theorem isEquivalence : F.functor.IsEquivalence := by
  have := F.fullyFaithful.full
  have := F.fullyFaithful.faithful
  have : F.functor.EssSurj := by
    constructor
    intro T
    obtain ⟨V, hV⟩ := factorialCharts_exists B
    obtain ⟨M, d, A, _, hM, hi, hq, hf⟩ := ofFiniteCartesian (D := D) T.property V hV
    let X : TaylorBundle B := ⟨M, d, hM, hi, hq, fun C => hf (specialFibreChart B C)⟩
    obtain ⟨e, _, _⟩ := (F.identification X).existsUnique_iso A
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩
  exact {}

/-- The underlying equivalence on the affine-open model. -/
@[expose] def equivalence : TaylorBundle B ≌ Strat :=
  letI := F.isEquivalence
  F.functor.asEquivalence

/-- The chosen tensor realization on two bundles. -/
def product (X Y : TaylorBundle B) : Product (F.identification X) (F.identification Y) :=
  (product_exists _ _).some

/-- Tensor bundle constructed on the affine basis by gluing the crystalline product. -/
@[expose] def tensor (X Y : TaylorBundle B) : TaylorBundle B :=
  let P := F.product X Y
  ⟨P.sheaf, P.conn, P.qc, P.integrable, P.quasiNilpotent, fun C => P.finite (specialFibreChart B C)⟩

/-- The comparison from the pointwise product to the independently chosen
Taylor diagram of the tensor connection. -/
def tensorIso (X Y : TaylorBundle B) :
    F.diagram X ⊗ F.diagram Y ≅ F.diagram (F.tensor X Y) :=
  ((F.product X Y).identification.existsUnique_iso (F.identification (F.tensor X Y))).choose

/-- The tensor comparison induces the identity on the tensor connection. -/
theorem tensorIso_identity (X Y : TaylorBundle B) :
    (F.product X Y).identification.InducesIdentity (F.identification (F.tensor X Y))
      (F.tensorIso X Y).hom :=
  ((F.product X Y).identification.existsUnique_iso
    (F.identification (F.tensor X Y))).choose_spec.1

section Unit

/-- Every identified special fibre is quasi-coherent. Compare it to the
glued sheaf for its own crystal via the identity of that crystal. -/
theorem isQuasicoherent {M : (Sp).X.Modules} {d : ZariskiConnection (H := Sp) M}
    {T : PresheafOfModulesOfCommRing.{u} R} (A : TaylorIdentification D M d T) :
    M.IsQuasicoherent := by
  have : IsAffine (Sp).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (B.ring ⧸ B.prism.I))))
  obtain ⟨N, hM, ⟨s⟩⟩ := FibreConnection.closedSections_exists A.crystal
  obtain ⟨u⟩ := s.glue
  let e := (horizontalIsoEquiv u.association A.assoc).symm (Iso.refl A.crystal)
  exact (SheafOfModules.isQuasicoherent (Sp).X.ringCatSheaf).prop_of_iso e.val hM

variable (D)

/-- Unit identified on the completed diagrams. -/
def unitData : TensorUnit D := (unit_exists D).some

/-- Structure sheaf with its ordinary differential. -/
@[expose] def unit : TaylorBundle B :=
  let I := unitData D
  ⟨SheafOfModules.unit (Sp).X.ringCatSheaf, I.conn, isQuasicoherent I.identification,
    I.integrable, I.quasiNilpotent, fun C =>
      let S := (specialFibreChart B C).base.R
      ⟨inferInstanceAs (Module.Finite S S), inferInstanceAs (Module.Projective S S)⟩⟩

variable {D}

/-- Unit comparison to the independently chosen Taylor transport of d. -/
def unitIso : PresheafOfModulesOfCommRing.unit (R) ≅ F.diagram (unit D) :=
  ((unitData D).identification.existsUnique_iso (F.identification (unit D))).choose

/-- The unit comparison induces the identity on the structure sheaf. -/
theorem unitIso_identity :
    (unitData D).identification.InducesIdentity (F.identification (unit D)) F.unitIso.hom :=
  ((unitData D).identification.existsUnique_iso (F.identification (unit D))).choose_spec.1

end Unit
end TaylorModel
end Masullo.ADIV
