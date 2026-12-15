module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.EtaleComparison
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturality
public import Masullo.PartI.Chapter3.CompletedCrystals.LabelledFramedComparison
import Masullo.PartI.Chapter3.CompletedCrystals.FunctorialPullback_Imports

/-! Complete, Part I, Chapter 3.

ADII §8.4. Functorial pullback of finite locally free crystals. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Descent
open scoped TensorProduct
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation:max "Crys" Y:arg => ObjectProperty.FullSubcategory (finiteCartesian (chartRings Y))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The paired-chart construction on crystals.
The pointwise maps are scalar extensions along the prescribed labelled substitutions.
They commute both with changes of charts and with morphisms of coefficients. -/
structure CrystalPullData {X Y : SmSch} (f : X ⟶ Y) where
  pull : Crys Y ⥤ Crys X
  braided : pull.Braided
  onPair (p : Pair f) (M : Crys Y) : M.obj.obj (op p.target) ⟶
    (ModuleCat.restrictScalars p.subst.map.hom.toRingHom).obj ((pull.obj M).obj.obj (op p.source))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The paired maps are cartesian, natural
in the crystal and compatible with the substitutions of both charts. The
monoidal structure of the pullback is scalar extension on each pair: it sends
pure tensors of paired sections to the paired pure tensor and the unit
section to the paired unit section. -/
structure CrystalPullData.Laws {X Y : SmSch} {f : X ⟶ Y} (P : CrystalPullData f) : Prop where
  baseChange (p M) : IsIso (((ModuleCat.extendRestrictScalarsAdj p.subst.map.hom.toRingHom).homEquiv
    _ _).symm (P.onPair p M))
  on_coefficients {M N : Crys Y} (g : M ⟶ N) (p : Pair f) (x : M.obj.obj (op p.target)) :
    (P.pull.map g).hom.app (op p.source) ((P.onPair p M).hom x) = (P.onPair p N).hom (g.hom.app (op p.target) x)
  on_refinements (M) {p q : Pair f} (g : p ⟶ q) (x : M.obj.obj (op q.target)) :
    (P.pull.obj M).obj.map g.source.op ((P.onPair q M).hom x) =
      (P.onPair p M).hom (M.obj.map g.target.op x)
  on_tensor (p : Pair f) (M N : Crys Y) (x : M.obj.obj (op p.target)) (y : N.obj.obj (op p.target)) :
    letI := P.braided
    (Functor.LaxMonoidal.μ P.pull M N).hom.app (op p.source)
        ((P.onPair p M).hom x ⊗ₜ (P.onPair p N).hom y) =
      (P.onPair p (M ⊗ N)).hom (x ⊗ₜ y)
  on_unit (p : Pair f) :
    letI := P.braided
    (Functor.LaxMonoidal.ε P.pull).hom.app (op p.source) (1 : (chartRings X).obj (op p.source)) =
      (P.onPair p (𝟙_ (Crys Y))).hom (1 : (chartRings Y).obj (op p.target))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. A symmetric monoidal pullback
realized by the compatible scalar extensions on chart pairs. -/
structure CrystalPull {X Y : SmSch} (f : X ⟶ Y) extends CrystalPullData f where
  laws : toCrystalPullData.Laws

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. All scheme maps admit symmetric monoidal
pullbacks, with canonical composition and identity isomorphisms. The comparison
on three composable maps satisfies the four-object coherence equation. -/
structure PullbackData where
  along {X Y : SmSch} (f : X ⟶ Y) : CrystalPull f
  identity (X : SmSch) : (along (𝟙 X)).pull ≅ 𝟭 _
  compose {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (along g).pull ⋙ (along f).pull ≅ (along (f ≫ g)).pull

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The identity and composition
isomorphisms act on base-change generators by the canonical identifications,
are monoidal, and satisfy the unit and associativity equations. -/
structure PullbackData.Laws (P : PullbackData) : Prop where
  identity_on_pairs {X : SmSch} (p : Pair (𝟙 X)) (hi : p.source = p.target)
      (M : Crys X) (v : M.obj.obj (op p.target)) :
    ((P.identity X).hom.app M).hom.app (op p.source) (((P.along (𝟙 X)).onPair p M).hom v) =
      M.obj.map (eqToHom hi).op v
  compose_on_pairs {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z)
      (p : Pair f) (q : Pair g) (r : Pair (f ≫ g))
      (mid : p.target = q.source) (src : p.source = r.source) (tgt : r.target = q.target)
      (M : Crys Z) (v : M.obj.obj (op q.target)) :
    let N := (P.along g).pull.obj M
    ((P.compose f g).hom.app M).hom.app (op p.source)
      (((P.along f).onPair p N).hom (N.obj.map (eqToHom mid).op (((P.along g).onPair q M).hom v))) =
      ((P.along (f ≫ g)).pull.obj M).obj.map (eqToHom src).op
        (((P.along (f ≫ g)).onPair r M).hom (M.obj.map (eqToHom tgt).op v))
  identity_monoidal (X : SmSch) : letI := (P.along (𝟙 X)).braided
    (P.identity X).hom.IsMonoidal
  compose_monoidal {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := (P.along f).braided; letI := (P.along g).braided; letI := (P.along (f ≫ g)).braided
    (P.compose f g).hom.IsMonoidal
  unit_source {X Y : SmSch} (f : X ⟶ Y) (M : Crys Y) :
    (P.compose (𝟙 X) f).hom.app M ≫ eqToHom (congrArg (fun k : X ⟶ Y => (P.along k).pull.obj M) (Category.id_comp f)) =
      (P.identity X).hom.app ((P.along f).pull.obj M)
  unit_target {X Y : SmSch} (f : X ⟶ Y) (M : Crys Y) :
    (P.compose f (𝟙 Y)).hom.app M ≫ eqToHom (congrArg (fun k : X ⟶ Y => (P.along k).pull.obj M) (Category.comp_id f)) =
      (P.along f).pull.map ((P.identity Y).hom.app M)
  assoc {X Y Z W : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) (M : Crys W) :
    (P.along f).pull.map ((P.compose g k).hom.app M) ≫ (P.compose f (g ≫ k)).hom.app M =
      (P.compose f g).hom.app ((P.along k).pull.obj M) ≫ (P.compose (f ≫ g) k).hom.app M ≫
        eqToHom (by rw [Category.assoc])

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The contravariant family of pullbacks
on all smooth ℤ-schemes with its coherent comparisons. -/
structure Pullbacks extends PullbackData where
  laws : toPullbackData.Laws

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The paired-chart scalar extensions glue
to a coherent system on all smooth schemes. -/
theorem functorial_pullback : Nonempty Pullbacks := by sorry

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. A genuinely nonlinear pullback on the
line sends the label y to the independent label for x² and carries the unit
crystal isomorphically to the source unit. -/
theorem pullbacks_line_witness : ∃ (P : Pullbacks) (X Y : SmSch) (f : X ⟶ Y) (p : Pair f)
    (e : p.source.stage.A.obj ≃+* Polynomial ℤ) (v : p.target.V.val),
    e (p.subst.base.hom.hom v.val) = Polynomial.X^2 ∧
    Nonempty ((P.along f).pull.obj (𝟙_ (Crys Y)) ≅ 𝟙_ (Crys X)) := by
  obtain ⟨X, Y, f, p, a, -, x, y, hx, -, -, -, hz, -, -⟩ := square_pair_witness
  refine ⟨functorial_pullback.some, X, Y, f, p.pair, a, y, ?_, ?_⟩
  · exact (congrArg a hz).trans ((map_pow a (x.val : p.pair.source.stage.A.obj) 2).trans
      (congrArg (· ^ 2) hx))
  · let := (functorial_pullback.some.along f).braided
    exact ⟨(Functor.Monoidal.εIso _).symm⟩

end Masullo.ADII.Site
