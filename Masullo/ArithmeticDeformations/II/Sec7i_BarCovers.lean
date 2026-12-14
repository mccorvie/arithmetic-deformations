module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Core
public import Masullo.PartI.Chapter3.EtaleDescent.Global.BarAffine
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
import Masullo.PartI.Chapter3.EtaleDescent.Global.BarCovers_Imports

/-!
# Comparing the global bar with affine cover components

Paper: Theorem I.3.2.1.4, p. 84.

For every covered scheme the two maps into `target` are defined before
algebra totalization. In degree n, project to an affine component of the
n-th level and then to any n-chain over that component.

* `fromCover` evaluates the affine coefficient at the first vertex.
* `fromBase` keeps the chain and composes its last structure map with the
  augmentation to the base.

Both maps are natural for every morphism in `Covered`. The first is a
quasi-isomorphism after normalization by the affine contraction, exactness
of products and the rowwise diagonal theorem. For the second,
`baseComparison_weak_iff` specifies the remaining descent statement.
-/

noncomputable section
namespace Masullo.ADII.Descent.BarCovers

open CategoryTheory Limits Opposite AlgebraicTopology
open Masullo.ADII.Affine Higher Higher.IAlgebra AlgebraicGeometry

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "CosAlg" => (SimplexCategory ⥤ CommAlgCat Sh : Type 1)
local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)

local notation "B" => AffineBar.diagonal SmallCharts.U BarAffine.coefficients

/-- Paper: Theorem I.3.2.1.4, p. 84. On an affine use the diagonal of the bar
on the actual spectrum, before algebra totalization. -/
@[expose] public def affineDiagram : Sm ⥤ CosAlg :=
  (spec).rightOp ⋙ B

/-- Transport the affine bar augmentation from the small representative to
the spectrum via pullback along the inverse of the spectrum isomorphism. -/
@[expose] public def affineMap : commonFunctor ⟶ affineDiagram :=
  BarAffine.affineAugmentation ≫
    Functor.whiskerRight (Functor.whiskerRight SmallCharts.equiv.counitIso.inv spec).rightOp B

/-- On each spectrum the transport is pullback along the inverse counit. -/
public theorem affineMap_app (A : Sm) :
    affineMap.app A = BarAffine.affineAugmentation.app A ≫
      (B).map ((spec).map (SmallCharts.equiv.counitIso.inv.app (op A))).op := rfl

/-- Changing representatives adds an isomorphism to the normalized affine comparison. -/
public theorem quasiIso_affineMap (A : Sm) :
    QuasiIso (normalizeMap (affineMap.app A)) := by
  erw [affineMap_app, normalizeMap_comp]
  exact quasiIso_comp (hφ := BarAffine.quasiIso_affineAugmentation A)
    (hφ' := quasiIso_of_isIso (normalization.map
      ((B).map ((spec).map (SmallCharts.equiv.counitIso.inv.app (op A))).op))) _ _

/-- Paper: Theorem I.3.2.1.4, p. 84. Each cover degree gives the product of
the bar diagrams on its affine components. The outer operators and maps of
covers act on products by their component functions and component maps. -/
@[expose] public def rows : Coveredᵒᵖ ⥤ Δ ⥤ CosAlg where
  obj X := X.unop.cover.U.rightOp ⋙ onFamilies affineDiagram
  map f := Functor.whiskerRight f.unop.levels.rightOp (onFamilies affineDiagram)
  map_id X := by
    refine NatTrans.ext (funext fun a => ?_)
    exact (onFamilies affineDiagram).map_id (op (X.unop.cover.U.obj (op a)))
  map_comp f g := by
    refine NatTrans.ext (funext fun a => ?_)
    exact (onFamilies affineDiagram).map_comp (f.unop.levels.app (op a)).op
      (g.unop.levels.app (op a)).op

/-- Paper: Theorem I.3.2.1.4, p. 84. Common target before totalization. In
degree n use the n-th bar degree and the n-th coefficient degree over each
component of cover degree n. -/
@[expose] public def target : Coveredᵒᵖ ⥤ CosAlg :=
  rows ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

/-- Projection to an individual affine bar in the common diagonal degree. -/
@[expose] public def targetπ (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (target.obj (op X)).obj a ⟶
      (affineDiagram.obj ((X.cover.U.obj (op a)).obj i).unop).obj a :=
  (Pi.π (fun j => affineDiagram.obj ((X.cover.U.obj (op a)).obj j).unop) i).app a

/-- A morphism of covered schemes acts on each component by bar pullback. -/
@[reassoc] public theorem target_map_π {X Y : Covered} (f : X ⟶ Y)
    (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (target.map f.op).app a ≫ targetπ X a i =
      targetπ Y a ((f.levels.app (op a)).f i) ≫
        (affineDiagram.map ((f.levels.app (op a)).φ i).unop).app a :=
  NatTrans.congr_app (onFamilies_map_π affineDiagram (f.levels.app (op a)) i) a

/-- Restricting a chain along a map of covered schemes selects the image
component and composes the last structure map with the given affine map. -/
public theorem target_map_chain {X Y : Covered} (f : X ⟶ Y)
    (a : Δ) (i : (X.cover.U.obj (op a)).I)
    (s : AffineBar.Index SmallCharts.U ((spec).obj ((X.cover.U.obj (op a)).obj i)) a) :
    (target.map f.op).app a ≫ targetπ X a i ≫ AffineBar.diagonalπ BarAffine.coefficients s =
      targetπ Y a ((f.levels.app (op a)).f i) ≫
        AffineBar.diagonalπ BarAffine.coefficients
          (s.post ((spec).map ((f.levels.app (op a)).φ i))) := by
  erw [← Category.assoc, target_map_π, Category.assoc]
  exact congrArg (targetπ Y a ((f.levels.app (op a)).f i) ≫ ·)
    (AffineBar.diagonal_pullback_π BarAffine.coefficients
      ((spec).map ((f.levels.app (op a)).φ i)) s)

/-- These projections detect equality of maps in each diagonal degree. -/
public theorem target_hom_ext (X : Covered) (a : Δ) {P : CommAlgCat.{0} Sh}
    {f g : P ⟶ (target.obj (op X)).obj a}
    (h : ∀ (i : (X.cover.U.obj (op a)).I)
      (s : AffineBar.Index SmallCharts.U ((spec).obj ((X.cover.U.obj (op a)).obj i)) a),
      f ≫ targetπ X a i ≫ AffineBar.diagonalπ BarAffine.coefficients s =
        g ≫ targetπ X a i ≫ AffineBar.diagonalπ BarAffine.coefficients s) : f = g := by
  let F := fun i => affineDiagram.obj ((X.cover.U.obj (op a)).obj i).unop
  apply (cancel_mono (piObjIso F a).hom).mp
  apply Pi.hom_ext
  intro i
  erw [Category.assoc, piObjIso_hom_comp_π, Category.assoc, piObjIso_hom_comp_π]
  refine AffineBar.diagonal_hom_ext (U := SmallCharts.U) (G := BarAffine.coefficients)
    (Y := (spec).obj ((X.cover.U.obj (op a)).obj i)) (a := a) ?_
  intro s
  erw [Category.assoc, Category.assoc]
  exact h i s

section Chains

variable (A : Sm) {a : Δ} (s : AffineBar.Index SmallCharts.U ((spec).obj (op A)) a)

/-- The ring map underlying the structure map of the first vertex of an
affine chain. -/
@[expose] public def firstMap : A ⟶ (SmallCharts.equiv.functor.obj (s.chain.obj 0)).unop :=
  ((spec).preimage (X := SmallCharts.equiv.functor.obj (s.chain.obj 0)) (Y := op A) s.base).unop

/-- The first vertex recovers its specified scheme morphism under Spec. -/
public theorem firstMap_spec : (spec).map (firstMap A s).op = s.base :=
  (spec).map_preimage (X := SmallCharts.equiv.functor.obj (s.chain.obj 0)) (Y := op A) _

private theorem firstMap_eq :
    SmallCharts.equiv.leftOp.counitIso.inv.app A ≫
      SmallCharts.equiv.leftOp.functor.map (SmallCharts.U.preimage
        (X := s.chain.obj 0) (Y := SmallCharts.equiv.inverse.obj (op A))
        (s.post ((spec).map (SmallCharts.equiv.counitIso.inv.app (op A)))).base).op =
      firstMap A s := by
  rw [Equivalence.leftOp_counitIso_inv_app]
  apply Quiver.Hom.op_inj
  apply (spec).map_injective
  erw [op_comp, (spec).map_comp, firstMap_spec A s]
  change SmallCharts.U.map (SmallCharts.U.preimage (X := s.chain.obj 0)
    (Y := SmallCharts.equiv.inverse.obj (op A)) _) ≫
    (spec).map (SmallCharts.equiv.counitIso.hom.app (op A)) = _
  let e := (spec).mapIso (SmallCharts.equiv.counitIso.app (op A))
  exact (Iso.eq_comp_inv e).mp ((SmallCharts.U.map_preimage (X := s.chain.obj 0)
    (Y := SmallCharts.equiv.inverse.obj (op A)) (s.post e.inv).base).trans (s.base_post e.inv))

/-- On a chain over an affine the map is exactly pullback of the common
coefficient along its first vertex. The two counit maps cancel. -/
@[reassoc] public theorem affineMap_chain :
    (affineMap.app A).app a ≫ AffineBar.diagonalπ BarAffine.coefficients s =
      (commonFunctor.map (firstMap A s)).app a := by
  erw [affineMap_app, NatTrans.comp_app, Category.assoc, AffineBar.diagonal_pullback_π,
    BarAffine.affineAugmentation_app, NatTrans.comp_app, Category.assoc,
    AffineBar.diagonalAugmentation_π]
  rw [← firstMap_eq A s, commonFunctor.map_comp]
  rfl

end Chains

section Products

-- The product theorem for quasi-isomorphisms uses ℤ-indexed complexes.
-- Extension by zero preserves products and reflects quasi-isomorphisms.
private theorem extend_products (I : Type) :
    PreservesLimitsOfShape (Discrete I)
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat Sh) hn).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun K => K.isZero_extend_X _ j (fun n hn => hj ⟨n, hn⟩)

private theorem quasiIso_product {I : Type} {X Y : I → CosAlg} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, QuasiIso (normalizeMap (f i))) :
    QuasiIso (normalizeMap (Limits.Pi.map f)) := by
  have := normalization_preservesProducts I (fun Z i => normalizeMap_apply_val (Pi.π Z i))
  have := extend_products I
  let F := normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)
  have hs := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} Sh) (I := I)
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
  refine hs.condition _ _ _ _ (isLimitOfHasProductOfPreservesLimit F X)
    (isLimitOfHasProductOfPreservesLimit F Y) (Discrete.natTrans (fun j => F.map (f j.as)))
    (fun j => (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (hf j.as))
    (F.map (Limits.Pi.map f)) ?_
  intro j
  change F.map (Limits.Pi.map f) ≫ F.map (Pi.π Y j.as) = F.map (Pi.π X j.as) ≫ F.map (f j.as)
  rw [← F.map_comp, Pi.map_π, F.map_comp]

end Products

section Diagonal

local notation "L" => (forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh) :
  CommAlgCat Sh ⥤ ModuleCat Sh)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)

-- Compare the joint kernels with alternating cochains on both sides of a map.
private theorem quasiIso_normalize_iff {X Y : CosAlg} (f : X ⟶ Y) :
    QuasiIso (normalizeMap f) ↔ QuasiIso ((Alt).map (Functor.whiskerRight f L)) := by
  have := quasiIso_normalizationInclusion X
  have := quasiIso_normalizationInclusion Y
  change QuasiIso (normalization.map f) ↔ _
  rw [← quasiIso_iff_comp_right _ (normalizationInclusion.app Y),
    normalizationInclusion.naturality, quasiIso_iff_comp_left]
  rfl

private theorem quasiIso_diagonal {X Y : Δ ⥤ CosAlg} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso (normalizeMap (f.app a))) :
    QuasiIso (normalizeMap (Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map f))) := by
  apply (quasiIso_normalize_iff _).mpr
  let W := (Functor.whiskeringRight Δ (CommAlgCat.{0} Sh) (ModuleCat.{0} Sh)).obj L
  exact quasiIso_diagonal_of_rows (Functor.whiskerRight f W)
    (fun a => (quasiIso_normalize_iff _).mp (hf a))

end Diagonal

section Cover

/-- The product of the affine augmentations in each cover degree. -/
@[expose] public def coverRows (X : Covered) :
    X.cover.U.rightOp ⋙ onFamilies commonFunctor ⟶ rows.obj (op X) :=
  Functor.whiskerLeft X.cover.U.rightOp (onFamiliesMap affineMap)

/-- In each cover degree the product map uses the augmentation in all
coefficient degrees simultaneously. -/
@[reassoc] public theorem coverRows_π (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (coverRows X).app a ≫ Pi.π (fun j => affineDiagram.obj ((X.cover.U.obj (op a)).obj j).unop) i =
      Pi.π (fun j => common ((X.cover.U.obj (op a)).obj j).unop) i ≫
        affineMap.app ((X.cover.U.obj (op a)).obj i).unop :=
  Pi.map_π (fun j => affineMap.app ((X.cover.U.obj (op a)).obj j).unop) i

/-- The product maps commute with the component maps in every cover degree. -/
public theorem coverRows_naturality {X Y : Covered} (f : X ⟶ Y) :
    Functor.whiskerRight f.levels.rightOp (onFamilies commonFunctor) ≫ coverRows X =
      coverRows Y ≫ rows.map f.op :=
  NatTrans.ext (funext fun a =>
    (onFamiliesMap affineMap).naturality (f.levels.app (op a)).op)

/-- Paper: Theorem I.3.2.1.4, p. 84. The comparison from the original cover
diagram to the diagonal of the affine bars, natural in the entire cover. -/
@[expose] public def fromCover : coverDiagram ⟶ target where
  app X := Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map (coverRows X.unop))
  naturality _ _ f := NatTrans.ext (funext fun a =>
    NatTrans.congr_app (NatTrans.congr_app (coverRows_naturality f.unop) a) a)

/-- The projection of the comparison is the affine augmentation on just
that component in the matching coefficient degree. -/
@[reassoc] public theorem fromCover_π (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (fromCover.app (op X)).app a ≫ targetπ X a i =
      (Pi.π (fun j => common ((X.cover.U.obj (op a)).obj j).unop) i).app a ≫
        (affineMap.app ((X.cover.U.obj (op a)).obj i).unop).app a :=
  NatTrans.congr_app (coverRows_π X a i) a

/-- At a single chain the augmentation evaluates the selected affine
coefficient at the first chart of that chain. -/
public theorem fromCover_chain (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I)
    (s : AffineBar.Index SmallCharts.U ((spec).obj ((X.cover.U.obj (op a)).obj i)) a) :
    (fromCover.app (op X)).app a ≫ targetπ X a i ≫
        AffineBar.diagonalπ BarAffine.coefficients s =
      (Pi.π (fun j => common ((X.cover.U.obj (op a)).obj j).unop) i).app a ≫
        (commonFunctor.map (firstMap ((X.cover.U.obj (op a)).obj i).unop s)).app a := by
  erw [← Category.assoc, fromCover_π, Category.assoc, affineMap_chain]
  rfl

/-- The product comparison is a quasi-isomorphism for arbitrary affine
families, including empty ones. -/
public theorem quasiIso_family (V : FormalCoproduct.{0} Smᵒᵖ) :
    QuasiIso (normalizeMap ((onFamiliesMap affineMap).app (op V))) :=
  quasiIso_product (fun j => affineMap.app (V.obj j).unop) (fun _ => quasiIso_affineMap _)

/-- Apply the product comparison to each row of the given cover. -/
public theorem quasiIso_coverRows (X : Covered) (a : Δ) :
    QuasiIso (normalizeMap ((coverRows X).app a)) :=
  quasiIso_family (X.cover.U.obj (op a))

/-- Paper: Theorem I.3.2.1.4, p. 84. The normalized comparison on the whole
diagonal is a quasi-isomorphism, before applying algebra totalization. -/
public theorem quasiIso_fromCover (X : Covered) :
    QuasiIso (normalizeMap (fromCover.app (op X))) :=
  quasiIso_diagonal (coverRows X) (quasiIso_coverRows X)

end Cover

section Pullback

variable {Y Z : Scheme.{0}} {V W : FormalCoproduct.{0} Smᵒᵖ}
  {D : Type*} [Category* D] [HasProducts.{0} D] (F : Scheme.{0}ᵒᵖ ⥤ D)

local notation "G" => (Functor.rightOp spec ⋙ F)

-- Use the coproduct inclusions directly. The square below only needs
-- contravariance on schemes, so it applies to the whole bar at once.
private def familyPullback (p : realizeFamily.obj V ⟶ Y) :
    F.obj (op Y) ⟶ (onFamilies G).obj (op V) :=
  Pi.lift fun i => F.map (Sigma.ι (fun j => (spec).obj (V.obj j)) i ≫ p).op

private theorem familyPullback_π (p : realizeFamily.obj V ⟶ Y) (i : V.I) :
    familyPullback F p ≫ Pi.π (fun j => (G).obj (V.obj j).unop) i =
      F.map (Sigma.ι (fun j => (spec).obj (V.obj j)) i ≫ p).op :=
  Pi.lift_comp_π _ _

private theorem familyPullback_naturality (k : Y ⟶ Z) (g : V ⟶ W)
    {p : realizeFamily.obj V ⟶ Y} {q : realizeFamily.obj W ⟶ Z}
    (comm : realizeFamily.map g ≫ q = p ≫ k) :
    familyPullback F q ≫ (onFamilies G).map g.op =
      F.map k.op ≫ familyPullback F p := by
  refine Pi.hom_ext (f := fun j => (G).obj (V.obj j).unop) _ _ fun i => ?_
  erw [Category.assoc, onFamilies_map_π, ← Category.assoc, familyPullback_π, Category.assoc,
    familyPullback_π]
  change F.map _ ≫ F.map ((spec).map (g.φ i)).op = _
  erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp,
    ← Category.assoc, ← ι_realizeFamily, Category.assoc, comm, Category.assoc]
  rfl

end Pullback

section Base

/-- Paper: Theorem I.3.2.1.4, p. 84. The cone of pullbacks from the bar
on the base to the products of bars on the affine components. -/
public def baseRows (X : Covered) :
    (Functor.const Δ).obj (BarAffine.diagram.obj (op X.base)) ⟶ rows.obj (op X) where
  app a := familyPullback B (X.cover.augmentation.app (op a))
  naturality a b θ := by
    have he := familyPullback_naturality B (𝟙 X.base.obj) (X.cover.U.map θ.op)
      (p := X.cover.augmentation.app (op b)) (q := X.cover.augmentation.app (op a))
      (X.cover.augmentation.naturality θ.op)
    rw [op_id, (B).map_id] at he
    exact he.symm

/-- These cones are natural over arbitrary base maps, by the augmentation
square of the given morphism of covered schemes. -/
public theorem baseRows_naturality {X Y : Covered} (f : X ⟶ Y) :
    baseRows Y ≫ rows.map f.op =
      (Functor.const Δ).map (BarAffine.diagram.map f.base.op) ≫ baseRows X := by
  refine NatTrans.ext (funext fun a => ?_)
  exact familyPullback_naturality B f.base.hom (f.levels.app (op a))
    (p := X.cover.augmentation.app (op a)) (q := Y.cover.augmentation.app (op a))
    (NatTrans.congr_app f.over (op a))

/-- Paper: Theorem I.3.2.1.4, p. 84. The comparison from the bar on the base
to the common target restricts the cone to the diagonal. -/
@[expose] public def fromBase : baseScheme.op ⋙ BarAffine.diagram ⟶ target where
  app X :=
    { app a := ((baseRows X.unop).app a).app a
      naturality a b θ := by
        let u := baseRows X.unop
        have he : u.app b = u.app a ≫ (rows.obj X).map θ :=
          (Category.id_comp _).symm.trans (u.naturality θ)
        exact ((u.app b).naturality θ).trans
          ((congrArg (· ≫ _) (NatTrans.congr_app he a)).trans (Category.assoc _ _ _)) }
  naturality _ _ f := NatTrans.ext (funext fun a =>
    NatTrans.congr_app (NatTrans.congr_app (baseRows_naturality f.unop).symm a) a)

/-- The structure map of one component to the base scheme. -/
@[expose] public def component (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (spec).obj ((X.cover.U.obj (op a)).obj i) ⟶ X.base.obj :=
  Sigma.ι (fun j => (spec).obj ((X.cover.U.obj (op a)).obj j)) i ≫
    X.cover.augmentation.app (op a)

/-- The projection of the cone to an affine component is pullback of the
whole bar along that component's structure map. -/
@[reassoc] public theorem baseRows_π (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (baseRows X).app a ≫ Pi.π (fun j => affineDiagram.obj ((X.cover.U.obj (op a)).obj j).unop) i =
      (B).map (component X a i).op :=
  familyPullback_π B (X.cover.augmentation.app (op a)) i

/-- Each component pulls the diagonal bar back along its own structure morphism. -/
@[reassoc] public theorem fromBase_π (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (fromBase.app (op X)).app a ≫ targetπ X a i =
      ((B).map (component X a i).op).app a :=
  NatTrans.congr_app (baseRows_π X a i) a

/-- Projecting further to a chain keeps every vertex, postcomposing just
the last vertex's map with the structure morphism of this component. -/
public theorem fromBase_chain (X : Covered) (a : Δ) (i : (X.cover.U.obj (op a)).I)
    (s : AffineBar.Index SmallCharts.U ((spec).obj ((X.cover.U.obj (op a)).obj i)) a) :
    (fromBase.app (op X)).app a ≫ targetπ X a i ≫
        AffineBar.diagonalπ BarAffine.coefficients s =
      AffineBar.diagonalπ BarAffine.coefficients (s.post (component X a i)) := by
  erw [← Category.assoc, fromBase_π]
  exact AffineBar.diagonal_pullback_π BarAffine.coefficients (component X a i) s

end Base

section Normalized

open scoped Simplicial

/-- The remaining normalized map on cochains reads off precisely the chain
over the base obtained by composing with the component augmentation. -/
public theorem normalize_fromBase_chain (X : Covered) (n : ℕ) (i : (X.cover.U.obj (op ⦋n⦌)).I)
    (s : AffineBar.Index SmallCharts.U ((spec).obj ((X.cover.U.obj (op ⦋n⦌)).obj i)) ⦋n⦌)
    (x : normalizedTerm (BarAffine.diagram.obj (op X.base)) n) :
    AffineBar.diagonalπ BarAffine.coefficients s
        (targetπ X ⦋n⦌ i (((normalizeMap (fromBase.app (op X))).f n x).val)) =
      AffineBar.diagonalπ BarAffine.coefficients (s.post (component X ⦋n⦌ i)) x.val := by
  erw [normalizeMap_apply_val]
  exact ConcreteCategory.congr_hom (fromBase_chain X ⦋n⦌ i s) x.val

end Normalized

section Totalization

variable {M : DiscreteModel} (T : Totalization M)

/-- The map from the original cover calculation after algebra totalization. -/
@[expose] public def coverComparison : coverDiagram ⋙ T.total ⟶ target ⋙ T.total :=
  Functor.whiskerRight fromCover T.total

/-- Paper: Theorem I.3.2.1.4, p. 84. The affine bar augmentations give a
natural weak equivalence on the category of covered schemes. -/
public theorem coverComparison_weak :
    diagramEquivalences weakEquivalences _ (coverComparison T) :=
  fun X => (total_weak_iff T (fromCover.app X)).mpr (quasiIso_fromCover X.unop)

/-- The comparison on the exact global functor of the affine agreement. -/
@[expose] public def baseComparison :
    baseScheme.op ⋙ BarAffine.value T ⟶ target ⋙ T.total :=
  Functor.whiskerRight fromBase T.total

/-- Paper: Theorem I.3.2.1.4, p. 84. The remaining descent condition is exactly
that restriction along the cover augmentation, on the joint-kernel
normalizations of the bar and the diagonal of component bars, induce a
quasi-isomorphism for every covered scheme. -/
public theorem baseComparison_weak_iff :
    diagramEquivalences weakEquivalences _ (baseComparison T) ↔
      ∀ X : Covered, QuasiIso (normalizeMap (fromBase.app (op X))) :=
  ⟨fun h X => (total_weak_iff T (fromBase.app (op X))).mp (h (op X)),
    fun h X => (total_weak_iff T (fromBase.app X)).mpr (h X.unop)⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. The cover field of the global model for
the bar value, assuming only that its base comparison is weak. -/
public theorem on_covers (h : diagramEquivalences weakEquivalences _ (baseComparison T)) :
    ∃ (W : Coveredᵒᵖ ⥤ IAlgebra) (l : baseScheme.op ⋙ BarAffine.value T ⟶ W)
      (r : coverDiagram ⋙ T.total ⟶ W),
      diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r :=
  ⟨target ⋙ T.total, baseComparison T, coverComparison T, h, coverComparison_weak T⟩

end Totalization

end Masullo.ADII.Descent.BarCovers
