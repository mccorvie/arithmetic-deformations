module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Naturality
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Masullo.PartI.Chapter3.EtaleDescent.Affine.Imports
import Masullo.PartI.Chapter1.TaylorModel.Reduction

/-! §I.3.2.1. Étale affine hypercovers, products, and their diagonal cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ

/-- Paper: Theorem I.3.2.1.4, p. 84. Realize each level as a disjoint union of
the spectra of its individual smooth integral algebras. -/
@[expose] def realizeFamily : FormalCoproduct.{0} Aff ⥤ Scheme.{0} :=
  (FormalCoproduct.eval _ _).obj (smoothRings.ι.op ⋙ Scheme.Spec)

/-- Paper: Theorem I.3.2.1.4, p. 84. Evaluating a presheaf on a family takes the
product of its values on every component. Maps use the component functions. -/
@[expose] def onFamilies {D : Type*} [Category* D] [HasProducts.{0} D] (F : Sm ⥤ D) :
    (FormalCoproduct.{0} Aff)ᵒᵖ ⥤ D :=
  (FormalCoproduct.evalOp _ _).obj ((opOpEquivalence _).functor ⋙ F)

variable {X : Scheme.{0}}

/-- Paper: Theorem I.3.2.1.4, p. 84. A small étale affine hypercover of X. Every
level is a disjoint union of smooth affines étale over X. In every dimension,
each relative boundary over a test scheme has a filler étale locally at each point. -/
structure AffineHypercover (X : Scheme.{0}) where
  U : SimplicialObject (FormalCoproduct.{0} Aff)
  augmentation : U ⋙ realizeFamily ⟶ (SimplicialObject.const Scheme).obj X
  etale : ∀ n, Etale (augmentation.app (op ⦋n⦌))
  matching : ∀ (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ (U ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ X),
    b ≫ Functor.whiskerRight augmentation (coyoneda.obj (op T)) = SSet.const x →
    ∀ t : T, ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ (U ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary n).ι ≫ s = b ≫ Functor.whiskerLeft (U ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight augmentation (coyoneda.obj (op V)) = SSet.const (p ≫ x)

/-- Paper: Theorem I.3.2.1.4, p. 84. Evaluate the common algebra levelwise on a
hypercover and take the diagonal of the resulting bicosimplicial algebra.
Normalization of this diagonal computes the iterated underlying totalization. -/
@[expose] def diagonal (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    SimplexCategory ⥤ CommAlgCat.{0} Sh :=
  Functor.diag _ ⋙ Functor.uncurry.obj (U.rightOp ⋙ onFamilies commonFunctor)

/-- Paper: Theorem I.3.2.1.4, p. 84. A simplicial map of affine families acts on
both degrees of the diagonal by its coefficient pullbacks. -/
@[expose] def diagonalMap {U V : SimplicialObject (FormalCoproduct.{0} Aff)} (f : U ⟶ V) :
    diagonal V ⟶ diagonal U :=
  Functor.whiskerLeft (Functor.diag _)
    (Functor.uncurry.map (Functor.whiskerRight f.rightOp (onFamilies commonFunctor)))

/-- Paper: Theorem I.3.2.1.4, p. 84. The cochain representative on a hypercover,
using products in each degree even for infinite families. -/
@[expose] def sections (U : AffineHypercover X) := normalize (diagonal U.U)

section Augmentation

local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)
variable {A B : Sm} {V W : FormalCoproduct.{0} Aff}

/-- Paper: Theorem I.3.2.1.4, p. 84. The ring map of the restriction of a
structure morphism to one component of an affine family. -/
def componentMap (A : Sm) {V : FormalCoproduct.{0} Aff}
    (p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)) (i : V.I) :
    A ⟶ (V.obj i).unop :=
  ((spec).preimage (X := V.obj i) (Y := op A) (Sigma.ι (fun j => (spec).obj (V.obj j)) i ≫ p)).unop

/-- The component ring map induces the specified composite of schemes. -/
theorem componentMap_spec (p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)) (i : V.I) :
    Scheme.Spec.map (componentMap A p i).hom.op = Sigma.ι (fun j => (spec).obj (V.obj j)) i ≫ p :=
  (spec).map_preimage (X := V.obj i) (Y := op A) _

/-- A map of families acts on each summand by the indicated component map. -/
theorem ι_realizeFamily (g : V ⟶ W) (i : V.I) :
    Sigma.ι (fun j => (spec).obj (V.obj j)) i ≫ realizeFamily.map g =
      (spec).map (g.φ i) ≫ Sigma.ι (fun j => (spec).obj (W.obj j)) (g.f i) :=
  Sigma.ι_comp_desc _ _

/-- Restriction to a component respects commutative squares, including
squares over a nonidentity affine base map. -/
theorem componentMap_naturality (k : B ⟶ A) (g : V ⟶ W)
    {p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)}
    {q : realizeFamily.obj W ⟶ Scheme.Spec.obj (op B.obj)}
    (hcomm : realizeFamily.map g ≫ q = p ≫ Scheme.Spec.map k.hom.op) (i : V.I) :
    componentMap B q (g.f i) ≫ (g.φ i).unop = k ≫ componentMap A p i := by
  apply Quiver.Hom.op_inj
  apply (spec).map_injective
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  change (spec).map (g.φ i) ≫ Scheme.Spec.map (componentMap B q (g.f i)).hom.op =
    Scheme.Spec.map (componentMap A p i).hom.op ≫ Scheme.Spec.map k.hom.op
  erw [componentMap_spec, componentMap_spec, ← Category.assoc, ← ι_realizeFamily,
    Category.assoc, hcomm, Category.assoc]
  rfl

variable {D : Type*} [Category* D] [HasProducts.{0} D] (F : Sm ⥤ D)

/-- Pullback on a product projects by first selecting the target component,
then applying the coefficient functor to the corresponding ring map. -/
theorem onFamilies_map_π (g : V ⟶ W) (i : V.I) :
    (onFamilies F).map g.op ≫ Pi.π (fun j => F.obj (V.obj j).unop) i =
      Pi.π (fun j => F.obj (W.obj j).unop) (g.f i) ≫ F.map (g.φ i).unop :=
  Pi.lift_comp_π _ _

private def familyPullback (A : Sm) {V : FormalCoproduct.{0} Aff}
    (p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)) :
    F.obj A ⟶ (onFamilies F).obj (op V) :=
  Pi.lift (fun i => F.map (componentMap A p i))

private theorem familyPullback_π
    (p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)) (i : V.I) :
    familyPullback F A p ≫ Pi.π (fun j => F.obj (V.obj j).unop) i =
      F.map (componentMap A p i) :=
  Pi.lift_comp_π _ _

private theorem familyPullback_naturality (k : B ⟶ A) (g : V ⟶ W)
    {p : realizeFamily.obj V ⟶ Scheme.Spec.obj (op A.obj)}
    {q : realizeFamily.obj W ⟶ Scheme.Spec.obj (op B.obj)}
    (hcomm : realizeFamily.map g ≫ q = p ≫ Scheme.Spec.map k.hom.op) :
    familyPullback F B q ≫ (onFamilies F).map g.op = F.map k ≫ familyPullback F A p := by
  refine Pi.hom_ext (f := fun j => F.obj (V.obj j).unop) _ _ fun i => ?_
  erw [Category.assoc, onFamilies_map_π, ← Category.assoc, familyPullback_π, Category.assoc,
    familyPullback_π, ← F.map_comp, ← F.map_comp, componentMap_naturality k g hcomm]

/-- Paper: Theorem I.3.2.1.4, p. 84. The actual augmentation evaluated in any
coefficient functor with products. This applies also to cochains and forms. -/
def augmentFamilies (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    (Functor.const SimplexCategory).obj (F.obj A) ⟶ U.U.rightOp ⋙ onFamilies F where
  app a := familyPullback F A (U.augmentation.app (op a))
  naturality a b u := by
    have he : realizeFamily.map (U.U.map u.op) ≫ U.augmentation.app (op a) =
        U.augmentation.app (op b) ≫ Scheme.Spec.map (𝟙 A : A ⟶ A).hom.op := by
      rw [show Scheme.Spec.map (𝟙 A : A ⟶ A).hom.op = 𝟙 _ from Scheme.Spec.map_id (op A.obj)]
      exact U.augmentation.naturality u.op
    have h := familyPullback_naturality F (𝟙 A) _ he
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm

/-- Every component of the augmented diagram is evaluation on its
structure map, simultaneously in all internal degrees. -/
theorem augmentFamilies_π (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (augmentFamilies F A U).app a ≫ Pi.π (fun j => F.obj ((U.U.obj (op a)).obj j).unop) i =
      F.map (componentMap A (U.augmentation.app (op a)) i) :=
  familyPullback_π F _ _

/-- Naturality for a map of augmented hypercovers over an affine map. -/
theorem augmentFamilies_naturality (k : B ⟶ A)
    {U : AffineHypercover (Scheme.Spec.obj (op A.obj))}
    {T : AffineHypercover (Scheme.Spec.obj (op B.obj))} (g : U.U ⟶ T.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ T.augmentation =
      U.augmentation ≫ (SimplicialObject.const Scheme).map (Scheme.Spec.map k.hom.op)) :
    augmentFamilies F B T ≫ Functor.whiskerRight g.rightOp (onFamilies F) =
      (Functor.const SimplexCategory).map (F.map k) ≫ augmentFamilies F A U := by
  apply NatTrans.ext
  funext a
  exact familyPullback_naturality F k (g.app (op a)) (p := U.augmentation.app (op a))
    (q := T.augmentation.app (op a)) (NatTrans.congr_app hcomm (op a))

/-- Refining over the identity leaves the augmentation unchanged. -/
theorem augmentFamilies_refinement
    {U T : AffineHypercover (Scheme.Spec.obj (op A.obj))} (g : U.U ⟶ T.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ T.augmentation = U.augmentation) :
    augmentFamilies F A T ≫ Functor.whiskerRight g.rightOp (onFamilies F) =
      augmentFamilies F A U := by
  have he : Scheme.Spec.map (𝟙 A : A ⟶ A).hom.op = 𝟙 _ := Scheme.Spec.map_id (op A.obj)
  have h := augmentFamilies_naturality F (𝟙 A) (U := U) (T := T) g (by
    rw [he, CategoryTheory.Functor.map_id, Category.comp_id, hcomm])
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

end Augmentation

section Cover

/-- The degree-zero matching condition implies surjectivity on the base. -/
theorem augmentation_zero_surjective (U : AffineHypercover X) :
    Function.Surjective (U.augmentation.app (op ⦋0⦌)) := by
  intro t
  have h0 : IsInitial (SSet.boundary 0 : SSet) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  let b : (SSet.boundary 0 : SSet) ⟶ (U.U ⋙ realizeFamily ⋙ coyoneda.obj (op X)) := h0.to _
  obtain ⟨V, p, _, ⟨v, hv⟩, s, _, hs⟩ := U.matching X 0 b (𝟙 X) (h0.hom_ext _ _) t
  let g : V ⟶ realizeFamily.obj (U.U.obj (op ⦋0⦌)) := SSet.yonedaEquiv s
  have hg : g ≫ U.augmentation.app (op ⦋0⦌) = p ≫ 𝟙 X := by
    have he := congrArg SSet.yonedaEquiv hs
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at he
    exact he
  rw [Category.comp_id] at hg
  exact ⟨g v, (congrArg (fun f : V ⟶ X => f v) hg).trans hv⟩

/-- Degeneracies propagate surjectivity to every level of a hypercover. -/
theorem augmentation_surjective (U : AffineHypercover X) (a : SimplexCategory) :
    Function.Surjective (U.augmentation.app (op a)) := by
  intro t
  obtain ⟨x, rfl⟩ := augmentation_zero_surjective U t
  let u := (SimplexCategory.const a ⦋0⦌ 0).op
  have he : realizeFamily.map (U.U.map u) ≫ U.augmentation.app (op a) =
      U.augmentation.app (op ⦋0⦌) ≫ 𝟙 X := U.augmentation.naturality u
  erw [Category.comp_id] at he
  exact ⟨realizeFamily.map (U.U.map u) x, congrArg (fun f : realizeFamily.obj (U.U.obj (op ⦋0⦌)) ⟶ X => f x) he⟩

local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)

/-- Restricting any level to a summand gives an étale map to the base. -/
theorem component_etale (U : AffineHypercover X) (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    Etale (Sigma.ι (fun j => (spec).obj ((U.U.obj (op a)).obj j)) i ≫
      U.augmentation.app (op a)) := by
  let V := U.U.obj (op a)
  let F := fun j => (spec).obj (V.obj j)
  let p : ∐ F ⟶ X := U.augmentation.app (op a)
  have : Etale p := U.etale a.len
  exact Etale.etale_comp (Sigma.ι F i) p

/-- A refinement over a fixed base acts on components by étale ring maps. -/
theorem refinement_component_etale {U V : AffineHypercover X} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation)
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    RingHom.Etale ((g.app (op a)).φ i).unop.hom.hom := by
  let u := g.app (op a)
  let p := Sigma.ι (fun j => (spec).obj ((V.U.obj (op a)).obj j)) (u.f i) ≫
    V.augmentation.app (op a)
  have : Etale p := component_etale V a _
  have : Etale ((spec).map (u.φ i) ≫ p) := by
    have he : realizeFamily.map u ≫ V.augmentation.app (op a) = U.augmentation.app (op a) :=
      NatTrans.congr_app hcomm (op a)
    dsimp only [p]
    erw [← Category.assoc, ← ι_realizeFamily, Category.assoc, he]
    exact component_etale U a i
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (Etale.of_comp ((spec).map (u.φ i)) p)

variable (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))

/-- In every simplicial degree the ring maps used by the cone are étale. -/
theorem componentMap_etale (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    RingHom.Etale (componentMap A (U.augmentation.app (op a)) i).hom.hom := by
  have he : Etale (Scheme.Spec.map (componentMap A (U.augmentation.app (op a)) i).hom.op) := by
    rw [componentMap_spec]
    exact component_etale U a i
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp he

/-- The spectra of the component maps in any degree jointly cover the affine base. -/
theorem componentMap_cover (a : SimplexCategory) (t : Scheme.Spec.obj (op A.obj)) :
    ∃ i : (U.U.obj (op a)).I,
      t ∈ Set.range (Scheme.Spec.map (componentMap A (U.augmentation.app (op a)) i).hom.op) := by
  obtain ⟨x, rfl⟩ := augmentation_surjective U a t
  let V := U.U.obj (op a)
  let F := fun j => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj j)
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk F).surjective x
  refine ⟨i, ?_⟩
  rw [componentMap_spec]
  exact ⟨y, congrArg (fun z => U.augmentation.app (op a) z)
    ((sigmaMk_mk F i y).symm.trans hy)⟩

end Cover

section DiagonalAugmentation

variable {A B : Sm} {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

/-- Paper: Theorem I.3.2.1.4, p. 84. The augmentation to the bicosimplicial
diagram of common algebras, before restricting to the diagonal. -/
@[expose] def affineAugmentation (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    (Functor.const SimplexCategory).obj (common A) ⟶ U.U.rightOp ⋙ onFamilies commonFunctor :=
  augmentFamilies commonFunctor A U

/-- Paper: Theorem I.3.2.1.4, p. 84. Component equations for the algebra cone,
with the same ring map in every internal degree. -/
theorem affineAugmentation_component (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    let V := U.U.obj (op a)
    let inc := Sigma.ι (fun j => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj j)) i
    ∃ f : A ⟶ (V.obj i).unop, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
      (affineAugmentation A U).app a ≫ Pi.π (fun j => common (V.obj j).unop) i = commonMap f :=
  ⟨componentMap A (U.augmentation.app (op a)) i, componentMap_spec _ _,
    augmentFamilies_π commonFunctor U a i⟩

/-- The algebra cone commutes with refinement over a fixed affine. -/
theorem affineAugmentation_refinement
    {U V : AffineHypercover (Scheme.Spec.obj (op A.obj))} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation) :
    affineAugmentation A V ≫ Functor.whiskerRight g.rightOp (onFamilies commonFunctor) =
      affineAugmentation A U :=
  augmentFamilies_refinement commonFunctor g hcomm

/-- Restrict an augmented bicosimplicial diagram to its diagonal. -/
@[expose] def restrictDiagonal {C : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (aug : (Functor.const SimplexCategory).obj C ⟶ U.rightOp ⋙ onFamilies commonFunctor) :
    C ⟶ diagonal U where
  app a := (aug.app a).app a
  naturality a b u := by
    have he : aug.app b = aug.app a ≫ (U.rightOp ⋙ onFamilies commonFunctor).map u :=
      (Category.id_comp _).symm.trans (aug.naturality u)
    exact ((aug.app b).naturality u).trans
      ((congrArg (· ≫ _) (NatTrans.congr_app he a)).trans (Category.assoc _ _ _))

/-- Restriction to the diagonal carries the map of cones to the actual
diagonal pullback. -/
theorem restrictDiagonal_comp {C : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (aug : (Functor.const SimplexCategory).obj C ⟶ V.rightOp ⋙ onFamilies commonFunctor)
    (g : U ⟶ V) :
    restrictDiagonal (aug ≫ Functor.whiskerRight g.rightOp (onFamilies commonFunctor)) =
      restrictDiagonal aug ≫ diagonalMap g := by
  exact NatTrans.ext (funext fun _ => rfl)

/-- A diagonal pullback projects to the selected component map evaluated
in the diagonal degree. -/
theorem diagonalMap_component (g : U ⟶ V) (a : SimplexCategory) (i : (U.obj (op a)).I) :
    (diagonalMap g).app a ≫ (Pi.π (fun j => common ((U.obj (op a)).obj j).unop) i).app a =
      (Pi.π (fun j => common ((V.obj (op a)).obj j).unop) ((g.app (op a)).f i)).app a ≫
        (commonMap ((g.app (op a)).φ i).unop).app a :=
  NatTrans.congr_app (onFamilies_map_π commonFunctor (g.app (op a)) i) a

/-- Paper: Theorem I.3.2.1.4, p. 84. The affine augmentation on the diagonal. -/
@[expose] def diagonalAugmentation (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) : common A ⟶ diagonal U.U :=
  restrictDiagonal (affineAugmentation A U)

/-- Paper: Theorem I.3.2.1.4, p. 84. The ring maps in the cone give exactly
the component equations on its diagonal. -/
theorem diagonalAugmentation_component (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    let B := ((U.U.obj (op a)).obj i).unop
    let inc := Sigma.ι (fun k => (smoothRings.ι.op ⋙ Scheme.Spec).obj ((U.U.obj (op a)).obj k)) i
    let π := Pi.π (fun k => common (((U.U.obj (op a)).obj k).unop)) i
    ∃ f : A ⟶ B, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
      (diagonalAugmentation A U).app a ≫ π.app a = (commonMap f).app a := by
  obtain ⟨f, hf, he⟩ := affineAugmentation_component A U a i
  exact ⟨f, hf, NatTrans.congr_app he a⟩

/-- Naturality of the diagonal for arbitrary affine base maps. -/
theorem diagonalAugmentation_naturality (k : B ⟶ A)
    {U : AffineHypercover (Scheme.Spec.obj (op A.obj))}
    {V : AffineHypercover (Scheme.Spec.obj (op B.obj))} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation =
      U.augmentation ≫ (SimplicialObject.const Scheme).map (Scheme.Spec.map k.hom.op)) :
    diagonalAugmentation B V ≫ diagonalMap g = commonMap k ≫ diagonalAugmentation A U := by
  have h := augmentFamilies_naturality commonFunctor k g hcomm
  exact NatTrans.ext (funext fun a => NatTrans.congr_app (NatTrans.congr_app h a) a)

/-- Refinement preserves the specified diagonal augmentation. -/
theorem diagonalAugmentation_refinement
    {U V : AffineHypercover (Scheme.Spec.obj (op A.obj))} (g : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation) :
    diagonalAugmentation A V ≫ diagonalMap g = diagonalAugmentation A U :=
  (restrictDiagonal_comp (affineAugmentation A V) g).symm.trans
    (congrArg restrictDiagonal (affineAugmentation_refinement g hcomm))

end DiagonalAugmentation

section Products

variable {I : Type}

/-- An underlying-set functor preserving products identifies each product
with the ordinary space of dependent tuples by its given projections. -/
private theorem product_bijective {C : Type*} [Category* C] (F : C ⥤ Type)
    (D : I → C) [HasProduct D] [PreservesLimit (Discrete.functor D) F] :
    Function.Bijective (fun x : F.obj (∏ᶜ D) => fun i => F.map (Pi.π D i) x) := by
  let e := PreservesProduct.iso F D ≪≫ Types.productIso (fun i => F.obj (D i))
  have he : (fun x : F.obj (∏ᶜ D) => fun i => F.map (Pi.π D i) x) = e.toEquiv := by
    funext x i
    exact (ConcreteCategory.congr_hom (piComparison_comp_π F D i) x).symm
  rw [he]
  exact e.toEquiv.bijective

private theorem algebra_product_bijective (D : I → SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (a : SimplexCategory) :
    Function.Bijective (fun x : (∏ᶜ D).obj a => fun i => (Pi.π D i).app a x) := by
  let : PreservesLimits (forget (CommAlgCat.{0} Sh)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  exact product_bijective ((evaluation _ _).obj a ⋙ forget (CommAlgCat.{0} Sh)) D

private theorem product_mem_normalizedTerm (D : I → (SimplexCategory ⥤ CommAlgCat.{0} Sh)) (n : ℕ)
    (x : (∏ᶜ D).obj ⦋n⦌)
    (hx : ∀ i, (Pi.π D i).app ⦋n⦌ x ∈ normalizedTerm (D i) n) :
    x ∈ normalizedTerm (∏ᶜ D) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker,
      AlgHom.toLinearMap_apply] at hx ⊢
    intro k
    apply (algebra_product_bijective D ⦋n⦌).1
    funext i
    exact (ConcreteCategory.congr_hom ((Pi.π D i).naturality (SimplexCategory.σ k)) x).trans
      ((hx i k).trans (map_zero ((Pi.π D i).app ⦋n⦌).hom).symm)

/-- Paper: Theorem I.3.2.1.4, p. 84. Any comparison given by degreewise
algebra projections is an isomorphism from the normalization of the product
to the product of normalized complexes, for arbitrary small families. -/
theorem normalized_product_isIso (D : I → SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (p : Affine.normalize (∏ᶜ D) ⟶ ∏ᶜ fun i => Affine.normalize (D i))
    (hp : ∀ i n (x : normalizedTerm (∏ᶜ D) n),
      ((p ≫ Pi.π (fun i => Affine.normalize (D i)) i).f n x).val = (Pi.π D i).app ⦋n⦌ x.val) :
    IsIso p := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let F := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℕ) n ⋙ forget (ModuleCat.{0} Sh)
  have h := product_bijective F (fun i => Affine.normalize (D i))
  apply (ConcreteCategory.isIso_iff_bijective _).2
  apply (h.of_comp_iff' _).mp
  change Function.Bijective (fun x : (Affine.normalize (∏ᶜ D)).X n =>
    fun i => (p ≫ Pi.π (fun j => Affine.normalize (D j)) i).f n x)
  constructor
  · intro x y he
    apply Subtype.ext
    apply (algebra_product_bijective D ⦋n⦌).1
    funext i
    exact (hp i n x).symm.trans ((congrArg Subtype.val (congrFun he i)).trans (hp i n y))
  · intro y
    obtain ⟨x, hx⟩ := (algebra_product_bijective D ⦋n⦌).2 (fun i => (y i).val)
    have hm := product_mem_normalizedTerm D n x fun i =>
      (congrArg (fun z => z ∈ normalizedTerm (D i) n) (congrFun hx i)).mpr (y i).property
    exact ⟨⟨x, hm⟩, funext fun i => Subtype.ext ((hp i n ⟨x, hm⟩).trans (congrFun hx i))⟩

/-- The normalization of a product has an isomorphism to the product
of normalizations inducing the indicated projections on coefficients. -/
theorem exists_normalizedProductIso (D : I → SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    ∃ e : Affine.normalize (∏ᶜ D) ≅ ∏ᶜ fun i => Affine.normalize (D i),
      ∀ i n (x : normalizedTerm (∏ᶜ D) n),
        ((e.hom ≫ Pi.π (fun i => Affine.normalize (D i)) i).f n x).val =
          (Pi.π D i).app ⦋n⦌ x.val := by
  choose p hp using fun i => (exists_normalizeMap (Pi.π D i)).exists
  let g : Affine.normalize (∏ᶜ D) ⟶ ∏ᶜ fun i => Affine.normalize (D i) := Pi.lift p
  have hg (i : I) (n : ℕ) (x : normalizedTerm (∏ᶜ D) n) :
      ((g ≫ Pi.π (fun i => Affine.normalize (D i)) i).f n x).val =
        (Pi.π D i).app ⦋n⦌ x.val := by
    rw [show g ≫ Pi.π (fun i => Affine.normalize (D i)) i = p i from Pi.lift_comp_π p i]
    exact hp i n x
  have := normalized_product_isIso D g hg
  exact ⟨asIso g, hg⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. The parameter remains regular on the
diagonal in each degree, even when the family is infinite. -/
theorem diagonal_h_regular (U : SimplicialObject (FormalCoproduct.{0} Aff)) (n : ℕ) :
    IsSMulRegular ((diagonal U).obj ⦋n⦌) (algebraMap S Sh h) := by
  let D := fun i => common ((U.obj (op ⦋n⦌)).obj i).unop
  intro x y hxy
  apply (algebra_product_bijective D ⦋n⦌).1
  funext i
  apply common_h_regular
  let g := ((Pi.π D i).app ⦋n⦌).hom.toLinearMap
  exact (g.map_smul _ x).symm.trans ((congrArg g hxy).trans (g.map_smul _ y))

/-- In particular multiplication by the parameter is injective on the
normalized terms of the hypercover complex. -/
theorem sections_h_regular (U : AffineHypercover X) (n : ℕ) :
    IsSMulRegular ((sections U).X n) (algebraMap S Sh h) := by
  intro x y he
  exact Subtype.ext (diagonal_h_regular U.U n (congrArg Subtype.val he))

end Products

section Canonical

variable {A : Sm}

/-- Faithfulness of Spec fixes the component ring map uniquely. -/
private theorem spec_injective {B : Sm} {f g : A ⟶ B}
    (h : Scheme.Spec.map f.hom.op = Scheme.Spec.map g.hom.op) : f = g :=
  Quiver.Hom.op_inj ((smoothRings.ι.op ⋙ Scheme.Spec).map_injective
    (X := op B) (Y := op A) h)

/-- The component equations in the algebra cone determine the entire
augmentation, before any passage to cochains. -/
theorem affineAugmentation_unique (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (aug : (Functor.const SimplexCategory).obj (common A) ⟶ U.U.rightOp ⋙ onFamilies commonFunctor)
    (h : ∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
      let V := U.U.obj (op a)
      let inc := Sigma.ι (fun j => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj j)) i
      ∃ f : A ⟶ (V.obj i).unop, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
        aug.app a ≫ Pi.π (fun j => common (V.obj j).unop) i = commonMap f) :
    aug = affineAugmentation A U := by
  apply NatTrans.ext
  funext a
  refine Pi.hom_ext (f := fun i => common ((U.U.obj (op a)).obj i).unop) _ _ fun i => ?_
  obtain ⟨f, hf, ef⟩ := h a i
  obtain ⟨g, hg, eg⟩ := affineAugmentation_component A U a i
  exact ef.trans ((congrArg commonMap (spec_injective (hf.trans hg.symm))).trans eg.symm)

/-- The diagonal equations alone still determine the map, since products
of cosimplicial algebras are evaluated pointwise. -/
theorem diagonalAugmentation_unique (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (η : common A ⟶ diagonal U.U)
    (h : ∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        let B := ((U.U.obj (op a)).obj i).unop
        let inc := Sigma.ι (fun k => (smoothRings.ι.op ⋙ Scheme.Spec).obj ((U.U.obj (op a)).obj k)) i
        let π := Pi.π (fun k => common (((U.U.obj (op a)).obj k).unop)) i
        ∃ f : A ⟶ B, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
          η.app a ≫ π.app a = (commonMap f).app a) :
    η = diagonalAugmentation A U := by
  apply NatTrans.ext
  funext a
  let D := fun i => common ((U.U.obj (op a)).obj i).unop
  refine Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit
    ((evaluation _ _).obj a) D) _ _ fun i => ?_
  obtain ⟨f, hf, ef⟩ := h a i
  obtain ⟨g, hg, eg⟩ := diagonalAugmentation_component A U a i
  exact ef.trans ((congrArg (fun k => (commonMap k).app a)
    (spec_injective (hf.trans hg.symm))).trans eg.symm)

/-- Paper: Theorem I.3.2.1.4, p. 84. The existential formulation of affine
hyperdescent reduces exactly to the normalized canonical map. -/
theorem affine_hyperdescent_iff (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    (∃ η : common A ⟶ diagonal U.U, QuasiIso (normalizeMap η) ∧
      ∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        let B := ((U.U.obj (op a)).obj i).unop
        let inc := Sigma.ι (fun k => (smoothRings.ι.op ⋙ Scheme.Spec).obj ((U.U.obj (op a)).obj k)) i
        let π := Pi.π (fun k => common (((U.U.obj (op a)).obj k).unop)) i
        ∃ f : A ⟶ B, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
          η.app a ≫ π.app a = (commonMap f).app a) ↔
    QuasiIso (normalizeMap (diagonalAugmentation A U)) := by
  constructor
  · rintro ⟨η, hη, h⟩
    rwa [← diagonalAugmentation_unique U η h]
  · exact fun h => ⟨_, h, diagonalAugmentation_component A U⟩

/-- Over an affine base, two augmentation quasi-isomorphisms already
give refinement by cancellation. -/
theorem refinement_of_augmentations
    {U V : AffineHypercover (Scheme.Spec.obj (op A.obj))} (f : U.U ⟶ V.U)
    (hcomm : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hU : QuasiIso (normalizeMap (diagonalAugmentation A U)))
    (hV : QuasiIso (normalizeMap (diagonalAugmentation A V))) :
    QuasiIso (normalizeMap (diagonalMap f)) := by
  have : QuasiIso (normalizeMap (diagonalAugmentation A V) ≫ normalizeMap (diagonalMap f)) := by
    rw [← normalizeMap_comp, diagonalAugmentation_refinement f hcomm]
    exact hU
  exact quasiIso_of_comp_left (normalizeMap (diagonalAugmentation A V)) _

end Canonical

section Specialization

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Ih" => Ideal.span {algebraMap S Sh h}
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) (ComplexShape.up ℕ)

/-- Paper: Theorem I.3.2.1.4, p. 84. On the affine base it suffices to prove
additive descent after ordinary reduction of the canonical cochain map,
once completeness of the base and diagonal is known. -/
theorem diagonalAugmentation_quasiIso_of_reduction (A : Sm)
    (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (hcA : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((cochains.obj A).extend ComplexShape.embeddingUpNat)))
    (hcU : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections U).extend ComplexShape.embeddingUpNat)))
    (hr : QuasiIso ((red).map (normalizeMap (diagonalAugmentation A U)))) :
    QuasiIso (normalizeMap (diagonalAugmentation A U)) := by
  refine quasiIso_of_regular_reduction completedBaseAug (algebraMap S Sh h)
    specialFibre_quotient.1 specialFibre_quotient.2 _ ?_ (sections_h_regular U) hcA hcU hr
  intro n x y he
  exact Subtype.ext (common_h_regular A n (congrArg Subtype.val he))

/-- Paper: Theorem I.3.2.1.4, p. 84. The analogous reduction for refinement
works for arbitrary bases, without an affine augmentation on the base. -/
theorem refinement_of_reduction {U V : AffineHypercover X} (f : U.U ⟶ V.U)
    (hcU : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections U).extend ComplexShape.embeddingUpNat)))
    (hcV : IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((sections V).extend ComplexShape.embeddingUpNat)))
    (hr : QuasiIso ((red).map (normalizeMap (diagonalMap f)))) :
    QuasiIso (normalizeMap (diagonalMap f)) :=
  quasiIso_of_regular_reduction completedBaseAug (algebraMap S Sh h)
    specialFibre_quotient.1 specialFibre_quotient.2 _ (sections_h_regular V)
    (sections_h_regular U) hcV hcU hr

end Specialization

section Singleton

variable (A : Sm)

private def singleLevel : FormalCoproduct.{0} Aff := ⟨PUnit, fun _ => op A⟩

private def singleSchemeIso : realizeFamily.obj (singleLevel A) ≅ Scheme.Spec.obj (op A.obj) :=
  coproductUniqueIso (fun _ : PUnit => Scheme.Spec.obj (op A.obj))

private theorem singleSchemeIso_ι (i : PUnit) :
    Sigma.ι (fun _ : PUnit => Scheme.Spec.obj (op A.obj)) i ≫ (singleSchemeIso A).hom = 𝟙 _ := by
  exact (ι_coproductUniqueIso_hom (fun _ : PUnit => Scheme.Spec.obj (op A.obj)) i).trans
    (eqToHom_refl _ _)

private def singleAugmentation :
    (SimplicialObject.const _).obj (singleLevel A) ⋙ realizeFamily ⟶
      (SimplicialObject.const Scheme).obj (Scheme.Spec.obj (op A.obj)) where
  app _ := (singleSchemeIso A).hom
  naturality _ _ _ := by
    change realizeFamily.map (𝟙 (singleLevel A)) ≫ _ = _ ≫ 𝟙 _
    rw [realizeFamily.map_id, Category.id_comp, Category.comp_id]

/-- Paper: Theorem I.3.2.1.4, p. 84. The identity hypercover of an affine,
realized by a singleton formal coproduct in every degree. -/
def singletonHypercover : AffineHypercover (Scheme.Spec.obj (op A.obj)) where
  U := (SimplicialObject.const _).obj (singleLevel A)
  augmentation := singleAugmentation A
  etale _ := by
    change Etale (singleSchemeIso A).hom
    infer_instance
  matching T n b x hb t := by
    have : IsIso (singleAugmentation A) := by
      apply +allowSynthFailures NatIso.isIso_of_isIso_app
      intro a
      exact inferInstanceAs (IsIso (singleSchemeIso A).hom)
    let α := Functor.whiskerRight (singleAugmentation A) (coyoneda.obj (op T))
    let s : Δ[n] ⟶ _ := SSet.const x ≫ inv α
    refine ⟨T, 𝟙 T, inferInstance, ⟨t, rfl⟩, s, ?_, ?_⟩
    · erw [op_id, coyoneda.map_id, Functor.whiskerLeft_id', Category.comp_id]
      rw [← cancel_mono α, Category.assoc]
      simp only [s, Category.assoc, IsIso.inv_hom_id, Category.comp_id, SSet.comp_const]
      exact hb.symm
    · rw [Category.id_comp]
      exact (Category.assoc _ _ α).trans (by rw [IsIso.inv_hom_id, Category.comp_id])

private theorem singleLevel_augmentation_iso (a : SimplexCategory) :
    IsIso ((affineAugmentation A (singletonHypercover A)).app a) := by
  let e := productUniqueIso (fun _ : PUnit => common A)
  obtain ⟨f, hf, he⟩ := affineAugmentation_component A (singletonHypercover A) a (default : PUnit)
  have hid : f = 𝟙 A := by
    apply Quiver.Hom.op_inj
    apply (smoothRings.ι.op ⋙ Scheme.Spec).map_injective
    exact hf.trans ((singleSchemeIso_ι A default).trans (Scheme.Spec.map_id (op A.obj)).symm)
  have he' : (affineAugmentation A (singletonHypercover A)).app a ≫ e.hom = 𝟙 _ :=
    he.trans ((congrArg commonMap hid).trans (commonMap_id A))
  erw [← isIso_comp_right_iff _ e.hom, he']
  infer_instance

/-- The affine augmentation on the identity hypercover is an isomorphism
already on cosimplicial algebras. -/
theorem diagonalAugmentation_singleton_isIso :
    IsIso (diagonalAugmentation A (singletonHypercover A)) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro a
  have := singleLevel_augmentation_iso A a
  exact inferInstanceAs (IsIso (((affineAugmentation A (singletonHypercover A)).app a).app a))

variable (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))

private def toSingleLevel (a : SimplexCategoryᵒᵖ) : U.U.obj a ⟶ singleLevel A :=
  ⟨fun _ => PUnit.unit, fun i => (componentMap A (U.augmentation.app a) i).op⟩

private theorem toSingleLevel_naturality {a b : SimplexCategoryᵒᵖ} (u : a ⟶ b) :
    U.U.map u ≫ toSingleLevel A U b = toSingleLevel A U a := by
  refine FormalCoproduct.hom_ext ?_ ?_
  · rfl
  intro i
  have hcomm : realizeFamily.map (U.U.map u) ≫ U.augmentation.app b =
      U.augmentation.app a ≫ Scheme.Spec.map (𝟙 A : A ⟶ A).hom.op := by
    rw [show Scheme.Spec.map (𝟙 A : A ⟶ A).hom.op = 𝟙 _ from Scheme.Spec.map_id (op A.obj)]
    exact U.augmentation.naturality u
  have h := componentMap_naturality (𝟙 A) _ hcomm i
  rw [Category.id_comp] at h
  erw [eqToHom_refl, Category.comp_id]
  exact congrArg Quiver.Hom.op h

/-- The actual structure maps define a simplicial refinement to the
singleton cover of the affine base. -/
def toSingleton : U.U ⟶ (singletonHypercover A).U where
  app a := toSingleLevel A U a
  naturality _ _ u := (toSingleLevel_naturality A U u).trans (Category.comp_id _).symm

/-- The refinement to the singleton cover lies over the identity
on the base, by the component equations for Spec. -/
theorem toSingleton_over :
    Functor.whiskerRight (toSingleton A U) realizeFamily ≫ (singletonHypercover A).augmentation =
      U.augmentation := by
  apply NatTrans.ext
  funext a
  let V := U.U.obj a
  refine Sigma.hom_ext (f := fun i => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj i)) _ _
    fun i => ?_
  change _ ≫ realizeFamily.map (toSingleLevel A U a) ≫ (singleSchemeIso A).hom = _
  erw [← Category.assoc, ι_realizeFamily, Category.assoc]
  exact (congrArg (_ ≫ ·) (singleSchemeIso_ι A PUnit.unit)).trans
    ((Category.comp_id _).trans (componentMap_spec _ _))

/-- Paper: Theorem I.3.2.1.4, p. 84. The normalized augmentation is the
pullback to the given cover from the identity hypercover, up to the
singleton product isomorphism. -/
theorem diagonalAugmentation_quasiIso_iff_singleton :
    QuasiIso (normalizeMap (diagonalAugmentation A U)) ↔
      QuasiIso (normalizeMap (diagonalMap (toSingleton A U))) := by
  have := diagonalAugmentation_singleton_isIso A
  have hi : IsIso (normalizeMap (diagonalAugmentation A (singletonHypercover A))) :=
    normalization.map_isIso _
  rw [← diagonalAugmentation_refinement (toSingleton A U) (toSingleton_over A U),
    normalizeMap_comp, quasiIso_iff_comp_left]

end Singleton

section Point

local notation "ZSpec" => Scheme.Spec.obj (op (CommRingCat.of ℤ))
local notation "copies(" I ")" => (∐ (fun _ : I => ZSpec))

private def pointRing : Sm :=
  ⟨CommRingCat.of ℤ, show Algebra.Smooth ℤ ℤ from ⟨inferInstance, inferInstance⟩⟩

private def pointFamily (I : Type) : FormalCoproduct.{0} Aff :=
  ⟨I, fun _ => op pointRing⟩

private def pointFamilyMap {I J : Type} (f : I → J) : pointFamily I ⟶ pointFamily J :=
  ⟨f, fun _ => 𝟙 _⟩

private def pointSimplices : SimplicialObject (FormalCoproduct.{0} Aff) where
  obj a := pointFamily (Fin (a.unop.len + 1) → Fin 2)
  map u := pointFamilyMap (fun t => t ∘ u.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := by
    apply FormalCoproduct.hom_ext rfl
    intro
    change (𝟙 (op pointRing) ≫ 𝟙 _) ≫ eqToHom (rfl : op pointRing = op pointRing) = 𝟙 _
    simp only [eqToHom_refl, Category.comp_id]

private theorem pointFamilyMap_inclusion {I J : Type} (f : I → J) (i : I) :
    Sigma.ι (fun _ : I => ZSpec) i ≫ realizeFamily.map (pointFamilyMap f) =
      Sigma.ι (fun _ : J => ZSpec) (f i) := by
  trans (smoothRings.ι.op ⋙ Scheme.Spec).map (𝟙 (op pointRing)) ≫
    Sigma.ι (fun _ : J => ZSpec) (f i)
  · exact Sigma.ι_comp_desc _ _
  · exact (congrArg (· ≫ Sigma.ι (fun _ : J => ZSpec) (f i))
      ((smoothRings.ι.op ⋙ Scheme.Spec).map_id (op pointRing))).trans (Category.id_comp _)

private def pointAugmentation :
    pointSimplices ⋙ realizeFamily ⟶ (SimplicialObject.const Scheme).obj ZSpec where
  app _ := specZIsTerminal.from _
  naturality _ _ _ := specZIsTerminal.hom_ext _ _

private theorem pointAugmentation_etale (n : ℕ) :
    Etale (pointAugmentation.app (op ⦋n⦌)) := by
  have h : pointAugmentation.app (op ⦋n⦌) =
      Sigma.desc (fun _ : Fin (n + 1) → Fin 2 => 𝟙 ZSpec) :=
    specZIsTerminal.hom_ext _ _
  rw [h]
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0}) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ => inferInstance)

-- A finite family of maps to disjoint unions of the terminal scheme is
-- componentwise constant in a common open neighborhood of each point.
private theorem point_locally_constant {T : Scheme.{0}} {J : Type} [Finite J] {I : J → Type}
    (f : ∀ j, T ⟶ copies(I j)) (t : T) :
    ∃ (O : T.Opens) (_ : t ∈ O) (i : ∀ j, I j),
      ∀ j, O.ι ≫ f j = specZIsTerminal.from (O : Scheme) ≫ Sigma.ι (fun _ : I j => ZSpec) (i j) := by
  classical
  have h (j : J) : ∃ i : I j, f j t ∈ Set.range (Sigma.ι (fun _ : I j => ZSpec) i) := by
    obtain ⟨⟨i, x⟩, hx⟩ := (sigmaMk (fun _ : I j => ZSpec)).surjective (f j t)
    exact ⟨i, x, (sigmaMk_mk _ _ _).symm.trans hx⟩
  choose i hi using h
  let W (j : J) : T.Opens := (f j) ⁻¹ᵁ (Sigma.ι (fun _ : I j => ZSpec) (i j)).opensRange
  let O : T.Opens := ⨅ j, W j
  have ht : t ∈ O := by
    change t ∈ (O : Set T)
    simp only [O, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hi
  refine ⟨O, ht, i, fun j => ?_⟩
  let inc := Sigma.ι (fun _ : I j => ZSpec) (i j)
  have hsub : Set.range (O.ι ≫ f j) ⊆ Set.range inc := by
    rintro _ ⟨x, rfl⟩
    have hx : O.ι x ∈ (O : Set T) := Scheme.Opens.range_ι O ▸ ⟨x, rfl⟩
    exact (iInf_le W j) hx
  have hfac := IsOpenImmersion.lift_fac inc (O.ι ≫ f j) hsub
  have hterm := specZIsTerminal.hom_ext (IsOpenImmersion.lift inc (O.ι ≫ f j) hsub)
    (specZIsTerminal.from (O : Scheme))
  rw [hterm] at hfac
  exact hfac.symm

private theorem point_inclusion_label {T : Scheme.{0}} (t : T) {I : Type} {i j : I}
    (e : specZIsTerminal.from T ≫ Sigma.ι (fun _ : I => ZSpec) i =
      specZIsTerminal.from T ≫ Sigma.ι (fun _ : I => ZSpec) j) : i = j := by
  have h := congrArg (fun f : T ⟶ copies(I) => f t) e
  have hs := (sigmaι_eq_iff (fun _ : I => ZSpec) i j _ _).mp h
  exact congrArg Sigma.fst hs

private theorem pointSimplices_vertices {a : SimplexCategory} {T : Scheme.{0}}
    {f g : T ⟶ realizeFamily.obj (pointSimplices.obj (op a))}
    (e : ∀ j : Fin (a.len + 1),
      f ≫ realizeFamily.map (pointSimplices.map (SimplexCategory.const ⦋0⦌ a j).op) =
        g ≫ realizeFamily.map (pointSimplices.map (SimplexCategory.const ⦋0⦌ a j).op)) :
    f = g := by
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨O, ht, i, hi⟩ := point_locally_constant (fun b : Bool => if b then f else g) t
  have hf : O.ι ≫ f = specZIsTerminal.from (O : Scheme) ≫
      Sigma.ι (fun _ : Fin (a.len + 1) → Fin 2 => ZSpec) (i true) := by
    exact hi true
  have hg : O.ι ≫ g = specZIsTerminal.from (O : Scheme) ≫
      Sigma.ι (fun _ : Fin (a.len + 1) → Fin 2 => ZSpec) (i false) := by
    exact hi false
  refine ⟨O, ht, ?_⟩
  have hlabels : i true = i false := by
    funext j
    let v := realizeFamily.map (pointSimplices.map (SimplexCategory.const ⦋0⦌ a j).op)
    have h := congrArg (O.ι ≫ ·) (e j)
    have h' : (O.ι ≫ f) ≫ v = (O.ι ≫ g) ≫ v :=
      (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
    have hh : ∀ b : Bool, (specZIsTerminal.from (O : Scheme) ≫
        Sigma.ι (fun _ : Fin (a.len + 1) → Fin 2 => ZSpec) (i b)) ≫ v =
        specZIsTerminal.from (O : Scheme) ≫ Sigma.ι (fun _ : Fin 1 → Fin 2 => ZSpec)
          (fun _ : Fin 1 => i b j) := by
      intro b
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (pointFamilyMap_inclusion (fun z : Fin (a.len + 1) → Fin 2 =>
          z ∘ (SimplexCategory.const ⦋0⦌ a j).toOrderHom) (i b)))
    have h'' := (hh true).symm.trans ((congrArg (· ≫ v) hf).symm.trans
      (h'.trans ((congrArg (· ≫ v) hg).trans (hh false))))
    obtain ⟨t', -⟩ := (show t ∈ Set.range O.ι from by rwa [Scheme.Opens.range_ι])
    exact congrFun (point_inclusion_label t' h'') 0
  exact hf.trans ((congrArg (fun k => specZIsTerminal.from (O : Scheme) ≫
    Sigma.ι (fun _ : Fin (a.len + 1) → Fin 2 => ZSpec) k)
    hlabels).trans hg.symm)

local notation "tests(" T ")" => (pointSimplices ⋙ realizeFamily ⋙ coyoneda.obj (op T))

private def boundaryVertex {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    (SSet.boundary n : SSet).obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ j), by
    rw [SSet.boundary_obj_eq_univ 0 n hn]
    exact Set.mem_univ _⟩

private theorem point_fill_boundary {T V : Scheme.{0}} (p : V ⟶ T) {n : ℕ} (hn : 0 < n)
    (b : (SSet.boundary n : SSet) ⟶ tests(T)) (i : Fin (n + 1) → Fin 2)
    (hi : ∀ j, p ≫ b.app (op ⦋0⦌) (boundaryVertex hn j) =
      specZIsTerminal.from V ≫ Sigma.ι (fun _ : Fin 1 → Fin 2 => ZSpec) (fun _ => i j)) :
    (SSet.boundary n).ι ≫ (SSet.yonedaEquiv.symm
      (specZIsTerminal.from V ≫ Sigma.ι (fun _ : Fin (n + 1) → Fin 2 => ZSpec) i) :
        Δ[n] ⟶ tests(V)) =
      b ≫ Functor.whiskerLeft (pointSimplices ⋙ realizeFamily) (coyoneda.map p.op) := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro y
  let u : a.unop ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv y.val
  let f : V ⟶ realizeFamily.obj (pointSimplices.obj (op ⦋n⦌)) :=
    specZIsTerminal.from V ≫ Sigma.ι (fun _ : Fin (n + 1) → Fin 2 => ZSpec) i
  change f ≫ realizeFamily.map (pointSimplices.map u.op) = p ≫ b.app a y
  apply pointSimplices_vertices (a := a.unop)
  intro j
  let v := SimplexCategory.const ⦋0⦌ a.unop j
  have hcomp : v ≫ u = SimplexCategory.const ⦋0⦌ ⦋n⦌ (u.toOrderHom j) :=
    SimplexCategory.const_comp _ _ _
  have hy : (SSet.boundary n : SSet).map v.op y = boundaryVertex hn (u.toOrderHom j) := by
    apply Subtype.ext
    exact congrArg SSet.stdSimplex.objEquiv.symm hcomp
  have hb := b.naturality_apply v.op y
  change b.app (op ⦋0⦌) ((SSet.boundary n : SSet).map v.op y) =
    b.app a y ≫ realizeFamily.map (pointSimplices.map v.op) at hb
  rw [hy] at hb
  have hmap : (f ≫ realizeFamily.map (pointSimplices.map u.op)) ≫
      realizeFamily.map (pointSimplices.map v.op) =
        f ≫ realizeFamily.map (pointSimplices.map (v ≫ u).op) := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have he : f ≫ realizeFamily.map (pointSimplices.map (v ≫ u).op) =
      p ≫ b.app (op ⦋0⦌) (boundaryVertex hn (u.toOrderHom j)) := by
    rw [hcomp]
    refine (Category.assoc _ _ _).trans ((congrArg
      (fun g => specZIsTerminal.from V ≫ g) (pointFamilyMap_inclusion
      (fun z : Fin (n + 1) → Fin 2 =>
        z ∘ (SimplexCategory.const ⦋0⦌ ⦋n⦌ (u.toOrderHom j)).toOrderHom) i)).trans ?_)
    exact (hi (u.toOrderHom j)).symm
  exact hmap.trans (he.trans ((congrArg (p ≫ ·) hb).trans (Category.assoc _ _ _).symm))

private theorem point_filler_over {T V : Scheme.{0}} {n : ℕ}
    (p : V ⟶ T) (x : T ⟶ ZSpec) (s : Δ[n] ⟶ tests(V)) :
    s ≫ Functor.whiskerRight pointAugmentation (coyoneda.obj (op V)) =
      SSet.const (p ≫ x) := by
  apply SSet.hom_ext
  intro a
  exact ConcreteCategory.hom_ext _ _ (fun _ => specZIsTerminal.hom_ext _ _)

private theorem point_matching (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ tests(T)) (x : T ⟶ ZSpec) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ tests(V),
        (SSet.boundary n).ι ≫ s =
          b ≫ Functor.whiskerLeft (pointSimplices ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight pointAugmentation (coyoneda.obj (op V)) =
          SSet.const (p ≫ x) := by
  cases n with
  | zero =>
    let f : T ⟶ realizeFamily.obj (pointSimplices.obj (op ⦋0⦌)) :=
      specZIsTerminal.from T ≫ Sigma.ι (fun _ : Fin 1 → Fin 2 => ZSpec) (fun _ => 0)
    let s : Δ[0] ⟶ tests(T) := SSet.yonedaEquiv.symm f
    refine ⟨T, 𝟙 T, inferInstance, ⟨t, rfl⟩, s, ?_, point_filler_over _ x s⟩
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have h : (SSet.boundary 0).obj a = ∅ := by rw [SSet.boundary_zero, Subfunctor.bot_obj]
    exact (Set.notMem_empty y.val (h ▸ y.property)).elim
  | succ n =>
    have hn : 0 < n + 1 := Nat.zero_lt_succ n
    obtain ⟨O, ht, labels, hlabels⟩ :=
      point_locally_constant (fun j => b.app (op ⦋0⦌) (boundaryVertex hn j)) t
    let i : Fin (n + 2) → Fin 2 := fun j => labels j 0
    let f : (O : Scheme) ⟶ realizeFamily.obj (pointSimplices.obj (op ⦋n + 1⦌)) :=
      specZIsTerminal.from (O : Scheme) ≫ Sigma.ι (fun _ : Fin (n + 2) → Fin 2 => ZSpec) i
    let s : Δ[n + 1] ⟶ tests((O : Scheme)) := SSet.yonedaEquiv.symm f
    have hlabel (j : Fin (n + 2)) : labels j = fun _ => i j :=
      funext fun k => congrArg (labels j) (Subsingleton.elim (α := Fin 1) k 0)
    refine ⟨O, O.ι, inferInstance, ?_, s, point_fill_boundary O.ι hn b i ?_,
      point_filler_over O.ι x s⟩
    · exact (Scheme.Opens.range_ι O).symm ▸ ht
    · intro j
      exact (hlabels j).trans (congrArg
        (fun z => specZIsTerminal.from (O : Scheme) ≫ Sigma.ι (fun _ : Fin 1 → Fin 2 => ZSpec) z)
        (hlabel j))

private def twoCopyHypercover : AffineHypercover ZSpec where
  U := pointSimplices
  augmentation := pointAugmentation
  etale := pointAugmentation_etale
  matching T n b x _ t := point_matching T n b x t

private theorem point_degree_zero_nontrivial :
    Nontrivial ((diagonal pointSimplices).obj ⦋0⦌) := by
  obtain ⟨A, _, V, j, _, h⟩ := common_line_witness
  let t := ((colimit.ι (stages A) V).app ⦋0⦌)
    (((stage A V).blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, j))))
  have ht : t ≠ 0 := fun ht => h.1 (Subtype.ext ht)
  let : Nontrivial ((common A).obj ⦋0⦌) := nontrivial_of_ne t 0 ht
  let f : pointRing ⟶ A := ObjectProperty.homMk (CommRingCat.ofHom (Int.castRingHom A.obj))
  let pr : (diagonal pointSimplices).obj ⦋0⦌ ⟶ (common pointRing).obj ⦋0⦌ :=
    (Pi.π (fun _ : Fin 1 → Fin 2 => common pointRing) (fun _ => 0)).app ⦋0⦌
  exact (pr ≫ (commonMap f).app ⦋0⦌).hom.toRingHom.domain_nontrivial

private theorem degree_zero_unit_class (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)
    [Nontrivial (D.obj ⦋0⦌)] : ¬ IsZero ((normalize D).homology 0) := by
  let K := normalize D
  let x : normalizedTerm D 0 := ⟨1, Submodule.mem_top⟩
  have hx : differential D 0 x = 0 := by
    apply Subtype.ext
    change ∑ i : Fin 2, (-1 : ℤ) ^ i.val • D.map (SimplexCategory.δ i) 1 = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      map_one, neg_one_zsmul, add_neg_cancel]
  let k : ModuleCat.of Sh Sh ⟶ K.X 0 :=
    ModuleCat.ofHom ((LinearMap.id : Sh →ₗ[Sh] Sh).smulRight x)
  have hk : k ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change differential D 0 (s • x) = 0
    rw [map_smul, hx, smul_zero]
  have hn : (ComplexShape.up ℕ).next 0 = 1 := (ComplexShape.up ℕ).next_eq' (by rfl)
  let l := K.liftCycles k 1 hn hk
  have hl : l ≫ K.iCycles 0 = k := K.liftCycles_i k 1 hn hk
  intro h
  have h' : IsZero (K.cycles 0) := h.of_iso K.isoHomologyπ₀
  have he : l = 0 := h'.eq_of_tgt _ _
  rw [he, zero_comp] at hl
  have h10 : (1 : D.obj ⦋0⦌) = 0 := by
    have eq := congrArg (fun g : ModuleCat.of Sh Sh ⟶ K.X 0 =>
      (g 1 : normalizedTerm D 0).val) hl.symm
    change (((LinearMap.id : Sh →ₗ[Sh] Sh).smulRight x) 1).val = (0 : D.obj ⦋0⦌) at eq
    simpa only [LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, one_smul, x] using eq
  exact one_ne_zero h10

private theorem diagonalMap_identity (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    diagonalMap (𝟙 U) = 𝟙 (diagonal U) := by
  simp only [diagonalMap, NatTrans.rightOp_id, Functor.whiskerRight_id']
  exact congrArg (Functor.whiskerLeft (Functor.diag SimplexCategory))
    (Functor.uncurry.map_id (U.rightOp ⋙ onFamilies commonFunctor))

end Point

/-- Paper: Theorem I.3.2.1.4, p. 84. A hypercover of the point with two identical
components in degree zero witnesses genuine descent with products. Its
degree-zero cohomology is nonzero. -/
theorem point_hypercover_witness :
    ∃ U : AffineHypercover (Scheme.Spec.obj (op (CommRingCat.of ℤ))),
      Nonempty ((U.U.obj (op ⦋0⦌)).I ≃ Fin 2) ∧
      ¬ IsZero ((sections U).homology 0) ∧ QuasiIso (normalizeMap (diagonalMap (𝟙 U.U))) := by
  refine ⟨twoCopyHypercover, ⟨Equiv.funUnique (Fin 1) (Fin 2)⟩, ?_, ?_⟩
  · exact @degree_zero_unit_class (diagonal pointSimplices) point_degree_zero_nontrivial
  · rw [diagonalMap_identity, normalizeMap_id]
    infer_instance

end Masullo.ADII.Descent
