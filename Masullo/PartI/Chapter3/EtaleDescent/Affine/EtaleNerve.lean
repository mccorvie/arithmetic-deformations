module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Core

/-!
# The represented étale nerve of an affine hypercover

Theorem I.3.2.1.4, p. 84. We use the actual
scheme coproduct at each level. A section over a disconnected test scheme can meet
several components of this coproduct. Evaluation of a simplicial presheaf `F` at
`T` is written `F.flip.obj (op T)`.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Simplicial

variable {X : Scheme.{0}}

/-- Paper: Theorem I.3.2.1.4, p. 84. The realized levels of an affine hypercover
as a simplicial object of the small étale site, using the given augmentation. -/
@[expose] def levels (U : AffineHypercover X) : SimplicialObject X.Etale where
  obj a := MorphismProperty.Over.mk ⊤ (U.augmentation.app a) (U.etale a.unop.len)
  map {a b} f := MorphismProperty.Over.homMk ((U.U ⋙ realizeFamily).map f)
    ((U.augmentation.naturality f).trans (Category.comp_id _))
  map_id a := MorphismProperty.Over.Hom.ext ((U.U ⋙ realizeFamily).map_id a)
  map_comp f g := MorphismProperty.Over.Hom.ext ((U.U ⋙ realizeFamily).map_comp f g)

/-- Forgetting the structure maps over `X` recovers the original simplicial
scheme, with all its structure morphisms. -/
theorem levels_forget (U : AffineHypercover X) :
    levels U ⋙ Scheme.Etale.forget X ⋙ Over.forget X = U.U ⋙ realizeFamily := rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. The simplicial presheaf represented in each
degree by the entire disjoint union over `X`. -/
@[expose] def K (U : AffineHypercover X) : SimplicialObject (X.Etaleᵒᵖ ⥤ Type) :=
  levels U ⋙ yoneda

/-- Evaluation computes the simplicial set of maps over `X` into the realized levels. -/
theorem K_eval (U : AffineHypercover X) (T : X.Etale) :
    (K U).flip.obj (op T) = levels U ⋙ coyoneda.obj (op T) := rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. Augmentation to the terminal presheaf on the
small étale site. -/
@[expose] def augmentation (U : AffineHypercover X) :
    K U ⟶ (SimplicialObject.const _).obj (⊤_ (X.Etaleᵒᵖ ⥤ Type)) where
  app _ := terminal.from _
  naturality _ _ _ := terminal.hom_ext _ _

/-- The represented nerve with its augmentation bundled. -/
@[expose] def augmented (U : AffineHypercover X) :
    SimplicialObject.Augmented (X.Etaleᵒᵖ ⥤ Type) :=
  ⟨K U, ⊤_ _, augmentation U⟩

section Lifting

variable {C : Type*} [Category* C]

/-- Local extension of every boundary, including the empty boundary in degree zero.
For every arrow of the covering sieve the extension is taken after restriction
along that arrow. -/
@[expose] def HasLocalBoundaryFillers (J : GrothendieckTopology C)
    (F : SimplicialObject (Cᵒᵖ ⥤ Type)) : Prop :=
  ∀ (T : C) (n : ℕ) (b : (∂Δ[n] : SSet) ⟶ F.flip.obj (op T)),
    ∃ R : Sieve T, R ∈ J T ∧ ∀ (V : C) (p : V ⟶ T), R p →
      ∃ s : Δ[n] ⟶ F.flip.obj (op V), ∂Δ[n].ι ≫ s = b ≫ F.flip.map p.op

/-- Restrict maps out of the standard simplex to its boundary. -/
@[expose] def boundaryRestriction (F : SimplicialObject (Cᵒᵖ ⥤ Type)) (n : ℕ) :
    F.flip ⋙ coyoneda.obj (op Δ[n]) ⟶ F.flip ⋙ coyoneda.obj (op (∂Δ[n] : SSet)) :=
  Functor.whiskerLeft F.flip (coyoneda.map ∂Δ[n].ι.op)

end Lifting

section OverBase

variable (U : AffineHypercover X) (T : X.Etale)

local notation "tests(" V ")" => (U.U ⋙ realizeFamily ⋙ coyoneda.obj (op V))

/-- Forget the equations over the base on all simplices of a section. -/
private def forgetBase : (K U).flip.obj (op T) ⟶ tests(T.left) where
  app a := ↾fun (f : T ⟶ (levels U).obj a) => f.left
  naturality _ _ _ := rfl

private theorem forgetBase_over {A : SSet} (b : A ⟶ (K U).flip.obj (op T)) :
    (b ≫ forgetBase U T) ≫ Functor.whiskerRight U.augmentation (coyoneda.obj (op T.left)) =
      SSet.const T.hom := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro y
  exact MorphismProperty.Over.w (show T ⟶ (levels U).obj a from b.app a y)

/-- Recover an étale-site section from a scheme-valued family of simplices
whose image under the augmentation is the prescribed base map. -/
private def overBase {A : SSet} (s : A ⟶ tests(T.left))
    (hs : s ≫ Functor.whiskerRight U.augmentation (coyoneda.obj (op T.left)) =
      SSet.const T.hom) : A ⟶ (K U).flip.obj (op T) where
  app a := ↾fun y => (MorphismProperty.Over.homMk (s.app a y)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs a) y) : T ⟶ (levels U).obj a)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply MorphismProperty.Over.Hom.ext
    exact ConcreteCategory.congr_hom (s.naturality f) y

private theorem fillerAt (n : ℕ) (b : (∂Δ[n] : SSet) ⟶ (K U).flip.obj (op T)) (t : T.left) :
    ∃ (V : X.Etale) (p : V ⟶ T), t ∈ Set.range p.left ∧
      ∃ s : Δ[n] ⟶ (K U).flip.obj (op V), ∂Δ[n].ι ≫ s = b ≫ (K U).flip.map p.op := by
  obtain ⟨W, q, hq, ht, s, hb, hs⟩ :=
    U.matching T.left n (b ≫ forgetBase U T) T.hom (forgetBase_over U T b) t
  let V : X.Etale := Scheme.Etale.mk (q ≫ T.hom)
  let p : V ⟶ T := MorphismProperty.Over.homMk q rfl
  refine ⟨V, p, ht, overBase U V s hs, ?_⟩
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro y
  apply MorphismProperty.Over.Hom.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hb a) y

end OverBase

/-- Paper: Theorem I.3.2.1.4, p. 84. Boundary restriction for the represented
nerve is locally surjective on the small étale site in every degree. -/
theorem boundaryRestriction_isLocallySurjective (U : AffineHypercover X) (n : ℕ) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (boundaryRestriction (K U) n) := by
  constructor
  intro T b
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
    (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{0})).toIsStableUnderComposition
  have e : X.smallEtaleTopology =
      Pretopology.toGrothendieck (C := X.Etale) X.smallEtalePretopology :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl
  rw [e]
  apply (Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) T _).2
  intro t
  obtain ⟨V, p, ⟨v, hv⟩, s, hs⟩ := fillerAt U T n b t
  exact ⟨V, p, v, ⟨s, hs⟩, inferInstance, hv⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. Every boundary in the represented nerve
admits a filler after restriction along every arrow of a covering sieve. -/
theorem localBoundaryFillers (U : AffineHypercover X) :
    HasLocalBoundaryFillers X.smallEtaleTopology (K U) := by
  intro T n b
  exact ⟨_, (boundaryRestriction_isLocallySurjective U n).imageSieve_mem (U := T) b,
    fun _ _ h => h⟩

section Simplices

private theorem simplex_of_filler {A B : SSet} {n : ℕ} (b : (∂Δ[n] : SSet) ⟶ A)
    (p : A ⟶ B) (s : Δ[n] ⟶ B) (hs : ∂Δ[n].ι ≫ s = b ≫ p) :
    ∃ σ : B.obj (op ⦋n⦌), ∀ (a : SimplexCategoryᵒᵖ) (y : (∂Δ[n] : SSet).obj a),
      B.map (SSet.stdSimplex.objEquiv y.val).op σ = p.app a (b.app a y) := by
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  refine ⟨σ, ?_⟩
  intro a y
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hs a) y

/-- Paper: Theorem I.3.2.1.4, p. 84. In terms of simplices, the local lift is
a single arrow to the realized `n`th level. Its restriction along each simplex
of the boundary agrees with the prescribed arrow after base restriction. -/
theorem localSimplex (U : AffineHypercover X) (T : X.Etale) (n : ℕ)
    (b : (∂Δ[n] : SSet) ⟶ (K U).flip.obj (op T)) :
    ∃ R : Sieve T, R ∈ X.smallEtaleTopology T ∧ ∀ (V : X.Etale) (p : V ⟶ T), R p →
      ∃ σ : V ⟶ (levels U).obj (op ⦋n⦌),
        ∀ (a : SimplexCategoryᵒᵖ) (y : (∂Δ[n] : SSet).obj a),
          σ ≫ (levels U).map (SSet.stdSimplex.objEquiv y.val).op =
            p ≫ (b.app a y : T ⟶ (levels U).obj a) := by
  obtain ⟨R, hR, h⟩ := localBoundaryFillers U T n b
  refine ⟨R, hR, ?_⟩
  intro V p hp
  obtain ⟨s, hs⟩ := h V p hp
  exact simplex_of_filler b ((K U).flip.map p.op) s hs

end Simplices

section LowDegrees

/-- Paper: Theorem I.3.2.1.4, p. 84. The augmentation in degree zero is locally
surjective, by lifting the unique map out of the empty boundary. -/
theorem augmentation_isLocallySurjective (U : AffineHypercover X) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology ((augmentation U).app (op ⦋0⦌)) := by
  constructor
  intro T x
  have b : (∂Δ[0] : SSet) ⟶ (K U).flip.obj (op T) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot.to _
  obtain ⟨R, hR, h⟩ := localBoundaryFillers U T 0 b
  refine X.smallEtaleTopology.superset_covering ?_ hR
  intro V p hp
  obtain ⟨s, -⟩ := h V p hp
  refine ⟨SSet.yonedaEquiv s, ?_⟩
  apply yonedaEquiv.symm.injective
  exact terminal.hom_ext _ _

/-- Every simplex of the boundary of the interval is constant at one endpoint. -/
private theorem endpoint_eq {a : SimplexCategoryᵒᵖ} (z : (∂Δ[1] : SSet).obj a)
    (i j : Fin (a.unop.len + 1)) :
    z.val.down.toOrderHom i = z.val.down.toOrderHom j := by
  have : ⦋1⦌.len = 1 := rfl
  by_contra h
  apply z.property
  intro k
  by_cases hk : z.val.down.toOrderHom i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, show z.val.down.toOrderHom j = k by omega⟩

/-- The boundary with source `x` and target `y`. -/
private def endpoints {A : SSet} (x y : A _⦋0⦌) : (∂Δ[1] : SSet) ⟶ A where
  app a := ↾fun z =>
    A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then x else y)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro z
    change A.map (b.unop.const ⦋0⦌ 0).op
        (if z.val.down.toOrderHom (f.unop.toOrderHom 0) = 0 then x else y) =
      A.map f (A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then x else y))
    rw [endpoint_eq z (f.unop.toOrderHom 0) 0, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl

private theorem edge_faces {A B : SSet} (x y : A _⦋0⦌) (p : A ⟶ B)
    (s : Δ[1] ⟶ B) (hs : ∂Δ[1].ι ≫ s = endpoints x y ≫ p) :
    B.δ (n := 0) 1 (SSet.yonedaEquiv s) = p.app _ x ∧
    B.δ (n := 0) 0 (SSet.yonedaEquiv s) = p.app _ y := by
  have h₁ : SSet.boundary.ι (n := 0) 1 ≫ endpoints x y = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rfl
  have h₀ : SSet.boundary.ι (n := 0) 0 ≫ endpoints x y = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rfl
  constructor
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hs,
      ← Category.assoc, h₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hs,
      ← Category.assoc, h₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem localEdge_of_fillers {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F : SimplicialObject (Cᵒᵖ ⥤ Type)} (hF : HasLocalBoundaryFillers J F)
    (T : C) (x y : (F.obj (op ⦋0⦌)).obj (op T)) :
    ∃ R : Sieve T, R ∈ J T ∧ ∀ (V : C) (p : V ⟶ T), R p →
      ∃ e : (F.obj (op ⦋1⦌)).obj (op V),
        (F.δ (n := 0) 1).app (op V) e = (F.obj (op ⦋0⦌)).map p.op x ∧
        (F.δ (n := 0) 0).app (op V) e = (F.obj (op ⦋0⦌)).map p.op y := by
  obtain ⟨R, hR, h⟩ := hF T 1 (endpoints (A := F.flip.obj (op T)) x y)
  refine ⟨R, hR, ?_⟩
  intro V p hp
  obtain ⟨s, hs⟩ := h V p hp
  refine ⟨SSet.yonedaEquiv s, ?_⟩
  exact edge_faces (A := F.flip.obj (op T)) x y (F.flip.map p.op) s hs

/-- Paper: Theorem I.3.2.1.4, p. 84. Any two sections of the zeroth level
are étale locally the source and target of a section of the first level. -/
theorem localEdge (U : AffineHypercover X) (T : X.Etale)
    (x y : T ⟶ (levels U).obj (op ⦋0⦌)) :
    ∃ R : Sieve T, R ∈ X.smallEtaleTopology T ∧ ∀ (V : X.Etale) (p : V ⟶ T), R p →
      ∃ e : V ⟶ (levels U).obj (op ⦋1⦌),
        e ≫ (levels U).δ (n := 0) 1 = p ≫ x ∧ e ≫ (levels U).δ (n := 0) 0 = p ≫ y :=
  localEdge_of_fillers (localBoundaryFillers U) T x y

private theorem pair_eq {C : Type*} [Category.{0} C] {F G : Cᵒᵖ ⥤ Type}
    (f g : F ⟶ G) {V T : C} (p : V ⟶ T) (z : (G ⨯ G).obj (op T)) (e : F.obj (op V))
    (h₁ : f.app (op V) e = G.map p.op ((prod.fst : G ⨯ G ⟶ G).app (op T) z))
    (h₀ : g.app (op V) e = G.map p.op ((prod.snd : G ⨯ G ⟶ G).app (op T) z)) :
    (prod.lift f g).app (op V) e = (G ⨯ G).map p.op z := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply, h₁]
  · rw [Category.assoc, prod.lift_snd, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply, h₀]

/-- Paper: Theorem I.3.2.1.4, p. 84. The map from edges to the product of the
vertex presheaf with itself, in source–target order, is locally surjective. -/
theorem pair_isLocallySurjective (U : AffineHypercover X) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology
      (prod.lift ((K U).δ (n := 0) 1) ((K U).δ 0)) := by
  constructor
  intro T z
  let G := (K U).obj (op ⦋0⦌)
  obtain ⟨R, hR, h⟩ := localEdge_of_fillers (localBoundaryFillers U) T
    ((prod.fst : G ⨯ G ⟶ G).app (op T) z) ((prod.snd : G ⨯ G ⟶ G).app (op T) z)
  refine X.smallEtaleTopology.superset_covering ?_ hR
  intro V p hp
  obtain ⟨e, h₁, h₀⟩ := h V p hp
  exact ⟨e, pair_eq ((K U).δ (n := 0) 1) ((K U).δ 0) p z e h₁ h₀⟩

end LowDegrees

section Functoriality

variable {U V W : AffineHypercover X}

/-- A simplicial map of affine families respecting the augmentations gives
a map of the realized simplicial objects on the small étale site. -/
@[expose] def levelsMap (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    levels U ⟶ levels V where
  app a := MorphismProperty.Over.homMk (realizeFamily.map (f.app a)) (NatTrans.congr_app hf a)
  naturality _ _ g :=
    MorphismProperty.Over.Hom.ext ((Functor.whiskerRight f realizeFamily).naturality g)

/-- The identity refinement acts by the identity on the realized levels. -/
theorem levelsMap_id (U : AffineHypercover X) :
    levelsMap (𝟙 U.U) (by rw [Functor.whiskerRight_id', Category.id_comp]) = 𝟙 (levels U) := by
  apply SimplicialObject.hom_ext
  intro a
  exact MorphismProperty.Over.Hom.ext (realizeFamily.map_id (U.U.obj a))

/-- Realizing maps over the base commutes with composition. -/
theorem levelsMap_comp (f : U.U ⟶ V.U) (g : V.U ⟶ W.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hg : Functor.whiskerRight g realizeFamily ≫ W.augmentation = V.augmentation) :
    levelsMap (f ≫ g) (by rw [Functor.whiskerRight_comp, Category.assoc, hg, hf]) =
      levelsMap f hf ≫ levelsMap g hg := by
  apply SimplicialObject.hom_ext
  intro a
  exact MorphismProperty.Over.Hom.ext (realizeFamily.map_comp (f.app a) (g.app a))

/-- Map of represented simplicial presheaves induced by a refinement over `X`. -/
@[expose] def map (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    K U ⟶ K V :=
  Functor.whiskerRight (levelsMap f hf) yoneda

/-- Identity law for the represented nerve. -/
theorem map_id (U : AffineHypercover X) :
    map (𝟙 U.U) (by rw [Functor.whiskerRight_id', Category.id_comp]) = 𝟙 (K U) := by
  exact (congrArg (fun l : levels U ⟶ levels U => Functor.whiskerRight l yoneda)
    (levelsMap_id U)).trans (Functor.whiskerRight_id' _)

/-- Composition law for the represented nerve. -/
theorem map_comp (f : U.U ⟶ V.U) (g : V.U ⟶ W.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hg : Functor.whiskerRight g realizeFamily ≫ W.augmentation = V.augmentation) :
    map (f ≫ g) (by rw [Functor.whiskerRight_comp, Category.assoc, hg, hf]) =
      map f hf ≫ map g hg := by
  exact (congrArg (fun l : levels U ⟶ levels W => Functor.whiskerRight l yoneda)
    (levelsMap_comp f g hf hg)).trans (Functor.whiskerRight_comp _ _ _)

/-- Refinements commute with the augmentation to the terminal presheaf. -/
theorem map_augmentation (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    map f hf ≫ augmentation V = augmentation U := by
  apply SimplicialObject.hom_ext
  intro a
  exact terminal.hom_ext _ _

end Functoriality

end Masullo.ADII.Descent.EtaleNerve
