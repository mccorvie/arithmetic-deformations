module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmoothSite
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.HyperInjective
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.BarRepresentables
import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmoothNerve_Imports

/-!
# Affine hypercovers on the smooth site

Theorem I.3.2.1.4, p. 84.
Restriction of the represented simplicial scheme to smooth affine charts
retains the entire disjoint union at each level. Its base is the restricted
representable of `X`. The matching condition therefore asks for a specified
base map in degree zero and compatible endpoints in degree one. In higher
degrees the boundary itself determines a common base map.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

variable {X : Scheme.{0}} (V : AffineHypercover X)

/-- Paper: Theorem I.3.2.1.4, p. 84. The simplicial presheaf on smooth charts
represented levelwise by the realized families of the hypercover. -/
@[expose] def nerve : SimplicialObject (Cᵒᵖ ⥤ Type) :=
  (V.U ⋙ realizeFamily) ⋙ Presheaf.restrictedYoneda U

/-- Paper: Theorem I.3.2.1.4, p. 84. The given maps to `X` induce the
augmentation to the presheaf of maps from smooth charts to `X`. -/
@[expose] def augmentation :
    nerve V ⟶ (SimplicialObject.const _).obj ((Presheaf.restrictedYoneda U).obj X) where
  app a := (Presheaf.restrictedYoneda U).map (V.augmentation.app a)
  naturality a b f := by
    let F := Presheaf.restrictedYoneda U
    change F.map ((V.U ⋙ realizeFamily).map f) ≫ F.map (V.augmentation.app b) =
      F.map (V.augmentation.app a) ≫ 𝟙 _
    rw [← F.map_comp, V.augmentation.naturality, Category.comp_id]
    exact congrArg F.map (Category.comp_id _)

/-- The augmented nerve on the smooth affine site. -/
@[expose] def augmented : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type) :=
  ⟨nerve V, (Presheaf.restrictedYoneda U).obj X, augmentation V⟩

/-- The simplicial set on a chart consists of maps to the realized levels. -/
theorem nerve_eval (T : C) :
    (nerve V).flip.obj (op T) = V.U ⋙ realizeFamily ⋙ coyoneda.obj (op (U.obj T)) := rfl

/-- In each degree the augmentation is postcomposition by the structure map. -/
theorem augmentation_app (a : SimplexCategoryᵒᵖ) :
    (augmentation V).app a = (Presheaf.restrictedYoneda U).map (V.augmentation.app a) := rfl

section Lifts

/-- Restrict a relative filler from the étale neighbourhood in the matching
condition to an affine chart through the chosen point. -/
private theorem fillerAt (T : C) (m : ℕ)
    (b : (∂Δ[m] : SSet) ⟶ (nerve V).flip.obj (op T)) (x : U.obj T ⟶ X)
    (hx : b ≫ (augmentation V).flipApp (op T) = SSet.const x) (t : U.obj T) :
    ∃ (B : C) (f : B ⟶ T), Etale (U.map f) ∧ t ∈ Set.range (U.map f) ∧
      ∃ s : Δ[m] ⟶ (nerve V).flip.obj (op B),
        ∂Δ[m].ι ≫ s = b ≫ (nerve V).flip.map f.op ∧
        s ≫ (augmentation V).flipApp (op B) = SSet.const (U.map f ≫ x) := by
  have h : b ≫ Functor.whiskerRight V.augmentation (coyoneda.obj (op (U.obj T))) =
      SSet.const x := by
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    change (b.app a y : U.obj T ⟶ _) ≫ V.augmentation.app a = x ≫ 𝟙 X
    rw [Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hx a) y
  obtain ⟨W, q, hq, ⟨w, rfl⟩, s, hb, hs⟩ := V.matching (U.obj T) m b x h t
  obtain ⟨B, f, j, _, _, hf, het, hw⟩ := exists_etale_chart_over q hq w
  let r := Functor.whiskerLeft (V.U ⋙ realizeFamily) (coyoneda.map j.op)
  refine ⟨B, f, het, hw, s ≫ r, ?_, ?_⟩
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hb a) y
    change s.app a y.val = q ≫ b.app a y at e
    change j ≫ s.app a y.val = U.map f ≫ b.app a y
    rw [e, hf]
    exact (Category.assoc j q _).symm
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hs a) y
    change s.app a y ≫ V.augmentation.app a = (q ≫ x) ≫ 𝟙 X at e
    change (j ≫ s.app a y) ≫ V.augmentation.app a = U.map f ≫ x
    rw [Category.assoc, e, Category.comp_id, hf, Category.assoc]

end Lifts

section LowDegrees

/-- Paper: Theorem I.3.2.1.4, p. 84. Every map from a smooth chart to the base
lifts étale locally to the disjoint union in degree zero. -/
theorem augmentation_isLocallySurjective :
    Presheaf.IsLocallySurjective etaleTopology ((augmentation V).app (op ⦋0⦌)) := by
  constructor
  intro T x
  apply mem_etaleTopology_iff.mpr
  intro t
  have b : (∂Δ[0] : SSet) ⟶ (nerve V).flip.obj (op T) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot.to _
  obtain ⟨B, f, hf, ht, s, _, hs⟩ := fillerAt V T 0 b x SSet.boundary.hom_ext₀ t
  refine ⟨B, f, ⟨SSet.yonedaEquiv s, ?_⟩, hf, ht⟩
  have h := congrArg SSet.yonedaEquiv hs
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

/-- Each simplex of the boundary of the interval lies in a single vertex. -/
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

/-- The two endpoints, in the order of the face maps. -/
private theorem exists_interval_boundary {A : SSet} (x y : A _⦋0⦌) :
    ∃ b : (∂Δ[1] : SSet) ⟶ A,
      SSet.boundary.ι (n := 0) 0 ≫ b = SSet.const x ∧
      SSet.boundary.ι (n := 0) 1 ≫ b = SSet.const y := by
  let b : (∂Δ[1] : SSet) ⟶ A :=
    { app := fun a => ↾fun z =>
        A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then y else x)
      naturality := by
        intro a c f
        apply ConcreteCategory.hom_ext
        intro z
        change A.map (c.unop.const ⦋0⦌ 0).op
            (if z.val.down.toOrderHom (f.unop.toOrderHom 0) = 0 then y else x) =
          A.map f (A.map (a.unop.const ⦋0⦌ 0).op (if z.val.down.toOrderHom 0 = 0 then y else x))
        rw [endpoint_eq z (f.unop.toOrderHom 0) 0, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl }
  exact ⟨b, SSet.yonedaEquiv.injective rfl, SSet.yonedaEquiv.injective rfl⟩

/-- For a pair of vertices over the same base map, the interval boundary
is relative to that map. A relative filler then gives both prescribed faces. -/
private theorem edgeAt (T : C) (x y : ((nerve V).obj (op ⦋0⦌)).obj (op T))
    (hxy : ((augmentation V).app (op ⦋0⦌)).app (op T) x =
      ((augmentation V).app (op ⦋0⦌)).app (op T) y) (t : U.obj T) :
    ∃ (B : C) (f : B ⟶ T), Etale (U.map f) ∧ t ∈ Set.range (U.map f) ∧
      ∃ e : ((nerve V).obj (op ⦋1⦌)).obj (op B),
        ((nerve V).δ (n := 0) 0).app (op B) e = ((nerve V).obj (op ⦋0⦌)).map f.op x ∧
        ((nerve V).δ (n := 0) 1).app (op B) e = ((nerve V).obj (op ⦋0⦌)).map f.op y := by
  obtain ⟨b, h₀, h₁⟩ := exists_interval_boundary (A := (nerve V).flip.obj (op T)) x y
  let a := (augmentation V).flipApp (op T)
  have hx : b ≫ a = SSet.const (a.app (op ⦋0⦌) x) := by
    apply SSet.boundary.hom_ext
    intro i
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hi i with rfl | rfl
    · rw [← Category.assoc, h₀, SSet.const_comp, SSet.comp_const]
    · rw [← Category.assoc, h₁, SSet.const_comp, SSet.comp_const]
      exact congrArg SSet.const hxy.symm
  obtain ⟨B, f, hf, ht, s, hs, _⟩ := fillerAt V T 1 b _ hx t
  refine ⟨B, f, hf, ht, SSet.yonedaEquiv s, ?_⟩
  have face (i : Fin 2) (z : ((nerve V).flip.obj (op T)) _⦋0⦌)
      (hz : SSet.boundary.ι (n := 0) i ≫ b = SSet.const z) :
      SimplicialObject.δ ((nerve V).flip.obj (op B)) (n := 0) i (SSet.yonedaEquiv s) =
        ((nerve V).flip.map f.op).app (op ⦋0⦌) z := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, hs,
      ← Category.assoc, hz, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact ⟨face 0 x h₀, face 1 y h₁⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. The two faces of an edge locally cover
the fibre product of vertices over the restricted representable of `X`. -/
theorem edgesToFiberProduct_isLocallySurjective :
    Presheaf.IsLocallySurjective etaleTopology (edgesToFiberProduct (augmented V)) := by
  constructor
  intro T z
  let a := (augmentation V).app (op ⦋0⦌)
  have hxy : a.app (op T) ((pullback.fst a a).app (op T) z) =
      a.app (op T) ((pullback.snd a a).app (op T) z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := a) (g := a)) _) z
  apply mem_etaleTopology_iff.mpr
  intro t
  obtain ⟨B, f, hf, ht, e, h₀, h₁⟩ := edgeAt V T _ _ hxy t
  let e' : ((augmented V).left.obj (op ⦋1⦌)).obj (op B) := e
  refine ⟨B, f, ⟨e', ?_⟩, hf, ht⟩
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right]
  apply pullback.hom_ext
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_fst, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₀
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_snd, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₁

end LowDegrees

section Restriction

open Functor

/-- Commuting a right Kan extension with a limit-preserving functor also
identifies the two units. This lets us use boundary matching on schemes
before restricting to the small category of charts. -/
private theorem map_ran_unit {A D B E : Type*} [Category* A] [Category* D]
    [Category* B] [Category* E] (L : A ⥤ D) (K : D ⥤ B) (F : B ⥤ E)
    [∀ G : A ⥤ B, L.HasRightKanExtension G] [∀ G : A ⥤ E, L.HasRightKanExtension G]
    [F.PreservesRightKanExtension (L ⋙ K) L] :
    ∃ e : (L.ran.obj (L ⋙ K) ⋙ F) ≅ L.ran.obj (L ⋙ K ⋙ F),
      whiskerRight ((L.ranAdjunction B).unit.app K) F ≫ e.hom =
        (L.ranAdjunction E).unit.app (K ⋙ F) := by
  let e : (L.ran.obj (L ⋙ K) ⋙ F) ≅ L.ran.obj (L ⋙ K ⋙ F) :=
    F.rightKanExtensionCompIsoOfPreserves (L ⋙ K) L
  refine ⟨e, ?_⟩
  apply hom_ext_of_isRightKanExtension _ (L.ranCounit.app (L ⋙ K ⋙ F))
  rw [ranCounit_app_whiskerLeft_ranAdjunction_unit_app]
  apply NatTrans.ext
  funext a
  have h : e.hom.app (L.obj a) ≫
      (L.ranCounit.app (L ⋙ K ⋙ F)).app a = F.map ((L.ranCounit.app (L ⋙ K)).app a) :=
    rightKanExtensionCompIsoOfPreserves_hom_fac_app F (L ⋙ K) L a
  rw [NatTrans.comp_app, whiskerLeft_app, NatTrans.comp_app, whiskerRight_app, Category.assoc,
    h, ← F.map_comp, ranCounit_app_app_ranAdjunction_unit_app_app, F.map_id]
  rfl

private theorem restrict_matching (K : SimplicialObject (Scheme.{0}ᵒᵖ ⥤ Type)) (n : ℕ)
    (h : ∀ (T : C) (b : (∂Δ[n + 1] : SSet) ⟶ K.flip.obj (op (U.obj T))),
      ∀ t : U.obj T, ∃ (B : C) (f : B ⟶ T), Etale (U.map f) ∧ t ∈ Set.range (U.map f) ∧
        Matching.fillingSieve K b (U.map f)) :
    Presheaf.IsLocallySurjective etaleTopology
      (((SimplicialObject.coskAdj n).unit.app
        (K ⋙ (whiskeringLeft Cᵒᵖ Schemeᵒᵖ (Type)).obj U.op)).app (op ⦋n + 1⦌)) := by
  let F := (whiskeringLeft Cᵒᵖ Schemeᵒᵖ (Type)).obj U.op
  let L := (SimplexCategory.Truncated.inclusion n).op
  obtain ⟨e, he⟩ := map_ran_unit L K F
  have eq : F.map (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌)) ≫
      (e.app (op ⦋n + 1⦌)).hom =
        ((SimplicialObject.coskAdj n).unit.app (K ⋙ F)).app (op ⦋n + 1⦌) :=
    NatTrans.congr_app he _
  rw [← eq]
  suffices Presheaf.IsLocallySurjective etaleTopology
      (F.map (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌))) from
    Presheaf.isLocallySurjective_comp _ _ _
  constructor
  intro T x
  apply mem_etaleTopology_iff.mpr
  intro t
  obtain ⟨B, f, hf, ht, hs⟩ := h T (Matching.boundaryEquiv K n (U.obj T) x) t
  rw [← Matching.imageSieve_eq_fillingSieve] at hs
  exact ⟨B, f, hs, hf, ht⟩

end Restriction

section Higher

/-- Two faces of a simplex of dimension at least two meet. Evaluating on
their common face shows that all faces have the same value in a constant
simplicial set. -/
private theorem constant_on_boundary {Y : Type} (n : ℕ)
    (b : (∂Δ[n + 1 + 1] : SSet) ⟶ (SimplicialObject.const (Type)).obj Y) :
    ∃ y : Y, b = SSet.const y := by
  refine ⟨SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ b), SSet.boundary.hom_ext ?_⟩
  intro i
  rw [SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have h : SSet.stdSimplex.δ (0 : Fin (n + 2)) ≫ SSet.boundary.ι i.succ =
        SSet.stdSimplex.δ i ≫ SSet.boundary.ι 0 := by
      apply (cancel_mono ∂Δ[n + 1 + 1].ι).mp
      rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact SSet.stdSimplex.δ_comp_δ (Fin.zero_le i)
    have e := congrArg (fun f => SSet.yonedaEquiv (f ≫ b)) h
    rw [Category.assoc, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp,
      SSet.stdSimplex.yonedaEquiv_δ_comp] at e
    exact e

/-- Paper: Theorem I.3.2.1.4, p. 84. In degrees at least two, boundaries on
smooth charts have étale local fillers. -/
theorem matchingMap_isLocallySurjective :
    ∀ n : ℕ, 1 ≤ n → Presheaf.IsLocallySurjective etaleTopology
      (((SimplicialObject.coskAdj n).unit.app (nerve V)).app (op ⦋n + 1⦌)) := by
  intro n hn
  obtain _ | n := n
  · exact False.elim (Nat.not_succ_le_zero 0 hn)
  apply restrict_matching ((V.U ⋙ realizeFamily) ⋙ yoneda) (n + 1)
  intro T b t
  obtain ⟨x, hx⟩ := constant_on_boundary (Y := U.obj T ⟶ X) n
    (b ≫ (augmentation V).flipApp (op T))
  obtain ⟨B, f, hf, ht, s, hs, _⟩ := fillerAt V T _ b x hx t
  exact ⟨B, f, hf, ht, s, hs⟩

end Higher

section Injectives

/-- Paper: Theorem I.3.2.1.4, p. 84. The complex of free abelian sheaves on
the realized levels has vanishing positive homology sheaves. -/
theorem isZero_sheafHomology (i : ℕ) (hi : 0 < i) :
    IsZero (SimplicialObject.sheafHomology etaleTopology (nerve V) i) :=
  isZero_sheafHomology_of_isLocallySurjective_matchingMaps etaleTopology (augmented V)
    (augmentation_isLocallySurjective V) (edgesToFiberProduct_isLocallySurjective V)
    (matchingMap_isLocallySurjective V) i hi

variable (I : Sheaf etaleTopology AddCommGrpCat.{0})

/-- Paper: Theorem I.3.2.1.4, p. 84. Hom into an injective abelian sheaf is
exact in every positive degree of the resulting cochain complex. -/
theorem exactAt_freeAbelianSheafHomCx [Injective I] (i : ℕ) (hi : 0 < i) :
    ((freeAbelianSheafHomCx etaleTopology (augmented V)).obj I).ExactAt i :=
  ChainComplex.exactAt_homComplexFunctor_obj
    ((SimplicialObject.freeAbelianSheafComplexFunctor etaleTopology).obj (nerve V))
    I i (isZero_sheafHomology V i hi)

/-- Paper: Theorem I.3.2.1.4, p. 84. For an injective abelian sheaf, Hom from
the free abelian sheaf on the restricted representable of `X` in degree zero
maps quasi-isomorphically to the ℕ-indexed Hom complex of the nerve. -/
theorem quasiIso_freeAbelianSheafEpsNat [Injective I] :
    QuasiIso (freeAbelianSheafEpsNat etaleTopology (augmented V) I) :=
  SimplicialObject.Augmented.quasiIso_freeAbelianSheafEpsNat etaleTopology (augmented V)
    (augmentation_isLocallySurjective V) (edgesToFiberProduct_isLocallySurjective V)
    (matchingMap_isLocallySurjective V) I

/-- Paper: Theorem I.3.2.1.4, p. 84. The same augmentation into the Hom
complex extended by zero to ℤ is a quasi-isomorphism. -/
theorem quasiIso_freeAbelianSheafEps [Injective I] :
    QuasiIso (freeAbelianSheafEps etaleTopology (augmented V) I) :=
  SimplicialObject.Augmented.quasiIso_freeAbelianSheafEps etaleTopology (augmented V)
    (augmentation_isLocallySurjective V) (edgesToFiberProduct_isLocallySurjective V)
    (matchingMap_isLocallySurjective V) I

end Injectives

end Masullo.ADII.Descent.SmallCharts
