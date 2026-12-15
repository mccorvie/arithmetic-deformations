module

public import Masullo.PartII.Chapter3.Relative.DirectImage.Sites
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedTelescope
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFibre
import Masullo.PartII.Chapter3.Relative.DirectImage.Small
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §4.2.2, p. 23. Completeness on both sites. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

private theorem scalar_zero (s : PrismaticOpen N g) (x : A) (hx : x ∈ G.I) :
    algebraMap A s.sections (x ^ s.index.2.1.val) = 0 := by
  let i := s.index
  let B := i.1.1.coefficient i.1.2.len N i.2.1 i.2.2
  let res := (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
    (i.scheme N).presheaf.map (homOfLE (le_top : s.W ≤ ⊤)).op
  have h : algebraMap A B (x ^ i.2.1.val) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show (G.I ^ i.2.1.val).map (algebraMap A (i.1.1.envelope i.1.2.len N)) ≤
      i.1.1.precisionIdeal i.1.2.len N i.2.1 i.2.2 from le_sup_left)
        (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx _))
  exact (congrArg res.hom h).trans (map_zero _)

private theorem smul_zero (s : PrismaticOpen N g) (x : A) (hx : x ∈ G.I) (z : s.sections) :
    x ^ s.index.2.1.val • z = 0 := by
  rw [Algebra.smul_def, scalar_zero s x hx, zero_mul]

private theorem smooth_scalar_zero (T : SmoothSite g N) (s : SmoothOpen g N)
    (x : A) (hx : x ∈ G.I) :
    letI := T.category
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    x ^ s.m.val • 𝟙 (O.obj.obj (op s)) = 0 := by
  let := T.category
  intro O
  ext z
  change x ^ s.m.val • (z : T.sheaf.obj.obj (op s)) = 0
  apply (T.sections s).injective
  rw [map_smul, map_zero, Algebra.smul_def]
  let t : PrismaticOpen N (s.chart.point ≫ g) := ⟨((s.chart.chart, s.a), (s.m, s.r)), s.W⟩
  exact (congrArg (fun a => a * (T.sections s z)) (scalar_zero t x hx)).trans (zero_mul _)

private theorem smooth_null (T : SmoothSite g N) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))]
      [EssentiallySmall.{u} (SmoothOpen g N)] [HasSheafify T.topology (ModuleCat.{u} A)],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (x : A), x ∈ G.I →
    ∀ w : (SmoothOpen g N)ᵒᵖ, ∃ m : ℕ,
      let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
      Nonempty (Homotopy (x ^ m • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0) := by
  let := T.category
  intro z hs hf O I x hx
  rintro ⟨w⟩
  refine ⟨w.m.val, ?_⟩
  obtain ⟨B, he, hc, hk, hB, _⟩ := ChartFibre.smooth_fibre T w
  have h := chart_annihilation I (Opens.grothendieckTopology _) B hB (x ^ w.m.val)
    (fun V => by rw [he V]; exact smooth_scalar_zero T _ x hx) w.W
  rw [he] at h
  exact h

/-- Derived completeness of the total on any family of smooth charts,
including the simplex and precision diagram over one fixed test. -/
public theorem smooth_subdiagram_complete (T : SmoothSite g N) {D : Type*} [Category* D]
    [HasLimitsOfShape D (ModuleCat.{u} A)] :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (B : D ⥤ (SmoothOpen g N)ᵒᵖ),
    let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj B ⋙ lim
    let K := (U.mapHomologicalComplex _).obj I.cocomplex
    IsDerivedComplete G.I (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  let := T.category
  intro z O I B
  have := small T
  let P := (equivSmallModel.{u} (SmoothOpen g N)).inverse.inducedTopology T.topology
  have : HasSheafify P (ModuleCat.{u} A) := by infer_instance
  have : HasSheafify T.topology (ModuleCat.{u} A) :=
    (equivSmallModel.{u} (SmoothOpen g N)).hasSheafify T.topology P _
  have : HasProductsOfShape ℕ ((SmoothOpen g N)ᵒᵖ ⥤ ModuleCat.{u} A) :=
    functorCategoryHasLimitsOfShape
  exact fun x hx => subdiagram_complete I B x (smooth_null T I x hx)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The specified limiting cones of the large-site
injective resolution compute a derived I-complete complex. -/
public theorem smooth_complete (T : SmoothSite g N) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj),
      (∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n)))) →
      (∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) →
      IsDerivedComplete G.I (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  let := T.category
  intro z O I K η hη hd
  have := small T
  have : HasLimitsOfShape (SmoothOpen g N)ᵒᵖ (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let P := (equivSmallModel.{u} (SmoothOpen g N)).inverse.inducedTopology T.topology
  have : HasSheafify P (ModuleCat.{u} A) := by infer_instance
  have : HasSheafify T.topology (ModuleCat.{u} A) :=
    (equivSmallModel.{u} (SmoothOpen g N)).hasSheafify T.topology P _
  have : HasProductsOfShape ℕ ((SmoothOpen g N)ᵒᵖ ⥤ ModuleCat.{u} A) :=
    functorCategoryHasLimitsOfShape
  obtain ⟨e⟩ := sections_iso I K η hη hd
  intro x hx
  apply complete_of_chart_annihilation I K e x
  exact smooth_null T I x hx

section
variable [Smooth g]

private def evalTopOfOpensIsoLim {X : Scheme.{u}} :
    (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤) ≅
      lim (J := X.Opensᵒᵖ) (C := ModuleCat.{u} A) :=
  NatIso.ofComponents
    (fun G =>
      { hom := limit.lift G
          { pt := G.obj (op ⊤)
            π :=
              { app := fun U => G.map (homOfLE (le_top : U.unop ≤ ⊤)).op
                naturality := fun {U V} g => by
                  dsimp
                  rw [Category.id_comp, ← G.map_comp]
                  congr 1 } }
        inv := limit.π G (op ⊤)
        hom_inv_id := by
          rw [limit.lift_π]
          dsimp
          exact G.map_id (op ⊤)
        inv_hom_id := by
          refine limit.hom_ext fun U => ?_
          rw [Category.assoc, limit.lift_π]
          dsimp
          exact limit.w G (homOfLE (le_top : U.unop ≤ ⊤)).op })
    (fun {G₁ G₂} α => by
      refine limit.hom_ext fun U => ?_
      dsimp
      rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π]
      dsimp
      rw [limit.lift_π_assoc]
      exact (α.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op).symm)

private def topIso (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g] (N : Normalization G) :
    PrismaticOpen.sectionsOnOpens g N ⋙ (evaluation Y.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤) ≅
      sheafToPresheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A) ⋙ lim :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (evalTopOfOpensIsoLim (X := Y)) ≪≫
      Functor.ranCompLimIso (PrismaticOpen.toOpens g N).op)

/-- The right Kan extension at the top is the limit. Its projections are
exactly the composites appearing in the comparison of cones. -/
public theorem top_sections_iso (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g]
    (N : Normalization G)
    (J : CochainComplex (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)) ℕ) :
    let π := (PrismaticOpen.toOpens g N).op
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J).asFunctor.obj (op ⊤)
    let U := sheafToPresheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A) ⋙ lim
    ∃ e : L ≅ (U.mapHomologicalComplex _).obj J,
      ∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.X n).obj
        e.hom.f n ≫ limit.π M (op s) =
          (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
            (π.ranCounit.app M).app (op s) := by
  intro π F L U
  let e : L ≅ (U.mapHomologicalComplex _).obj J :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (topIso g N).app (J.X i))
      (fun n m _ => ((topIso g N).hom.naturality (J.d n m)).symm)
  refine ⟨e, ?_⟩
  intro n s M
  let B := π.ran.obj M
  let a := (evalTopOfOpensIsoLim (X := Y) (A := A)).hom.app B
  let b := B.limitIsoOfIsRightKanExtension (π.ranCounit.app M)
  have h : a ≫ limit.π B (π.obj (op s)) =
      B.map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op := by
    dsimp [a, evalTopOfOpensIsoLim]
    rw [limit.lift_π]
    rfl
  change (𝟙 _ ≫ a ≫ b.hom) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  erw [Functor.limitIsoOfIsRightKanExtension_hom_π, ← Category.assoc, h]
  rfl

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Completeness of the small-site target,
with the same evaluation of right Kan extension used in the comparison. -/
public theorem small_complete (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g]
    (N : Normalization G)
    [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
    (J : InjectiveResolution (PrismaticOpen.structureModules g N)) :
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    IsDerivedComplete G.I (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat)) := by
  intro F L x hx
  obtain ⟨e, _⟩ := top_sections_iso g N J.cocomplex
  apply complete_of_chart_annihilation J L e x
  rintro ⟨⟨i, W⟩⟩
  refine ⟨i.2.1.val, ?_⟩
  obtain ⟨hc, hk⟩ := ChartFibre.opens_sites N i
  refine chart_annihilation J (Opens.grothendieckTopology (i.scheme N)) (ChartFibre.opens N i)
    (ChartFibre.opens_injective N i) _ ?_ W
  intro V
  let s : PrismaticOpen N g := ⟨i, V⟩
  ext z
  change x ^ i.2.1.val • (z : s.sections) = 0
  exact smul_zero s x hx z

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests
