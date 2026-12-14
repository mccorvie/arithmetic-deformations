module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Masullo.ArithmeticDeformations.II.Sec7g_BoundaryLift_Imports

/-!
# Local boundary fillers and matching maps

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–955).
The proof starts with an étale hypercover. Here we identify the matching condition
in positive degrees for a simplicial presheaf on any site of the indicated size.

Write `K.flip.obj (op T)` for the simplicial set of sections over `T`. Its boundary
maps in dimension `n + 1` correspond to sections of the matching object by two facts.

* The boundary is a colimit of standard simplices of dimensions at most `n`,
  where the unit into the coskeleton is invertible.
* The boundary inclusion becomes invertible after truncation. Evaluation preserves
  the pointwise right Kan extension, so a boundary in the coskeleton extends uniquely.
-/

public section

namespace Masullo.ADII.Descent.Matching

open CategoryTheory Limits Opposite
open scoped Simplicial

section Boundary

/-- Unique lifts on the objects of the diagram glue to a unique lift on its colimit. -/
private theorem bijective_postcomp_of_isColimit {D : Type*} [Category* D]
    {I : Type*} [Category* I] {F : I ⥤ D} {c : Cocone F}
    (hc : IsColimit c) {X Y : D} (f : X ⟶ Y)
    (h : ∀ i, Function.Bijective (fun g : F.obj i ⟶ X ↦ g ≫ f)) :
    Function.Bijective (fun g : c.pt ⟶ X ↦ g ≫ f) := by
  constructor
  · intro g g' e
    refine hc.hom_ext fun i ↦ (h i).injective ?_
    simp only [Category.assoc, e]
  · intro g
    choose b hb using fun i ↦ (h i).surjective (c.ι.app i ≫ g)
    dsimp only at hb
    let s : Cocone F :=
      { pt := X
        ι.app := b
        ι.naturality := by
          intro i j u
          apply (h i).injective
          change (F.map u ≫ b j) ≫ f = (b i ≫ 𝟙 _) ≫ f
          rw [Category.comp_id, Category.assoc, hb, hb, c.w_assoc] }
    refine ⟨hc.desc s, hc.hom_ext fun i ↦ ?_⟩
    rw [← Category.assoc, hc.fac]
    exact hb i

private theorem bijective_postcomp_boundary {X Y : SSet.{0}} (n : ℕ) (f : X ⟶ Y)
    (hf : ∀ i : ℕ, i ≤ n → IsIso (f.app (op ⦋i⦌))) :
    Function.Bijective (fun g : (∂Δ[n + 1] : SSet) ⟶ X ↦ g ≫ f) := by
  let B : SSet.{0} := ∂Δ[n + 1]
  apply bijective_postcomp_of_isColimit B.isColimitCoconeN' f
  intro x
  have hx : x.dim ≤ n := B.dim_le_of_nonDegenerate ⟨x.simplex, x.nonDegenerate⟩ n
  change Function.Bijective (fun g : Δ[x.dim] ⟶ X ↦ g ≫ f)
  apply (Function.Bijective.of_comp_iff' SSet.yonedaEquiv.bijective _).mp
  exact ((isIso_iff_bijective _).mp (hf _ hx)).comp SSet.yonedaEquiv.bijective

end Boundary

section Restriction

open Functor

/-- Maps to a right Kan extension are unchanged by precomposition with a morphism
that restricts to an isomorphism. -/
private theorem bijective_precomp_of_isRightKanExtension
    {A D E : Type*} [Category* A] [Category* D] [Category* E]
    {L : A ⥤ D} {F : A ⥤ E} {Y : D ⥤ E} (α : L ⋙ Y ⟶ F)
    [Y.IsRightKanExtension α] {B X : D ⥤ E} (ι : B ⟶ X) [IsIso (whiskerLeft L ι)] :
    Function.Bijective (fun g : X ⟶ Y ↦ ι ≫ g) := by
  apply (Function.Bijective.of_comp_iff' (Y.homEquivOfIsRightKanExtension α B).bijective _).mp
  change Function.Bijective (fun g : X ⟶ Y ↦ whiskerLeft L (ι ≫ g) ≫ α)
  simp only [whiskerLeft_comp, Category.assoc]
  exact (asIso (whiskerLeft L ι)).symm.homFromEquiv.bijective.comp
    (Y.homEquivOfIsRightKanExtension α X).bijective

private theorem isIso_truncated_boundary (n : ℕ) :
    IsIso (whiskerLeft (SimplexCategory.Truncated.inclusion n).op
      (SSet.boundary.{0} (n + 1)).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨m⟩, hm⟩⟩
  change IsIso ((SSet.boundary.{0} (n + 1)).ι.app (op ⦋m⦌))
  rw [isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  rw [SSet.boundary_obj_eq_univ m (n + 1) (Nat.lt_succ_of_le hm)]
  exact Set.mem_univ _

variable {C : Type 1} [Category.{0} C] (K : SimplicialObject (Cᵒᵖ ⥤ Type))

private theorem bijective_restrict_cosk (n : ℕ) (T : C) :
    Function.Bijective (fun g : Δ[n + 1] ⟶ ((SimplicialObject.cosk n).obj K).flip.obj (op T) ↦
      (∂Δ[n + 1]).ι ≫ g) := by
  let L := (SimplexCategory.Truncated.inclusion n).op
  let E := (evaluation Cᵒᵖ (Type)).obj (op T)
  let Y := (SimplicialObject.cosk n).obj K
  let ε := (SimplicialObject.coskAdj n).counit.app ((SimplicialObject.truncation n).obj K)
  have := isIso_truncated_boundary n
  exact bijective_precomp_of_isRightKanExtension
    ((Functor.associator L Y E).inv ≫ whiskerRight ε E) (∂Δ[n + 1]).ι

private theorem bijective_boundary_unit (n : ℕ) (T : C) :
    Function.Bijective (fun g : (∂Δ[n + 1] : SSet) ⟶ K.flip.obj (op T) ↦
      g ≫ ((SimplicialObject.coskAdj n).unit.app K).flipApp (op T)) := by
  apply bijective_postcomp_boundary
  intro i hi
  exact NatIso.isIso_app_of_isIso
    (((SimplicialObject.truncation n).map ((SimplicialObject.coskAdj n).unit.app K)).app
      (op (⟨⦋i⦌, hi⟩ : SimplexCategory.Truncated n))) (op T)

end Restriction

variable {C : Type 1} [Category.{0} C] (K : SimplicialObject (Cᵒᵖ ⥤ Type))

/-- Paper: Theorem 7.3.1, p. 16. A section of the matching object in degree
`n + 1` specifies exactly a boundary in the simplicial set of sections over `T`. -/
noncomputable def boundaryEquiv (n : ℕ) (T : C) :
    (((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌)).obj (op T) ≃
      ((∂Δ[n + 1] : SSet) ⟶ K.flip.obj (op T)) :=
  SSet.yonedaEquiv.symm.trans ((Equiv.ofBijective _ (bijective_restrict_cosk K n T)).trans
    (Equiv.ofBijective _ (bijective_boundary_unit K n T)).symm)

/-- The boundary in `K` maps to the restriction of the given coskeleton simplex. -/
theorem boundaryEquiv_comp_unit (n : ℕ) (T : C)
    (x : (((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌)).obj (op T)) :
    boundaryEquiv K n T x ≫ ((SimplicialObject.coskAdj n).unit.app K).flipApp (op T) =
      (∂Δ[n + 1]).ι ≫ (SSet.yonedaEquiv.symm x :
        Δ[n + 1] ⟶ ((SimplicialObject.cosk n).obj K).flip.obj (op T)) :=
  (Equiv.ofBijective _ (bijective_boundary_unit K n T)).apply_symm_apply _

/-- The matching map sends a simplex to its boundary. -/
theorem boundaryEquiv_unit (n : ℕ) (T : C) (x : (K.obj (op ⦋n + 1⦌)).obj (op T)) :
    boundaryEquiv K n T ((((SimplicialObject.coskAdj n).unit.app K).app
      (op ⦋n + 1⦌)).app (op T) x) =
    (∂Δ[n + 1]).ι ≫ (SSet.yonedaEquiv.symm x : Δ[n + 1] ⟶ K.flip.obj (op T)) := by
  apply (bijective_boundary_unit K n T).injective
  dsimp only
  rw [boundaryEquiv_comp_unit, Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- The boundary of a matching section commutes with restriction along a site morphism. -/
theorem boundaryEquiv_naturality (n : ℕ) {T V : C} (p : V ⟶ T)
    (x : (((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌)).obj (op T)) :
    boundaryEquiv K n V ((((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌)).map p.op x) =
      boundaryEquiv K n T x ≫ K.flip.map p.op := by
  let Y := (SimplicialObject.cosk n).obj K
  let η : K ⟶ Y := (SimplicialObject.coskAdj n).unit.app K
  have e : K.flip.map p.op ≫ η.flipApp (op V) = η.flipApp (op T) ≫ Y.flip.map p.op :=
    ((flipFunctor _ _ _).map η).naturality p.op
  apply (bijective_boundary_unit K n V).injective
  dsimp only
  rw [boundaryEquiv_comp_unit, Category.assoc, e, ← Category.assoc, boundaryEquiv_comp_unit,
    Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- Paper: Theorem 7.3.1, p. 16. The sieve of arrows along which a given
boundary extends to a simplex. -/
@[expose] def fillingSieve {T : C} {m : ℕ}
    (b : (∂Δ[m] : SSet) ⟶ K.flip.obj (op T)) : Sieve T where
  arrows V p := ∃ s : Δ[m] ⟶ K.flip.obj (op V), (∂Δ[m]).ι ≫ s = b ≫ K.flip.map p.op
  downward_closed := by
    rintro V W p ⟨s, hs⟩ q
    refine ⟨s ≫ K.flip.map q.op, ?_⟩
    rw [← Category.assoc, hs, Category.assoc, op_comp, Functor.map_comp]

/-- An arrow admits a local preimage of a matching section exactly when it
admits a filler of the corresponding boundary. -/
theorem imageSieve_eq_fillingSieve (n : ℕ) (T : C)
    (x : (((SimplicialObject.cosk n).obj K).obj (op ⦋n + 1⦌)).obj (op T)) :
    Presheaf.imageSieve (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌)) x =
      fillingSieve K (boundaryEquiv K n T x) := by
  refine Sieve.ext fun V p ↦ ?_
  rw [Presheaf.imageSieve_apply]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
    rw [← boundaryEquiv_unit, hy, boundaryEquiv_naturality]
  · rintro ⟨s, hs⟩
    refine ⟨SSet.yonedaEquiv s, (boundaryEquiv K n V).injective ?_⟩
    rw [boundaryEquiv_unit, boundaryEquiv_naturality, Equiv.symm_apply_apply, hs]

variable (J : GrothendieckTopology C)

/-- Local surjectivity of a single matching map is equivalent to the local
existence of fillers in that dimension. -/
theorem isLocallySurjective_iff (n : ℕ) :
    Presheaf.IsLocallySurjective J
        (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌)) ↔
      ∀ (T : C) (b : (∂Δ[n + 1] : SSet) ⟶ K.flip.obj (op T)), fillingSieve K b ∈ J T := by
  constructor
  · intro h T b
    obtain ⟨x, rfl⟩ := (boundaryEquiv K n T).surjective b
    rw [← imageSieve_eq_fillingSieve]
    exact h.imageSieve_mem _
  · intro h
    constructor
    intro T x
    rw [imageSieve_eq_fillingSieve]
    exact h T _

/-- Paper: Theorem 7.3.1, p. 16. Local boundary fillers give the higher matching
condition for the hypercover, with the augmentation and relation maps handled separately. -/
theorem isLocallySurjective_of_boundary_lifts
    (h : ∀ (T : C) (m : ℕ) (b : (∂Δ[m] : SSet) ⟶ K.flip.obj (op T)),
      fillingSieve K b ∈ J T) :
    ∀ n : ℕ, 1 ≤ n → Presheaf.IsLocallySurjective J
      (((SimplicialObject.coskAdj n).unit.app K).app (op (SimplexCategory.mk (n + 1)))) := by
  intro n _
  exact (isLocallySurjective_iff K J n).mpr fun T b ↦ h T (n + 1) b

end Masullo.ADII.Descent.Matching
