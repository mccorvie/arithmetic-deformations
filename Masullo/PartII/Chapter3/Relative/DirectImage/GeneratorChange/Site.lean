module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCoefficients
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The actual maps of sections on the smooth site
and the maps of §3 agree on each whole affine with varying generators. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

attribute [local instance] charts
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y Z : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    (T : SmoothSite g N)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. Whole affine values of the actual
module sheaf on smooth tests. -/
@[expose] public def finite : SmoothChart g × Orders ⥤ ModuleCat.{u} A := by
  letI := T.category
  exact whole T ⋙ T.sheaf.obj ⋙ forget₂ _ (AlgCat A) ⋙ forget₂ _ (ModuleCat.{u} A)

private def affineSections {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (i : PrecisionIndex f) :
    (PrismaticOpen.mk i ⊤ : PrismaticOpen N f).sections ≃ₐ[A]
      (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2) := by
  let B := i.1.1.coefficient i.1.2.len N i.2.1 i.2.2
  let e := Scheme.ΓSpecIso (CommRingCat.of B)
  have hres : e.inv ≫ (i.scheme N).presheaf.map
      (homOfLE (le_top : (⊤ : (i.scheme N).Opens) ≤ ⊤)).op = e.inv := by
    change e.inv ≫ (i.scheme N).presheaf.map (𝟙 (op ⊤)) = e.inv
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  refine AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv fun r => ?_
  exact ConcreteCategory.congr_hom
    ((congrArg (· ≫ e.hom) hres).trans e.inv_hom_id) (algebraMap A B r)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. Coordinates on sections of the entire
finite chart, over the given scalar ring. -/
public def coordinates (X : SmoothChart g) (j : Δ) (p : Prec) :
    (finite T).obj (X, j, p) ≅ ModuleCat.of A (X.chart.coefficient j.len N p.1 p.2) := by
  letI := T.category
  let t : SmoothOpen g N := ⟨X, j, p.1, p.2, ⊤⟩
  exact ((T.sections t).trans (affineSections (N := N) ((X.chart, j), p))).toLinearEquiv.toModuleIso

private theorem spec {B D : CommRingCat.{u}} (k : B ⟶ D) (x : Γ(Spec B, ⊤)) :
    (Scheme.ΓSpecIso D).hom ((Spec.map k).appLE ⊤ ⊤ le_top x) =
      k ((Scheme.ΓSpecIso B).hom x) := by
  have ht : (Spec.map k).appLE ⊤ ⊤ le_top = (Spec.map k).appTop := (Spec.map k).appLE_eq_app
  rw [ht]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) x

/-- Paper: Complete Definition II.3.5.1.1, p. 186. Under these coordinates the map
of whole sections is the specified substitution. -/
public theorem coordinate_map {X X' : SmoothChart g} (a : X ⟶ X')
    {j k : Δ} {p q : Prec} (θ : j ⟶ k) (d : p ⟶ q) (z : (finite T).obj (X, j, p)) :
    (coordinates T X' k q).hom ((finite T).map (Y := (X', k, q)) (a, θ, d) z) =
      T.subst (t := ⟨X, j, p.1, p.2, ⊤⟩) (s := ⟨X', k, q.1, q.2, ⊤⟩) a θ
        (leOfHom d).1 (leOfHom d).2 ((coordinates T X j p).hom z) := by
  let := T.category
  let t : SmoothOpen g N := ⟨X, j, p.1, p.2, ⊤⟩
  let s : SmoothOpen g N := ⟨X', k, q.1, q.2, ⊤⟩
  let b : (X, j, p) ⟶ (X', k, q) := (a, θ, d)
  let u : s ⟶ t := ((whole T).map b).unop
  have ha : T.charts u = a := congrArg Prod.fst (whole_map T b)
  have ht : T.simplex u = θ := congrArg (fun w => w.2.1) (whole_map T b)
  let l := CommRingCat.ofHom
    (T.subst (s := s) (t := t) (T.charts u) (T.simplex u) (T.precision u).1 (T.precision u).2)
  let B := CommRingCat.of (X'.chart.coefficient k.len N q.1 q.2)
  have h := congrArg (Scheme.ΓSpecIso B).hom (T.restricts u z)
  refine h.trans ?_
  refine (spec l (T.sections t z)).trans ?_
  dsimp only [l]
  rw [ha, ht]
  rfl


end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
