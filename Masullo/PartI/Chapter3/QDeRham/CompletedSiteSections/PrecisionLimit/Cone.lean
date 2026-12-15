module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.Labels
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 8.2.1, p. 18, lines 1151–1154.
The strict comparison with the mixed completion of (4.1.1). -/

public section
noncomputable section
namespace Masullo.ADII.Site.LabelledOpen

open CategoryTheory Limits Opposite Masullo.ADII.Affine Descent

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "Precs" => (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The positive diagonal begins at (1,1). -/
@[expose] def precisionDiagonal : ℕᵒᵖ ⥤ Precs where
  obj i := (op ⟨i.unop + 1, Nat.succ_pos _⟩, op ⟨i.unop + 1, Nat.succ_pos _⟩)
  map f := ⟨(homOfLE (by exact Nat.succ_le_succ (leOfHom f.unop))).op,
    (homOfLE (by exact Nat.succ_le_succ (leOfHom f.unop))).op⟩

/-- Round a pair up to the diagonal, in the direction opposite to ring maps. -/
@[expose] def largerPrecision : Precs ⥤ ℕᵒᵖ where
  obj p := op (max p.1.unop.val p.2.unop.val - 1)
  map f := (homOfLE (Nat.sub_le_sub_right
    (max_le_max ((PNat.coe_le_coe _ _).mpr (leOfHom f.1.unop))
      ((PNat.coe_le_coe _ _).mpr (leOfHom f.2.unop))) 1)).op

/-- The diagonal is a left adjoint, so its initiality also passes to
localized categories of diagrams by restriction. -/
def precisionAdjunction : precisionDiagonal ⊣ largerPrecision :=
  Adjunction.mkOfUnitCounit {
    unit := { app i := (homOfLE (by
      change max (i.unop + 1) (i.unop + 1) - 1 ≤ i.unop
      omega)).op }
    counit := { app p := ⟨(homOfLE ((PNat.coe_le_coe _ _).mp (by
      change p.1.unop.val ≤ max p.1.unop.val p.2.unop.val - 1 + 1
      omega))).op, (homOfLE ((PNat.coe_le_coe _ _).mp (by
      change p.2.unop.val ≤ max p.1.unop.val p.2.unop.val - 1 + 1
      omega))).op⟩ } }

section

/-- The quotient projection as a morphism over the completed base. -/
@[expose] def stageProjection (t : Stage) :
    (finiteCech (stage t.A t.V)).obj t.a ⟶ t.algebra :=
  ConcreteCategory.ofHom (C := CommAlgCat Sh) { t.projection with commutes' := fun _ => rfl }

private theorem proj_map {t u : Stage} (f : t.Substitution u) :
    ((stageMap f.base t.V u.V f.labels).app t.a ≫ (finiteCech (stage u.A u.V)).map f.θ) ≫
      stageProjection u = stageProjection t ≫ f.map := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  exact (Stage.Substitution.map_projection f z).symm

variable (Y : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The diagram of finite rings with the
two precisions varying outside the labelled-open and simplex variables. -/
@[expose] def precisionDiagram :
    Precs ⥤ (LabelledOpen Y × SimplexCategory) ⥤ Alg :=
  (Functor.curry.obj ((CategoryTheory.prod.associator _ _ _) ⋙
    assemble Y ⋙ finiteDiagram Y)).flip

private theorem square {i j : LabelledOpen Y × SimplexCategory} (f : i ⟶ j)
    {p q : Precs} (g : p ⟶ q) :
    (Functor.uncurry.obj (completed Y)).map f ≫
      stageProjection ((assemble Y).obj (j.1, j.2, q)).unop.stage =
    stageProjection ((assemble Y).obj (i.1, i.2, p)).unop.stage ≫
      (finiteDiagram Y).map ((assemble Y).map
        (show (i.1, i.2, p) ⟶ (j.1, j.2, q) from ⟨f.1, f.2, g⟩)) :=
  proj_map (Index.subst ((assemble Y).map
    (show (i.1, i.2, p) ⟶ (j.1, j.2, q) from ⟨f.1, f.2, g⟩)).unop)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The reductions of the completed coefficient
algebras form one cone in the entire category of diagrams. -/
@[expose] def precisionCone : Cone (precisionDiagram Y) where
  pt := Functor.uncurry.obj (completed Y)
  π := {
    app p := {
      app i := stageProjection ((assemble Y).obj (i.1, i.2, p)).unop.stage
      naturality i j f := by exact square Y f (𝟙 p) }
    naturality p q f := by
      erw [Functor.const_obj_map, Category.id_comp]
      refine NatTrans.ext (funext fun i => ?_)
      have eq := square Y (𝟙 i) f
      erw [CategoryTheory.Functor.map_id, Category.id_comp] at eq
      exact eq }

/-- All the coefficient projections are onto, including off the diagonal. -/
theorem precisionCone_surjective (p : Precs) (i : LabelledOpen Y × SimplexCategory) :
    Function.Surjective (((precisionCone Y).π.app p).app i) :=
  ((assemble Y).obj (i.1, i.2, p)).unop.stage.projection_surjective

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Simultaneous reduction of either or both
precisions is surjective as a map of rings. -/
theorem reduction_surjective {p q : Precs} (f : p ⟶ q)
    (i : LabelledOpen Y × SimplexCategory) :
    Function.Surjective (((precisionDiagram Y).map f).app i) := by
  intro y
  obtain ⟨z, rfl⟩ := precisionCone_surjective Y q i y
  exact ⟨_, ConcreteCategory.congr_hom (congr_app ((precisionCone Y).w f) i) z⟩

end

section Glue

variable {P R : Type} [CommRing P] [Algebra (Polynomial ℤ) P]
  [CommRing R] [Algebra (Polynomial ℤ) R] {U : Presentation P R} {B : CommAlgCat.{0} P}
  (X : OrderRing U B)

private theorem glue_mixed (w : ℕ → X.mixedLimit)
    (hw : ∀ m n : ℕ, m ≤ n → (w n).val (m + 1, m + 1) = (w m).val (m + 1, m + 1)) :
    ∃! z : X.mixedLimit, ∀ n : ℕ, z.val (n + 1, n + 1) = (w n).val (n + 1, n + 1) := by
  have down (u v : X.mixedLimit) (i j : ℕ × ℕ) (h : i ≤ j)
      (he : u.val j = v.val j) : u.val i = v.val i := by
    rw [← u.property i j h, he, v.property i j h]
  have agree (i : ℕ × ℕ) (n : ℕ) (h : i.1 + i.2 ≤ n) :
      (w n).val i = (w (i.1 + i.2)).val i :=
    down _ _ i _ ⟨by dsimp; omega, by dsimp; omega⟩ (hw _ _ h)
  let z := fun i : ℕ × ℕ => (w (i.1 + i.2)).val i
  have hz : z ∈ X.mixedLimit := by
    intro i j hij
    exact ((w _).property i j hij).trans (agree i _ (Nat.add_le_add hij.1 hij.2))
  refine ⟨⟨z, hz⟩, fun n => hw n _ (by dsimp; omega), fun u hu => ?_⟩
  apply Subtype.ext
  funext i
  exact down u (w (i.1 + i.2)) i (i.1 + i.2 + 1, i.1 + i.2 + 1)
    ⟨by dsimp; omega, by dsimp; omega⟩ (hu (i.1 + i.2))

end Glue

section

variable {Y : SmSch} (i : LabelledOpen Y × SimplexCategory)

private theorem diagonal_complete (z : ℕ → (precisionCone Y).pt.obj i)
    (hz : ∀ m n : ℕ, m ≤ n →
      ((precisionCone Y).π.app (precisionDiagonal.obj (op m))).app i (z n) =
        ((precisionCone Y).π.app (precisionDiagonal.obj (op m))).app i (z m)) :
    ∃! x : (precisionCone Y).pt.obj i, ∀ n : ℕ,
      ((precisionCone Y).π.app (precisionDiagonal.obj (op n))).app i x =
        ((precisionCone Y).π.app (precisionDiagonal.obj (op n))).app i (z n) := by
  let t := ((assemble Y).obj (i.1, i.2, op 1, op 1)).unop.stage
  let e := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
  obtain ⟨w, hw, hu⟩ := glue_mixed t.orderRing (fun n => e (z n)) hz
  refine ⟨e.symm w, fun n => ?_, fun y hy => ?_⟩
  · exact (congrArg (fun b : t.orderRing.mixedLimit => b.val (n + 1, n + 1))
      (e.apply_symm_apply w)).trans (hw n)
  · exact e.injective ((hu (e y) hy).trans (e.apply_symm_apply w).symm)

end

section

private theorem isLimit_of_complete {D : ℕᵒᵖ ⥤ Alg} (s : Cone D)
    (hs : ∀ i, Function.Surjective (s.π.app i))
    (hl : ∀ z : ℕ → s.pt, (∀ m n : ℕ, m ≤ n → s.π.app (op m) (z n) = s.π.app (op m) (z m)) →
      ∃! x : s.pt, ∀ n : ℕ, s.π.app (op n) x = s.π.app (op n) (z n)) :
    Nonempty (IsLimit s) := by
  let : PreservesLimits (forget Alg) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have := reflectsLimit_of_reflectsIsomorphisms D (forget Alg)
  refine ⟨isLimitOfReflects (forget Alg) (c := s) (Classical.choice ?_)⟩
  apply (Types.isLimit_iff _).mpr
  intro y hy
  choose z hz using fun n : ℕ => hs (op n) (y (op n))
  have h (m n : ℕ) (hmn : m ≤ n) : s.π.app (op m) (z n) = s.π.app (op m) (z m) := by
    rw [hz, ← s.w (homOfLE hmn).op, ConcreteCategory.comp_apply, hz]
    exact hy _
  obtain ⟨x, hx, hu⟩ := hl z h
  exact ⟨x, fun i => (hx i.unop).trans (hz _), fun a ha =>
    hu a (fun n => (ha (op n)).trans (hz n).symm)⟩

end

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The completed algebra at each labelled
open and simplex is the ordinary limit on the diagonal. -/
def diagonalIsLimit {Y : SmSch} (i : LabelledOpen Y × SimplexCategory) :
    IsLimit (((evaluation _ _).obj i).mapCone ((precisionCone Y).whisker precisionDiagonal)) :=
  (isLimit_of_complete _ (fun j => precisionCone_surjective Y (precisionDiagonal.obj j) i)
    (diagonal_complete i)).some

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The full ordinary limit, taken simultaneously
in all labelled opens and simplices. -/
def precisionIsLimit (Y : SmSch) : IsLimit (precisionCone Y) := by
  have := Functor.initial_of_adjunction precisionAdjunction
  exact Functor.Initial.isLimitWhiskerEquiv precisionDiagonal _
    (evaluationJointlyReflectsLimits _ diagonalIsLimit)

end Masullo.ADII.Site.LabelledOpen
