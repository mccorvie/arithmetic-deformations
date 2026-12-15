module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Cube
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Exact

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Binary unions in a diagram of opens.
Use naturality of the kernel-to-fibre comparison to descend families of
short exact sequences of integral section complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits Opposite HomologicalComplex CochainComplex
local notation "Ch(" C ")" => CochainComplex C ℤ

variable {L : Type} [Lattice L] {I : Type} [SmallCategory I]

/-- Pointwise union of two diagrams of opens, with arrows oriented as restrictions. -/
@[expose] def unions (U V : I ⥤ Lᵒᵖ) : I ⥤ Lᵒᵖ where
  obj i := op ((U.obj i).unop ⊔ (V.obj i).unop)
  map f := (homOfLE (sup_le_sup (U.map f).unop.le (V.map f).unop.le)).op

/-- The open assigned to each vertex of a two-open calculation. -/
@[expose] def vertex (u v : L) : WalkingCospan → L
  | .left => u
  | .right => v
  | .one => u ⊓ v

/-- Every arrow in the product diagram gives an inclusion of the corresponding opens. -/
theorem vertex_mono {u v u' v' : L} (hu : u' ≤ u) (hv : v' ≤ v)
    {a b : WalkingCospan} (g : a ⟶ b) : vertex u' v' b ≤ vertex u v a := by
  have h (w : WalkingCospan) : vertex u' v' w ≤ vertex u v w := by
    rcases w with ⟨⟩ | ⟨⟨⟩⟩
    · exact inf_le_inf hu hv
    · exact hu
    · exact hv
  change WidePullbackShape.Hom a b at g
  cases g using WidePullbackShape.Hom.casesOn with
  | id => exact h _
  | term j =>
    cases j
    · exact inf_le_left.trans hu
    · exact inf_le_right.trans hv

/-- The two subopens and their intersection, for each member of a family. -/
@[expose] def pairs (U V : I ⥤ Lᵒᵖ) : I × WalkingCospan ⥤ Lᵒᵖ where
  obj i := op (vertex (U.obj i.1).unop (V.obj i.1).unop i.2)
  map f := (homOfLE (vertex_mono (U.map f.1).unop.le (V.map f.1).unop.le f.2)).op

variable {C : Type*} [Category* C] [Abelian C] (P : Lᵒᵖ ⥤ Ch(C))

section Binary

/-- The ordinary two-open section sequence, with difference of restrictions. -/
@[expose] def sectionSequence (u v : L) : ShortComplex Ch(C) :=
  ShortComplex.mk
    (biprod.lift (P.map (homOfLE (le_sup_left : u ≤ u ⊔ v)).op)
      (P.map (homOfLE (le_sup_right : v ≤ u ⊔ v)).op))
    (biprod.desc (P.map (homOfLE (inf_le_left : u ⊓ v ≤ u)).op)
      (-P.map (homOfLE (inf_le_right : u ⊓ v ≤ v)).op))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- The condition used for integral resolutions on opens. It involves no
comparison of coefficients or rationalization. -/
@[expose] def ExactOnPairs : Prop := ∀ u v, (sectionSequence P u v).ShortExact

private lemma lift_comm {X Y U V U' V' : Ch(C)} {l : X ⟶ U} {r : X ⟶ V}
    {l' : Y ⟶ U'} {r' : Y ⟶ V'} (f : X ⟶ Y) (a : U ⟶ U') (b : V ⟶ V')
    (hl : f ≫ l' = l ≫ a) (hr : f ≫ r' = r ≫ b) :
    f ≫ biprod.lift l' r' = biprod.lift l r ≫ biprod.map a b := by
  apply biprod.hom_ext <;> simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
    biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, hl, hr]

private lemma square {a b c d : Lᵒᵖ} (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c) (k : c ⟶ d) :
    P.map f ≫ P.map g = P.map h ≫ P.map k := by
  rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (f ≫ g) (h ≫ k)]

private def sectionMap (U V : I ⥤ Lᵒᵖ) {i j : I} (f : i ⟶ j) :
    sectionSequence P (U.obj i).unop (V.obj i).unop ⟶
      sectionSequence P (U.obj j).unop (V.obj j).unop :=
  let a := (Functor.curry.obj (pairs U V ⋙ P)).map f
  { τ₁ := P.map ((unions U V).map f)
    τ₂ := biprod.map (a.app .left) (a.app .right)
    τ₃ := a.app .one
    comm₁₂ := by
      apply lift_comm
      · exact square P ((unions U V).map f) _ _ ((pairs U V).map (Prod.mkHom f (𝟙 .left)))
      · exact square P ((unions U V).map f) _ _ ((pairs U V).map (Prod.mkHom f (𝟙 .right)))
    comm₂₃ := by
      exact (Arrow.w ((differences C).map a)) }

end Binary

/-- A family of integral Mayer–Vietoris quasi-isomorphisms, natural also
in the variables that have yet to be totalized. -/
theorem quasi_unions (hP : ExactOnPairs P) (U V : I ⥤ Lᵒᵖ) :
    ∃ u : unions U V ⋙ P ⟶ (step I C).obj (pairs U V ⋙ P),
      ∀ i, QuasiIso (u.app i) := by
  let u : unions U V ⋙ P ⟶ (step I C).obj (pairs U V ⋙ P) :=
    { app := fun i => toFibre (sectionSequence P (U.obj i).unop (V.obj i).unop)
      naturality := fun _ _ f => toFibre_natural (sectionMap P U V f) }
  exact ⟨u, fun i => toFibre_quasi _ (hP _ _)⟩

end Masullo.ADII.Scholze.Projectivity.GlobalRational
