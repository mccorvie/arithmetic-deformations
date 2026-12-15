module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Injective
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Charts

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Two-open descent on the small étale
site. An open cover by two subsets is a Mayer–Vietoris square. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits Opposite AlgebraicGeometry

variable {X : Scheme.{0}}

/-- View all opens as objects of the small étale site. -/
@[expose] def openEtale (X : Scheme.{0}) : X.Opens ⥤ X.Etale where
  obj U := Scheme.Etale.mk U.ι
  map g := MorphismProperty.Over.homMk (X.homOfLE g.le) (X.homOfLE_ι g.le)
  map_id U := MorphismProperty.Over.Hom.ext (X.homOfLE_rfl U)
  map_comp g k := MorphismProperty.Over.Hom.ext (X.homOfLE_homOfLE g.le k.le).symm

section Square

local notation "O" => openEtale X

private lemma open_ext {U : X.Opens} {T : X.Etale} (a b : T ⟶ (O).obj U) : a = b :=
  MorphismProperty.Over.Hom.ext ((cancel_mono U.ι).mp
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm))

private lemma open_mono {U V : X.Opens} (g : U ⟶ V) : Mono ((O).map g) where
  right_cancellation a b _ := open_ext a b

private lemma contained {U : X.Opens} {T : X.Etale} (a : T ⟶ (O).obj U) :
    Set.range T.hom ⊆ (U : Set X) := by
  rintro _ ⟨x, rfl⟩
  rw [← MorphismProperty.Over.w a]
  exact (a.left x).property

variable (U V : X.Opens)

private def sq : Square X.Etale where
  f₁₂ := (O).map (homOfLE (inf_le_left : U ⊓ V ≤ U))
  f₁₃ := (O).map (homOfLE (inf_le_right : U ⊓ V ≤ V))
  f₂₄ := (O).map (homOfLE (le_sup_left : U ≤ U ⊔ V))
  f₃₄ := (O).map (homOfLE (le_sup_right : V ≤ U ⊔ V))
  fac := open_ext _ _

private lemma sq_pullback : (sq U V).IsPullback := by
  refine IsPullback.mk' (sq U V).fac (fun _ _ _ _ _ => open_ext _ _) ?_
  intro T a b _
  have h : Set.range T.hom ⊆ Set.range (U ⊓ V).ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.subset_inter (contained a) (contained b)
  let k := IsOpenImmersion.lift (U ⊓ V).ι T.hom h
  have hk : k ≫ (U ⊓ V).ι = T.hom := IsOpenImmersion.lift_fac (U ⊓ V).ι T.hom h
  let l : T ⟶ (O).obj (U ⊓ V) := MorphismProperty.Over.homMk k hk
  exact ⟨l, open_ext _ _, open_ext _ _⟩

private lemma sq_cover :
    Sieve.ofTwoArrows (sq U V).f₂₄ (sq U V).f₃₄ ∈ X.smallEtaleTopology (sq U V).X₄ := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro x
  have hx : x.val ∈ U ∨ x.val ∈ V := x.property
  rcases hx with h | h
  · exact Set.mem_iUnion.mpr ⟨WalkingPair.left, ⟨⟨x.val, h⟩,
      X.homOfLE_apply' (le_sup_left : U ≤ U ⊔ V) x.val h⟩⟩
  · exact Set.mem_iUnion.mpr ⟨WalkingPair.right, ⟨⟨x.val, h⟩,
      X.homOfLE_apply' (le_sup_right : V ≤ U ⊔ V) x.val h⟩⟩

private def mv : X.smallEtaleTopology.MayerVietorisSquare := by
  have : Mono (sq U V).f₂₄ := open_mono (homOfLE (le_sup_left : U ≤ U ⊔ V))
  have : Mono (sq U V).f₃₄ := open_mono (homOfLE (le_sup_right : V ≤ U ⊔ V))
  exact GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (sq U V) (sq_pullback U V) (sq_cover U V)

end Square

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The integral sections of a complex
of injective étale module sheaves satisfy two-open exactness on all opens. -/
theorem exactOnPairs_injective {B : Type} [CommRing B]
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℤ)
    (hK : ∀ i, Injective (K.X i)) :
    ExactOnPairs ((openEtale X).op ⋙ sections K) := by
  intro U V
  have : Mono (mv U V).f₁₂ := open_mono (homOfLE (inf_le_left : U ⊓ V ≤ U))
  exact exact_on_square K hK (mv U V)
    (sectionSequence ((openEtale X).op ⋙ sections K) U V).zero

private lemma chart_ext {U : X.affineOpens} {T : X.Etale}
    (a b : T ⟶ (Scheme.AffineEtale.Spec X).obj ((affineCharts X).obj U)) : a = b :=
  let h : IsAffineOpen U.val := U.property
  MorphismProperty.Over.Hom.ext ((cancel_mono h.fromSpec).mp
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm))

/-- The two descriptions of the same affine open on the small étale
site agree naturally in the open. -/
def affineOpenIso (X : Scheme.{0}) :
    (affineCharts X).op ⋙ (Scheme.AffineEtale.Spec X).op ≅
      affineInclusion X ⋙ (openEtale X).op :=
  NatIso.ofComponents (fun U =>
    let h : IsAffineOpen U.unop.val := U.unop.property
    let e : (openEtale X).obj U.unop.val ≅
        (Scheme.AffineEtale.Spec X).obj ((affineCharts X).obj U.unop) :=
      MorphismProperty.Over.isoMk h.isoSpec h.isoSpec_hom_fromSpec
    e.op) (by
      intro U V g
      apply Quiver.Hom.unop_inj
      exact chart_ext (U := U.unop) _ _)

/-- The whole open represents the terminal chart. -/
def topOpenIso (X : Scheme.{0}) :
    (openEtale X).obj ⊤ ≅ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.isoMk X.topIso (Category.comp_id X.topIso.hom)

end Masullo.ADII.Scholze.Projectivity.GlobalRational
