module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedCharts
import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturality_Imports

/-! Naturality of the multiplicative total-site comparison on paired charts. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory Opposite Descent Higher Higher.IAlgebra
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "W" => weakEquivalences
local notation:max "Qd" J:arg => MorphismProperty.Q (diagramEquivalences weakEquivalences J)

section Restriction
variable {I J : Type*} [Category* I] [Category* J] (p : I ⥤ J)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Restricting a diagram preserves objectwise
weak equivalences and so acts on the localized diagram category. -/
theorem restriction_inverts : (diagramEquivalences W J).IsInvertedBy
    ((Functor.whiskeringLeft _ _ IAlgebra).obj p ⋙ Qd I) := by
  intro A B f hf
  rw [Functor.comp_map]
  apply (diagramEquivalences W I).Q_inverts
  intro i
  exact hf (p.obj i)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Restriction of a coherent cone map to a
subdiagram, using localization of whole diagrams as in §7. -/
def restrictMap {A B : J ⥤ IAlgebra} (φ : (Qd J).obj A ⟶ (Qd J).obj B) :
    (Qd I).obj (p ⋙ A) ⟶ (Qd I).obj (p ⋙ B) :=
  let L := Localization.Construction.lift _ (restriction_inverts p)
  let fac := Localization.Construction.fac _ (restriction_inverts p)
  eqToHom (Functor.congr_obj fac A).symm ≫ L.map φ ≫ eqToHom (Functor.congr_obj fac B)
end Restriction

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A specified coherent cone from the étale
global algebra to the actual labelled affine thickenings, with the universal
property of derived sections on the total site. -/
structure SectionsCone {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T) (Y : SmSch) where
  projection : (Qd (Index Y)ᵒᵖ).obj ((Functor.const _).obj (G.value.obj (op Y))) ⟶
    (Qd (Index Y)ᵒᵖ).obj (finiteDiagram Y ⋙ M.embed)
  universal (B : IAlgebra) : Function.Bijective (fun φ : weakEquivalences.Q.obj B ⟶ weakEquivalences.Q.obj (G.value.obj (op Y)) =>
    (derivedConst W (Index Y)ᵒᵖ).map φ ≫
      eqToHom (Functor.congr_obj (Localization.Construction.fac _ (const_inverts W (Index Y)ᵒᵖ))
        (G.value.obj (op Y))) ≫ projection)

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The §7 map on étale derived sections
is the structure-algebra pullback. On every pair category its map of
universal cones is induced by (8.4.1), in the localization of algebra diagrams. -/
theorem sections_pullback {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T) :
    ∃ c : ∀ Y, SectionsCone G Y, ∀ {X Y : SmSch} (f : X ⟶ Y),
      let I := (Pair f)ᵒᵖ
      let πY := restrictMap (pairTarget f).op (c Y).projection
      let πX := restrictMap (pairSource f).op (c X).projection
      πY ≫ (Qd I).map (Functor.whiskerRight (pairMap f) M.embed) =
        (Qd I).map ((Functor.const I).map (G.value.map f.op)) ≫ πX := by sorry

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Universal cones and their restrictions
exist jointly for the point; their vertex has nonzero underlying derived sections. -/
theorem cone_point_witness : ∃ (M : DiscreteModel) (T : Totalization M) (G : GlobalModel T)
    (Y : SmSch) (_ : Y.obj ≅ AlgebraicGeometry.Spec (CommRingCat.of ℤ)) (c : SectionsCone G Y),
    ¬ Limits.IsZero (derivedSections Y) ∧
    restrictMap (pairTarget (𝟙 Y)).op c.projection ≫
      (Qd (Pair (𝟙 Y))ᵒᵖ).map (Functor.whiskerRight (pairMap (𝟙 Y)) M.embed) =
    (Qd (Pair (𝟙 Y))ᵒᵖ).map ((Functor.const _).map (G.value.map (𝟙 Y).op)) ≫
      restrictMap (pairSource (𝟙 Y)).op c.projection := by
  obtain ⟨M, T, G, Y, -, e, -, -, hne, -⟩ := point_sections_witness
  obtain ⟨c, hc⟩ := sections_pullback G
  exact ⟨M, T, G, Y, e, c Y, hne, hc (𝟙 Y)⟩

end Masullo.ADII.Site
