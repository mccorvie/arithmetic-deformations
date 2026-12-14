module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Transport of precision comparisons

For ADII v1, equation (9.3.1), p. 27 (Complete, equation (I.3.5.5.2),
p. 108), preserve a scalar tower square first on extension by zero and
then with the canonical comparisons to total derived extension.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame.Precision

open CategoryTheory
open CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "ι" => ComplexShape.embeddingUpNat
local notation "F₀(" f ")" => ModuleCat.extendScalars f
local notation "Fℤ(" f ")" => Functor.mapHomologicalComplex (F₀(f)) (ComplexShape.up ℤ)
local notation "Fℕ(" f ")" => Functor.mapHomologicalComplex (F₀(f)) (ComplexShape.up ℕ)
open HomologicalComplex
variable {A A' B C : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    (f : A →+* B) (f' : A' →+* B) (g : B →+* C)
local notation "G(" a ")" => ModuleCat.extendScalarsComp a g
local notation "Gℤ(" a ")" => NatIso.mapHomologicalComplex (G(a)) (ComplexShape.up ℤ)

section Extend

variable {K : CochainComplex (ModuleCat.{0} A) ℕ} {L : CochainComplex (ModuleCat.{0} A') ℕ}

/-- Transport a termwise comparison to the extensions by zero to integer degrees. -/
@[expose] def prolong (u : (Fℕ(f)).obj K ≅ (Fℕ(f')).obj L) :
    (Fℤ(f)).obj (K.extend ι) ≅ (Fℤ(f')).obj (L.extend ι) :=
  (mapHomologicalComplexExtendIso (F₀(f)) K ι).symm ≪≫
    ((ι).extendFunctor (ModuleCat.{0} B)).mapIso u ≪≫
      mapHomologicalComplexExtendIso (F₀(f')) L ι

private def component (u : (Fℕ(f)).obj K ≅ (Fℕ(f')).obj L) (i : Option ℕ) :
    (F₀(f)).obj (extend.X K i) ⟶ (F₀(f')).obj (extend.X L i) :=
  (extendMapXIso (F₀(f)) K i).inv ≫ extend.mapX u.hom i ≫
    (extendMapXIso (F₀(f')) L i).hom

private theorem component_some (u : (Fℕ(f)).obj K ≅ (Fℕ(f')).obj L) (p : ℕ) :
    component f f' u (some p) = u.hom.f p := by
  change 𝟙 _ ≫ u.hom.f p ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The extended comparison preserves the scalar tower square, including
the zero terms in negative degrees. -/
theorem prolong_comp (u : (Fℕ(f)).obj K ≅ (Fℕ(f')).obj L)
    (v : (Fℕ(g.comp f)).obj K ≅ (Fℕ(g.comp f')).obj L)
    (h : ∀ p, (F₀(g)).map (u.hom.f p) ≫ (G(f')).inv.app (L.X p) =
      (G(f)).inv.app (K.X p) ≫ v.hom.f p) :
    (Fℤ(g)).map (prolong f f' u).hom ≫ (Gℤ(f')).inv.app (L.extend ι) =
      (Gℤ(f)).inv.app (K.extend ι) ≫ (prolong (g.comp f) (g.comp f') v).hom := by
  have aux (j : Option ℕ) :
      (F₀(g)).map (component f f' u j) ≫ (G(f')).inv.app (extend.X L j) =
        (G(f)).inv.app (extend.X K j) ≫ component (g.comp f) (g.comp f') v j := by
    cases j with
    | none =>
      exact ((F₀(g)).map_isZero ((F₀(f)).map_isZero (extend.isZero_X K rfl))).eq_of_src _ _
    | some p =>
      rw [component_some, component_some]
      exact h p
  apply HomologicalComplex.hom_ext
  intro n
  exact aux ((ι).r n)

end Extend

section Derived

variable {K : CochainComplex (ModuleCat.{0} A) ℤ} {L : CochainComplex (ModuleCat.{0} A') ℤ}

/-- Use the canonical comparisons on the two given complexes. -/
def transport (u : (Fℤ(f)).obj K ≅ (Fℤ(f')).obj L)
    (hK : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K))
    (hL : IsIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L)) :
    (totalDerivedExtensionScalars.{0,0,0} f).functor.obj (DerivedCategory.Q.obj K) ≅
      (totalDerivedExtensionScalars.{0,0,0} f').functor.obj (DerivedCategory.Q.obj L) :=
  asIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K) ≪≫ DerivedCategory.Q.mapIso u ≪≫
    (asIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L)).symm

/-- The derived map recovers the given cochain map under the two comparison morphisms. -/
theorem transport_square (u : (Fℤ(f)).obj K ≅ (Fℤ(f')).obj L)
    (hK : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K))
    (hL : IsIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L)) :
    (transport f f' u hK hL).hom ≫ (totalDerivedExtensionScalars.{0,0,0} f').comparison.app L =
      (totalDerivedExtensionScalars.{0,0,0} f).comparison.app K ≫ DerivedCategory.Q.map u.hom := by
  let a := asIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L)
  change ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K ≫
    DerivedCategory.Q.map u.hom ≫ a.inv) ≫ a.hom = _
  erw [Category.assoc, Category.assoc, a.inv_hom_id, Category.comp_id]
  rfl

private theorem comparison_square (u : (Fℤ(f)).obj K ≅ (Fℤ(f')).obj L)
    (v : (Fℤ(g.comp f)).obj K ≅ (Fℤ(g.comp f')).obj L)
    (h : (Fℤ(g)).map u.hom ≫ (Gℤ(f')).inv.app L = (Gℤ(f)).inv.app K ≫ v.hom) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map (DerivedCategory.Q.map u.hom) ≫
        (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((Fℤ(f')).obj L) ≫
        (extensionOfScalarsComplexComp.{0,0} f' g).inv.app L =
      (totalDerivedExtensionScalars.{0,0,0} g).comparison.app ((Fℤ(f)).obj K) ≫
        (extensionOfScalarsComplexComp.{0,0} f g).inv.app K ≫ DerivedCategory.Q.map v.hom := by
  have hq : (extensionOfScalarsComplexGeneral.{0,0,0} g).map u.hom ≫
        (extensionOfScalarsComplexComp.{0,0} f' g).inv.app L =
      (extensionOfScalarsComplexComp.{0,0} f g).inv.app K ≫ DerivedCategory.Q.map v.hom := by
    change DerivedCategory.Q.map ((Fℤ(g)).map u.hom) ≫
      DerivedCategory.Q.map ((Gℤ(f')).inv.app L) =
        DerivedCategory.Q.map ((Gℤ(f)).inv.app K) ≫ DerivedCategory.Q.map v.hom
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have hn := (totalDerivedExtensionScalars.{0,0,0} g).comparison.naturality u.hom
  change (totalDerivedExtensionScalars.{0,0,0} g).functor.map (DerivedCategory.Q.map u.hom) ≫
    _ = _ ≫ (extensionOfScalarsComplexGeneral.{0,0,0} g).map u.hom at hn
  erw [← Category.assoc, hn, Category.assoc, hq]
  rfl

/-- A commutative square with the ordinary composition maps gives the
corresponding square with the total derived composition maps. No comparison
hypothesis on the reduction functor itself is needed. -/
theorem transport_comp (u : (Fℤ(f)).obj K ≅ (Fℤ(f')).obj L)
    (v : (Fℤ(g.comp f)).obj K ≅ (Fℤ(g.comp f')).obj L)
    (hK : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K))
    (hL : IsIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L))
    (hK' : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app K))
    (hL' : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f')).comparison.app L))
    (h : (Fℤ(g)).map u.hom ≫ (Gℤ(f')).inv.app L = (Gℤ(f)).inv.app K ≫ v.hom) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map (transport f f' u hK hL).hom ≫
        (totalDerivedExtensionScalarsComp.{0,0} f' g).hom.app (DerivedCategory.Q.obj L) =
      (totalDerivedExtensionScalarsComp.{0,0} f g).hom.app (DerivedCategory.Q.obj K) ≫
        (transport (g.comp f) (g.comp f') v hK' hL').hom := by
  erw [← cancel_mono ((totalDerivedExtensionScalars.{0,0,0} (g.comp f')).comparison.app L),
    Category.assoc, Category.assoc,
    transport_square, ← totalDerivedExtensionScalarsComp_comparison,
    ← Category.assoc, ← Functor.map_comp, transport_square, Functor.map_comp, Category.assoc,
    comparison_square f f' g u v h, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  erw [Category.assoc _ ((totalDerivedExtensionScalars.{0,0,0} g).comparison.app _),
    totalDerivedExtensionScalarsComp_comparison]
  rfl

/-- Transport in the opposite direction to the given termwise maps.
This lets us compute with Taylor operators on forms and state the result
starting from Jackson cochains. -/
theorem transport_symm_comp (u : (Fℤ(f)).obj K ≅ (Fℤ(f')).obj L)
    (v : (Fℤ(g.comp f)).obj K ≅ (Fℤ(g.comp f')).obj L)
    (hK : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K))
    (hL : IsIso ((totalDerivedExtensionScalars.{0,0,0} f').comparison.app L))
    (hK' : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app K))
    (hL' : IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f')).comparison.app L))
    (h : (Fℤ(g)).map u.hom ≫ (Gℤ(f')).inv.app L = (Gℤ(f)).inv.app K ≫ v.hom) :
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map (transport f' f u.symm hL hK).hom ≫
        (totalDerivedExtensionScalarsComp.{0,0} f g).hom.app (DerivedCategory.Q.obj K) =
      (totalDerivedExtensionScalarsComp.{0,0} f' g).hom.app (DerivedCategory.Q.obj L) ≫
        (transport (g.comp f') (g.comp f) v.symm hL' hK').hom := by
  apply transport_comp
  change (Fℤ(g)).map u.inv ≫ _ = _ ≫ v.inv
  rw [← cancel_epi ((Fℤ(g)).map u.hom), ← Category.assoc, ← Functor.map_comp, u.hom_inv_id,
    (Fℤ(g)).map_id, Category.id_comp, ← Category.assoc, h, Category.assoc, v.hom_inv_id,
    Category.comp_id]

end Derived

end Masullo.ADII.Scholze.RelFrame.Precision
