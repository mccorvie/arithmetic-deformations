module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
import Masullo.PartII.Chapter3.Relative.MixedDiagonal
public import Mathlib.CategoryTheory.Sites.Continuous

/-! Testing continuity on a basis of covers whose overlaps factor through the image. -/

namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open CategoryTheory Opposite
universe u

section
variable {C : Type u} {D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private theorem sheaf_of_basis (P : Cᵒᵖ ⥤ Type (u+1))
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X → ∃ R : Sieve X, R ≤ S ∧ R ∈ J X ∧
      Presieve.IsSheafFor P R.arrows) : Presieve.IsSheaf J P := by
  intro X S hS
  obtain ⟨R, hle, hR, hp⟩ := h X S hS
  refine Presieve.isSheafFor_subsieve_aux P (S := R) hle hp ?_
  intro Y f _
  obtain ⟨U, hU, _, hu⟩ := h Y _ (J.pullback_stable f hR)
  intro x a b ha hb
  apply hu.isSeparatedFor.ext
  exact fun Z i hi => (ha i (hU _ hi)).trans (hb i (hU _ hi)).symm

/-- To verify continuity it suffices to exhibit subfamilies that still cover on
both sites and through whose pairwise overlaps all test arrows factor. -/
public theorem continuous_of_basis (F : C ⥤ D)
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X →
      ∃ (I : Type u) (Y : I → C) (π : ∀ i, Y i ⟶ X),
      (∀ i, S (π i)) ∧ Sieve.ofArrows Y π ∈ J X ∧
      Sieve.ofArrows (fun i => F.obj (Y i)) (fun i => F.map (π i)) ∈ K (F.obj X) ∧
      ∀ (i j : I) (Z : D) (a : Z ⟶ F.obj (Y i)) (b : Z ⟶ F.obj (Y j)),
        a ≫ F.map (π i) = b ≫ F.map (π j) →
        ∃ (W : C) (l : W ⟶ Y i) (r : W ⟶ Y j) (t : Z ⟶ F.obj W),
          l ≫ π i = r ≫ π j ∧ t ≫ F.map l = a ∧ t ≫ F.map r = b) :
    F.IsContinuous J K := by
  constructor
  intro P
  apply sheaf_of_basis
  intro X S hS
  obtain ⟨I, Y, π, hs, hJ, hK, hfac⟩ := h X S hS
  refine ⟨_, ?_, hJ, ?_⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact hs
  have hp := (isSheaf_iff_isSheaf_of_type _ _).mp P.property _ hK
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hp ⊢
  intro x hx
  apply hp x
  intro i j Z a b he
  obtain ⟨W, l, r, t, e, rfl, rfl⟩ := hfac i j Z a b he
  rw [op_comp, op_comp, P.obj.map_comp, P.obj.map_comp]
  exact congrArg (fun z => P.obj.map t.op z) (hx i j W l r e)

end

section Overlaps
open AlgebraicGeometry
open scoped AlgebraicGeometry

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} (T : SmoothSite g N)
  (w z : SmoothOpen g N)
local notation "OpensOf " w:arg => Scheme.Opens (Spec (CommRingCat.of
  (DiagonalChart.coefficient (SmoothChart.chart (SmoothOpen.chart w))
    (SimplexCategory.len (SmoothOpen.a w)) N (SmoothOpen.m w) (SmoothOpen.r w))))

-- The polynomial extension does not depend on which target open was specified.
private theorem subst_indep (U V : OpensOf w) (h : SmoothChart.Arrow g w.chart z.chart)
    (θ : w.a ⟶ z.a) (hm : z.m ≤ w.m) (hr : z.r ≤ w.r) :
    T.subst (s := z) (t := {w with W := U}) h θ hm hr =
      T.subst (s := z) (t := {w with W := V}) h θ hm hr := by
  obtain ⟨l, hl, el⟩ := T.polynomial (s := z) (t := {w with W := U}) h θ hm hr
  obtain ⟨k, hk, ek⟩ := T.polynomial (s := z) (t := {w with W := V}) h θ hm hr
  let σ (x : Fin (w.a.len+1) × w.chart.chart.V) : Fin (z.a.len+1) × z.chart.chart.V :=
    (θ.toOrderHom x.1, ⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩)
  have hs : openScalars (z.chart.point ≫ g) z.chart.chart.U =
      (h.map.appLE _ _ h.lands).hom.comp (openScalars (w.chart.point ≫ g) w.chart.chart.U) := by
    have he := Scheme.Hom.appLE_comp_appLE h.map (w.chart.point ≫ g) ⊤ w.chart.chart.U
      z.chart.chart.U le_top h.lands
    rw [← Category.assoc, h.over] at he
    exact (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ v).hom) he).symm
  have hv : w.chart.chart.kernel w.a.len ≤
      (z.chart.chart.kernel z.a.len).comap (MvPolynomial.rename σ).toRingHom := by
    intro p hp
    let v := (h.map.appLE _ _ h.lands).hom
    have e : (z.chart.chart.evaluation z.a.len) (MvPolynomial.rename σ p) =
        v (w.chart.chart.evaluation w.a.len p) := by
      rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_rename, hs, RingHom.comp_assoc,
        DiagonalChart.evaluation, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
      rfl
    exact e.trans ((congrArg v (RingHom.mem_ker.mp hp)).trans (map_zero v))
  have := z.chart.smooth
  have hu := (diagonalRename N w.chart.chart w.a z.chart.chart z.a σ hv).choose_spec.2.1
  have e : l = k := (hu _ hl).trans (hu _ hk).symm
  subst k
  exact Ideal.Quotient.ringHom_ext (el.trans ek.symm)

/-- On a test with open structure map, arrows with common source and equal simplex
map into two subopens also land in their intersection. -/
public theorem overlap (hw : IsOpenImmersion w.chart.point) (U V : OpensOf w) :
    letI := T.category
    ∀ (a : z ⟶ ({w with W := U} : SmoothOpen g N))
      (b : z ⟶ ({w with W := V} : SmoothOpen g N)), T.simplex a = T.simplex b →
      ∃ c : z ⟶ ({w with W := U ⊓ V} : SmoothOpen g N), T.simplex c = T.simplex a := by
  let := T.category
  intro a b he
  have eq : (T.charts a).map = (T.charts b).map :=
    (cancel_mono w.chart.point).mp ((T.charts a).over.trans (T.charts b).over.symm)
  have hc : T.charts a = T.charts b := by
    generalize T.charts a = x, T.charts b = y at *
    cases x
    cases y
    cases eq
    rfl
  let ca := T.charts a
  let θ := T.simplex a
  have hc' : ca = T.charts b := hc
  have he' : θ = T.simplex b := he
  let l (W : OpensOf w) := T.subst (s := z) (t := {w with W := W}) ca
    θ (T.precision a).1 (T.precision a).2
  have h : z.W ≤ Spec.map (CommRingCat.ofHom (l (U ⊓ V))) ⁻¹ᵁ (U ⊓ V) := by
    rw [Scheme.Hom.preimage_inf]
    apply le_inf
    · rw [show l (U ⊓ V) = l U from subst_indep T w z _ _ _ _ _ _]
      exact T.carries a
    · rw [show l (U ⊓ V) = l V from subst_indep T w z _ _ _ _ _ _]
      dsimp only [l]
      rw [he', hc']
      exact T.carries b
  obtain ⟨c, _, hθ⟩ := (T.arrows (s := z) (t := {w with W := U ⊓ V}) ca
    θ (T.precision a).1 (T.precision a).2 h).exists
  exact ⟨c, hθ⟩

end Overlaps
end Masullo.ADIV.RelativeDiagonal.SmoothTests
