module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Masullo.PartII.Chapter3.Relative.MixedDiagonal
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedKan
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedIntersection
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §4.2.2, p. 23. Restriction of resolutions to a finite chart. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

namespace ChartFibre
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

section
variable {C D E : SmoothChart g} {a b c : SimplexCategory}

-- The same generator calculation as in the smooth model, here for the
-- substitution data of an arbitrary presentation of the site.
private theorem arrow_ext {h k : SmoothChart.Arrow g C D} (e : h.map = k.map) : h = k := by
  cases h
  cases k
  cases e
  rfl

private theorem app_id {Z : Scheme.{u}} (U : Z.Opens) :
    (𝟙 Z : Z ⟶ Z).appLE U U le_rfl = 𝟙 _ := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

private def refl (C : SmoothChart g) : SmoothChart.Arrow g C C where
  map := 𝟙 _
  over := Category.id_comp _
  lands := le_rfl
  members x hx := by rw [app_id]; exact hx

private def chain (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D E) :
    SmoothChart.Arrow g C E where
  map := k.map ≫ h.map
  over := by rw [Category.assoc, h.over, k.over]
  lands := k.lands.trans (k.map.preimage_mono h.lands)
  members x hx := by
    rw [← Scheme.Hom.appLE_comp_appLE k.map h.map _ D.chart.U _ h.lands k.lands]
    exact k.members _ (h.members _ hx)

private def vars (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    Fin (a.len + 1) × C.chart.V → Fin (b.len + 1) × D.chart.V :=
  fun x => (θ.toOrderHom x.1, ⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩)

private theorem vars_refl (C : SmoothChart g) (a : SimplexCategory) :
    vars (refl C) (𝟙 a) = id := by
  funext x
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only [vars, refl, id]
  rw [app_id]
  rfl

private theorem vars_chain (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D E)
    (θ : a ⟶ b) (η : b ⟶ c) : vars (chain h k) (θ ≫ η) = vars k η ∘ vars h θ := by
  funext x
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only [vars, chain, Function.comp_apply]
  rw [← Scheme.Hom.appLE_comp_appLE k.map h.map _ D.chart.U _ h.lands k.lands]
  rfl

private theorem scalar_pullback (h : SmoothChart.Arrow g C D) :
    openScalars (D.point ≫ g) D.chart.U =
      (h.map.appLE _ _ h.lands).hom.comp (openScalars (C.point ≫ g) C.chart.U) := by
  have e := Scheme.Hom.appLE_comp_appLE h.map (C.point ≫ g) ⊤ C.chart.U D.chart.U le_top h.lands
  rw [← Category.assoc, h.over] at e
  have t := congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ v).hom) e
  simp only [CommRingCat.hom_comp] at t
  exact t.symm

private theorem kernel_vars (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    C.chart.kernel a.len ≤
      (D.chart.kernel b.len).comap (MvPolynomial.rename (vars h θ)).toRingHom := by
  intro p hp
  let v := (h.map.appLE _ _ h.lands).hom
  have e : (D.chart.evaluation b.len) (MvPolynomial.rename (vars h θ) p) =
      v (C.chart.evaluation a.len p) := by
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_rename, scalar_pullback h,
      RingHom.comp_assoc, DiagonalChart.evaluation, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    rfl
  exact e.trans ((congrArg v (RingHom.mem_ker.mp hp)).trans (map_zero v))

end

section Geometry
variable (T : SmoothSite g N) {s t w : SmoothOpen g N}

local notation "Q[" s "]" => Spec (CommRingCat.of (DiagonalChart.coefficient
  (SmoothChart.chart (SmoothOpen.chart s)) (SimplexCategory.len (SmoothOpen.a s))
  N (SmoothOpen.m s) (SmoothOpen.r s)))

private def geom (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) : Q[s] ⟶ Q[t] :=
  Spec.map (CommRingCat.ofHom (T.subst (s := s) (t := t) h θ hm hr))

private theorem geom_comp (h : SmoothChart.Arrow g t.chart s.chart)
    (k : SmoothChart.Arrow g w.chart t.chart) (θ : t.a ⟶ s.a) (η : w.a ⟶ t.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) (km : t.m ≤ w.m) (kr : t.r ≤ w.r) :
    geom T (s := s) (t := t) h θ hm hr ≫ geom T (s := t) (t := w) k η km kr =
      geom T (s := s) (t := w) (chain k h) (η ≫ θ) (hm.trans km) (hr.trans kr) := by
  obtain ⟨l, hl, el⟩ := T.polynomial (s := s) (t := t) h θ hm hr
  obtain ⟨p, hp, ep⟩ := T.polynomial (s := t) (t := w) k η km kr
  obtain ⟨v, hv, ev⟩ := T.polynomial (s := s) (t := w) (chain k h) (η ≫ θ)
    (hm.trans km) (hr.trans kr)
  have := s.chart.smooth
  have hu := (diagonalRename N w.chart.chart w.a s.chart.chart s.a _
    (kernel_vars (chain k h) (η ≫ θ))).choose_spec.2.1
  have e : l.comp p = v := by
    refine (hu _ ?_).trans (hu _ hv).symm
    rw [RingHom.comp_assoc, hp, ← RingHom.comp_assoc, hl, RingHom.comp_assoc,
      vars_chain, ← MvPolynomial.rename_comp_rename]
    rfl
  dsimp only [geom]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  rw [← e] at ev
  refine Eq.trans ?_ ev.symm
  exact (congrArg (T.subst (s := s) (t := t) h θ hm hr).comp ep).trans
    (congrArg (fun z => RingHom.comp z p) el)

private theorem open_ext (ht : IsOpenImmersion t.chart.point) :
    letI := T.category
    ∀ {a b : s ⟶ t}, T.simplex a = T.simplex b → a = b := by
  let := T.category
  intro a b he
  have e := arrow_ext (h := T.charts a) (k := T.charts b)
    ((cancel_mono t.chart.point).mp ((T.charts a).over.trans (T.charts b).over.symm))
  exact (T.arrows (s := s) (t := t) _ _ _ _ (T.carries b)).unique ⟨e, he⟩ ⟨rfl, rfl⟩


private theorem change_open (U : (Q[s]).Opens) (V : (Q[t]).Opens)
    (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) :
    geom T (s := {s with W := U}) (t := {t with W := V}) h θ hm hr =
      geom T (s := s) (t := t) h θ hm hr := by
  obtain ⟨a, ha, ea⟩ := T.polynomial
    (s := {s with W := U}) (t := {t with W := V}) h θ hm hr
  obtain ⟨b, hb, eb⟩ := T.polynomial (s := s) (t := t) h θ hm hr
  have := s.chart.smooth
  have hu := (diagonalRename N t.chart.chart t.a s.chart.chart s.a _
    (kernel_vars h θ)).choose_spec.2.1
  obtain rfl : a = b := (hu _ ha).trans (hu _ hb).symm
  exact congrArg (fun v => Spec.map (CommRingCat.ofHom v)) (Ideal.Quotient.ringHom_ext (ea.trans eb.symm))

-- Form the test on the intersection at the simplex and the two orders of
-- the source. Pull both target opens back to it before taking their meet.
private theorem pull_open (ht : IsOpenImmersion t.chart.point)
    (P : SmoothChart g) (p : SmoothChart.Arrow g t.chart P)
    (c : SmoothChart.Arrow g P s.chart) :
    letI := T.category
    ∀ (a : s ⟶ t), let z : SmoothOpen g N := ⟨P, s.a, s.m, s.r, ⊤⟩
      ∃ U : (Q[z]).Opens, s.W ≤ geom T (s := s) (t := z) c (𝟙 s.a) le_rfl le_rfl ⁻¹ᵁ U ∧
        ∀ V : (Q[z]).Opens, V ≤ U → ∃ k : ({z with W := V} : SmoothOpen g N) ⟶ t,
          T.simplex k = T.simplex a := by
  let := T.category
  intro a z
  let m := (T.precision a).1
  let r := (T.precision a).2
  let u := geom T (s := z) (t := t) p (T.simplex (s := s) a) m r
  refine ⟨u ⁻¹ᵁ t.W, ?_, ?_⟩
  · have e : chain p c = T.charts a := arrow_ext ((cancel_mono t.chart.point).mp
      ((chain p c).over.trans (T.charts a).over.symm))
    dsimp only [u]
    erw [← Scheme.Hom.comp_preimage, geom_comp, e, Category.comp_id]
    exact T.carries a
  · intro V hv
    have e := change_open T (s := z) (t := t) V t.W p (T.simplex (s := s) a) m r
    obtain ⟨k, _, hk⟩ := (T.arrows (s := {z with W := V}) (t := t) p (T.simplex (s := s) a) m r
      (show V ≤ geom T (s := {z with W := V}) (t := t) p (T.simplex (s := s) a) m r ⁻¹ᵁ t.W by
        rw [e]; exact hv)).exists
    exact ⟨k, hk⟩

private theorem joint_lift {v : SmoothOpen g N} (ht : IsOpenImmersion t.chart.point)
    (hv : IsOpenImmersion v.chart.point) (hw : IsOpenImmersion w.chart.point) :
    letI := T.category
    ∀ (i : t ⟶ w) (j : v ⟶ w) (a : s ⟶ t) (b : s ⟶ v), a ≫ i = b ≫ j →
      ∃ (z : SmoothOpen g N) (_ : IsOpenImmersion z.chart.point)
        (p : z ⟶ t) (q : z ⟶ v) (c : s ⟶ z),
        Mono (T.simplex c) ∧ p ≫ i = q ≫ j ∧ c ≫ p = a ∧ c ≫ q = b := by
  let := T.category
  intro i j a b hab
  obtain ⟨P, hP, ⟨l⟩, ⟨r⟩, ⟨d⟩⟩ := joint_chart (T.charts i) (T.charts j) (T.charts a) (T.charts b)
  let z : SmoothOpen g N := ⟨P, s.a, s.m, s.r, ⊤⟩
  obtain ⟨U, hu, pu⟩ := pull_open T (s := s) ht P l d a
  obtain ⟨V, hv', qv⟩ := pull_open T (s := s) hv P r d b
  obtain ⟨p, hp⟩ := pu (U ⊓ V) inf_le_left
  obtain ⟨q, hq⟩ := qv (U ⊓ V) inf_le_right
  let Z : SmoothOpen g N := {z with W := U ⊓ V}
  have he := change_open T (s := s) (t := z) s.W (U ⊓ V) d (𝟙 s.a) le_rfl le_rfl
  obtain ⟨c, _, hc⟩ := (T.arrows (s := s) (t := Z) d (𝟙 s.a) le_rfl le_rfl
    (show s.W ≤ geom T (s := s) (t := Z) d (𝟙 s.a) le_rfl le_rfl ⁻¹ᵁ (U ⊓ V) by
      erw [he, Scheme.Hom.preimage_inf]; exact le_inf hu hv')).exists
  refine ⟨Z, hP, p, q, c, ?_, open_ext T hw ?_, open_ext T ht ?_, open_ext T hv ?_⟩
  · rw [hc]; infer_instance
  · erw [(T.compose _ _).2, (T.compose _ _).2, hp, hq, ← (T.compose _ _).2,
      ← (T.compose _ _).2, hab]
  · erw [(T.compose _ _).2, hp, hc, Category.comp_id]
  · erw [(T.compose _ _).2, hq, hc, Category.comp_id]

/-- Restriction to the full subcategory of open-immersion tests preserves
injective presheaves, even for a nonseparated base. Only intersections
inside a *common affine target* occur in the Kan extension criterion. -/
public theorem restrict_injective [Smooth g] :
    letI := T.category
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful],
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
      ∀ (M : (SmoothOpen g N)ᵒᵖ ⥤ ModuleCat.{u} A) [Injective M],
        Injective (H.op ⋙ M) := by
  let := T.category
  intro H hf hi him M hM
  apply injective_on_image H A _ _ M
  · intro U V W hu hv hw i j Z a b h
    obtain ⟨z, hz, p, q, c, _, h₁, h₂, h₃⟩ := joint_lift T ((him _).mp hu)
      ((him _).mp hv) ((him _).mp hw) i j a b h
    exact ⟨z, (him _).mpr hz, p, q, c, h₁, h₂, h₃⟩
  · intro U V hu hv i j Z a h
    have ht := (him _).mp hu
    obtain ⟨z, hz, p, q, c, hm, h₁, h₂, h₃⟩ := joint_lift T ht ht ((him _).mp hv) i j a a h
    have e : p = q := by
      apply open_ext T ht
      rw [← cancel_mono (T.simplex c), ← (T.compose _ _).2, ← (T.compose _ _).2, h₂, h₃]
    exact ⟨z, (him _).mpr hz, p, c, h₁.trans (by rw [e]), h₂⟩

private theorem geom_refl (s : SmoothOpen g N) :
    geom T (s := s) (t := s) (refl s.chart) (𝟙 s.a) le_rfl le_rfl = 𝟙 _ := by
  obtain ⟨k, hk, ek⟩ := T.polynomial (s := s) (t := s) (refl s.chart) (𝟙 s.a) le_rfl le_rfl
  have := s.chart.smooth
  have hu := (diagonalRename N s.chart.chart s.a s.chart.chart s.a _
    (kernel_vars (refl s.chart) (𝟙 s.a))).choose_spec.2.1
  have e : k = RingHom.id _ := by
    refine (hu _ hk).trans (hu _ ?_).symm
    rw [vars_refl, MvPolynomial.rename_id]
    rfl
  rw [e] at ek
  refine Eq.trans ?_ (Spec.map_id _)
  exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext ek))

private theorem hom_ext :
    letI := T.category
    ∀ {a b : s ⟶ t}, (T.charts a).map = (T.charts b).map → T.simplex a = T.simplex b → a = b := by
  let := T.category
  intro a b he hs
  exact (T.arrows (s := s) (t := t) _ _ _ _ (T.carries b)).unique
    ⟨arrow_ext he, hs⟩ ⟨rfl, rfl⟩

variable (s) in
private theorem chart_inclusion {U V : (Q[s]).Opens} (l : U ⟶ V) :
    letI := T.category
    ∃ k : ({s with W := U} : SmoothOpen g N) ⟶ ({s with W := V} : SmoothOpen g N),
      (T.charts k).map = 𝟙 _ ∧ T.simplex k = 𝟙 _ := by
  let := T.category
  have he := change_open T (s := s) (t := s) U V (refl s.chart) (𝟙 s.a) le_rfl le_rfl
  rw [geom_refl] at he
  obtain ⟨k, hk, hθ⟩ := (T.arrows (s := {s with W := U}) (t := {s with W := V}) (refl s.chart)
    (𝟙 s.a) le_rfl le_rfl (show U ≤ geom T (s := {s with W := U}) (t := {s with W := V})
      (refl s.chart) (𝟙 s.a) le_rfl le_rfl ⁻¹ᵁ V by rw [he]; exact leOfHom l)).exists
  exact ⟨k, congrArg SmoothChart.Arrow.map hk, hθ⟩

/-- The opens of a smooth test with all its substitution indices fixed. -/
private def smoothOpens (s : SmoothOpen g N) :
    letI := T.category
    (Q[s]).Opens ⥤ SmoothOpen g N := by
  let := T.category
  refine { obj := fun V => {s with W := V}
           map := fun l => (chart_inclusion T s l).choose
           map_id := ?_
           map_comp := ?_ }
  · intro V
    exact hom_ext T ((chart_inclusion T s (𝟙 V)).choose_spec.1.trans (T.identity _).1.symm)
      ((chart_inclusion T s (𝟙 V)).choose_spec.2.trans (T.identity _).2.symm)
  · intro U V W a b
    apply hom_ext T
    · rw [(T.compose _ _).1, (chart_inclusion T s a).choose_spec.1,
        (chart_inclusion T s b).choose_spec.1, Category.id_comp]
      exact (chart_inclusion T s (a ≫ b)).choose_spec.1
    · rw [(T.compose _ _).2, (chart_inclusion T s a).choose_spec.2,
        (chart_inclusion T s b).choose_spec.2, Category.id_comp]
      exact (chart_inclusion T s (a ≫ b)).choose_spec.2

private theorem smooth_factor (s : SmoothOpen g N) {U V W : (Q[s]).Opens}
    (l : U ⟶ W) (r : V ⟶ W) :
    letI := T.category
    ∀ (a : w ⟶ (smoothOpens T s).obj U) (b : w ⟶ (smoothOpens T s).obj V),
      a ≫ (smoothOpens T s).map l = b ≫ (smoothOpens T s).map r →
      ∃ c : w ⟶ (smoothOpens T s).obj (U ⊓ V),
        c ≫ (smoothOpens T s).map (homOfLE inf_le_left) = a ∧
        c ≫ (smoothOpens T s).map (homOfLE inf_le_right) = b := by
  let := T.category
  intro a b hab
  have hc : (T.charts a).map = (T.charts b).map := by
    have e := congrArg (fun k => (T.charts k).map) hab
    erw [(T.compose _ _).1, (T.compose _ _).1, show (T.charts ((smoothOpens T s).map l)).map =
      𝟙 _ from (chart_inclusion T s l).choose_spec.1, show (T.charts ((smoothOpens T s).map r)).map =
      𝟙 _ from (chart_inclusion T s r).choose_spec.1, Category.comp_id, Category.comp_id] at e
    exact e
  have hp : T.simplex a = T.simplex b := by
    have e := congrArg T.simplex hab
    erw [(T.compose _ _).2, (T.compose _ _).2, show T.simplex ((smoothOpens T s).map l) =
      𝟙 _ from (chart_inclusion T s l).choose_spec.2, show T.simplex ((smoothOpens T s).map r) =
      𝟙 _ from (chart_inclusion T s r).choose_spec.2, Category.id_comp, Category.id_comp] at e
    exact e
  let h : SmoothChart.Arrow g s.chart w.chart := T.charts (t := (smoothOpens T s).obj U) a
  let θ : s.a ⟶ w.a := T.simplex (t := (smoothOpens T s).obj U) a
  let hm : w.m ≤ s.m := (T.precision a).1
  let hr : w.r ≤ s.r := (T.precision a).2
  have lands : w.W ≤ geom T (s := w) (t := {s with W := U ⊓ V}) h θ hm hr ⁻¹ᵁ (U ⊓ V) := by
    rw [change_open T (s := w) (t := s) w.W (U ⊓ V), Scheme.Hom.preimage_inf]
    apply le_inf
    · rw [← change_open T (s := w) (t := s) w.W U]
      exact T.carries a
    · rw [← change_open T (s := w) (t := s) w.W V,
        show h = T.charts (t := (smoothOpens T s).obj V) b from arrow_ext hc,
        show θ = T.simplex (t := (smoothOpens T s).obj V) b from hp]
      exact T.carries b
  obtain ⟨c, e, p⟩ := (T.arrows (s := w) (t := (smoothOpens T s).obj (U ⊓ V)) h θ hm hr lands).exists
  have aux {D : (Q[s]).Opens} (i : U ⊓ V ⟶ D) :
      (T.charts (c ≫ (smoothOpens T s).map i)).map = (T.charts a).map ∧
      T.simplex (c ≫ (smoothOpens T s).map i) = T.simplex a := by
    erw [(T.compose _ _).1, (T.compose _ _).2,
      show (T.charts ((smoothOpens T s).map i)).map = 𝟙 _ from (chart_inclusion T s i).choose_spec.1,
      show T.simplex ((smoothOpens T s).map i) = 𝟙 _ from (chart_inclusion T s i).choose_spec.2,
      Category.comp_id, Category.id_comp, e, p]
    exact ⟨rfl, rfl⟩
  have l₁ := aux (homOfLE inf_le_left)
  have l₂ := aux (homOfLE inf_le_right)
  exact ⟨c, hom_ext T l₁.1 l₁.2, hom_ext T (l₂.1.trans hc) (l₂.2.trans hp)⟩

private theorem inclusion_geom (s : SmoothOpen g N)
    {U V : (Q[s]).Opens} (l : U ⟶ V) :
    letI := T.category
    let k := (smoothOpens T s).map l
    geom T (s := (smoothOpens T s).obj U) (t := (smoothOpens T s).obj V)
      (T.charts k) (T.simplex k) (T.precision k).1 (T.precision k).2 = 𝟙 (Q[s]) := by
  let := T.category
  intro k
  have hk : T.charts k = refl s.chart := arrow_ext (chart_inclusion T s l).choose_spec.1
  have hθ : T.simplex k = 𝟙 s.a := (chart_inclusion T s l).choose_spec.2
  rw [hk, hθ]
  exact (change_open T (s := s) (t := s) U V (refl s.chart) (𝟙 s.a)
    le_rfl le_rfl).trans (geom_refl T s)

private theorem restrict_id {Z : Scheme.{u}} {U V : Z.Opens} (l : U ⟶ V)
    (φ : Z ⟶ Z) (hφ : φ = 𝟙 _) (hle : U ≤ φ ⁻¹ᵁ V) (x : Γ(Z, V)) :
    (φ.appLE V U hle).hom x = (Z.presheaf.map l.op).hom x := by
  subst φ
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

/-- On an arbitrary smooth test the inclusions of its chart opens form a
continuous and cocontinuous functor which retains injective presheaves.
In particular this applies to charts outside the image of restriction. -/
public theorem smooth_fibre (s : SmoothOpen g N) :
    letI := T.category
    ∃ B : (Q[s]).Opens ⥤ SmoothOpen g N, (∀ V, B.obj V = {s with W := V}) ∧
      B.IsContinuous (Opens.grothendieckTopology (Q[s])) T.topology ∧
      B.IsCocontinuous (Opens.grothendieckTopology (Q[s])) T.topology ∧
      (∀ (M : (SmoothOpen g N)ᵒᵖ ⥤ ModuleCat.{u} A) [Injective M], Injective (B.op ⋙ M)) ∧
      ∃ e : ∀ V, T.sheaf.obj.obj (op (B.obj V)) ≃+ ((Q[s]).presheaf.obj (op V)),
        ∀ {U V} (l : U ⟶ V) (x : T.sheaf.obj.obj (op (B.obj V))),
          e U (T.sheaf.obj.map (B.map l).op x) = ((Q[s]).presheaf.map l.op).hom (e V x) := by
  let := T.category
  refine ⟨smoothOpens T s, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply Functor.isContinuous_of_coverPreserving
    · constructor
      intro F Z R x hx U V W a b l r hl hr he
      obtain ⟨c, rfl, rfl⟩ := smooth_factor T s l r a b he
      rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (fun z => F.obj.map c.op z) (hx (homOfLE inf_le_left)
        (homOfLE inf_le_right) hl hr (Subsingleton.elim _ _))
    · constructor
      intro U S hs
      apply (T.covers _ _).mpr
      intro x hx
      obtain ⟨V, l, hv, hV⟩ := hs x hx
      exact ⟨V, leOfHom l, hV, (smoothOpens T s).map l, (chart_inclusion T s l).choose_spec.1,
        (chart_inclusion T s l).choose_spec.2, V, l, 𝟙 _, hv, (Category.id_comp _).symm⟩
  · constructor
    intro U S hs x hx
    obtain ⟨V, hV, hxV, k, hk, hp, hv⟩ := (T.covers _ _).mp hs x hx
    let i : V ⟶ U := homOfLE hV
    have he : (smoothOpens T s).map i = k :=
      hom_ext T ((chart_inclusion T s i).choose_spec.1.trans hk.symm)
        ((chart_inclusion T s i).choose_spec.2.trans hp.symm)
    exact ⟨V, i, show S ((smoothOpens T s).map i) by rwa [he], hxV⟩
  · intro M hM
    apply injective_on_opens (smoothOpens T s) A _ M
    intro U V W l r Z a b h
    obtain ⟨c, h₁, h₂⟩ := smooth_factor T s l r a b h
    exact ⟨_, homOfLE inf_le_left, homOfLE inf_le_right, c, h₁, h₂⟩
  · let equiv (V : (Q[s]).Opens) :
        T.sheaf.obj.obj (op ({s with W := V} : SmoothOpen g N)) ≃+ Γ(Q[s], V) :=
      (T.sections {s with W := V}).toRingEquiv.toAddEquiv
    refine ⟨equiv, ?_⟩
    intro U V l x
    let k := (chart_inclusion T s l).choose
    have hg := inclusion_geom T s l
    have h := restrict_id l _ hg (T.carries k) (equiv V x)
    exact (T.restricts k x).trans h

end Geometry


section Opens
variable [Smooth g] (T : SmoothSite g N)

/-- Inclusion of the Zariski opens of one finite chart, with all indices fixed. -/
@[expose] public def opens (N : Normalization G) (i : PrecisionIndex g) :
    (i.scheme N).Opens ⥤ PrismaticOpen N g where
  obj W := ⟨i, W⟩
  map {V W} h := PrismaticOpen.inclusion ⟨i, W⟩ V (leOfHom h)
  map_id _ := (PrismaticOpen.Hom.eq_iff _ _).2 rfl
  map_comp _ _ := (PrismaticOpen.Hom.eq_iff _ _).2 (Category.comp_id _).symm

private theorem inf_factor (i : PrecisionIndex g)
    {U V W : (i.scheme N).Opens} (l : U ⟶ W) (r : V ⟶ W)
    {Z : PrismaticOpen N g} (a : Z ⟶ (opens N i).obj U) (b : Z ⟶ (opens N i).obj V)
    (e : a ≫ (opens N i).map l = b ≫ (opens N i).map r) :
    ∃ c : Z ⟶ (opens N i).obj (U ⊓ V),
      c ≫ (opens N i).map (homOfLE inf_le_left) = a ∧
      c ≫ (opens N i).map (homOfLE inf_le_right) = b := by
  have h : (a.indices : i ⟶ Z.index) = (b.indices : i ⟶ Z.index) :=
    (Category.id_comp _).symm.trans ((congrArg PrismaticOpen.Hom.indices e).trans
      (Category.id_comp _))
  have hb : Z.W ≤ PrecisionIndex.schemeMap N a.indices ⁻¹ᵁ V := by
    rw [h]
    exact b.carries
  refine ⟨⟨a.indices, fun _ hx => ⟨a.carries hx, hb hx⟩⟩, ?_, ?_⟩
  · exact (PrismaticOpen.Hom.eq_iff _ _).mpr (Category.id_comp _)
  · exact (PrismaticOpen.Hom.eq_iff _ _).mpr ((Category.id_comp _).trans h)

open TopologicalSpace

/-- The inclusion of all opens of a finite chart pulls sheaves back exactly. -/
public theorem opens_sites (N : Normalization G) (i : PrecisionIndex g) :
    (opens N i).IsContinuous (Opens.grothendieckTopology (i.scheme N)) (PrismaticOpen.topology g N) ∧
    (opens N i).IsCocontinuous (Opens.grothendieckTopology (i.scheme N)) (PrismaticOpen.topology g N) := by
  constructor
  · apply Functor.isContinuous_of_coverPreserving
    · constructor
      intro F Z R x hx U V W a b l r hl hr he
      obtain ⟨c, rfl, rfl⟩ := inf_factor i l r a b he
      rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
      exact congrArg (fun z => F.obj.map c.op z) (hx (homOfLE inf_le_left)
        (homOfLE inf_le_right) hl hr (Subsingleton.elim _ _))
    · constructor
      intro U S hs
      apply (PrismaticOpen.mem_topology g N _ _).mpr
      intro x hx
      obtain ⟨V, l, hv, hV⟩ := hs x hx
      exact ⟨V, leOfHom l, hV, V, l, 𝟙 _, hv, (Category.id_comp _).symm⟩
  · constructor
    intro U S hs x hx
    obtain ⟨V, hV, hxV, hv⟩ := (PrismaticOpen.mem_topology g N _ _).mp hs x hx
    exact ⟨V, homOfLE hV, hv, hxV⟩

/-- The small-site resolution also restricts to injectives on a chart. -/
public theorem opens_injective (N : Normalization G) (i : PrecisionIndex g)
    (M : (PrismaticOpen N g)ᵒᵖ ⥤ ModuleCat.{u} A) [Injective M] :
    Injective ((opens N i).op ⋙ M) := by
  apply injective_on_opens (opens N i) A _ M
  intro U V W l r Z a b h
  obtain ⟨c, h₁, h₂⟩ := inf_factor i l r a b h
  exact ⟨_, homOfLE inf_le_left, homOfLE inf_le_right, c, h₁, h₂⟩

end Opens
end ChartFibre
end Masullo.ADIV.RelativeDiagonal.SmoothTests
