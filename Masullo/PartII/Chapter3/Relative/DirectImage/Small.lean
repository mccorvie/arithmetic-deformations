module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
import Masullo.PartII.Chapter3.Relative.MixedDiagonal

/-! Smallness of the smooth test site. First bound the possible affine test schemes
up to isomorphism, then change representatives with their generating sets and opens. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

section Schemes

private theorem representatives (S : Scheme.{u}) :
    ∃ (I : Type u) (Z : I → Scheme.{u}), ∀ (R : CommRingCat.{u}) (p : Spec R ⟶ S),
      Smooth p → ∃ i, Nonempty (Z i ≅ Spec R) := by
  let P : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  let C := P.CostructuredArrow ⊤ Scheme.Spec S
  have : EssentiallySmall.{u} C := essentiallySmall_costructuredArrow_Spec (X := S) P le_rfl
  let e := equivSmallModel.{u} C
  let F : C ⥤ Scheme.{u} := MorphismProperty.CostructuredArrow.forget P ⊤ Scheme.Spec S ⋙
    CostructuredArrow.proj _ _ ⋙ Scheme.Spec
  refine ⟨_, fun i => F.obj (e.inverse.obj i), fun R p hp => ?_⟩
  let c : C := MorphismProperty.CostructuredArrow.mk ⊤ p (inferInstanceAs (LocallyOfFiniteType p))
  exact ⟨e.functor.obj c, ⟨F.mapIso (e.unitIso.symm.app c)⟩⟩

private theorem affine_representatives (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    ∃ (I : Type u) (Z : I → Scheme.{u}), ∀ s : SmoothChart g, ∃ i, Nonempty (Z i ≅ s.test) := by
  obtain ⟨I, Z, h⟩ := representatives (Spec (CommRingCat.of (A ⧸ G.I)))
  refine ⟨I, Z, fun s => ?_⟩
  have : IsIso s.chart.U.ι := by
    rw [s.whole]
    exact inferInstanceAs (IsIso s.test.topIso.hom)
  let e := s.chart.affine.isoSpec.symm ≪≫ asIso s.chart.U.ι
  have := s.smooth
  obtain ⟨i, ⟨v⟩⟩ := h _ (e.hom ≫ s.point ≫ g) inferInstance
  exact ⟨i, ⟨v ≪≫ e⟩⟩

private structure Data (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
    (Z : Scheme.{u}) where
  point : Z ⟶ Y
  smooth : Smooth (point ≫ g)
  chart : DiagonalChart (point ≫ g)
  whole : chart.U = ⊤
  a : SimplexCategory
  m : ℕ+
  r : ℕ+
  W : (Spec (CommRingCat.of (chart.coefficient a.len N m r))).Opens

private def pack {Z : Scheme.{u}} (d : Data g N Z) : SmoothOpen g N :=
  ⟨⟨Z, d.point, d.smooth, d.chart, d.whole⟩, d.a, d.m, d.r, d.W⟩

private theorem pack_surjective {Z : Scheme.{u}} (s : SmoothOpen g N) (h : Z = s.chart.test) :
    ∃ d : Data g N Z, pack d = s := by
  subst Z
  exact ⟨⟨s.chart.point, s.chart.smooth, s.chart.chart, s.chart.whole, s.a, s.m, s.r, s.W⟩, rfl⟩

end Schemes

section Charts

private theorem app_id {Z : Scheme.{u}} (U : Z.Opens) :
    (𝟙 Z : Z ⟶ Z).appLE U U le_rfl = 𝟙 _ := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

private theorem app_inverse {Z W : Scheme.{u}} (p : Z ⟶ W) (q : W ⟶ Z) (e : p ≫ q = 𝟙 _)
    {U : Z.Opens} {V : W.Opens} (hp : U ≤ p ⁻¹ᵁ V) (hq : V ≤ q ⁻¹ᵁ U) :
    q.appLE U V hq ≫ p.appLE V U hp = 𝟙 _ := by
  have h (f : Z ⟶ Z) (hf : f = 𝟙 _) (hu : U ≤ f ⁻¹ᵁ U) : f.appLE U U hu = 𝟙 _ := by
    subst f
    exact app_id U
  rw [Scheme.Hom.appLE_comp_appLE]
  exact h _ e _

private theorem rebase (s : SmoothChart g) {Z : Scheme.{u}} (e : Z ≅ s.test) :
    ∃ (t : SmoothChart g), t.test = Z ∧
      ∃ (h : SmoothChart.Arrow g s t) (k : SmoothChart.Arrow g t s),
        h.map ≫ k.map = 𝟙 _ ∧ k.map ≫ h.map = 𝟙 _ := by
  classical
  have hh : (⊤ : Z.Opens) ≤ e.hom ⁻¹ᵁ s.chart.U := by rw [s.whole]; exact le_top
  have hi : s.chart.U ≤ e.inv ⁻¹ᵁ (⊤ : Z.Opens) := le_top
  let v := e.hom.appLE s.chart.U ⊤ hh
  let w := e.inv.appLE ⊤ s.chart.U hi
  have hv : v ≫ w = 𝟙 _ := app_inverse e.inv e.hom e.inv_hom_id hi hh
  have hw : w ≫ v = 𝟙 _ := app_inverse e.hom e.inv e.hom_inv_id hh hi
  let V := s.chart.V.image (fun x => v x)
  let y (z : s.chart.V) : V := ⟨v z.val, Finset.mem_image_of_mem _ z.property⟩
  let p := e.hom ≫ s.point
  have hsc : openScalars (p ≫ g) ⊤ = v.hom.comp (openScalars (s.point ≫ g) s.chart.U) := by
    have h := Scheme.Hom.appLE_comp_appLE e.hom (s.point ≫ g) ⊤ s.chart.U ⊤ le_top hh
    rw [← Category.assoc] at h
    exact (congrArg (fun z => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ z).hom) h).symm
  let C : DiagonalChart (p ≫ g) :=
    { U := ⊤
      affine := (top_unique hh) ▸ s.chart.affine.preimage_of_isIso e.hom
      V := V
      generates := by
        intro x
        obtain ⟨b, hb⟩ := s.chart.generates (w x)
        refine ⟨MvPolynomial.rename y b, ?_⟩
        rw [MvPolynomial.eval₂Hom_rename, hsc]
        exact (MvPolynomial.map_eval₂Hom (openScalars (s.point ≫ g) s.chart.U)
          (Subtype.val : s.chart.V → _) v.hom b).symm.trans
          ((congrArg (fun z => v z) hb).trans (ConcreteCategory.congr_hom hw x)) }
  have := s.smooth
  let t : SmoothChart g := ⟨Z, p, by dsimp only [p]; rw [Category.assoc]; infer_instance, C, rfl⟩
  refine ⟨t, rfl, ⟨e.hom, rfl, hh, fun _ hx => Finset.mem_image_of_mem _ hx⟩,
    ⟨e.inv, ?_, hi, ?_⟩, e.hom_inv_id, e.inv_hom_id⟩
  · exact e.inv_hom_id_assoc _
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (show x ∈ V from hx)
    change w (v z) ∈ s.chart.V
    rw [show w (v z) = z from ConcreteCategory.congr_hom hv z]
    exact hz

end Charts


section Opens

variable {C D : SmoothChart g} (T : SmoothSite g N)
  (a : SimplexCategory) (m r : ℕ+)

local notation "B[" C "]" => DiagonalChart.coefficient (SmoothChart.chart C)
  (SimplexCategory.len a) N m r
local notation "Op[" C "]" => Scheme.Opens (Spec (CommRingCat.of B[C]))

private def subst (h : SmoothChart.Arrow g C D) (U : Op[C]) (V : Op[D]) : B[C] →+* B[D] :=
  T.subst (s := ⟨D, a, m, r, V⟩) (t := ⟨C, a, m, r, U⟩) h (𝟙 a) le_rfl le_rfl

private def index (h : SmoothChart.Arrow g C D) :
    Fin (a.len + 1) × C.chart.V → Fin (a.len + 1) × D.chart.V :=
  fun x => (x.1, ⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩)

private theorem inverse_index (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D C)
    (e : k.map ≫ h.map = 𝟙 _) :
    index a k ∘ index a h = id := by
  funext x
  exact Prod.ext rfl (Subtype.ext
    (ConcreteCategory.congr_hom (app_inverse _ _ e k.lands h.lands) x.2.val))

private theorem subst_inverse (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D C)
    (e : k.map ≫ h.map = 𝟙 _) (U U' : Op[C]) (V V' : Op[D]) :
    (subst T a m r k V' U').comp (subst T a m r h U V) = RingHom.id _ := by
  obtain ⟨l, hl, el⟩ := T.polynomial
    (s := ⟨D, a, m, r, V⟩) (t := ⟨C, a, m, r, U⟩) h (𝟙 a) le_rfl le_rfl
  obtain ⟨p, hp, ep⟩ := T.polynomial
    (s := ⟨C, a, m, r, U'⟩) (t := ⟨D, a, m, r, V'⟩) k (𝟙 a) le_rfl le_rfl
  change l.comp (C.chart.polynomialMap a.len N) =
    (D.chart.polynomialMap a.len N).comp (MvPolynomial.rename (index a h)).toRingHom at hl
  change p.comp (D.chart.polynomialMap a.len N) =
    (C.chart.polynomialMap a.len N).comp (MvPolynomial.rename (index a k)).toRingHom at hp
  have := C.smooth
  have hi : C.chart.kernel a.len ≤
      (C.chart.kernel a.len).comap (MvPolynomial.rename id).toRingHom := by
    rw [MvPolynomial.rename_id]; exact le_rfl
  have hu := (diagonalRename N C.chart a C.chart a id hi).choose_spec.2.1
  have hid : p.comp l = RingHom.id _ := by
    refine (hu _ ?_).trans (hu _ ?_).symm
    · rw [RingHom.comp_assoc, hl, ← RingHom.comp_assoc, hp, RingHom.comp_assoc,
        ← inverse_index a h k e, ← MvPolynomial.rename_comp_rename]
      rfl
    · rw [MvPolynomial.rename_id]
      rfl
  apply Ideal.Quotient.ringHom_ext
  exact (congrArg (subst T a m r k V' U').comp el).trans
    ((congrArg (fun q => RingHom.comp q l) ep).trans
      (congrArg (Ideal.Quotient.mk (C.chart.precisionIdeal a.len N m r)).comp hid))

private theorem subst_independent (h : SmoothChart.Arrow g C D)
    (k : SmoothChart.Arrow g D C) (e : h.map ≫ k.map = 𝟙 _) (e' : k.map ≫ h.map = 𝟙 _)
    (U : Op[C]) (V : Op[D]) :
    subst T a m r h U V = subst T a m r h U ⊤ := by
  calc
    _ = ((subst T a m r h U ⊤).comp (subst T a m r k V U)).comp (subst T a m r h U V) := by
      rw [subst_inverse T a m r k h e]; rfl
    _ = _ := by rw [RingHom.comp_assoc, subst_inverse T a m r h k e']; rfl



private theorem eq_id (s : SmoothOpen g N) :
    letI := T.category
    ∀ p : s ⟶ s, (T.charts p).map = 𝟙 _ → T.simplex p = 𝟙 _ → p = 𝟙 s := by
  let := T.category
  intro p hp hθ
  have e : T.charts p = T.charts (𝟙 s) := by
    have he := hp.trans (T.identity s).1.symm
    generalize T.charts p = x, T.charts (𝟙 s) = y at *
    cases x
    cases y
    cases he
    rfl
  exact (T.arrows (s := s) (t := s) _ _ _ _ (T.carries p)).unique
    ⟨rfl, rfl⟩ ⟨e.symm, (T.identity s).2.trans hθ.symm⟩

private theorem move_open (s : SmoothOpen g N) {D : SmoothChart g}
    (h : SmoothChart.Arrow g s.chart D) (k : SmoothChart.Arrow g D s.chart)
    (e : h.map ≫ k.map = 𝟙 _) (e' : k.map ≫ h.map = 𝟙 _) :
    letI := T.category
    ∃ t : SmoothOpen g N, t.chart = D ∧ Nonempty (t ≅ s) := by
  let := T.category
  let l := subst T s.a s.m s.r h s.W ⊤
  let V := Spec.map (CommRingCat.ofHom l) ⁻¹ᵁ s.W
  let t : SmoothOpen g N := ⟨D, s.a, s.m, s.r, V⟩
  have hv : V ≤ Spec.map (CommRingCat.ofHom (subst T s.a s.m s.r h s.W V)) ⁻¹ᵁ s.W := by
    rw [subst_independent T _ _ _ h k e e']
  let p := subst T s.a s.m s.r k V s.W
  have hu : s.W ≤ Spec.map (CommRingCat.ofHom p) ⁻¹ᵁ V := by
    have he : CommRingCat.ofHom l ≫ CommRingCat.ofHom p = 𝟙 _ :=
      CommRingCat.hom_ext (subst_inverse T _ _ _ h k e' s.W s.W ⊤ V)
    have hc : Spec.map (CommRingCat.ofHom p) ≫ Spec.map (CommRingCat.ofHom l) = 𝟙 _ := by
      rw [← Spec.map_comp, he, Spec.map_id]
    change s.W ≤ (Spec.map (CommRingCat.ofHom p) ≫ Spec.map (CommRingCat.ofHom l)) ⁻¹ᵁ s.W
    rw [hc]
    exact le_rfl
  obtain ⟨j, hj, hj'⟩ := (T.arrows (s := t) (t := s) h (𝟙 s.a) le_rfl le_rfl hv).exists
  obtain ⟨i, hi, hi'⟩ := (T.arrows (s := s) (t := t) k (𝟙 s.a) le_rfl le_rfl hu).exists
  refine ⟨t, rfl, ⟨⟨j, i, eq_id T t _ ?_ ?_, eq_id T s _ ?_ ?_⟩⟩⟩
  · rw [(T.compose j i).1, hj, hi]
    exact e
  · rw [(T.compose j i).2, hj', hi', Category.id_comp]
  · rw [(T.compose i j).1, hj, hi]
    exact e'
  · rw [(T.compose i j).2, hj', hi', Category.id_comp]

end Opens

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The large smooth test category is
essentially small. Generators, positions, precisions and opens all belong
to small types once one fixes a representative of the affine test scheme. -/
public theorem small (T : SmoothSite g N) :
    letI := T.category
    EssentiallySmall.{u} (SmoothOpen g N) := by
  let := T.category
  obtain ⟨I, Z, hZ⟩ := affine_representatives g
  let f : (Σ i, Data g N (Z i)) → Skeleton (SmoothOpen g N) := fun p => toSkeleton (pack p.2)
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective (f := f) ?_, inferInstance⟩
  intro x
  let s := (fromSkeleton _).obj x
  obtain ⟨i, ⟨e⟩⟩ := hZ s.chart
  obtain ⟨D, hD, h, k, hk, kh⟩ := rebase s.chart e
  obtain ⟨t, ht, et⟩ := move_open T s h k hk kh
  obtain ⟨d, hd⟩ := pack_surjective t (hD.symm.trans (congrArg SmoothChart.test ht.symm))
  refine ⟨⟨i, d⟩, ?_⟩
  change toSkeleton (pack d) = x
  rw [hd]
  exact (toSkeleton_eq_toSkeleton_iff.mpr et).trans (toSkeleton_fromSkeleton_obj x)

end Masullo.ADIV.RelativeDiagonal.SmoothTests
