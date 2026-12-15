module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
import Masullo.PartII.Chapter3.Relative.MixedDiagonal
public import Masullo.PartII.Chapter3.Relative.DirectImage.Sites
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionCovers
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2, p. 23. Restriction from smooth tests to affine open charts. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {p : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

section Charts

-- A change of scheme identifying the two specified lists of generators.
private structure Presentation (C : DiagonalChart g) (D : SmoothChart g) where
  immersion : IsOpenImmersion D.point
  range_eq : Set.range D.point = C.U
  lands : D.chart.U ≤ D.point ⁻¹ᵁ C.U
  e : Γ(Y, C.U) ≅ Γ(D.test, D.chart.U)
  eq_app : e.hom = D.point.appLE _ _ lands
  members : ∀ x, e.hom x ∈ D.chart.V ↔ x ∈ C.V

private theorem pull_scalar (u : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (h : V ≤ u ⁻¹ᵁ U) :
    openScalars (u ≫ g) V = (u.appLE _ _ h).hom.comp (openScalars g U) := by
  have e := Scheme.Hom.appLE_comp_appLE u g ⊤ U V le_top h
  exact (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ v).hom) e).symm

private theorem transport_generators {R S : CommRingCat.{u}} (e : R ≅ S)
    (a : (A ⧸ G.I) →+* R) (b : (A ⧸ G.I) →+* S) (h : b = e.hom.hom.comp a)
    (V : Finset R) (W : Finset S) (hm : ∀ x ∈ V, e.hom x ∈ W)
    (hv : Function.Surjective (MvPolynomial.eval₂Hom a (Subtype.val : V → R))) :
    Function.Surjective (MvPolynomial.eval₂Hom b (Subtype.val : W → S)) := by
  intro x
  obtain ⟨z, hz⟩ := hv (e.inv x)
  let y (i : V) : W := ⟨e.hom i.val, hm _ i.property⟩
  refine ⟨MvPolynomial.rename y z, ?_⟩
  rw [MvPolynomial.eval₂Hom_rename, h]
  exact (MvPolynomial.map_eval₂Hom a (Subtype.val : V → R) e.hom.hom z).symm.trans
    ((congrArg (fun t => e.hom t) hz).trans (ConcreteCategory.congr_hom e.inv_hom_id x))

private theorem present [Smooth g] (C : DiagonalChart g) :
    ∃ D : SmoothChart g, Nonempty (Presentation C D) ∧
      ∃ e : D.test ≅ C.U.toScheme, e.hom ≫ C.U.ι = D.point := by
  classical
  let e := asIso (C.U.ι.appLE C.U ⊤ C.U.ι_preimage_self.ge)
  let W := C.V.image (fun x => e.hom x)
  have : IsAffine C.U.toScheme := C.affine
  let D : DiagonalChart (C.U.ι ≫ g) :=
    ⟨⊤, isAffineOpen_top _, W, transport_generators e _ _ (pull_scalar _ _ _ _) C.V W
      (fun _ hx => Finset.mem_image_of_mem _ hx) C.generates⟩
  refine ⟨⟨C.U.toScheme, C.U.ι, inferInstance, D, rfl⟩,
    ⟨⟨inferInstance, C.U.range_ι, C.U.ι_preimage_self.ge, e, rfl, ?_⟩⟩,
    Iso.refl _, Category.id_comp _⟩
  intro x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_image_of_mem _ hx⟩
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (show e.hom x ∈ W from hx)
  exact (e.commRingCatIsoToRingEquiv.injective he : z = x) ▸ hz

private theorem descend (D : SmoothChart g) [IsOpenImmersion D.point] :
    ∃ C : DiagonalChart g, Nonempty (Presentation C D) := by
  classical
  let U := D.point ''ᵁ D.chart.U
  let e := D.point.appIso D.chart.U
  let V := D.chart.V.image (fun x => e.inv x)
  have hs : openScalars g U = e.inv.hom.comp (openScalars (D.point ≫ g) D.chart.U) := by
    rw [pull_scalar D.point U D.chart.U (D.point.preimage_image_eq _).ge,
      ← D.point.appIso_hom', ← RingHom.comp_assoc]
    exact (congrArg (fun k => k.hom.comp (openScalars g U)) e.hom_inv_id).symm
  let C : DiagonalChart g :=
    ⟨U, D.chart.affine.image_of_isOpenImmersion D.point, V, transport_generators e.symm _ _ hs
      D.chart.V V (fun _ hx => Finset.mem_image_of_mem _ hx) D.chart.generates⟩
  refine ⟨C, ⟨⟨inferInstance, ?_, (D.point.preimage_image_eq _).ge, e, D.point.appIso_hom' _, ?_⟩⟩⟩
  · change Set.range D.point = (↑(D.point ''ᵁ D.chart.U) : Set Y)
    rw [D.whole, D.point.image_top_eq_opensRange]
    rfl
  · intro x
    change e.hom x ∈ D.chart.V ↔ x ∈ V
    constructor
    · exact fun hx => Finset.mem_image.mpr ⟨_, hx, ConcreteCategory.congr_hom e.hom_inv_id x⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [show e.hom (e.inv z) = z from ConcreteCategory.congr_hom e.inv_hom_id z]
      exact hz

variable {C C' : DiagonalChart g} {D D' : SmoothChart g}
  (s : Presentation C D) (t : Presentation C' D')

private theorem app_over (u : D'.test ⟶ D.test) (hu : u ≫ D.point = D'.point)
    (hl : D'.chart.U ≤ u ⁻¹ᵁ D.chart.U) (h : C'.U ≤ C.U) :
    s.e.hom ≫ u.appLE _ _ hl = Y.presheaf.map (homOfLE h).op ≫ t.e.hom := by
  rw [s.eq_app, t.eq_app, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]
  congr 1

private def lift (h : C.Refines C') : SmoothChart.Arrow g D D' := by
  have := s.immersion
  have hr : Set.range D'.point ⊆ Set.range D.point := by
    rw [t.range_eq, s.range_eq]
    exact h.subset
  let u := IsOpenImmersion.lift D.point D'.point hr
  have hu : u ≫ D.point = D'.point := IsOpenImmersion.lift_fac _ _ _
  have hl : D'.chart.U ≤ u ⁻¹ᵁ D.chart.U := by rw [D.whole]; exact le_top
  refine ⟨u, hu, hl, ?_⟩
  intro x hx
  have hx' : s.e.hom (s.e.inv x) = x := ConcreteCategory.congr_hom s.e.inv_hom_id x
  have hg := h.members _ ((s.members _).mp (hx'.symm ▸ hx))
  rw [← hx', ← CommRingCat.comp_apply, app_over s t u hu hl h.subset]
  exact (t.members _).mpr hg

include s t in
private theorem refine_of_arrow (h : SmoothChart.Arrow g D D') : C.Refines C' := by
  have hl : C'.U ≤ C.U := by
    change (C'.U : Set Y) ⊆ C.U
    rw [← t.range_eq, ← s.range_eq, ← h.over]
    rintro _ ⟨x, rfl⟩
    exact ⟨h.map x, rfl⟩
  refine ⟨hl, fun x hx => (t.members _).mp ?_⟩
  rw [← CommRingCat.comp_apply, ← app_over s t _ h.over h.lands hl]
  exact h.members _ ((s.members _).mpr hx)

end Charts

section Renaming

local notation "B[" i "]" => (DiagonalChart.coefficient (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i))) N (Prod.fst (Prod.snd i)) (Prod.snd (Prod.snd i)))
local notation "R[" i "]" => CommRingCat.of B[i]
local notation "V[" i "]" => (Fin (SimplexCategory.len (Prod.snd (Prod.fst i)) + 1) × DiagonalChart.V (Prod.fst (Prod.fst i)))

-- Record the action before completion as well as on the quotient. This relation
-- composes even for changes between charts on different ambient schemes.
variable (N) in
private def Renames (i : PrecisionIndex f) (j : PrecisionIndex g)
    (σ : V[i] → V[j]) (l : R[i] ⟶ R[j]) : Prop :=
  i.1.1.kernel i.1.2.len ≤ (j.1.1.kernel j.1.2.len).comap (MvPolynomial.rename σ).toRingHom ∧
  ∃ k : i.1.1.envelope i.1.2.len N →+* j.1.1.envelope j.1.2.len N,
    k.comp (i.1.1.polynomialMap i.1.2.len N) =
      (j.1.1.polynomialMap j.1.2.len N).comp (MvPolynomial.rename σ).toRingHom ∧
    l.hom.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp k

variable {i : PrecisionIndex f} {j : PrecisionIndex g} {k : PrecisionIndex p}
  {σ : V[i] → V[j]} {τ : V[j] → V[k]}

private theorem Renames.unique [Smooth g] {l l' : R[i] ⟶ R[j]}
    (h : Renames N i j σ l) (h' : Renames N i j σ l') : l = l' := by
  obtain ⟨hv, a, ha, ea⟩ := h
  obtain ⟨_, b, hb, eb⟩ := h'
  have hu := (diagonalRename N i.1.1 i.1.2 j.1.1 j.1.2 σ hv).choose_spec.2.1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  rw [hu _ ha] at ea
  rw [hu _ hb] at eb
  exact ea.trans eb.symm

private theorem Renames.comp {l : R[i] ⟶ R[j]} {m : R[j] ⟶ R[k]}
    (h : Renames N i j σ l) (h' : Renames N j k τ m) : Renames N i k (τ ∘ σ) (l ≫ m) := by
  obtain ⟨hv, a, ha, ea⟩ := h
  obtain ⟨hw, b, hb, eb⟩ := h'
  refine ⟨?_, b.comp a, ?_, ?_⟩
  · rw [← MvPolynomial.rename_comp_rename]
    exact fun _ hx => hw (hv hx)
  · rw [RingHom.comp_assoc, ha, ← RingHom.comp_assoc, hb, RingHom.comp_assoc,
      ← MvPolynomial.rename_comp_rename]
    rfl
  · exact (congrArg m.hom.comp ea).trans (congrArg (fun z => RingHom.comp z a) eb)

variable (N) in
private theorem Renames.identity (i : PrecisionIndex f) :
    Renames N i i id (𝟙 _) := by
  refine ⟨?_, RingHom.id _, ?_, rfl⟩
  · rw [MvPolynomial.rename_id]; exact le_rfl
  · rw [MvPolynomial.rename_id]; rfl

private theorem Renames.scalar {l : R[i] ⟶ R[j]} (h : Renames N i j σ l) (x : A) :
    l (algebraMap A B[i] x) = algebraMap A B[j] x := by
  obtain ⟨_, a, ha, ea⟩ := h
  have e := RingHom.congr_fun ha (algebraMap A _ x)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at e
  exact (RingHom.congr_fun ea _).trans
    (congrArg (Ideal.Quotient.mk (j.1.1.precisionIdeal j.1.2.len N j.2.1 j.2.2)) e)

private theorem kernel_le {C : DiagonalChart f} {D : DiagonalChart g}
    (u : Γ(X, C.U) ⟶ Γ(Y, D.U)) (hu : openScalars g D.U = u.hom.comp (openScalars f C.U))
    {a b : SimplexCategory} (v : Fin (a.len + 1) × C.V → Fin (b.len + 1) × D.V)
    (hv : ∀ x, (v x).2.val = u x.2.val) :
    C.kernel a.len ≤ (D.kernel b.len).comap (MvPolynomial.rename v).toRingHom := by
  intro z hz
  have he : D.evaluation b.len (MvPolynomial.rename v z) = u.hom (C.evaluation a.len z) := by
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_rename, hu,
      RingHom.comp_assoc, DiagonalChart.evaluation, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    exact congrArg (fun t => MvPolynomial.eval₂Hom _ t z) (funext hv)
  exact he.trans ((congrArg u.hom (RingHom.mem_ker.mp hz)).trans (map_zero u.hom))

variable (N) in
private theorem renames_exists [Smooth g] (i : PrecisionIndex f)
    (j : PrecisionIndex g) (σ : V[i] → V[j])
    (hv : i.1.1.kernel i.1.2.len ≤ (j.1.1.kernel j.1.2.len).comap (MvPolynomial.rename σ).toRingHom)
    (hm : j.2.1 ≤ i.2.1) (hr : j.2.2 ≤ i.2.2) : ∃ l, Renames N i j σ l := by
  obtain ⟨a, ha, _, hp⟩ := diagonalRename N i.1.1 i.1.2 j.1.1 j.1.2 σ hv
  exact ⟨CommRingCat.ofHom (Ideal.quotientMap _ a ((hp _ _).trans
    (Ideal.comap_mono (j.1.1.precisionIdeal_le j.1.2.len N hm hr)))), hv, a, ha, rfl⟩

private def resVars {i j : PrecisionIndex g} (l : i ⟶ j) : V[i] → V[j] :=
  let h : i.1.1.Refines j.1.1 := leOfHom l.1.1
  fun x => (l.1.2.toOrderHom x.1,
    ⟨Y.presheaf.map (homOfLE h.subset).op x.2.val, h.members _ x.2.property⟩)

variable (N) in
private def resRing [Smooth g] {i j : PrecisionIndex g}
    (l : i ⟶ j) : R[i] ⟶ R[j] :=
  CommRingCat.ofHom (DiagonalChart.coefficientMap N (leOfHom l.1.1) l.1.2
    (leOfHom l.2).1 (leOfHom l.2).2)

variable (N) in
private theorem resRing_spec [Smooth g] {i j : PrecisionIndex g}
    (l : i ⟶ j) : Renames N i j (resVars l) (resRing N l) := by
  let h : i.1.1.Refines j.1.1 := leOfHom l.1.1
  refine ⟨kernel_le (C := i.1.1) (D := j.1.1) (a := i.1.2) (b := j.1.2)
    (Y.presheaf.map (homOfLE h.subset).op) ?_ _ (fun _ => rfl),
    (DiagonalChart.envelopeMap N h l.1.2).toRingHom,
    (DiagonalChart.envelopeMap_exists N h l.1.2).exists.choose_spec, rfl⟩
  ext x
  change _ = ((Scheme.ΓSpecIso _).inv ≫ g.appTop ≫
    Y.presheaf.map (homOfLE (le_top : i.1.1.U ≤ ⊤)).op ≫ Y.presheaf.map (homOfLE h.subset).op) x
  rw [← Y.presheaf.map_comp]
  rfl


section
variable {i j : PrecisionIndex g} {D E : SmoothChart g}

private def testIndex (i : PrecisionIndex g) (D : SmoothChart g) : PrecisionIndex (D.point ≫ g) :=
  ((D.chart, i.1.2), i.2)

private def forward (i : PrecisionIndex g) {D : SmoothChart g} (s : Presentation i.1.1 D) :
    V[i] → V[testIndex i D] :=
  fun x => (x.1, ⟨s.e.hom x.2.val, (s.members _).mpr x.2.property⟩)

private def backward (i : PrecisionIndex g) {D : SmoothChart g} (s : Presentation i.1.1 D) :
    V[testIndex i D] → V[i] :=
  fun x => (x.1, ⟨s.e.inv x.2.val, (s.members _).mp (by
    rw [show s.e.hom (s.e.inv x.2.val) = x.2.val from ConcreteCategory.congr_hom s.e.inv_hom_id _]
    exact x.2.property)⟩)

variable (N) in
private theorem ringIso_exists [Smooth g] (i : PrecisionIndex g) {D : SmoothChart g}
    (s : Presentation i.1.1 D) :
    ∃ e : R[i] ≅ R[testIndex i D], Renames N i (testIndex i D) (forward i s) e.hom ∧
      Renames N (testIndex i D) i (backward i s) e.inv := by
  have := D.smooth
  have hs : openScalars (D.point ≫ g) D.chart.U = s.e.hom.hom.comp (openScalars g i.1.1.U) := by
    rw [s.eq_app, pull_scalar D.point _ _ s.lands]
  have ht : openScalars g i.1.1.U = s.e.inv.hom.comp (openScalars (D.point ≫ g) D.chart.U) := by
    rw [hs, ← RingHom.comp_assoc]
    exact (congrArg (fun k => k.hom.comp (openScalars g i.1.1.U)) s.e.hom_inv_id).symm
  obtain ⟨l, hl⟩ := renames_exists N i (testIndex i D) (forward i s)
    (kernel_le (C := i.1.1) (D := D.chart) (a := i.1.2) (b := i.1.2) s.e.hom hs _ (fun _ => rfl))
    le_rfl le_rfl
  obtain ⟨m, hm⟩ := renames_exists N (testIndex i D) i (backward i s)
    (kernel_le (C := D.chart) (D := i.1.1) (a := i.1.2) (b := i.1.2) s.e.inv ht _ (fun _ => rfl))
    le_rfl le_rfl
  refine ⟨⟨l, m, ?_, ?_⟩, hl, hm⟩
  · have e : backward i s ∘ forward i s = id := by
      funext x
      exact Prod.ext rfl (Subtype.ext (ConcreteCategory.congr_hom s.e.hom_inv_id x.2.val))
    exact (hl.comp hm).unique (e.symm ▸ Renames.identity N i)
  · have e : forward i s ∘ backward i s = id := by
      funext x
      exact Prod.ext rfl (Subtype.ext (ConcreteCategory.congr_hom s.e.inv_hom_id x.2.val))
    exact (hm.comp hl).unique (e.symm ▸ Renames.identity N (testIndex i D))

variable [Smooth g] (N)
private def ringIso (i : PrecisionIndex g) {D : SmoothChart g} (s : Presentation i.1.1 D) :
    R[i] ≅ R[testIndex i D] := (ringIso_exists N i s).choose

private def specIso {R S : CommRingCat.{u}} (e : R ≅ S) : Spec S ≅ Spec R where
  hom := Spec.map e.hom
  inv := Spec.map e.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private def schemeIso (i : PrecisionIndex g) {D : SmoothChart g} (s : Presentation i.1.1 D) :
    (testIndex i D).scheme N ≅ i.scheme N := specIso (ringIso N i s)

private def vars (i j : PrecisionIndex g) {D E : SmoothChart g} (h : SmoothChart.Arrow g D E)
    (θ : i.1.2 ⟶ j.1.2) : V[testIndex i D] → V[testIndex j E] :=
  fun x => (θ.toOrderHom x.1, ⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩)

private theorem ring_square (s : Presentation i.1.1 D) (t : Presentation j.1.1 E)
    (l : i ⟶ j) (h : SmoothChart.Arrow g D E)
    {m : R[testIndex i D] ⟶ R[testIndex j E]}
    (hm : Renames N (testIndex i D) (testIndex j E) (vars i j h l.1.2) m) :
    (ringIso N i s).hom ≫ m = resRing N l ≫ (ringIso N j t).hom := by
  have := E.smooth
  have he : vars i j h l.1.2 ∘ forward i s = forward j t ∘ resVars l := by
    funext x
    let r : i.1.1.Refines j.1.1 := leOfHom l.1.1
    exact Prod.ext rfl (Subtype.ext (ConcreteCategory.congr_hom
      (app_over s t _ h.over h.lands r.subset) x.2.val))
  have hl := (ringIso_exists N i s).choose_spec.1.comp hm
  rw [he] at hl
  exact hl.unique ((resRing_spec N l).comp (ringIso_exists N j t).choose_spec.1)

end

section
variable [Smooth g] {D E : SmoothChart g} {u v : PrismaticOpen N g}

private def represented (u : PrismaticOpen N g) {D : SmoothChart g}
    (s : Presentation u.index.1.1 D) : SmoothOpen g N :=
  ⟨D, u.index.1.2, u.index.2.1, u.index.2.2, (schemeIso N u.index s).hom ⁻¹ᵁ u.W⟩

private theorem preimage_reflect {X Y : Scheme.{u}} (e : X ≅ Y) {U V : Y.Opens} :
    e.hom ⁻¹ᵁ U ≤ e.hom ⁻¹ᵁ V ↔ U ≤ V := by
  refine ⟨fun h => ?_, e.hom.preimage_mono⟩
  have he := e.inv.preimage_mono h
  rwa [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, e.inv_hom_id,
    Scheme.Hom.id_preimage, Scheme.Hom.id_preimage] at he

private def actualRing (T : SmoothSite g N) (u v : PrismaticOpen N g)
    {D E : SmoothChart g} (s : Presentation u.index.1.1 D) (t : Presentation v.index.1.1 E)
    (h : SmoothChart.Arrow g D E) (θ : u.index.1.2 ⟶ v.index.1.2)
    (hm : v.index.2.1 ≤ u.index.2.1) (hr : v.index.2.2 ≤ u.index.2.2) :
    R[testIndex u.index D] ⟶ R[testIndex v.index E] :=
  CommRingCat.ofHom (T.subst (s := represented v t) (t := represented u s) h θ hm hr)

variable (T : SmoothSite g N) (s : Presentation u.index.1.1 D) (t : Presentation v.index.1.1 E)

private theorem actual_spec (l : u.index ⟶ v.index) (h : SmoothChart.Arrow g D E) :
    Renames N (testIndex u.index D) (testIndex v.index E) (vars u.index v.index h l.1.2)
      (actualRing T u v s t h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2) := by
  have hs : openScalars (E.point ≫ g) E.chart.U =
      (h.map.appLE _ _ h.lands).hom.comp (openScalars (D.point ≫ g) D.chart.U) := by
    rw [← pull_scalar, ← Category.assoc, h.over]
  exact ⟨kernel_le (C := D.chart) (D := E.chart) (a := u.index.1.2) (b := v.index.1.2)
    _ hs _ (fun _ => rfl), T.polynomial (s := represented v t) (t := represented u s)
    h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2⟩

private theorem spec_square {R S R' S' : CommRingCat.{u}} {a : R ⟶ R'} {b : S ⟶ S'}
    {c : R ⟶ S} {d : R' ⟶ S'} (h : a ≫ d = c ≫ b) :
    Spec.map d ≫ Spec.map a = Spec.map b ≫ Spec.map c := by
  rw [← Spec.map_comp, h, Spec.map_comp]

private theorem scheme_square (l : u.index ⟶ v.index) (h : SmoothChart.Arrow g D E) :
    Spec.map (actualRing T u v s t h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2) ≫
        (schemeIso N u.index s).hom =
      (schemeIso N v.index t).hom ≫ PrecisionIndex.schemeMap N l :=
  spec_square (ring_square N s t l h (actual_spec T s t l h))

private theorem carries_iff (l : u.index ⟶ v.index) (h : SmoothChart.Arrow g D E) :
    (represented v t).W ≤
      Spec.map (actualRing T u v s t h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2) ⁻¹ᵁ
        (represented u s).W ↔ v.W ≤ PrecisionIndex.schemeMap N l ⁻¹ᵁ u.W := by
  let d := Spec.map (actualRing T u v s t h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2)
  change (schemeIso N v.index t).hom ⁻¹ᵁ v.W ≤
    (d ≫ (schemeIso N u.index s).hom) ⁻¹ᵁ u.W ↔ _
  rw [scheme_square T s t l h]
  exact preimage_reflect (schemeIso N v.index t) (V := PrecisionIndex.schemeMap N l ⁻¹ᵁ u.W)

-- A map over Y into an open immersion is unique. The only other data
-- distinguishing two parallel arrows are their maps of simplices.
private theorem hom_ext {a b : SmoothOpen g N} (hb : IsOpenImmersion b.chart.point) :
    letI := T.category
    ∀ {h k : a ⟶ b}, T.simplex h = T.simplex k → h = k := by
  let := T.category
  intro h k e
  have he : (T.charts h).map = (T.charts k).map :=
    (cancel_mono b.chart.point).mp ((T.charts h).over.trans (T.charts k).over.symm)
  have hc : T.charts h = T.charts k := by
    generalize T.charts h = x, T.charts k = y at *
    cases x
    cases y
    cases he
    rfl
  exact (T.arrows (s := a) (t := b) _ _ _ _ (T.carries k)).unique ⟨hc, e⟩ ⟨rfl, rfl⟩

private theorem hom_exists (a : v ⟶ u) :
    letI := T.category
    ∃ b : represented v t ⟶ represented u s, T.simplex b = a.indices.1.2 := by
  let := T.category
  let l := a.indices
  let h := lift s t (leOfHom l.1.1)
  obtain ⟨b, _, hb⟩ := (T.arrows (s := represented v t) (t := represented u s)
    h l.1.2 (leOfHom l.2).1 (leOfHom l.2).2 ((carries_iff T s t l h).mpr a.carries)).exists
  exact ⟨b, hb⟩

private theorem preimage_exists :
    letI := T.category
    ∀ b : represented v t ⟶ represented u s, ∃ a : v ⟶ u, T.simplex b = a.indices.1.2 := by
  let := T.category
  intro b
  let h := T.charts b
  let l : u.index ⟶ v.index := CategoryTheory.Prod.mkHom
    (CategoryTheory.Prod.mkHom (homOfLE (refine_of_arrow s t h)) (T.simplex b))
    (homOfLE (show u.index.2 ≤ v.index.2 from T.precision b))
  have hl := (carries_iff T s t l h).mp (T.carries b)
  exact ⟨⟨l, hl⟩, rfl⟩

end
end Renaming

section Inclusion
variable [Smooth g] (T : SmoothSite g N)

private def chosen (C : DiagonalChart g) : Presentation C (present C).choose :=
  (present C).choose_spec.1.some

private def obj (u : PrismaticOpen N g) : SmoothOpen g N :=
  represented u (chosen u.index.1.1)

private theorem obj_immersion (u : PrismaticOpen N g) : IsOpenImmersion (obj u).chart.point :=
  (chosen u.index.1.1).immersion

private def arrow {v u : PrismaticOpen N g} (a : v ⟶ u) :
    letI := T.category
    obj v ⟶ obj u :=
  (hom_exists T (chosen _) (chosen _) a).choose

private theorem arrow_simplex {v u : PrismaticOpen N g} (a : v ⟶ u) :
    letI := T.category
    T.simplex (arrow T a) = a.indices.1.2 :=
  (hom_exists T (chosen _) (chosen _) a).choose_spec

private def inclusion :
    letI := T.category
    PrismaticOpen N g ⥤ SmoothOpen g N := by
  let := T.category
  exact
    { obj := obj
      map := arrow T
      map_id := fun u => hom_ext T (obj_immersion u)
        ((arrow_simplex T _).trans (T.identity (obj u)).2.symm)
      map_comp := fun {v u w} a b => hom_ext T (obj_immersion w) (by
        rw [arrow_simplex, (T.compose _ _).2, arrow_simplex, arrow_simplex]
        rfl) }

private theorem full :
    letI := T.category
    (inclusion T).Full := by
  let := T.category
  constructor
  intro v u b
  obtain ⟨a, ha⟩ := preimage_exists T (u := u) (v := v) (chosen _) (chosen _) b
  exact ⟨a, hom_ext T (obj_immersion u) ((arrow_simplex T a).trans ha.symm)⟩

private theorem faithful :
    letI := T.category
    (inclusion T).Faithful := by
  let := T.category
  constructor
  intro v u a b h
  have he := (arrow_simplex T a).symm.trans ((congrArg T.simplex h).trans (arrow_simplex T b))
  exact (PrismaticOpen.Hom.eq_iff a b).mpr
    (CategoryTheory.Prod.hom_ext (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) he)
      (Subsingleton.elim _ _))

private theorem represented_iso (u : PrismaticOpen N g) {D : SmoothChart g}
    (s : Presentation u.index.1.1 D) :
    letI := T.category
    Nonempty (obj u ≅ represented u s) := by
  let := T.category
  obtain ⟨a, ha⟩ := hom_exists T s (chosen _) (𝟙 u)
  obtain ⟨b, hb⟩ := hom_exists T (chosen _) s (𝟙 u)
  have ha' : T.simplex a = 𝟙 u.index.1.2 := ha
  have hb' : T.simplex b = 𝟙 u.index.1.2 := hb
  refine ⟨⟨a, b, hom_ext T (obj_immersion u) ?_, hom_ext T (a := represented u s)
    (b := represented u s) s.immersion ?_⟩⟩
  · exact (T.compose a b).2.trans ((congrArg₂ (fun i j : u.index.1.2 ⟶ u.index.1.2 =>
      i ≫ j) hb' ha').trans ((Category.id_comp _).trans (T.identity (obj u)).2.symm))
  · exact (T.compose b a).2.trans ((congrArg₂ (fun i j : u.index.1.2 ⟶ u.index.1.2 =>
      i ≫ j) ha' hb').trans ((Category.id_comp _).trans (T.identity (represented u s)).2.symm))

private theorem preimage_inv {X Y : Scheme.{u}} (e : X ≅ Y) (W : X.Opens) :
    e.hom ⁻¹ᵁ e.inv ⁻¹ᵁ W = W := by
  rw [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage]

private theorem ess_of_immersion (w : SmoothOpen g N) [IsOpenImmersion w.chart.point] :
    letI := T.category
    (inclusion T).essImage w := by
  let := T.category
  obtain ⟨C, ⟨s⟩⟩ := descend w.chart
  let i : PrecisionIndex g := ((C, w.a), w.m, w.r)
  let e := schemeIso N i s
  let u : PrismaticOpen N g := ⟨i, e.inv ⁻¹ᵁ w.W⟩
  have he : represented u s = w := by
    have hf : e.hom ⁻¹ᵁ e.inv ⁻¹ᵁ w.W = w.W := preimage_inv e _
    exact congrArg (fun V => SmoothOpen.mk w.chart w.a w.m w.r V) hf
  exact ⟨u, he ▸ represented_iso T u s⟩

private theorem immersion_comp {X Y Z : Scheme.{u}} (i : X ≅ Y) (p : Y ⟶ Z)
    [IsOpenImmersion p] : IsOpenImmersion (i.hom ≫ p) := IsOpenImmersion.comp _ _

private theorem immersion_of_iso {w v : SmoothOpen g N} (hv : IsOpenImmersion v.chart.point) :
    letI := T.category
    ∀ _e : v ≅ w, IsOpenImmersion w.chart.point := by
  let := T.category
  intro e
  let i : w.chart.test ≅ v.chart.test :=
    { hom := (T.charts e.inv).map
      inv := (T.charts e.hom).map
      hom_inv_id := by rw [← (T.compose _ _).1, e.inv_hom_id, (T.identity _).1]
      inv_hom_id := by rw [← (T.compose _ _).1, e.hom_inv_id, (T.identity _).1] }
  have h : i.hom ≫ v.chart.point = w.chart.point := (T.charts e.inv).over
  rw [← h]
  exact immersion_comp i v.chart.point

private theorem image (w : SmoothOpen g N) :
    letI := T.category
    (inclusion T).essImage w ↔ IsOpenImmersion w.chart.point := by
  let := T.category
  constructor
  · rintro ⟨u, ⟨e⟩⟩
    exact immersion_of_iso T (obj_immersion u) e
  · intro hw
    exact ess_of_immersion T w

end Inclusion

section Coefficients
variable [Smooth g] (T : SmoothSite g N)

-- Naturality of restriction of a global scalar to an arbitrary open of Spec.
private theorem restrict_global {B C : CommRingCat.{u}} (k : B ⟶ C)
    (V : (Spec B).Opens) (U : (Spec C).Opens) (h : U ≤ Spec.map k ⁻¹ᵁ V) (b : B) :
    (Spec.map k).appLE V U h
      (((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) b) =
    ((Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (k b) := by
  have ht : (Spec.map k).appLE ⊤ ⊤ le_top = (Spec.map k).appTop := (Spec.map k).appLE_eq_app
  have hr := (Spec.map k).appLE_map (U := ⊤) (V := ⊤) le_top
    (homOfLE (le_top : U ≤ ⊤)).op
  rw [ht] at hr
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.map_appLE, ← hr,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, CommRingCat.comp_apply]

private theorem app_bijective {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Function.Bijective (e.hom.appLE U _ le_rfl) := by
  rw [Scheme.Hom.appLE_eq_app]
  have := e.hom.isIso_app U (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  exact ConcreteCategory.bijective_of_isIso _

private def onTest (u : PrismaticOpen N g) :
    PrismaticOpen N ((obj u).chart.point ≫ g) :=
  ⟨testIndex u.index (obj u).chart, (obj u).W⟩

private def pullSections (u : PrismaticOpen N g) : u.sections ≃ₐ[A] (onTest u).sections :=
  let e := schemeIso N u.index (chosen _)
  AlgEquiv.ofBijective
    { (e.hom.appLE u.W _ le_rfl).hom with
      commutes' := fun x => by
        have h := (ringIso_exists N u.index (chosen _)).choose_spec.1.scalar x
        have hh := restrict_global (ringIso N u.index (chosen _)).hom u.W _ le_rfl
          (algebraMap A (u.index.1.1.coefficient u.index.1.2.len N u.index.2.1 u.index.2.2) x)
        exact hh.trans (congrArg (fun z => ((Scheme.ΓSpecIso _).inv ≫
          ((onTest u).index.scheme N).presheaf.map
            (homOfLE (le_top : (onTest u).W ≤ ⊤)).op) z) h) }
    (app_bijective e u.W)

private theorem app_square {X X' Y Y' : Scheme.{u}} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {c : Y ⟶ X} {d : Y' ⟶ X'} (e : d ≫ a = b ≫ c)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ c ⁻¹ᵁ U) (h' : b ⁻¹ᵁ V ≤ d ⁻¹ᵁ a ⁻¹ᵁ U) :
    c.appLE U V h ≫ b.appLE V _ le_rfl = a.appLE U _ le_rfl ≫ d.appLE _ _ h' := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact e.symm

private def comparison (u : PrismaticOpen N g) :
    letI := T.category
    u.sections ≃ₐ[A] T.sheaf.obj.obj (op (obj u)) :=
  (pullSections u).trans (T.sections (obj u)).symm

private theorem arrow_square {u v : PrismaticOpen N g} (a : v ⟶ u) :
    letI := T.category
    let b := arrow T a
    Spec.map (CommRingCat.ofHom (T.subst (s := obj v) (t := obj u) (T.charts b)
      (T.simplex b) (T.precision b).1 (T.precision b).2)) ≫
      (schemeIso N u.index (chosen _)).hom =
    (schemeIso N v.index (chosen _)).hom ≫ PrecisionIndex.schemeMap N a.indices := by
  let := T.category
  dsimp only
  rw [arrow_simplex]
  exact scheme_square T (u := u) (v := v) (chosen _) (chosen _) a.indices (T.charts (arrow T a))

private theorem comparison_apply (u : PrismaticOpen N g) (x : u.sections) :
    letI := T.category
    T.sections (obj u) (comparison T u x) = pullSections u x :=
  (T.sections (obj u)).apply_symm_apply _

private theorem natural {u v : PrismaticOpen N g} (a : v ⟶ u) (x : u.sections) :
    letI := T.category
    comparison T v (PrismaticOpen.sectionsMap a x) =
      T.sheaf.obj.map (arrow T a).op (comparison T u x) := by
  let := T.category
  apply (T.sections (obj v)).injective
  rw [T.restricts, comparison_apply, comparison_apply]
  exact ConcreteCategory.congr_hom (app_square (arrow_square T a) u.W v.W a.carries
    (T.carries (arrow T a))) x

private def algebraIso :
    letI := T.category
    PrismaticOpen.structurePresheaf g N ≅ (inclusion T).op ⋙ T.sheaf.obj := by
  let := T.category
  refine NatIso.ofComponents (fun u => CommAlgCat.isoMk (comparison T u.unop)) ?_
  intro u v a
  apply ConcreteCategory.hom_ext
  exact fun x => natural T a.unop x

private def moduleIso :
    letI := T.category
    (inclusion T).op ⋙ (T.sheaf.obj ⋙ forget₂ _ (AlgCat A) ⋙ forget₂ _ (ModuleCat.{u} A)) ≅
      (PrismaticOpen.structureModules g N).obj :=
  letI := T.category
  Functor.isoWhiskerRight (algebraIso T).symm
    (forget₂ _ (AlgCat A) ⋙ forget₂ _ (ModuleCat.{u} A))

end Coefficients

section Covers
variable [Smooth g] (T : SmoothSite g N)

private def geo (i : PrecisionIndex g) (N : Normalization G) :=
  schemeIso N i (chosen _)

private theorem sub_simplex (u : PrismaticOpen N g) (V : (u.index.scheme N).Opens)
    (h : V ≤ u.W) :
    letI := T.category
    T.simplex ((inclusion T).map (PrismaticOpen.inclusion u V h)) = 𝟙 u.index.1.2 :=
  arrow_simplex T _

private theorem sub_chart (u : PrismaticOpen N g) (V : (u.index.scheme N).Opens)
    (h : V ≤ u.W) :
    letI := T.category
    (T.charts ((inclusion T).map (PrismaticOpen.inclusion u V h))).map =
      𝟙 (obj u).chart.test := by
  let := T.category
  have := obj_immersion u
  apply (cancel_mono (obj u).chart.point).mp
  exact (T.charts ((inclusion T).map (PrismaticOpen.inclusion u V h))).over.trans
    (Category.id_comp _).symm

private theorem comp_sub (u : PrismaticOpen N g) (V : (u.index.scheme N).Opens) (h : V ≤ u.W) :
    letI := T.category
    ∀ {z : SmoothOpen g N} (a : z ⟶ (inclusion T).obj ⟨u.index, V⟩),
      T.simplex (a ≫ (inclusion T).map (PrismaticOpen.inclusion u V h)) = T.simplex a := by
  let := T.category
  intro z a
  exact (T.compose _ _).2.trans ((congrArg (fun θ : u.index.1.2 ⟶ u.index.1.2 =>
    θ ≫ T.simplex a) (sub_simplex T u V h)).trans (Category.id_comp _))

private theorem intersection (u : PrismaticOpen N g) (U V : (u.index.scheme N).Opens)
    (hu : U ≤ u.W) (hv : V ≤ u.W) :
    letI := T.category
    let i := PrismaticOpen.inclusion u U hu
    let j := PrismaticOpen.inclusion u V hv
    ∀ (z : SmoothOpen g N) (a : z ⟶ (inclusion T).obj ⟨u.index, U⟩)
      (b : z ⟶ (inclusion T).obj ⟨u.index, V⟩),
      a ≫ (inclusion T).map i = b ≫ (inclusion T).map j →
      ∃ (W : PrismaticOpen N g) (l : W ⟶ ⟨u.index, U⟩) (r : W ⟶ ⟨u.index, V⟩)
        (t : z ⟶ (inclusion T).obj W), l ≫ i = r ≫ j ∧
        t ≫ (inclusion T).map l = a ∧ t ≫ (inclusion T).map r = b := by
  let := T.category
  intro i j z a b he
  have e : T.simplex a = T.simplex b := (comp_sub T u U hu a).symm.trans
    ((congrArg T.simplex he).trans (comp_sub T u V hv b))
  obtain ⟨c, hc⟩ := overlap T (obj u) z (obj_immersion u) ((geo u.index N).hom ⁻¹ᵁ U)
    ((geo u.index N).hom ⁻¹ᵁ V) a b e
  let s : PrismaticOpen N g := ⟨u.index, U⟩
  let t : PrismaticOpen N g := ⟨u.index, V⟩
  refine ⟨⟨u.index, U ⊓ V⟩, PrismaticOpen.inclusion s _ inf_le_left,
    PrismaticOpen.inclusion t _ inf_le_right, c, rfl, ?_, ?_⟩
  · exact hom_ext T (obj_immersion s) ((comp_sub T s _ inf_le_left c).trans hc)
  · exact hom_ext T (obj_immersion t) ((comp_sub T t _ inf_le_right c).trans (hc.trans e))

private theorem continuous :
    letI := T.category
    (inclusion T).IsContinuous (PrismaticOpen.topology g N) T.topology := by
  let := T.category
  apply continuous_of_basis
  intro u S hS
  let I := { V : (u.index.scheme N).Opens // ∃ h, S (PrismaticOpen.inclusion u V h) }
  let Y (i : I) : PrismaticOpen N g := ⟨u.index, i.val⟩
  let π (i : I) : Y i ⟶ u := PrismaticOpen.inclusion u _ i.property.choose
  have h := (PrismaticOpen.mem_topology g N u S).mp hS
  refine ⟨I, Y, π, fun i => i.property.choose_spec, ?_, ?_,
    fun i j => intersection T u _ _ i.property.choose j.property.choose⟩
  · apply (PrismaticOpen.mem_topology g N _ _).mpr
    intro x hx
    obtain ⟨V, hV, hxV, hmem⟩ := h x hx
    let i : I := ⟨V, hV, hmem⟩
    exact ⟨V, hV, hxV, Sieve.le_generate (Presieve.ofArrows Y π) _ _ (.mk i)⟩
  · apply (T.covers _ _).mpr
    intro x hx
    let e := geo u.index N
    obtain ⟨V, hV, hxV, hmem⟩ := h (e.hom x) hx
    let i : I := ⟨V, hV, hmem⟩
    exact ⟨e.hom ⁻¹ᵁ V, e.hom.preimage_mono hV, hxV, (inclusion T).map (π i),
      sub_chart T u V hV, sub_simplex T u V hV, Sieve.le_generate
        (Presieve.ofArrows (fun j => (inclusion T).obj (Y j)) (fun j => (inclusion T).map (π j)))
        _ _ (.mk i)⟩

private theorem cocontinuous :
    letI := T.category
    (inclusion T).IsCocontinuous (PrismaticOpen.topology g N) T.topology := by
  let := T.category
  constructor
  intro u S hS
  apply (PrismaticOpen.mem_topology g N _ _).mpr
  intro x hx
  let e := geo u.index N
  have he : e.hom (e.inv x) = x := Scheme.inv_hom_apply e x
  have hx' : e.inv x ∈ ((inclusion T).obj u).W := by
    change e.hom (e.inv x) ∈ u.W
    rwa [he]
  obtain ⟨V, hV, hxV, k, _, hk, hmem⟩ := (T.covers _ _).mp hS _ hx'
  obtain ⟨W, rfl⟩ : ∃ W : (u.index.scheme N).Opens, e.hom ⁻¹ᵁ W = V :=
    ⟨e.inv ⁻¹ᵁ V, preimage_inv e V⟩
  have hW := (preimage_reflect e (U := W) (V := u.W)).mp hV
  have hxW : x ∈ W := by
    change e.hom (e.inv x) ∈ W at hxV
    rwa [he] at hxV
  refine ⟨W, hW, hxW, ?_⟩
  have eq : (inclusion T).map (PrismaticOpen.inclusion u W hW) = k :=
    hom_ext T (obj_immersion u) ((sub_simplex T u W hW).trans hk.symm)
  change S ((inclusion T).map (PrismaticOpen.inclusion u W hW))
  rwa [eq]

end Covers

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The inclusion of affine open charts among
smooth tests is fully faithful, continuous and cocontinuous. Its essential
image consists exactly of the open immersions. The comparison of the
structure modules is induced by the changes of presentation. -/
public theorem restriction [Smooth g] (T : SmoothSite g N) :
    letI := T.category
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∃ H : PrismaticOpen N g ⥤ SmoothOpen g N, H.Full ∧ H.Faithful ∧
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) ∧
      (∀ s, ∃ e : (H.obj s).chart.test ≅ (s.index.1.1.U : Scheme),
        e.hom ≫ s.index.1.1.U.ι = (H.obj s).chart.point ∧
        (H.obj s).a = s.index.1.2 ∧ (H.obj s).m = s.index.2.1 ∧ (H.obj s).r = s.index.2.2) ∧
      Nonempty (H.op ⋙ O.obj ≅ (PrismaticOpen.structureModules g N).obj) ∧
      H.IsContinuous (PrismaticOpen.topology g N) T.topology ∧
      H.IsCocontinuous (PrismaticOpen.topology g N) T.topology := by
  let := T.category
  refine ⟨inclusion T, full T, faithful T, image T, ?_, ⟨moduleIso T⟩,
    continuous T, cocontinuous T⟩
  intro s
  obtain ⟨e, he⟩ := (present s.index.1.1).choose_spec.2
  exact ⟨e, he, rfl, rfl, rfl⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests
