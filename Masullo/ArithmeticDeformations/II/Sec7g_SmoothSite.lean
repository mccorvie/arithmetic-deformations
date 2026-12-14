module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmallCharts
public import Masullo.ArithmeticDeformations.II.Sec7h_Core
import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSite_Imports

/-!
# The étale topology on smooth affine test schemes

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955). The big
smooth site in the proof has an affine basis. We use its small model `C` and
keep all scheme maps between charts. To pull back a covering arrow we work
in schemes and choose an affine open around a point of the fibre product.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits AlgebraicGeometry

section

private theorem smooth_over_Z_of_etale {X Y : Scheme.{0}} (p : X ⟶ Y) [Etale p]
    (hY : Smooth (specZIsTerminal.from Y)) : Smooth (specZIsTerminal.from X) := by
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from X) (p ≫ specZIsTerminal.from Y)]
  infer_instance

end

variable {A : C}

/-- Paper: Theorem 7.3.1, p. 16. Every point of a smooth ℤ-scheme has an
affine open neighbourhood represented by a small chart. -/
theorem exists_openImmersion_chart {X : Scheme.{0}} (hX : smoothSchemes X) (x : X) :
    ∃ (B : C) (j : U.obj B ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j := by
  obtain ⟨R, i, hi, y, hy⟩ := X.exists_Spec_apply_eq x
  obtain ⟨B, ⟨e⟩⟩ := essImage_U_iff.mpr ⟨inferInstance, smooth_over_Z_of_etale i hX⟩
  obtain ⟨z, hz⟩ := e.hom.surjective y
  exact ⟨B, e.hom ≫ i, inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩

/-- Refine an étale neighbourhood of a chart by a chart arrow. The open
immersion into the given neighbourhood hits the prescribed lift `v`. -/
theorem exists_etale_chart_over {V : Scheme.{0}} (p : V ⟶ U.obj A) (hp : Etale p) (v : V) :
    ∃ (B : C) (f : B ⟶ A) (j : U.obj B ⟶ V), IsOpenImmersion j ∧
      v ∈ Set.range j ∧ U.map f = j ≫ p ∧ Etale (U.map f) ∧ p v ∈ Set.range (U.map f) := by
  obtain ⟨B, j, hj, z, hz⟩ := exists_openImmersion_chart (smooth_over_Z_of_etale p (smooth_U A)) v
  refine ⟨B, U.preimage (j ≫ p), j, hj, ⟨z, hz⟩, U.map_preimage _, ?_⟩
  rw [U.map_preimage]
  exact ⟨inferInstance, z, by rw [Scheme.Hom.comp_apply, hz]⟩

/-- Given a map from a chart and an étale map to the same scheme, lift a
compatible pair of points to a common chart, étale over the first chart.
The two composites agree as scheme morphisms. -/
theorem exists_etale_chart_lift {X Y : Scheme.{0}} (f : U.obj A ⟶ X)
    (p : Y ⟶ X) (hp : Etale p) {x : U.obj A} {y : Y} (h : f x = p y) :
    ∃ (B : C) (g : B ⟶ A) (l : U.obj B ⟶ Y), Etale (U.map g) ∧
      U.map g ≫ f = l ≫ p ∧ ∃ z : U.obj B, U.map g z = x ∧ l z = y := by
  obtain ⟨w, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  obtain ⟨B, g, j, _, ⟨z, hz⟩, hg, het, _⟩ :=
    exists_etale_chart_over (pullback.fst f p) inferInstance w
  refine ⟨B, g, j ≫ pullback.snd f p, het, ?_, z, ?_, ?_⟩
  · rw [hg, Category.assoc, pullback.condition, Category.assoc]
  · rw [hg, Scheme.Hom.comp_apply, hz, hx]
  · rw [Scheme.Hom.comp_apply, hz, hy]

/-- Paper: Theorem 7.3.1, p. 16. The étale topology on smooth affine
ℤ-schemes. A sieve covers when its étale arrows are jointly surjective. -/
def etaleTopology : GrothendieckTopology C where
  sieves A := {S | ∀ x : U.obj A, ∃ (B : C) (f : B ⟶ A),
    S f ∧ Etale (U.map f) ∧ x ∈ Set.range (U.map f)}
  top_mem' A := by
    intro x
    refine ⟨A, 𝟙 A, trivial, ?_⟩
    rw [U.map_id]
    exact ⟨inferInstance, x, rfl⟩
  pullback_stable' A B S f hS := by
    intro x
    obtain ⟨D, p, hSp, hp, y, hy⟩ := hS (U.map f x)
    obtain ⟨E, g, l, hg, comm, z, hz, _⟩ :=
      exists_etale_chart_lift (U.map f) (U.map p) hp hy.symm
    have eq : g ≫ f = U.preimage l ≫ p := by
      apply U.map_injective
      rw [U.map_comp, U.map_comp, U.map_preimage, comm]
    refine ⟨E, g, ?_, hg, z, hz⟩
    rw [Sieve.pullback_apply, eq]
    exact S.downward_closed hSp _
  transitive' A S hS R hR := by
    intro x
    obtain ⟨B, f, hSf, hf, y, hy⟩ := hS x
    obtain ⟨D, g, hRg, hg, z, hz⟩ := hR hSf y
    refine ⟨D, g ≫ f, hRg, ?_⟩
    rw [U.map_comp]
    exact ⟨inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩

/-- The pointwise covering criterion for an arbitrary sieve of chart arrows. -/
theorem mem_etaleTopology_iff {S : Sieve A} :
    S ∈ etaleTopology A ↔ ∀ x : U.obj A, ∃ (B : C) (f : B ⟶ A),
      S f ∧ Etale (U.map f) ∧ x ∈ Set.range (U.map f) :=
  Iff.rfl

/-- An étale family generates a covering sieve exactly when its images
cover the target chart. -/
theorem ofArrows_mem_etaleTopology_iff {ι : Type*} {B : ι → C}
    (f : ∀ i, B i ⟶ A) (hf : ∀ i, Etale (U.map (f i))) :
    Sieve.ofArrows B f ∈ etaleTopology A ↔
      ∀ x : U.obj A, ∃ i, x ∈ Set.range (U.map (f i)) := by
  rw [mem_etaleTopology_iff]
  constructor
  · intro h x
    obtain ⟨D, g, hSg, _, z, hz⟩ := h x
    obtain ⟨i, a, rfl⟩ := Sieve.ofArrows.exists hSg
    rw [U.map_comp, Scheme.Hom.comp_apply] at hz
    exact ⟨i, U.map a z, hz⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    exact ⟨B i, f i, Sieve.ofArrows_mk B f i, hf i, hi⟩

/-- Every covering sieve contains a covering family of finitely many étale
chart arrows. The images are open and the target is affine. -/
theorem exists_finite_etale_refinement {S : Sieve A} (hS : S ∈ etaleTopology A) :
    ∃ (ι : Type) (B : ι → C) (f : ∀ i, B i ⟶ A), Finite ι ∧ (∀ i, Etale (U.map (f i))) ∧
      Sieve.ofArrows B f ≤ S ∧ Sieve.ofArrows B f ∈ etaleTopology A := by
  choose B f hSf hf hcov using mem_etaleTopology_iff.mp hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (U.map (f x)))
    (fun x => (U.map (f x)).isOpenMap.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x, hcov x⟩)
  refine ⟨t, fun i => B i.val, fun i => f i.val, inferInstance, fun i => hf i.val, ?_, ?_⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => hSf i.val
  · apply (ofArrows_mem_etaleTopology_iff _ (fun i => hf i.val)).mpr
    intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩

/-- A chart sieve covers exactly when its realization generates a covering
sieve for the big étale topology on schemes. -/
theorem functorPushforward_mem_etaleTopology_iff {S : Sieve A} :
    S.functorPushforward U ∈ Scheme.etaleTopology (U.obj A) ↔ S ∈ etaleTopology A := by
  rw [Scheme.mem_grothendieckTopology_iff (P := @Etale), mem_etaleTopology_iff]
  constructor
  · rintro ⟨𝒰, h𝒰⟩ x
    have h := (Scheme.ofArrows_mem_precoverage_iff @Etale).mp 𝒰.mem₀
    obtain ⟨i, v, rfl⟩ := h.1 x
    obtain ⟨B, f, j, _, _, heq, hf, hx⟩ := exists_etale_chart_over (𝒰.f i) (h.2 i) v
    refine ⟨B, f, ?_, hf, hx⟩
    apply (Sieve.mem_functorPushforward_iff_of_full_of_faithful U S f).mp
    rw [heq]
    exact (S.functorPushforward U).downward_closed (h𝒰 _ _ ⟨i⟩) j
  · intro hS
    choose B f hSf hf hcov using hS
    refine ⟨Scheme.Cover.mkOfCovers (U.obj A) (fun x => U.obj (B x))
      (fun x => U.map (f x)) (fun x => ⟨x, hcov x⟩) hf, ?_⟩
    rintro _ _ ⟨x⟩
    exact Sieve.image_mem_functorPushforward U S (hSf x)

end Masullo.ADII.Descent.SmallCharts
