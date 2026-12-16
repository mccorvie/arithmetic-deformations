module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResiduePresentation
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Complete II.3.8.4.1. An integral presentation by a regular scalar
is stable under a sum of two complementary summands. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}

private theorem factor {A B X : C} {f : A ⟶ B} (h : Presents m f)
    (x : X ⟶ A) (hx : x ≫ f = 0) : ∃ y : X ⟶ A, m • y = x := by
  have : Mono (m • 𝟙 A) := h.exact.mono_f
  obtain ⟨y, hy⟩ := h.exact.exact.lift' x hx
  exact ⟨y, by change y ≫ (m • 𝟙 A) = x at hy; rwa [comp_nsmul, Category.comp_id] at hy⟩

private theorem presentation {X Y : C} (q : X ⟶ Y)
    (hz : (m • 𝟙 X) ≫ q = 0) (hm : Mono (m • 𝟙 X)) (he : Epi q)
    (hl : ∀ {Z : C} (z : Z ⟶ X), z ≫ q = 0 → ∃ w : Z ⟶ X, m • w = z) :
    Presents m q := by
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ hm he⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι q ≫ cokernel.π (m • 𝟙 X) = 0
  obtain ⟨w, hw⟩ := hl (kernel.ι q) (kernel.condition q)
  have hw' : w ≫ (m • 𝟙 X) = kernel.ι q := by rwa [comp_nsmul, Category.comp_id]
  rw [← hw', Category.assoc, cokernel.condition, comp_zero]

private theorem cancel {A B X : C} {f : A ⟶ B} (h : Presents m f)
    {x y : X ⟶ A} (hx : m • x = m • y) : x = y := by
  have : Mono (m • 𝟙 A) := h.exact.mono_f
  apply (cancel_mono (m • 𝟙 A)).mp
  simpa only [comp_nsmul, Category.comp_id] using hx

/-- Blockwise presentation of a morphism between binary sums.
The two decompositions are specified by inclusion and projection formulas. -/
public theorem sum {A B D E X Y : C} {f : A ⟶ D} {g : B ⟶ E} (q : X ⟶ Y)
    (hf : Presents m f) (hg : Presents m g)
    (a : X ⟶ A) (b : X ⟶ B) (i : A ⟶ X) (j : B ⟶ X)
    (c : Y ⟶ D) (d : Y ⟶ E) (k : D ⟶ Y) (l : E ⟶ Y)
    (hx : a ≫ i + b ≫ j = 𝟙 X) (hy : c ≫ k + d ≫ l = 𝟙 Y)
    (ha : q ≫ c = a ≫ f) (hb : q ≫ d = b ≫ g)
    (hi : i ≫ q = f ≫ k) (hj : j ≫ q = g ≫ l) : Presents m q := by
  refine presentation q ?_ ?_ ?_ ?_
  · have hf' : m • f = 0 := by simpa only [nsmul_comp, Category.id_comp] using hf.zero
    have hg' : m • g = 0 := by simpa only [nsmul_comp, Category.id_comp] using hg.zero
    rw [← hx, nsmul_comp, add_comp, Category.assoc, hi, Category.assoc, hj, smul_add,
      ← comp_nsmul, ← nsmul_comp, hf', zero_comp, comp_zero, zero_add,
      ← comp_nsmul, ← nsmul_comp, hg', zero_comp, comp_zero]
  · constructor
    intro Z u v h
    rw [comp_nsmul, comp_nsmul, Category.comp_id, Category.comp_id] at h
    have h₁ : u ≫ a = v ≫ a := cancel hf (by rw [← nsmul_comp, ← nsmul_comp, h])
    have h₂ : u ≫ b = v ≫ b := cancel hg (by rw [← nsmul_comp, ← nsmul_comp, h])
    rw [← Category.comp_id u, ← Category.comp_id v, ← hx, comp_add, comp_add,
      ← Category.assoc, ← Category.assoc, h₁, ← Category.assoc v, ← Category.assoc v, h₂]
  · have : Epi f := hf.exact.epi_g
    have : Epi g := hg.exact.epi_g
    constructor
    intro Z u v h
    have h₁ : k ≫ u = k ≫ v := (cancel_epi f).mp (by
      rw [← Category.assoc, ← Category.assoc, ← hi, Category.assoc, Category.assoc, h])
    have h₂ : l ≫ u = l ≫ v := (cancel_epi g).mp (by
      rw [← Category.assoc, ← Category.assoc, ← hj, Category.assoc, Category.assoc, h])
    rw [← Category.id_comp u, ← Category.id_comp v, ← hy, add_comp, add_comp]
    simp only [Category.assoc, h₁, h₂]
  · intro Z z hz
    obtain ⟨u, hu⟩ := factor hf (z ≫ a) (by
      rw [Category.assoc, ← ha, ← Category.assoc, hz, zero_comp])
    obtain ⟨v, hv⟩ := factor hg (z ≫ b) (by
      rw [Category.assoc, ← hb, ← Category.assoc, hz, zero_comp])
    refine ⟨u ≫ i + v ≫ j, ?_⟩
    rw [smul_add, ← nsmul_comp, ← nsmul_comp, hu, hv, Category.assoc, Category.assoc,
      ← comp_add, hx, Category.comp_id]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
