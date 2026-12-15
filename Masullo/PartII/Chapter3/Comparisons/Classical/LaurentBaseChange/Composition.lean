module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Koszul
import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Composition of the two-generator Koszul tests

The test is stable under composition. We detect the vanishing of an
iterated cone by maps to objects killed by powers of both generators.
The iterated cone is itself such an object.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart.KoszulAcyclic

open CategoryTheory Pretriangulated Limits

attribute [local instance] HasDerivedCategory.standard

universe u
variable {S : Type u} [CommRing S] {e r : S}
local notation "D" => DerivedCategory (ModuleCat S)
variable {X Y Z : DerivedCategory (ModuleCat.{u} S)}

section Orthogonality

private def vanishes (e r : S) (X : DerivedCategory (ModuleCat.{u} S)) : Prop :=
  ∀ Z : D, ((e * e) * (e * e)) • 𝟙 Z = 0 → (r * r) • 𝟙 Z = 0 → ∀ f : X ⟶ Z, f = 0

private theorem vanishes_shift (h : vanishes e r X) : vanishes e r (X⟦(1 : ℤ)⟧) := by
  intro Z he hr f
  let F := shiftFunctor D (-1 : ℤ)
  let i := (shiftFunctorCompIsoId D (1 : ℤ) (-1) (by decide)).inv.app X
  have hz (s : S) (hs : s • 𝟙 Z = 0) : s • 𝟙 (F.obj Z) = 0 := by
    rw [← F.map_id, ← Functor.map_smul, hs, F.map_zero]
  have hf := h _ (hz _ he) (hz _ hr) (i ≫ F.map f)
  apply (Functor.map_eq_zero_iff F).mp
  exact (cancel_epi i).mp (hf.trans comp_zero.symm)

private theorem vanishes_cone {f : X ⟶ Y} {i : Y ⟶ Z} {j : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f i j ∈ distTriang D) (hx : vanishes e r X) (hy : vanishes e r Y) :
    vanishes e r Z := by
  intro W he hr g
  obtain ⟨t, ht'⟩ := Triangle.yoneda_exact₃ _ ht g (hy _ he hr _)
  rw [ht', vanishes_shift hx W he hr t, comp_zero]

private theorem kill_target (s : S) {X Y : DerivedCategory (ModuleCat.{u} S)}
    (h : s • 𝟙 Y = 0) (g : X ⟶ Y) : s • g = 0 := by
  rw [← Category.comp_id g, ← Linear.comp_smul, h, comp_zero]

private theorem kill_source (s : S) {X Y : DerivedCategory (ModuleCat.{u} S)}
    (h : s • 𝟙 X = 0) (g : X ⟶ Y) : s • g = 0 := by
  rw [← Category.id_comp g, ← Linear.smul_comp, h, zero_comp]

private theorem kill_square {f : X ⟶ Y} {i : Y ⟶ Z} {j : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f i j ∈ distTriang D) (s : S)
    (hi : s • i = 0) (hj : s • j = 0) : (s * s) • 𝟙 Z = 0 := by
  obtain ⟨t, h⟩ := Triangle.yoneda_exact₃ _ ht (s • 𝟙 Z) (by
    change i ≫ (s • 𝟙 Z) = 0
    rw [Linear.comp_smul, Category.comp_id, hi])
  rw [mul_smul, h]
  change s • (j ≫ t) = 0
  rw [← Linear.smul_comp, hj, zero_comp]

private theorem kill_cone (s : S) {i : X ⟶ Y} {j : Y ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (s • 𝟙 X) i j ∈ distTriang D) : (s * s) • 𝟙 Y = 0 := by
  apply kill_square ht
  · have h : (s • 𝟙 X) ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ ht
    simpa only [Linear.smul_comp, Category.id_comp] using h
  · have h : j ≫ (s • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ ht
    rwa [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h

private theorem of_vanishes (h : vanishes e r X) :
    ∃ (F : D) (v : X ⟶ F) (w : F ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (e • 𝟙 X) v w ∈ distTriang D ∧ IsIso (r • 𝟙 F) := by
  obtain ⟨F, v, w, ht⟩ := distinguished_cocone_triangle (e • 𝟙 X)
  obtain ⟨G, a, b, hu⟩ := distinguished_cocone_triangle (r • 𝟙 F)
  refine ⟨F, v, w, ht, (Triangle.isZero₃_iff_isIso₁ _ hu).mp ?_⟩
  have he := kill_cone _ ht
  have he' : (e * e) • 𝟙 (F⟦(1 : ℤ)⟧) = 0 := by
    rw [← (shiftFunctor D (1 : ℤ)).map_id, ← Functor.map_smul, he, Functor.map_zero]
  have hF := vanishes_cone ht h h
  rw [IsZero.iff_id_eq_zero]
  exact vanishes_cone hu hF hF G
    (kill_square hu _ (kill_source _ he a) (kill_target _ he' b)) (kill_cone _ hu) (𝟙 G)

private theorem injective_power (s : S) (n : ℕ)
    (h : ∀ f : X ⟶ Z, s • f = 0 → f = 0) (f : X ⟶ Z) (hf : s ^ n • f = 0) :
    f = 0 := by
  induction n with
  | zero => simpa only [pow_zero, one_smul] using hf
  | succ n ih =>
    rw [pow_succ', mul_smul] at hf
    exact ih (h _ hf)

private theorem vanishes_of_nilpotent {v : X ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (e • 𝟙 X) v w ∈ distTriang D) (hp : IsIso (r • 𝟙 Y))
    {k n : ℕ} (he : e ^ k • 𝟙 Z = 0) (hr : r ^ n • 𝟙 Z = 0) (f : X ⟶ Z) : f = 0 := by
  have zeroY (g : Y ⟶ Z) : g = 0 := by
    refine injective_power r n (fun a ha => ?_) g (kill_target _ hr _)
    apply (cancel_epi (r • 𝟙 Y)).mp
    rw [comp_zero, Linear.smul_comp, Category.id_comp, ha]
  refine injective_power e k (fun g hg => ?_) f (kill_target _ he _)
  obtain ⟨t, ht'⟩ := Triangle.yoneda_exact₂ _ ht g (by
    change (e • 𝟙 X) ≫ g = 0
    rw [Linear.smul_comp, Category.id_comp, hg])
  rw [ht', zeroY t, comp_zero]

private theorem vanishes_of_test {v : X ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (e • 𝟙 X) v w ∈ distTriang D) (hp : IsIso (r • 𝟙 Y)) :
    vanishes e r X := by
  intro Z he hr f
  apply vanishes_of_nilpotent ht hp (k := 4) (n := 2) _ _ f
  · rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, he]
  · rwa [pow_two]

private theorem nilpotent_of_radical {s : S} (hs : s ∈ (Ideal.span {r, e}).radical)
    (he : ((e * e) * (e * e)) • 𝟙 Z = 0) (hr : (r * r) • 𝟙 Z = 0) :
    ∃ k : ℕ, s ^ k • 𝟙 Z = 0 := by
  let I := Module.annihilator S (Z ⟶ Z)
  have hi : (Ideal.span {r, e}).radical ≤ I.radical := by
    rw [Ideal.radical_le_radical_iff, Ideal.span_insert, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨⟨2, by rw [pow_two]; exact Module.mem_annihilator.mpr (kill_target _ hr)⟩,
      ⟨4, by
        rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]
        exact Module.mem_annihilator.mpr (kill_target _ he)⟩⟩
  obtain ⟨n, hn⟩ := hi hs
  exact ⟨n, Module.mem_annihilator.mp hn (𝟙 Z)⟩

end Orthogonality

/-- The Koszul condition passes to a composite, including when neither
of the two maps is itself invertible before completion. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : KoszulAcyclic e r f) (hg : KoszulAcyclic e r g) :
    KoszulAcyclic e r (f ≫ g) := by
  obtain ⟨A, u, v, hA, _, _, _, hu, hp⟩ := hf
  obtain ⟨B, s, t, hB, _, _, _, hs, hq⟩ := hg
  obtain ⟨C, i, j, hC⟩ := distinguished_cocone_triangle (f ≫ g)
  let oct := Triangulated.someOctahedron rfl hA hB hC
  refine ⟨C, i, j, hC, of_vanishes ?_⟩
  intro W he hr k
  obtain ⟨l, hl⟩ := Triangle.yoneda_exact₂ _ oct.mem k
    (vanishes_of_test hu hp W he hr _)
  rw [hl, vanishes_of_test hs hq W he hr l, comp_zero]

/-- Changing the two generators preserves the test whenever the original
generators lie in the radical of the new ideal. -/
theorem of_le_radical {f : X ⟶ Y} (hf : KoszulAcyclic e r f) {a b : S}
    (h : Ideal.span {r, e} ≤ (Ideal.span {b, a}).radical) : KoszulAcyclic a b f := by
  obtain ⟨A, u, v, hA, _, _, _, hu, hp⟩ := hf
  refine ⟨A, u, v, hA, of_vanishes ?_⟩
  intro W ha hb g
  have he := h (Ideal.subset_span (show e ∈ ({r, e} : Set S) by simp))
  have hr := h (Ideal.subset_span (show r ∈ ({r, e} : Set S) by simp))
  obtain ⟨k, hk⟩ := nilpotent_of_radical he ha hb
  obtain ⟨n, hn⟩ := nilpotent_of_radical hr ha hb
  exact vanishes_of_nilpotent hu hp hk hn g

/-- The derived test at a generating pair gives the tests at all
pairs of powers, including when the second scalar acts with torsion. -/
theorem powers {f : X ⟶ Y} (hf : KoszulAcyclic e r f) (k n : ℕ) :
    KoszulAcyclic (e ^ k) (r ^ n) f := by
  apply hf.of_le_radical
  rw [Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact ⟨⟨n, Ideal.subset_span (by simp)⟩, ⟨k, Ideal.subset_span (by simp)⟩⟩

end Masullo.ADIV.PrimeComparison.LaurentChart.KoszulAcyclic
