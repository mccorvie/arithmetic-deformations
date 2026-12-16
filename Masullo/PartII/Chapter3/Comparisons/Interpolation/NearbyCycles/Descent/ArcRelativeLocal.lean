module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelative
public import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Grp.EpiMono

/-! Complete II.3.8.4.1, p. 211. Lifting a single compatible pair of cochains
after two successive arc covers at p. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRelative

open CategoryTheory HomologicalComplex

universe u

variable {p : ℕ} {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
  (f : F ⟶ G)

/-- Every cohomology class in the kernel vanishes after an arc cover at p. -/
@[expose] def LocallyZero (p : ℕ) : Prop :=
  ∀ (n : ℕ) (R : CommRingCat.{u}) (x : (F.obj R).homology n),
    homologyMap (f.app R) n x = 0 →
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), IsArcAt p a.hom ∧ homologyMap (F.map a) n x = 0

/-- Every cohomology class has a preimage after an arc cover at p. -/
@[expose] def LocallySurjective (p : ℕ) : Prop :=
  ∀ (n : ℕ) (R : CommRingCat.{u}) (y : (G.obj R).homology n),
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), IsArcAt p a.hom ∧
      ∃ x : (F.obj S).homology n, homologyMap (f.app S) n x = homologyMap (G.map a) n y

/-- The first cover makes a cycle into a boundary whenever its image is a boundary. -/
theorem local_boundary (hi : LocallyZero f p) (R : CommRingCat.{u}) (n : ℕ)
    (x : (F.obj R).X (n+1)) (y : (G.obj R).X n)
    (hx : (F.obj R).d (n+1) (n+2) x = 0)
    (hy : (f.app R).f (n+1) x = (G.obj R).d n (n+1) y) :
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), IsArcAt p a.hom ∧
      ∃ u : (F.obj S).X n, (F.obj S).d n (n+1) u = (F.map a).f (n+1) x := by
  obtain ⟨z, rfl⟩ := cycle (F.obj R) (n+1) x hx
  obtain ⟨S, a, ha, hz⟩ := hi (n+1) R _ ((image_zero (f.app R) (n+1) z).mpr ⟨y, hy.symm⟩)
  exact ⟨S, a, ha, (image_zero (F.map a) (n+1) z).mp hz⟩

/-- The second cover lifts any given closed correction modulo boundaries. -/
theorem local_cycle (hs : LocallySurjective f p) (R : CommRingCat.{u}) (n : ℕ)
    (y : (G.obj R).X n) (hy : (G.obj R).d n (n+1) y = 0) :
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), IsArcAt p a.hom ∧
      ∃ u : (F.obj S).X n, (F.obj S).d n (n+1) u = 0 ∧
        ∃ v : (G.obj S).X (n-1), (f.app S).f n u =
          (G.map a).f n y + (G.obj S).d (n-1) n v := by
  obtain ⟨w, rfl⟩ := cycle (G.obj R) n y hy
  obtain ⟨S, a, ha, x, hx⟩ := hs n R ((G.obj R).homologyπ n w)
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((F.obj S).homologyπ n)).mp inferInstance x
  rw [← AddCommGrpCat.comp_apply ((G.obj R).homologyπ n), homologyπ_naturality,
    AddCommGrpCat.comp_apply] at hx
  have h := (image_eq (f.app S) n z (cyclesMap (G.map a) n w)).mp hx
  rw [← AddCommGrpCat.comp_apply (cyclesMap (G.map a) n), cyclesMap_i, AddCommGrpCat.comp_apply] at h
  exact ⟨S, a, ha, _, closed (F.obj S) n z, h⟩

private theorem natural {R S : CommRingCat.{u}} (a : R ⟶ S) (n : ℕ) (x : (F.obj R).X n) :
    (f.app S).f n ((F.map a).f n x) = (G.map a).f n ((f.app R).f n x) :=
  DFunLike.congr_fun (congrArg (fun k : F.obj R ⟶ G.obj S ↦ (k.f n).hom) (f.naturality a)) x

/-- A compatible pair admits a compatible primitive after passing to the composite cover.
The first cover supplies the primitive and the second adjusts its image by a cycle. -/
theorem local_lift (hi : LocallyZero f p) (hs : LocallySurjective f p)
    (R : CommRingCat.{u}) (n : ℕ) (x : (F.obj R).X (n+1)) (y : (G.obj R).X n)
    (hx : (F.obj R).d (n+1) (n+2) x = 0)
    (hy : (f.app R).f (n+1) x = (G.obj R).d n (n+1) y) :
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), IsArcAt p a.hom ∧
      ∃ u : (F.obj S).X n, (F.obj S).d n (n+1) u = (F.map a).f (n+1) x ∧
        ∃ v : (G.obj S).X (n-1), (f.app S).f n u =
          (G.map a).f n y + (G.obj S).d (n-1) n v := by
  obtain ⟨S, a, ha, u, hu⟩ := local_boundary f hi R n x y hx hy
  have hd : (G.obj S).d n (n+1) ((G.map a).f n y - (f.app S).f n u) = 0 := by
    rw [map_sub, ← map_d, ← map_d, hu, natural, hy, sub_self]
  obtain ⟨T, b, hb, w, hw, v, hv⟩ := local_cycle f hs S n _ hd
  refine ⟨T, a ≫ b, ha.comp hb, (F.map b).f n u + w, ?_, v, ?_⟩
  · rw [map_add, hw, add_zero, ← map_d, hu, F.map_comp]
    rfl
  · rw [map_add, natural, hv, map_sub, ← add_assoc, add_sub_cancel, G.map_comp]
    rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRelative
