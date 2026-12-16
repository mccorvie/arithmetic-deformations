module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelative

/-! Complete II.3.8.4.1, p. 211. Auxiliary descent along two projections
that exhibit degreewise products on both sides of the comparison. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeChainPair

open CategoryTheory HomologicalComplex ArcRelative

universe u

variable {C : Type (u+1)} [Category.{u} C] {P X Y : C}
  {F G : C ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

section Projection

private theorem natural (f : F ⟶ G) (a : P ⟶ X) (n : ℕ) (x : (F.obj P).X n) :
    (f.app X).f n ((F.map a).f n x) = (G.map a).f n ((f.app P).f n x) :=
  DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom (t.f n)) (f.naturality a)) x

private theorem project_zero (a : P ⟶ X) (f : F ⟶ G) (h : QuasiIso (f.app X))
    (x : (F.obj P).X 0) (hd : (F.obj P).d 0 1 x = 0) (hf : (f.app P).f 0 x = 0) :
    (F.map a).f 0 x = 0 := by
  apply ((quasiIso_iff_lift _).mp h).1
  · rw [← map_d, hd, map_zero]
  · rw [natural, hf, map_zero]

private theorem project_lift (a : P ⟶ X) (f : F ⟶ G) (h : QuasiIso (f.app X))
    (n : ℕ) (x : (F.obj P).X (n+1)) (y : (G.obj P).X n)
    (hd : (F.obj P).d (n+1) (n+2) x = 0) (he : (f.app P).f (n+1) x = (G.obj P).d n (n+1) y) :
    ∃ z : (F.obj X).X n, (F.obj X).d n (n+1) z = (F.map a).f (n+1) x ∧
      ∃ w : (G.obj X).X (n-1), (f.app X).f n z = (G.map a).f n y + (G.obj X).d (n-1) n w := by
  apply ((quasiIso_iff_lift _).mp h).2 n
  · rw [← map_d, hd, map_zero]
  · rw [natural, he, map_d]

end Projection

/-- If both complexes at P decompose degreewise along the two projections,
a natural comparison that is a quasi-isomorphism on both factors is one at P. -/
public theorem quasi (a : P ⟶ X) (b : P ⟶ Y) (f : F ⟶ G)
    (hf : ∀ n : ℕ, Function.Bijective (fun x ↦ ((F.map a).f n x, (F.map b).f n x)))
    (hg : ∀ n : ℕ, Function.Bijective (fun x ↦ ((G.map a).f n x, (G.map b).f n x)))
    (hx : QuasiIso (f.app X)) (hy : QuasiIso (f.app Y)) : QuasiIso (f.app P) := by
  apply (quasiIso_iff_lift _).mpr
  constructor
  · intro x hd he
    apply (hf 0).injective
    simp only [project_zero a f hx x hd he, project_zero b f hy x hd he, map_zero]
  · intro n x y hd he
    obtain ⟨za, hza, wa, hwa⟩ := project_lift a f hx n x y hd he
    obtain ⟨zb, hzb, wb, hwb⟩ := project_lift b f hy n x y hd he
    obtain ⟨z, hz⟩ := (hf n).surjective (za, zb)
    obtain ⟨w, hw⟩ := (hg (n-1)).surjective (wa, wb)
    obtain ⟨hza', hzb'⟩ := Prod.mk.inj hz
    obtain ⟨hwa', hwb'⟩ := Prod.mk.inj hw
    refine ⟨z, ?_, w, ?_⟩
    · apply (hf (n+1)).injective
      simp only [map_d, hza', hzb', hza, hzb]
    · apply (hg n).injective
      simp only [← natural, map_add, map_d, hza', hzb', hwa', hwb', hwa, hwb]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeChainPair
