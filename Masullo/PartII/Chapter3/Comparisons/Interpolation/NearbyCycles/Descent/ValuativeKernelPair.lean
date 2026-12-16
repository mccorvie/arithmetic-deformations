module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! A degreewise product criterion for kernels used in nearby cycles descent
for Complete II.3.8.4.1, p. 211. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeKernelPair

open CategoryTheory Limits HomologicalComplex

universe u

variable {C : Type (u+1)} [Category.{u} C] {P X Y : C}
    {F G : C ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

section

private theorem nat_apply (f : F ⟶ G) (a : P ⟶ X) (n : ℕ) (x : (F.obj P).X n) :
    (f.app X).f n ((F.map a).f n x) = (G.map a).f n ((f.app P).f n x) :=
  DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom (t.f n)) (f.naturality a)) x

private theorem paired_exact {K : C ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (a : P ⟶ X) (b : P ⟶ Y) (k : K ⟶ F) [Mono k] (s : F ⟶ G) (w : k ≫ s = 0)
    (hs : (ShortComplex.mk k s w).Exact) (n : ℕ)
    (hf : Function.Bijective (fun x ↦ ((F.map a).f n x, (F.map b).f n x)))
    (hg : Function.Injective (fun x ↦ ((G.map a).f n x, (G.map b).f n x))) :
    Function.Bijective (fun x ↦ ((K.map a).f n x, (K.map b).f n x)) := by
  have hi (R : C) : Function.Injective ((k.app R).f n) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hz (R : C) (x : (K.obj R).X n) : (s.app R).f n ((k.app R).f n x) = 0 :=
    DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom ((t.app R).f n)) w) x
  constructor
  · intro x y h
    apply hi
    apply hf.injective
    apply Prod.ext
    · exact (nat_apply k a n x).symm.trans
        ((congrArg ((k.app X).f n) (congrArg Prod.fst h)).trans (nat_apply k a n y))
    · exact (nat_apply k b n x).symm.trans
        ((congrArg ((k.app Y).f n) (congrArg Prod.snd h)).trans (nat_apply k b n y))
  · rintro ⟨x, y⟩
    obtain ⟨u, hu⟩ := hf.surjective ((k.app X).f n x, (k.app Y).f n y)
    have ha : (F.map a).f n u = (k.app X).f n x := congrArg Prod.fst hu
    have hb : (F.map b).f n u = (k.app Y).f n y := congrArg Prod.snd hu
    have hu' : (s.app P).f n u = 0 := by
      apply hg
      apply Prod.ext
      · change (G.map a).f n _ = (G.map a).f n 0
        rw [← nat_apply, ha, hz, map_zero]
      · change (G.map b).f n _ = (G.map b).f n 0
        rw [← nat_apply, hb, hz, map_zero]
    have he := (hs.map ((evaluation _ _).obj P)).map (HomologicalComplex.eval _ (.up ℕ) n)
    obtain ⟨z, h⟩ := (ShortComplex.ab_exact_iff _).mp he u hu'
    have hz' : (k.app P).f n z = u := h
    refine ⟨z, Prod.ext ?_ ?_⟩
    · exact hi X ((nat_apply k a n z).trans (by rw [hz', ha]))
    · exact hi Y ((nat_apply k b n z).trans (by rw [hz', hb]))

end

/-- If two maps induce degreewise product decompositions for both complexes,
they induce the same decomposition for the kernel of any natural transformation. -/
public theorem kernel_pair (a : P ⟶ X) (b : P ⟶ Y) (f : F ⟶ G)
    (hf : ∀ n : ℕ, Function.Bijective (fun x ↦ ((F.map a).f n x, (F.map b).f n x)))
    (hg : ∀ n : ℕ, Function.Bijective (fun x ↦ ((G.map a).f n x, (G.map b).f n x)))
    (n : ℕ) :
    Function.Bijective (fun x ↦ (((kernel f).map a).f n x, ((kernel f).map b).f n x)) :=
  paired_exact a b (kernel.ι f) f (kernel.condition f) (ShortComplex.exact_kernel f)
    n (hf n) (hg n).injective

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeKernelPair
