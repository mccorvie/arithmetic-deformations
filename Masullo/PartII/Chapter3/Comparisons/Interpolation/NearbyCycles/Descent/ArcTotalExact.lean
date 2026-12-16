module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherCech
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Complete II.3.8.4.1, p. 211. Čech descent for the ends of a short exact
sequence of presheaves of nonnegative complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcTotalExact

open CategoryTheory Limits HomologicalComplex Generic ArcHigher
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

section
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

local notation "N" => ComplexShape.up ℕ
local notation "degree" => ComplexShape.π N N N

private theorem finite_degree (n : ℕ) : Finite ((degree) ⁻¹' {n}) := by
  rw [Set.finite_coe_iff]
  exact (Finset.antidiagonal n).finite_toSet.subset fun _ h ↦ Finset.mem_antidiagonal.mpr h

private theorem sum_exact {I : Type} [Finite I] (s : ShortComplex (Discrete I ⥤ C))
    (hs : ∀ i, (s.map ((evaluation _ _).obj i)).ShortExact) :
    (s.map colim).ShortExact := by
  have h : s.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
      (fun i ↦ (hs i).mono_f)) ((NatTrans.epi_iff_epi_app _).mpr (fun i ↦ (hs i).epi_g))
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun i ↦ ?_
    have hz := (ShortComplex.exact_iff_isZero_homology _).mp (hs i).exact
    exact hz.of_iso (s.mapHomologyIso ((evaluation _ _).obj i)).symm
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesFiniteLimits (colim (J := Discrete I) (C := C)) :=
    preservesFiniteLimits_of_natIso HasBiproductsOfShape.colimIsoLim.symm
  exact h.map_of_exact colim

private local instance total_zero : (totalCochains C).PreservesZeroMorphisms where
  map_zero D E := by
    apply HomologicalComplex.hom_ext
    intro n
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    erw [HomologicalComplex₂.ιTotal_map _ _ ((AlgebraicTopology.alternatingCofaceMapComplex _).map
      (0 : D ⟶ E)) N i.val.1 i.val.2 n i.property]
    exact (zero_comp).trans (comp_zero).symm

private theorem total_exact (s : ShortComplex (SimplexCategory ⥤ CochainComplex C ℕ))
    (hs : ∀ j, (s.map ((evaluation _ _).obj j)).ShortExact) :
    (s.map (totalCochains C)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let I := (degree) ⁻¹' {n}
  have : Finite I := finite_degree n
  let d (D : SimplexCategory ⥤ CochainComplex C ℕ) :=
    Discrete.functor (fun i : I ↦ (D.obj ⦋i.val.1⦌).X i.val.2)
  let S : ShortComplex (Discrete I ⥤ C) :=
    { X₁ := d s.X₁
      X₂ := d s.X₂
      X₃ := d s.X₃
      f := Discrete.natTrans fun i ↦ (s.f.app ⦋i.as.val.1⦌).f i.as.val.2
      g := Discrete.natTrans fun i ↦ (s.g.app ⦋i.as.val.1⦌).f i.as.val.2
      zero := NatTrans.ext (funext fun i ↦ congrArg (fun u ↦ u.f i.as.val.2)
        (NatTrans.congr_app s.zero ⦋i.as.val.1⦌)) }
  exact sum_exact S fun i ↦ (shortExact_iff_degreewise_shortExact _).mp
    (hs ⦋i.as.val.1⦌) i.as.val.2
end

section

attribute [local instance] total_zero
variable {W : Type (u+1)} [Category.{u} W] [HasColimits W]
    (S : ShortComplex (W ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)) (a : Arrow W)

private def edge :
    S.map ((evaluation _ _).obj a.left) ⟶
      (S.map ((Functor.whiskeringLeft _ _ _).obj a.cechConerve)).map (totalCochains _) where
  τ₁ := totalAugmentation (aug S.X₁ a)
  τ₂ := totalAugmentation (aug S.X₂ a)
  τ₃ := totalAugmentation (aug S.X₃ a)
  comm₁₂ := (square S.f a).symm
  comm₂₃ := (square S.g a).symm

private theorem target_exact (hs : ∀ R, (S.map ((evaluation _ _).obj R)).ShortExact) :
    ((S.map ((Functor.whiskeringLeft _ _ _).obj a.cechConerve)).map (totalCochains _)).ShortExact :=
  total_exact _ fun i ↦ hs (a.cechConerve.obj i)

/-- In a map of short exact sequences of cochain complexes, quasi-isomorphisms
in the middle and on the right induce one on the left. -/
public theorem left_quasi {C : Type*} [Category* C] [Abelian C]
    {D E : ShortComplex (CochainComplex C ℕ)} (g : D ⟶ E)
    (hd : D.ShortExact) (he : E.ShortExact) (h₂ : QuasiIso g.τ₂) (h₃ : QuasiIso g.τ₃) :
    QuasiIso g.τ₁ := by
  let O := HomologicalComplex.opFunctor C (.up ℕ)
  apply (quasiIso_opFunctor_map_iff _).mp
  exact HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap g))
    (he.op.map_of_exact O) (hd.op.map_of_exact O)
    ((quasiIso_opFunctor_map_iff _).mpr h₃) ((quasiIso_opFunctor_map_iff _).mpr h₂)

/-- Descent of the kernel over an arbitrary base category. This version also
applies to algebras under a fixed ring. -/
public theorem descends_kernel {P Q : W ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (g : P ⟶ Q) [Epi g] (a : Arrow W) (hp : Descends P a) (hq : Descends Q a) :
    Descends (kernel g) a := by
  let s := ShortComplex.mk _ _ (kernel.condition g)
  have hs : s.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g)
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g))
  have h (R : W) : (s.map ((evaluation _ _).obj R)).ShortExact :=
    hs.map_of_exact ((evaluation _ _).obj R)
  exact left_quasi (edge s a) (h a.left) (target_exact s a h) hp hq

variable {F G H : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- Čech descent of the middle and right terms implies descent of the kernel. -/
public theorem descends_left (f : F ⟶ G) (g : G ⟶ H) (h : f ≫ g = 0)
    (hs : ∀ R, ((ShortComplex.mk f g h).map ((evaluation _ _).obj R)).ShortExact)
    (a : Arrow CommRingCat.{u}) (hg : Descends G a) (hh : Descends H a) : Descends F a :=
  left_quasi (edge (ShortComplex.mk f g h) a) (hs a.left) (target_exact _ a hs) hg hh

/-- Čech descent of the left and middle terms implies descent of the cokernel. -/
public theorem descends_right (f : F ⟶ G) (g : G ⟶ H) (h : f ≫ g = 0)
    (hs : ∀ R, ((ShortComplex.mk f g h).map ((evaluation _ _).obj R)).ShortExact)
    (a : Arrow CommRingCat.{u}) (hf : Descends F a) (hg : Descends G a) : Descends H a :=
  HomologySequence.quasiIso_τ₃ (edge (ShortComplex.mk f g h) a) (hs a.left)
    (target_exact _ a hs) hf hg

end
end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcTotalExact
