module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Complete II.3.8.4.1. Exact functors and the pointwise torsion sequence. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcLocalTorsion

open CategoryTheory Limits HomologicalComplex TorsionTotal

local notation "N" => ComplexShape.up ℕ
variable {C A B : Type*} [Category* C] [Category* A] [Abelian A] [Category* B] [Abelian B]

private lemma exact_of_eval (S : ShortComplex (C ⥤ A))
    (h : ∀ X, (S.map ((evaluation C A).obj X)).ShortExact) : S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
    (fun X ↦ (h X).mono_f)) ((NatTrans.epi_iff_epi_app _).mpr (fun X ↦ (h X).epi_g))
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun X ↦ ?_)
  let E := (evaluation C A).obj X
  have hz := (ShortComplex.exact_iff_isZero_homology _).mp (h X).exact
  exact (hz.of_iso (S.mapHomologyIso E).symm).eq_of_src _ _

variable (m : ℕ)
local notation "P" => Functor.mapHomologicalComplex
  (Functor.obj (Functor.whiskeringRight C A A) (torsion m A)) N

private def incl (K : CochainComplex (C ⥤ A) ℕ) : (P).obj K ⟶ K where
  f i :=
    { app := fun X ↦ kernel.ι (m • 𝟙 ((K.X i).obj X))
      naturality := fun _ _ f ↦ part_natural m ((K.X i).map f) }
  comm' i j _ := NatTrans.ext (funext fun X ↦ (part_natural m ((K.d i j).app X)).symm)

private def seq (K : CochainComplex (C ⥤ A) ℕ) :
    ShortComplex (CochainComplex (C ⥤ A) ℕ) :=
  ShortComplex.mk (incl m K) (m • 𝟙 K) (by
    apply HomologicalComplex.hom_ext
    intro i
    rw [comp_f, nsmul_f_apply, id_f, zero_f]
    refine NatTrans.ext (funext fun X ↦ ?_)
    let E := (evaluation C A).obj X
    change E.map ( _ ≫ (m • 𝟙 (K.X i))) = E.map 0
    rw [E.map_comp, E.map_nsmul, E.map_id, E.map_zero]
    exact kernel.condition _)

private lemma exact_seq (K : CochainComplex (C ⥤ A) ℕ)
    (h : ∀ X, Divisible m (K.asFunctor.obj X)) : (seq m K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  apply exact_of_eval
  intro X
  let E := (evaluation C A).obj X
  have : Epi (m • 𝟙 (E.obj (K.X i))) := h X i
  have eq : ((seq m K).map (eval _ _ i)).map E =
      ShortComplex.mk _ _ (kernel.condition (m • 𝟙 (E.obj (K.X i)))) := by
    change ShortComplex.mk (kernel.ι (m • 𝟙 (E.obj (K.X i)))) (E.map ((m • 𝟙 K).f i)) _ = _
    simp only [nsmul_f_apply, id_f, Functor.map_nsmul]
    rfl
  rw [eq]
  exact { exact := ShortComplex.exact_kernel _ }

private lemma left_quasi {D E : ShortComplex (CochainComplex B ℕ)} (g : D ⟶ E)
    (hd : D.ShortExact) (he : E.ShortExact) (h₂ : QuasiIso g.τ₂) (h₃ : QuasiIso g.τ₃) :
    QuasiIso g.τ₁ := by
  let O := HomologicalComplex.opFunctor B N
  apply (quasiIso_opFunctor_map_iff _).mp
  exact HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap g))
    (he.op.map_of_exact O) (hd.op.map_of_exact O)
    ((quasiIso_opFunctor_map_iff _).mpr h₃) ((quasiIso_opFunctor_map_iff _).mpr h₂)

variable (S : (C ⥤ A) ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    {K L : CochainComplex (C ⥤ A) ℕ}

private lemma mapped_exact (K : CochainComplex (C ⥤ A) ℕ)
    (h : ∀ X, Divisible m (K.asFunctor.obj X)) :
    ((seq m K).map (S.mapHomologicalComplex N)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact ((shortExact_iff_degreewise_shortExact _).mp (exact_seq m K h) i).map_of_exact S

private lemma torsion_quasi (f : K ⟶ L)
    (hk : ∀ X, Divisible m (K.asFunctor.obj X)) (hl : ∀ X, Divisible m (L.asFunctor.obj X))
    (hf : QuasiIso ((S.mapHomologicalComplex N).map f)) :
    QuasiIso ((S.mapHomologicalComplex N).map ((P).map f)) := by
  let g : seq m K ⟶ seq m L :=
    { τ₁ := (P).map f
      τ₂ := f
      τ₃ := f
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun i ↦
        NatTrans.ext (funext fun X ↦ part_natural m ((f.f i).app X))
      comm₂₃ := by
        change f ≫ (m • 𝟙 L) = (m • 𝟙 K) ≫ f
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id] }
  exact left_quasi ((S.mapHomologicalComplex N).mapShortComplex.map g)
    (mapped_exact m S K hk) (mapped_exact m S L hl) hf hf

private def pointwiseIso (K : CochainComplex (C ⥤ A) ℕ) (n : ℕ) :
    (K.asFunctor ⋙ homologyFunctor A N n) ≅ K.homology n := by
  let R := K.sc n
  let E := evaluation C A
  refine NatIso.ofComponents (fun X ↦ R.mapHomologyIso (E.obj X)) ?_
  intro X Y g
  change ShortComplex.homologyMap (R.mapNatTrans (E.map g)) ≫
    (R.mapHomologyIso (E.obj Y)).hom = (R.mapHomologyIso (E.obj X)).hom ≫ R.homology.map g
  rw [R.homologyMap_mapNatTrans, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma pointwise (f : K ⟶ L) (hf : QuasiIso ((S.mapHomologicalComplex N).map f))
    (n : ℕ) : IsIso (S.map (Functor.whiskerRight
      (complexOfFunctorsToFunctorToComplex.map f) (homologyFunctor A N n))) := by
  let g := (shortComplexFunctor _ N n).map f
  have h : ShortComplex.QuasiIso (S.mapShortComplex.map g) :=
    (quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp hf n)
  rw [ShortComplex.quasiIso_iff] at h
  have hi : IsIso (S.map (homologyMap f n)) :=
    ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app
        (Arrow.mk g))).mp h
  let a : Arrow.mk (Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map f)
      (homologyFunctor A N n)) ≅ Arrow.mk (homologyMap f n) :=
    Arrow.isoMk (pointwiseIso K n) (pointwiseIso L n)
      (NatTrans.ext (funext fun X ↦
        (ShortComplex.mapHomologyIso_hom_naturality g ((evaluation C A).obj X)).symm))
  exact ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff (S.mapArrow.mapIso a)).mpr hi

/-- On pointwise divisible complexes, an exact functor inverting the integral
map on cohomology also inverts it on pointwise torsion cohomology. -/
public lemma map_torsion_homology (f : K ⟶ L)
    (hk : ∀ X, Divisible m (K.asFunctor.obj X)) (hl : ∀ X, Divisible m (L.asFunctor.obj X))
    (hf : QuasiIso ((S.mapHomologicalComplex N).map f)) (n : ℕ) :
    IsIso (S.map (Functor.whiskerRight (Functor.whiskerRight
      (complexOfFunctorsToFunctorToComplex.map f) (part m A)) (homologyFunctor A N n))) :=
  pointwise S ((P).map f) (torsion_quasi m S f hk hl hf) n

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcLocalTorsion
