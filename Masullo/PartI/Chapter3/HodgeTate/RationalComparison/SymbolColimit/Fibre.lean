module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Types.Filtered
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2926–2936, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5626–5636, 5754–5773).

Specialize the alternating complex of a cosimplicial Habiro algebra in
natural degrees. Its cohomology commutes with filtered colimits. For the
common nerve we track the class of a lift through extension by zero and
the identification with the terms of the Bockstein complex.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolColimit

open CategoryTheory Limits HomologicalComplex
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "extN" => ComplexShape.embeddingUpNat
local notation "G[" f "," I "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up I))

section Fibre

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. First take the
alternating complex of completed terms, then specialize at the root. -/
@[expose] def fibre (m : ℕ) [NeZero m] :
    (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤ CochainComplex (ModuleCat.{0} k[m]) ℕ :=
  (Functor.whiskeringRight _ _ _).obj
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
        forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro) ⋙ G[zetaHom m,ℕ]

/-- Cohomology of the specialized alternating complex in one degree. -/
@[expose] def cohomology (m : ℕ) [NeZero m] (n : ℕ) :
    (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤ ModuleCat.{0} k[m] :=
  fibre m ⋙ homologyFunctor _ _ n

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro))
  (m : ℕ) [NeZero m]

private def fibreColimit : IsColimit ((fibre m).mapCocone (colimit.cocone F)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌
  let U := forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)
  have h : IsColimit (U.mapCocone (ev.mapCocone (colimit.cocone F))) := by
    apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  exact isColimitOfPreserves (ModuleCat.extendScalars (zetaHom m)) h

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 76–78. The actual
inclusions of stages induce a colimit cocone on cohomology. -/
def cohomologyColimit (n : ℕ) :
    IsColimit ((cohomology m n).mapCocone (colimit.cocone F)) := by
  let H := homologyFunctor (ModuleCat.{0} k[m]) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  exact isColimitOfPreserves H (fibreColimit F m)

/-- Each class is represented in the cohomology of one stage. -/
theorem exists_stage (n : ℕ) (x : (cohomology m n).obj (colimit F)) :
    ∃ i, ∃ y : (cohomology m n).obj (F.obj i),
      (cohomology m n).map (colimit.ι F i) y = x := by
  let hc := isColimitOfPreserves (forget (ModuleCat.{0} k[m])) (cohomologyColimit F m n)
  exact Types.jointly_surjective _ hc x

/-- A class which dies in the colimit dies under one transition. -/
theorem eventually_zero (n : ℕ) (i : J) (x : (cohomology m n).obj (F.obj i))
    (h : (cohomology m n).map (colimit.ι F i) x = 0) :
    ∃ (j : J) (f : i ⟶ j), (cohomology m n).map (F.map f) x = 0 := by
  let hc := isColimitOfPreserves (forget _) (cohomologyColimit F m n)
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i) x 0).mp
    (h.trans (map_zero ((cohomology m n).map (colimit.ι F i)).hom).symm)
  exact ⟨j, f, hf.trans (map_zero ((cohomology m n).map (F.map f)).hom)⟩

end Fibre

section Representatives

variable {k : Type} [CommRing k] {K L : CochainComplex (ModuleCat.{0} k) ℕ} {n : ℕ}

/-- A specified cochain represents a specified cohomology class. -/
@[expose] def Represents (K : CochainComplex (ModuleCat.{0} k) ℕ) (n : ℕ)
    (x : K.X n) (y : K.homology n) : Prop :=
  ∃ z : K.cycles n, K.iCycles n z = x ∧ K.homologyπ n z = y

/-- Classes represented by the same cochain agree. -/
theorem Represents.unique {x : K.X n} {y y' : K.homology n}
    (h : Represents K n x y) (h' : Represents K n x y') : y = y' := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := h'
  exact congrArg (K.homologyπ n) ((ModuleCat.mono_iff_injective (K.iCycles n)).mp
    inferInstance (hz.trans hw.symm))

/-- Transport a representative by a cochain map. -/
theorem Represents.map {x : K.X n} {y : K.homology n}
    (h : Represents K n x y) (φ : K ⟶ L) :
    Represents L n (φ.f n x) (homologyMap φ n y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨cyclesMap φ n z, ConcreteCategory.congr_hom (cyclesMap_i φ n) z,
    (ConcreteCategory.congr_hom (homologyπ_naturality φ n) z).symm⟩

end Representatives

section FiniteLift

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro))
  (m : ℕ) [NeZero m] (n : ℕ)

/-- If a cochain represents a class after passage to the colimit, its
image already represents a preimage of that class at a finite enlargement.
This tests the vanishing of the differential in the next cochain group. -/
theorem eventually_represents (i : J) (x : ((fibre m).obj (F.obj i)).X n)
    (y : (cohomology m n).obj (colimit F))
    (h : Represents ((fibre m).obj (colimit F)) n (((fibre m).map (colimit.ι F i)).f n x) y) :
    ∃ (j : J) (f : i ⟶ j) (z : (cohomology m n).obj (F.obj j)),
      Represents ((fibre m).obj (F.obj j)) n (((fibre m).map (F.map f)).f n x) z ∧
        (cohomology m n).map (colimit.ι F j) z = y := by
  let C := (fibre m).obj (colimit F)
  let d := ((fibre m).obj (F.obj i)).d n (n+1) x
  have hd : ((fibre m).map (colimit.ι F i)).f (n+1) d = 0 := by
    obtain ⟨w, hw, _⟩ := h
    have he := ConcreteCategory.congr_hom (((fibre m).map (colimit.ι F i)).comm n (n+1)) x
    refine he.symm.trans ?_
    rw [ModuleCat.comp_apply, ← hw]
    exact ConcreteCategory.congr_hom (C.iCycles_d n (n+1)) w
  let ev := HomologicalComplex.eval (ModuleCat.{0} k[m]) (ComplexShape.up ℕ) (n+1)
  let hc := isColimitOfPreserves (forget _) (isColimitOfPreserves ev (fibreColimit F m))
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i) d 0).mp
    (hd.trans (map_zero (((fibre m).map (colimit.ι F i)).f (n+1)).hom).symm)
  let K := (fibre m).obj (F.obj j)
  let g := (fibre m).map (F.map f)
  have hg : K.d n (n+1) (g.f n x) = 0 :=
    (ConcreteCategory.congr_hom (g.comm n (n+1)) x).trans
      (hf.trans (map_zero (g.f (n+1)).hom))
  let w := K.cyclesMk (g.f n x) (n+1) (by simp) hg
  have hw : Represents K n (g.f n x) (K.homologyπ n w) :=
    ⟨w, K.i_cyclesMk _ _ _ _, rfl⟩
  refine ⟨j, f, _, hw, ?_⟩
  have he : g ≫ (fibre m).map (colimit.ι F j) = (fibre m).map (colimit.ι F i) := by
    dsimp only [g]
    rw [← Functor.map_comp, colimit.w]
  have hz := hw.map ((fibre m).map (colimit.ι F j))
  have hx := ConcreteCategory.congr_hom (congrArg (fun a => a.f n) he) x
  rw [comp_f, ModuleCat.comp_apply] at hx
  rw [hx] at hz
  exact hz.unique h

end FiniteLift

section Lifts

variable {m : ℕ} [NeZero m] {n : ℕ}
  {F F' : SimplexCategory ⥤ CommAlgCat.{0} Habiro}

/-- A cochain before specialization, reduced by tensoring with one. -/
@[expose] def reduce (m : ℕ) [NeZero m] (F : SimplexCategory ⥤ CommAlgCat.{0} Habiro)
    (n : ℕ) (x : F.obj ⦋n⦌) : ((fibre m).obj F).X n :=
  (1 : k[m]) ⊗ₜ[Habiro,zetaHom m] x

/-- Representatives on the completed terms, before scalar extension,
are transported using the original maps of cosimplicial algebras. -/
theorem map_representative (φ : F ⟶ F') {x : F.obj ⦋n⦌} {y : (cohomology m n).obj F}
    (h : Represents ((fibre m).obj F) n (reduce m F n x) y) :
    Represents ((fibre m).obj F') n (reduce m F' n ((φ.app ⦋n⦌).hom x))
      ((cohomology m n).map φ y) :=
  h.map ((fibre m).map φ)

private theorem unextend {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (K : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    let Y := G[f,ℕ].obj K
    let R' := G[f,ℤ].obj (K.extend extN)
    ∃ e : R'.homology n ≅ Y.homology n, ∀ (x : K.X n) (z : R'.cycles n),
      R'.iCycles n z = (1 : T) ⊗ₜ[R,f] ((K.extendXIso extN (i := n) (i' := n) rfl).inv x) →
      Represents Y n ((1 : T) ⊗ₜ[R,f] x) (e.hom (R'.homologyπ n z)) := by
  intro Y R'
  let h := ComplexShape.embeddingUpNat_f n
  let E := mapHomologicalComplexExtendIso (ModuleCat.extendScalars f) K extN
  let B := Y.extendCyclesIso extN h
  let D := Y.extendHomologyIso extN h
  refine ⟨homologyMapIso E.symm n ≪≫ D, fun x z hz => ?_⟩
  let w := cyclesMap E.inv n z
  refine ⟨B.hom w, ?_, ?_⟩
  · have he : E.inv.f n ≫ (Y.extendXIso extN h).hom =
        (ModuleCat.extendScalars f).map (K.extendXIso extN h).hom := by
      rw [← cancel_epi (E.hom.f n), ← Category.assoc, ← comp_f, E.hom_inv_id, id_f,
        Category.id_comp]
      dsimp only [E]
      rw [mapHomologicalComplexExtendIso_hom_f _ _ _ h, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id (Y.extendXIso extN h).hom).symm
    have he' : cyclesMap E.inv n ≫ B.hom ≫ Y.iCycles n =
        R'.iCycles n ≫ (ModuleCat.extendScalars f).map (K.extendXIso extN h).hom := by
      dsimp only [B]
      rw [extendCyclesIso_hom_iCycles, cyclesMap_i_assoc, he]
    refine (ConcreteCategory.congr_hom he' z).trans ?_
    rw [ModuleCat.comp_apply, hz]
    exact (ModuleCat.ExtendScalars.map_tmul f (K.extendXIso extN h).hom 1
      ((K.extendXIso extN h).inv x)).trans (congrArg ((ModuleCat.extendRestrictScalarsAdj f).unit.app
        (K.X n)) (ModuleCat.hom_inv_apply (K.extendXIso extN h) x))
  · exact (ConcreteCategory.congr_hom (homologyπ_extendHomologyIso_hom Y extN h) w).symm.trans
      (congrArg D.hom (ConcreteCategory.congr_hom (homologyπ_naturality E.inv n) z).symm)

local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) extN)
local notation "t[" m "]" => (algebraMap S Habiro (cycl m))
local notation "W[" ν "," A "," hm "]" =>
  (bockstein (algebraMap S Habiro (cycl _)) E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl _)))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The Bockstein term
is the colimit cohomology, compatibly with the given representatives. -/
theorem comparison (ν : Enlargement) (A : SmoothZ) (hm : 1 < m) (n : ℕ) :
    let C := Masullo.ADII.Hab.common (enlargedData ν) A
    ∃ e : (G[zetaHom m,ℤ].obj W[ν,A,hm]).X n ≅ (cohomology m n).obj C,
      ∀ (x : decalageCycles t[m] E[ν,A] n) (y : C.obj ⦋n⦌),
        x.val = ((totalComplex (enlargedData ν) A).extendXIso extN (i := n) (i' := n) rfl).inv y →
        Represents ((fibre m).obj C) n (reduce m C n y)
          (e.hom ((1 : k[m]) ⊗ₜ[Habiro,zetaHom m]
            (Submodule.Quotient.mk (p := bocksteinRel t[m] E[ν,A] n) x))) := by
  intro C
  obtain ⟨ρ, hρ⟩ := beta_normalization_rho ν A hm n
  obtain ⟨d, hd⟩ := unextend (zetaHom m) (totalComplex (enlargedData ν) A) n
  refine ⟨ρ ≪≫ d, fun x y hx => ?_⟩
  obtain ⟨z, hz, hπ⟩ := hρ x
  rw [hx] at hz
  have hp := hd y z hz
  rw [← hπ] at hp
  exact hp

end Lifts

end Masullo.ADII.Hab.SymbolColimit
