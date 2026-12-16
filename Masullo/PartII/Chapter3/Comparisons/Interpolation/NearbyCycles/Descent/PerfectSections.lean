module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectResolution
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestSections
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Additive

/-! Complete II.3.8.4.1. Sections on perfect tests are computed by
the perfected universal terms, naturally in additive coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory Coherent PrimeComparison AlgebraicTopology
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "U" => ObjectProperty.ι (tests p R)

private def restrict (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) :
    (Test p R ⥤ AddCommGrpCat.{u+1}) ⥤ ((tests p R).FullSubcategory ⥤ AddCommGrpCat.{u+1}) :=
  (Functor.whiskeringLeft _ _ _).obj (tests p R).ι

private instance additiveRestrict : (restrict p R).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (U)).Additive

private theorem diff (n : ℕ) :
    (restrict p R).map ((Global.resolution D).complex.d (n+1) n) =
      (perfectResolution D he).complex.d (n+1) n := by
  change (restrict p R).map
    ((AlternatingFaceMapComplex.obj (Global.freeRows (vertices D)).left).d (n+1) n) =
    (AlternatingFaceMapComplex.obj (Global.freeRows ((U) ⋙ vertices D)).left).d (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq, Functor.map_sum]
  simp only [Functor.map_zsmul]
  rfl

variable (B : (tests p R).FullSubcategory ⥤ AddCommGrpCat.{u+1})

/-- Hom from the restricted projective resolution on perfect tests. -/
@[expose] public def sections : CochainComplex AddCommGrpCat.{u+1} ℕ :=
  ((preadditiveYoneda.obj B).mapHomologicalComplex _).obj (perfectResolution D he).complex.op

/-- Restricting the resolution is adjoint to pulling the coefficients
back along perfection. -/
public def sectionsIso : sections he D B ≅ Global.sections D ((reflect (p := p) R he) ⋙ B) := by
  let a : restrict p R ⊣ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (reflect (p := p) R he) :=
    (adjunction (p := p) R he).whiskerLeft _
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦
    (a.homAddEquiv ((Global.resolution D).complex.X n) B).toAddCommGrpIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  apply ConcreteCategory.hom_ext
  intro g
  have h := a.homEquiv_naturality_left ((Global.resolution D).complex.d (i+1) i) g
  rw [diff he D] at h
  exact h.symm

/-- Change coefficients on the perfect category by postcomposition. -/
@[expose] public def sectionsMap {B' : (tests p R).FullSubcategory ⥤ AddCommGrpCat.{u+1}}
    (f : B ⟶ B') : sections he D B ⟶ sections he D B' :=
  (NatTrans.mapHomologicalComplex (preadditiveYoneda.map f) _).app
    (perfectResolution D he).complex.op

/-- Naturality in coefficients, in particular for the Frobenius action. -/
public theorem sectionsIso_natural {B' : (tests p R).FullSubcategory ⥤ AddCommGrpCat.{u+1}}
    (f : B ⟶ B') : sectionsMap he D B f ≫ (sectionsIso he D B').hom =
    (sectionsIso he D B).hom ≫ Global.sectionsMap D _
      (Functor.whiskerLeft (reflect (p := p) R he) f) := by
  let a : restrict p R ⊣ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
      (reflect (p := p) R he) := (adjunction (p := p) R he).whiskerLeft _
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro g
  exact a.homEquiv_naturality_right (X := (Global.resolution D).complex.X n) g f

/-- Restricting the coefficient functor to perfected universal Čech terms
computes derived sections on perfect tests. -/
public def calculate : sections he D B ≅
    (alternatingCofaceMapComplex _).obj (chart D ⋙ reflect (p := p) R he ⋙ B) :=
  sectionsIso he D B ≪≫ Global.sectionsIso D _

/-- All endomorphisms are transported by the same calculation. -/
public theorem calculate_natural (f : B ⟶ B) :
    sectionsMap he D B f ≫ (calculate he D B).hom = (calculate he D B).hom ≫
      (alternatingCofaceMapComplex _).map
        (Functor.whiskerLeft (chart D ⋙ reflect (p := p) R he) f) := by
  rw [calculate, Iso.trans_hom, ← Category.assoc, sectionsIso_natural,
    Category.assoc, Global.sectionsIso_natural, Category.assoc]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
