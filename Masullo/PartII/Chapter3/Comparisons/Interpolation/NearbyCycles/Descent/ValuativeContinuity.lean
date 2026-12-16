module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueModel
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLocalTorsionExact
import Mathlib.CategoryTheory.Filtered.Connected

/-! Complete II.3.8.4.1. Passing from continuity of integral étale cohomology
to continuity for the termwise torsion in the fixed big-site resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeContinuity

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry Opposite
local notation "N" => ComplexShape.up ℕ
variable {C A B : Type*} [Category* C] [Category* A] [Abelian A] [Category* B] [Abelian B]
variable (S : (C ⥤ A) ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    {K L : CochainComplex (C ⥤ A) ℕ}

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

private lemma pointwiseReverse (f : K ⟶ L)
    (hf : ∀ n, IsIso (S.map (Functor.whiskerRight
      (complexOfFunctorsToFunctorToComplex.map f) (homologyFunctor A N n)))) :
    QuasiIso ((S.mapHomologicalComplex N).map f) := by
  rw [quasiIso_iff]
  intro n
  let g := (shortComplexFunctor _ N n).map f
  let a : Arrow.mk (Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map f)
      (homologyFunctor A N n)) ≅ Arrow.mk (homologyMap f n) :=
    Arrow.isoMk (pointwiseIso K n) (pointwiseIso L n)
      (NatTrans.ext (funext fun X ↦
        (ShortComplex.mapHomologyIso_hom_naturality g ((evaluation C A).obj X)).symm))
  have hi : IsIso (S.map (homologyMap f n)) :=
    ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff (S.mapArrow.mapIso a)).mp (hf n)
  apply (quasiIsoAt_iff _ n).mpr
  change ShortComplex.QuasiIso (S.mapShortComplex.map g)
  rw [ShortComplex.quasiIso_iff]
  exact ((MorphismProperty.isomorphisms B).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app
        (Arrow.mk g))).mpr hi

private def transpose (F : C ⥤ CochainComplex A ℕ) : CochainComplex (C ⥤ A) ℕ where
  X n := F ⋙ eval _ N n
  d n k := { app := fun i ↦ (F.obj i).d n k
             naturality := fun _ _ f ↦ (F.map f).comm n k }
  shape n k h := NatTrans.ext (funext fun i ↦ (F.obj i).shape n k h)
  d_comp_d' n k l _ _ := NatTrans.ext (funext fun i ↦ (F.obj i).d_comp_d n k l)

private def transposeMap {F G : C ⥤ CochainComplex A ℕ} (f : F ⟶ G) : transpose F ⟶ transpose G where
  f n := Functor.whiskerRight f (eval _ N n)
  comm' n k _ := NatTrans.ext (funext fun i ↦ (f.app i).comm n k)

private theorem torsion (m : ℕ) {F G : C ⥤ CochainComplex A ℕ} (f : F ⟶ G)
    (hk : ∀ X, TorsionTotal.Divisible m (F.obj X))
    (hl : ∀ X, TorsionTotal.Divisible m (G.obj X))
    (hf : ∀ n, IsIso (S.map (Functor.whiskerRight f (homologyFunctor A N n))))
    (n : ℕ) : IsIso (S.map (Functor.whiskerRight (Functor.whiskerRight f
      (TorsionTotal.part m A)) (homologyFunctor A N n))) :=
  ArcLocalTorsion.map_torsion_homology m S (transposeMap f) hk hl
    (pointwiseReverse S _ hf) n

private theorem criterion {J : Type*} [Category* J] [CategoryTheory.IsConnected J]
    [HasColimitsOfShape J A] {D : J ⥤ C} (c : Cocone D) (G : C ⥤ A) :
    Nonempty (IsColimit (G.mapCocone c)) ↔ IsIso (colim.map (Functor.whiskerRight c.ι G)) := by
  have h : (G.mapCocone c).ι = Functor.whiskerRight c.ι G ≫ (Functor.constComp J c.pt G).hom :=
    NatTrans.ext (funext fun _ ↦ (Category.comp_id _).symm)
  rw [Cocone.isColimit_iff_isIso_colimMap_ι, h]
  change IsIso (colim.map (_ ≫ _)) ↔ _
  rw [Functor.map_comp, isIso_comp_right_iff]

universe u
variable {I : Type u} [Preorder I]

/-- The spectrum of a ring colimit is a limit of the affine schemes. -/
public theorem affine {F : I ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c) :
    Nonempty (IsLimit (Scheme.Spec.mapCone c.op)) := ⟨isLimitOfPreserves _ hc.op⟩

variable [Nonempty I] [IsDirected I (· ≤ ·)]

/-- A directed cocone computing integral cohomology in every degree also
computes cohomology of the actual torsion subcomplex in every degree. -/
public theorem continuity {F : I ⥤ CommRingCat.{u}} (c : Cocone F)
    (h : ∀ n, Nonempty (IsColimit ((RigidValue.integral ⋙
      homologyFunctor _ N n).mapCocone c))) (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((ArcSupport.etale m ⋙ homologyFunctor _ N n).mapCocone c)) := by
  have : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  rw [criterion]
  exact torsion (colim : (I ⥤ AddCommGrpCat.{u+1}) ⥤ _) m
    (Functor.whiskerRight c.ι RigidValue.integral)
    (fun i ↦ RigidValue.divisible m (F.obj i)) (fun _ ↦ RigidValue.divisible m c.pt)
    (fun k ↦ (criterion c (RigidValue.integral ⋙ homologyFunctor _ N k)).mp (h k)) n

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeContinuity
