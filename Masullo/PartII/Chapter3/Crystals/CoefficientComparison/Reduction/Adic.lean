module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Diagram
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Powers

/-!
# Effectivity for the coefficient diagram of a given sheaf

ADIV v1, Lemma 4.1.3 and Theorem 4.1.4, p. 20.
Use one completed cartesian module for the whole diagram. Its adic
reductions realize the chosen adic system. Its projections to the finite
charts give the actual ordinary limits used in Corollary 4.1.5.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open AdicComparison ChartDescent
attribute [local instance] CrystalSpace.smooth
universe u

private theorem same_quotient {S R T : Type u} [CommRing S] [CommRing R] [CommRing T]
    (p : S →+* R) (q : S →+* T) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : RingHom.ker p = RingHom.ker q) :
    ∃ e : R ≃+* T, ∀ x, e (p x) = q x := by
  let f := Ideal.quotEquivOfEq hk
  let g := RingHom.quotientKerEquivOfSurjective hq
  exact ⟨((RingHom.quotientKerEquivOfSurjective hp).symm.trans f).trans g, fun x =>
    (congrArg (fun y => g (f y)) (RingHom.quotientKerEquivOfSurjective_symm_apply hp x)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hq x)⟩

variable {B : CrystalSpace.{u}}
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "FiniteIdx" => PrecisionIndex B.toBase
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "R" => unopUnop _ ⋙ completed B
local notation "Cart" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "ix" i:max => op (op i)
local notation "forgetOrder" => Functor.op (Functor.op (CategoryTheory.Prod.fst (Pairs) ℕ+ᵒᵈ))

section Adic
variable (D : AdicCharts B)

private def projectAdic : forgetOrder ⋙ (R) ⟶ D.rings where
  app i := CommRingCat.ofHom (D.project i.unop.unop)
  naturality _ _ t := CommRingCat.hom_ext (D.natural t.unop.unop).symm

private theorem projectAdic_equiv : (changeSystem forgetOrder (projectAdic D)).IsEquivalence := by
  let W := (positive B).op.op ⋙ AdicDiagram.system B.toBase B.normalization
  let p (i : Tower) := AdicDiagram.projection B.toBase B.normalization ((positive B).obj i)
  have hk (i : Tower) : RingHom.ker (p i) = RingHom.ker (D.project i) :=
    (AdicDiagram.ker_finite B.toBase B.normalization _ _ rfl).trans (D.kernel i).symm
  have hp (i : Tower) : Function.Surjective (p i) :=
    AdicDiagram.projection_surjective B.toBase B.normalization _
  choose e he using fun i => same_quotient (p i) (D.project i) (hp i) (D.onto i) (hk i)
  have hn {i j : Tower} (t : i ⟶ j) (x : W.obj (ix i)) :
      e j (W.map t.op.op x) = D.rings.map t.op.op (e i x) := by
    obtain ⟨y, rfl⟩ := hp i x
    exact (congrArg (e j) (RingHom.congr_fun
      (AdicDiagram.projection_natural B.toBase B.normalization ((positive B).map t)) y)).trans
      ((he j _).trans ((RingHom.congr_fun (D.natural t) y).symm.trans
        (congrArg (D.rings.map t.op.op) (he i y).symm)))
  let a : W ≅ D.rings := NatIso.ofComponents (fun i => (e i.unop.unop).toCommRingCatIso)
    (fun g => CommRingCat.hom_ext (RingHom.ext (hn g.unop.unop)))
  obtain ⟨b⟩ := change_comp forgetOrder (powerProjection B) (𝟭 _) (T := D.rings) a.hom
    (projectAdic D) (fun i => RingHom.ext (he i.unop.unop))
  have := change_iso a
  have := power_equiv B
  exact Functor.isEquivalence_of_iso b.symm

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. A cartesian system on *any* of the
specified adic diagrams comes by reduction from a completed cartesian
module. The isomorphisms commute on representatives with every arrow. -/
theorem lift_adic (S : ObjectProperty.FullSubcategory (FiniteCartesian D.rings)) :
    ∃ P : Cart, ∃ a : ∀ i : Tower, (extendScalars (D.project i)).obj
        (P.obj.obj (ix i.1)) ≅ S.obj.obj (ix i),
      ∀ {i j : Tower} (t : i ⟶ j) x,
        S.obj.map t.op.op ((a i).hom (gen (D.project i) x)) =
          (a j).hom (gen (D.project j) (P.obj.map t.1.op.op x)) := by
  let V := changeSystem forgetOrder (projectAdic D)
  have : V.IsEquivalence := projectAdic_equiv D
  let P := V.objPreimage S
  let e := (ObjectProperty.ι (FiniteCartesian D.rings)).mapIso (V.objObjPreimageIso S)
  refine ⟨P, fun i => (PresheafOfModules.evaluation _ (ix i)).mapIso e, ?_⟩
  intro i j t x
  exact (PresheafOfModules.naturality_apply e.hom t.op.op (gen (D.project i) x)).symm.trans
    (congrArg (e.hom.app (ix j)) (changeSystem_gen forgetOrder (projectAdic D) P t.op.op x))

end Adic

local notation "site" i:max => Functor.obj (CoverCharts.chart B.toBase B.normalization) i
local notation "Sc" i:max => (Functor.obj (PrismaticOpen.crystalRings B.toBase B.normalization) (site i) : CommRingCat)

/-- Completed scalar projection in the coordinates of sections of
the whole finite affine scheme. -/
@[expose] def finiteScalar (i : FiniteIdx) :
    (completed B).obj i.1 →+* Sc i :=
  (Scheme.ΓSpecIso ((coeff B).obj i)).inv.hom.comp (proj B i)

/-- The chart projection is a map of algebras over the base. -/
theorem finite_base (i : FiniteIdx) (z : B.ring) :
    finiteScalar (B := B) i (algebraMap B.ring (i.1.1.completedEnvelope i.1.2.len B.normalization) z) =
      algebraMap B.ring (site i).unop.sections z := by
  let X := i.scheme B.normalization
  let y := (Scheme.ΓSpecIso ((coeff B).obj i)).inv
    (algebraMap B.ring (i.1.1.coefficient i.1.2.len B.normalization i.2.1 i.2.2) z)
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) y).symm

/-- Joint completeness of the completed envelope in chart coordinates. -/
theorem finite_complete (i : Pairs) :
    let d : ℕ → FiniteIdx := fun n => (i, (n.succPNat, n.succPNat))
    ScalarLimit (A := (completed B).obj i) (B := fun n => Sc (d n))
      (fun n => finiteScalar (B := B) (d n)) := by
  intro d
  let F := i.1.precisionSystem i.2.len B.normalization
  have h (n : ℕ) (x : F.limit) : finiteScalar (B := B) (d n) x =
      (Scheme.ΓSpecIso ((coeff B).obj (d n))).inv (x.val n) :=
    congrArg (Scheme.ΓSpecIso _).inv (i.1.precisionProjection_diag B.normalization i.2.len n x)
  constructor
  · intro n y
    obtain ⟨z, rfl⟩ := (Scheme.ΓSpecIso ((coeff B).obj (d n))).commRingCatIsoToRingEquiv.symm.surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := F.level n) z
    exact ⟨F.of x, h n _⟩
  · intro y hy
    have hc (n : ℕ) (x x' : F.limit) (w : finiteScalar (B := B) (d n) x = finiteScalar (B := B) (d n) x') :
        x.val n = x'.val n :=
      (Scheme.ΓSpecIso ((coeff B).obj (d n))).commRingCatIsoToRingEquiv.symm.injective
        ((h n x).symm.trans (w.trans (h n x')))
    let z := fun n => (show F.limit from y n).val n
    have hz : z ∈ F.limit := TauCeti.mem_ringTowerLimit.mpr fun n =>
      (F.compat (y (n+1)) (Nat.le_succ n)).trans (hc n _ _ (hy n))
    refine ⟨⟨z, hz⟩, fun n => (h n ⟨z, hz⟩).trans (h n (y n)).symm, fun x hx => ?_⟩
    exact Subtype.ext (funext fun n => hc n x (y n) (hx n))

end Masullo.ADIV.CoefficientReduction
