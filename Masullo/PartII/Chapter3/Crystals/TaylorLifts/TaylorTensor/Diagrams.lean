module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorHom
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Extension of scalars across the positive factorial tower preserves the tensor
and unit, including all substitutions and changes of precision. We also put
independently chosen identifications on a common diagram of thickenings.
-/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped MonoidalCategory TensorProduct
universe u v w

namespace TaylorTower
open ModuleCat ChartDescent

section Components
variable {A B : Type u} [CommRing A] [CommRing B] (p : A →+* B)

private theorem tensor_gen (M N : ModuleCat.{u} A) (x : M) (y : N) :
    (Functor.Monoidal.μIso (extendScalars p) M N).inv
      (gen p (M := M ⊗ N) (x ⊗ₜ[A] y)) = gen p x ⊗ₜ[B] gen p y := rfl

private theorem unit_gen (x : A) :
    (Functor.Monoidal.εIso (extendScalars p)).inv
      (gen p (M := ModuleCat.of A A) x) = p x :=
  mul_one (p x)

end Components

variable {J : Type v} [Category.{w} J]
local notation "K" => J × ℕ+ᵒᵈ
local notation "at₀" i:max => op (op i)
variable {R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {S : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
  (P : TaylorTower R S) (M N : PresheafOfModulesOfCommRing.{u} R)

/-- Additivity of projection to a positive order. -/
theorem residue_add (i : K) (x y : M.obj (at₀ i.1)) :
    P.residue M i (x + y) = P.residue M i x + P.residue M i y :=
  ((extendRestrictScalarsAdj (P.q i)).unit.app _).hom.map_add _ _

private theorem tensor_natural {i j : K} (t : i ⟶ j) (z : (M ⊗ N).obj (at₀ i.1)) :
    (P.reduced M ⊗ P.reduced N).map t.op.op
      ((Functor.Monoidal.μIso (extendScalars (P.q i)) (M.obj (at₀ i.1)) (N.obj (at₀ i.1))).inv
        (P.residue (M ⊗ N) i z)) =
    (Functor.Monoidal.μIso (extendScalars (P.q j)) (M.obj (at₀ j.1)) (N.obj (at₀ j.1))).inv
      (P.residue (M ⊗ N) j ((M ⊗ N).map t.1.op.op z)) := by
  change M.obj (at₀ i.1) ⊗[R.obj (at₀ i.1)] N.obj (at₀ i.1) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    let u := (Functor.Monoidal.μIso (extendScalars (P.q i)) (M.obj (at₀ i.1)) (N.obj (at₀ i.1))).inv
    let v := (Functor.Monoidal.μIso (extendScalars (P.q j)) (M.obj (at₀ j.1)) (N.obj (at₀ j.1))).inv
    let a := (P.reduced M ⊗ P.reduced N).map t.op.op
    let b := (M ⊗ N).map t.1.op.op
    exact (congrArg a ((congrArg u (P.residue_add (M ⊗ N) i x y)).trans
      (u.hom.map_add _ _))).trans ((a.hom.map_add _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((congrArg v
          ((congrArg (P.residue (M ⊗ N) j) (b.hom.map_add x y)).trans
            (P.residue_add (M ⊗ N) j _ _))).trans (v.hom.map_add _ _)).symm))
  | tmul x y =>
    exact congrArg₂ (fun (a : P.value M j) (b : P.value N j) => a ⊗ₜ[S.obj (at₀ j)] b)
      (P.map_residue M t x) (P.map_residue N t y)

/-- The scalar extension of the pointwise tensor identifies with the tensor of
the scalar extensions, naturally over the entire diagram of quotients. -/
def tensorIso : P.reduced (M ⊗ N) ≅ P.reduced M ⊗ P.reduced N :=
  P.evaluationIso (fun i => (Functor.Monoidal.μIso (extendScalars (P.q i))
    (M.obj (at₀ i.1)) (N.obj (at₀ i.1))).symm) (P.tensor_natural M N)

/-- The comparison sends the residue of a pure tensor to the pure tensor of residues. -/
theorem tensorIso_residue (i : K) (x : M.obj (at₀ i.1)) (y : N.obj (at₀ i.1)) :
    (P.tensorIso M N).hom.app (at₀ i)
      (P.residue (M ⊗ N) i (x ⊗ₜ[R.obj (at₀ i.1)] y)) =
      P.residue M i x ⊗ₜ[S.obj (at₀ i)] P.residue N i y :=
  tensor_gen (P.q i) _ _ x y

/-- Reduction of the unit is the structure module on the quotient diagram. -/
def unitIso : P.reduced (𝟙_ (PresheafOfModulesOfCommRing.{u} R)) ≅
    𝟙_ (PresheafOfModulesOfCommRing.{u} S) := by
  refine P.evaluationIso (fun i => (Functor.Monoidal.εIso (extendScalars (P.q i))).symm) ?_
  intro i j t x
  exact (congrArg (S.map t.op.op) (unit_gen (P.q i) x)).trans
    ((RingHom.congr_fun (P.natural t) x).trans (unit_gen (P.q j) _).symm)

/-- The map on the structure module is exactly the ring projection. -/
theorem unitIso_residue (i : K) (x : R.obj (at₀ i.1)) :
    P.unitIso.hom.app (at₀ i) (P.residue (𝟙_ (PresheafOfModulesOfCommRing.{u} R)) i x) = P.q i x :=
  unit_gen (P.q i) x

end TaylorTower
namespace TaylorIdentification
attribute [local instance] CrystalSpace.smooth specialFibre_smooth

-- The next two arguments follow the private change and finiteness lemmas of
-- Sec4Lifts_TaylorHom, here with an arbitrary new factorial diagram.
section Change
variable {C K : Type*} [Category* C] [Category* K]

/-- Retain the actual action on sections when changing the diagram of test objects. -/
private theorem chartIso {R : Cᵒᵖ ⥤ RingCat.{u}} {V W : K ⥤ C}
    (a : V.op ≅ W.op) (L : PresheafOfModules.{u} R) (p : V.op ⋙ R ⟶ W.op ⋙ R)
    (hp : p = Functor.whiskerRight a.hom R) :
    ∃ b : (PresheafOfModules.pushforward₀ V R).obj L ≅
        (PresheafOfModules.restrictScalars p).obj ((PresheafOfModules.pushforward₀ W R).obj L),
      ∀ i x, b.hom.app i x = L.map (a.hom.app i) x := by
  subst p
  have hi (i : Kᵒᵖ) : IsIso (L.map (a.hom.app i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (L.presheaf.map (a.hom.app i)))
  let l (i : Kᵒᵖ) := asIso (L.map (a.hom.app i))
  refine ⟨PresheafOfModules.isoMk l ?_, fun _ _ => rfl⟩
  intro i j t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (L.map_comp_apply (V.op.map t) (a.hom.app j) x).symm.trans
    ((L.congr_map_apply (a.hom.naturality t) x).trans
      (L.map_comp_apply (a.hom.app i) (W.op.map t) x))

end Change

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation B)
local notation "O" => crystallineRings (specialFibreSituation B)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
variable {D : AdicCharts B} {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M conn T)

/-- Each object receives a ring map from a factorial chart. Cartesianity
therefore extends finite projectivity from the specified reductions. -/
theorem finiteCoefficients :
    FiniteCartesian O ((Coeffs).obj A.crystal) := by
  let L : PresheafOfModulesOfCommRing.{u} O := (Coeffs).obj A.crystal
  have hc {i j : (GlobalCris.Object Sp)ᵒᵖ} (t : i ⟶ j) : IsIso (chartPullback O L t) := by
    rw [chartPullback_eq]
    exact (GlobalCris.coefficients_isCrystal A.crystal).2 t.unop
  have := A.charts.initial A.compatible
  refine ⟨fun i => ?_, hc⟩
  let a := Classical.arbitrary (CostructuredArrow A.charts.chart.op i)
  let b := (PresheafOfModules.evaluation _ a.left).mapIso A.iso
  have := hc a.hom
  let c := asIso (chartPullback O L a.hom)
  exact ChartDescent.extend_finite ((O).map a.hom).hom
    ((ModuleCat.extendScalars ((O).map a.hom).hom).mapIso b ≪≫ c)
    (((factorialTower D A.charts A.compatible).finiteCartesian A.finite).1 a.left)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Use any compatible choice of realizations
of the factorial quotients. Evaluation on the new tower restricts the old
evaluation along every map over the common quotient. -/
theorem compareTower (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ d : (factorialTower D V hV).reduced T ≅ factorialCoefficients V A.crystal,
      ∀ (i : Tower) (k : V.chart.obj (op i) ⟶ A.charts.chart.obj (op i)),
        (∀ z, k.ring (A.charts.identify i z) = V.identify i z) →
        ∀ x : T.obj (op (op i.1)), d.hom.app (op (op i))
          ((factorialTower D V hV).residue T i x) =
          ((Coeffs).obj A.crystal).map k.op (A.eval i x) := by
  obtain ⟨a, ha⟩ := V.comparison_iso A.charts hV A.compatible
  have he : factorialChange D V A.charts hV A.compatible =
      Functor.whiskerRight (NatIso.op a).hom (GlobalCris.rings Sp) := by
    apply NatTrans.ext
    funext j
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    let i := j.unop.unop
    exact (ha i ((V.identify i).symm x)).symm.trans
      (congrArg (a.hom.app j.unop).ring ((V.identify i).apply_symm_apply x))
  obtain ⟨b, hb⟩ := chartIso (NatIso.op a) ((Coeffs).obj A.crystal) _ he
  let P := factorialTower D V hV
  let Q := factorialTower D A.charts A.compatible
  let F := PresheafOfModules.restrictScalars (factorialChange D V A.charts hV A.compatible)
  obtain ⟨l, hl⟩ := P.changeIso_exists Q (factorialRingEquiv V A.charts)
    (factorialRingEquiv_comp D V A.charts) T
  refine ⟨l ≪≫ F.mapIso A.iso ≪≫ b.symm, fun i k hk x => ?_⟩
  have hid : a.hom.app (op i) ≫ k = 𝟙 _ := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact (congrArg (a.hom.app (op i)).ring (hk z)).trans (ha i z)
  let j := op (op i)
  let y := (F.map A.iso.hom).app j (l.hom.app j (P.residue T i x))
  have h : b.hom.app j (b.inv.app j y) = y :=
    congrArg (fun f => f.app j y) b.inv_hom_id
  let L := (Coeffs).obj A.crystal
  apply (ConcreteCategory.bijective_of_isIso
    ((PresheafOfModules.evaluation _ j).map b.hom)).1
  exact h.trans ((congrArg (A.iso.hom.app j) (hl i x)).trans
    ((hb j _).trans ((L.map_comp_apply k.op (a.hom.app (op i)).op _).symm.trans
      ((L.congr_map_apply (congrArg Quiver.Hom.op hid) _).trans (L.map_id_apply _ _)))).symm)

end TaylorIdentification
end Masullo.ADIV
