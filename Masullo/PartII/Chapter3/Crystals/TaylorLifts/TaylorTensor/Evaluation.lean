module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Product
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

To compare many choices simultaneously, use one map from a self-embedded
chart to a factorial quotient. Its restriction to the closed affine need
not be surjective. Instead the restricted sections span by cartesianity.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris FibreConnection
open scoped MonoidalCategory TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Emb" => EmbeddedChart (selfEmbedding (specialFibreSituation B))
local notation "at₀" i:max => op (op i)

/-- A common test for identified Taylor transports on the same affine.
Its arrows to all presentations have identical maps on the actual quotient. -/
structure Test (U : Emb) where
  i : Tower
  arrow (V : FactorialCharts B) (hV : V.Compatible) : U.level 0 ⟶ V.chart.obj (op i)
  agree (V W : FactorialCharts B) (hV : V.Compatible) (hW : W.Compatible) (z) :
    (arrow V hV).ring (V.identify i z) = (arrow W hW).ring (W.identify i z)

/-- Lift any given test arrow over one quotient to a common test. -/
theorem test_over (U : Emb) (V : FactorialCharts B) (hV : V.Compatible) (i : Tower)
    (p : U.level 0 ⟶ V.chart.obj (op i)) :
    ∃ s : Test U, ∃ h : s.i = i, h ▸ s.arrow V hV = p := by
  let e (W : FactorialCharts B) (hW : W.Compatible) := (W.comparison_iso V hW hV).choose
  let s : Test U :=
    { i := i
      arrow := fun W hW => p ≫ (e W hW).hom.app (op i)
      agree := fun W Z hW hZ z => congrArg p.ring
        (((W.comparison_iso V hW hV).choose_spec i z).trans
          ((Z.comparison_iso V hZ hV).choose_spec i z).symm) }
  refine ⟨s, rfl, ?_⟩
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro y
  obtain ⟨z, rfl⟩ := (V.identify i).surjective y
  exact congrArg p.ring ((V.comparison_iso V hV hV).choose_spec i z)

/-- Initiality of the factorial charts supplies a common test on every open. -/
theorem test_exists (U : Emb) : Nonempty (Test U) := by
  obtain ⟨V, hV⟩ := factorialCharts_exists B
  have := V.initial hV
  let a := Classical.arbitrary (CostructuredArrow V.chart.op (op (U.level 0)))
  exact ⟨(test_over U V hV a.left.unop.unop a.hom.unop).choose⟩

variable {M N : (specialFibreSituation B).X.Modules}
  {d : ZariskiConnection (H := specialFibreSituation B) M}
  {d' : ZariskiConnection (H := specialFibreSituation B) N}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M d T) (A' : TaylorIdentification D N d' T')
variable {U : EmbeddedChart (selfEmbedding (specialFibreSituation B))} (s : Test U)

/-- Pull a completed section to the affine via the specified evaluation. -/
@[expose] def specialize (x : T.obj (at₀ s.i.1)) : U.sections M :=
  read A.assoc U ((coeff A.crystal).map (s.arrow A.charts A.compatible).op (A.eval s.i x))

/-- The map determined by the Hom equivalence, on affine sections. -/
@[expose] def onSections (f : T ⟶ T') (U : Emb) : U.sections M →ₗ[U.base.R] U.sections N :=
  (((A.homEquiv A').symm f).val.val.app (op U.U.1)).hom

/-- The underlying horizontal map of a completed morphism is computed on
the specializations by applying that morphism before evaluation. -/
theorem onSections_specialize (f : T ⟶ T') (x : T.obj (at₀ s.i.1)) :
    A.onSections A' f U (A.specialize s x) =
      A'.specialize s (f.app (at₀ s.i.1) x) :=
  (A.homEquiv_symm_induces A' f U s.i (s.arrow A.charts A.compatible)
    (s.arrow A'.charts A'.compatible) (s.agree _ _ _ _) x).symm

section Detection

private theorem chart_map_ext {C : Type*} [Category* C] {S : Cᵒᵖ ⥤ CommRingCat.{u}}
    {L : PresheafOfModulesOfCommRing.{u} S} (hL : FiniteCartesian S L)
    {i j : Cᵒᵖ} (p : i ⟶ j) {N : ModuleCat.{u} (S.obj j)} {f g : L.obj j ⟶ N}
    (h : ∀ x, f (L.map p x) = g (L.map p x)) : f = g := by
  have := hL.2 p
  apply (cancel_epi (chartPullback S L p)).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hx := chartPullback_one_tmul S L p x
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
  exact (congrArg f hx).trans ((h x).trans (congrArg g hx).symm)

/-- Specializations span. Adapt the detection argument of Sec4Lifts_TaylorHom
to arbitrary linear maps on the affine, with no global descent assumption. -/
theorem specialize_ext {W : ModuleCat.{u} U.base.R} (f g : U.sections M →ₗ[U.base.R] W)
    (h : ∀ x, f (A.specialize s x) = g (A.specialize s x)) :
    ∀ z, f z = g z := by
  let F := ModuleCat.restrictScalars.{u} (U.P.fiber 0).augmentation.toRingHom
  let X : ModuleCat.{u} (U.P.fiber 0).B := moduleAt A.crystal (U.level 0)
  let u : X ⟶ F.obj (U.sections M) :=
    ModuleCat.ofHom (R := (U.P.fiber 0).B) (X := X) (Y := F.obj (U.sections M)) {
      toFun := read A.assoc U
      map_add' := (read A.assoc U).map_add
      map_smul' := fun r m => A.assoc.laws.scalar U r m }
  let v : U.sections M ⟶ W := ModuleCat.ofHom (R := U.base.R) (X := U.sections M) (Y := W) f
  let w : U.sections M ⟶ W := ModuleCat.ofHom (R := U.base.R) (X := U.sections M) (Y := W) g
  have he : u ≫ F.map v = u ≫ F.map w := by
    apply chart_map_ext A.finiteCoefficients (s.arrow A.charts A.compatible).op
    intro y
    obtain ⟨x, rfl⟩ := A.eval_surjective s.i y
    exact h x
  intro z
  obtain ⟨x, rfl⟩ := (read A.assoc U).surjective z
  exact ConcreteCategory.congr_hom he x

end Detection
section Comparison

private theorem Test.factor (V W : FactorialCharts B) (hV : V.Compatible) (hW : W.Compatible)
    (p : V.chart.obj (op s.i) ⟶ W.chart.obj (op s.i))
    (hp : ∀ z, p.ring (W.identify s.i z) = V.identify s.i z) :
    s.arrow V hV ≫ p = s.arrow W hW := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := (W.identify s.i).surjective x
  exact (congrArg (s.arrow V hV).ring (hp z)).trans (s.agree V W hV hW z)

private theorem specialize_via (V : FactorialCharts B) (hV : V.Compatible)
    (p : V.chart.obj (op s.i) ⟶ A.charts.chart.obj (op s.i))
    (hp : ∀ z, p.ring (A.charts.identify s.i z) = V.identify s.i z)
    (x : T.obj (at₀ s.i.1)) :
    (coeff A.crystal).map (s.arrow V hV).op ((coeff A.crystal).map p.op (A.eval s.i x)) =
      (coeff A.crystal).map (s.arrow A.charts A.compatible).op (A.eval s.i x) :=
  ((coeff A.crystal).map_comp_apply p.op (s.arrow V hV).op _).symm.trans
    ((coeff A.crystal).congr_map_apply
      (congrArg Quiver.Hom.op (s.factor V A.charts hV A.compatible p hp)) _)

variable {A A'}

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Pairing sections before specialization
agrees with the tensor of the two specialized sections for every common test. -/
theorem Product.specialize (P : Product A A') (x : T.obj (at₀ s.i.1)) (y : T'.obj (at₀ s.i.1)) :
    P.identification.specialize s (x ⊗ₜ[((adicFirst B).op.op ⋙ D.rings).obj (at₀ s.i.1)] y) =
      P.pair U (A.specialize s x) (A'.specialize s y) := by
  let V := P.identification.charts
  have hV := P.identification.compatible
  obtain ⟨p, hp⟩ := A.charts.comparison_iso V A.compatible hV
  obtain ⟨q, hq⟩ := A'.charts.comparison_iso V A'.compatible hV
  let f := s.arrow V hV
  let g := crystalPair P.iso.hom (U.level 0)
  refine Eq.trans ?_ (sectionTensor_apply A.assoc A'.assoc P.identification.assoc P.iso U _ _).symm
  apply congrArg (read P.identification.assoc U)
  exact (congrArg ((coeff P.identification.crystal).map f.op)
    (P.eval s.i (p.hom.app _) (q.hom.app _) (hp s.i) (hq s.i) x y)).trans
      ((crystalPair_map P.iso.hom f _ _).symm.trans (congrArg₂ (fun a b => g a b)
        (A.specialize_via s V hV _ (hp s.i) x) (A'.specialize_via s V hV _ (hq s.i) y)))

/-- Paper: Complete Example II.3.4.2.2, p. 185. The value of a scalar on the closed
affine is its actual image through the positive PD quotient. -/
theorem TensorUnit.specialize (I : TensorUnit D)
    (x : ((adicFirst B).op.op ⋙ D.rings).obj (at₀ s.i.1)) :
    I.identification.specialize s x =
      (U.P.fiber 0).augmentation ((s.arrow I.identification.charts I.identification.compatible).ring
        (factorialScalar D I.identification.charts s.i x)) := by
  let f := s.arrow I.identification.charts I.identification.compatible
  exact (congrArg (read I.identification.assoc U)
    ((congrArg ((coeff I.identification.crystal).map f.op) (I.eval s.i x)).trans
      (PresheafOfModules.naturality_apply I.iso.hom f.op _).symm)).trans (I.value U _)

/-- The unit section specializes to one on every affine. -/
theorem TensorUnit.specialize_one (I : TensorUnit D) :
    I.identification.specialize s (1 : ((adicFirst B).op.op ⋙ D.rings).obj (at₀ s.i.1)) =
      (1 : U.base.R) := by
  refine (I.specialize s _).trans ?_
  let f := s.arrow I.identification.charts I.identification.compatible
  exact (((U.P.fiber 0).augmentation.toRingHom.comp f.ring).comp
    (factorialScalar D I.identification.charts s.i)).map_one

end Comparison
end Masullo.ADIV.TaylorIdentification
