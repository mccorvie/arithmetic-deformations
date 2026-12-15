module

public import Masullo.PartII.Chapter3.Crystals.SpecialFibre
public import Masullo.PartII.Chapter3.Relative.DirectImage
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Projection
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Evaluation

/-! Complete, Part II, Chapter 3.

ADIV v1, the identified special fibre and lifting criterion. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard
universe u
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Evaluate the adic diagram at the first
positive power, keeping the simplex operators and changes of chart. -/
@[expose] def adicFirst : J ⥤ Tower where
  obj i := (i, 1)
  map t := (t, 𝟙 _)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The rings of the positive adic tower
and the reduction of Theorem 3.2.3 at level one. The projections are
surjective with the prescribed kernels and commute with every substitution. -/
structure AdicCharts where
  rings : Towerᵒᵖᵒᵖ ⥤ CommRingCat.{u}
  project (i : Tower) : i.1.1.completedEnvelope i.1.2.len B.normalization →+* rings.obj (op (op i))
  onto (i) : Function.Surjective (project i)
  kernel (i) : RingHom.ker (project i) =
    (B.prism.I.map (algebraMap B.ring _)) ^ (OrderDual.ofDual i.2).val
  natural {i j} (t : i ⟶ j) : ((rings.map t.op.op).hom).comp (project i) =
    (project j).comp (DiagonalChart.completedMap B.normalization (leOfHom t.1.1) t.1.2)
  fibre (i : J) : rings.obj (op (op ((adicFirst B).obj i))) ≃+* i.1.completedPD i.2.len
  reduce (i) : (fibre i).toRingHom.comp (project ((adicFirst B).obj i)) =
    i.1.completedReduction i.2.len B.normalization

variable {B} (D : AdicCharts B)
local notation "Sys" => ObjectProperty.FullSubcategory (FiniteCartesian D.rings)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The first level as a stratified module,
with every map of presentations retained. -/
@[expose] def firstLevel := ObjectProperty.ι (FiniteCartesian D.rings) ⋙
  PresheafOfModules.pushforward₀OfCommRingCat (adicFirst B).op D.rings

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The finite-precision crystal on a whole
chart at (m,r) is obtained from the m-th adic module by the actual quotient
of the completed envelope. Identifications are natural in all chart and
precision arrows and in morphisms of coefficient systems. -/
def IsAdicRealization (F : Sys ⥤ Bundle) : Prop :=
  let site := fun i : PrecisionIndex B.toBase =>
    (⟨i, ⊤⟩ : PrismaticOpen B.normalization B.toBase)
  let level := fun i : PrecisionIndex B.toBase => ((i.1, i.2.1) : Tower)
  ∃ (q : ∀ i, D.rings.obj (op (op (level i))) →+* (site i).sections),
    (∀ i x, q i (D.project (level i) x) = (Scheme.ΓSpecIso _).inv
      (i.1.1.project i.1.2.len B.normalization i.2.1 i.2.2 x)) ∧
    ∃ e : ∀ (S : Sys) i, (ModuleCat.extendScalars (q i)).obj (S.obj.obj (op (op (level i)))) ≅
      (F.obj S).obj.obj (op (site i)),
      let val := fun (S : Sys) i =>
        (ModuleCat.extendRestrictScalarsAdj (q i)).homEquiv _ _ (e S i).hom
      (∀ (S : Sys) {i j} (t : site j ⟶ site i) x,
        (F.obj S).obj.map t.op (val S i x) =
          val S j (S.obj.map (show level i ⟶ level j from
            (t.indices.1, homOfLE (leOfHom t.indices.2).1)).op.op x)) ∧
      ∀ {S T : Sys} (g : S ⟶ T) i x,
        (F.map g).hom.app (op (site i)) (val S i x) =
          val T i (g.hom.app (op (op (level i))) x)

/-- Characterizing lemma for `IsAdicRealization` (interface, not a paper item).
Unfolds the predicate to its defining data; `.mp` projects and `.mpr` constructs. -/
theorem isAdicRealization_iff (F : Sys ⥤ Bundle) :
    IsAdicRealization D F ↔
    let site := fun i : PrecisionIndex B.toBase =>
      (⟨i, ⊤⟩ : PrismaticOpen B.normalization B.toBase)
    let level := fun i : PrecisionIndex B.toBase => ((i.1, i.2.1) : Tower)
    ∃ (q : ∀ i, D.rings.obj (op (op (level i))) →+* (site i).sections),
      (∀ i x, q i (D.project (level i) x) = (Scheme.ΓSpecIso _).inv
        (i.1.1.project i.1.2.len B.normalization i.2.1 i.2.2 x)) ∧
      ∃ e : ∀ (S : Sys) i, (ModuleCat.extendScalars (q i)).obj (S.obj.obj (op (op (level i)))) ≅
        (F.obj S).obj.obj (op (site i)),
        let val := fun (S : Sys) i =>
          (ModuleCat.extendRestrictScalarsAdj (q i)).homEquiv _ _ (e S i).hom
        (∀ (S : Sys) {i j} (t : site j ⟶ site i) x,
          (F.obj S).obj.map t.op (val S i x) =
            val S j (S.obj.map (show level i ⟶ level j from
              (t.indices.1, homOfLE (leOfHom t.indices.2).1)).op.op x)) ∧
        ∀ {S T : Sys} (g : S ⟶ T) i x,
          (F.map g).hom.app (op (site i)) (val S i x) =
            val T i (g.hom.app (op (op (level i))) x) := by
  rfl

section AdicRealization
open AdicComparison

variable (B) in
/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Positive part of the joint diagram of
completed envelopes and power quotients, with its identified first fibre. -/
def adicCharts (hc : B.prism.IsICrystalline) : AdicCharts B := by
  let R := AdicDiagram.system B.toBase B.normalization
  let p (i : Tower) := AdicDiagram.projection B.toBase B.normalization ((positive B).obj i)
  have hp (i : Tower) : Function.Surjective (p i) :=
    AdicDiagram.projection_surjective B.toBase B.normalization _
  have hk (i : Tower) : RingHom.ker (p i) =
      (B.prism.I.map (algebraMap B.ring _)) ^ (OrderDual.ofDual i.2).val :=
    AdicDiagram.ker_finite B.toBase B.normalization _ _ rfl
  have fibre (i : J) : ∃ e : R.obj (op (op ((positive B).obj ((adicFirst B).obj i)))) ≃+*
      i.1.completedPD i.2.len, e.toRingHom.comp (p ((adicFirst B).obj i)) =
        i.1.completedReduction i.2.len B.normalization := by
    let j := (adicFirst B).obj i
    exact first_fibre B hc i.1 i.2.len (p j) (hp j) ((hk j).trans (pow_one _))
  exact ⟨(positive B).op.op ⋙ R, p, hp, hk,
    fun {_ _} t => AdicDiagram.projection_natural B.toBase B.normalization ((positive B).map t),
    fun i => (fibre i).choose, fun i => (fibre i).choose_spec⟩

local notation "Prec" => PrecisionIndex B.toBase

private theorem precision_factor (i : Prec) :
    ∃ q : D.rings.obj (op (op ((i.1, i.2.1) : Tower))) →+*
        (⟨i, ⊤⟩ : PrismaticOpen B.normalization B.toBase).sections,
      ∀ x, q (D.project ((i.1, i.2.1) : Tower) x) = (Scheme.ΓSpecIso _).inv
        (i.1.1.project i.1.2.len B.normalization i.2.1 i.2.2 x) := by
  exact factor_sections B i (D.project ((i.1, i.2.1) : Tower)) (D.onto _) (D.kernel _)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The finite quotient of the m-th adic
chart, with values in sections of its whole affine scheme. -/
def AdicCharts.toSections (i : Prec) :
    D.rings.obj (op (op ((i.1, i.2.1) : Tower))) →+*
      (⟨i, ⊤⟩ : PrismaticOpen B.normalization B.toBase).sections :=
  (precision_factor D i).choose

/-- Evaluation on a representative of an adic class. -/
theorem AdicCharts.toSections_project (i : Prec) (x) :
    D.toSections i (D.project ((i.1, i.2.1) : Tower) x) = (Scheme.ΓSpecIso _).inv
      (i.1.1.project i.1.2.len B.normalization i.2.1 i.2.2 x) :=
  (precision_factor D i).choose_spec x

/-- Naturality of the quotient on all arrows between whole charts. -/
theorem AdicCharts.toSections_natural {i j : Prec}
    (t : (⟨j, ⊤⟩ : PrismaticOpen B.normalization B.toBase) ⟶ ⟨i, ⊤⟩)
    (x : D.rings.obj (op (op ((i.1, i.2.1) : Tower)))) :
    (PrismaticOpen.crystalRings B.toBase B.normalization).map t.op (D.toSections i x) =
      D.toSections j (D.rings.map (show ((i.1, i.2.1) : Tower) ⟶ ((j.1, j.2.1) : Tower) from
        (t.indices.1, homOfLE (leOfHom t.indices.2).1)).op.op x) := by
  obtain ⟨y,rfl⟩ := D.onto _ x
  let p : ((i.1, i.2.1) : Tower) ⟶ ((j.1, j.2.1) : Tower) := (t.indices.1, homOfLE (leOfHom t.indices.2).1)
  rw [D.toSections_project]
  refine (sections_natural B (i := i) (j := j) t (proj B i y)).trans ?_
  exact (congrArg (Scheme.ΓSpecIso _).inv (proj_natural B t.indices y)).trans
    ((D.toSections_project j _).symm.trans
      (congrArg (D.toSections j) (RingHom.congr_fun (D.natural p) y).symm))

local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization

private def sectionProjection :
    (powerIndex B).op.op ⋙ D.rings ⟶ (whole B).op ⋙ (O) where
  app i := CommRingCat.ofHom (D.toSections i.unop.unop)
  naturality i j t := CommRingCat.hom_ext (RingHom.ext fun x =>
    (D.toSections_natural (i := i.unop.unop) (j := j.unop.unop) ((whole B).map t.unop) x).symm)

private theorem realize_sections
    (h : (changeSystem (powerIndex B).op.op (sectionProjection D)).IsEquivalence) :
    ∃ e : Sys ≌ Bundle, IsAdicRealization D e.functor := by
  obtain ⟨e,d,hd,hg⟩ := AdicComparison.evaluation (powerIndex B).op.op (sectionProjection D)
    (restrictCrystal B) (restrictCrystal_equiv B) h
  refine ⟨e,(isAdicRealization_iff D e.functor).mpr ?_⟩
  intro site level
  refine ⟨D.toSections, D.toSections_project, fun M i => d M (op (op i)), ?_⟩
  intro val
  exact ⟨fun M {i j} t x => hd M (i := op (op i)) (j := op (op j)) t.indices.op.op x,
    fun {_ _} g i x => hg g (op (op i)) x⟩

variable (B) in
private theorem section_equiv (hc : B.prism.IsICrystalline) :
    (changeSystem (powerIndex B).op.op (sectionProjection (adicCharts B hc))).IsEquivalence := by
  exact sections_equiv B hc (sectionProjection (adicCharts B hc))
    (adicCharts B hc).toSections_project

end AdicRealization

variable (B) in
/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Effectivity gives the adic diagram and
the equivalence with crystals realizing the specified finite chart evaluations. -/
theorem adicRealization_exists (_hc : B.prism.IsICrystalline) :
    ∃ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle),
      IsAdicRealization D e.functor := by
  obtain ⟨e,he⟩ := realize_sections (adicCharts B _hc) (section_equiv B _hc)
  exact ⟨adicCharts B _hc,e,he⟩

local notation "Sp" => specialFibreSituation B

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The structural morphism of the crystalline
situation is smooth over the affine zero PD base. -/
theorem specialFibre_smooth (B : CrystalSpace.{u}) : Smooth (specialFibreSituation B).f := by
  have := B.smooth
  show Smooth (B.toBase ≫ Spec.map (CommRingCat.ofHom (RingHom.id _)))
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  exact this

attribute [local instance] specialFibre_smooth

variable (B) in
/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Evaluation of the PD diagonal on its
factorial quotient as an object of the crystalline site. It preserves the
base and sends the universal lists to lifts of the named coordinates. -/
def FactorialCharts :=
  Σ chart : Towerᵒᵖ ⥤ GlobalCris.Object (specialFibreSituation B),
    ∀ i : Tower, RelativeDiagonal.factorialPDBase i.1.1 i.1.2 (OrderDual.ofDual i.2) ≃+*
      (chart.obj (op i)).D.B

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The crystalline chart at each factorial order. -/
def FactorialCharts.chart (V : FactorialCharts B) : Towerᵒᵖ ⥤ GlobalCris.Object (specialFibreSituation B) :=
  V.1

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Identify the chart ring with the factorial quotient. -/
def FactorialCharts.identify (V : FactorialCharts B) (i : Tower) :
    RelativeDiagonal.factorialPDBase i.1.1 i.1.2 (OrderDual.ofDual i.2) ≃+* (V.chart.obj (op i)).D.B :=
  V.2 i

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The evaluations preserve divided powers, base
scalars and the named coordinates. Truncation and substitution use the actual
maps of the completed PD presentations. -/
def FactorialCharts.Compatible (V : FactorialCharts B) : Prop :=
  (∀ i : Tower, (RelativeDiagonal.factorialPDBase i.1.1 i.1.2 (OrderDual.ofDual i.2)).dividedPowers.IsDPMorphism
    (V.chart.obj (op i)).D.B.dividedPowers (V.identify i).toRingHom) ∧
  (∀ i : Tower, (V.chart.obj (op i)).chart.V.1 = ⊤) ∧
  ∃ hU : ∀ i : Tower, (V.chart.obj (op i)).chart.U.1 = i.1.1.U,
    (∀ (i : Tower) (z : B.ring ⧸ B.prism.I),
      let T := V.chart.obj (op i)
      let D₀ := i.1.1.pdEnvelope i.1.2.len
      V.identify i (Ideal.Quotient.mk _ (D₀.structureMap.toRingHom z)) =
        algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)) ∧
    (∀ (i : Tower) (z : Fin (i.1.2.len+1) × i.1.1.V),
      (V.chart.obj (op i)).D.augmentation (V.identify i (Ideal.Quotient.mk _
        ((i.1.1.pdEnvelope i.1.2.len).algebraMap.toRingHom (MvPolynomial.X z)))) =
          B.scheme.presheaf.map (eqToHom (hU i)).op z.2.val) ∧
    ∀ {i j : Tower} (t : i ⟶ j),
      (V.chart.map t.op).ring.comp ((V.identify i).toRingHom.comp
        (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2))) =
        ((V.identify j).toRingHom.comp (RelativeDiagonal.pdProjection j.1.1 j.1.2 (OrderDual.ofDual j.2))).comp
          (DiagonalChart.completedPDMap (leOfHom t.1.1) t.1.2)

/-- Characterizing lemma for `FactorialCharts.Compatible` (interface, not a paper item).
Unfolds the predicate to its defining conditions; `.mp` projects and `.mpr` constructs. -/
theorem FactorialCharts.compatible_iff (V : FactorialCharts B) :
    V.Compatible ↔
    (∀ i : Tower, (RelativeDiagonal.factorialPDBase i.1.1 i.1.2 (OrderDual.ofDual i.2)).dividedPowers.IsDPMorphism
      (V.chart.obj (op i)).D.B.dividedPowers (V.identify i).toRingHom) ∧
    (∀ i : Tower, (V.chart.obj (op i)).chart.V.1 = ⊤) ∧
    ∃ hU : ∀ i : Tower, (V.chart.obj (op i)).chart.U.1 = i.1.1.U,
      (∀ (i : Tower) (z : B.ring ⧸ B.prism.I),
        let T := V.chart.obj (op i)
        let D₀ := i.1.1.pdEnvelope i.1.2.len
        V.identify i (Ideal.Quotient.mk _ (D₀.structureMap.toRingHom z)) =
          algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)) ∧
      (∀ (i : Tower) (z : Fin (i.1.2.len+1) × i.1.1.V),
        (V.chart.obj (op i)).D.augmentation (V.identify i (Ideal.Quotient.mk _
          ((i.1.1.pdEnvelope i.1.2.len).algebraMap.toRingHom (MvPolynomial.X z)))) =
            B.scheme.presheaf.map (eqToHom (hU i)).op z.2.val) ∧
      ∀ {i j : Tower} (t : i ⟶ j),
        (V.chart.map t.op).ring.comp ((V.identify i).toRingHom.comp
          (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2))) =
          ((V.identify j).toRingHom.comp (RelativeDiagonal.pdProjection j.1.1 j.1.2 (OrderDual.ofDual j.2))).comp
            (DiagonalChart.completedPDMap (leOfHom t.1.1) t.1.2) := by
  rfl

section FactorialChartsHelpers

/-- The divided power map of envelopes chosen in `DiagonalChart.completedPDMap`. -/
private def fcK {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) : (C.pdEnvelope a.len).object →+* (D.pdEnvelope b.len).object :=
  (DiagonalChart.pdMap_exists g θ).exists.choose

private theorem fcK_dp {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) : (C.pdEnvelope a.len).object.dividedPowers.IsDPMorphism
      (D.pdEnvelope b.len).object.dividedPowers (fcK g θ) :=
  (DiagonalChart.pdMap_exists g θ).exists.choose_spec.1

/-- The quotient map from the ordinary envelope to its positive factorial quotient. -/
private def fcMk (C : DiagonalChart B.toBase) (a : SimplexCategory) (m : ℕ+) :
    (C.pdEnvelope a.len).object →+* RelativeDiagonal.factorialPDBase C a m :=
  Ideal.Quotient.mk (truncationIdeal (C.pdEnvelope a.len).object
    ⟨m.val.factorial, Nat.factorial_pos _⟩ m)

private theorem fcMk_surjective (C : DiagonalChart B.toBase) (a : SimplexCategory) (m : ℕ+) :
    Function.Surjective (fcMk C a m) :=
  Ideal.Quotient.mk_surjective

private theorem fcMk_dp (C : DiagonalChart B.toBase) (a : SimplexCategory) (m : ℕ+) :
    (C.pdEnvelope a.len).object.dividedPowers.IsDPMorphism
      (RelativeDiagonal.factorialPDBase C a m).dividedPowers (fcMk C a m) :=
  RelativeDiagonal.factorialPDBase_powers C a m

private theorem fcTrunc_le {C D : DiagonalChart B.toBase} {a b : SimplexCategory}
    (g : C.Refines D) (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) :
    truncationIdeal (C.pdEnvelope a.len).object ⟨m.val.factorial, Nat.factorial_pos _⟩ m ≤
      (truncationIdeal (D.pdEnvelope b.len).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n).comap
        (fcK g θ) :=
  (pd_le (fcK_dp g θ) m.val).trans
    (Ideal.comap_mono ((pdSystem (D.pdEnvelope b.len).object.dividedPowers).anti
      (show n.val ≤ m.val from h)))

/-- The induced map of positive factorial quotients. -/
private def fcR {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) :
    RelativeDiagonal.factorialPDBase C a m →+* RelativeDiagonal.factorialPDBase D b n :=
  Ideal.quotientMap _ (fcK g θ) (fcTrunc_le g θ h)

private theorem fcR_mk {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) (x : (C.pdEnvelope a.len).object) :
    fcR g θ h (fcMk C a m x) = fcMk D b n (fcK g θ x) :=
  Ideal.quotientMap_mk

private theorem fcIdeal (C : DiagonalChart B.toBase) (a : SimplexCategory) (m : ℕ+) :
    (RelativeDiagonal.factorialPDBase C a m).ideal = (C.pdEnvelope a.len).object.ideal.map
      (Ideal.Quotient.mk (truncationIdeal (C.pdEnvelope a.len).object
        ⟨m.val.factorial, Nat.factorial_pos _⟩ m)) := rfl

private theorem fcR_dp {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) :
    (RelativeDiagonal.factorialPDBase C a m).dividedPowers.IsDPMorphism
      (RelativeDiagonal.factorialPDBase D b n).dividedPowers (fcR g θ h) := by
  have hc : (fcR g θ h).comp (fcMk C a m) = (fcMk D b n).comp (fcK g θ) :=
    Ideal.quotientMap_comp_mk _
  have h2 := (fcMk_dp D b n).comp _ (fcK_dp g θ)
  rw [← hc] at h2
  exact DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ (fcIdeal C a m)
    (fcMk_dp C a m) h2

private theorem fcK_X {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) (i : Fin (a.len+1) × C.V) :
    fcK g θ ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X i)) =
      (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1,
        ⟨(B.scheme.presheaf.map (homOfLE g.subset).op) i.2.val, g.members _ i.2.property⟩)) := by
  have h := RingHom.congr_fun (DiagonalChart.pdMap_exists g θ).exists.choose_spec.2 (MvPolynomial.X i)
  exact h.trans (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_X _ _))

private theorem fcK_C {C D : DiagonalChart B.toBase} {a b : SimplexCategory} (g : C.Refines D)
    (θ : a ⟶ b) (z : B.ring ⧸ B.prism.I) :
    fcK g θ ((C.pdEnvelope a.len).structureMap.toRingHom z) =
      (D.pdEnvelope b.len).structureMap.toRingHom z := by
  have h := RingHom.congr_fun (DiagonalChart.pdMap_exists g θ).exists.choose_spec.2
    (MvPolynomial.C z)
  rw [← (C.pdEnvelope a.len).algebraMap_comp, ← (D.pdEnvelope b.len).algebraMap_comp]
  exact h.trans (congrArg (D.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_C _ _))

private theorem fcK_id (C : DiagonalChart B.toBase) (a : SimplexCategory) (g : C.Refines C) :
    fcK g (𝟙 a) = RingHom.id _ := by
  refine (DiagonalChart.pdMap_exists g (𝟙 a)).unique
    (DiagonalChart.pdMap_exists g (𝟙 a)).exists.choose_spec
    ⟨(DividedPowers.DPMorphism.id _).isDPMorphism, ?_⟩
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact (congrArg (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.rename_C _ _)).symm
  · refine Eq.trans ?_
      (congrArg (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.rename_X _ _)).symm
    refine congrArg (fun j => (C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X j)) ?_
    refine Prod.ext rfl (Subtype.ext ?_)
    change i.2.val = (B.scheme.presheaf.map (homOfLE g.subset).op) i.2.val
    rw [show homOfLE g.subset = 𝟙 _ from rfl, op_id, B.scheme.presheaf.map_id]
    rfl

private theorem fcK_comp {C₁ C₂ C₃ : DiagonalChart B.toBase} {a₁ a₂ a₃ : SimplexCategory}
    (g₁ : C₁.Refines C₂) (g₂ : C₂.Refines C₃) (g₃ : C₁.Refines C₃)
    (θ₁ : a₁ ⟶ a₂) (θ₂ : a₂ ⟶ a₃) :
    fcK g₃ (θ₁ ≫ θ₂) = (fcK g₂ θ₂).comp (fcK g₁ θ₁) := by
  refine (DiagonalChart.pdMap_exists g₃ (θ₁ ≫ θ₂)).unique
    (DiagonalChart.pdMap_exists g₃ (θ₁ ≫ θ₂)).exists.choose_spec
    ⟨(fcK_dp g₂ θ₂).comp _ (fcK_dp g₁ θ₁), ?_⟩
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · have h1 := RingHom.congr_fun (C₁.pdEnvelope a₁.len).algebraMap_comp r
    have h3 := RingHom.congr_fun (C₃.pdEnvelope a₃.len).algebraMap_comp r
    refine Eq.trans ?_
      (congrArg (C₃.pdEnvelope a₃.len).algebraMap.toRingHom (MvPolynomial.rename_C _ _)).symm
    change fcK g₂ θ₂ (fcK g₁ θ₁ (((C₁.pdEnvelope a₁.len).algebraMap.toRingHom.comp
      MvPolynomial.C) r)) = ((C₃.pdEnvelope a₃.len).algebraMap.toRingHom.comp MvPolynomial.C) r
    rw [h1, h3]
    exact (congrArg (fcK g₂ θ₂) (fcK_C g₁ θ₁ r)).trans (fcK_C g₂ θ₂ r)
  · refine Eq.trans ?_
      (congrArg (C₃.pdEnvelope a₃.len).algebraMap.toRingHom (MvPolynomial.rename_X _ _)).symm
    change fcK g₂ θ₂ (fcK g₁ θ₁ ((C₁.pdEnvelope a₁.len).algebraMap.toRingHom
      (MvPolynomial.X i))) = _
    rw [fcK_X, fcK_X]
    refine congrArg (fun j => (C₃.pdEnvelope a₃.len).algebraMap.toRingHom (MvPolynomial.X j)) ?_
    refine Prod.ext rfl (Subtype.ext ?_)
    change (B.scheme.presheaf.map (homOfLE g₂.subset).op)
        ((B.scheme.presheaf.map (homOfLE g₁.subset).op) i.2.val) =
      (B.scheme.presheaf.map (homOfLE g₃.subset).op) i.2.val
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl

private theorem fcA_ideal (C : DiagonalChart B.toBase) : (specialFibreChart B C).A.ideal = ⊥ := by
  have h := DividedPowerScheme.specDividedPowerIdeal_affine (botDPRing (B.ring ⧸ B.prism.I))
    ⟨⊤, isAffineOpen_top _⟩
  rw [show (botDPRing (B.ring ⧸ B.prism.I)).ideal = ⊥ from rfl, Ideal.map_bot] at h
  exact h.symm

private theorem fcAppLE (C : DiagonalChart B.toBase) (w : (specialFibreChart B C).A) :
    algebraMap (specialFibreChart B C).A (specialFibreChart B C).base.R w =
      openScalars B.toBase C.U ((Scheme.ΓSpecIso _).hom.hom w) := by
  let φ := CommRingCat.ofHom (RingHom.id (B.ring ⧸ B.prism.I))
  have hw : (Spec.map φ).appTop.hom w =
      (Scheme.ΓSpecIso _).inv.hom ((Scheme.ΓSpecIso _).hom.hom w) := by
    have hn := Scheme.ΓSpecIso_naturality φ
    have h2 : (Spec.map φ).appTop = (Scheme.ΓSpecIso _).hom ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
      rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
    rw [h2]
    rfl
  have hc := Scheme.Hom.comp_appLE B.toBase (Spec.map φ) ⊤ C.U le_top
  refine (congrArg (fun m => CommRingCat.Hom.hom m w) hc).trans ?_
  change (B.toBase.appLE ⊤ C.U le_top).hom ((Spec.map φ).appTop.hom w) = _
  rw [hw]
  rfl

/-- Base scalars of the factorial quotient over the whole affine base. -/
private def fcScalar (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    (specialFibreChart B C).A →+* RelativeDiagonal.factorialPDBase C a n :=
  (fcMk C a n).comp ((C.pdEnvelope a.len).structureMap.toRingHom.comp
    (Scheme.ΓSpecIso _).hom.hom)

/-- The augmentation of the factorial quotient to the sections of the chart. -/
private def fcAug (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    RelativeDiagonal.factorialPDBase C a n →+* Γ(B.scheme, C.U) :=
  (RelativeDiagonal.pdAugmentation_exists C a n).exists.choose

private theorem fcAug_ker (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    RingHom.ker (fcAug C a n) = (RelativeDiagonal.factorialPDBase C a n).ideal :=
  (RelativeDiagonal.pdAugmentation_exists C a n).exists.choose_spec.1

private theorem fcAug_X (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+)
    (p : MvPolynomial (Fin (a.len+1) × C.V) (B.ring ⧸ B.prism.I)) :
    fcAug C a n (fcMk C a n ((C.pdEnvelope a.len).algebraMap.toRingHom p)) =
      MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun v => v.2.val) p :=
  RingHom.congr_fun (RelativeDiagonal.pdAugmentation_exists C a n).exists.choose_spec.2 p

private theorem fcAug_struct (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+)
    (z : B.ring ⧸ B.prism.I) :
    fcAug C a n (fcMk C a n ((C.pdEnvelope a.len).structureMap.toRingHom z)) =
      openScalars B.toBase C.U z := by
  rw [← (C.pdEnvelope a.len).algebraMap_comp]
  exact (fcAug_X C a n _).trans (MvPolynomial.eval₂Hom_C _ _ _)

private theorem fcAug_var (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+)
    (i : Fin (a.len+1) × C.V) :
    fcAug C a n (fcMk C a n ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X i))) =
      i.2.val :=
  (fcAug_X C a n _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem fcAug_surj (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    Function.Surjective (fcAug C a n) := by
  intro x
  obtain ⟨p, hp⟩ := C.generates x
  refine ⟨fcMk C a n ((C.pdEnvelope a.len).algebraMap.toRingHom
    (MvPolynomial.rename (fun v : C.V => ((0 : Fin (a.len + 1)), v)) p)), ?_⟩
  exact (fcAug_X C a n _).trans ((MvPolynomial.eval₂Hom_rename _ _ _ _).trans hp)

private theorem fcAug_scalar (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+)
    (w : (specialFibreChart B C).A) :
    fcAug C a n (fcScalar C a n w) =
      algebraMap (specialFibreChart B C).A (specialFibreChart B C).base.R w := by
  rw [fcAppLE]
  have h := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp ((Scheme.ΓSpecIso _).hom.hom w)
  change fcAug C a n (fcMk C a n ((C.pdEnvelope a.len).structureMap.toRingHom
    ((Scheme.ΓSpecIso _).hom.hom w))) = _
  rw [← h]
  exact (fcAug_X C a n _).trans (MvPolynomial.eval₂Hom_C _ _ _)

private theorem fcScalar_dp (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    (specialFibreChart B C).A.dividedPowers.IsDPMorphism
      (RelativeDiagonal.factorialPDBase C a n).dividedPowers (fcScalar C a n) := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨by rw [fcA_ideal, Ideal.map_bot]; exact bot_le, fun k hk x hx => ?_⟩
  rw [fcA_ideal, Ideal.mem_bot] at hx
  subst hx
  rw [map_zero, DividedPowers.dpow_eval_zero _ hk, DividedPowers.dpow_eval_zero _ hk, map_zero]

private theorem fcCompatible (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    (specialFibreChart B C).A.IsCompatible (RelativeDiagonal.factorialPDBase C a n)
      (fcScalar C a n) := by
  have hf := fcScalar_dp C a n
  have h : (RelativeDiagonal.factorialPDBase C a n).ideal +
      (specialFibreChart B C).A.ideal.map (fcScalar C a n) =
      (RelativeDiagonal.factorialPDBase C a n).ideal :=
    Ideal.add_eq_sup.trans (sup_eq_left.mpr hf.ideal_comp)
  show ∃ δ : DividedPowers ((RelativeDiagonal.factorialPDBase C a n).ideal +
      (specialFibreChart B C).A.ideal.map (fcScalar C a n)), _
  rw [h]
  exact ⟨_, hf, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

open scoped Pointwise in
private theorem fcBounded (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    (((⟨n.val.factorial, Nat.factorial_pos _⟩ : ℕ+) : ℕ) : RelativeDiagonal.factorialPDBase C a n) •
      (RelativeDiagonal.factorialPDBase C a n).dividedPowers.pdFiltration n = ⊥ := by
  rw [← (fcMk_dp C a n).map_pdFiltration_eq (fcIdeal C a n).symm n,
    ← map_natCast (fcMk C a n), ← Ideal.map_pointwise_smul]
  exact Ideal.map_quotient_self _

/-- The crystalline object given by a positive factorial quotient of an affine diagonal. -/
private def fcObj (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) :
    GlobalCris.Object (specialFibreSituation B) :=
  letI : Algebra (specialFibreChart B C).A (RelativeDiagonal.factorialPDBase C a n) :=
    (fcScalar C a n).toAlgebra
  { chart := specialFibreChart B C
    D := { B := RelativeDiagonal.factorialPDBase C a n
           compatible := fcCompatible C a n
           augmentation := { toRingHom := fcAug C a n, commutes' := fcAug_scalar C a n }
           surjective := fcAug_surj C a n
           ker_eq := fcAug_ker C a n
           bounded := ⟨⟨n.val.factorial, Nat.factorial_pos _⟩, n, fcBounded C a n⟩ } }

private theorem fcEnv_ext {A : DividedPowerRing.{u}} {P : Type u} [CommRing P] {f : A →+* P}
    {L : Ideal P} {hL : A.ideal.map f ≤ L} (E : DividedPowerEnvelope A f L hL)
    {R : Type*} [CommRing R] (u v : E.object →+* R)
    (hu : E.object.ideal ≤ RingHom.ker u) (hv : E.object.ideal ≤ RingHom.ker v)
    (h : u.comp E.algebraMap.toRingHom = v.comp E.algebraMap.toRingHom) : u = v := by
  obtain ⟨_, p, hp, _, _, hker, _⟩ := dividedPowerEnvelope_factorization A f L hL E
  refine RingHom.ext fun d => ?_
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (p d)
  have hd0 : p (d - E.algebraMap.toRingHom q) = 0 := by
    rw [map_sub, ← RingHom.comp_apply p, hp, hq, sub_self]
  have hd : d - E.algebraMap.toRingHom q ∈ RingHom.ker p := RingHom.mem_ker.mpr hd0
  rw [hker] at hd
  have e : d = E.algebraMap.toRingHom q + (d - E.algebraMap.toRingHom q) := by ring
  rw [e, map_add, map_add, RingHom.mem_ker.mp (hu hd), RingHom.mem_ker.mp (hv hd),
    ← RingHom.comp_apply u, ← RingHom.comp_apply v, h]

private theorem fcR_id (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+)
    (g : C.Refines C) (h : n ≤ n) : fcR g (𝟙 a) h = RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := fcMk_surjective C a n x
  rw [fcR_mk, fcK_id]
  rfl

private theorem fcR_comp {C₁ C₂ C₃ : DiagonalChart B.toBase} {a₁ a₂ a₃ : SimplexCategory}
    (g₁ : C₁.Refines C₂) (g₂ : C₂.Refines C₃) (g₃ : C₁.Refines C₃)
    (θ₁ : a₁ ⟶ a₂) (θ₂ : a₂ ⟶ a₃) {n₁ n₂ n₃ : ℕ+} (h₁ : n₂ ≤ n₁) (h₂ : n₃ ≤ n₂) (h₃ : n₃ ≤ n₁) :
    fcR g₃ (θ₁ ≫ θ₂) h₃ = (fcR g₂ θ₂ h₂).comp (fcR g₁ θ₁ h₁) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := fcMk_surjective C₁ a₁ n₁ x
  rw [RingHom.comp_apply, fcR_mk, fcR_mk, fcR_mk, fcK_comp g₁ g₂ g₃]
  rfl

private theorem fcR_scalar {C D : DiagonalChart B.toBase} {a b : SimplexCategory}
    (g : C.Refines D) (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) (w : (specialFibreChart B C).A) :
    fcR g θ h (fcScalar C a m w) = fcScalar D b n w := by
  change fcR g θ h (fcMk C a m _) = _
  rw [fcR_mk]
  exact congrArg (fcMk D b n) (fcK_C g θ _)

private theorem fcR_aug {C D : DiagonalChart B.toBase} {a b : SimplexCategory}
    (g : C.Refines D) (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m)
    (x : RelativeDiagonal.factorialPDBase C a m) :
    fcAug D b n (fcR g θ h x) =
      B.scheme.presheaf.map (homOfLE g.subset).op (fcAug C a m x) := by
  obtain ⟨y, rfl⟩ := fcMk_surjective C a m x
  rw [fcR_mk]
  let res : Γ(B.scheme, C.U) →+* Γ(B.scheme, D.U) := (B.scheme.presheaf.map (homOfLE g.subset).op).hom
  have key := fcEnv_ext (C.pdEnvelope a.len)
    (((fcAug D b n).comp (fcMk D b n)).comp (fcK g θ))
    (res.comp ((fcAug C a m).comp (fcMk C a m))) ?_ ?_ ?_
  · exact RingHom.congr_fun key y
  · intro z hz
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, ← RingHom.mem_ker, fcAug_ker]
    exact (fcMk_dp D b n).ideal_comp (Ideal.mem_map_of_mem _
      ((fcK_dp g θ).ideal_comp (Ideal.mem_map_of_mem _ hz)))
  · intro z hz
    have h0 : fcAug C a m (fcMk C a m z) = 0 := RingHom.mem_ker.mp
      ((fcAug_ker C a m).symm ▸ (fcMk_dp C a m).ideal_comp (Ideal.mem_map_of_mem _ hz))
    rw [RingHom.mem_ker]
    change res (fcAug C a m (fcMk C a m z)) = 0
    rw [h0, map_zero]
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp r
      change fcAug D b n (fcMk D b n (fcK g θ (((C.pdEnvelope a.len).algebraMap.toRingHom.comp
        MvPolynomial.C) r))) = res (fcAug C a m (fcMk C a m
          (((C.pdEnvelope a.len).algebraMap.toRingHom.comp MvPolynomial.C) r)))
      rw [h1]
      refine ((congrArg (fun z => fcAug D b n (fcMk D b n z)) (fcK_C g θ r)).trans
        (fcAug_struct D b n r)).trans ?_
      refine Eq.trans ?_ (congrArg res (fcAug_struct C a m r)).symm
      change ((Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
        B.scheme.presheaf.map (homOfLE (le_top : D.U ≤ ⊤)).op).hom r =
        ((((Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
        B.scheme.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op)) ≫
          B.scheme.presheaf.map (homOfLE g.subset).op).hom r
      simp only [Category.assoc, ← Functor.map_comp]
      rfl
    · change fcAug D b n (fcMk D b n (fcK g θ ((C.pdEnvelope a.len).algebraMap.toRingHom
        (MvPolynomial.X i)))) = res (fcAug C a m (fcMk C a m
          ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X i))))
      rw [fcK_X]
      exact (fcAug_var D b n _).trans (congrArg res (fcAug_var C a m i)).symm

/-- Transition morphism of factorial quotient objects along a map of the tower. -/
private def fcHom {i j : Tower} (t : i ⟶ j) :
    fcObj j.1.1 j.1.2 (OrderDual.ofDual j.2) ⟶ fcObj i.1.1 i.1.2 (OrderDual.ofDual i.2) :=
  ⟨le_rfl, DiagonalChart.Refines.subset (leOfHom t.1.1),
    fcR (leOfHom t.1.1) t.1.2 (OrderDual.ofDual_le_ofDual.mpr (leOfHom t.2 : i.2 ≤ j.2)),
    fcR_dp _ _ _, fun w => by
      change _ = fcScalar _ _ _ (((specialFibreSituation B).S.scheme.presheaf.map
        (𝟙 (op (⊤ : (specialFibreSituation B).S.scheme.Opens)))) w)
      rw [CategoryTheory.Functor.map_id]
      exact fcR_scalar _ _ _ w,
    fun b => fcR_aug _ _ _ b⟩

variable (B) in
/-- The factorial quotient thickenings as a diagram in the crystalline site. -/
private def fcFunctor : Towerᵒᵖ ⥤ GlobalCris.Object (specialFibreSituation B) where
  obj i := fcObj i.unop.1.1 i.unop.1.2 (OrderDual.ofDual i.unop.2)
  map t := fcHom t.unop
  map_id i := GlobalCris.Hom.ext
    (fcR_id i.unop.1.1 i.unop.1.2 (OrderDual.ofDual i.unop.2) _ le_rfl)
  map_comp {i j k} s t := GlobalCris.Hom.ext
    (fcR_comp (leOfHom t.unop.1.1) (leOfHom s.unop.1.1) _ t.unop.1.2 s.unop.1.2
      (OrderDual.ofDual_le_ofDual.mpr (leOfHom t.unop.2 : k.unop.2 ≤ j.unop.2))
      (OrderDual.ofDual_le_ofDual.mpr (leOfHom s.unop.2 : j.unop.2 ≤ i.unop.2))
      (OrderDual.ofDual_le_ofDual.mpr (leOfHom (t.unop ≫ s.unop).2 : k.unop.2 ≤ i.unop.2)))

private theorem fcOpenScalars_id (z : B.ring ⧸ B.prism.I) :
    (Scheme.ΓSpecIso (CommRingCat.of (B.ring ⧸ B.prism.I))).hom.hom
      (openScalars (𝟙 (Spec (CommRingCat.of (B.ring ⧸ B.prism.I)))) ⊤ z) = z := by
  change ((Scheme.ΓSpecIso (CommRingCat.of (B.ring ⧸ B.prism.I))).inv ≫ 𝟙 _ ≫ 𝟙 _ ≫
    (Scheme.ΓSpecIso (CommRingCat.of (B.ring ⧸ B.prism.I))).hom).hom z = z
  rw [Category.id_comp, Category.id_comp, Iso.inv_hom_id]
  rfl

private theorem fcR_proj {C D : DiagonalChart B.toBase} {a b : SimplexCategory}
    (g : C.Refines D) (θ : a ⟶ b) {m n : ℕ+} (h : n ≤ m) (x : C.completedPD a.len) :
    fcR g θ h (RelativeDiagonal.pdProjection C a m x) =
      RelativeDiagonal.pdProjection D b n (DiagonalChart.completedPDMap g θ x) := by
  rw [RelativeDiagonal.pdProjection_def, RelativeDiagonal.pdProjection_def]
  let F := pdSystem (C.pdEnvelope a.len).object.dividedPowers
  let x' : F.limit := x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x'.val m.val)
  have hn : x'.val n.val = Ideal.Quotient.mk (F.level n.val) y := by
    rw [← F.compat x' (show n.val ≤ m.val from h), ← hy, Ideal.Quotient.factor_mk]
  change fcR g θ h (x'.val m.val) = Ideal.quotientMap _ (fcK g θ) (pd_le (fcK_dp g θ) n.val)
    (x'.val n.val)
  rw [hn, ← hy]
  exact (fcR_mk g θ h y).trans Ideal.quotientMap_mk.symm

variable (B) in
/-- The factorial charts with their identity identifications. -/
private def fcCharts : FactorialCharts B :=
  ⟨fcFunctor B, fun _ => RingEquiv.refl _⟩

end FactorialChartsHelpers

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The factorial quotient thickenings give a
compatible family on all presentations and in every order. -/
theorem factorialCharts_exists (B : CrystalSpace.{u}) : ∃ V : FactorialCharts B, V.Compatible := by
  refine ⟨fcCharts B, ?_⟩
  rw [FactorialCharts.compatible_iff]
  refine ⟨fun i => (DividedPowers.DPMorphism.id _).isDPMorphism, fun i => rfl,
    ⟨fun i => rfl, fun i z => ?_, fun i z => ?_, fun {i j} t => ?_⟩⟩
  · change fcMk i.1.1 i.1.2 (OrderDual.ofDual i.2)
        ((i.1.1.pdEnvelope i.1.2.len).structureMap.toRingHom z) =
      fcMk i.1.1 i.1.2 (OrderDual.ofDual i.2) ((i.1.1.pdEnvelope i.1.2.len).structureMap.toRingHom
        ((Scheme.ΓSpecIso _).hom.hom
          (openScalars (𝟙 (Spec (CommRingCat.of (B.ring ⧸ B.prism.I)))) ⊤ z)))
    rw [fcOpenScalars_id]
  · change fcAug i.1.1 i.1.2 (OrderDual.ofDual i.2) (fcMk i.1.1 i.1.2 (OrderDual.ofDual i.2)
        ((i.1.1.pdEnvelope i.1.2.len).algebraMap.toRingHom (MvPolynomial.X z))) =
      B.scheme.presheaf.map (𝟙 _) z.2.val
    rw [fcAug_var, CategoryTheory.Functor.map_id]
    rfl
  · refine RingHom.ext fun x => ?_
    exact fcR_proj (leOfHom t.1.1) t.1.2
      (OrderDual.ofDual_le_ofDual.mpr (leOfHom t.2 : i.2 ≤ j.2)) x

local notation "firstRings" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings ⋙ forget₂ _ RingCat)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The first-level stratification is Taylor
transport for the given connection when its reductions at every factorial
order evaluate the associated GB crystal, naturally in all simplex, chart
and truncation maps. The scalar map explicitly passes through the completed
PD fibre of Theorem 3.2.3. -/
def IsTaylorFibre (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModules.{u} firstRings) : Prop :=
  FiniteCartesian ((adicFirst B).op.op ⋙ D.rings) T ∧
  ∃ (E : GlobalCris.Crystal Sp) (_assoc : GlobalCris.Association E M conn) (V : FactorialCharts B), V.Compatible ∧
    let q := fun i : Tower => (V.identify i).toRingHom.comp
      ((RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)).comp (D.fibre i.1).toRingHom)
    let L := (GlobalCris.coefficients Sp).obj E
    ∃ e : ∀ i : Tower, (ModuleCat.extendScalars (S := (V.chart.obj (op i)).D.B) (R := D.rings.obj (op (op ((adicFirst B).obj i.1)))) (q i)).obj (T.obj (op (op i.1))) ≅ L.obj (op (V.chart.obj (op i))),
      ∀ {i j : Tower} (t : i ⟶ j) x,
        let val := fun (k : Tower) => (ModuleCat.extendRestrictScalarsAdj (q k)).homEquiv _ _ (e k).hom
        L.map (V.chart.map t.op).op (val i x) = val j (T.map t.1.op.op x)

/-- Characterizing lemma for `IsTaylorFibre` (interface, not a paper item).
Unfolds the predicate to its defining data; `.mp` projects and `.mpr` constructs. -/
theorem isTaylorFibre_iff (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModules.{u} firstRings) :
    IsTaylorFibre D M conn T ↔
    FiniteCartesian ((adicFirst B).op.op ⋙ D.rings) T ∧
    ∃ (E : GlobalCris.Crystal Sp) (_assoc : GlobalCris.Association E M conn) (V : FactorialCharts B), V.Compatible ∧
      let q := fun i : Tower => (V.identify i).toRingHom.comp
        ((RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)).comp (D.fibre i.1).toRingHom)
      let L := (GlobalCris.coefficients Sp).obj E
      ∃ e : ∀ i : Tower, (ModuleCat.extendScalars (S := (V.chart.obj (op i)).D.B) (R := D.rings.obj (op (op ((adicFirst B).obj i.1)))) (q i)).obj (T.obj (op (op i.1))) ≅ L.obj (op (V.chart.obj (op i))),
        ∀ {i j : Tower} (t : i ⟶ j) x,
          let val := fun (k : Tower) => (ModuleCat.extendRestrictScalarsAdj (q k)).homEquiv _ _ (e k).hom
          L.map (V.chart.map t.op).op (val i x) = val j (T.map t.1.op.op x) := by
  rfl

/-- Projection lemma for `IsTaylorFibre` (interface, not a paper item): a Taylor
fibre is finite cartesian over the first adic level. -/
theorem IsTaylorFibre.finiteCartesian {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    {T : PresheafOfModules.{u} firstRings} (h : IsTaylorFibre D M conn T) :
    FiniteCartesian ((adicFirst B).op.op ⋙ D.rings) T :=
  ((isTaylorFibre_iff D M conn T).mp h).1

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Objects carry an isomorphism from
their special fibre to the prescribed stratification. Comma morphisms
commute with these identifications. -/
def Identified {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (r : C₁ ⥤ C₂) (T : C₂) :
    ObjectProperty (CostructuredArrow r T) := fun x => IsIso x.hom

/-- Characterizing lemma for `Identified` (interface, not a paper item): an object
of the comma category is identified exactly when its structure map is an isomorphism. -/
theorem identified_iff_isIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {r : C₁ ⥤ C₂} {T : C₂} {x : CostructuredArrow r T} :
    Identified r T x ↔ IsIso x.hom := by
  rfl

end Masullo.ADIV
