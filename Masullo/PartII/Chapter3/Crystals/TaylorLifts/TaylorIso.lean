module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorIso.Tower

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4 and Corollary 4.1.6 (pp. 20–21).
At the first adic level, the positive factorial quotients detect and glue
morphisms of finite projective stratifications. We use the scalar maps and
simultaneous substitutions of `IsTaylorFibre` throughout. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
attribute [local instance] CrystalSpace.smooth
universe u

section PositiveOrders
variable {A : Type u} [CommRing A] (F : Masullo.System A)

/-- Positive projections determine the whole limit, including order zero. -/
private theorem positive_ext (a b : F.limit)
    (h : ∀ n : ℕ+, a.val n.val = b.val n.val) : a = b := by
  refine Subtype.ext (funext fun n => ?_)
  exact (F.compat a (Nat.le_succ n)).symm.trans
    ((congrArg (F.step n) (h n.succPNat)).trans (F.compat b (Nat.le_succ n)))

/-- Glue using the representative at order n+1 for coordinate n. This
also supplies the unused zeroth coordinate without any extra condition. -/
private theorem positive_glue (a : ℕ+ → F.limit)
    (h : ∀ m n : ℕ+, m ≤ n → (a n).val m.val = (a m).val m.val) :
    ∃ z : F.limit, ∀ n : ℕ+, z.val n.val = (a n).val n.val := by
  let z := fun n : ℕ => (a n.succPNat).val n
  have hz : z ∈ F.limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro n
    exact (congrArg (F.step n) (h n.succPNat (n+1).succPNat (Nat.le_succ _))).trans
      (F.compat (a n.succPNat) (Nat.le_succ n))
  exact ⟨⟨z, hz⟩, fun n => h n n.val.succPNat (Nat.le_succ _)⟩

end PositiveOrders

variable {B : CrystalSpace.{u}} (D : AdicCharts B) (V : FactorialCharts B)
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Sp" => specialFibreSituation B
local notation "S" => (V.chart.op ⋙ crystallineRings (specialFibreSituation B))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The given identifications of the first
adic level with the completed PD diagonals commute with every substitution. -/
theorem AdicCharts.fibre_naturality {i j : J} (t : i ⟶ j) :
    (D.fibre j).toRingHom.comp ((R).map t.op.op).hom =
      (DiagonalChart.completedPDMap (leOfHom t.1) t.2).comp (D.fibre i).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := D.onto ((adicFirst B).obj i) x
  let u := (adicFirst B).map t
  let k := DiagonalChart.completedPDMap (leOfHom t.1) t.2
  let l := DiagonalChart.completedMap B.normalization (leOfHom t.1) t.2
  exact (congrArg (D.fibre j) (DFunLike.congr_fun (D.natural u) y)).trans
    ((DFunLike.congr_fun (D.reduce j) (l y)).trans
      ((DFunLike.congr_fun (DiagonalChart.completedReduction_natural B.normalization
        (leOfHom t.1) t.2) y).symm.trans
        (congrArg k (DFunLike.congr_fun (D.reduce i) y).symm)))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The actual projection of the first
adic chart to the given crystalline thickening at positive factorial order. -/
@[expose] def factorialScalar (i : Tower) :
    (R).obj (op (op i.1)) →+* (S).obj (op (op i)) :=
  (V.identify i).toRingHom.comp
    ((RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)).comp
      (D.fibre i.1).toRingHom)

/-- Scalar naturality for an arbitrary change of chart, simplex and order. -/
theorem factorialScalar_natural (hV : V.Compatible) {i j : Tower} (t : i ⟶ j) :
    ((S).map t.op.op).hom.comp (factorialScalar D V i) =
      (factorialScalar D V j).comp ((R).map t.1.op.op).hom := by
  obtain ⟨_, _, _, _, _, h⟩ := V.compatible_iff.mp hV
  apply RingHom.ext
  intro x
  exact (DFunLike.congr_fun (h t) (D.fibre i.1 x)).trans
    (congrArg (fun z => V.identify j
      (RelativeDiagonal.pdProjection j.1.1 j.1.2 (OrderDual.ofDual j.2) z))
      (DFunLike.congr_fun (D.fibre_naturality t.1) x).symm)

section Completeness
private theorem projection_value (i : Tower) (x : i.1.1.completedPD i.1.2.len) :
    RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2) x =
      x.val (OrderDual.ofDual i.2).val := by
  rw [RelativeDiagonal.pdProjection_def]
  rfl

private theorem scalar_value (i : Tower) (x : (R).obj (op (op i.1))) :
    factorialScalar D V i x = V.identify i ((D.fibre i.1 x).val (OrderDual.ofDual i.2).val) :=
  congrArg (V.identify i) (projection_value i (D.fibre i.1 x))

/-- Every residue of a factorial chart comes from the completed first level. -/
theorem factorialScalar_surjective (i : Tower) :
    Function.Surjective (factorialScalar D V i) := by
  intro y
  obtain ⟨b, rfl⟩ := (V.identify i).surjective y
  let F := pdSystem (i.1.1.pdEnvelope i.1.2.len).object.dividedPowers
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective
    (show (i.1.1.pdEnvelope i.1.2.len).object ⧸ F.level (OrderDual.ofDual i.2).val from b)
  obtain ⟨x, hx⟩ := (D.fibre i.1).surjective (F.of c)
  exact ⟨x, (scalar_value D V i x).trans (congrArg (fun z : i.1.1.completedPD i.1.2.len =>
    V.identify i (z.val (OrderDual.ofDual i.2).val)) hx)⟩

private theorem scalar_eq_iff (i : J) (n : ℕ+) (a b : (R).obj (op (op i))) :
    factorialScalar D V (i, OrderDual.toDual n) a =
      factorialScalar D V (i, OrderDual.toDual n) b ↔
    (D.fibre i a).val n.val = (D.fibre i b).val n.val := by
  let k := (i, OrderDual.toDual n)
  rw [scalar_value, scalar_value]
  exact (V.identify k).injective.eq_iff

end Completeness

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The first adic level is the complete
diagram over the positive factorial reductions. No adic realization or
choice of a lifted crystal enters this construction. -/
@[expose] def factorialTower (hV : V.Compatible) : TaylorTower R S where
  q := factorialScalar D V
  natural := factorialScalar_natural D V hV
  onto := factorialScalar_surjective D V
  sep i a b h := by
    apply (D.fibre i).injective
    exact positive_ext (pdSystem (i.1.pdEnvelope i.2.len).object.dividedPowers)
      (D.fibre i a) (D.fibre i b) (fun n => (scalar_eq_iff D V i n a b).mp (h n))
  glue i a h := by
    obtain ⟨z, hz⟩ := positive_glue (pdSystem (i.1.pdEnvelope i.2.len).object.dividedPowers)
      (fun n => D.fibre i (a n)) (fun m n hmn => (scalar_eq_iff D V i m _ _).mp (h m n hmn))
    obtain ⟨y, rfl⟩ := (D.fibre i).surjective z
    exact ⟨y, fun n => (scalar_eq_iff D V i n _ _).mpr (hz n)⟩


section Comparison
variable {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Gluing of morphisms on the identified
first level. The target alone needs to be finite cartesian. -/
@[expose] def factorialHomEquiv (hV : V.Compatible) (hT' : FiniteCartesian R T') :
    (T ⟶ T') ≃ ((factorialTower D V hV).reduced T ⟶ (factorialTower D V hV).reduced T') :=
  (factorialTower D V hV).homEquiv hT'

/-- Evaluation of a reduced morphism on a section at the first adic level. -/
theorem factorialHomEquiv_residue (hV : V.Compatible) (hT' : FiniteCartesian R T')
    (f : T ⟶ T') (i : Tower) (x : T.obj (op (op i.1))) :
    let P := factorialTower D V hV
    (factorialHomEquiv D V hV hT' f).app (op (op i)) (P.residue T i x) =
      P.residue T' i (f.app (op (op i.1)) x) :=
  (factorialTower D V hV).reduction_map_residue f i x

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. An identification of first levels is
equivalent to a natural isomorphism between all their factorial reductions. -/
@[expose] def factorialIsoEquiv (hV : V.Compatible)
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T') :
    (T ≅ T') ≃ ((factorialTower D V hV).reduced T ≅ (factorialTower D V hV).reduced T') :=
  (factorialTower D V hV).isoEquiv hT hT'

/-- The forward identification is the actual scalar extension at every order. -/
theorem factorialIsoEquiv_app (hV : V.Compatible)
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T') (e : T ≅ T') (i : Tower) :
    (factorialIsoEquiv D V hV hT hT' e).hom.app (op (op i)) =
      (ModuleCat.extendScalars (factorialScalar D V i)).map (e.hom.app (op (op i.1))) :=
  rfl

/-- The inverse identification induces exactly the given maps on all residues. -/
theorem factorialIsoEquiv_symm_residue (hV : V.Compatible)
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T')
    (e : (factorialTower D V hV).reduced T ≅ (factorialTower D V hV).reduced T')
    (i : Tower) (x : T.obj (op (op i.1))) :
    let P := factorialTower D V hV
    P.residue T' i (((factorialIsoEquiv D V hV hT hT').symm e).hom.app (op (op i.1)) x) =
      e.hom.app (op (op i)) (P.residue T i x) := by
  intro P
  let a := factorialIsoEquiv D V hV hT hT'
  exact (P.reduction_map_residue (a.symm e).hom i x).symm.trans
    (congrArg (fun b : P.reduced T ≅ P.reduced T' =>
      b.hom.app (op (op i)) (P.residue T i x)) (a.apply_symm_apply e))

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. For two Taylor fibres, with possibly
different underlying connections, the comparison works over any compatible
choice of factorial charts. -/
@[expose] def IsTaylorFibre.isoEquiv (hV : V.Compatible)
    {M M' : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    {conn' : GlobalCris.ZariskiConnection (H := Sp) M'}
    (hT : IsTaylorFibre D M conn T) (hT' : IsTaylorFibre D M' conn' T') :
    (T ≅ T') ≃ ((factorialTower D V hV).reduced T ≅ (factorialTower D V hV).reduced T') :=
  factorialIsoEquiv D V hV (hT.finiteCartesian D) (hT'.finiteCartesian D)

end Comparison

section Evaluations
attribute [local instance] specialFibre_smooth

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Evaluate crystalline coefficients on the
whole factorial diagram, retaining every restriction. -/
@[expose] def factorialCoefficients (E : GlobalCris.Crystal Sp) :
    PresheafOfModulesOfCommRing.{u} S :=
  (PresheafOfModules.pushforward₀OfCommRingCat V.chart (crystallineRings Sp)).obj
    ((GlobalCris.coefficients Sp).obj E)

/-- The identifications in the Taylor predicate are precisely one isomorphism
of presheaves on the tower. The condition on generators suffices since all
the factorial projections are surjective. -/
theorem isTaylorFibre_iff_factorialIso (M : (Sp).X.Modules)
    (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModulesOfCommRing.{u} R) :
    IsTaylorFibre D M conn T ↔ FiniteCartesian R T ∧
      ∃ (E : GlobalCris.Crystal Sp) (_assoc : GlobalCris.Association E M conn)
        (W : FactorialCharts B) (hW : W.Compatible),
        Nonempty ((factorialTower D W hW).reduced T ≅ factorialCoefficients W E) := by
  rw [isTaylorFibre_iff]
  constructor
  · rintro ⟨hT, E, hE, W, hW, e, he⟩
    refine ⟨hT, E, hE, W, hW, ⟨(factorialTower D W hW).evaluationIso
      (M := T) (L := factorialCoefficients W E) e ?_⟩⟩
    intro i j t x
    exact he t x
  · rintro ⟨hT, E, hE, W, hW, ⟨e⟩⟩
    refine ⟨hT, E, hE, W, hW, ?_⟩
    let P := factorialTower D W hW
    refine ⟨fun i => (PresheafOfModules.evaluation _ (op (op i))).mapIso e, ?_⟩
    intro i j t x
    exact (PresheafOfModules.naturality_apply e.hom t.op.op (P.residue T i x)).symm.trans
      (congrArg (e.hom.app (op (op j))) (P.map_residue T t x))

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. For identified evaluations on a common
tower, a gluing isomorphism is exactly an isomorphism of the evaluated
coefficient presheaves. -/
@[expose] def factorialCoefficientsIsoEquiv (hV : V.Compatible)
    {T T' : PresheafOfModulesOfCommRing.{u} R}
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T')
    {E E' : GlobalCris.Crystal Sp}
    (e : (factorialTower D V hV).reduced T ≅ factorialCoefficients V E)
    (e' : (factorialTower D V hV).reduced T' ≅ factorialCoefficients V E') :
    (T ≅ T') ≃ (factorialCoefficients V E ≅ factorialCoefficients V E') :=
  (factorialIsoEquiv D V hV hT hT').trans (Iso.isoCongr e e')


variable (W : FactorialCharts B)
local notation "S'" => (W.chart.op ⋙ crystallineRings (specialFibreSituation B))

/-- Two Taylor witnesses may have chosen different crystalline presentations
of the same factorial quotients. Identify their rings through the quotient. -/
@[expose] def factorialRingEquiv (i : Tower) :
    (S).obj (op (op i)) ≃+* (S').obj (op (op i)) :=
  (V.identify i).symm.trans (W.identify i)

theorem factorialRingEquiv_comp (i : Tower) :
    (factorialRingEquiv V W i).toRingHom.comp (factorialScalar D V i) =
      factorialScalar D W i := by
  apply RingHom.ext
  intro x
  let z := RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2) (D.fibre i.1 x)
  exact congrArg (W.identify i) ((V.identify i).symm_apply_apply z)

/-- The ring identifications of two compatible choices of charts commute
with every map of the factorial diagram. -/
@[expose] def factorialChange (hV : V.Compatible) (hW : W.Compatible) :
    (S ⋙ forget₂ _ RingCat) ⟶ (S' ⋙ forget₂ _ RingCat) :=
  (factorialTower D V hV).change (factorialTower D W hW)
    (factorialRingEquiv V W) (factorialRingEquiv_comp D V W)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Compare the evaluations of two independent
Taylor witnesses. The second presheaf is viewed over the first diagram by
restriction along the canonical identifications of the quotient rings. -/
def factorialCoefficientsIsoEquivOfChange (hV : V.Compatible) (hW : W.Compatible)
    {T T' : PresheafOfModulesOfCommRing.{u} R}
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T')
    {E E' : GlobalCris.Crystal Sp}
    (e : (factorialTower D V hV).reduced T ≅ factorialCoefficients V E)
    (e' : (factorialTower D W hW).reduced T' ≅ factorialCoefficients W E') :
    (T ≅ T') ≃ (factorialCoefficients V E ≅
      (PresheafOfModules.restrictScalars (factorialChange D V W hV hW)).obj
        (factorialCoefficients W E')) :=
  let a := ((factorialTower D V hV).changeIso_exists (factorialTower D W hW)
    (factorialRingEquiv V W) (factorialRingEquiv_comp D V W) T').choose
  let F := PresheafOfModules.restrictScalars (factorialChange D V W hV hW)
  (factorialIsoEquiv D V hV hT hT').trans (Iso.isoCongr e (a ≪≫ F.mapIso e'))

/-- Even for independently chosen Taylor witnesses the comparison on a
projected section is evaluation of the original gluing isomorphism. -/
theorem factorialCoefficientsIsoEquivOfChange_residue (hV : V.Compatible) (hW : W.Compatible)
    {T T' : PresheafOfModulesOfCommRing.{u} R}
    (hT : FiniteCartesian R T) (hT' : FiniteCartesian R T')
    {E E' : GlobalCris.Crystal Sp}
    (e : (factorialTower D V hV).reduced T ≅ factorialCoefficients V E)
    (e' : (factorialTower D W hW).reduced T' ≅ factorialCoefficients W E')
    (f : T ≅ T') (i : Tower) (x : T.obj (op (op i.1))) :
    let g := factorialCoefficientsIsoEquivOfChange D V W hV hW hT hT' e e' f
    g.hom.app (op (op i)) (e.hom.app (op (op i)) ((factorialTower D V hV).residue T i x)) =
      e'.hom.app (op (op i)) ((factorialTower D W hW).residue T' i (f.hom.app (op (op i.1)) x)) := by
  let P := factorialTower D V hV
  let Q := factorialTower D W hW
  let a := P.changeIso_exists Q (factorialRingEquiv V W) (factorialRingEquiv_comp D V W) T'
  let j := op (op i)
  have he : e.inv.app j (e.hom.app j (P.residue T i x)) = P.residue T i x :=
    congrArg (fun b : P.reduced T ⟶ P.reduced T => b.app j (P.residue T i x)) e.hom_inv_id
  exact congrArg (e'.hom.app j) ((congrArg (a.choose.hom.app j)
    ((congrArg ((P.reduction.map f.hom).app j) he).trans
      (P.reduction_map_residue f.hom i x))).trans (a.choose_spec i _))

end Evaluations

end Masullo.ADIV
