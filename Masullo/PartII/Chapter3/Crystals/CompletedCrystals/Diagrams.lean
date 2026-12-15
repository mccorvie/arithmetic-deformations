module

public import Masullo.PartII.Chapter3.Crystals.Parameters
public import Masullo.PartII.Chapter3.Crystals.TaylorTransport
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Coefficient diagrams, their augmentations and affine tests.
These definitions are shared by the proofs of descent, reduction and lifting. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

section Diagrams
variable {C : Type v} [Category.{w} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The scalar extension adjoint of restriction. -/
def chartPullback (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendScalars (R.map g).hom).obj (M.obj i) ⟶ M.obj j :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).symm (M.map g)

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Finite projective modules with invertible
scalar extension along every arrow. The presheaf laws impose transitivity. -/
@[expose] def FiniteCartesian (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) : Prop :=
  (∀ i, Module.Finite (R.obj i) (M.obj i) ∧ Module.Projective (R.obj i) (M.obj i)) ∧
    ∀ {i j : Cᵒᵖ} (g : i ⟶ j), IsIso (chartPullback R M g)

/-- Characterizing lemma for `chartPullback` (interface, not a paper item).
The adjoint of restriction sends the adjunction-unit image `1 ⊗ x` of `x`
to the original restriction `M.map g x`. -/
theorem chartPullback_one_tmul (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) (x : M.obj i) :
    chartPullback R M g ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app _ x) =
      M.map g x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} (R.map g).hom
  have h : adj.homEquiv _ _ (chartPullback R M g) = M.map g :=
    (adj.homEquiv _ _).apply_symm_apply _
  calc
    _ = (adj.homEquiv _ _ (chartPullback R M g)) x := rfl
    _ = _ := congrArg (fun f => f x) h

/-- Characterizing lemma for `chartPullback` (interface, not a paper item).
Under the adjunction of scalar extension and restriction, `chartPullback`
corresponds to the presheaf restriction `M.map g`. -/
theorem chartPullback_homEquiv (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {i j : Cᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _ (chartPullback R M g) =
      M.map g :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).homEquiv _ _).apply_symm_apply _

end Diagrams

section Precomposition
variable {C : Type v} [Category.{w} C] (R : Cᵒᵖ ⥤ CommRingCat.{u})

/-- Characterizing lemma for `chartPullback` (interface, not a paper item).
Precomposing the chart diagram with a functor `F` and pushing the presheaf of
modules forward along it does not change the scalar-extension adjoint: along
`g` it is the original one along `F.op.map g`. -/
theorem chartPullback_pushforward₀ {C' : Type*} [Category* C'] (F : C' ⥤ C)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) {i j : C'ᵒᵖ} (g : i ⟶ j) :
    chartPullback (F.op ⋙ R) ((PresheafOfModules.pushforward₀OfCommRingCat F R).obj M) g =
      chartPullback R M (F.op.map g) := by
  rfl

end Precomposition

section

/-- The unit module on any diagram of rings is finite projective and cartesian. -/
theorem finiteCartesian_unit {C : Type v} [Category.{w} C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u}) :
    FiniteCartesian R (PresheafOfModules.unit _) := by
  refine ⟨fun i => ⟨inferInstanceAs (Module.Finite (R.obj i) (R.obj i)),
    inferInstanceAs (Module.Projective (R.obj i) (R.obj i))⟩, ?_⟩
  intro i j g
  let φ := (R.map g).hom
  let _ := φ.toAlgebra
  let _ : Module (R.obj i) (R.obj j) := Module.compHom (R.obj j) φ
  let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of (R.obj i) (R.obj i)) ≅
      ModuleCat.of (R.obj j) (R.obj j) :=
    (TensorProduct.AlgebraTensorModule.rid (R.obj i) (R.obj j) (R.obj j)).toModuleIso
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of (R.obj i) (R.obj i)) (ModuleCat.of (R.obj j) (R.obj j))
  have h : adj e.hom = (PresheafOfModules.unit (R ⋙ forget₂ _ RingCat)).map g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one (φ x)
  show IsIso (adj.symm _)
  rw [← h, adj.symm_apply_apply]
  infer_instance

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
namespace PrismaticOpen

/-- Paper: ADIV §4.1, p. 19. The commutative rings of the finite-precision site. -/
@[expose] def crystalRings [Smooth f] : (PrismaticOpen N f)ᵒᵖ ⥤ CommRingCat.{u} :=
  structurePresheaf f N ⋙ forget₂ _ _

/-- Paper: ADIV §4.1, p. 19. A finite locally free global prismatic crystal is
a sheaf of modules with finite projective chart values and cartesian restriction. -/
@[expose] def IsBundleCrystal [Smooth f] :
    ObjectProperty (PresheafOfModules.{u} (crystalRings f N ⋙ forget₂ _ RingCat)) :=
  fun M => Presheaf.IsSheaf (topology f N) M.presheaf ∧ FiniteCartesian (crystalRings f N) M

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Whole affine charts in degrees zero, one
and two, at every pair of positive precisions. All maps between them are retained. -/
@[expose] def transportCharts [Smooth f] : ObjectProperty (PrismaticOpen N f) :=
  fun c => c.W = ⊤ ∧ c.index.1.2.len ≤ 2

local notation "incl" => ObjectProperty.ι (transportCharts f N)
local notation "O" => crystalRings f N
local notation "O₂" => Functor.op (ObjectProperty.ι (transportCharts f N)) ⋙ crystalRings f N

/-- Paper: Complete Definition II.2.2.2.1, p. 161. A cartesian presentation of an I-connection.
The two vertex identifications give the edge isomorphism by 'edgeTransport'.
Functoriality on the truncated simplex category imposes normalization, the
triple cocycle and compatibility with all chart and precision changes.
PrismaticOpen.iConnection_of_transport reconstructs the presentation from its
edge data. PrismaticOpen.res_hom_edge identifies its morphisms with the
degree-zero maps commuting with that edge. -/
@[expose] def IsIConnection [Smooth f] :
    ObjectProperty (PresheafOfModules.{u} (O₂ ⋙ forget₂ _ RingCat)) := FiniteCartesian O₂

/-- Paper: Complete Example II.3.4.2.2, p. 185. The structure sheaf is a bundle crystal and
its evaluation on the three diagonal degrees is an I-connection. -/
theorem unit_isBundleCrystal [Smooth f] :
    IsBundleCrystal f N (PresheafOfModules.unit _) ∧
      IsIConnection f N (PresheafOfModules.unit _) := by
  refine ⟨⟨?_, finiteCartesian_unit O⟩, finiteCartesian_unit O₂⟩
  exact Presheaf.isSheaf_comp_of_isSheaf (topology f N) _
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) (modules_isSheaf f N)

end PrismaticOpen

namespace DiagonalChart
variable {f} (C : DiagonalChart f) (a : ℕ)

section

open scoped Pointwise

private theorem ker_comp_ringEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S ≃+* T) (q : R →+* S) : RingHom.ker (g.toRingHom.comp q) = RingHom.ker q := by
  ext x
  show g (q x) = 0 ↔ q x = 0
  exact ⟨fun h => g.injective (h.trans (map_zero g).symm), fun h => h.symm ▸ map_zero g⟩

/-- Evaluation identifies the residue ring of the PD envelope with the chart sections. -/
theorem pdEnvelope_residue :
    let Q := C.pdEnvelope a
    ∃ ε : Q.object →+* Γ(X, C.U), Function.Surjective ε ∧ RingHom.ker ε = Q.object.ideal ∧
      ε.comp Q.algebraMap.toRingHom =
        MvPolynomial.eval₂Hom (openScalars f C.U) (fun v => v.2.val) := by
  let Q := C.pdEnvelope a
  let b : MvPolynomial (Fin (a + 1) × C.V) (A ⧸ G.I) →+* Γ(X, C.U) :=
    MvPolynomial.eval₂Hom (openScalars f C.U) (fun v => v.2.val)
  have hb : Function.Surjective b := by
    intro x
    obtain ⟨q, hq⟩ := C.generates x
    refine ⟨MvPolynomial.rename (fun v : C.V => ((0 : Fin (a + 1)), v)) q, ?_⟩
    show MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename _ q) = x
    rw [MvPolynomial.eval₂Hom_rename]
    exact hq
  obtain ⟨_, q, hq, _, hq_surj, hq_ker, _⟩ :=
    Crystalline.dividedPowerEnvelope_factorization _ _ _ _ Q
  let e := RingHom.quotientKerEquivOfSurjective hb
  refine ⟨e.toRingHom.comp q, e.surjective.comp hq_surj, ?_, ?_⟩
  · exact (ker_comp_ringEquiv e q).trans hq_ker
  · apply RingHom.ext
    intro p
    exact (congrArg e (DFunLike.congr_fun hq p)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hb p)

private theorem reduction_kernel_surjective [Smooth f] :
    RingHom.ker (C.reduction a N) = G.I.map (algebraMap A (C.envelope a N)) ∧
      Function.Surjective (C.reduction a N) := by
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  rw [← he]
  exact ⟨(ker_comp_ringEquiv e _).trans Ideal.mk_ker,
    e.surjective.comp Ideal.Quotient.mk_surjective⟩

/-- The augmentation at finite precision agrees with evaluation after PD reduction. -/
theorem augmentation_comp_quotient [Smooth f] (m r : ℕ+)
    (ε : (C.pdEnvelope a).object →+* Γ(X, C.U)) (hs : Function.Surjective ε)
    (hk : RingHom.ker ε = (C.pdEnvelope a).object.ideal)
    (hp : ε.comp (C.pdEnvelope a).algebraMap.toRingHom =
      MvPolynomial.eval₂Hom (openScalars f C.U) (fun v => v.2.val)) :
    (augmentation N C a m r).comp (Ideal.Quotient.mk (C.precisionIdeal a N m r)) =
      ε.comp (C.reduction a N) := by
  let Q := C.pdEnvelope a
  let q := C.reduction a N
  let K := C.precisionIdeal a N m r
  obtain ⟨hker, hsurj⟩ := reduction_kernel_surjective N C a
  have hprec : K ≤ RingHom.ker (ε.comp q) := by
    rw [← RingHom.comap_ker, hk]
    show (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ⊔ C.weightedIdeal a N r ≤
      Q.object.ideal.comap q
    refine sup_le ?_ ?_
    · intro y hy
      have hy' : y ∈ RingHom.ker q :=
        hker.symm ▸ Ideal.map_mono (Ideal.pow_le_self m.ne_zero) hy
      show q y ∈ Q.object.ideal
      exact (RingHom.mem_ker.mp hy').symm ▸ Q.object.ideal.zero_mem
    · intro y hy
      have hy' := C.reduction_upper a N r (Ideal.mem_map_of_mem q hy)
      have h₁ : (pdSystem Q.object.dividedPowers).level 1 = Q.object.ideal := by
        show ((1 : ℕ).factorial : Q.object) • Q.object.dividedPowers.pdFiltration 1 = Q.object.ideal
        rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
      exact h₁ ▸ (pdSystem Q.object.dividedPowers).anti r.pos hy'
  let ε' := Ideal.Quotient.lift K (ε.comp q) (fun y hy => RingHom.mem_ker.mp (hprec hy))
  have hε' : ε'.comp (Ideal.Quotient.mk K) = ε.comp q := Ideal.Quotient.lift_comp_mk _ _ _
  have hpoly : (ε'.comp (Ideal.Quotient.mk K)).comp (C.polynomialMap a N) = C.evaluation a := by
    have hred := (C.reduction_exists a N).exists.choose_spec
    have heval : (ε.comp q).comp (C.polynomialMap a N) =
        (MvPolynomial.eval₂Hom (openScalars f C.U) (fun v => v.2.val)).comp
          (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
      apply RingHom.ext
      intro p
      exact (congrArg ε (DFunLike.congr_fun hred p)).trans
        (DFunLike.congr_fun hp (MvPolynomial.map (Ideal.Quotient.mk G.I) p))
    rw [hε', heval]
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, DiagonalChart.evaluation, MvPolynomial.map_C,
        MvPolynomial.eval₂Hom_C]
    · intro v
      simp only [RingHom.comp_apply, DiagonalChart.evaluation, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X']
  have h' : Function.Surjective ε' := fun x => by
    obtain ⟨y, hy⟩ := (hs.comp hsurj) x
    exact ⟨Ideal.Quotient.mk K y, hy⟩
  have hε := (augmentation_exists N C a m r).unique
    (augmentation_exists N C a m r).exists.choose_spec ⟨h', hpoly⟩
  exact (congrArg (fun k => k.comp (Ideal.Quotient.mk K)) hε).trans hε'

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. The augmentation at each finite precision has nil kernel. -/
theorem augmentation_nil [Smooth f] (_hc : G.IsICrystalline) (m r : ℕ+) :
    ∀ x ∈ RingHom.ker (augmentation N C a m r), IsNilpotent x := by
  let Q := C.pdEnvelope a
  let q := C.reduction a N
  let J := G.I.map (algebraMap A (C.envelope a N))
  let L := C.weightedIdeal a N r
  let K := C.precisionIdeal a N m r
  obtain ⟨ε, hs, hk, hp⟩ := pdEnvelope_residue C a
  have hε := augmentation_comp_quotient N C a m r ε hs hk hp
  obtain ⟨hker, hsurj⟩ := reduction_kernel_surjective N C a
  obtain ⟨s, _, _, hs'⟩ := exists_uniform_order N _hc r
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
  have hy : q y ∈ Q.object.ideal := by
    rw [← hk, RingHom.mem_ker]
    exact (DFunLike.congr_fun hε y).symm.trans (RingHom.mem_ker.mp hx)
  have hpow : q (y ^ s.val) ∈ L.map q := by
    apply hs' f C a
    rw [map_pow, ← Q.object.dividedPowers.factorial_mul_dpow_eq_pow hy]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, Q.object.dividedPowers.dpow_mem_pdFiltration hy, rfl⟩
  have hyPow : y ^ s.val ∈ L ⊔ J := by
    have hm : y ^ s.val ∈ (L.map q).comap q := hpow
    rwa [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, hker] at hm
  have hrad : L ⊔ J ≤ K.radical := by
    refine sup_le (le_sup_right.trans Ideal.le_radical) ?_
    intro z hz
    have hm : z ^ m.val ∈ (G.I ^ m.val).map (algebraMap A (C.envelope a N)) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_mem_pow hz _
    exact ⟨m.val, (show (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤ K from
      le_sup_left) hm⟩
  obtain ⟨n, hn⟩ := Ideal.mem_radical_of_pow_mem (hrad hyPow)
  exact ⟨n, (map_pow (Ideal.Quotient.mk K) y n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩

end

end DiagonalChart

section Reduction
open Crystalline
variable {f} (C : DiagonalChart f)
variable (S : CrisBase (botDPRing (A ⧸ G.I)))

attribute [local instance] CrystalSpace.smooth

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A PD morphism evaluating the universal
list of coordinates at a crystalline thickening. -/
@[expose] def EvaluationMap (B : CrystalSpace.{u}) (C : DiagonalChart B.toBase)
    {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} (a : SimplexCategory) (T : Cris S) : Type u :=
  (C.pdEnvelope a.len).object ⟶ T.B

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A tuple of lists lifted to a GB thickening
of the affine chart. Its polynomial evaluation extends by divided powers and
factors at the indicated finite precision. -/
structure LiftedChart {T : Type v} (maps : SimplexCategory → T → Type u) where
  degree : SimplexCategory
  m : ℕ+
  r : ℕ+
  thick : T
  evaluation : maps degree thick

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Read the evaluation map as a morphism of
divided-power rings. -/
def LiftedChart.lift {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
    {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} (t : LiftedChart (T := Cris S) (EvaluationMap B C)) :
    (C.pdEnvelope t.degree.len).object ⟶ t.thick.B :=
  t.evaluation

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The lifts are over the base and the
augmentation. Their evaluation factors at the selected precision. -/
@[expose] def IsFibreTest {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
    {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} (ρ : S.R ≃+* Γ(B.scheme, C.U))
    (t : LiftedChart (T := Cris S) (EvaluationMap B C)) : Prop :=
  t.lift.toRingHom.comp (C.pdEnvelope t.degree.len).structureMap.toRingHom =
      algebraMap (botDPRing (B.ring ⧸ B.prism.I)) t.thick.B ∧
    (ρ.toRingHom.comp t.thick.augmentation.toRingHom).comp
        (t.lift.toRingHom.comp (C.pdEnvelope t.degree.len).algebraMap.toRingHom) =
      MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun v => v.2.val) ∧
    C.precisionIdeal t.degree.len B.normalization t.m t.r ≤
      RingHom.ker (t.lift.toRingHom.comp (C.reduction t.degree.len B.normalization))

/-- Test compatibility expressed directly in terms of the chosen evaluation. -/
theorem isFibreTest_iff {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
    {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
    {a : SimplexCategory} {m r : ℕ+} {T : Cris S} {k : (C.pdEnvelope a.len).object ⟶ T.B} :
    IsFibreTest (B := B) (C := C) ρ ⟨a, m, r, T, k⟩ ↔
      k.toRingHom.comp (C.pdEnvelope a.len).structureMap.toRingHom =
        algebraMap (botDPRing (B.ring ⧸ B.prism.I)) T.B ∧
      (ρ.toRingHom.comp T.augmentation.toRingHom).comp
          (k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom) =
        MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun v => v.2.val) ∧
      C.precisionIdeal a.len B.normalization m r ≤
        RingHom.ker (k.toRingHom.comp (C.reduction a.len B.normalization)) :=
  Iff.rfl

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A lifted tuple with the required base,
residue and factorization conditions. -/
structure FibreTest (B : CrystalSpace.{u}) (C : DiagonalChart B.toBase)
    (S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))) (ρ : S.R ≃+* Γ(B.scheme, C.U)) where
  tuple : LiftedChart (T := Cris S) (EvaluationMap B C)
  compatible : IsFibreTest ρ tuple

section
variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The universal affine chart whose named
variables supply a list of lifts. -/
@[expose] def FibreTest.site (t : FibreTest B C S ρ) : PrismaticOpen B.normalization B.toBase :=
  ⟨((C, t.tuple.degree), (t.tuple.m, t.tuple.r)), ⊤⟩

/-- The underlying morphism of an explicit list is its given evaluation. -/
theorem LiftedChart.lift_mk {a : SimplexCategory} {m r : ℕ+} {T : Cris S}
    (k : (C.pdEnvelope a.len).object ⟶ T.B) :
    LiftedChart.lift (B := B) (C := C) (S := S) ⟨a, m, r, T, k⟩ = k := by
  unfold LiftedChart.lift
  rfl

end

variable {N}

local notation "bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal f N)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The underlying A-module sheaf realizes
both the additive sheaf and the scalar action of the given coefficient. -/
structure CoefficientSheaf [Smooth f] (F : bundle) where
  sheaf : Sheaf (PrismaticOpen.topology f N) (ModuleCat.{u} A)
  forgetIso : sheaf.obj ⋙ forget₂ _ AddCommGrpCat ≅ F.obj.presheaf
  scalars (t : PrismaticOpen N f) (z : A) (x : sheaf.obj.obj (op t)) :
    let V : ModuleCat.{u} t.sections := F.obj.obj (op t)
    let y : V := forgetIso.hom.app (op t) x
    (forgetIso.hom.app (op t) (z • x) : V) = (algebraMap A t.sections z) • y

end Reduction

end Masullo.ADIV
