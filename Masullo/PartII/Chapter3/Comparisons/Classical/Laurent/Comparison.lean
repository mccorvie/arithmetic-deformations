module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete

/-!
# The affine comparison for a perfect target

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

The chart inclusions induce a map from derived extension of scalars.
The target complex is derived complete, so the map descends uniquely
along the unit of derived completion at (p,e).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory HomologicalComplex
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Complete

-- Universe-polymorphic form of the termwise argument of ADII §9.1.
private theorem complete_of_terms {S : Type u} [CommRing S] (I : Ideal S)
    (C : CochainComplex (ModuleCat.{u} S) ℕ) (hc : ∀ n, IsAdicComplete I (C.X n)) :
    IsDerivedComplete I (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  let K := C.extend ComplexShape.embeddingUpNat
  have hK (j : ℤ) : IsDerivedCompleteModule I (K.X j) := by
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      have hX : IsDerivedCompleteModule I (C.X n) :=
        (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective S I (C.X n)).1
          (hc n)
      exact hX.of_iso (C.extendXIso ComplexShape.embeddingUpNat hn).symm
    · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
        (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun i hi => hj ⟨i, hi⟩))
      exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology K hK i).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).symm.app K)

end Complete

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local instance laurentComparisonPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))
local notation "B" => CompletedBase G p
local notation "q" => algebraMap B B'
local notation "U(" S ")" => forget₂ (CommAlgCat S) (AlgCat S) ⋙
  forget₂ (AlgCat S) (ModuleCat S)
local notation "K" => Functor.obj (scalarExtension q) (affineComplex D.algebras)

/-- Each stage is classically complete for the joint ideal on the perfect base. -/
theorem adicComplete (a : SimplexCategory) :
    IsAdicComplete m (L.charts.obj a) := by
  let := (L.stage a).delta
  have hc := boundedPrism_complete (L.stage a).prism (L.stage a).bounded
    ⟨_, (L.stage a).ideal_eq⟩
  apply (IsAdicComplete.map_algebraMap_iff (S := L.charts.obj a) m (L.charts.obj a)).mp
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
    Ideal.span_insert, ← (L.stage a).ideal_eq]
  exact hc

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The unlocalized alternating complex of
the pushouts is derived complete at (p,e). -/
theorem derivedComplete : IsDerivedComplete m (affineComplex L.charts) :=
  complete_of_terms m _ (fun n => L.adicComplete (SimplexCategory.mk n))

section Independence

private theorem chartsMap_exists (M : LaurentChart T D) (hD : D.IsCechAlexander) :
    ∃ f : L.charts ⟶ M.charts,
      ∀ a x, (f.app a).hom (L.fromChart a x) = M.fromChart a x := by
  choose f hf using fun a =>
    (L.universal a _ (M.stage a) (M.fromChart a) (M.base a) (M.delta a)).exists
  have h (a : SimplexCategory) (x : D.algebras.obj a) :
      (f a).hom (L.fromChart a x) = M.fromChart a x := RingHom.congr_fun (hf a).1 x
  refine ⟨⟨f, ?_⟩, h⟩
  intro a b θ
  apply (L.pushout a).hom_ext hD (M.stage b)
  intro x
  change (f b).hom ((L.charts.map θ).hom (L.fromChart a x)) =
    (M.charts.map θ).hom ((f a).hom (L.fromChart a x))
  rw [L.substitutes, h, h, M.substitutes]

private theorem chartsMap_id (M : LaurentChart T D) (hD : D.IsCechAlexander)
    (f : L.charts ⟶ M.charts) (g : M.charts ⟶ L.charts)
    (hf : ∀ a x, (f.app a).hom (L.fromChart a x) = M.fromChart a x)
    (hg : ∀ a x, (g.app a).hom (M.fromChart a x) = L.fromChart a x) :
    f ≫ g = 𝟙 L.charts := by
  apply NatTrans.ext
  funext a
  apply (L.pushout a).hom_ext hD (L.stage a)
  exact fun x => (congrArg (g.app a).hom (hf a x)).trans (hg a x)

/-- The integral diagrams of two Laurent charts are uniquely isomorphic
by a map respecting the structure maps from the original diagram. -/
theorem chartsIso_exists (M : LaurentChart T D) (hD : D.IsCechAlexander) :
    ∃! e : L.charts ≅ M.charts,
      ∀ a x, (e.hom.app a).hom (L.fromChart a x) = M.fromChart a x := by
  obtain ⟨f, hf⟩ := L.chartsMap_exists M hD
  obtain ⟨g, hg⟩ := M.chartsMap_exists L hD
  refine ⟨⟨f, g, L.chartsMap_id M hD f g hf hg, M.chartsMap_id L hD g f hg hf⟩, hf, ?_⟩
  intro e he
  apply Iso.ext
  apply NatTrans.ext
  funext a
  apply (L.pushout a).hom_ext hD (M.stage a)
  exact fun x => (he a x).trans (hf a x).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine existence assertion is
equivalent to the remaining base change isomorphism for the explicit
diagram of completed tensor products. -/
theorem laurentChart_exists_iff (T : PerfectTarget p N B') (D : MarkedDiagram N V p)
    (hD : D.IsCechAlexander) :
    let I := Ideal.span {(p.val : B'), T.e}
    let Z := (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
      ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))
    (∃ L : LaurentChart T D, Nonempty (affineComplex L.charts ≅ Z)) ↔
      Nonempty (affineComplex (LaurentPushout.charts (fun a => T.completedPushout D a hD)) ≅ Z) := by
  intro I Z
  rw [← T.laurentChart_charts D hD]
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    obtain ⟨i, _, _⟩ := (T.laurentChart D hD).chartsIso_exists M hD
    let c := (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso
      (Functor.isoWhiskerRight i U(B'))
    exact ⟨DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso c) ≪≫ e⟩
  · exact fun h => ⟨T.laurentChart D hD, h⟩

end Independence

section Comparison

attribute [local instance] Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts

local notation "E" => ModuleCat.extendScalars q
local notation "ad" => ModuleCat.extendRestrictScalarsAdj q

private def inclusion (a : SimplexCategory) :
    (D.algebras ⋙ U(B)).obj a ⟶
      (ModuleCat.restrictScalars q).obj ((L.charts ⋙ U(B')).obj a) :=
  ModuleCat.ofHom (Y := ↑((ModuleCat.restrictScalars q).obj ((L.charts ⋙ U(B')).obj a)))
    { toFun := L.fromChart a
      map_add' := map_add _
      map_smul' := fun b x => by
        change L.fromChart a (b • x) = q b • L.fromChart a x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * L.fromChart a x) (L.base a b) }

/-- The component on a simple tensor sends b ⊗ x to b times the image of x. -/
def tensorComparison :
    (D.algebras ⋙ U(B)) ⋙ E ⟶ L.charts ⋙ U(B') where
  app a := ((ad).homEquiv _ _).symm (L.inclusion a)
  naturality a b θ := by
    apply (ad).homEquiv_naturality_right_square
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (L.substitutes θ x).symm)

open scoped ChangeOfRings in
/-- The comparison sends each chart generator to its prescribed image. -/
theorem tensorComparison_one (a : SimplexCategory) (x : D.algebras.obj a) :
    L.tensorComparison.app a ((1 : B') ⊗ₜ[B,q] x) = L.fromChart a x := by
  have h := ((ad).homEquiv _ _).apply_symm_apply (L.inclusion a)
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Comparison from derived scalar extension
to the alternating complex of the pushouts, via ordinary scalar extension. -/
@[expose] def chartBaseChange : K ⟶ affineComplex L.charts := by
  let C := (AlgebraicTopology.alternatingCofaceMapComplex _).obj (D.algebras ⋙ U(B))
  letI : (ModuleCat.extendScalars.{u,u,u} q).IsLeftAdjoint := (ad).isLeftAdjoint
  letI : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ModuleCat.extendScalars.{u,u,u} q)
  let f := e.hom.app (D.algebras ⋙ U(B)) ≫
    (AlgebraicTopology.alternatingCofaceMapComplex _).map L.tensorComparison
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  exact τ.app (C.extend ComplexShape.embeddingUpNat) ≫ DerivedCategory.Q.map
    ((mapHomologicalComplexExtendIso E C ComplexShape.embeddingUpNat).inv ≫
      extendMap f ComplexShape.embeddingUpNat)

end Comparison

private theorem lift_unique :
    ∃! f : (completionFunctor m hm).obj K ⟶ affineComplex L.charts,
      (completionUnit m hm).app K ≫ f = L.chartBaseChange := by
  have H := DerivedCompletion.derivedCompletion_isReflection B' (completionGenerators m hm).val
  rw [(completionGenerators m hm).property] at H
  exact (H.2 K _ L.derivedComplete).existsUnique L.chartBaseChange

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The canonical map from completed
derived extension of scalars to the affine complex of the pushouts. -/
def completedBaseChange : (completionFunctor m hm).obj K ⟶ affineComplex L.charts :=
  L.lift_unique.exists.choose

/-- The comparison agrees with the chart inclusions before completion. -/
theorem unit_completedBaseChange :
    (completionUnit m hm).app K ≫ L.completedBaseChange = L.chartBaseChange :=
  L.lift_unique.exists.choose_spec

section Koszul

open CategoryTheory.Pretriangulated CategoryTheory.Limits

variable {S : Type u} [CommRing S]
local notation "𝒟" => DerivedCategory (ModuleCat S)

/-- The Koszul complex on e,p of the cone of f vanishes. Equivalently,
multiplication by p on the cone of e on that first cone is invertible. -/
@[expose] def KoszulAcyclic (e p₀ : S) {X Y : DerivedCategory (ModuleCat.{u} S)} (f : X ⟶ Y) :
    Prop :=
  ∃ (C : 𝒟) (i : Y ⟶ C) (j : C ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk f i j ∈ distTriang 𝒟 ∧
    ∃ (F : 𝒟) (v : C ⟶ F) (w : F ⟶ C⟦(1 : ℤ)⟧),
      Triangle.mk (e • 𝟙 C) v w ∈ distTriang 𝒟 ∧ IsIso (p₀ • 𝟙 F)

/-- If the Koszul complex of the cone vanishes, maps into a complete
complex extend uniquely along the original map. -/
theorem KoszulAcyclic.bijective {e p₀ : S} {X Y : DerivedCategory (ModuleCat.{u} S)}
    {f : X ⟶ Y} (hf : KoszulAcyclic e p₀ f) {Z : DerivedCategory (ModuleCat.{u} S)}
    (hZ : IsDerivedComplete (Ideal.span {p₀, e}) Z) :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) := by
  obtain ⟨C, i, j, hC, F, v, w, hF, hp⟩ := hf
  have heZ := hZ e (Ideal.subset_span (by simp))
  have hpZ := hZ p₀ (Ideal.subset_span (by simp))
  have h : DerivedComplete.IsLeftOrthogonalShifts Z C := by
    apply DerivedComplete.isLeftOrthogonalShifts_of_distTriang heZ hF
    intro n k
    have : IsIso (p₀ • 𝟙 (F⟦n⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} S)) n).map_id, ← Functor.map_smul]
      infer_instance
    exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hpZ
      ⟨fun _ _ t => (cancel_epi _).mp t,
        fun g => ⟨inv (p₀ • 𝟙 (F⟦n⟧)) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ k
  constructor
  · intro g g' hg
    apply sub_eq_zero.mp
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hC (g - g')
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr hg)
    have hk' := h 0 ((shiftFunctorZero _ ℤ).hom.app C ≫ k)
    have hz : k = 0 := by
      rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app C), hk', comp_zero]
    rw [hk, hz, comp_zero]
  · intro k
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hC) k (h (-1) _)
    exact ⟨g, hg.symm⟩

end Koszul

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A test on the uncompleted map suffices
for the derived base change isomorphism. It uses both Koszul generators,
so the test also sees torsion on the Cartier quotient. -/
theorem isIso_completedBaseChange (h : KoszulAcyclic T.e (p.val : B') L.chartBaseChange) :
    IsIso L.completedBaseChange := by
  have H := DerivedCompletion.derivedCompletion_isReflection B' (completionGenerators m hm).val
  rw [(completionGenerators m hm).property] at H
  let η := (completionUnit m hm).app K
  have hC : IsDerivedComplete m ((completionFunctor m hm).obj K) := H.1 K
  obtain ⟨g, hg : L.chartBaseChange ≫ _ = η⟩ := (h.bijective hC).surjective η
  refine ⟨g, (H.2 K _ (H.1 K)).injective ?_, (h.bijective L.derivedComplete).injective ?_⟩
  · change (completionUnit m hm).app K ≫ L.completedBaseChange ≫ g = η ≫ 𝟙 _
    rw [← Category.assoc, L.unit_completedBaseChange, hg, Category.comp_id]
  · rw [← Category.assoc, hg, Category.comp_id]
    exact L.unit_completedBaseChange

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. It suffices to check Koszul acyclicity
for the canonical map on the concrete completed tensor products.
There is no choice of Laurent chart in the hypothesis. -/
theorem laurentChart_exists_of_koszul (T : PerfectTarget p N B') (D : MarkedDiagram N V p)
    (hD : D.IsCechAlexander)
    (h : KoszulAcyclic T.e (p.val : B') (T.laurentChart D hD).chartBaseChange) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  let L := T.laurentChart D hD
  have := L.isIso_completedBaseChange h
  exact ⟨L, ⟨(asIso L.completedBaseChange).symm⟩⟩

end Masullo.ADIV.PrimeComparison.LaurentChart
