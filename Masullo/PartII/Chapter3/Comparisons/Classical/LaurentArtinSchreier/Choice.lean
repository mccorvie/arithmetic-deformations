module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Comparison
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentComparison

/-!
# Independence of the chosen Laurent pushouts

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, II.3.8.4.1, pp. 210–211 (`2:eq:p-etale-scalar`,
`2:eq:p-etale-affine`, lines 17460–17521).

The comparison of the integral diagrams extends to their specified
localizations and commutes with the given Frobenius lifts. This allows
one to work with the particular chart built from completed tensor products.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L M : LaurentChart T D)

local instance orbitComparisonPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The unique change of pushout diagrams under the marked chart. -/
def integralIso (hD : D.IsCechAlexander) : L.charts ≅ M.charts :=
  (L.chartsIso_exists M hD).exists.choose

/-- Change of pushout respects the original marks. -/
theorem integralIso_apply (hD : D.IsCechAlexander) (a : SimplexCategory)
    (x : D.algebras.obj a) :
    ((L.integralIso M hD).hom.app a).hom (L.fromChart a x) = M.fromChart a x :=
  (L.chartsIso_exists M hD).exists.choose_spec a x

/-- Paper: ADIV Theorem 5.5.1, p. 32. The completed base change of the marked
complex is computed by the integral diagram of any given Laurent chart. -/
theorem completedScalarIso_exists (hD : D.IsCechAlexander) :
    let m := Ideal.span {(p.val : B'), T.e}
    Nonempty (affineComplex L.charts ≅
      (completionFunctor m (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
        ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  obtain ⟨P, ⟨h⟩⟩ := laurentChart_exists T D hD
  let U := forget₂ (CommAlgCat B') (AlgCat B') ⋙ forget₂ (AlgCat B') (ModuleCat B')
  let e := (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso
    (Functor.isoWhiskerRight (L.integralIso P hD) U)
  exact ⟨DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e) ≪≫ h⟩

section Localization

private def orbit (a : SimplexCategory) : Submonoid (L.charts.obj a) :=
  let φ := @DeltaRing.frobenius p.val B' _ _ T.delta
  Submonoid.closure (Set.range (fun n : ℕ =>
    algebraMap B' (L.charts.obj a) (φ^[n] T.e)))

private theorem loc_ext {a : SimplexCategory} {S : CommRingCat.{u}}
    {f g : L.laurent.obj a ⟶ S} (h : ∀ x, f.hom (L.loc a x) = g.hom (L.loc a x)) :
    f = g := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (orbit L a) (L.laurent.obj a) := L.localizes a
  exact CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := L.laurent.obj a)
    (orbit L a) (RingHom.ext h))

private theorem loc_factor (f : L.charts ⟶ M.charts) (a : SimplexCategory) :
    ∃ g : L.laurent.obj a ⟶ M.laurent.obj a,
      ∀ x, g.hom (L.loc a x) = M.loc a ((f.app a).hom x) := by
  let := (L.loc a).toAlgebra
  let := (M.loc a).toAlgebra
  have : IsLocalization (orbit L a) (L.laurent.obj a) := L.localizes a
  have : IsLocalization (orbit M a) (M.laurent.obj a) := M.localizes a
  have h : orbit L a ≤ (orbit M a).comap (f.app a).hom.toRingHom := by
    unfold orbit
    apply Submonoid.closure_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submonoid.subset_closure ⟨n, ((f.app a).hom.commutes _).symm⟩
  exact ⟨CommRingCat.ofHom (IsLocalization.map (M.laurent.obj a) (f.app a).hom.toRingHom h),
    IsLocalization.map_eq h⟩

private def locOfMap (f : L.charts ⟶ M.charts) : L.laurent ⟶ M.laurent where
  app a := (L.loc_factor M f a).choose
  naturality a b θ := by
    apply L.loc_ext
    intro x
    change (L.loc_factor M f b).choose.hom ((L.laurent.map θ).hom (L.loc a x)) =
      (M.laurent.map θ).hom ((L.loc_factor M f a).choose.hom (L.loc a x))
    rw [L.loc_natural, (L.loc_factor M f b).choose_spec, (L.loc_factor M f a).choose_spec,
      M.loc_natural]
    exact congrArg (M.loc b) (congrArg (fun k => k.hom x) (f.naturality θ))

private theorem locOfMap_apply (f : L.charts ⟶ M.charts) (a : SimplexCategory)
    (x : L.charts.obj a) :
    ((L.locOfMap M f).app a).hom (L.loc a x) = M.loc a ((f.app a).hom x) :=
  (L.loc_factor M f a).choose_spec x

private theorem locOfMap_inv (f : L.charts ⟶ M.charts) (g : M.charts ⟶ L.charts)
    (h : f ≫ g = 𝟙 L.charts) : L.locOfMap M f ≫ M.locOfMap L g = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => L.loc_ext (fun x => ?_))
  change ((M.locOfMap L g).app a).hom (((L.locOfMap M f).app a).hom (L.loc a x)) = L.loc a x
  rw [locOfMap_apply, locOfMap_apply]
  exact congrArg (L.loc a) (congrArg (fun k => k.hom x) (NatTrans.congr_app h a))

/-- Change of Laurent chart by the canonical map on the pushouts. -/
def localizedIso (hD : D.IsCechAlexander) : L.laurent ≅ M.laurent :=
  let i := L.integralIso M hD
  ⟨L.locOfMap M i.hom, M.locOfMap L i.inv,
    L.locOfMap_inv M _ _ i.hom_inv_id, M.locOfMap_inv L _ _ i.inv_hom_id⟩

/-- The comparison squares with the given localization maps commute. -/
theorem localizedIso_apply (hD : D.IsCechAlexander) (a : SimplexCategory)
    (x : L.charts.obj a) :
    ((L.localizedIso M hD).hom.app a).hom (L.loc a x) =
      M.loc a (((L.integralIso M hD).hom.app a).hom x) :=
  L.locOfMap_apply M _ a x

private theorem integral_delta (hD : D.IsCechAlexander) (a : SimplexCategory) :
    let k := ((L.integralIso M hD).hom.app a).hom
    ∀ x, k ((L.stage a).delta.delta x) = (M.stage a).delta.delta (k x) := by
  obtain ⟨g, hg, hd⟩ := (L.universal a _ (M.stage a) (M.fromChart a) (M.base a)
    (M.delta a)).exists
  have h : (L.integralIso M hD).hom.app a = g :=
    (L.pushout a).hom_ext hD (M.stage a) (fun x =>
      (L.integralIso_apply M hD a x).trans (RingHom.congr_fun hg x).symm)
  rw [h]
  exact hd

/-- Equivariance holds on fractions, before reduction modulo p. -/
theorem localizedIso_frob (hD : D.IsCechAlexander) :
    L.frob ≫ (L.localizedIso M hD).hom = (L.localizedIso M hD).hom ≫ M.frob := by
  refine NatTrans.ext (funext fun a => L.loc_ext (fun x => ?_))
  let := (L.stage a).delta
  let := (M.stage a).delta
  change ((L.localizedIso M hD).hom.app a).hom ((L.frob.app a).hom (L.loc a x)) =
    (M.frob.app a).hom (((L.localizedIso M hD).hom.app a).hom (L.loc a x))
  rw [L.frob_loc, localizedIso_apply, localizedIso_apply, M.frob_loc]
  exact congrArg (M.loc a) (DeltaRing.map_frobenius _ (L.integral_delta M hD a) x)

/-- The changes of localized diagrams satisfy the cocycle identity. -/
theorem localizedIso_trans (P : LaurentChart T D) (hD : D.IsCechAlexander) :
    L.localizedIso M hD ≪≫ M.localizedIso P hD = L.localizedIso P hD := by
  have h : L.integralIso M hD ≪≫ M.integralIso P hD = L.integralIso P hD := by
    apply (L.chartsIso_exists P hD).unique _ (L.integralIso_apply P hD)
    intro a x
    change ((M.integralIso P hD).hom.app a).hom
      (((L.integralIso M hD).hom.app a).hom (L.fromChart a x)) = _
    rw [integralIso_apply, integralIso_apply]
  apply Iso.ext
  refine NatTrans.ext (funext fun a => L.loc_ext (fun x => ?_))
  change ((M.localizedIso P hD).hom.app a).hom
    (((L.localizedIso M hD).hom.app a).hom (L.loc a x)) =
      ((L.localizedIso P hD).hom.app a).hom (L.loc a x)
  rw [localizedIso_apply, localizedIso_apply, localizedIso_apply]
  exact congrArg (P.loc a) (congrArg (fun i => (i.hom.app a).hom x) h)

end Localization

end Masullo.ADIV.PrimeComparison.LaurentChart
