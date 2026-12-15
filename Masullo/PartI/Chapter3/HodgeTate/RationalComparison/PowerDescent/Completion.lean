module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Descent
public import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Precision
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
ADII v1, Lemma 10.4.1, pp. 35–36 and Theorem 10.5.1, pp. 37–38.
Complete, Theorem I.3.1.3.1, pp. 76–77, lines 5625–5636, 5694–5703.

The same cochain comparison after factorial completion and reduction.
No commutation of localization with an infinite inverse limit is needed.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open CategoryTheory AlgebraicTopology
open _root_.Masullo.ADII.Affine
open scoped TensorProduct Simplicial

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "U[" A "," W "," n "]" => (ToricPresentation.blocks (stage A W) n)
local notation "D[" A "," W "," m "]" => (chart V[m] A W (algebraMap S K (cycl m)))
local notation "Branch[" ν "," m "," e "]" =>
  ((e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
    (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))
local notation "Alt[" m "]" => (alternatingCofaceMapComplex (ModuleCat V[m]))
local notation "L[" U "," ν "]" => (Masullo.System.limit (ToricPresentation.GνSystem U ν))

variable (ν : Enlargement) {m : ℕ} [NeZero m]
private theorem baseChange_isIso {R T M N : Type} [CommRing R] [CommRing T]
    [Algebra R T] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Bijective (f.baseChange T)) :
    IsIso ((ModuleCat.extendScalars (algebraMap R T)).map (ModuleCat.ofHom f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (@LinearMap.baseChange R T M N _ _ (algebraMap R T).toAlgebra _ _ _ _ f)
  rw [toAlgebra_algebraMap]
  exact hf

section Maps

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

private def completeAlg : U.enlarged ν →ₐ[S] L[U,ν] where
  toRingHom := (U.GνSystem ν).of
  commutes' _ := rfl

private def limitBlock {n l : ℕ} (f : Fin (n+1) → Fin (l+1)) :
    L[U.blocks n,ν] →ₐ[S] L[U.blocks l,ν] where
  toRingHom := ToricPresentation.enlargedEnvelopeRingHom (blockPresentationMap U f)
    (blockPresentationMap_J U f) ν
  commutes' c := by
    have h (k : ℕ) : algebraMap Habiro ((U.blocks k).enlargedEnvelope ν) (algebraMap S Habiro c) =
        (U.blocks k |>.GνSystem ν).of (algebraMap S ((U.blocks k).enlarged ν) c) :=
      habiroSystem.map_of _ _ id monotone_id _ c
    have he := ToricPresentation.enlargedEnvelopeRingHom_commutes (blockPresentationMap U f)
      (blockPresentationMap_J U f) ν (algebraMap S Habiro c)
    rw [h, h] at he
    exact he

/-- Map between completed local terms, induced by the genuine map of limits. -/
def completedBlock (m : ℕ) [NeZero m] {n l : ℕ} (f : Fin (n+1) → Fin (l+1)) :
    V[m] ⊗[S] L[U.blocks n,ν] →ₐ[V[m]] V[m] ⊗[S] L[U.blocks l,ν] :=
  Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) (limitBlock ν U f)

/-- On tensors, the right factor is acted on by the original `cech` map. -/
theorem completedBlock_tmul {a b : SimplexCategory} (f : a ⟶ b)
    (v : V[m]) (x : L[U.blocks a.len,ν]) :
    completedBlock ν U m f.toOrderHom (v ⊗ₜ[S] x) =
      v ⊗ₜ[S] (show L[U.blocks b.len,ν] from ((cech (enlargedData ν) U).map f).hom x) := by
  rfl

/-- Localized completion in one degree. -/
def completion (m : ℕ) [NeZero m] :
    V[m] ⊗[S] U.enlarged ν →ₐ[V[m]] V[m] ⊗[S] L[U,ν] :=
  Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) (completeAlg ν U)

/-- Completing a pure tensor sends its right factor to the compatible family. -/
theorem completion_tmul (v : V[m]) (x : U.enlarged ν) :
    completion ν U m (v ⊗ₜ[S] x) = v ⊗ₜ[S] (U.GνSystem ν).of x := by rfl

private theorem completion_natural {n l : ℕ} (f : Fin (n+1) → Fin (l+1))
    (x : V[m] ⊗[S] (U.blocks n).enlarged ν) :
    completion ν (U.blocks l) m (tensorBlock ν U m f x) =
      completedBlock ν U m f (completion ν (U.blocks n) m x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v y =>
    rw [tensorBlock_tmul, completion_tmul, completion_tmul]
    exact congrArg (fun z : L[U.blocks l,ν] => v ⊗ₜ[S] z)
      ((U.blocks n |>.GνSystem ν).map_of (U.blocks l |>.GνSystem ν)
        (ToricPresentation.enlargedMap (blockPresentationMap U f) (blockPresentationMap_J U f) ν)
        id monotone_id (ToricPresentation.enlargedMap_Gν _ _ _) y).symm

private theorem completion_iso (hm : 1 < m) {s : ℕ} (hs : 1 ≤ s)
    (T : Type) [CommRing T] [Algebra V[m] T] [Algebra S T] [IsScalarTower S V[m] T]
    (ht : algebraMap S T (cycl m ^ s) = 0) :
    IsIso ((ModuleCat.extendScalars (algebraMap V[m] T)).map
      (ModuleCat.ofHom (completion ν U m).toLinearMap)) := by
  apply baseChange_isIso
  exact tensor_bijective T V[m] (cycl m ^ s) ht (completeAlg ν U)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))))
    (enlargedEnvelope_quotient_bijective U ν hm (isCyclOrQInt_cycl m) hs)

end Maps

variable (A : SmoothZ) (W : generatingSets A.obj)

/-- The completed stage in the paper after scalar extension, still with all
its simplex maps. We will compare it only at finite precision. -/
@[expose] def completed (m : ℕ) [NeZero m] : CosimplicialObject (ModuleCat.{0} V[m]) where
  obj a := ModuleCat.of V[m] (V[m] ⊗[S] L[U[A,W,a.len],ν])
  map f := ModuleCat.ofHom (completedBlock ν (stage A W) m f.toOrderHom).toLinearMap
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change V[m] ⊗[S] L[U[A,W,a.len],ν] at x
    change completedBlock ν (stage A W) m (SimplexCategory.Hom.toOrderHom (𝟙 a)) x = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul v x =>
      rw [completedBlock_tmul]
      exact congrArg (fun z : L[U[A,W,a.len],ν] => v ⊗ₜ[S] z)
        (ConcreteCategory.congr_hom ((cech (enlargedData ν) (stage A W)).map_id a) x)
  map_comp {a b c} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change V[m] ⊗[S] L[U[A,W,a.len],ν] at x
    change completedBlock ν (stage A W) m (f ≫ g).toOrderHom x =
      completedBlock ν (stage A W) m g.toOrderHom (completedBlock ν (stage A W) m f.toOrderHom x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul v x =>
      exact congrArg (fun z : L[U[A,W,c.len],ν] => v ⊗ₜ[S] z)
        (ConcreteCategory.congr_hom ((cech (enlargedData ν) (stage A W)).map_comp f g) x)

/-- The completion maps give a cosimplicial morphism. -/
def toCompleted (m : ℕ) [NeZero m] : localized ν A W m ⟶ completed ν A W m where
  app a := ModuleCat.ofHom (completion ν U[A,W,a.len] m).toLinearMap
  naturality _ _ f := ModuleCat.hom_ext
    (LinearMap.ext (completion_natural ν (stage A W) f.toOrderHom))

local notation "F[" g "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars g) (ComplexShape.up ℕ))

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. The canonical comparison to the
completed stage becomes an isomorphism of cochain complexes at every positive
precision, including over the residue field. -/
theorem toCompleted_isIso (hm : 1 < m) {s : ℕ} (hs : 1 ≤ s)
    (T : Type) [CommRing T] [Algebra V[m] T] [Algebra S T] [IsScalarTower S V[m] T]
    (ht : algebraMap S T (cycl m ^ s) = 0) :
    IsIso (F[algebraMap V[m] T].map (Alt[m].map (toCompleted ν A W m))) := by
  exact @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _
    (fun n => completion_iso ν U[A,W,n] hm hs T ht)

local notation "Down[" A "," W "," m "]" =>
  (Functor.obj Alt[m] (PolynomialNerve.modules D[A,W,m]))
local notation "Hat[" ν "," A "," W "," m "]" => (Functor.obj Alt[m] (completed ν A W m))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Chain homotopy
equivalence with the genuine completed stage over any algebra of the local
base in which `t^s` vanishes. The comparison uses the canonical completion map. -/
def completedDescent (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) {s : ℕ} (hs : 1 ≤ s)
    (T : Type) [CommRing T] [Algebra V[m] T] [Algebra S T] [IsScalarTower S V[m] T]
    (ht : algebraMap S T (cycl m ^ s) = 0) :
    HomotopyEquiv (F[algebraMap V[m] T].obj Down[A,W,m])
      (F[algebraMap V[m] T].obj Hat[ν,A,W,m]) := by
  have := toCompleted_isIso ν A W hm hs T ht
  exact (stageBaseChange ν A W hm he (algebraMap V[m] T)).trans
    (HomotopyEquiv.ofIso (asIso (F[algebraMap V[m] T].map (Alt[m].map (toCompleted ν A W m)))))

/-- The cochain map to the completion is already defined before reduction. -/
def stagePullback (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) :
    Down[A,W,m] ⟶ Hat[ν,A,W,m] :=
  (stageDescent ν A W hm he).hom ≫ Alt[m].map (toCompleted ν A W m)

/-- The unreduced map in each degree is substitution followed by completion. -/
theorem stagePullback_f (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) (n : ℕ)
    (x : D[A,W,m].ring n) :
    ((stagePullback ν A W hm he).f n).hom x =
      completion ν U[A,W,n] m (((stageDescent ν A W hm he).hom.f n).hom x) := by rfl

/-- The comparison after base change is the extension of a single cochain map. -/
theorem completedDescent_hom (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) {s : ℕ} (hs : 1 ≤ s)
    (T : Type) [CommRing T] [Algebra V[m] T] [Algebra S T] [IsScalarTower S V[m] T]
    (ht : algebraMap S T (cycl m ^ s) = 0) :
    (completedDescent ν A W hm he hs T ht).hom =
      F[algebraMap V[m] T].map (stagePullback ν A W hm he) := by
  rw [stagePullback, Functor.map_comp, ← stageBaseChange_hom]
  rfl

/-- In particular the quotient comparisons at `s = 1, 2` come from the
same cochain map over the local ring. -/
def completedReduction (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) {s : ℕ} (hs : 1 ≤ s) :
    let g := Ideal.Quotient.mk (Ideal.span {algebraMap S V[m] (cycl m) ^ s})
    HomotopyEquiv (F[g].obj Down[A,W,m]) (F[g].obj Hat[ν,A,W,m]) :=
  completedDescent ν A W hm he hs (V[m] ⧸ Ideal.span {algebraMap S V[m] (cycl m) ^ s}) (by
    rw [IsScalarTower.algebraMap_apply S V[m], map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Quasi-isomorphism of the
reduced pullback for every positive power, in particular modulo `t` and `t²`. -/
theorem quasiIso_reducedPullback (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e]) {s : ℕ} (hs : 1 ≤ s) :
    let g := Ideal.Quotient.mk (Ideal.span {algebraMap S V[m] (cycl m) ^ s})
    QuasiIso (F[g].map (stagePullback ν A W hm he)) := by
  let T := V[m] ⧸ Ideal.span {algebraMap S V[m] (cycl m) ^ s}
  have ht : algebraMap S T (cycl m ^ s) = 0 := by
    rw [IsScalarTower.algebraMap_apply S V[m], map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change QuasiIso (F[algebraMap V[m] T].map (stagePullback ν A W hm he))
  rw [← completedDescent_hom ν A W hm he hs T ht]
  exact (completedDescent ν A W hm he hs T ht).quasiIso_hom

end Masullo.ADII.Hab.PowerDescent
