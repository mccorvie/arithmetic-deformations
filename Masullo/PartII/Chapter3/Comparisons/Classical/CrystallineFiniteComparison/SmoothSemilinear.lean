module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ModelDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PullbackStep

/-! Evaluating ambient reduction on the extended complex of a smooth lifting. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothSemilinearPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "Tk" n:arg => Situation07MW.crystallineThickening (L n)
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "e" k:arg => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation "a" => Linear.Transition.liftReduction p γ ρ f n
local notation "σ" => Linear.Transition.step p γ ρ f n
local notation "φ" => liftMap ρ f (Ideal.pow_le_pow_right (I := P) (Nat.le_succ (n+1)))

local notation:max "π" k:arg => pullback.snd f
  (Spec.map (CommRingCat.ofHom (RingHom.comp (Ideal.Quotient.mk (P ^ (k+1))) ρ)))
local notation:max "Dr" k:arg r:arg => Functor.comp r (ringsOn (π k))

open Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" k:arg => finiteSite p γ fibre k
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))
local notation "g" => Linear.Transition.stepReduction p γ ρ f n
local notation:max "ho" k:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf (T k))
local notation:max "E" k:arg => Linear.Transition.model (ho k)

local notation "q" => Ideal.Quotient.factorPow P (Nat.le_succ (n+1))
local notation "r" => CommRingCat.Hom.hom
  (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (Linear.Transition.baseStep p γ ρ f n)))

/-- Identification of the two base actions on the entire upper quotient ring. -/
theorem smoothDiagramScalars :
    (e n).toRingHom.comp q = (r).comp (e (n+1)).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun (baseStep_scalars p γ ρ f n) z

variable {C : Type u} [Preorder C] (s : C ⥤ (smoothLifting p γ ρ f n).Y.Opensᵒᵖ)

local notation "P₀" => Functor.comp s (openPDForms (Tk n) (e n))

/-- The comparison on lifted charts, in the scalar coordinates of the
quotient ring and the larger module universe. -/
@[expose] def smoothModelChartIso (hs : ∀ c, IsAffineOpen (s.obj c).unop) :
    largeDiagram (assemble P₀) ≅ modelAmbientDiagram (Tk n) s (e n) :=
  have : IsAffine (T n).S.scheme := (L n).isAffine
  modelChartIso (Tk n) s (e n) hs

variable (t : C ⥤ (smoothLifting p γ ρ f (n+1)).Y.Opensᵒᵖ)
local notation "P₁" => Functor.comp t (openPDForms (Tk (n+1)) (e (n+1)))
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)

/-- The ambient transition on chart diagrams, including the geometric
base change through the rings of global sections. -/
@[expose] def smoothModelDiagramStep
    (i : ∀ c, (s.obj c).unop ≤ (φ) ⁻¹ᵁ (t.obj c).unop) :
    modelAmbientDiagram (Tk (n+1)) t (e (n+1)) ⟶
      (W).mapCochainComplexPlus.obj (modelAmbientDiagram (Tk n) s (e n)) :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  modelDiagramStep σ (Tk n) g s t q (e (n+1)) (e n)
    (fun c => pull_sub (liftReduction_target p γ ρ f n) _ _ (i c))
    (smoothDiagramScalars p γ ρ f n)

/-- A map of open PD complexes acting by the crystalline pullback
induces the actual ambient diagram step under the chart isomorphisms. -/
theorem smoothModelDiagramStep_square
    (i : ∀ c, (s.obj c).unop ≤ (φ) ⁻¹ᵁ (t.obj c).unop)
    (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (ht : ∀ c, IsAffineOpen (t.obj c).unop)
    (u : P₁ ⟶ P₀ ⋙ (ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℕ))
    (hu : ∀ (d : ℕ) (c : C) (x : ((P₁).obj c).X d),
      ((u.app c).f d x) = pullbackAction p γ ρ f n _ _ (i c) d x) :
    (smoothModelChartIso p γ ρ f (n+1) t ht).hom ≫ smoothModelDiagramStep p γ ρ f n s t i =
      largeStep q (assembleStep q u) ≫ (W).mapCochainComplexPlus.map
        (smoothModelChartIso p γ ρ f n s hs).hom := by
  have : IsAffine (T n).S.scheme := (L n).isAffine
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  exact modelDiagramStep_square σ (Tk n) g s t q (e (n+1)) (e n)
    (fun c => pull_sub (liftReduction_target p γ ρ f n) _ _ (i c))
    (smoothDiagramScalars p γ ρ f n) hs ht u hu

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
