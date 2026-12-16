module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Precision
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseChange
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Sections
import Mathlib.RingTheory.TensorProduct.Maps

/-!
Reduction of ordinary de Rham cochains, before and after assembly of diagrams.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline HomologicalComplex
open scoped TensorProduct

universe u

section Base

variable {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] (q : S →+* T)
local notation "E" => ModuleCat.extendScalars q
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)
local notation "extC" => Functor.mapHomologicalComplex E (ComplexShape.up ℕ)
local notation "r" => RingHom.comp q (algebraMap A S)
local notation:max "s" X:arg => TensorProduct A S X
local notation:max "t" X:arg => TensorProduct A T X
local notation:max "e" X:arg => Algebra.TensorProduct.cancelBaseChange A S T T X

local notation:max "forms" T:arg => tensorFunctor A T ⋙ formsFunctor T
local notation:max "res" g:arg => Functor.mapHomologicalComplex (ModuleCat.restrictScalars g) (ComplexShape.up ℕ)

/-- The semilinear map of ordinary de Rham cochains attached to a base
change, before passage to chart sections. -/
@[expose] public def formsReduction :
    letI := (r).toAlgebra
    forms S ⟶ forms T ⋙ res q := by
  let := (r).toAlgebra
  exact Functor.whiskerLeft (forms S)
    ((ModuleCat.extendRestrictScalarsAdj q).unit.mapHomologicalComplex _) ≫
    Functor.whiskerRight (scalarChangeIso (A := A) q).hom (res q)

/-- Reduction of an ordered wedge along the tensor product base change. -/
public theorem scalar_wedge (L : CommAlgCat.{u} A) (n : ℕ) (x : Fin (n+1) → s L) :
    letI := q.toAlgebra
    letI := (r).toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ((formsReduction (A := A) q).app L).f n (wedge S x) =
      wedge T (fun i => e L (1 ⊗ₜ[S] x i)) := by
  let := q.toAlgebra
  let := (r).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact scalarChangeIso_wedge q L n x

variable {V : Type u} [CommRing V] (v : T →+* V)
local notation "w" => RingHom.comp v q

private theorem twice_tensor (L : CommAlgCat.{u} A) (x : s L) :
    letI := q.toAlgebra
    letI := (r).toAlgebra
    letI := v.toAlgebra
    letI := (w).toAlgebra
    letI := ((w).comp (algebraMap A S)).toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower A S V := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower A T V := IsScalarTower.of_algebraMap_eq fun _ => rfl
    Algebra.TensorProduct.cancelBaseChange A T V V L (1 ⊗ₜ[T] (e L (1 ⊗ₜ[S] x))) =
      Algebra.TensorProduct.cancelBaseChange A S V V L (1 ⊗ₜ[S] x) := by
  let := q.toAlgebra
  let := (r).toAlgebra
  let := v.toAlgebra
  let := (w).toAlgebra
  let := ((w).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A S V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A T V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl

/-- Successive semilinear maps on differential forms compose. -/
public theorem formsReduction_comp :
    letI := (r).toAlgebra
    letI := ((w).comp (algebraMap A S)).toAlgebra
    formsReduction (A := A) q ≫ Functor.whiskerRight (formsReduction (A := A) v) (res q) =
      formsReduction (A := A) w := by
  let := q.toAlgebra
  let := (r).toAlgebra
  let := v.toAlgebra
  let := (w).toAlgebra
  let := ((w).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A S V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A T V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine NatTrans.ext (funext fun L => ?_)
  apply forms_ext (L := s L)
  intro n x
  exact (congrArg (((formsReduction (A := A) v).app L).f n) (scalar_wedge q L n x)).trans
    ((scalar_wedge v L n _).trans ((congrArg (wedge V) (funext fun i => twice_tensor q v L (x i))).trans
      (scalar_wedge w L n x).symm))

/-- The change-of-base comparison intertwines the ordinary extension
step with the map induced on the de Rham complex by a further base change. -/
public theorem scalarChangeIso_step :
    letI := (r).toAlgebra
    letI := ((w).comp (algebraMap A S)).toAlgebra
    Functor.whiskerLeft (forms S) ((moduleExtensionStep q v).mapHomologicalComplex (.up ℕ)) ≫
      Functor.whiskerRight (scalarChangeIso (A := A) w).hom (res v) =
      (scalarChangeIso (A := A) q).hom ≫ formsReduction (A := A) v := by
  let := (r).toAlgebra
  let := ((w).comp (algebraMap A S)).toAlgebra
  refine NatTrans.ext (funext fun L => ?_)
  apply extended_ext q (L := s L)
  intro n x
  have hh := NatTrans.congr_app (formsReduction_comp (A := A) q v) L
  exact (congrArg (((scalarChangeIso (A := A) w).hom.app L).f n)
    (moduleExtensionStep_apply q v ((KaehlerDifferential.deRhamComplex S (s L)).X n)
      (wedge S x))).trans
    (ConcreteCategory.congr_hom (congrArg (fun a => a.f n) hh.symm) (wedge S x))

end Base

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : Normalization G) (m : ℕ)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)

variable [Smooth f]

section

variable {m n : ℕ}
local notation:max "step" h:arg => Ideal.Quotient.factorPow (pI S) h
local notation:max "res" h:arg => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (step h)) (ComplexShape.up ℕ)

/-- Reduction induced by change of the scalar ring on the ordinary forms
of the base-changed affine chart rings. -/
@[expose] public def finiteFormsStep (h : n ≤ m) :
    finiteForms p f m ⟶ finiteForms p f n ⋙ res h := by
  let := ((red m).comp ρ).toAlgebra
  exact Functor.whiskerLeft (chartRings f) (formsReduction (A := A₀) (step h))

/-- Compatibility of the finite base-change isomorphism with reduction. -/
public theorem finiteFormsIso_reduction (h : n ≤ m) :
    chartFormsStep p h f ≫ Functor.whiskerRight (finiteFormsIso p f n).hom (res h) =
      (finiteFormsIso p f m).hom ≫ finiteFormsStep p f h := by
  let := (ρ).toAlgebra
  refine NatTrans.ext (funext fun E => ?_)
  change (chartFormsStep p h f).app E ≫ (res h).map ((finiteFormsIso p f n).hom.app E) =
    (finiteFormsIso p f m).hom.app E ≫ (finiteFormsStep p f h).app E
  erw [finiteFormsIso_eq p f n E, finiteFormsIso_eq p f m E]
  exact NatTrans.congr_app
    (scalarChangeIso_step (A := A₀) (red m) (step h)) ((chartRings f).obj E)

/-- The actual PD-to-de Rham map commutes with change of precision. -/
public theorem pdToDeRham_reduction (h : n ≤ m) :
    chartPDStep p N h f ≫ Functor.whiskerRight (pdToDeRham p f N n) (res h) =
      pdToDeRham p f N m ≫ finiteFormsStep p f h := by
  rw [pdToDeRham_eq, pdToDeRham_eq]
  erw [Functor.whiskerRight_comp, ← Category.assoc, chartComparison_reduction p N (f := f) h,
    Category.assoc, finiteFormsIso_reduction, Category.assoc]

end

end

open AlgebraicTopology

section Change

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
local notation "P" => C × SimplexCategory
variable {T : Type u} [CommRing T] (q : R →+* T)

local notation "V" => ModuleCat.restrictScalars q
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) V
local notation "res" => Functor.mapHomologicalComplex V (ComplexShape.up ℕ)

/-- Assemble a semilinear map of complexes on a diagram. -/
@[expose] public def assembleStep {K : C ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    {M : C ⥤ CochainComplex (ModuleCat.{u} T) ℕ} (a : K ⟶ M ⋙ res) :
    assemble K ⟶ ((W).mapHomologicalComplex _).obj (assemble M) where
  f n :=
    { app := fun c => (a.app c).f n
      naturality := fun _ _ g => congrArg (fun z => z.f n) (a.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun c => (a.app c).comm i j)

/-- The map induced on the alternating coface complex of a product diagram
by restriction of scalars. -/
@[expose] public def simplexStep {D : P ⥤ ModuleCat.{u} R}
    {D' : P ⥤ ModuleCat.{u} T} (a : D ⟶ D' ⋙ V) :
    simplexComplex.obj D ⟶ ((W).mapHomologicalComplex _).obj (simplexComplex.obj D') :=
  simplexComplex.map a ≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso W).inv.app
      (Functor.curry.obj D').flip

end Change

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
