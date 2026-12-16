module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Natural
import Mathlib.RingTheory.TensorProduct.Maps

/-!
ADIV §5.3 and Complete II.3.8.2.1. The target over R = S/pᵐ can be
taken to be ordinary de Rham cochains of the actual base-changed rings.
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

private theorem base_iso (L : CommAlgCat.{u} A) :
    letI := q.toAlgebra
    letI := (r).toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ b : (extC).obj (KaehlerDifferential.deRhamComplex S (s L)) ≅
        KaehlerDifferential.deRhamComplex T (t L),
      ∀ n (x : Fin (n+1) → s L),
        b.hom.f n ((η).app ((KaehlerDifferential.deRhamComplex S (s L)).X n) (wedge S x)) =
          wedge T (fun i => e L (1 ⊗ₜ[S] x i)) := by
  let := q.toAlgebra
  let := (r).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact baseChange q (e L)

private theorem base_square {L M : CommAlgCat.{u} A} (g : L ⟶ M) (x : s L) :
    letI := q.toAlgebra
    letI := (r).toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    e M (1 ⊗ₜ[S] Algebra.TensorProduct.map (AlgHom.id S S) g.hom x) =
      Algebra.TensorProduct.map (AlgHom.id T T) g.hom (e L (1 ⊗ₜ[S] x)) := by
  let := q.toAlgebra
  let := (r).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.cancelBaseChange_tmul]

/-- The scalar change isomorphism for relative de Rham complexes, natural
in the algebra over the original base. -/
public def scalarChangeIso :
    letI := (r).toAlgebra
    (tensorFunctor A S ⋙ formsFunctor S) ⋙ extC ≅ tensorFunctor A T ⋙ formsFunctor T := by
  let := q.toAlgebra
  let := (r).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine NatIso.ofComponents (fun L => (base_iso q L).choose) ?_
  intro L M g
  apply extended_ext q (L := s L)
  intro n x
  let h := Algebra.TensorProduct.map (AlgHom.id S S) g.hom
  let k := Algebra.TensorProduct.map (AlgHom.id T T) g.hom
  let d := (base_iso q M).choose.hom.f n
  let j := (η).app ((KaehlerDifferential.deRhamComplex S (s M)).X n)
  refine (congrArg d (congrArg j (formsMap_wedge h x))).trans ?_
  refine ((base_iso q M).choose_spec n (h ∘ x)).trans ?_
  refine Eq.trans ?_ ((congrArg ((formsMap k).f n) ((base_iso q L).choose_spec n x)).trans
    (formsMap_wedge k _)).symm
  exact congrArg (wedge T) (funext fun i => base_square q g (x i))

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

/-- The ordinary de Rham diagram of the base changes of affine sections
to the finite lifting ring. -/
@[expose] public def finiteForms : DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  letI := ((red m).comp ρ).toAlgebra
  chartRings f ⋙ tensorFunctor A₀ (R m) ⋙ formsFunctor (R m)

/-- Scalar reduction identifies the chart diagrams over the finite ring. -/
public def finiteFormsIso : chartForms p f m ≅ finiteForms p f m := by
  let := (ρ).toAlgebra
  exact Functor.isoWhiskerLeft (chartRings f) (scalarChangeIso (A := A₀) (red m))

variable [Smooth f]

/-- Paper: ADIV 5.3.1, pp. 30–31. Finite comparison with the ordinary
de Rham complex of the base-changed chart, natural in every refinement. -/
public def pdToDeRham : chartPD p f N m ⟶ finiteForms p f m :=
  chartComparison p N f m ≫ (finiteFormsIso p f m).hom

private theorem post_iso {T : Type u} [CommRing T] {U V W : CochainComplex (ModuleCat.{u} T) ℕ}
    (g : U ⟶ V) (b : V ≅ W) (h : QuasiIso g) : QuasiIso (g ≫ b.hom) :=
  (quasiIso_iff_comp_right g b.hom).mpr h

/-- The natural comparison is a quasi-isomorphism on each chart. -/
public theorem pdToDeRham_quasiIso (C : DiagonalChart f) :
    QuasiIso ((pdToDeRham p f N m).app C) :=
  post_iso (affineComparison p N C m) ((finiteFormsIso p f m).app C)
    (affineComparison_quasiIso p N C m)

/-- The chart comparison is followed by ordinary base change. -/
public theorem pdToDeRham_eq :
    pdToDeRham p f N m = chartComparison p N f m ≫ (finiteFormsIso p f m).hom := by
  rfl

/-- The components of the finite chart identification are scalar change. -/
public theorem finiteFormsIso_eq (C : DiagonalChart f) :
    letI := (ρ).toAlgebra
    (finiteFormsIso p f m).hom.app C =
      (scalarChangeIso (A := A₀) (red m)).hom.app ((chartRings f).obj C) := by
  rfl

end

section BaseValue

variable {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] (q : S →+* T)
local notation "E" => ModuleCat.extendScalars q
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)
local notation "extC" => Functor.mapHomologicalComplex E (ComplexShape.up ℕ)
local notation "r" => RingHom.comp q (algebraMap A S)
local notation:max "s" X:arg => TensorProduct A S X
local notation:max "t" X:arg => TensorProduct A T X
local notation:max "e" X:arg => Algebra.TensorProduct.cancelBaseChange A S T T X

/-- Reduction of an ordered wedge along the tensor product base change. -/
public theorem scalarChangeIso_wedge (L : CommAlgCat.{u} A) (n : ℕ) (x : Fin (n+1) → s L) :
    letI := q.toAlgebra
    letI := (r).toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ((scalarChangeIso (A := A) q).hom.app L).f n
      ((η).app ((KaehlerDifferential.deRhamComplex S (s L)).X n) (wedge S x)) =
      wedge T (fun i => e L (1 ⊗ₜ[S] x i)) := by
  let := q.toAlgebra
  let := (r).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (base_iso q L).choose_spec n x

end BaseValue

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
