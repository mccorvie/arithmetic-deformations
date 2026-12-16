module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Site
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Integral evaluation on the Adams diagonals

The maps supplied for each refinement compose strictly by agreement on
the original (unraised) variables. Hence the evaluations of §II.3.7.1
give a comparison before passing to either the derived limit or the
Cartier fibre.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open AlgebraicGeometry CategoryTheory PrimeComparison HomologicalComplex DerivedCategory
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)
    [Smooth f]

local notation "B" => CompletedBase G p

/-- The chosen marked Adams diagonal for each chart. -/
@[expose] public def adamsChart (U : DiagonalChart f) : MarkedDiagram N (envelopeChart f N U) p :=
  (evaluatedDiagonals f N p).choose U

/-- The chart has the joint completion presentation on each simplex. -/
public theorem adamsChart_spec (U : DiagonalChart f) : (adamsChart f N p U).IsAdamsDiagonal :=
  (evaluatedDiagonals f N p).choose_spec.choose U

local notation "D" U:arg => adamsChart f N p U
local notation "hD" U:arg => adamsChart_spec f N p U

section
variable {U V W : DiagonalChart f}

private def sub (i : U ⟶ V) : (D U).algebras ⟶ (D V).algebras :=
  ((evaluatedDiagonals f N p).choose_spec.choose_spec.choose_spec.2 i).choose

private theorem sub_X (i : U ⟶ V) (a : SimplexCategory) (x : Fin (a.len+1) × U.V) :
    ((sub f N p i).app a).hom ((D U).polynomialMap (hD U) a (MvPolynomial.X x)) =
      (D V).polynomialMap (hD V) a (MvPolynomial.X
        (x.1, ⟨chartMap f i x.2.val, (show U.Refines V from leOfHom i).members x.2.val x.2.property⟩)) :=
  ((evaluatedDiagonals f N p).choose_spec.choose_spec.choose_spec.2 i).choose_spec.2 a x

private theorem sub_id (U : DiagonalChart f) : sub f N p (𝟙 U) = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply adams_ext (D U) (D U) (hD U) (hD U) a a (U.envelope_flat a.len N)
  intro x
  refine (sub_X f N p (𝟙 U) a x).trans ?_
  apply congrArg (fun z => (D U).polynomialMap (hD U) a (MvPolynomial.X z))
  refine Prod.ext rfl (Subtype.ext ?_)
  change X.presheaf.map (𝟙 (Opposite.op U.U)) x.2.val = x.2.val
  rw [X.presheaf.map_id]
  rfl

private theorem sub_comp (i : U ⟶ V) (j : V ⟶ W) :
    sub f N p (i ≫ j) = sub f N p i ≫ sub f N p j := by
  apply NatTrans.ext
  funext a
  apply adams_ext (D U) (D W) (hD U) (hD W) a a (W.envelope_flat a.len N)
  intro x
  let y : Fin (a.len+1) × V.V := (x.1, ⟨chartMap f i x.2.val,
    (show U.Refines V from leOfHom i).members x.2.val x.2.property⟩)
  refine (sub_X f N p (i ≫ j) a x).trans (Eq.trans ?_
    ((congrArg ((sub f N p j).app a).hom (sub_X f N p i a x)).trans (sub_X f N p j a y)).symm)
  apply congrArg (fun z => (D W).polynomialMap (hD W) a (MvPolynomial.X z))
  refine Prod.ext rfl (Subtype.ext ?_)
  let b := (show U.Refines V from leOfHom i).subset
  let c := (show V.Refines W from leOfHom j).subset
  change X.presheaf.map ((homOfLE b).op ≫ (homOfLE c).op) x.2.val = _
  rw [X.presheaf.map_comp]
  rfl

end

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The integral diagram
of completed Adams diagonals with the site chart's polynomial structure. -/
@[expose] public def adamsDiagram : DiagonalChart f ⥤ CosimplicialObject (CommAlgCat.{u} B) where
  obj U := (D U).algebras
  map i := ((evaluatedDiagonals f N p).choose_spec.choose_spec.choose_spec.2 i).choose
  map_id U := by exact sub_id f N p U
  map_comp i j := by exact sub_comp f N p i j

/-- The integral abutment model as a module diagram on pairs. -/
@[expose] public def adamsModules :
    DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} B :=
  Functor.uncurry.obj (adamsDiagram f N p) ⋙
    forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)

private def evaluation : resolutionDiagram f N p ⟶ adamsDiagram f N p where
  app U := (evaluatedDiagonals f N p).choose_spec.choose_spec.choose U
  naturality _ _ i :=
    ((evaluatedDiagonals f N p).choose_spec.choose_spec.choose_spec.2 i).choose_spec.1.symm


section

open CategoryTheory.Limits AlgebraicTopology

variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

private theorem derivedDiagram_quasiIso {K L : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
    (α : K ⟶ L) (h : ∀ i, QuasiIso (α.app i)) :
    Nonempty (derivedDiagram K ≅ derivedDiagram L) := by
  let a : diagramComplex K ⟶ diagramComplex L :=
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (α.app i).comm n m) }
  have hq : QuasiIso a := (quasiIso_iff_evaluation _).mpr fun i => h i
  let e := ComplexShape.embeddingUpNat
  have : QuasiIso (extendMap a e) := (quasiIso_extendMap_iff a e).mpr hq
  let c := asIso (Q.map (extendMap a e))
  let b : diagramPlus K ≅ diagramPlus L := Plus.ι.preimageIso c
  exact ⟨((lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙ Plus.ι).mapIso b⟩

private theorem cochains_limit (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    Nonempty (derivedDiagram (Z ⋙ affineCochains R) ≅
      derivedRow (Functor.uncurry.obj Z ⋙
        forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))) := by
  let U := forget₂ (CommAlgCat.{u} R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
  exact derivedDiagram_cofaces (Z ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj U)

end

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Integral substitution on
the unraised coordinates, for every change of the chart and simplex. -/
public theorem adams_substitution {U V : DiagonalChart f} (i : U ⟶ V)
    {a b : SimplexCategory} (θ : a ⟶ b) (x : Fin (a.len+1) × U.V) :
    (adamsModules f N p).map (show (U, a) ⟶ (V, b) from (i, θ)) ((D U).polynomialMap (hD U) a (MvPolynomial.X x)) =
      (D V).polynomialMap (hD V) b (MvPolynomial.X (θ.toOrderHom x.1,
        ⟨chartMap f i x.2.val, (show U.Refines V from leOfHom i).members x.2.val x.2.property⟩)) :=
  (congrArg ((D V).algebras.map θ).hom (sub_X f N p i a x)).trans
    ((hD V).choose_spec.2.2.2.2 θ _)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The derived limits of
the integral Čech–Alexander and Adams diagrams agree on the full chart
and simplex category. This comparison is made before Cartier reduction. -/
public theorem integral_evaluation :
    Nonempty (derivedRow (chartModules f N p) ≅ derivedRow (adamsModules f N p)) := by
  let a := Functor.whiskerRight (evaluation f N p) (affineCochains B)
  have h (U) : QuasiIso (a.app U) :=
    (evaluatedDiagonals f N p).choose_spec.choose_spec.choose_spec.1 U
  exact ⟨(cochains_limit (resolutionDiagram f N p)).some.symm ≪≫
    (derivedDiagram_quasiIso a h).some ≪≫ (cochains_limit (adamsDiagram f N p)).some⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
