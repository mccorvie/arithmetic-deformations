module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Cochains

/-! Normalization of the Habiro nerve and the operators on Taylor
cochains of any cosimplicial diagram of smooth algebras. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

/-- The relative cosimplicial modules before Taylor completion. -/
@[expose] def habiroModules (E : (smoothAlgebras R).FullSubcategory) :
    CosimplicialObject (ModuleCat.{0} Habiro) :=
  nerve F E ⋙ Taylor.underlying

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The common
Jackson derivative is an endomorphism of the cosimplicial modules. -/
def habiroDerivative (E : (smoothAlgebras R).FullSubcategory) (i : Fin d) :
    habiroModules F E ⟶ habiroModules F E where
  app a := ModuleCat.ofHom (nervePartial F E a i)
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x => (simplex_partial F E g i x).symm)

/-- The corresponding dilations on the cosimplicial modules. -/
def habiroDilation (E : (smoothAlgebras R).FullSubcategory) (i : Fin d) :
    habiroModules F E ⟶ habiroModules F E where
  app a := ModuleCat.ofHom (nerveShift F E a i).toLinearMap
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x => (simplex_shift F E g i x).symm)

/-- The common derivatives as chain maps on normalized Habiro cochains. -/
def habiroChainDerivative (E : (smoothAlgebras R).FullSubcategory) (i : Fin d) :
    RelNormalization.complex (habiroModules F E) ⟶ RelNormalization.complex (habiroModules F E) :=
  (RelNormalization.functor Habiro).map (habiroDerivative F E i)

/-- The common dilations as chain maps on normalized Habiro cochains. -/
def habiroChainDilation (E : (smoothAlgebras R).FullSubcategory) (i : Fin d) :
    RelNormalization.complex (habiroModules F E) ⟶ RelNormalization.complex (habiroModules F E) :=
  (RelNormalization.functor Habiro).map (habiroDilation F E i)

/-- The normalized Habiro operators commute, before any Taylor specialization. -/
theorem habiroChainDerivative_commute (E : (smoothAlgebras R).FullSubcategory) (i j : Fin d) :
    habiroChainDerivative F E i ≫ habiroChainDerivative F E j =
      habiroChainDerivative F E j ≫ habiroChainDerivative F E i := by
  unfold habiroChainDerivative
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply NatTrans.ext
  funext a
  exact ModuleCat.hom_ext (LinearMap.ext fun x => nervePartial_commute F E a j i x)

/-- Horizontal functoriality on normalized Habiro cochains. -/
theorem habiroChainDerivative_natural (f : E ⟶ E') (i : Fin d) :
    let g := (RelNormalization.functor Habiro).map (Functor.whiskerRight (nerveMap F f)
      Taylor.underlying)
    habiroChainDerivative F E i ≫ g = g ≫ habiroChainDerivative F E' i := by
  dsimp only [habiroChainDerivative]
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply NatTrans.ext
  funext a
  exact ModuleCat.hom_ext (LinearMap.ext fun x => nerveMap_partial F f a i x)

variable (Y : SimplexCategory ⥤ (smoothAlgebras R).FullSubcategory)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. On an affine
hypercover diagram the normalized connection commutes with *both*
differentials, including the signs in the additive total. -/
def diagramConnection :
    ComplexQConnection F ((Descent.additiveTotal Ah(R)).obj (Y ⋙ normalized F)) :=
  RelNormalization.totalConnection (Y := Y ⋙ taylorFunctor F)
    (fun p q => termConnection F (Y.obj ⦋p⦌) ⦋q⦌) (fun _ => compatible F _)
    (fun _ j q => termConnection_natural F (Y.map (SimplexCategory.δ j)) ⦋q⦌)

/-- The resulting connection on cohomology in the affine diagram model. -/
def diagramCohConnection (j : ℕ) :
    QConnection F (((Descent.additiveTotal Ah(R)).obj (Y ⋙ normalized F)).homology j) :=
  (diagramConnection F Y).homology j

end Masullo.ADII.Scholze.RelativeNerve
