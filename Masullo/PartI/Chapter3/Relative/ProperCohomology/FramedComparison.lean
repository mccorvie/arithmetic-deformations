module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Reduction
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ChainModel
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Derived
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! ADII 9.3.1 and Complete I.3.5.5.1, pp. 107–108.

Use the total frame to enlarge the common block in the presentation
nerve, keeping the moving labels. The resulting bicomplex has an
exterior direction for the fibre coordinates and a normalized nerve
direction. Its two augmentations over the completed base are

* `Framed.toTotal L`, a quasi-isomorphism by étale lifting and the
  contraction on the special fibre, and
* `Framed.fromNerve E L`, a quasi-isomorphism by the Jackson column
  calculation on a cofinal family of presentations.

`Framed.framedIso` is the resulting isomorphism in the derived category.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The normalized expanded
nerve of a smooth algebra with a relative frame computes its relative
Jackson complex over the completed base. -/
theorem hframe (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj) (hL : L.base = F) :
    Nonempty (DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
      DerivedCategory.Q.obj (L.relComplex.extend emb)) := by
  subst F
  exact ⟨Framed.framedIso E L⟩

open CochainComplex.DerivedExtensionScalars in
/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On the given framed chart,
specializing the comparison identifies the normalized special nerve
with ordinary relative de Rham cochains in the derived category of R. -/
def framedFibreIso (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj) (hL : L.base = F) :
    DerivedCategory.Q.obj (((specialModules F ⋙ normalization R).obj E).extend emb) ≅
      DerivedCategory.Q.obj (((relDeRham R).obj E).extend emb) := by
  subst F
  let D := totalDerivedExtensionScalars.{0,0,0} (constAug R)
  let T := ModuleCat.extendScalars (constAug R)
  let K := (relativeComplex L.base).obj E
  have := relativeComplex_constAug_comparison L.base E
  exact DerivedCategory.Q.mapIso (((emb).extendFunctor _).mapIso
      ((relativeReduction L.base).app E).symm) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso T K emb) ≪≫
    (asIso (D.comparison.app (K.extend emb))).symm ≪≫
    D.functor.mapIso (Framed.framedIso E L) ≪≫ L.derivedReductionIso

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The framed comparison
leaves the rational diagrams and the natural special-fibre zigzag
as the two inputs for the relative chain model. -/
theorem chainModel_of_diagrams (hrat : RationalDiagrams (relativeComplex F))
    (hfibre : ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
        (u : specialModules F ⋙ normalization R ⟶ W) (v : relDeRham R ⟶ W),
        ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E)) :
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
      ProperProjective (relativeComplex F) :=
  chainModel_of_comparisons F hrat hfibre (hframe F)

end Masullo.ADII.Scholze.RelativeTotal
