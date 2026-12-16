module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RightMap
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FibreConnection

/-! Complete I.3.5.6.1. Evaluation at the completed second chart and
the extension isomorphism for any mixed pair ending in this chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (S : System F p) (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  (B : MixedTest H G p) (D : MixedTriple F H G p)

local notation "M" => S.fibre A E

/-- Project to the completed chart along the repeated diagonal. -/
@[expose] def single : ModuleCat.{0} C.T.B := (extendScalars (C.project A)).obj M

theorem single_finite : Module.Finite C.T.B (S.single C A E) := by
  let := (C.project A).toAlgebra
  have := S.fibre_finite A E
  exact inferInstanceAs (Module.Finite C.T.B (C.T.B ⊗[A.test.B] M))

theorem single_projective : Module.Projective C.T.B (S.single C A E) := by
  let := (C.project A).toAlgebra
  have := S.fibre_projective A E
  exact inferInstanceAs (Module.Projective C.T.B (C.T.B ⊗[A.test.B] M))

@[expose] def pairObj : ModuleCat.{0} B.test.B := S.down (includePair B D)

/-- The comparison from the single evaluation extended to the mixed pair. -/
def singleIso :
    (extendScalars (C.right B)).obj (S.single C A E) ≅ S.pairObj B D :=
  let f := toRight C A B
  letI := S.restrict_cartesian A E B D f
  let w := asIso (extension f.map (S.restrict A E B D f))
  ((extendScalarsComp (C.project A) (C.right B)).app M).symm ≪≫ w

@[expose] def reduce : M →+ S.single C A E :=
  ((extendRestrictScalarsAdj (C.project A)).unit.app M).hom.toAddMonoidHom

theorem reduce_smul (c : A.test.B) (x : M) :
    S.reduce C A E (c • x) = C.project A c • S.reduce C A E x :=
  ((extendRestrictScalarsAdj (C.project A)).unit.app M).hom.map_smul c x

theorem singleIso_gen (x : M) :
    (S.singleIso C A E B D).hom (gen (C.right B) _ (S.reduce C A E x)) =
      (show S.down (includePair B D) from S.restrict A E B D (toRight C A B) x) := by
  let e := (extendScalarsComp (C.project A) (C.right B)).app M
  have he : e.hom (gen ((C.right B).comp (C.project A)) M x) =
      gen (C.right B) _ (S.reduce C A E x) :=
    extendScalarsComp_hom_app_one_tmul _ _ _ _
  have h : e.inv (gen (C.right B) _ (gen (C.project A) M x)) =
      gen ((C.right B).comp (C.project A)) M x := by
    erw [← he,← ModuleCat.comp_apply,e.hom_inv_id]
    rfl
  exact (congrArg (extension (toRight C A B).map (S.restrict A E B D (toRight C A B))) h).trans
    (extension_gen _ _ _)

end Masullo.ADII.Scholze.TaylorCrystal.System
