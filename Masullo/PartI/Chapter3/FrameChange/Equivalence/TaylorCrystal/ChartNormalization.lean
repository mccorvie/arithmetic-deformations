module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MixedIso
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Normalized
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SpecialUnique

/-! Complete I.3.5.7. Normalize the second chart using the actual
Taylor comparison on the mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F) (B : MixedTest F G p)
  (D : MixedTriple F F G p) (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
local notation "π" => Ideal.Quotient.mk C.T.J

/-- The chart identification can be chosen to give precisely the mixed
comparison on the ordinary special diagonal, on every element. -/
theorem exists_normalized :
    ∃ (t : B.test.B →+* C.T.B ⧸ C.T.J)
      (ht : t.comp B.left = (π).comp C.a)
      (f : (system p X).single C A E ≅ (extendScalars C.a).obj X.M),
      t.comp (C.right B) = π ∧
      ∀ v : (system p X).single C A E,
        changeScalars π rfl X.M (f.hom v) =
          changeScalars t ht X.M ((mixedIso X B D C A E).hom (gen (C.right B) _ v)) := by
  have := C.noeth
  have := X.finite
  have := X.projective
  have := (system p X).single_finite C A E
  have := (system p X).single_projective C A E
  obtain ⟨t,ht,ht'⟩ := C.special_diagonal B
  have he : t.comp (C.right B) = π := by
    apply C.fibre_ext
    rw [RingHom.comp_assoc,(C.right_spec B).2,ht']
  obtain ⟨f,hf⟩ := normalized_lift C.a C.T.J C.ideal_jacobson t he ht (mixedIso X B D C A E)
  exact ⟨t,ht,f,he,hf⟩

end Masullo.ADII.Scholze.TaylorCrystal
