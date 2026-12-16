module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Evaluate
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LiftSpecial
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite

/-! Complete I.3.5.7. Choose an identification of the module on the second
chart with the original module, with prescribed value on the special diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
  (a : A →+* R) {b : R →+* B} {c : A →+* B}
  {M : ModuleCat.{0} A} {N : ModuleCat.{0} R}

/-- Lift a prescribed comparison at the special diagonal. The two maps
from A to B can differ in positive h-degree. -/
theorem normalized_lift [IsNoetherianRing R]
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite R N] [Module.Projective R N]
    (I : Ideal R) (hI : I ≤ Ring.jacobson R)
    (t : B →+* R ⧸ I) (hb : t.comp b = Ideal.Quotient.mk I)
    (hc : t.comp c = (Ideal.Quotient.mk I).comp a)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M) :
    ∃ f : N ≅ (extendScalars a).obj M, ∀ v : N,
      changeScalars (Ideal.Quotient.mk I) rfl M (f.hom v) =
        changeScalars t hc M (e.hom (gen b N v)) := by
  let := a.toAlgebra
  have : Module.Finite R ((extendScalars a).obj M) :=
    inferInstanceAs (Module.Finite R (R ⊗[A] M))
  have : Module.Projective R ((extendScalars a).obj M) :=
    inferInstanceAs (Module.Projective R (R ⊗[A] M))
  let q := Ideal.Quotient.mk I
  let h := through q (a := a) rfl M
  obtain ⟨f,hf⟩ := lift_special_iso I hI (evaluate t hc hb e ≪≫ h.symm)
  refine ⟨f,fun v => ?_⟩
  have he : (extendScalars q).map f.hom ≫ h.hom = (evaluate t hc hb e).hom := by
    rw [show (extendScalars q).map f.hom = _ from hf]
    exact (Category.assoc _ h.inv h.hom).trans (by rw [Iso.inv_hom_id,Category.comp_id])
  rw [← evaluate_gen t hc hb e v,← he]
  exact (through_apply q (a := a) rfl M (f.hom v)).symm

end Masullo.ADII.Scholze.TaylorCrystal
