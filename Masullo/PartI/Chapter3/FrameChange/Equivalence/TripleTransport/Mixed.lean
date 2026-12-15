module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TripleTransport
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Comparison

/-! Complete (2026-12-13), (I.3.5.7.1)–(I.3.5.7.2), p. 112. Pull the
three double-envelope comparisons back to a common test. All endpoints
are lifts of the same frame. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.MixedTest

open TauCeti CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b c : Ah(R) →+* T.B}

/-- Specializing the comparison on the double envelope gives the Taylor
isomorphism evaluated directly on the receiving test. -/
theorem specialize_pdTaylorIso (E : MixedTest F F p) (ab : Endpoints T F F a b) :
    E.specialize (Φ := 𝟭 _) (pdTaylorIso E.endpoints) ab = pdTaylorIso ab := by
  obtain ⟨hf, hj, ha, hb⟩ := E.toTest_spec ab
  refine Eq.trans ?_ (pdTaylorIso_pull E.endpoints (E.toTest ab) hf ha hb ab)
  apply Iso.ext
  refine NatTrans.ext (funext fun X => ?_)
  refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
  exact ((E.specialize_gen (Φ := 𝟭 _) (pdTaylorIso E.endpoints) ab (E.toTest ab)
    hf hj ha hb X).1 v).trans
      (pull_gen (E.toTest ab) ha hb (pdTaylorIso E.endpoints) X v).symm

/-- Paper: Complete (I.3.5.7.2), p. 112. The three pairwise comparisons
may be pulled back from independently chosen double envelopes. -/
theorem specialize_pdTaylorIso_cocycle (Eab Ebc Eac : MixedTest F F p)
    (ab : Endpoints T F F a b) (bc : Endpoints T F F b c) (ac : Endpoints T F F a c) :
    Ebc.specialize (Φ := 𝟭 _) (pdTaylorIso Ebc.endpoints) bc ≪≫
      Eab.specialize (Φ := 𝟭 _) (pdTaylorIso Eab.endpoints) ab =
    Eac.specialize (Φ := 𝟭 _) (pdTaylorIso Eac.endpoints) ac := by
  erw [specialize_pdTaylorIso, specialize_pdTaylorIso, specialize_pdTaylorIso]
  exact pdTaylorIso_cocycle ab bc ac

/-- Both dilation identities on the universal double envelope follow
from specialization and the one-step Taylor dilation formula. -/
theorem pdTaylorIso_dilation (E : MixedTest F F p) :
    E.Dilation (Φ := 𝟭 _) (pdTaylorIso E.endpoints) := by
  intro X
  constructor
  · intro i v
    erw [specialize_pdTaylorIso, pdTaylorIso_hom_app, pdTaylorIso_hom_app]
    exact pdTaylorTransport_dilation E.endpoints X i (shift_right E.endpoints i) v
  · intro i v
    erw [specialize_pdTaylorIso]
    have ba : Endpoints E.test F F E.right E.left :=
      ⟨E.endpoints.second, E.endpoints.first,
        fun x => by rw [← neg_sub]; exact neg_mem (E.endpoints.agree x),
        E.endpoints.y, E.endpoints.x⟩
    erw [pdTaylorIso_inv_app _ (shift_right ba i), pdTaylorIso_inv_app _ ba]
    exact pdTaylorTransport_dilation ba X i (shift_right ba i) v

end Masullo.ADII.Scholze.MixedTest
