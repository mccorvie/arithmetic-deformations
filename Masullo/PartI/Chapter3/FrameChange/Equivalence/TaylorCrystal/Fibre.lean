module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairRestriction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Collapse

/-! Complete I.3.5.6.1. The module on the pair and the additive
maps induced by its endomorphisms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (S : System F p) (A : MixedTest G G p)
  (E : MixedTriple F G G p)

@[expose] def fibre : ModuleCat.{0} A.test.B := S.down (includePair A E)

theorem fibre_finite : Module.Finite A.test.B (S.fibre A E) :=
  (mixed_fixed_effective A E S).1

theorem fibre_projective : Module.Projective A.test.B (S.fibre A E) :=
  (mixed_fixed_effective A E S).2.1

@[expose] def act (f : pair A ⟶ pair A) : S.fibre A E →+ S.fibre A E :=
  (S.restrict A E A E f).hom.toAddMonoidHom

theorem act_comp (f g : pair A ⟶ pair A) (x : S.fibre A E) :
    S.act A E (f ≫ g) x = S.act A E g (S.act A E f x) :=
  S.restrict_comp A E A E A E f g x

theorem act_smul (f : pair A ⟶ pair A) (a : A.test.B) (x : S.fibre A E) :
    S.act A E f (a • x) = (show A.test.B from f.map a) • S.act A E f x :=
  (S.restrict A E A E f).hom.map_smul a x

theorem fibre_regular (i : Fin e) :
    IsSMulRegular (S.fibre A E) ((A.test.q-1) * A.right (G.lift.t i)) := by
  have := S.fibre_projective A E
  exact Module.Flat.isSMulRegular_of_isRegular (right_coordinate A i).1

private theorem ext_induct {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    (v : M ⟶ (restrictScalars r).obj N) (hv : IsIso (extension r v))
    (P : N → Prop) (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ (a : B) m, P (a • (show N from v m))) (y : N) : P y := by
  let := r.toAlgebra
  let : Module A N := Module.compHom _ r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h := (baseChange_iff r v).mpr hv
  obtain ⟨z,rfl⟩ := h.equiv.surjective y
  induction z using TensorProduct.inductionOn with
  | add _ _ hi hj => rw [map_add]; exact ha _ _ hi hj
  | tmul w x => rw [h.equiv_tmul]; exact hm w x

theorem fibre_induct (f : pair A ⟶ pair A) (P : S.fibre A E → Prop)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ (a : A.test.B) m, P (a • S.act A E f m)) (y : S.fibre A E) : P y := by
  exact ext_induct f.map (S.restrict A E A E f) (S.restrict_cartesian A E A E f)
    P ha hm y

end Masullo.ADII.Scholze.TaylorCrystal.System
