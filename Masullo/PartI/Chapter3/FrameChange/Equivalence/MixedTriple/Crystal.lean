module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.CrystalEvaluation

/-! Complete I.3.5.7, p. 112. The last restriction of a cartesian
evaluation is calculated on the completed lift. -/
noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct


local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "j(" R "," p ")" => algebraMap Ah(R) pc(p, Ah(R))

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace MixedTriple

variable (E : MixedTriple F G H p)

open CrystalEvaluation
variable (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
  (T : CanonicalFrameChange F H)

/-- Paper: Complete (I.3.5.7.1)–(I.3.5.7.2), p. 112. Realization of
the three pairwise isomorphisms in one category of crystals. Only
the two modules associated to the last frame need to be identified
over the completed lift. No coherence condition is imposed on the
three crystal isomorphisms. -/
public structure Restrictions (X : QObj F) (K : Type*) [Category* K] where
  Ω : K ⥤ ModuleCat.{0} pc(p, Ah(R))
  Γ : K ⥤ ModuleCat.{0} E.test.B
  ρ : Ω ⋙ extendScalars E.completedRight ≅ Γ
  U : K
  V : K
  W : K
  Z : K
  ia : (extendScalars E.left).obj X.M ≅ Γ.obj U
  ib : (extendScalars E.middle).obj (P.equiv.functor.obj X).M ≅ Γ.obj V
  iw : (extendScalars j(R, p)).obj
    (Q.equiv.functor.obj (P.equiv.functor.obj X)).M ≅ Ω.obj W
  iz : (extendScalars j(R, p)).obj (T.equiv.functor.obj X).M ≅ Ω.obj Z
  ab : V ≅ U
  bc : W ≅ V
  ac : Z ≅ U
  first : (P.tested E.ab).hom.app X ≫ ia.hom = ib.hom ≫ Γ.map ab.hom
  second : (Q.tested E.bc).hom.app (P.equiv.functor.obj X) ≫ ib.hom =
    (atTest ρ E.completedRight_spec iw).hom ≫ Γ.map bc.hom
  direct : (T.tested E.ac).hom.app X ≫ ia.hom =
    (atTest ρ E.completedRight_spec iz).hom ≫ Γ.map ac.hom

/-- Completed third restriction from cartesian evaluation. This uses
neither a basis nor any ordinary diagonal specialization. -/
public theorem rightDescent_of_restrictions {K : Type*} [Category* K]
    (res : ∀ X : QObj F, E.Restrictions P Q T X K) :
    E.RightDescent P Q T := by
  intro X v
  let D := res X
  let W := (Q.equiv.functor.obj (P.equiv.functor.obj X)).M
  let w := gen j(R, p) W v
  have h := CrystalEvaluation.triangle D.ρ E.completedRight_spec D.ia D.ib D.iw D.iz D.ab D.bc D.ac
    ((P.tested E.ab).app X) ((Q.tested E.bc).app (P.equiv.functor.obj X))
    ((T.tested E.ac).app X) D.first D.second D.direct w
  have he : changeScalars E.completedRight E.completedRight_spec W w = gen E.right W v :=
    push_gen _ _ W v
  rw [he] at h
  exact ⟨_, h⟩

end MixedTriple
end Masullo.ADII.Scholze
