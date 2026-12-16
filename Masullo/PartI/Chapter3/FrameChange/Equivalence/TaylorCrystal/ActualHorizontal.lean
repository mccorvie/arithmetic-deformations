module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.OverlapDerivative
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange

/-! Complete I.3.5.7. Jackson operators on the rational overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

private theorem normalize_derivation {C : Type} [CommRing C] {a : Algebra ℤ C}
    (δ : @Derivation ℤ C C _ _ _ a (Semiring.toModule) (AddCommGroup.toIntModule C)) :
    ∃ δ' : @Derivation ℤ C C _ _ _ (Ring.toIntAlgebra C) _ _, ∀ x, δ x = δ' x := by
  cases Subsingleton.elim (Ring.toIntAlgebra C) a
  exact ⟨δ,fun _ => rfl⟩

private theorem tensor_family_change {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (M : ModuleCat.{0} A)
    (k : B →ₐ[A] C) (r : A →+* C) (hr : r = algebraMap A C)
    (hk : k.toRingHom.comp (algebraMap A B) = r) :
    ∃ u : B ⊗[A] M →+ (extendScalars r).obj M,
      (∀ x, u x = (tensorIso r hr M).hom (k.toLinearMap.rTensor M x)) ∧
      (∀ b x, u (b • x) = k b • u x) ∧
      (∀ v, u ((1 : B) ⊗ₜ[A] v) = gen r M v) := by
  let g := moved (algebraMap A B) k.toRingHom hk M
  let e := (tensorIso (algebraMap A B) rfl M).hom
  refine ⟨g.comp e.hom.toAddMonoidHom,tensor_change M rfl hr k hk,?_,?_⟩
  · intro b x
    change g (e (b • x)) = k b • g (e x)
    rw [map_smul]
    exact moved_scalar _ _ _ _ _ _
  · intro v
    change g (e _) = _
    rw [tensorIso_gen]
    exact moved_gen _ _ _ _ _

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  (X : QObj F) (D : MixedTriple F F G p) (H : Chart G p)
  (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj
local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

private theorem ordinary_tangent (m : ℕ) (j : Fin e) :
    ∃ δ : @Derivation ℤ C(R,m,p) C(R,m,p) _ _ _ (Ring.toIntAlgebra _) _ _,
      (∀ x, δ (D.openAlg m x) = D.openAlg m (precPartial G m j x)) ∧
      (∀ z, ∃ w, δ (ι(R,m,p) z) = ι(R,m,p) w) := by
  obtain ⟨δ₀,hd,hi⟩ := overlap_derivative G D m j
  obtain ⟨δ,hδ₀⟩ := normalize_derivation δ₀
  exact ⟨δ,fun x => (hδ₀ _).symm.trans (hd x),fun z =>
    (hi z).imp fun _ h => (hδ₀ _).symm.trans h⟩

private theorem overlap_tangent (m : ℕ) (j : Fin e)
    (hp : (LogData.map (finiteLog R m) (D.openAlg m).toRingHom).h =
      B.diagonal m (B.test.q - 1)) :
    ∃ δ : @Derivation ℤ C(R,m,p) C(R,m,p) _ _ _ (Ring.toIntAlgebra _) _ _,
      (pairTotal B (B.diagonal m) (D.openAlg m).toRingHom j hp).d =
        (Tangent.after (B.diagonal m) δ).d := by
  let k := (D.openAlg m).toRingHom
  have hk : k.comp (precMap R m) = r(R,m,p) := RingHom.ext (D.openAlg m).commutes
  obtain ⟨hl,hr,_,hf⟩ := B.diagonal_spec m
  have := noetherian F m p
  have := complete_p p Am(R,m)
  obtain ⟨δ,hd,hi⟩ := ordinary_tangent D m j
  have hδ := pairTotal_eq B (B.diagonal m) k j (L := L(R,m,p)) δ hd hi
    (hl.trans hk.symm) (hr.trans hk.symm) ⟨_,hf⟩ hp
  exact ⟨δ,hδ⟩

theorem overlap_horizontal (m : ℕ) (j : Fin e)
    (x : precTensor R m X.M) (y : V)
    (he : D.overlap m X.M x =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M (η y)) :
    D.overlap m X.M (((precBaseChange F m X).changeFrame G).D j x) =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M
        (η ((system p X).singleD H A E j y)) := by
  let k := (D.openAlg m).toRingHom
  have hk : k.comp (precMap R m) = r(R,m,p) := RingHom.ext (D.openAlg m).commutes
  obtain ⟨hl,hr,_⟩ := B.diagonal_spec m
  have hp : (LogData.map (finiteLog R m) k).h = B.diagonal m (B.test.q - 1) := by
    rw [← mixed_h B,← RingHom.comp_apply,hr,← hk]
    rfl
  obtain ⟨δ,hδ⟩ := overlap_tangent B D m j hp
  obtain ⟨u,hu,hs,hg⟩ := tensor_family_change X.M (D.openAlg m) _ (structure_eq R m p) hk
  exact (hu _).symm.trans (jackson_gen B X D H A E k _ _ j hl hp δ hδ u hs hg hr hk x y
    ((hu x).trans he))

end Masullo.ADII.Scholze.TaylorCrystal
