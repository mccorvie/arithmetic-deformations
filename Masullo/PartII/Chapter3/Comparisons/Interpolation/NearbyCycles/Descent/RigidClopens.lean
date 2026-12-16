module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportDescent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations

/-! Complete II.3.8.4.1, p. 211. Rigidity of locally constant functions
under reduction of integral algebras over a complete ring. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidClopens
open CategoryTheory PrimeSpectrum PrismTilt
universe u v

/-- Reduction modulo p preserves idempotents bijectively on every integral algebra. -/
@[expose] public def Good (p : ℕ) (R : CommRingCat.{u}) : Prop :=
  ∀ (S : Type u) [CommRing S] (f : R →+* S), f.IsIntegral →
    Function.Bijective (fun z : {z : S // IsIdempotentElem z} ↦
      (⟨Ideal.Quotient.mk (Ideal.span {(p : S)}) z.val,
        z.property.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))⟩ :
        {w : S ⧸ Ideal.span {(p : S)} // IsIdempotentElem w}))

/-- The idempotent lifting criterion passes up integral towers. -/
public theorem good_of_integral (p : ℕ) {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : f.hom.IsIntegral) (hR : Good p R) : Good p S :=
  fun T _ g hg ↦ hR T (g.comp f.hom) (RingHom.IsIntegral.trans _ _ hf hg)

private theorem good_complete (p : ℕ) (R : CommRingCat.{u})
    [IsAdicComplete (Ideal.span {(p : R)}) R] : Good p R := by
  intro S _ f hf
  let := f.toAlgebra
  let : Algebra.IsIntegral R S := ⟨hf⟩
  have HH : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.IsIntegral R T],
      InducesBijectionOnIdempotents ((Ideal.span {(p : R)}).map (algebraMap R T)) :=
    ((henselianPair_tfae.{u,u} R (Ideal.span {(p : R)})).out 1 4).mp
      (henselianPair_of_henselianRing _ _)
  have h := HH S
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

/-- The p-adic completion satisfies the idempotent lifting criterion. -/
public theorem good_completion (p : ℕ) (R : CommRingCat.{u}) :
    Good p ((LiftConstants.completion p).obj R) :=
  @good_complete p _ (LiftConstants.complete p R)

section
variable {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    (h : Function.Bijective (fun z : {z : A // IsIdempotentElem z} ↦
      (⟨g z.val, z.property.map g⟩ : {w : B // IsIdempotentElem w})))
include h

private theorem ring_functions (K : Type v) [CommRing K] :
    Function.Bijective (LocallyConstant.comap (Sharp.pull g) (Z := K)) := by
  let e := Equiv.ofBijective _ h
  let E := clopensOfMultiplicativeEquiv e g.toMonoidHom (fun _ ↦ rfl)
  have he : ∀ s, ∀ y : PrimeSpectrum B, y ∈ E s ↔ comap g y ∈ s := by
    intro s y
    obtain ⟨x, rfl⟩ := isIdempotentElemEquivClopens.surjective s
    dsimp only [E]
    rw [clopensOfMultiplicativeEquiv_apply]
    exact Iff.rfl
  have eq : LocallyConstant.comap (Sharp.pull g) (Z := K) = ⇑(constantsEquiv E K) := by
    funext f
    ext y
    symm
    rw [constantsEquiv_apply_iff, he]
    rfl
  rw [eq]
  exact (constantsEquiv E K).bijective

private theorem functions (L : Type v) [AddCommGroup L] :
    Function.Bijective (LocallyConstant.comap (Sharp.pull g) (Z := L)) := by
  classical
  let i : L → L → ℤ := fun x y ↦ if x = y then 1 else 0
  have hi : Function.Injective i := by
    intro x y hxy
    by_contra hne
    have he := congrFun hxy y
    simp only [i, ite_eq_right hne, ite_true, zero_ne_one] at he
  let j := Function.invFun i
  have hj : Function.LeftInverse j i := Function.leftInverse_invFun hi
  have hb := ring_functions g h (L → ℤ)
  constructor
  · intro a b hab
    have he : a.map i = b.map i := hb.injective (congrArg (LocallyConstant.map i) hab)
    exact DFunLike.ext _ _ fun x ↦ hi (DFunLike.congr_fun he x)
  · intro a
    obtain ⟨b, hb⟩ := hb.surjective (a.map i)
    refine ⟨b.map j, ?_⟩
    ext x
    exact (congrArg j (DFunLike.congr_fun hb x)).trans (hj (a x))

end

/-- Reduction gives an isomorphism on locally constant additive sections. -/
public theorem iso_functions (p : ℕ) (R : CommRingCat.{u}) (h : Good p R)
    (L : Type (u+1)) [AddCommGroup L] :
    IsIso ((Sharp.functions L).map ((ArcSupport.reduction p).app R)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact functions (Ideal.Quotient.mk (Ideal.span {(p : R)}))
    (h R (RingHom.id R) (RingHom.isIntegral_of_surjective _ (fun x ↦ ⟨x, rfl⟩))) L

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidClopens
