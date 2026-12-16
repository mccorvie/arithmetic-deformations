module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TruncatedTangent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Ambient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian

/-! Complete I.3.5.7. Dual numbers, p-adic completion and inversion of p. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti TrivSqZeroExt MixedTest
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "V(" B ")" => TrivSqZeroExt B B
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Apply a ring map to both components. -/
@[expose] def tangentMap (f : A →+* B) : V(A) →+* V(B) where
  toFun x := (f x.fst, f x.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul f _ _) ?_
    change f (x * y).snd = _ • _ + MulOpposite.op _ • _
    rw [snd_mul,op_smul_eq_smul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

private theorem complete_tangent (p : ℕ) (A : Type) [CommRing A] [IsNoetherianRing A]
    [IsAdicComplete (pI(p,A)) A] : IsAdicComplete (pI(p,V(A))) V(A) := by
  let h : (A × A) →ₗ[A] V(A) :=
    { toFun := fun x => (x.1,x.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite A V(A) := Module.Finite.of_surjective h fun x => ⟨(x.fst,x.snd),rfl⟩
  have hx : IsAdicComplete ((pI(p,A)).map (algebraMap A V(A))) V(A) :=
    (IsAdicComplete.map_algebraMap_iff (pI(p,A)) V(A)).mpr
      (IsAdicComplete.of_finite (pI(p,A)) _)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hx

/-- An integral tangent section on the dense subring extends to the completion. -/
theorem tangent_completion (p : ℕ) [IsNoetherianRing pc(p,A)] (f : A →+* V(pc(p,A)))
    (hf : ∀ x, (f x).fst = algebraMap A pc(p,A) x) :
    ∃ g : pc(p,A) →+* V(pc(p,A)), (∀ y, (g y).fst = y) ∧
      g.comp (algebraMap A pc(p,A)) = f := by
  have := complete_p p A
  have := complete_tangent p pc(p,A)
  have hc : (pI(p,A)).map f ≤ pI(p,V(pc(p,A))) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  let g := AdicCompletion.liftOfComplete f hc
  have he : g.comp (algebraMap A pc(p,A)) = f :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f hc)
  refine ⟨g,?_,he⟩
  have e : (fstHom pc(p,A) pc(p,A) pc(p,A)).toRingHom.comp g = RingHom.id _ := by
    apply AdicCompletion.ringHom_ext (J := pI(p,pc(p,A))) (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    · rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    rw [RingHom.comp_assoc,he]
    exact RingHom.ext hf
  exact RingHom.congr_fun e

/-- The tangent on the localization restricts to the prescribed integral tangent. -/
theorem tangent_away [Algebra B C] (p : ℕ) [IsLocalization.Away (p : B) C] (f : B →+* V(B))
    (hf : ∀ y, (f y).fst = y) :
    ∃ g : C →+* V(C), (∀ z, (g z).fst = z) ∧
      g.comp (algebraMap B C) = (tangentMap (algebraMap B C)).comp f := by
  let u := (tangentMap (algebraMap B C)).comp f
  have hu : ∀ x, (u x).fst = algebraMap B C x := fun x => congrArg (algebraMap B C) (hf x)
  have hp : IsUnit (u (p : B)) := by
    rw [isUnit_iff_isUnit_fst,hu]
    exact IsLocalization.Away.algebraMap_isUnit _
  let g : C →+* V(C) := IsLocalization.Away.lift _ hp
  have he : g.comp (algebraMap B C) = u :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq («S» := C) _ hp x
  refine ⟨g,?_,he⟩
  have e : (fstHom C C C).toRingHom.comp g = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : B))
    rw [RingHom.comp_assoc,he]
    exact RingHom.ext hu
  exact RingHom.congr_fun e

end Masullo.ADII.Scholze.TaylorCrystal
