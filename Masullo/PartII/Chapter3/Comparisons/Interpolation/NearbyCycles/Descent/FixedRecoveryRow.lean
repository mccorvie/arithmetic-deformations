module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoverySections
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Additive
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCochains

/-! Complete II.3.8.4.1. The row of an injective sheaf on perfect
tests is an exact augmented complex on the perfected Čech terms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology PrimeComparison
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)

open Coherent Reflection ArcResolution

/-- The perfected universal terms, in the indexing category of presheaves. -/
@[expose] public def simplices : SimplexCategory ⥤ (𝒫)ᵒᵖᵒᵖ :=
  chart D ⋙ reflect (p := p) R he ⋙ opOp _

variable (A : (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})

local notation "U" => ObjectProperty.ι (Reflection.tests p R)

private def value (a : SimplexCategory) :
    ((U) ⋙ Global.freeTerm D a ⟶ opOp 𝒫 ⋙ A) ≃+ A.obj ((simplices he D).obj a) :=
  (((adjunction (p := p) R he).whiskerLeft AddCommGrpCat.{u+1}).homAddEquiv
    (Global.freeTerm D a) (opOp 𝒫 ⋙ A)).trans (Global.yoneda D a _)

private def values :
    (Global.freeRows ((U) ⋙ vertices D)).left.rightOp ⋙ preadditiveYoneda.obj (opOp 𝒫 ⋙ A) ≅
      simplices he D ⋙ A :=
  NatIso.ofComponents (fun a ↦ (value he D A a).toAddCommGrpIso) (by
    intro a b θ
    apply ConcreteCategory.hom_ext
    intro f
    let r := (adjunction (p := p) R he).whiskerLeft AddCommGrpCat.{u+1}
    have h := r.homEquiv_naturality_left ((Global.freeRows (vertices D)).left.map θ.op)
      (show (U) ⋙ Global.freeTerm D a ⟶ opOp 𝒫 ⋙ A from f)
    exact (congrArg (Global.yoneda D b _) h).trans (Global.yoneda_simplex D _ θ _))

private theorem compute (a : SimplexCategory)
    (f : (U) ⋙ Global.freeTerm D a ⟶ opOp 𝒫 ⋙ A) :
    value he D A a f =
      f.app ((reflect (p := p) R he).obj ((chart D).obj a))
        ((Global.freeTerm D a).map ((adjunction (p := p) R he).unit.app
          ((chart D).obj a)) (Global.generator D a)) := by
  let r := (adjunction (p := p) R he).whiskerLeft AddCommGrpCat.{u+1}
  let B := reflect (p := p) R he ⋙ opOp 𝒫 ⋙ A
  let g := r.homEquiv (Global.freeTerm D a) (opOp 𝒫 ⋙ A) f
  have h := Global.yoneda_value D a B g _ (universalTuple D a)
  rw [represent_id, B.map_id, ConcreteCategory.id_apply] at h
  refine h.symm.trans ?_
  unfold g
  erw [Adjunction.homEquiv_unit, NatTrans.comp_app, ConcreteCategory.comp_apply]

private theorem evaluate (a : SimplexCategory) (x : limit (C := AddCommGrpCat.{u+1}) A) :
    value he D A a
      ((Global.freeRows ((U) ⋙ vertices D)).hom.app (op a) ≫ globalEquiv A x) =
      limit.π A ((simplices he D).obj a) x := by
  rw [compute]
  let X := (reflect (p := p) R he).obj ((chart D).obj a)
  apply Eq.trans _ (globalEquiv_apply A x X)
  erw [NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- The augmentation by the actual projection is a quasi-isomorphism.
Here the injectivity condition is on the underlying presheaf and is
automatic for injective sheaves. -/
public theorem row [Injective (opOp 𝒫 ⋙ A)]
    (f : (CochainComplex.single₀ _).obj (limit A) ⟶
      (alternatingCofaceMapComplex _).obj (simplices he D ⋙ A))
    (hf : f.f 0 = limit.π A ((simplices he D).obj ⦋0⦌)) : QuasiIso f := by
  apply ArcResolution.cochains (opOp 𝒫 ⋙ A) (Global.freeRows ((U) ⋙ vertices D))
    (perfectResolution D he).quasiIso (globalEquiv A).toAddCommGrpIso (values he D A) f
  rw [hf]
  exact ConcreteCategory.hom_ext _ _ fun x ↦ (evaluate he D A ⦋0⦌ x).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
