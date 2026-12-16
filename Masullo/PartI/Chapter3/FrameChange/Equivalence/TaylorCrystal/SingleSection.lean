module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Single

/-! Complete I.3.5.6.1. The section of evaluation on the completed chart
and its action on generators. -/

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
local notation "V" => S.single C A E

private theorem gen_surjective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (N : ModuleCat.{0} A) : Function.Surjective (gen f N) := by
  let := f.toAlgebra
  intro x
  change B ⊗[A] N at x
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,((extendRestrictScalarsAdj f).unit.app N).hom.map_add _ _⟩
  | tmul b m =>
    obtain ⟨a,rfl⟩ := hf b
    refine ⟨a • m,?_⟩
    change (1 : B) ⊗ₜ[A] (a • m) = f a ⊗ₜ[A] m
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
    rfl

theorem reduce_surjective : Function.Surjective (S.reduce C A E) :=
  gen_surjective (C.project A) (fun x => ⟨C.right A x,RingHom.congr_fun (C.split A) x⟩) M

/-- The generator map from the completed chart to any pair ending in it. -/
@[expose] def place : V →+ S.pairObj B D :=
  (S.singleIso C A E B D).hom.hom.toAddMonoidHom.comp
    ((extendRestrictScalarsAdj (C.right B)).unit.app V).hom.toAddMonoidHom

theorem place_reduce (x : M) :
    S.place C A E B D (S.reduce C A E x) =
      (show S.pairObj B D from S.restrict A E B D (toRight C A B) x) :=
  S.singleIso_gen C A E B D x

theorem place_self_reduce (x : M) :
    S.place C A E A E (S.reduce C A E x) = S.act A E (collapseRight A) x := by
  rw [place_reduce,toRight_self]
  rfl

theorem place_smul (a : C.T.B) (x : V) :
    S.place C A E B D (a • x) =
      C.right B a • S.place C A E B D x := by
  have he : gen (C.right B) V (a • x) = C.right B a • gen (C.right B) V x :=
    ((extendRestrictScalarsAdj (C.right B)).unit.app V).hom.map_smul _ _
  exact (congrArg (S.singleIso C A E B D).hom he).trans
    ((S.singleIso C A E B D).hom.hom.map_smul _ _)

theorem reduce_collapse (x : M) :
    S.reduce C A E (S.act A E (collapseRight A) x) = S.reduce C A E x := by
  let r := collapseRight A
  refine S.fibre_induct A E r (fun x =>
    S.reduce C A E (S.act A E r x) = S.reduce C A E x) ?_ ?_ x
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add]
  · intro b m
    have h : C.project A (r.map b) = C.project A b :=
      (congrArg (C.project A) (RingHom.congr_fun (C.projection A) b).symm).trans
        (RingHom.congr_fun (C.split A) _)
    have hr : r ≫ r = r := collapse_idempotent A
    rw [act_smul,← act_comp,hr,reduce_smul,reduce_smul,h]

theorem reduce_place (x : V) :
    S.reduce C A E (S.place C A E A E x) = x := by
  obtain ⟨m,rfl⟩ := S.reduce_surjective C A E x
  rw [place_self_reduce,reduce_collapse]

theorem place_injective : Function.Injective (S.place C A E A E) :=
  Function.LeftInverse.injective (S.reduce_place C A E)

end Masullo.ADII.Scholze.TaylorCrystal.System
