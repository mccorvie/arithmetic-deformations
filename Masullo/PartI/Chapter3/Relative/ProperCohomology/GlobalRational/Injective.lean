module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Opens
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Two-open sequences for complexes of
injective module sheaves. Evaluation on a monomorphism is surjective by
the free sheaf adjunction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits Opposite HomologicalComplex
local notation "upZ" => ComplexShape.up ℤ

section Modules

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {B : Type} [CommRing B] [HasSheafify J (ModuleCat.{0} B)]

private lemma free_mono {U V : Type} (f : U ⟶ V) [Mono f] (B : Type) [CommRing B] :
    Mono ((ModuleCat.free B).map f) :=
  (ModuleCat.mono_iff_injective _).mpr (Finsupp.mapDomain_injective
    ((mono_iff_injective f).mp inferInstance))

/-- Restriction along a monomorphism is surjective for an injective
sheaf of modules on the site. -/
theorem injective_epi (F : Sheaf J (ModuleCat.{0} B)) [Injective F]
    {U V : C} (g : U ⟶ V) [Mono g] : Epi (F.obj.map g.op) := by
  let L := (Functor.whiskeringRight Cᵒᵖ _ _).obj (ModuleCat.free B)
  let a := ((ModuleCat.adj B).whiskerRight Cᵒᵖ).comp
    (sheafificationAdjunction J (ModuleCat.{0} B))
  have hm : Mono (L.map (yoneda.map g)) := by
    have h (i : Cᵒᵖ) : Mono ((L.map (yoneda.map g)).app i) :=
      free_mono ((yoneda.map g).app i) B
    exact NatTrans.mono_of_mono_app _
  let p := (presheafToSheaf J (ModuleCat.{0} B)).map (L.map (yoneda.map g))
  have : Mono p := by unfold p; infer_instance
  rw [ModuleCat.epi_iff_surjective]
  intro x
  let e := (a.homEquiv (yoneda.obj U) F).trans yonedaEquiv
  let y := e.symm x
  let z := Injective.factorThru y p
  refine ⟨yonedaEquiv ((a.homEquiv (yoneda.obj V) F) z), ?_⟩
  have h := congrArg yonedaEquiv (a.homEquiv_naturality_left (yoneda.map g) z)
  exact (yonedaEquiv_naturality _ g).trans (h.symm.trans
    ((congrArg e (Injective.comp_factorThru y p)).trans (e.apply_symm_apply x)))

end Modules

section Pullback

variable {D : Type*} [Category* D] [Abelian D]

private theorem complex_pullback {W X Y Z : CochainComplex D ℤ}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∀ i, IsPullback (a.f i) (b.f i) (f.f i) (g.f i)) : IsPullback a b f g := by
  have w : a ≫ f = b ≫ g := by ext i : 1; exact (h i).w
  refine IsPullback.mk' w ?_ ?_
  · intro T u v hu hv
    ext i : 1
    exact (h i).hom_ext (congrArg (fun k => k.f i) hu) (congrArg (fun k => k.f i) hv)
  · intro T u v he
    have eq (i : ℤ) : u.f i ≫ f.f i = v.f i ≫ g.f i := congrArg (fun k => k.f i) he
    let z : T ⟶ W := {
      f := fun i => (h i).lift (u.f i) (v.f i) (eq i)
      comm' := fun i j _ => by
        apply (h j).hom_ext
        · rw [Category.assoc, ← a.comm, IsPullback.lift_fst_assoc,
            Category.assoc, IsPullback.lift_fst, u.comm]
        · rw [Category.assoc, ← b.comm, IsPullback.lift_snd_assoc,
            Category.assoc, IsPullback.lift_snd, v.comm] }
    exact ⟨z, HomologicalComplex.Hom.ext (funext fun i => (h i).lift_fst (u.f i) (v.f i) (eq i)),
      HomologicalComplex.Hom.ext (funext fun i => (h i).lift_snd (u.f i) (v.f i) (eq i))⟩

private theorem exact_pullback {W X Y Z : CochainComplex D ℤ}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∀ i, IsPullback (a.f i) (b.f i) (f.f i) (g.f i)) (hf : ∀ i, Epi (f.f i))
    (w : biprod.lift a b ≫ biprod.desc f (-g) = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  have := epi_of_epi_f f hf
  have hp := complex_pullback h
  exact ShortComplex.ShortExact.mk' hp.exact_shortComplex' hp.mono_shortComplex'_f
    (epi_of_epi_fac (biprod.inl_desc f (-g)))

end Pullback

section Sections

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {B : Type} [CommRing B] (K : CochainComplex (Sheaf J (ModuleCat.{0} B)) ℤ)

/-- Evaluate a complex of sheaves on objects of the site. -/
@[expose] def sections : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} B) ℤ where
  obj U := ((sheafToPresheaf J (ModuleCat.{0} B) ⋙ (evaluation _ _).obj U).mapHomologicalComplex
    upZ).obj K
  map g := {
    f := fun i => (K.X i).obj.map g
    comm' := fun i j _ => (K.d i j).hom.naturality g }
  map_id U := HomologicalComplex.Hom.ext <| funext fun i => (K.X i).obj.map_id U
  map_comp f g := HomologicalComplex.Hom.ext <| funext fun i => (K.X i).obj.map_comp f g

variable [HasSheafify J (ModuleCat.{0} B)] [HasWeakSheafify J (Type 0)]

/-- A Mayer–Vietoris square on the site gives a short exact sequence of
section complexes for a resolution by injectives. -/
theorem exact_on_square (hK : ∀ i, Injective (K.X i)) (S : J.MayerVietorisSquare)
    [Mono S.f₁₂] (w : biprod.lift ((sections K).map S.f₂₄.op) ((sections K).map S.f₃₄.op) ≫
      biprod.desc ((sections K).map S.f₁₂.op) (-(sections K).map S.f₁₃.op) = 0) :
    (ShortComplex.mk _ _ w).ShortExact :=
  exact_pullback (a := (sections K).map S.f₂₄.op) (b := (sections K).map S.f₃₄.op)
    (f := (sections K).map S.f₁₂.op) (g := (sections K).map S.f₁₃.op)
    (fun i => S.sheafCondition_of_sheaf (K.X i))
    (fun i => injective_epi (K.X i) S.f₁₂) w

end Sections

end Masullo.ADII.Scholze.Projectivity.GlobalRational
