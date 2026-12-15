module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
public import Mathlib.CategoryTheory.Functor.Currying
public import Masullo.PartI.Chapter3.EtaleDescent.Global.Coherence
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Localization.Equivalence

/-! The iterated limit in §I.3.2.1 and restriction of coherent cones.
All localizations here are taken on the entire diagram category.

The family property supplies a representing object for each diagram.
To compare cones for a map of diagrams, apply that property to a
family with an extra walking arrow parameter. This gives a comparison
without requiring any compatibility between separately chosen cones.
The initial algebra provides the second tester for this argument. -/

noncomputable section
namespace Masullo.ADII.Descent
open CategoryTheory Higher Higher.IAlgebra
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Representation

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

private def Represents (F : C ⥤ D) (A : C) (X : D) : Prop :=
  ∃ c : F.obj A ⟶ X, ∀ B : C, Function.Bijective (fun f : B ⟶ A ↦ F.map f ≫ c)

private theorem homotopyLimit_iff (W : MorphismProperty C) {J : Type*} [Category* J]
    (X : J ⥤ C) (A : C) :
    IsHomotopyLimit W X A ↔
      Represents (derivedConst W J) (W.Q.obj A) ((diagramEquivalences W J).Q.obj X) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun B ↦ ?_⟩
    obtain ⟨B, rfl⟩ := (show Function.Surjective W.Q.obj from
      fun B ↦ ⟨_, Localization.Construction.objEquiv_apply_symm_apply W B⟩) B
    exact hc B
  · rintro ⟨c, hc⟩
    exact ⟨c, fun B ↦ hc _⟩

private lemma represents_transfer (F : C ⥤ D) (G : C' ⥤ D')
    (U : C ⥤ C') (V : D ⥤ D') [U.Full] [U.Faithful] [V.Full] [V.Faithful]
    (e : F ⋙ V ≅ U ⋙ G) {A : C} {A' : C'} {X : D} {X' : D'}
    (a : U.obj A ≅ A') (x : V.obj X ≅ X') (h : Represents G A' X') :
    Represents F A X := by
  obtain ⟨c, hc⟩ := h
  let k := V.preimage (e.hom.app A ≫ G.map a.hom ≫ c ≫ x.inv)
  refine ⟨k, fun B ↦ ?_⟩
  let l := (Iso.homCongr (Iso.refl _) a).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful U).map_bijective B A)
  let r := (Iso.homCongr (e.app B).symm x.symm).bijective.comp ((hc _).comp l)
  apply (Function.Bijective.of_comp_iff'
    ((Functor.FullyFaithful.ofFullyFaithful V).map_bijective (F.obj B) X) _).mp
  have hn (f : B ⟶ A) : V.map (F.map f) ≫ e.hom.app A = e.hom.app B ≫ G.map (U.map f) :=
    e.hom.naturality f
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom, Iso.symm_inv, Iso.app_hom, k, Functor.map_comp, Functor.map_preimage,
    Category.assoc, reassoc_of% hn] using r

private lemma represents_iterated (F : C ⥤ D) (G : D ⥤ C') (H : C' ⥤ D)
    (e : F ⋙ G ⋙ H ≅ F) {A : C} {B : D} {X : C'} {Y : D} (x : H.obj X ≅ Y)
    (hG : Represents G B X) (hF : Represents F A Y)
    (hr : ∀ Z : C, Function.Bijective (fun f : G.obj (F.obj Z) ⟶ X ↦ H.map f)) :
    Represents F A B := by
  obtain ⟨c, hc⟩ := hG
  obtain ⟨d, hd⟩ := hF
  let k (Z : C) (f : F.obj Z ⟶ B) : F.obj Z ⟶ Y :=
    e.inv.app Z ≫ H.map (G.map f ≫ c) ≫ x.hom
  have hk (Z : C) : Function.Bijective (k Z) :=
    (Iso.homCongr (e.app Z) x).bijective.comp ((hr Z).comp (hc _))
  obtain ⟨p, hp⟩ := (hk A).surjective d
  refine ⟨p, fun Z ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (hk Z) _).mp
  have hn (f : Z ⟶ A) : F.map f ≫ e.inv.app A = e.inv.app Z ≫ H.map (G.map (F.map f)) :=
    e.inv.naturality f
  rw [← hp] at hd
  simpa only [k, Function.comp_def, Functor.map_comp, Category.assoc, reassoc_of% hn] using hd Z

end Representation

section Transfer

variable {C D J : Type*} [Category* C] [Category* D] [Category* J]
  {W : MorphismProperty C} {V : MorphismProperty D}

private lemma localize_equiv (e : C ≌ D)
    (h₁ : W ≤ V.inverseImage e.functor) (h₂ : V ≤ W.inverseImage e.inverse) :
    ∃ U : W.Localization ≌ V.Localization, Nonempty (W.Q ⋙ U.functor ≅ e.functor ⋙ V.Q) := by
  have hf : W.IsInvertedBy (e.functor ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (h₁ _ hg)
  have hg : V.IsInvertedBy (e.inverse ⋙ W.Q) := fun _ _ f hf ↦ W.Q_inverts _ (h₂ _ hf)
  let F := Localization.lift _ hf W.Q
  let G := Localization.lift _ hg V.Q
  have : F.IsEquivalence := by
    refine Localization.isEquivalence W.Q W V.Q V (e.functor ⋙ V.Q) F (e.inverse ⋙ W.Q) G ?_ ?_
    · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.fac _ hg V.Q) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
        Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.fac _ hf W.Q) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
        Functor.leftUnitor _
  exact ⟨F.asEquivalence, ⟨Localization.fac _ hf W.Q⟩⟩

private def constIso (W : MorphismProperty C) (J : Type*) [Category* J] :
    W.Q ⋙ derivedConst W J ≅ Functor.const J ⋙ (diagramEquivalences W J).Q :=
  eqToIso (Localization.Construction.fac _ (const_inverts W J))

private lemma transfer_limit (e : C ≌ D)
    (h₁ : W ≤ V.inverseImage e.functor) (h₂ : V ≤ W.inverseImage e.inverse)
    {X : J ⥤ C} {A : C} {Y : J ⥤ D} {B : D}
    (a : e.functor.obj A ≅ B) (x : X ⋙ e.functor ≅ Y) (h : IsHomotopyLimit V Y B) :
    IsHomotopyLimit W X A := by
  let W' := diagramEquivalences W J
  let V' := diagramEquivalences V J
  obtain ⟨U, ⟨i⟩⟩ := localize_equiv e h₁ h₂
  obtain ⟨L, ⟨j⟩⟩ := localize_equiv (W := W') (V := V') e.congrRight
    (fun _ _ f hf k ↦ h₁ _ (hf k)) (fun _ _ f hf k ↦ h₂ _ (hf k))
  have u : Functor.const J ⋙ e.congrRight.functor ≅ e.functor ⋙ Functor.const J :=
    NatIso.ofComponents (fun Z ↦ Functor.constComp J Z e.functor) (by
      intro Z Z' f
      ext k : 2
      exact (Category.comp_id (e.functor.map f)).trans (Category.id_comp _).symm)
  let F := derivedConst W J ⋙ L.functor
  let G := U.functor ⋙ derivedConst V J
  have v : W.Q ⋙ F ≅ W.Q ⋙ G := by
    calc
      _ ≅ (Functor.const J ⋙ W'.Q) ⋙ L.functor :=
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (constIso W J) _
      _ ≅ (Functor.const J ⋙ e.congrRight.functor) ⋙ V'.Q :=
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j ≪≫ (Functor.associator _ _ _).symm
      _ ≅ e.functor ⋙ V.Q ⋙ derivedConst V J :=
        Functor.isoWhiskerRight u _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (constIso V J).symm
      _ ≅ _ := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm _ ≪≫
          Functor.associator _ _ _
  rw [homotopyLimit_iff] at h ⊢
  exact represents_transfer _ _ U.functor L.functor
    (Localization.liftNatIso W.Q W _ _ F G v) (i.app A ≪≫ V.Q.mapIso a)
    (j.app X ≪≫ V'.Q.mapIso x) h

end Transfer

section Family

variable {M : DiscreteModel} (T : Totalization M)

attribute [local instance] uliftCategory

/-- The family universal property of algebra totalization also holds when
the parameter category is small. In particular we can take the parameter
to be the outer simplex category. -/
public theorem totalization_limit_small (J : Type) [SmallCategory J]
    (X : J ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit (diagramEquivalences weakEquivalences J)
      ((X ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip) (X ⋙ T.total) := by
  let e : J ≌ ULift.{1} J := ULift.equivalence
  exact transfer_limit (W := diagramEquivalences weakEquivalences J) (J := SimplexCategory)
    (V := diagramEquivalences weakEquivalences (ULift.{1} J))
    e.congrLeft (fun _ _ f hf j ↦ hf (e.inverse.obj j)) (fun _ _ f hf j ↦ hf (e.functor.obj j))
    (Iso.refl _) (Iso.refl _) (T.limit_family _ (e.inverse ⋙ X))

/-- The universal property for one cosimplicial algebra, obtained by
removing the singleton family parameter after localization. -/
public theorem totalization_limit_single (X : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit weakEquivalences (X ⋙ M.embed) (T.total.obj X) := by
  let J := Discrete PUnit.{1}
  let e : IAlgebra ≌ (J ⥤ IAlgebra) := Functor.equiv.symm
  let Y := (Functor.const J).obj X
  let Z := (Y ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip
  have a : e.functor.obj (T.total.obj X) ≅ Y ⋙ T.total := (Functor.constComp J X T.total).symm
  have x : (X ⋙ M.embed) ⋙ e.functor ≅ Z :=
    NatIso.ofComponents (fun j ↦ (Functor.constComp J (X.obj j) M.embed).symm) (by
      intro j j' f
      ext k : 2
      exact (Category.comp_id (M.embed.map (X.map f))).trans (Category.id_comp _).symm)
  exact transfer_limit e (V := diagramEquivalences weakEquivalences J)
    (fun _ _ _ hf _ ↦ hf) (fun _ _ _ hf ↦ hf ⟨⟨⟩⟩) a x (totalization_limit_small T J Y)

end Family

section Diagonal

variable {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)

local notation "VV" => diagramEquivalences W J
local notation "R" => diagramEquivalences (VV) J

private def restrictDiag (C J : Type*) [Category* C] [Category* J] :
    (J ⥤ J ⥤ C) ⥤ J ⥤ C :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

private lemma restrictDiag_inverts :
    (R).IsInvertedBy (restrictDiag C J ⋙ (VV).Q) :=
  fun _ _ _ hf ↦ (VV).Q_inverts _ (fun j ↦ hf j j)

/-- Restrict a coherent morphism of double diagrams to its diagonal,
localizing at the pointwise equivalences before taking morphisms. -/
public def localizedDiagonal (J : Type*) [Category* J] :
    (diagramEquivalences (diagramEquivalences W J) J).Localization ⥤
      (diagramEquivalences W J).Localization :=
  Localization.Construction.lift _ (restrictDiag_inverts W (J := J))

/-- On strict diagram morphisms the localized restriction is given by
uncurrying and then precomposing with the ordinary diagonal. -/
public theorem localizedDiagonal_fac :
    (R).Q ⋙ localizedDiagonal W J =
      (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag J)) ⋙ (VV).Q :=
  Localization.Construction.fac _ (restrictDiag_inverts W (J := J))

/-- The precise diagonal restriction condition needed for Fubini at a
particular double diagram. Only cones from constant objects are tested. -/
@[expose] public def DiagonalRestrictionBijective (X : J ⥤ J ⥤ C) : Prop :=
  ∀ B : C, Function.Bijective (fun f : (R).Q.obj
    ((Functor.const J).obj ((Functor.const J).obj B)) ⟶ (R).Q.obj X ↦
      (localizedDiagonal W J).map f)

/-- It suffices to check bijectivity with the endpoints transported back
to strict diagrams. -/
public theorem diagonal_of_push {X : J ⥤ J ⥤ C}
    (h : ∀ B : C, Function.Bijective (fun f : (R).Q.obj
      ((Functor.const J).obj ((Functor.const J).obj B)) ⟶ (R).Q.obj X ↦
      Coherent.push (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag J))
        (W := R) (V := VV) (fun _ _ _ hf j ↦ hf j j) f)) :
    DiagonalRestrictionBijective W X := fun B ↦
  (Coherent.push_iff (restrictDiag C J) (W := R) (V := VV) (fun _ _ _ hf j ↦ hf j j)
    _ _ (restrictDiag_inverts W (J := J))).mp (h B)

private def diagIso : (R).Q ⋙ localizedDiagonal W J ≅ restrictDiag C J ⋙ (VV).Q :=
  eqToIso (localizedDiagonal_fac W)

private def doubleConstIso :
    W.Q ⋙ derivedConst W J ⋙ derivedConst (VV) J ≅
      (Functor.const J ⋙ Functor.const J) ⋙ (R).Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (constIso W J) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (constIso (VV) J) ≪≫
    (Functor.associator _ _ _).symm

private def diagonalConstIso :
    derivedConst W J ⋙ derivedConst (VV) J ⋙ localizedDiagonal W J ≅ derivedConst W J := by
  let F := derivedConst W J ⋙ derivedConst (VV) J ⋙ localizedDiagonal W J
  let G := derivedConst W J
  have i : (Functor.const J ⋙ Functor.const J) ⋙ restrictDiag C J ≅ Functor.const J :=
    NatIso.ofComponents (fun B ↦ NatIso.ofComponents (fun j ↦ Iso.refl _) (by
      intro j j' f
      change (𝟙 B ≫ 𝟙 B) ≫ 𝟙 B = 𝟙 B ≫ 𝟙 B
      rw [Category.comp_id])) (by
        intro B B' f
        ext j : 2
        exact (Category.comp_id f).trans (Category.id_comp _).symm)
  refine Localization.liftNatIso W.Q W (W.Q ⋙ F) (W.Q ⋙ G) F G ?_
  calc
    _ ≅ (W.Q ⋙ derivedConst W J ⋙ derivedConst (VV) J) ⋙ localizedDiagonal W J :=
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm
    _ ≅ ((Functor.const J ⋙ Functor.const J) ⋙ (R).Q) ⋙ localizedDiagonal W J :=
      Functor.isoWhiskerRight (doubleConstIso W) _
    _ ≅ ((Functor.const J ⋙ Functor.const J) ⋙ restrictDiag C J) ⋙ (VV).Q :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (diagIso W) ≪≫
        (Functor.associator _ _ _).symm
    _ ≅ _ := Functor.isoWhiskerRight i _ ≪≫ (constIso W J).symm

private lemma restrict_cones {X : J ⥤ J ⥤ C} (h : DiagonalRestrictionBijective W X)
    (Z : W.Localization) :
    Function.Bijective (fun f : (derivedConst (VV) J).obj ((derivedConst W J).obj Z) ⟶
      (R).Q.obj X ↦ (localizedDiagonal W J).map f) := by
  obtain ⟨B, rfl⟩ := (show Function.Surjective W.Q.obj from
    fun B ↦ ⟨_, Localization.Construction.objEquiv_apply_symm_apply W B⟩) Z
  let e := (doubleConstIso W (J := J)).app B
  let H := localizedDiagonal W J
  have k := (Iso.homCongr (H.mapIso e).symm (Iso.refl _)).bijective.comp
    ((h B).comp (Iso.homCongr e (Iso.refl _)).bijective)
  have he : (localizedDiagonal W J).map e.hom ≫ (localizedDiagonal W J).map e.inv = 𝟙 _ :=
    (H.mapIso e).hom_inv_id
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, H,
    Functor.comp_obj, Functor.mapIso_hom, Category.comp_id, Functor.map_comp, ← Category.assoc, he,
    Category.id_comp] using k

private theorem iterate_of_restriction {X : J ⥤ J ⥤ C} {A : C} {B Y : J ⥤ C}
    (e : Functor.diag J ⋙ Functor.uncurry.obj X ≅ Y)
    (hrows : IsHomotopyLimit (VV) X B) (hdiag : IsHomotopyLimit W Y A)
    (hr : DiagonalRestrictionBijective W X) : IsHomotopyLimit W B A := by
  rw [homotopyLimit_iff] at hrows hdiag ⊢
  exact represents_iterated (derivedConst W J) (derivedConst (VV) J) (localizedDiagonal W J)
    (diagonalConstIso W) ((diagIso W).app X ≪≫ (VV).Q.mapIso e) hrows hdiag
    (restrict_cones W hr)

end Diagonal

section Totalization

private def diagonalEmbedIso {A C J : Type*} [Category* A] [Category* C] [Category* J]
    (F : J ⥤ J ⥤ A) (G : A ⥤ C) :
    Functor.diag J ⋙ Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight _ _ _).obj G).flip ≅
      (Functor.diag J ⋙ Functor.uncurry.obj F) ⋙ G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b u
    change (G.map ((F.obj a).map u) ≫ G.map ((F.map u).app b)) ≫ 𝟙 _ =
      𝟙 _ ≫ G.map ((F.map u).app a ≫ (F.obj b).map u)
    rw [Category.comp_id, Category.id_comp, ← G.map_comp, (F.map u).naturality])

/-- Paper: Theorem I.3.2.1.4, p. 84. The iterated limit formula for the algebra
of a bicosimplicial diagram follows from the family property and bijectivity
of diagonal restriction on coherent cones over the embedded diagram. -/
public theorem iterated_limit_of_diagonal_restriction {M : DiscreteModel} (T : Totalization M)
    (F : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (hr : DiagonalRestrictionBijective weakEquivalences
      (F ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip) :
    IsHomotopyLimit weakEquivalences (F ⋙ T.total)
      (T.total.obj (Functor.diag _ ⋙ Functor.uncurry.obj F)) :=
  iterate_of_restriction weakEquivalences (diagonalEmbedIso F M.embed)
    (totalization_limit_small T _ F) (totalization_limit_single T _) hr

end Totalization

section InitialAlgebra
open Limits
local notation "E" => FintypeCat.of (Fin 0)

section

variable {R : CommRingCat.{0}} (A : ChainAlgebra R)

private def emptyTo (I : FintypeCat.{0}) : ↥(E) ↪ I :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

private def one (I : FintypeCat.{0}) := ((A.rename (emptyTo I)).f 0) A.unit

private lemma rename_one {I J : FintypeCat.{0}} (u : I ↪ J) :
    (A.rename u).f 0 (one A I) = one A J := by
  have e : (emptyTo I).trans u = emptyTo J :=
    Function.Embedding.ext fun i ↦ Fin.elim0 i
  exact DFunLike.congr_fun (congrArg (fun f ↦ (f.f 0).hom)
    ((A.rename_comp (emptyTo I) u).symm.trans (congrArg _ e))) _

private lemma one_empty : one A E = A.unit := by
  have e : emptyTo E = Function.Embedding.refl _ :=
    Function.Embedding.ext fun i ↦ Fin.elim0 i
  rw [one, e, A.rename_id]
  rfl

private lemma one_closed (I : FintypeCat.{0}) : ((A.level I).d 0 1) (one A I) = 0 := by
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((A.rename (emptyTo I)).comm 0 1)) A.unit
  change ((A.level I).d 0 1) (one A I) = (A.rename _).f 1 (((A.level E).d 0 1) A.unit) at e
  rw [e, A.laws.unit_closed, map_zero]

private lemma one_mul_one (I J : FintypeCat.{0}) : A.mul I J 0 0 (one A I) (one A J) =
    one A (FintypeCat.of (I ⊕ J)) := by
  have h : A.mul E E 0 0 A.unit A.unit =
      one A (FintypeCat.of (Fin 0 ⊕ Fin 0)) := by
    have hu := eq_of_heq (A.laws.left_unit E 0 A.unit)
    let u : ↥(E) ↪ FintypeCat.of (Fin 0 ⊕ Fin 0) := (Equiv.emptySum (Fin 0) (Fin 0)).symm.toEmbedding
    have e : (Equiv.emptySum (Fin 0) (Fin 0)).toEmbedding.trans u =
        Function.Embedding.refl _ := by ext i; exact (Equiv.emptySum _ _).symm_apply_apply i
    have e' : u = emptyTo _ := Function.Embedding.ext fun i ↦ Fin.elim0 i
    have he := A.rename_comp (I := FintypeCat.of (Fin 0 ⊕ Fin 0)) (Equiv.emptySum (Fin 0) (Fin 0)).toEmbedding u
    rw [e, A.rename_id] at he
    have h' := DFunLike.congr_fun (congrArg (fun f ↦ (f.f 0).hom) he)
      (A.mul E E 0 0 A.unit A.unit)
    exact h'.trans ((congrArg ((A.rename u).f 0) hu).trans (by rw [e']; rfl))
  refine (A.laws.natural (emptyTo I) (emptyTo J) 0 0 A.unit A.unit).symm.trans ?_
  rw [h]
  exact rename_one A (I := FintypeCat.of (Fin 0 ⊕ Fin 0)) _

end

section

variable {R : CommRingCat.{0}} (M : DiscreteAlgebras R)
local notation "B" => CommAlgCat.of R R
local notation "U" => M.embed.obj (B)

private lemma level_zero {I : FintypeCat.{0}} {n : ℤ} (hn : n ≠ 0)
    (x : ((U).level I).X n) : x = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp (M.zero_off _ _ _ hn)).elim x 0

private def unitMap (A : ChainAlgebra R) (I : FintypeCat.{0}) :
    (U).level I ⟶ A.level I where
  f p := if hp : p = 0 then hp ▸ (M.value (B) I).hom ≫
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (one A I)) else 0
  comm' p q hpq := by
    by_cases hp : p = 0
    · subst p
      have hq : q = 1 := by simpa using (show (0:ℤ) + 1 = q from hpq).symm
      subst q
      simp only [zero_add, ↓reduceDIte, one_ne_zero, comp_zero]
      ext x
      change ((A.level I).d 0 1) ((M.value (B) I).hom x • one A I) = _
      rw [map_smul, one_closed, smul_zero]
      rfl
    · exact (M.zero_off _ I _ hp).eq_of_src _ _

private lemma unitMap_apply (A : ChainAlgebra R) (I : FintypeCat.{0}) (x : ((U).level I).X 0) :
    (unitMap M A I).f 0 x = (M.value (B) I).hom x • one A I := by
  simp only [unitMap, ↓reduceDIte]
  rfl

private lemma unitMap_natural (A : ChainAlgebra R) {I J : FintypeCat.{0}} (u : I ↪ J) :
    (U).rename u ≫ unitMap M A J = unitMap M A I ≫ A.rename u := by
  ext n x
  by_cases hn : n = 0
  · subst n
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.injection (B) u)) x
    change (M.value (B) J).hom (((U).rename u).f 0 x) = (M.value (B) I).hom x at e
    change (unitMap M A J).f 0 _ = (A.rename u).f 0 ((unitMap M A I).f 0 x)
    erw [unitMap_apply, unitMap_apply, e, map_smul, rename_one]
  · rw [level_zero M hn x, map_zero, map_zero]

private def unitHom (A : ChainAlgebra R) : ChainAlgebra.Hom (U) A where
  app := unitMap M A
  natural := unitMap_natural M A
  unit := by rw [unitMap_apply, M.unit_value, one_smul, one_empty]
  mul I J p q x y := by
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        change (unitMap M A _).f 0 _ = _
        rw [unitMap_apply, unitMap_apply, unitMap_apply, M.mul_value, map_smul (A.mul I J 0 0),
          LinearMap.smul_apply, map_smul, one_mul_one, mul_smul]
      · rw [level_zero M hq y, map_zero, map_zero, map_zero, map_zero]
    · rw [level_zero M hp x, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
        LinearMap.zero_apply]

private lemma unitHom_unique (A : ChainAlgebra R) (f : ChainAlgebra.Hom (U) A) :
    f = unitHom M A := by
  apply ChainAlgebra.Hom.ext
  funext I
  ext n x
  by_cases hn : n = 0
  · subst n
    have e : (f.app I).f 0 (one (U) I) = one A I := by
      have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun k ↦ k.f 0) (f.natural (emptyTo I)))) (U).unit
      exact h.trans (congrArg ((A.rename (emptyTo I)).f 0) f.unit)
    have hx : (M.value (B) I).hom x • one (U) I = x := by
      apply (ModuleCat.mono_iff_injective (M.value (B) I).hom).mp inferInstance
      have t : (M.value (B) I).hom (one (U) I) = 1 :=
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.injection (B) (emptyTo I))) _).trans
          (M.unit_value (B))
      rw [map_smul, t, smul_eq_mul, mul_one]
    change (f.app I).f 0 x = (unitMap M A I).f 0 x
    rw [unitMap_apply]
    exact (congrArg ((f.app I).f 0) hx.symm).trans ((map_smul _ _ _).trans (by rw [e]))
  · rw [level_zero M hn x, map_zero, map_zero]

end

/-- The discrete base algebra is initial. Every map out of it sends the
basis element at each finite index to the image of the unit. -/
public theorem hasInitial_algebra (M : DiscreteModel) : HasInitial IAlgebra := by
  let D := M.presentation
  let R := AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
  let X := D.embed.obj (CommAlgCat.of R R)
  have h : IsInitial X := by
    letI : ∀ Y, Unique (X ⟶ Y) := fun Y ↦ ⟨⟨unitHom D Y⟩, unitHom_unique D Y⟩
    exact IsInitial.ofUnique X
  exact IsInitial.hasInitial (IsInitial.isInitialObj IAlgebra.presentation.inverse X h)

end InitialAlgebra

section Parametric
attribute [local instance] HasDerivedCategory.standard

open Limits
local notation "Δ" => SimplexCategory
local notation "I" => Fin 2

variable {M : DiscreteModel} (T : Totalization M) {J : Type} [SmallCategory J]
local notation "Weak" => weakEquivalences
local notation "VJ" => diagramEquivalences weakEquivalences J

/-- The map induces bijections on coherent cones from any object. -/
@[expose] public def ConeEquivalence {C K : Type*} [Category* C] [Category* K]
    (V : MorphismProperty C) {D E : K ⥤ C} (f : D ⟶ E) : Prop :=
  ∀ B, Function.Bijective (fun t : (diagramEquivalences V K).Q.obj ((Functor.const K).obj B) ⟶
    (diagramEquivalences V K).Q.obj D ↦ t ≫ (diagramEquivalences V K).Q.map f)

private def embedFamily (M : DiscreteModel) (J : Type) [SmallCategory J] :
    (J ⥤ Δ ⥤ CommAlgCat.{0} Sh) ⥤ Δ ⥤ J ⥤ IAlgebra :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj M.embed) ⋙
    flipFunctor _ _ _

private lemma arrow_family (F : I ⥤ J ⥤ Δ ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit (diagramEquivalences (VJ) I)
      (F ⋙ embedFamily M J).flip (F ⋙ (Functor.whiskeringRight _ _ _).obj T.total) := by
  let G := Functor.uncurry.obj F
  let e : (I ⥤ J ⥤ IAlgebra) ≌ (I × J ⥤ IAlgebra) := Functor.currying
  refine transfer_limit (W := diagramEquivalences (VJ) I) (V := diagramEquivalences (Weak) (I × J)) e
    (fun _ _ _ h j ↦ h j.1 j.2) (fun _ _ _ h i j ↦ h (i,j)) ?_ ?_
    (totalization_limit_small T (I × J) G)
  · exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro a b f
      exact (Category.comp_id _).trans
        ((T.total.map_comp ((F.map f.1).app a.2) ((F.obj b.1).map f.2)).symm.trans
          (Category.id_comp _).symm))
  · refine NatIso.ofComponents (fun d ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_) ?_
    · intro a b f
      exact (Category.comp_id _).trans
        ((M.embed.map_comp (((F.map f.1).app a.2).app d) (((F.obj b.1).map f.2).app d)).symm.trans
          (Category.id_comp _).symm)
    · intro a b f
      ext j : 2
      exact (Category.comp_id _).trans (Category.id_comp _).symm

-- First use the walking arrow for a single map. The resulting isomorphism
-- in the localization induces an isomorphism of underlying derived complexes.
private lemma weak_of_cones {D E : Δ ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E)
    (h : ConeEquivalence (Weak) (Functor.whiskerRight f M.embed)) :
    (Weak) (T.total.map f) := by
  let F := ComposableArrows.mk₁ f
  have ht := totalization_limit_small T I F
  let := hasInitial_algebra M
  have hb (B : IAlgebra) : Function.Bijective
      (fun g : (Weak).Q.obj B ⟶ (Weak).Q.obj (T.total.obj D) ↦ g ≫ (Weak).Q.map (T.total.map f)) :=
    (Coherent.arrow_limit_iff (Weak) initialIsInitial (by
      change QuasiIso (underlying.map (𝟙 _))
      rw [underlying.map_id]; infer_instance) ht B).mpr (h B)
  let m := (Weak).Q.map (T.total.map f)
  obtain ⟨n, hn⟩ := (hb (T.total.obj E)).surjective (𝟙 _)
  change n ≫ m = 𝟙 _ at hn
  have hm : IsIso m := by
    refine ⟨n, (hb (T.total.obj D)).injective ?_, hn⟩
    change (m ≫ n) ≫ m = 𝟙 _ ≫ m
    rw [Category.assoc, hn, Category.id_comp, Category.comp_id]
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  have hu : (Weak).IsInvertedBy (underlying ⋙ Q) :=
    fun _ _ g hg ↦ (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  let L := Localization.Construction.lift _ hu
  change QuasiIso (underlying.map (T.total.map f))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((underlying ⋙ Q).map _)
  rw [← Localization.Construction.fac _ hu]
  exact inferInstanceAs (IsIso (L.map m))

/-- A map of families which induces bijections on coherent cones separately
at every parameter also does so in the localization of the family category. -/
public theorem family_cone_equivalence (T : Totalization M)
    {D E : J ⥤ Δ ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E)
    (h : ∀ j, ConeEquivalence (Weak) (Functor.whiskerRight (f.app j) M.embed)) :
    ConeEquivalence (VJ)
      ((flipFunctor _ _ _).map (Functor.whiskerRight f
        ((Functor.whiskeringRight _ _ _).obj M.embed))) := by
  let := hasInitial_algebra M
  have ht := arrow_family T (ComposableArrows.mk₁ f)
  have hw : (VJ) (Functor.whiskerRight f T.total) := fun j ↦ weak_of_cones T _ (h j)
  -- The objectwise weak equivalences now invert simultaneously. Apply the
  -- walking arrow comparison in the opposite direction for the whole family.
  have hi := (VJ).Q_inverts _ hw
  intro B
  apply (Coherent.arrow_limit_iff (VJ) initialIsInitial (by
    intro j
    change QuasiIso (underlying.map (𝟙 _))
    rw [underlying.map_id]; infer_instance) ht B).mp
  exact (asIso ((VJ).Q.map (Functor.whiskerRight f T.total))).homToEquiv.bijective

end Parametric

end Masullo.ADII.Descent
