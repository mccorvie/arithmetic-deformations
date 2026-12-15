module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Total
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Contraction
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Localization
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Prefixes
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.WithTerminal.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 8.2.1, p. 18, lines 1151–1154.
A tower of ℐ-algebras is resolved by totalizing the cosimplicial replacement
of each finite prefix. The comparison on the underlying complexes follows
from the Milnor map for two towers with epimorphic transitions. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Limits Opposite Weighted Bar
open Descent.AffineBar (Index)
open Masullo.ADII.Affine

local notation "Δ" => SimplexCategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Tot" => total (simplexChains Sh)
local notation "V" => diagramEquivalences weakEquivalences ℕᵒᵖ

section

variable {D : Type 1} [Category.{0} D] (U : ℕ ⥤ D) {Y : D} (t : IsTerminal Y)
  (S : IntegralTotal)

private def allChains (Y : D) :=
  barFunctor U IAlgebra ⋙ (evaluation _ _).obj (op Y)

private def prefixes :=
  barFunctor U IAlgebra ⋙ (Functor.whiskeringLeft _ _ _).obj U.op

private def restrictChains :
    allChains U Y ⋙ Functor.const ℕᵒᵖ ⟶ prefixes U where
  app F := (prefixCone U t F).π
  naturality F G f := by
    ext i : 2
    exact ((barMap U f).naturality (t.from (U.obj i.unop)).op).symm

private def constantChains (Y : D) :
    Functor.const Δ ⟶ Functor.const ℕᵒᵖ ⋙ allChains U Y where
  app A :=
    { app a := Pi.lift (f := coeff ((Functor.const ℕᵒᵖ).obj A))
        (fun _ : Index U Y a => 𝟙 A)
      naturality := by
        intro a b θ
        apply Bar.hom_ext
        intro s
        erw [Category.assoc, Pi.lift_comp_π, Category.assoc, map_π,
          Pi.lift_comp_π_assoc, Category.id_comp] }
  naturality A B f := by
    ext a : 2
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc, barMap_π,
      Pi.lift_comp_π_assoc, Category.id_comp, Category.comp_id]
    rfl

private theorem bar_weak {F G : ℕᵒᵖ ⥤ IAlgebra} (f : F ⟶ G) (hf : V f) (Z : D) :
    diagramEquivalences weakEquivalences Δ ((barMap U f).app (op Z)) := by
  intro a
  exact weakEquivalences_piMap (X := coeff F) (Y := coeff G)
    (fun s : Index U Z a => f.app (op (s.chain.obj 0))) (fun s => hf _)

variable [U.Full] [U.Faithful]

private def expand :
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj (Functor.const Δ) ⟶ prefixes U where
  app F := augmentation U F
  naturality F G f := by
    refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
    apply Bar.hom_ext
    intro s
    erw [Category.assoc, augmentation_π, Category.assoc, barMap_π, augmentation_π_assoc]
    exact (f.naturality (U.preimage s.base).op).symm

private theorem constant_restrict (B : IAlgebra) :
    (Functor.const ℕᵒᵖ).map ((constantChains U Y).app B) ≫
      (restrictChains U t).app ((Functor.const ℕᵒᵖ).obj B) =
      (expand U).app ((Functor.const ℕᵒᵖ).obj B) := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun a => ?_))
  apply Bar.hom_ext
  intro s
  erw [Category.assoc, pullback_π, Pi.lift_comp_π, augmentation_π]
  rfl

private theorem comparison_fac {A : IAlgebra} {F : ℕᵒᵖ ⥤ IAlgebra}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F) (i : ℕᵒᵖ) :
    ((constantChains U Y).app A ≫ (allChains U Y).map c) ≫ (prefixCone U t F).π.app i =
      (Functor.const Δ).map (c.app i) ≫ (augmentation U F).app i := by
  have h := congr_app ((restrictChains U t).naturality c) i
  have h' := congr_app (constant_restrict U t A) i
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [NatTrans.comp_app] at h'
  refine (Category.assoc _ _ _).trans ((congrArg ((constantChains U Y).app A ≫ ·) h).trans ?_)
  rw [← Category.assoc]
  refine (congrArg (· ≫ ((prefixes U).map c).app i) h').trans ?_
  exact (congr_app ((expand U).naturality c) i).symm

private def fullTotal (Y : D) := allChains U Y ⋙ S.S

private def partialTotals := prefixes U ⋙ (Functor.whiskeringRight _ _ _).obj S.S

private def toFull (Y : D) :
    𝟭 IAlgebra ⟶ Functor.const ℕᵒᵖ ⋙ fullTotal U S Y :=
  S.η ≫ Functor.whiskerRight (constantChains U Y) S.S

private def restrictTotals :
    fullTotal U S Y ⋙ Functor.const ℕᵒᵖ ⟶ partialTotals U S where
  app F := {
    app i := S.S.map ((prefixCone U t F).π.app i)
    naturality i j f := by
      exact (Category.id_comp _).trans
        ((congrArg S.S.map ((prefixCone U t F).w f).symm).trans (S.S.map_comp _ _)) }
  naturality F G f := by
    ext i : 2
    exact (S.S.map_comp _ _).symm.trans
      ((congrArg S.S.map (congr_app ((restrictChains U t).naturality f) i)).trans
        (S.S.map_comp _ _))

private def toPartial : 𝟭 (ℕᵒᵖ ⥤ IAlgebra) ⟶ partialTotals U S :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).map S.η ≫
    Functor.whiskerRight (expand U) ((Functor.whiskeringRight _ _ _).obj S.S)

private theorem total_restrict (B : IAlgebra) :
    (Functor.const ℕᵒᵖ).map ((toFull U S Y).app B) ≫
      (restrictTotals U t S).app ((Functor.const ℕᵒᵖ).obj B) =
      (toPartial U S).app ((Functor.const ℕᵒᵖ).obj B) := by
  refine NatTrans.ext (funext fun i => ?_)
  change (S.η.app B ≫ S.S.map _) ≫ S.S.map _ = S.η.app B ≫ S.S.map _
  erw [Category.assoc, ← S.S.map_comp]
  exact congrArg (fun f => S.η.app B ≫ S.S.map f) (congr_app (constant_restrict U t B) i)

private theorem weak_comp {A B C : IAlgebra} {f : A ⟶ B} {g : B ⟶ C}
    (hf : weakEquivalences f) (hg : weakEquivalences g) : weakEquivalences (f ≫ g) := by
  change QuasiIso (underlying.map _)
  rw [underlying.map_comp]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := hg)

private theorem partial_weak (F : ℕᵒᵖ ⥤ IAlgebra) : V ((toPartial U S).app F) := by
  intro i
  exact weak_comp (S.weak_unit _) ((S.detect _).mpr (quasiIso_prefix U F i.unop underlying))

-- Compare the tower of constant cosimplicial objects with the tower of
-- prefix replacements. The limit of the latter is the full replacement.
include t in
private theorem comparison_weak {A : IAlgebra} {F : ℕᵒᵖ ⥤ IAlgebra}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : IsLimit (underlying.mapCone (⟨A, c⟩ : Cone F)))
    (he : ∀ n, Epi (underlying.map (F.map (homOfLE (Nat.le_succ n)).op))) :
    weakEquivalences ((toFull U S Y).app A ≫ (fullTotal U S Y).map c) := by
  change weakEquivalences ((S.η.app A ≫ S.S.map ((constantChains U Y).app A)) ≫
    S.S.map ((allChains U Y).map c))
  erw [Category.assoc, ← S.S.map_comp]
  apply weak_comp (S.weak_unit _)
  apply (S.detect _).mpr
  let L := (Functor.whiskeringRight Δ _ _).obj underlying
  let s := (Functor.const Δ ⋙ L).mapCone (⟨A, c⟩ : Cone F)
  let q := L.mapCone (prefixCone U t F)
  refine milnor ((Tot).mapCone s) ((Tot).mapCone q)
    (totalLimit s (fun _ => hc)) (totalLimit q (fun a => prefixLimit U t F underlying a))
    (fun n => epi_total _ (fun _ => he n))
    (fun n => epi_total _ (fun a => prefixEpi U F underlying a (homOfLE (Nat.le_succ n))))
    (Functor.whiskerRight (augmentation U F) (L ⋙ Tot)) (fun n => quasiIso_prefix U F n underlying)
    _ ?_
  intro n
  have h := congrArg (L ⋙ Tot).map (comparison_fac U t c (op n))
  exact ((L ⋙ Tot).map_comp _ _).symm.trans (h.trans ((L ⋙ Tot).map_comp _ _))

private theorem full_invariant (Y : D) :
    V ≤ weakEquivalences.inverseImage (fullTotal U S Y) :=
  fun _ _ f hf => S.invariant _ (bar_weak U f hf Y)

private theorem partial_invariant : V ≤ (V).inverseImage (partialTotals U S) :=
  fun _ _ f hf i => S.invariant _ (bar_weak U f hf (U.obj i.unop))

end

attribute [local instance] uliftCategory

-- The extra terminal object indexes the full product over all strings.
private def charts : ℕ ⥤ ULift.{1} (WithTerminal ℕ) :=
  WithTerminal.incl ⋙ ULift.equivalence.functor

private instance chartsFull : charts.Full := by unfold charts; infer_instance
private instance chartsFaithful : charts.Faithful := by unfold charts; infer_instance

private def topChart : IsTerminal (ULift.up.{1} (WithTerminal.star : WithTerminal ℕ)) :=
  IsTerminal.ofUnique _ (h := fun X => inferInstanceAs (Unique (X.down ⟶ WithTerminal.star)))

/-- A strict cone over a countable tower of ℐ-algebras is a homotopy limit
if the underlying cone is limiting and the underlying transitions are epic. -/
theorem tower {A : IAlgebra} {F : ℕᵒᵖ ⥤ IAlgebra}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : IsLimit (underlying.mapCone (⟨A, c⟩ : Cone F)))
    (he : ∀ n, Epi (underlying.map (F.map (homOfLE (Nat.le_succ n)).op))) :
    IsHomotopyLimitCone weakEquivalences c := by
  obtain ⟨S⟩ := integralTotal_exists
  exact criterion weakEquivalences (fullTotal charts S _) (partialTotals charts S)
    (toFull charts S _) (restrictTotals charts topChart S) (toPartial charts S) c
    (full_invariant charts S _) (partial_invariant charts S) (total_restrict charts topChart S)
    (partial_weak charts S F) (comparison_weak charts topChart S c hc he)

/-- The countable tower comparison holds in the localized category of
parameterized diagrams, with weak equivalences evaluated at each parameter. -/
theorem tower_family {K : Type*} [Category* K] {A : K ⥤ IAlgebra} {F : ℕᵒᵖ ⥤ K ⥤ IAlgebra}
    (c : (Functor.const ℕᵒᵖ).obj A ⟶ F)
    (hc : ∀ i, IsLimit ((((evaluation K IAlgebra).obj i) ⋙ underlying).mapCone
      (⟨A, c⟩ : Cone F)))
    (he : ∀ i n, Epi (underlying.map ((F.map (homOfLE (Nat.le_succ n)).op).app i))) :
    IsHomotopyLimitCone (diagramEquivalences weakEquivalences K) c := by
  obtain ⟨S⟩ := integralTotal_exists
  exact resolve_family weakEquivalences (fullTotal charts S _) (partialTotals charts S)
    (toFull charts S _) (restrictTotals charts topChart S) (toPartial charts S)
    (full_invariant charts S _) (partial_invariant charts S) (total_restrict charts topChart S)
    c (fun _ => partial_weak charts S _)
    (fun i => comparison_weak charts topChart S _ (hc i) (he i))

end Masullo.ADII.Higher.IAlgebra.Precision
