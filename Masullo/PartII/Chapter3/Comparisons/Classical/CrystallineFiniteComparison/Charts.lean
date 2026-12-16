module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Tensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Ambient

/-! The comparison on affine opens as an isomorphism of complexes of
diagrams in the larger module universe. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory HomologicalComplex
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "J" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "K" => explicitComplex B
local notation "U" => underlying A J
local notation "upZ" => ComplexShape.up ℤ

variable {C : Type u} [Preorder C]
  (r : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {T : Type u} [CommRing T] (q : T ≃+* Γ(S.S.scheme, ⊤))
local notation "V" => ambientEvaluation B r q
local notation "W" => restrictAmbient B
local notation "E" => ComplexShape.embeddingUpNat
local notation "P" => Functor.comp r (openPDForms B q)

private instance additiveEvaluation : (V).Additive where
  map_add := by intros; rfl

section OnAffines

variable [IsAffine S.S.scheme]

private def affineObject (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) (c : C) : AffineOverAffineCrystallineThickening S :=
  ⟨B.restrictOpen (r.obj c).unop, hw c, ⊤, isAffineOpen_top _, le_top⟩

private def affineTerms (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) (n : ℕ) :
    (assemble P).X n ⋙ ModuleCat.uliftFunctor.{u+1,u} T ≅
      (V).obj ((W).obj (Model.forms O n)) :=
  NatIso.ofComponents (fun c => tensorIso (affineObject B r hw c) q n) fun {c d} f =>
    (tensorIso_restrict (affineObject B r hw c) q (B' := affineObject B r hw d)
      (CrystallineThickening.restrictOpenLE B (r.map f).unop.le) n).symm

private theorem affineTerms_d (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) (n : ℕ) :
    (affineTerms B r q hw n).hom ≫ (V).map ((W).map (Model.d hO n)) =
      Functor.whiskerRight ((assemble P).d n (n+1)) (ModuleCat.uliftFunctor.{u+1,u} T) ≫
        (affineTerms B r q hw (n+1)).hom := by
  refine NatTrans.ext (funext fun c => ?_)
  change _ = (ModuleCat.uliftFunctor.{u+1,u} T).map
    ((pdForms (affineObject B r hw c).obj.obj q).d n (n+1)) ≫ _
  have hd (D : Thickening S) : (pdForms D q).d n (n+1) = pdDifferential D q n :=
    CochainComplex.of_d (pdTerm D q) (pdDifferential D q) n
  rw [hd]
  exact tensorIso_d (affineObject B r hw c) q n

private def affineNatIso (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) :
    (((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)).mapHomologicalComplex
      (.up ℕ)).obj (assemble P) ≅
    ((W ⋙ V).mapHomologicalComplex (.up ℕ)).obj (Model.natComplex hO) := by
  refine Hom.isoOfComponents (affineTerms B r q hw) ?_
  rintro n m (rfl : n + 1 = m)
  have hd : (Model.natComplex hO).d n (n+1) = Model.d hO n :=
    CochainComplex.of_d (Model.forms O) (Model.d hO) n
  rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d, hd]
  exact affineTerms_d B r q hw n

/-- The large linear diagram is given by exterior forms on the affine
opens, via the natural map tensoring with the unit. -/
public def affineDiagramIso (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) :
    largeDiagram (assemble P) ≅ ambientDiagram B r q := by
  let L := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)
  exact ObjectProperty.isoMk _ (L.mapHomologicalComplexExtendIso (assemble P) E ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (affineNatIso B r q hw) ≪≫
    ((W ⋙ V).mapHomologicalComplexExtendIso (Model.natComplex hO) E).symm)

end OnAffines


section Diagrams

/-- Assembly and change of universe respect natural isomorphisms. -/
public def largeAssembleIso {M L : C ⥤ CochainComplex (ModuleCat.{u} T) ℕ} (i : M ≅ L) :
    largeDiagram (assemble M) ≅ largeDiagram (assemble L) := by
  let j : assemble M ≅ assemble L :=
    Hom.isoOfComponents (fun n => Functor.isoWhiskerRight i (HomologicalComplex.eval _ _ n))
      (fun n m _ => NatTrans.ext (funext fun c => (i.hom.app c).comm n m))
  let V' := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)
  exact ObjectProperty.isoMk _
    ((V'.mapHomologicalComplex upZ).mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso j))

/-- Pass an isomorphism of bounded-below diagrams to their derived limits. -/
public def chartLimitIso {M L : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} T)} (i : M ≅ L) :
    chartLimit M ≅ chartLimit L := by
  letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} T) := CoefficientReduction.enoughDiagrams
  letI : (Functor.const C (C := ModuleCat.{u+1} T)).Additive := ⟨by intros; rfl⟩
  let D := lim («J» := C) (C := ModuleCat.{u+1} T)
  letI : D.Additive := constLimAdj.right_adjoint_additive
  exact Plus.ι.mapIso (D.rightDerivedFunctorPlus.mapIso
    (Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso i)))

end Diagrams


section

variable [IsAffine S.S.scheme]

private theorem chart_extend {C₀ D₀ E₀ : Type*} [Category* C₀] [Category* D₀] [Category* E₀]
    [Abelian C₀] [Abelian D₀] [Abelian E₀] (M : C₀ ⥤ E₀) (D : D₀ ⥤ E₀)
    [M.Additive] [D.Additive] (L : CochainComplex C₀ ℕ) (H : CochainComplex D₀ ℕ)
    (a : (M.mapHomologicalComplex _).obj L ⟶ (D.mapHomologicalComplex _).obj H)
    {k : Option ℕ} {d : ℕ} (h : k = some d) :
    (M.mapExtendXIso L k).hom ≫ extend.mapX a k ≫ (D.mapExtendXIso H k).inv ≫
      D.map (extend.XIso H h).hom =
      M.map (extend.XIso L h).hom ≫ a.f d := by
  subst h
  simp only [Functor.mapExtendXIso, extend.mapX, extend.XIso, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  erw [D.map_id, M.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- Evaluation of the affine comparison in every nonnegative degree
is tensoring with the unit, with the canonical extension isomorphisms. -/
public theorem affineDiagramIso_app
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop)
    (d : ℕ) (c : C) :
    ((affineDiagramIso B r q hw).hom.hom.f (d : ℤ)).app c ≫
      ((W ⋙ V).map ((Model.natComplex hO).extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom).app c =
      (((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)).map ((assemble P).extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom).app c ≫
        (tensorIso (S := S) ⟨B.restrictOpen (r.obj c).unop, hw c, ⊤, isAffineOpen_top _, le_top⟩
          q d).hom := by
  let M := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)
  let D := W ⋙ V
  let H := Model.natComplex hO
  let a := (affineNatIso B r q hw).hom
  have he := chart_extend M D (assemble P) H a
    ((E).r_eq_some (i := d) (i' := (d : ℤ)) rfl)
  erw [← Category.assoc, ← Category.assoc] at he
  exact NatTrans.congr_app he c

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
