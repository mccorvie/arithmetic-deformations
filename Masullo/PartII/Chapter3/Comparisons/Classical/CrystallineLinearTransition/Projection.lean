module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model

/-!
The component of the linear 07LM projection at zero is invertible.
The target vanishes elsewhere. This gives a canonical map on the
coefficient complexes for every reduction of linear de Rham complexes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

open ZeroObject

section
variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z : CochainComplex C ℤ}

private theorem component_epi (π : X ⟶ Y) (h : IsIso (π.f 0))
    (hz : ∀ i : ℤ, i ≠ 0 → IsZero (Y.X i)) (i : ℤ) : Epi (π.f i) := by
  by_cases hi : i = 0
  · subst i
    infer_instance
  · exact ⟨fun _ _ _ => (hz i hi).eq_of_src _ _⟩

private def factorAt (π : X ⟶ Y) (h : IsIso (π.f 0)) (f : X ⟶ Z)
    (i : ℤ) : Y.X i ⟶ Z.X i :=
  if hi : i = 0 then by subst i; exact inv (π.f 0) ≫ f.f 0 else 0

private theorem component_fac (π : X ⟶ Y) (h : IsIso (π.f 0)) (f : X ⟶ Z)
    (hz : ∀ i : ℤ, i ≠ 0 → IsZero (Z.X i)) (i : ℤ) :
    π.f i ≫ factorAt π h f i = f.f i := by
  by_cases hi : i = 0
  · subst i
    unfold factorAt
    rw [dite_eq_left rfl]
    exact IsIso.hom_inv_id_assoc _ _
  · exact (hz i hi).eq_of_tgt _ _

private def factorThrough (π : X ⟶ Y) (h : IsIso (π.f 0))
    (hy : ∀ i : ℤ, i ≠ 0 → IsZero (Y.X i)) (f : X ⟶ Z)
    (hz : ∀ i : ℤ, i ≠ 0 → IsZero (Z.X i)) : Y ⟶ Z where
  f := factorAt π h f
  comm' i k _ := by
    have := component_epi π h hy i
    apply (cancel_epi (π.f i)).mp
    rw [← Category.assoc, component_fac π h f hz, ← Category.assoc, π.comm,
      Category.assoc, component_fac π h f hz, f.comm]

private theorem factor_fac (π : X ⟶ Y) (h : IsIso (π.f 0))
    (hy : ∀ i : ℤ, i ≠ 0 → IsZero (Y.X i)) (f : X ⟶ Z)
    (hz : ∀ i : ℤ, i ≠ 0 → IsZero (Z.X i)) :
    π ≫ factorThrough π h hy f hz = f :=
  HomologicalComplex.Hom.ext (funext (component_fac π h f hz))

end

section
variable (S : GlobalCrystallineSituation.{u})
local notation "J" => smallTopology S
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "ho" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "E" => crystalDeRhamSheafData ho

/-- The actual linear crystal in degree zero is zero outside degree zero. -/
theorem single_zero (i : ℤ) (hi : i ≠ 0) : IsZero ((single O).obj.X i) := by
  let F := forgetAction.{u+1} J Γ(S.S.scheme, ⊤)
  let e := (HomologicalComplex.eval _ _ i).mapIso
    ((ObjectProperty.ι _).mapIso (singleForget O))
  have hz : IsZero (F.obj ((single O).obj.X i)) :=
    IsZero.of_iso (CrystalDeRhamSheafData.isZero_singleComplex_X (F := O) i hi) e
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp hz

private theorem cancel_right {C : Type*} [Category* C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsIso (f ≫ g)) (hg : IsIso g) : IsIso f :=
  IsIso.of_isIso_comp_right f g

/-- The zero component of the actual linear projection is an isomorphism. -/
theorem projection_zero : IsIso ((truncation ho).hom.f 0) := by
  let F := forgetAction.{u+1} J Γ(S.S.scheme, ⊤)
  let ev := (ObjectProperty.ι (CochainComplex.plus (Sheaf J AddCommGrpCat.{u+1}))) ⋙ HomologicalComplex.eval (Sheaf J AddCommGrpCat.{u+1})
    (.up ℤ) 0
  have hc := ev.congr_map (truncation_forget ho)
  rw [Functor.map_comp, Functor.map_comp] at hc
  have hi : IsIso (ev.map (sheafPlusTruncation S (E).complex
      (CrystalDeRhamSheafData.singleComplex (F := O)) (E).truncation)) :=
    (E).isIso_truncation_f_zero
  have he : IsIso (F.map ((truncation ho).hom.f 0) ≫ ev.map (singleForget O).hom) :=
    hc.symm ▸ IsIso.comp_isIso' (ev.map_isIso (complexForget ho).hom) hi
  have := cancel_right he (ev.map_isIso (singleForget O).hom)
  exact isIso_of_reflects_iso _ F

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "J" => smallTopology S
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "U" => sitePull σ
local notation:max "mc" L:arg => Functor.mapCochainComplexPlus L
local notation "π₁" => CategoryTheory.Functor.map (mc U) (truncation hO')
local notation "π₀" => CategoryTheory.Functor.map (mc W) (truncation hO)

private theorem at_zero : IsIso ((π₁).hom.f 0) :=
  have := projection_zero T
  (U).map_isIso ((truncation hO').hom.f 0)

/-- The induced map of linear coefficient complexes, determined by
reduction of forms in degree zero and the two projections. -/
def coefficientMap (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO)) :
    (mc U).obj (single O') ⟶ (mc W).obj (single O) :=
  ObjectProperty.homMk
    (factorThrough (π₁).hom (at_zero σ) (fun i hi => (U).map_isZero (single_zero T i hi))
      (φ ≫ π₀).hom (fun i hi => (W).map_isZero (single_zero S i hi)))

/-- The projection square for the original 07LM complexes and any
semilinear reduction between them. -/
theorem coefficientMap_comm (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO)) :
    π₁ ≫ coefficientMap σ φ = φ ≫ π₀ :=
  ObjectProperty.hom_ext _
    (factor_fac (π₁).hom (at_zero σ) (fun i hi => (U).map_isZero (single_zero T i hi))
      (φ ≫ π₀).hom (fun i hi => (W).map_isZero (single_zero S i hi)))

/-- Uniqueness already as a linear chain map. -/
theorem coefficientMap_unique (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO))
    (ψ : (mc U).obj (single O') ⟶ (mc W).obj (single O))
    (hψ : π₁ ≫ ψ = φ ≫ π₀) : ψ = coefficientMap σ φ := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun i => ?_))
  have := component_epi (π₁).hom (at_zero σ) (fun k hk => (U).map_isZero (single_zero T k hk)) i
  apply (cancel_epi ((π₁).hom.f i)).mp
  exact congrArg (fun α : (mc U).obj (complex hO') ⟶ (mc W).obj (single O) => α.hom.f i) (hψ.trans (coefficientMap_comm σ φ).symm)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
