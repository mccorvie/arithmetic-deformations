module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
ADIV v1 §5.3, p. 30, Complete II.3.8.2, pp. 207–208.
The quotient maps on a flat model agree with the transitions defined by
derived extension of scalars. The comparison is simultaneous in all
positive precisions and respects the maps from the original complex.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A T V W : Type u} [CommRing A] [CommRing T] [CommRing V] [CommRing W]

local notation:max "res" f:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars f)
local notation:max "extC" f:arg =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation:max "resC" f:arg =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)
local notation:max "fac" f:arg => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars f)

/-- For A → V → W, the map from the extension to V to the direct extension
to W, viewed over V. It is the unit for V → W followed by transitivity. -/
@[expose] public def extensionStep (a : A →+* V) (s : V →+* W)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (scalarExtension a).obj X ⟶ (res s).obj ((scalarExtension (s.comp a)).obj X) :=
  (totalDerivedExtensionScalars.{u,u,0} s).adjunction.unit.app ((scalarExtension a).obj X) ≫
    (res s).map ((totalDerivedExtensionScalarsComp.{u,0} a s).hom.app X)

/-- Restrict a transition along V → W further to the common base T.
The last isomorphism composes the two restrictions. -/
@[expose] public def restrictStep (q : T →+* V) (s : V →+* W)
    {M : DerivedCategory (ModuleCat.{u} V)} {N : DerivedCategory (ModuleCat.{u} W)}
    (g : M ⟶ (res s).obj N) :
    (res q).obj M ⟶ (res (s.comp q)).obj N :=
  (res q).map g ≫ (derivedRestrictScalarsCompIso.{u,0} q s).hom.app N

/-- A square of scalar extensions over V restricts to a square over T. -/
public theorem restrictStep_comm (q : T →+* V) (s : V →+* W)
    {M M' : DerivedCategory (ModuleCat.{u} V)} {N N' : DerivedCategory (ModuleCat.{u} W)}
    (g : M ⟶ (res s).obj N) (g' : M' ⟶ (res s).obj N')
    (i : M ⟶ M') (j : N ⟶ N') (h : g ≫ (res s).map j = i ≫ g') :
    restrictStep q s g ≫ (res (s.comp q)).map j = (res q).map i ≫ restrictStep q s g' := by
  let c := derivedRestrictScalarsCompIso.{u,0} q s
  rw [restrictStep, restrictStep, Category.assoc, ← c.hom.naturality j, ← Category.assoc,
    Functor.comp_map, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

/-- Transitivity-compatible maps give a square for the extension steps.
The two starting rings and complexes may differ. -/
public theorem extensionStep_comm (a : A →+* V) (b : T →+* V) (s : V →+* W)
    (X : DerivedCategory (ModuleCat.{u} A)) (Y : DerivedCategory (ModuleCat.{u} T))
    (i : (scalarExtension a).obj X ⟶ (scalarExtension b).obj Y)
    (j : (scalarExtension (s.comp a)).obj X ⟶ (scalarExtension (s.comp b)).obj Y)
    (h : (scalarExtension s).map i ≫ (totalDerivedExtensionScalarsComp.{u,0} b s).hom.app Y =
      (totalDerivedExtensionScalarsComp.{u,0} a s).hom.app X ≫ j) :
    extensionStep a s X ≫ (res s).map j = i ≫ extensionStep b s Y := by
  erw [extensionStep, extensionStep, Category.assoc, ← Functor.map_comp, ← h,
    Functor.map_comp]
  exact ((totalDerivedExtensionScalars.{u,u,0} s).adjunction.unit_naturality_assoc i _)

section Models

variable (q : T →+* V) (s : V →+* W) (P : CochainComplex (ModuleCat.{u} T) ℤ)

private def complexUnit : P ⟶ (resC q).obj ((extC q).obj P) :=
  ((ModuleCat.extendRestrictScalarsAdj q).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P

private def complexStep : (extC q).obj P ⟶ (resC s).obj ((extC (s.comp q)).obj P) :=
  complexUnit s ((extC q).obj P) ≫ (resC s).map
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q s) (ComplexShape.up ℤ)).inv.app P)

private def merge (K : CochainComplex (ModuleCat.{u} W) ℤ) :
    (resC q).obj ((resC s).obj K) ⟶ (resC (s.comp q)).obj K :=
  (Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp q s).symm (ComplexShape.up ℤ)).hom.app K

private theorem complexUnit_step :
    complexUnit q P ≫ (resC q).map (complexStep q s P) ≫ merge q s _ =
      complexUnit (s.comp q) P := by
  ext i x
  exact congrArg (fun t => ((ModuleCat.extendScalarsComp.{u,u} q s).inv.app (P.X i)) t)
    (ModuleCat.extendScalarsComp_hom_app_one_tmul q s (P.X i) x).symm |>.trans
      (ConcreteCategory.congr_hom (Iso.hom_inv_id_app (ModuleCat.extendScalarsComp q s)
        (P.X i)) _)

private def comparison :
    (scalarExtension q).obj (Q.obj P) ⟶ Q.obj ((extC q).obj P) :=
  (totalDerivedExtensionScalars.{u,u,0} q).comparison.app P

@[reassoc] private theorem unit_comparison :
    (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app (Q.obj P) ≫
      (res q).map (comparison q P) =
      Q.map (complexUnit q P) ≫ (fac q).inv.app ((extC q).obj P) :=
  let D := totalDerivedExtensionScalars.{u,u,0} q
  @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ q _ _
    D.functor D.comparison D.isLeftDerived P

private theorem extensionStep_comparison :
    extensionStep q s (Q.obj P) ≫ (res s).map (comparison (s.comp q) P) =
      comparison q P ≫ Q.map (complexStep q s P) ≫ (fac s).inv.app _ := by
  let t := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp.{u,u} q s)
    (ComplexShape.up ℤ)).inv.app P
  have h : (scalarExtension s).map (comparison q P) ≫
      comparison s ((extC q).obj P) ≫ Q.map t =
      (totalDerivedExtensionScalarsComp.{u,0} q s).hom.app (Q.obj P) ≫
        comparison (s.comp q) P :=
    totalDerivedExtensionScalarsComp_comparison.{u,0} q s P
  erw [extensionStep, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
    Functor.map_comp, complexStep, Functor.map_comp, Category.assoc]
  erw [(totalDerivedExtensionScalars.{u,u,0} s).adjunction.unit_naturality_assoc,
    unit_comparison_assoc, (fac s).inv.naturality]
  rfl

private theorem merge_formula (K : CochainComplex (ModuleCat.{u} W) ℤ) :
    (derivedRestrictScalarsCompIso.{u,0} q s).hom.app (Q.obj K) =
      (res q).map ((fac s).hom.app K) ≫ (fac q).hom.app ((resC s).obj K) ≫
        Q.map (merge q s K) ≫ (fac (s.comp q)).inv.app K := by
  simp [derivedRestrictScalarsCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    merge]

private def modelMap :
    (res q).obj ((scalarExtension q).obj (Q.obj P)) ⟶ Q.obj ((resC q).obj ((extC q).obj P)) :=
  (res q).map (comparison q P) ≫ (fac q).hom.app _

private theorem modelMap_unit :
    (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app (Q.obj P) ≫ modelMap q P =
      Q.map (complexUnit q P) := by
  erw [modelMap, unit_comparison_assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem modelMap_step :
    restrictStep q s (extensionStep q s (Q.obj P)) ≫ modelMap (s.comp q) P =
      modelMap q P ≫ Q.map ((resC q).map (complexStep q s P) ≫ merge q s _) := by
  let c := derivedRestrictScalarsCompIso.{u,0} q s
  have h := c.hom.naturality (comparison (s.comp q) P)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h
  erw [restrictStep, modelMap, modelMap, Category.assoc, ← Category.assoc (c.hom.app _),
    ← h, Category.assoc, ← Category.assoc, ← Functor.map_comp, extensionStep_comparison,
    merge_formula]
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    ← Functor.map_comp_assoc (res q) ((fac s).inv.app _), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    (fac q).hom.naturality_assoc]
  rw [Q.map_comp, Category.assoc]
  rfl

variable {Y : DerivedCategory (ModuleCat.{u} T)}

private def modelIso (hp : CochainComplex.KFlat.{u,u} P) (e : Y ≅ Q.obj P) :
    (res q).obj ((scalarExtension q).obj Y) ≅ Q.obj ((resC q).obj ((extC q).obj P)) := by
  have : IsIso (comparison q P) :=
    (totalDerivedExtensionScalars.{u,u,0} q).comparison_isIso_of_kFlat P hp
  have : IsIso (modelMap q P) := by unfold modelMap; infer_instance
  exact (res q).mapIso ((scalarExtension q).mapIso e) ≪≫ asIso (modelMap q P)

private theorem modelIso_unit (hp : CochainComplex.KFlat.{u,u} P) (e : Y ≅ Q.obj P) :
    (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app Y ≫ (modelIso q P hp e).hom =
      e.hom ≫ Q.map (complexUnit q P) := by
  erw [modelIso, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, asIso_hom,
    (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit_naturality_assoc, modelMap_unit]

private theorem modelIso_step (hp : CochainComplex.KFlat.{u,u} P) (e : Y ≅ Q.obj P) :
    restrictStep q s (extensionStep q s Y) ≫ (modelIso (s.comp q) P hp e).hom =
      (modelIso q P hp e).hom ≫ Q.map ((resC q).map (complexStep q s P) ≫ merge q s _) := by
  have hn := restrictStep_comm q s _ _ _ _ (extensionStep_comm q q s Y (Q.obj P)
    ((scalarExtension q).map e.hom) ((scalarExtension (s.comp q)).map e.hom)
    ((totalDerivedExtensionScalarsComp.{u,0} q s).hom.naturality e.hom))
  simp only [modelIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  erw [← Category.assoc, hn, Category.assoc, modelMap_step]

end Models

section Quotients

open scoped Pointwise

variable (d : T) (P : CochainComplex (ModuleCat.{u} T) ℤ)

local notation "I" => Ideal.span {(d : T)}
local notation:max "q" n:arg => Ideal.Quotient.mk (I ^ (n+1))
local notation:max "s" n:arg => Ideal.Quotient.factorPow I (Nat.le_succ (n+1))
local notation "F" => powerReductionTower d P
local notation "π" => powerReductionProjection d P

-- The underived unit is a quotient map. We need epicity only here, before
-- localization, where it lets us identify the arrows between cokernels.
private theorem module_exact (n : ℕ) (M : ModuleCat.{u} T) :
    let u := (ModuleCat.extendRestrictScalarsAdj (q n)).unit.app M
    Function.Exact (fun x : M => d ^ (n+1) • x) u ∧ Function.Surjective u := by
  intro u
  let e : ((ModuleCat.extendScalars (q n) ⋙ ModuleCat.restrictScalars (q n)).obj M) ≃ₗ[T]
      (M ⧸ (I ^ (n+1) • (⊤ : Submodule T M))) :=
    TensorProduct.quotTensorEquivQuotSMul M _
  have hu (x : M) : e (u x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, hu, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((hu x).trans hx)⟩

private theorem complexUnit_shortExact (hd : IsRegular d) (hP : ∀ i, Module.Flat T (P.X i))
    (n : ℕ) :
    ∃ w : (d ^ (n+1) • 𝟙 P) ≫ complexUnit (q n) P = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have w : (d ^ (n+1) • 𝟙 P) ≫ complexUnit (q n) P = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((module_exact d n (P.X i)).1 _).mpr ⟨x, rfl⟩)
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  have := hP i
  obtain ⟨he, hs⟩ := module_exact d n (P.X i)
  exact ModuleCat.shortComplex_shortExact _ he
    (Module.Flat.isSMulRegular_of_isRegular (M := P.X i) (hd.pow _)) hs

private theorem strictQuotient (hd : IsRegular d) (hP : ∀ i, Module.Flat T (P.X i))
    (n : ℕ) :
    ∃ c : (F).obj ⟨n⟩ ≅ (resC (q n)).obj ((extC (q n)).obj P),
      (π).app ⟨n⟩ ≫ c.hom = complexUnit (q n) P := by
  obtain ⟨_, h₁⟩ := powerReduction_shortExact d P hd hP n
  obtain ⟨_, h₂⟩ := complexUnit_shortExact d P hd hP n
  exact ⟨h₁.gIsCokernel.coconePointUniqueUpToIso h₂.gIsCokernel,
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁.gIsCokernel h₂.gIsCokernel
      WalkingParallelPair.one⟩

private theorem strictQuotient_step (hd : IsRegular d) (hP : ∀ i, Module.Flat T (P.X i))
    (c : ∀ n : ℕ, (F).obj ⟨n⟩ ≅ (resC (q n)).obj ((extC (q n)).obj P))
    (hc : ∀ n, (π).app ⟨n⟩ ≫ (c n).hom = complexUnit (q n) P) (n : ℕ) :
    (F).map (homOfLE (Nat.le_succ n)).op ≫ (c n).hom =
      (c (n+1)).hom ≫ (resC (q (n+1))).map (complexStep (q (n+1)) (s n) P) ≫
        merge (q (n+1)) (s n) _ := by
  obtain ⟨_, hs⟩ := powerReduction_shortExact d P hd hP (n+1)
  have : Epi ((π).app ⟨n+1⟩) := hs.epi_g
  apply (cancel_epi ((π).app ⟨n+1⟩)).mp
  have hπ := (π).naturality (homOfLE (Nat.le_succ n)).op
  erw [← Category.assoc, ← hπ, Functor.const_obj_map, Category.id_comp, hc,
    ← Category.assoc, hc, complexUnit_step]
  rfl

/-- The entire strict power quotient tower of a termwise flat K-flat model
identifies with the derived extensions. Both the projections and the
successive arrows are given by the same units for every choice of model. -/
public theorem powerReduction_units (hd : IsRegular d)
    (hp : CochainComplex.KFlat.{u,u} P) (hP : ∀ i, Module.Flat T (P.X i))
    {Y : DerivedCategory (ModuleCat.{u} T)} (e : Y ≅ Q.obj P) :
    ∃ j : ∀ n : ℕ, Q.obj ((F).obj ⟨n⟩) ≅ (res (q n)).obj ((scalarExtension (q n)).obj Y),
      (∀ n, (e.hom ≫ Q.map ((π).app ⟨n⟩)) ≫ (j n).hom =
        (totalDerivedExtensionScalars.{u,u,0} (q n)).adjunction.unit.app Y) ∧
      ∀ n, Q.map ((F).map (homOfLE (Nat.le_succ n)).op) ≫ (j n).hom =
        (j (n+1)).hom ≫ restrictStep (q (n+1)) (s n) (extensionStep (q (n+1)) (s n) Y) := by
  choose c hc using strictQuotient d P hd hP
  let i := fun n : ℕ => modelIso (q n) P hp e
  refine ⟨fun n => Q.mapIso (c n) ≪≫ (i n).symm, fun n => ?_, fun n => ?_⟩
  · apply (cancel_mono (i n).hom).mp
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Q.map_comp, hc]
    exact (modelIso_unit (q n) P hp e).symm
  · apply (cancel_mono (i n).hom).mp
    have h := modelIso_step (q (n+1)) (s n) P hp e
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    erw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc, ← Q.map_comp, ← Q.map_comp,
      strictQuotient_step d P hd hP c hc]
    rfl

end Quotients

end Masullo.ADIV.PrimeComparison.CrystallineTower
