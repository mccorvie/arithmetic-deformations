module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
public import Masullo.PartII.Chapter3.Comparisons.Classical.FinitePDDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLimit
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower.Sections
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower.Adjunction
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits

/-!
# The crystalline source as the tower of ordinary PD sections

ADIV v1, Theorem 5.3.1, pp. 30–31, equation (5.3.1).
Complete II.3.8.2.1, pp. 207–208, equations (II.3.8.2.2)–(II.3.8.2.3).

The diagram on all chart and simplex pairs has value Dᵃ/pᵐDᵃ.
Its arrows in the precision variable are quotient maps. We take derived
sections of these maps, restrict to S and lift the module universe.
The remaining finite comparison relates these quotients of the original
charts to the small crystalline site of the ordinary special fibre.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "aS" => RingHom.comp (Ideal.Quotient.mk IB) aB
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pIdeal S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pIdeal S ^ m)
local notation:max "aRed" m:arg => RingHom.comp (red m) aS
local notation:max "step" h:arg => Ideal.Quotient.factorPow (pIdeal S) h
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation "Index" => DiagonalChart f × SimplexCategory
local notation:max "D" i:arg => ordinaryPDAlgebra (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "P" => PrismaticOpen.completedDiagram f N
local notation "C₀" => PrismaticOpen.RGamma f N

section Quotients

variable {m n : ℕ}

private theorem scalar_reduction (h : n ≤ m) (T : CommAlgCat.{u} A₀) (r : R m) :
    Ideal.Quotient.factorPow (pIdeal T) h (finitePDQuotientScalars p N m T r) =
      finitePDQuotientScalars p N n T (step h r) := by
  obtain ⟨x, rfl⟩ := (crystallineBaseModEquiv p N m).surjective r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  erw [crystallineBaseModEquiv_mk, finitePDQuotientScalars_apply p N m T x]
  exact (finitePDQuotientScalars_apply p N n T x).symm

/-- Reduction on the literal PD quotients. The action of S/pᵐ on the
codomain is through the factor map to S/pⁿ. -/
public def pdReduction (h : n ≤ m) :
    PD m ⟶ PD n ⋙ ModuleCat.restrictScalars (step h) where
  app i := ModuleCat.ofHom (X := ↑((PD m).obj i))
    (Y := ↑((ModuleCat.restrictScalars (step h)).obj ((PD n).obj i)))
    { toFun := Ideal.Quotient.factorPow (pIdeal (D i)) h
      map_add' := map_add _
      map_smul' := fun r z => by
        let k := Ideal.Quotient.factorPow (pIdeal (D i)) h
        exact (map_mul k (finitePDQuotientScalars p N m (D i) r) z).trans
          (congrArg (· * k z) (scalar_reduction p N h (D i) r)) }
  naturality {i j} g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl

/-- The map at every chart and every simplex is the quotient map itself. -/
public theorem pdReduction_apply (h : n ≤ m) (i : Index) (z : (PD m).obj i) :
    (pdReduction p f N h).app i z = Ideal.Quotient.factorPow (pIdeal (D i)) h z := by rfl

private theorem tensor_reduction (h : n ≤ m) :
    finitePDTransition p f h ≫ Functor.whiskerRight
        (finitePDQuotientIso p N f n).hom (ModuleCat.restrictScalars (step h)) =
      (finitePDQuotientIso p N f m).hom ≫ pdReduction p f N h := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  exact finitePDQuotientIso_transition p N f h i z

variable [Smooth f]

private def presented (m : ℕ) : P ⋙ ModuleCat.extendScalars (aRed m) ≅ PD m :=
  finitePDDiagramIso p N f m ≪≫ finitePDQuotientIso p N f m

private theorem presented_reduction (h : n ≤ m) :
    finiteSourceTransition p N f h ≫ Functor.whiskerRight
        (presented p f N n).hom (ModuleCat.restrictScalars (step h)) =
      (presented p f N m).hom ≫ pdReduction p f N h := by
  unfold presented
  erw [Iso.trans_hom, Iso.trans_hom, Functor.whiskerRight_comp, ← Category.assoc,
    finitePDDiagramIso_transition p N f h, Category.assoc, tensor_reduction, Category.assoc]

private def chartUnit (m : ℕ) : P ⟶ PD m ⋙ ModuleCat.restrictScalars (aRed m) :=
  ((ModuleCat.extendRestrictScalarsAdj (aRed m)).whiskerRight Index).homEquiv P (PD m)
    (presented p f N m).hom

private theorem chartUnit_reduction (h : n ≤ m) :
    chartUnit p f N m ≫ Functor.whiskerRight (pdReduction p f N h) (ModuleCat.restrictScalars (aRed m)) =
      chartUnit p f N n := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  have e := NatTrans.congr_app (presented_reduction p f N h) i
  let u := (ModuleCat.extendRestrictScalarsAdj (aRed m)).unit.app ((P).obj i)
  exact (ConcreteCategory.congr_hom e (u x)).symm.trans
    (congrArg ((presented p f N n).hom.app i)
      (moduleExtensionStep_apply (aRed m) (step h) ((P).obj i) x))

end Quotients

section Sections

variable {m n : ℕ}

/-- Derived sections of the literal PD quotient diagram in the original
coefficient universe, for any resolution and any exponent. -/
@[expose] public def pdSections (K : InjectiveResolution (PD m)) :
    DerivedCategory (ModuleCat.{u} (R m)) :=
  Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex)

/-- The change of precision on derived sections induced by quotient
of ordinary PD envelopes on the full index category. -/
@[expose] public def pdSectionsMap (h : n ≤ m) (K : InjectiveResolution (PD m))
    (H : InjectiveResolution (PD n)) :
    pdSections p f N K ⟶ (res (step h)).obj (pdSections p f N H) :=
  sectionMap (step h) (pdReduction p f N h) K H

variable [Smooth f]

-- Fix the same site resolution at every precision.
private def chartResolution : InjectiveResolution P := (PrismaticOpen.site_sections f N).choose

private def identifySite :
    C₀ ≅ Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj (chartResolution f N).cochainComplex) :=
  (PrismaticOpen.site_sections f N).choose_spec.some

private def toPD (K : InjectiveResolution (PD m)) :
    C₀ ⟶ (res (aRed m)).obj (pdSections p f N K) :=
  (identifySite f N).hom ≫ sectionMap (aRed m) (chartUnit p f N m) (chartResolution f N) K

private theorem toPD_reduction (h : n ≤ m) (K : InjectiveResolution (PD m))
    (H : InjectiveResolution (PD n)) :
    toPD p f N K ≫ restrictStep (aRed m) (step h) (pdSectionsMap p f N h K H) =
      toPD p f N H := by
  have e := sectionMap_comp (aRed m) (step h) (chartUnit p f N m) (pdReduction p f N h)
    (chartResolution f N) K H
  have d := congrArg (fun k => sectionMap (aRed n) k (chartResolution f N) H) (chartUnit_reduction p f N h)
  exact (Category.assoc _ _ _).trans (congrArg ((identifySite f N).hom ≫ ·) (e.trans d))

private theorem toPD_isIso (K : InjectiveResolution (PD m)) :
    IsIso (((totalDerivedExtensionScalars.{u,u,0} (aRed m)).adjunction.homEquiv _ _).symm
      (toPD p f N K)) := by
  have hi := sectionMap_isIso (aRed m) (presented p f N m) (chartResolution f N) K
    (crystallineSourceMod_perfect p N m)
    (fun i => crystallineSourceMod_chart_comparison p N i.1 i.2.len m)
  erw [toPD, Adjunction.homEquiv_naturality_left_symm]
  exact IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((scalarExtension (aRed m)).map (identifySite f N).hom))) hi

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Direct derived extension along A → S/pᵐ
computes the derived limit of the ordinary PD quotients Dᵃ/pᵐDᵃ.
The isomorphism is adjoint to the specified reduction on charts. -/
public def directPDSectionIso (K : InjectiveResolution (PD m)) :
    (scalarExtension (aRed m)).obj C₀ ≅ pdSections p f N K :=
  @asIso _ _ _ _ _ (toPD_isIso p f N K)

/-- Compatibility at every pair of precisions, before restriction to S.
In particular no relation between the chosen resolutions is required. -/
public theorem directPDSectionIso_naturality (h : n ≤ m)
    (K : InjectiveResolution (PD m)) (H : InjectiveResolution (PD n)) :
    extensionStep (aRed m) (step h) C₀ ≫ (res (step h)).map (directPDSectionIso p f N H).hom =
      (directPDSectionIso p f N K).hom ≫ pdSectionsMap p f N h K H :=
  extensionStep_of_adjoints (aRed m) (step h) (toPD p f N K) (toPD p f N H)
    (pdSectionsMap p f N h K H) (toPD_reduction p f N h K H)

end Sections

section LimitModel

variable [Smooth f] {m n : ℕ}
local notation:max "finite" m:arg => P ⋙ ModuleCat.extendScalars (aRed m)

/-- Compatibility of the ordinary PD model with further derived extension
of scalars. The change of precision on the right is the adjoint of the
literal quotient map on sections. -/
public theorem directPDSectionIso_baseChange (h : n ≤ m)
    (K : InjectiveResolution (PD m)) (H : InjectiveResolution (PD n)) :
    (scalarExtension (step h)).map (directPDSectionIso p f N K).hom ≫
        ((totalDerivedExtensionScalars.{u,u,0} (step h)).adjunction.homEquiv _ _).symm
          (pdSectionsMap p f N h K H) =
      (totalDerivedExtensionScalarsComp.{u,0} (aRed m) (step h)).hom.app C₀ ≫
        (directPDSectionIso p f N H).hom := by
  apply ((totalDerivedExtensionScalars.{u,u,0} (step h)).adjunction.homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit]
  exact (directPDSectionIso_naturality p f N h K H).symm

/-- The quotient map on ordinary PD sections becomes invertible after
derived extension. No perfectness of S/pⁿ over S/pᵐ is required. -/
public theorem pdSectionsMap_baseChange_isIso (h : n ≤ m)
    (K : InjectiveResolution (PD m)) (H : InjectiveResolution (PD n)) :
    IsIso (((totalDerivedExtensionScalars.{u,u,0} (step h)).adjunction.homEquiv _ _).symm
      (pdSectionsMap p f N h K H)) := by
  apply (isIso_comp_left_iff
    ((scalarExtension (step h)).map (directPDSectionIso p f N K).hom) _).mp
  erw [directPDSectionIso_baseChange p f N h K H]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((totalDerivedExtensionScalarsComp.{u,0} (aRed m) (step h)).hom.app C₀)))
    (inferInstanceAs (IsIso (directPDSectionIso p f N H).hom))

/-- The two derived-limit models of the direct reduction, with arbitrary
and independent resolutions of the finite extensions and PD quotients. -/
public def limitPDSectionIso (J : InjectiveResolution (finite m)) (K : InjectiveResolution (PD m)) :
    Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) ≅ pdSections p f N K :=
  (crystallineSourceMod_limitIso p f N m J).symm ≪≫ directPDSectionIso p f N K

/-- `DiagramLimit.transition` on the completed-chart model corresponds
to the adjoint of reduction of the ordinary PD quotients. -/
public theorem limitPDSectionIso_transition (h : n ≤ m)
    (J : InjectiveResolution (finite m)) (I : InjectiveResolution (finite n))
    (K : InjectiveResolution (PD m)) (H : InjectiveResolution (PD n)) :
    (scalarExtension (step h)).map (limitPDSectionIso p f N J K).hom ≫
        ((totalDerivedExtensionScalars.{u,u,0} (step h)).adjunction.homEquiv _ _).symm
          (pdSectionsMap p f N h K H) =
      DiagramLimit.transition (aRed m) (step h) P J I ≫ (limitPDSectionIso p f N I H).hom := by
  apply (cancel_epi ((scalarExtension (step h)).map
    (crystallineSourceMod_limitIso p f N m J).hom)).mp
  erw [limitPDSectionIso, limitPDSectionIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
    directPDSectionIso_baseChange,
    ← Category.assoc _ (DiagramLimit.transition (aRed m) (step h) P J I),
    crystallineSourceMod_limitIso_transition p f N h J I, Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

end LimitModel

section Lift

-- Conjugate restriction by the canonical comparison for the universe lift.
-- A commutative square before lifting stays commutative afterwards.
private theorem lift_naturality {T V W : Type u} [CommRing T] [CommRing V] [CommRing W]
    (q : T →+* V) (r : T →+* W)
    {M M' : DerivedCategory (ModuleCat.{u} V)} {N N' : DerivedCategory (ModuleCat.{u} W)}
    (a : (res q).obj M ⟶ (res r).obj N) (b : (res q).obj M' ⟶ (res r).obj N')
    (i : M ⟶ M') (j : N ⟶ N') (h : a ≫ (res r).map j = (res q).map i ≫ b) :
    let L := (ModuleCat.uliftFunctor.{u+1,u} T).mapDerivedCategory
    let l := (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
    let k := (ModuleCat.uliftFunctor.{u+1,u} W).mapDerivedCategory
    ((liftRestrictIso q).inv.app M ≫ L.map a ≫ (liftRestrictIso r).hom.app N) ≫
        (res r).map (k.map j) =
      (res q).map (l.map i) ≫
        (liftRestrictIso q).inv.app M' ≫ L.map b ≫ (liftRestrictIso r).hom.app N' := by
  intro L l k
  erw [Category.assoc, Category.assoc, ← (liftRestrictIso r).hom.naturality j,
    (liftRestrictIso q).inv.naturality_assoc i, ← Functor.map_comp_assoc L a,
    h, L.map_comp, Category.assoc]
  rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Derived sections of Dᵃ/pⁿ⁺¹Dᵃ in the
coefficient universe of the small crystalline site. -/
@[expose] public def pdLevel (n : ℕ) (K : InjectiveResolution (PD (n+1))) :
    DerivedCategory (ModuleCat.{u+1} (R (n+1))) :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.obj (pdSections p f N K)

/-- The transition on the PD sections in D(S), induced by the maps
Dᵃ/pⁿ⁺²Dᵃ → Dᵃ/pⁿ⁺¹Dᵃ. -/
@[expose] public def pdTransition (n : ℕ) (K : InjectiveResolution (PD (n+1+1)))
    (H : InjectiveResolution (PD (n+1))) :
    (res (red (n+1+1))).obj (pdLevel p f N (n+1) K) ⟶
      (res (red (n+1))).obj (pdLevel p f N n H) :=
  let h := Nat.le_succ (n+1)
  (liftRestrictIso (red (n+1+1))).inv.app _ ≫
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
      (restrictStep (red (n+1+1)) (step h) (pdSectionsMap p f N h K H)) ≫
    (liftRestrictIso (red (n+1))).hom.app _

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The finite source of the comparison
criterion identified over S/pⁿ⁺¹ with ordinary PD sections. -/
public def directPDLevelIso (n : ℕ) (K : InjectiveResolution (PD (n+1))) :
    directLevel p aS C₀ n ≅ pdLevel p f N n K :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.mapIso (directPDSectionIso p f N K)

/-- The tower identification respects the specified direct transitions
and the independently defined reductions of PD sections after restriction
of scalars and change of universe. -/
public theorem directPDLevelIso_transition (n : ℕ) (K : InjectiveResolution (PD (n+1+1)))
    (H : InjectiveResolution (PD (n+1))) :
    directTransition p aS C₀ n ≫ (res (red (n+1))).map (directPDLevelIso p f N n H).hom =
      (res (red (n+1+1))).map (directPDLevelIso p f N (n+1) K).hom ≫ pdTransition p f N n K H :=
  lift_naturality (red (n+1+1)) (red (n+1)) _ _ _ _
    (restrictStep_comm (red (n+1+1)) (step (Nat.le_succ (n+1))) _ _ _ _
      (directPDSectionIso_naturality p f N (Nat.le_succ (n+1)) K H))

end Lift

section Towers

open Opposite

private def sequenceIso {E : Type*} [Category* E] {F G : ℕ → E}
    (s : ∀ n, F (n+1) ⟶ F n) (t : ∀ n, G (n+1) ⟶ G n)
    (i : ∀ n, F n ≅ G n) (h : ∀ n, s n ≫ (i n).hom = (i (n+1)).hom ≫ t n) :
    Functor.ofOpSequence s ≅ Functor.ofOpSequence t := by
  let a : Functor.ofOpSequence s ⟶ Functor.ofOpSequence t :=
    NatTrans.ofOpSequence (fun n => (i n).hom) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact h n)
  exact NatIso.ofComponents (fun n => i n.unop) (fun g => a.naturality g)

/-- A default choice of injective resolutions for the finite PD diagrams.
The index category need not have any objects. -/
public def pdResolution (n : ℕ) : InjectiveResolution (PD (n+1)) :=
  letI := CoefficientReduction.diagram_injectives Index (R (n+1))
  InjectiveResolution.of _

/-- The ordinary PD tower in D(S), indexed from precision p¹. -/
@[expose] public def pdSectionTower (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  Functor.ofOpSequence (X := fun n => (res (red (n+1))).obj (pdLevel p f N n (K n)))
    (fun n => pdTransition p f N n (K (n+1)) (K n))

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The direct reductions of global site
sections and the derived sections of the PD quotient diagrams form
isomorphic inverse systems in the larger module universe. -/
public def directPDTowerIso (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    Functor.ofOpSequence (X := fun n => (res (red (n+1))).obj (directLevel p aS C₀ n))
      (directTransition p aS C₀) ≅ pdSectionTower p f N K :=
  sequenceIso (F := fun n => (res (red (n+1))).obj (directLevel p aS C₀ n))
    (G := fun n => (res (red (n+1))).obj (pdLevel p f N n (K n)))
    (directTransition p aS C₀) (fun n => pdTransition p f N n (K (n+1)) (K n))
    (fun n => (res (red (n+1))).mapIso (directPDLevelIso p f N n (K n)))
    (fun n => directPDLevelIso_transition p f N n (K (n+1)) (K n))

/-- The components of the tower isomorphism are the restrictions of
the quotient-linear isomorphisms, for the specified resolutions. -/
public theorem directPDTowerIso_app (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) (n : ℕ) :
    (directPDTowerIso p f N K).hom.app (op n) =
      (res (red (n+1))).map (directPDLevelIso p f N n (K n)).hom := by rfl

end Towers

section DerivedLimit

open Opposite CategoryTheory.Pretriangulated
attribute [local instance] products HasExt.standard

/-- Transport a Milnor triangle, including its projections, across an isomorphism of towers. -/
public theorem milnor_of_towerIso {E : Type*} [Category E] [HasZeroObject E] [HasShift E ℤ]
    [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    [HasProductsOfShape ℕ E] {U : ℕ → E} (s : ∀ n, U (n+1) ⟶ U n)
    {L : E} (a : ∀ n, L ⟶ U n) {T : ℕᵒᵖ ⥤ E} (e : Functor.ofOpSequence s ≅ T)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang E) :
    ∃ δ, Triangle.mk (Pi.lift (fun n => a n ≫ e.hom.app (op n)))
      (milnorMap (fun n => T.obj (op n)) (fun n => T.map (homOfLE (Nat.le_succ n)).op)) δ ∈
        distTriang E := by
  obtain ⟨δ, hδ⟩ := h
  let r : ∀ n, U n ≅ T.obj (op n) := fun n => e.app (op n)
  let i := Pi.mapIso r
  have hr (n : ℕ) : s n ≫ (r n).hom = (r (n+1)).hom ≫ T.map (homOfLE (Nat.le_succ n)).op := by
    simpa only [Functor.ofOpSequence_map_homOfLE_succ] using! e.hom.naturality
      (homOfLE (Nat.le_succ n)).op
  refine ⟨i.inv ≫ δ, isomorphic_distinguished _ hδ _
    (Iso.symm (Triangle.isoMk _ _ (Iso.refl L) i i ?_ ?_ ?_))⟩
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₁, i, Category.assoc, Pi.mapIso_hom_π, Pi.lift_comp_π_assoc,
      Iso.refl_hom, Pi.lift_comp_π]
    exact (Category.id_comp _).symm
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₂, i, Category.assoc, Pi.mapIso_hom_π, milnorMap_π,
      reassoc_of% milnorMap_π, Preadditive.comp_sub, Preadditive.sub_comp, Pi.mapIso_hom_π_assoc, hr]
  · simp only [Triangle.mk_mor₃, Iso.refl_hom, Iso.hom_inv_id_assoc]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The specialized completed global
source is a derived inverse limit of the ordinary PD sections, for
any choice of resolutions at the finite levels. -/
public theorem source_isDerivedLimit_pd (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    IsDerivedLimit (pdSectionTower p f N K) (source p f N) := by
  obtain ⟨δ, hδ⟩ := milnor_of_towerIso (directTransition p aS C₀) (directLeg p f N)
    (directPDTowerIso p f N K) (direct_milnor p f N)
  exact ⟨_, δ, hδ⟩

private theorem compare_same_tower {E : Type*} [Category E] [HasZeroObject E] [HasShift E ℤ]
    [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    [HasProductsOfShape ℕ E] {U : ℕ → E} (s : ∀ n, U (n+1) ⟶ U n)
    {L M : E} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ U n)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang E)
    (k : ∃ δ, Triangle.mk (Pi.lift b) (milnorMap U s) δ ∈ distTriang E) :
    ∃ e : L ≅ M, ∀ n, e.hom ≫ b n = a n := by
  obtain ⟨_, hδ⟩ := h
  obtain ⟨_, hε⟩ := k
  have c := (Category.comp_id (milnorMap U s)).trans (Category.id_comp _).symm
  obtain ⟨u, hu, hv⟩ := complete_distinguished_triangle_morphism₁ _ _ hδ hε (𝟙 _) (𝟙 _) c
  have : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u _ _ hu c hv)
    hδ hε (Iso.refl _).isIso_hom (Iso.refl _).isIso_hom
  refine ⟨asIso u, fun n => ?_⟩
  simpa only [Triangle.mk_mor₁, Category.comp_id, Category.assoc, Pi.lift_comp_π] using!
    congrArg (· ≫ Pi.π U n) hu.symm

attribute [local instance] crystallineBaseFactPrime

/-- A comparison in D(S) alone suffices. The resulting map realizes
the prescribed identifications on all projections to the finite sites. -/
public theorem comparison_of_pdTower
    [Algebra (DividedPowers.IntegersAtPrime p.val) S] (γ : DividedPowers (pIdeal S))
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (S ⧸ pIdeal S)))
    (K : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (i : pdSectionTower p f N K ≅ tower p γ g) :
    ∃ e : source p f N ≅ crystallineSections p γ g (Ideal.mem_span_singleton_self _),
      ∀ n, e.hom ≫ leg p γ g n = directLeg p f N n ≫
        (res (red (n+1))).map (directPDLevelIso p f N n (K n)).hom ≫ i.hom.app (op n) := by
  have h := milnor_of_towerIso (directTransition p aS C₀) (directLeg p f N)
    (directPDTowerIso p f N K ≪≫ i) (direct_milnor p f N)
  simp only [tower_step, Iso.trans_hom, NatTrans.comp_app, directPDTowerIso_app] at h
  exact compare_same_tower (transition p γ g) _ (leg p γ g) h (milnor p γ g)

end DerivedLimit

section Comparison

attribute [local instance] crystallineBaseFactPrime
variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For the module conclusion it suffices
to compare ordinary PD sections with finite small crystalline sections
on the ordinary special fibre. Choose any resolutions of the PD quotient
diagrams. Compatibility is tested only in D(S) and only at adjacent
precisions. -/
public theorem crystalline_comparison_of_pdLevels :
    let ρ : A₀ →+* S := Ideal.quotientMap IB aB Ideal.le_comap_map
    let k := S ⧸ pIdeal S
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    (letI := crystallineBaseAlgebra p N
     let γ := crystallineBasePowers p N
     ∃ K : ∀ n : ℕ, InjectiveResolution (PD (n+1)),
       ∃ i : ∀ n : ℕ, pdLevel p f N n (K n) ≅ quotientLevel p γ fibre n,
         ∀ n, pdTransition p f N n (K (n+1)) (K n) ≫ (res (red (n+1))).map (i n).hom =
           (res (red (n+1+1))).map (i (n+1)).hom ≫ quotientTransition p γ fibre n) →
    let Z := (completionFunctor (pIdeal B) (Submodule.fg_span_singleton _)).obj
      ((scalarExtension aB).obj C₀)
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
        ((scalarExtension (Ideal.Quotient.mk IB)).obj Z) ≅
        crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro ρ k κ fibre h
  let := crystallineBaseAlgebra p N
  obtain ⟨K, i, hi⟩ := h
  refine crystalline_comparison_of_quotientLevels p f N
    ⟨fun n => directPDLevelIso p f N n (K n) ≪≫ i n, fun n => ?_⟩
  erw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, directPDLevelIso_transition, Category.assoc, hi, Category.assoc]

end Comparison

end Masullo.ADIV.PrimeComparison.CrystallineTower
