module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.Flat.TorsionFree
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
ADIV v1 §5.3, p. 30 and Complete II.3.8.2, pp. 207–208.
Recovery of a complete coefficient complex from the strict tower of its
reductions. Taking cokernels in the category of towers keeps every
transition, including the maps between nonconsecutive precisions.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory (Q)
open CountableMilnorTower
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {T : Type u} [CommRing T] (r : T) (P : CochainComplex (ModuleCat.{u} T) ℤ)

private def scalarSystem : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} T) ℤ :=
  Functor.ofOpSequence (X := fun _ : ℕ => P) (fun _ => r • 𝟙 P)

private def powerInclusion : scalarSystem r P ⟶ (Functor.const ℕᵒᵖ).obj P :=
  NatTrans.ofOpSequence (fun n => r ^ (n + 1) • 𝟙 P) (by
    intro n
    simp only [scalarSystem, Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
    change (r • 𝟙 P) ≫ (r ^ (n + 1) • 𝟙 P) = (r ^ (n + 1 + 1) • 𝟙 P) ≫ 𝟙 P
    rw [Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul, pow_succ' r (n+1)])

/-- The strict tower of cochain quotients P/rⁿ⁺¹P. The structure maps
are induced by the identity of P. -/
public def powerReductionTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} T) ℤ :=
  cokernel (powerInclusion r P)

/-- The quotient maps to all positive precisions, as a map of towers. -/
public def powerReductionProjection :
    (Functor.const ℕᵒᵖ).obj P ⟶ powerReductionTower r P :=
  cokernel.π (powerInclusion r P)

private theorem powerSequence_shortExact (hr : IsRegular r) (hP : ∀ i, Module.Flat T (P.X i)) :
    (ShortComplex.cokernelSequence (powerInclusion r P)).ShortExact := by
  have h (n : ℕᵒᵖ) : Mono ((powerInclusion r P).app n) := by
    apply HomologicalComplex.mono_of_mono_f
    intro i
    have := hP i
    exact (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.isSMulRegular_of_isRegular (M := P.X i) (hr.pow (n.unop + 1)))
  exact { exact := ShortComplex.cokernelSequence_exact _
          mono_f := NatTrans.mono_of_mono_app (powerInclusion r P) }

/-- The n-th quotient in the strict tower realizes the length-one
resolution on any complex of flat modules. -/
public theorem powerReduction_shortExact (hr : IsRegular r) (hP : ∀ i, Module.Flat T (P.X i))
    (n : ℕ) :
    ∃ w : (r ^ (n + 1) • 𝟙 P) ≫ (powerReductionProjection r P).app ⟨n⟩ = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let S := (ShortComplex.cokernelSequence (powerInclusion r P)).map ((evaluation _ _).obj ⟨n⟩)
  exact ⟨S.zero, (powerSequence_shortExact r P hr hP).map_of_exact ((evaluation _ _).obj ⟨n⟩)⟩

-- The Milnor difference for the kernel tower is exactly 1 - r·shift.
private theorem scalarSystem_milnor_zero (hc : IsDerivedCompleteAt (Q.obj P) r) :
    IsZero (Q.obj (countableMilnorFunctor.obj (scalarSystem r P))) := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (scalarSystem r P)
  apply (Triangle.isZero₁_iff_isIso₂ _ hδ).mpr
  change IsIso (milnorMap (fun _ : ℕ => Q.obj P)
    (fun n => Q.map ((scalarSystem r P).map (homOfLE (Nat.le_succ n)).op)))
  have h (n : ℕ) : Q.map ((scalarSystem r P).map (homOfLE (Nat.le_succ n)).op) =
      r • 𝟙 (Q.obj P) := by
    have e : (scalarSystem r P).map (homOfLE (Nat.le_succ n)).op = r • 𝟙 P :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun _ : ℕ => P) (fun _ => r • 𝟙 P) n
    exact (congrArg (fun g : P ⟶ P => Q.map g) e).trans
      ((Q.map_smul r (𝟙 P)).trans (congrArg (r • ·) (Q.map_id P)))
  erw [funext h]
  exact isDerivedCompleteAt_iff_isIso.mp hc

private def constantAugmentation : TowerAugmentation ((Functor.const ℕᵒᵖ).obj P) :=
  TowerAugmentation.ofCone (constCone ℕᵒᵖ P)

private theorem quasiIso_constantAugmentation : QuasiIso (constantAugmentation P).augmentationMap := by
  have : IsConnected ℕ := IsConnected.of_constant_of_preserves_morphisms fun _ h m n =>
    (h (homOfLE (Nat.zero_le m))).symm.trans (h (homOfLE (Nat.zero_le n)))
  have h (n : ℕ) : Epi (((Functor.const ℕᵒᵖ).obj P).map (homOfLE (Nat.le_succ n)).op) :=
    inferInstanceAs (Epi (𝟙 P))
  exact quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ P)

/-- In the strict Milnor model, the map from P is the composite of the
constant augmentation with the map induced by quotienting. -/
private def toMilnor : P ⟶ countableMilnorFunctor.obj (powerReductionTower r P) :=
  (constantAugmentation P).augmentationMap ≫
    countableMilnorFunctor.map (powerReductionProjection r P)

private theorem toMilnor_projection (n : ℕ) :
    toMilnor r P ≫ (projection n).app (powerReductionTower r P) =
      (powerReductionProjection r P).app ⟨n⟩ := by
  erw [toMilnor, Category.assoc, (projection n).naturality, ← Category.assoc,
    TowerAugmentation.augmentationMap_projection]
  exact Category.id_comp _

private theorem isIso_toMilnor (hr : IsRegular r) (hP : ∀ i, Module.Flat T (P.X i))
    (hc : IsDerivedCompleteAt (Q.obj P) r) : IsIso (Q.map (toMilnor r P)) := by
  have hs := countableMilnorFunctor_map_shortExact _ (powerSequence_shortExact r P hr hP)
  have hh : IsIso (Q.map (countableMilnorFunctor.map (powerReductionProjection r P))) :=
    (Triangle.isZero₁_iff_isIso₂ _ (DerivedCategory.triangleOfSES_distinguished hs)).mp
      (scalarSystem_milnor_zero r P hc)
  have := quasiIso_constantAugmentation P
  erw [toMilnor, Functor.map_comp]
  exact (asIso (Q.map (constantAugmentation P).augmentationMap) ≪≫
    @asIso _ _ _ _ _ hh).isIso_hom

/-- Derived completeness at r recovers the complex as the homotopy limit
of the positive power quotients. The projections are the actual quotient
maps. The isomorphism e allows any chosen flat model for the complex X. -/
public theorem powerReduction_milnor (hr : IsRegular r) (hP : ∀ i, Module.Flat T (P.X i))
    {X : DerivedCategory (ModuleCat.{u} T)} (e : X ≅ Q.obj P)
    (hc : IsDerivedCompleteAt X r) :
    let F := powerReductionTower r P
    ∃ δ, Triangle.mk (Pi.lift (fun n : ℕ =>
        e.hom ≫ Q.map ((powerReductionProjection r P).app ⟨n⟩)))
      (milnorMap (fun n : ℕ => Q.obj (F.obj ⟨n⟩))
        (fun n => Q.map (F.map (homOfLE (Nat.le_succ n)).op))) δ ∈
          distTriang (DerivedCategory (ModuleCat.{u} T)) := by
  intro F
  have hcP : IsDerivedCompleteAt (Q.obj P) r :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e r).mp hc
  have := isIso_toMilnor r P hr hP hcP
  let i := e ≪≫ asIso (Q.map (toMilnor r P))
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 F
  refine ⟨δ ≫ (shiftFunctor _ (1 : ℤ)).map i.inv, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ i (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · simp only [Triangle.mk_mor₁, Iso.refl_hom, Category.comp_id]
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, Pi.lift_comp_π, i, Iso.trans_hom, asIso_hom]
    erw [Pi.lift_comp_π, ← Functor.map_comp, toMilnor_projection]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [Triangle.mk_mor₃, Iso.refl_hom, Category.id_comp, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end Masullo.ADIV.PrimeComparison
