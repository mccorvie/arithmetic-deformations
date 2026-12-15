module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
public import StacksFrontier.Homology.DerivedComplete.AdicDerivedCompletionKoszul

/-!
Derived completeness of the small-site target. Comparison with the positive-power
Koszul tower of a derived complete source, including the projection identities.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

open CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard products

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance compatibilityFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

section

private theorem scalar_zero {R : Type u} [CommRing R] (r : D →+* R)
    (x : D) (hx : r x = 0) (M : ModuleCat.{u+1} R) :
    x • 𝟙 ((ModuleCat.restrictScalars r).obj M) = 0 := by
  ext y
  change r x • (show M from y) = (0 : M)
  rw [hx, zero_smul]

private theorem scalar_zero_derived {R : Type u} [CommRing R] (r : D →+* R)
    (x : D) (hx : r x = 0) (L : DerivedCategory (ModuleCat.{u+1} R)) :
    x • 𝟙 ((ModuleCat.restrictScalars r).mapDerivedCategory.obj L) = 0 := by
  let K := Q.objPreimage L
  let U := ModuleCat.restrictScalars.{u+1} r
  let M := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let e : U.mapDerivedCategory.obj L ≅ Q.obj M :=
    U.mapDerivedCategory.mapIso (Q.objObjPreimageIso L).symm ≪≫ U.mapDerivedCategoryFactors.app K
  have h : x • 𝟙 M = 0 :=
    HomologicalComplex.hom_ext _ _ (fun q => scalar_zero r x hx (K.X q))
  have h' := congrArg Q.map h
  rw [Functor.Linear.map_smul, Q.map_id, Q.map_zero] at h'
  rw [← cancel_mono e.hom, zero_comp, Linear.smul_comp, Category.id_comp]
  exact (show x • e.hom = e.hom ≫ (x • 𝟙 (Q.obj M)) by
    rw [Linear.comp_smul, Category.comp_id]).trans (by rw [h', comp_zero])

end

/-- The expected power of the PD ideal annihilates a finite level, in the derived category. -/
theorem level_killed (n : ℕ) (a : D) (ha : a ∈ P ^ (n+1)) :
    a • 𝟙 (level p γ g n) = 0 := by
  apply scalar_zero_derived (finiteScalars p γ g n)
  rw [finiteScalars_eq]
  change (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))).inv.hom
    (Ideal.Quotient.mk _ a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- The full target is derived p-complete, as the fibre of a map between products
of derived p-complete objects. -/
theorem crystallineSections_complete (hp : (p.val : D) ∈ P) :
    IsDerivedComplete P (crystallineSections p γ g hp) := by
  intro a ha
  have hn (n : ℕ) : IsNilpotent (a • (1 : End (level p γ g n))) := by
    refine ⟨n+1, End.ext ?_⟩
    rw [smul_id_pow, End.zero_asHom]
    exact level_killed p γ g n _ (Ideal.pow_mem_pow ha _)
  have hprod := isDerivedCompleteAt_pi (D := level p γ g)
    (fun n => isDerivedCompleteAt_of_isNilpotent (hn n))
  obtain ⟨δ, hδ⟩ := milnor p γ g
  exact isDerivedCompleteAt_of_distTriang hδ hprod hprod

section Comparison

private theorem match_triangles {A : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ]
    [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
    [HasProductsOfShape ℕ A] {U V : ℕ → A}
    (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    {L M : A} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n)
    (r : ∀ n, U n ≅ V n)
    (hr : ∀ n, s n ≫ (r n).hom = (r (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift a)
      (Pi.lift fun n => Pi.π U n - Pi.π U (n+1) ≫ s n) δ ∈ distTriang A)
    (k : ∃ δ, Triangle.mk (Pi.lift b)
      (Pi.lift fun n => Pi.π V n - Pi.π V (n+1) ≫ t n) δ ∈ distTriang A) :
    ∃ e : L ≅ M, ∀ n, e.hom ≫ b n = a n ≫ (r n).hom := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨ε, hε⟩ := k
  let R := Pi.mapIso r
  have hR : (Pi.lift fun n => Pi.π U n - Pi.π U (n+1) ≫ s n) ≫ R.hom =
      R.hom ≫ (Pi.lift fun n => Pi.π V n - Pi.π V (n+1) ≫ t n) := by
    apply Pi.hom_ext
    intro n
    simp only [R, Category.assoc, Pi.mapIso_hom_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Preadditive.comp_sub, Preadditive.sub_comp, Pi.mapIso_hom_π_assoc, hr]
  obtain ⟨u, hu, hv⟩ := complete_distinguished_triangle_morphism₁ _ _ hδ hε R.hom R.hom hR
  have : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u R.hom R.hom hu hR hv)
    hδ hε R.isIso_hom R.isIso_hom
  refine ⟨asIso u, fun n => ?_⟩
  have h' := congrArg (· ≫ Pi.π V n) hu.symm
  simpa only [Triangle.mk_mor₁, R, Category.assoc, Pi.mapIso_hom_π,
    Pi.lift_comp_π, Pi.lift_comp_π_assoc] using! h'

end Comparison

open KoszulCoefficientTower

variable (L : DerivedCategory (ModuleCat.{u+1} D))

local notation "seqP" => (fun _ : Fin 1 => (p.val : D))

/-- The positive-power, one-generator Koszul tower for a source over the same base.
It uses a representative of the source and stays in the raised module universe. -/
@[expose] def reductions : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} D) :=
  (coefficientKoszulTower seqP).obj (Q.objPreimage L) ⋙ Q

/-- The canonical maps to the Koszul stages in the chosen model. -/
@[expose] def reduce (n : ℕ) : L ⟶ (reductions p L).obj (op n) :=
  (Q.objObjPreimageIso L).inv ≫ Q.map ((coefficientKoszulAugmentation seqP n).app
    (Q.objPreimage L))

/-- A derived p-complete source and level isomorphisms commuting with the successive
transitions suffice. The resulting comparison can be chosen to induce these exact maps. -/
theorem comparison_of_complete (hc : IsDerivedComplete P L)
    (r : ∀ n : ℕ, (reductions p L).obj (op n) ≅ level p γ g n)
    (hr : ∀ n, (reductions p L).map (homOfLE (Nat.le_succ n)).op ≫ (r n).hom =
      (r (n+1)).hom ≫ transition p γ g n) :
    ∃ e : L ≅ crystallineSections p γ g (Ideal.mem_span_singleton_self _),
      ∀ n, e.hom ≫ leg p γ g n = reduce p L n ≫ (r n).hom := by
  let K := Q.objPreimage L
  let F := (coefficientKoszulTower seqP).obj K
  let U := (KoszulCompletion.coefficientCompletionUnit seqP).app K
  have hk : IsDerivedComplete (Ideal.span (Set.range seqP)) (Q.obj K) := by
    rw [Set.range_const]
    exact complete_of_iso _ (Q.objObjPreimageIso L).symm hc
  have : QuasiIso U :=
    AdicKoszul.coefficientCompletionUnit_quasiIso_of_isDerivedComplete seqP K hk
  obtain ⟨e, he⟩ := match_triangles
    (U := fun n => Q.obj (F.obj (op n))) (V := level p γ g)
    (fun n => Q.map (F.map (homOfLE (Nat.le_succ n)).op)) (transition p γ g)
    (fun n => Q.map ((CountableMilnorTower.projection n).app F)) (leg p γ g)
    r hr (CountableMilnorTower.map_quasiIso_and_milnor_triangle.2 F) (milnor p γ g)
  refine ⟨(Q.objObjPreimageIso L).symm ≪≫ asIso (Q.map U) ≪≫ e, fun n => ?_⟩
  have h : U ≫ (CountableMilnorTower.projection n).app F =
      (coefficientKoszulAugmentation seqP n).app K :=
    CountableMilnorTower.augmentationNatTrans_projection _ _ _
      (fun X j => coefficientKoszulAugmentation_transition seqP X (j+1) j
        (Nat.le_succ j)) K n
  change ((Q.objObjPreimageIso L).inv ≫ Q.map U ≫ e.hom) ≫ leg p γ g n =
    ((Q.objObjPreimageIso L).inv ≫ Q.map ((coefficientKoszulAugmentation seqP n).app K)) ≫
      (r n).hom
  erw [Category.assoc, Category.assoc, he, ← Q.map_comp_assoc, h, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower
