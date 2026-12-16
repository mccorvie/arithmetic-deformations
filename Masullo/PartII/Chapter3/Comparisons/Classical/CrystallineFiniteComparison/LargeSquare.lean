module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeStep

/-! Semilinear maps of large diagrams in integer degrees. -/
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory HomologicalComplex
universe u
variable {C : Type u} [SmallCategory C] {R T : Type u} [CommRing R] [CommRing T]
    (q : R →+* T) {K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    {L : CochainComplex (C ⥤ ModuleCat.{u} T) ℕ}
local notation:max "W" F:arg => Functor.obj (Functor.whiskeringRight C _ _) F
local notation "E" => ComplexShape.embeddingUpNat
local notation "D" => ModuleCat.restrictScalars q

/-- The induced map of larger diagrams. -/
@[expose] public def largeMap {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ} (a : K ⟶ M) :
    largeDiagram K ⟶ largeDiagram M :=
  let H := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  ObjectProperty.homMk ((H.mapHomologicalComplex _).map (extendMap a E))

private theorem extend_commute
    {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ} {N : CochainComplex (C ⥤ ModuleCat.{u} T) ℕ}
    (a : K ⟶ M) (b : L ⟶ N)
    (s : K ⟶ ((W D).mapHomologicalComplex _).obj L)
    (t : M ⟶ ((W D).mapHomologicalComplex _).obj N)
    (h : s ≫ ((W D).mapHomologicalComplex _).map b = a ≫ t) :
    (extendMap s E ≫ (mapHomologicalComplexExtendIso (W D) L E).hom) ≫
      ((W D).mapHomologicalComplex _).map (extendMap b E) =
    extendMap a E ≫ (extendMap t E ≫ (mapHomologicalComplexExtendIso (W D) N E).hom) := by
  rw [← cancel_mono (mapHomologicalComplexExtendIso (W D) N E).inv,
    Category.assoc, mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← extendMap_comp, ← extendMap_comp, h]

/-- Enlargement preserves commutativity of a semilinear cochain square. -/
public theorem largeStep_commute
    {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ} {N : CochainComplex (C ⥤ ModuleCat.{u} T) ℕ}
    (a : K ⟶ M) (b : L ⟶ N)
    (s : K ⟶ ((W D).mapHomologicalComplex _).obj L)
    (t : M ⟶ ((W D).mapHomologicalComplex _).obj N)
    (h : s ≫ ((W D).mapHomologicalComplex _).map b = a ≫ t) :
    largeStep q s ≫ (W D).mapCochainComplexPlus.map (largeMap b) =
      largeMap a ≫ largeStep q t := by
  let H := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  have he := congrArg (H.mapHomologicalComplex _).map (extend_commute q a b s t h)
  rw [Functor.map_comp, Functor.map_comp (H.mapHomologicalComplex _) (extendMap a E)] at he
  exact ObjectProperty.hom_ext _ he

/-- Enlargement and extension by zero preserve a quasi-isomorphism. -/
public theorem largeMap_quasiIso {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ} (a : K ⟶ M)
    (ha : QuasiIso a) : QuasiIso (largeMap a).hom := by
  let H := ModuleCat.uliftFunctor.{u+1,u} R
  have he := (quasiIso_extendMap_iff a E).mpr ha
  apply (quasiIso_iff_evaluation _).mpr
  intro c
  let J := (evaluation C (ModuleCat.{u} R)).obj c
  have : QuasiIso ((J.mapHomologicalComplex (.up ℤ)).map (extendMap a E)) :=
    (quasiIso_iff_evaluation (extendMap a E)).mp he c
  exact inferInstanceAs (QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map
    ((J.mapHomologicalComplex (.up ℤ)).map (extendMap a E))))

/-- The map in a nonnegative degree acts by the original chart morphism
in the coordinates of the canonical extension isomorphisms. -/
public theorem largeMap_app {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    (a : K ⟶ M) (d : ℕ) (c : C) :
    ((largeMap a).hom.f (d : ℤ)).app c =
      (ModuleCat.uliftFunctor.{u+1,u} R).map
        (((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom).app c ≫
          (a.f d).app c ≫ ((M.extendXIso E (i := d) (i' := (d : ℤ)) rfl).inv).app c) :=
  congrArg (ModuleCat.uliftFunctor.{u+1,u} R).map
    (NatTrans.congr_app (extendMap_f a E (i := d) (i' := (d : ℤ)) rfl) c)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
