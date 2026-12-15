module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Cover
public import Masullo.PartII.Chapter3.Relative.DirectImage.Fibre
public import TauCeti.RingTheory.DividedPowers.Extension
import Mathlib.RingTheory.Localization.Algebra
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. A principal localization of a
factorial truncation is a bounded PD thickening of the open test. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "Q[" X "," i "," n "]" => D[X,i] ⧸ System.level F[X,i] n
local notation "R₀" => A ⧸ G.I
local notation "Poly[" X "]" => MvPolynomial (DiagonalChart.V (SmoothChart.chart X)) (R₀)

local notation "B[" X "," i "," n "]" => Fibre.tr D[X,i] n

/-- On a principal open test the chart pullback on sections is localization. -/
public theorem principal (a : X ⟶ Z) (ha : IsOpenImmersion a.map)
    {r : Γ(X.test, X.chart.U)} (hr : Set.range a.map = (X.test.basicOpen r : Set X.test)) :
    letI := (a.map.appLE _ _ a.lands).hom.toAlgebra
    IsLocalization.Away r Γ(Z.test, Z.chart.U) := by
  let f := a.map
  let e := (f.appIso Z.chart.U).symm.commRingCatIsoToRingEquiv
  let d := a.map.appLE _ _ a.lands
  let := d.hom.toAlgebra
  apply (IsLocalization.isLocalization_iff_of_ringEquiv (.powers r) e).mpr
  have he : f ''ᵁ Z.chart.U = X.test.basicOpen r := by
    rw [Z.whole]
    exact TopologicalSpace.Opens.ext ((Set.image_univ (f := ⇑f)).trans hr)
  have h := Scheme.Hom.appLE_appIso_inv f a.lands
  change @IsLocalization.Away _ _ r _ _ (d ≫ (f.appIso Z.chart.U).inv).hom.toAlgebra
  dsimp only [d, f] at *
  rw [h]
  exact X.chart.affine.isLocalization_of_eq_basicOpen r _ he

/-- The unlocalized truncation with its canonical divided powers. -/
@[expose] public def cut (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    D[X,i] →+* B[X,i,n] := Ideal.Quotient.mk (F[X,i].level n.val)

/-- The truncation map respects divided powers. -/
public theorem cut_dp (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    D[X,i].dividedPowers.IsDPMorphism B[X,i,n].dividedPowers (cut X i n) :=
  let h := truncationIdeal_isSubDPIdeal D[X,i] ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  DividedPowers.Quotient.isDPMorphism D[X,i].dividedPowers ((inf_eq_left.mpr h.isSubideal).symm ▸ h)

/-- Evaluation from a truncated PD envelope to its closed fibre. -/
@[expose] public def aug (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    B[X,i,n] →+* Γ(X.test, X.chart.U) :=
  (pdAugmentation_exists X.chart i n).exists.choose

/-- The distinguished ideal is exactly the kernel of evaluation. -/
public theorem aug_ker (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    RingHom.ker (aug X i n) = B[X,i,n].ideal :=
  (pdAugmentation_exists X.chart i n).exists.choose_spec.1

/-- Every slot of the augmentation recovers the same test sections. -/
public theorem aug_slot (X : SmoothChart g) (i : Δ) (n : ℕ+) (s : Fin (i.len+1)) (u : Poly[X]) :
    aug X i n (atSlot X i n.val s u) = evaluate X u := by
  have h := RingHom.congr_fun (pdAugmentation_exists X.chart i n).exists.choose_spec.2
    (MvPolynomial.rename (Prod.mk s) u)
  erw [MvPolynomial.eval₂Hom_rename] at h
  exact h

/-- Quotient PD structure written on the actual factorial quotient. -/
@[expose] public def cutPowers (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    DividedPowers (D[X,i].ideal.map (Ideal.Quotient.mk (F[X,i].level n.val))) :=
  B[X,i,n].dividedPowers

/-- Localized truncation with the extended divided powers. -/
@[expose] public def thick (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X]) :
    DividedPowerRing.{u} :=
  DividedPowerRing.of (away X i n.val u) _
    ((cutPowers X i n).mapOfIsLocalization (.powers (atSlot X i n.val 0 u))
      (away X i n.val u))

/-- The canonical map to the localized truncation respects divided powers. -/
public theorem loc_dp (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X]) :
    B[X,i,n].dividedPowers.IsDPMorphism (thick X i n u).dividedPowers (loc X i n.val u) :=
  (cutPowers X i n).isDPMorphism_mapOfIsLocalization (.powers (atSlot X i n.val 0 u))
    (away X i n.val u)

open scoped Pointwise in
/-- Localization preserves the factorial bound. -/
public theorem thick_bound (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X]) :
    (pdSystem (thick X i n u).dividedPowers).level n.val = ⊥ := by
  let f : B[X,i,n] →+* thick X i n u := loc X i n.val u
  have hd := (loc_dp X i n u).map_pdFiltration_eq
    (show B[X,i,n].ideal.map f = (thick X i n u).ideal from rfl) n.val
  change (n.val.factorial : thick X i n u) • (thick X i n u).dividedPowers.pdFiltration n.val = ⊥
  change _ = (thick X i n u).dividedPowers.pdFiltration n.val at hd
  erw [← hd, ← map_natCast f, ← Ideal.map_pointwise_smul]
  exact (congrArg (Ideal.map f) (Fibre.bound D[X,i] n)).trans Ideal.map_bot


private theorem localized_kernel {R S T L : Type u} [CommRing R] [CommRing S]
    [CommRing T] [CommRing L] (b : R →+* S) (r : R)
    [Algebra R L] [IsLocalization.Away r L] [Algebra S T] [IsLocalization.Away (b r) T] :
    ∃ t : L →+* T, RingHom.ker t = (RingHom.ker b).map (algebraMap R L) ∧
      t.comp (algebraMap R L) = (algebraMap S T).comp b := by
  have h := Submonoid.map_powers b r
  exact ⟨_, IsLocalization.ker_map T b h, RingHom.ext fun x => IsLocalization.map_eq (M := .powers r)
    (T := .powers (b r)) (g := b) (h.symm ▸ (Submonoid.powers r).le_comap_map) x⟩

/-- The augmentation of the localized thickening lands in the section
ring of the actual test, and its kernel is the distinguished PD ideal. -/
public theorem localized_augmentation (a : X ⟶ Z) (ha : IsOpenImmersion a.map)
    {u : Poly[X]} (hu : Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test))
    (i : Δ) (n : ℕ+) :
    ∃ t : thick X i n u →+* Γ(Z.test, Z.chart.U), RingHom.ker t = (thick X i n u).ideal ∧
      ∀ b : B[X,i,n], t (loc X i n.val u b) = a.map.appLE _ _ a.lands (aug X i n b) := by
  let d := (a.map.appLE _ _ a.lands).hom
  let := d.toAlgebra
  let b : Q[X,i,n.val] →+* Γ(X.test, X.chart.U) := aug X i n
  have : IsLocalization.Away (b (atSlot X i n.val 0 u)) Γ(Z.test, Z.chart.U) := by
    erw [show b (atSlot X i n.val 0 u) = evaluate X u from aug_slot X i n 0 u]
    exact principal a ha hu
  obtain ⟨t, ht, he⟩ := localized_kernel (L := away X i n.val u) (T := Γ(Z.test, Z.chart.U))
    b (atSlot X i n.val 0 u)
  refine ⟨t, ?_, fun x => RingHom.congr_fun he x⟩
  exact ht.trans (congrArg (Ideal.map (loc X i n.val u)) (aug_ker X i n))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
