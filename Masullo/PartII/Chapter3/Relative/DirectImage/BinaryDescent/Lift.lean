module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Principal
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Diagram
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Substitutions by arbitrary lifts
of marked sections into a bounded PD thickening. -/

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
local notation "slots[" X "," i "]" => Fin (SimplexCategory.len i + 1) × DiagonalChart.V (SmoothChart.chart X)

/-- All marked sections, in all slots of a truncated PD presentation. -/
@[expose] public def gen (X : SmoothChart g) (i : Δ) (n : ℕ+) :
    MvPolynomial (slots[X,i]) (R₀) →+* B[X,i,n] :=
  (cut X i n).comp P[X,i].algebraMap.toRingHom

variable {n m : ℕ+} {T : DividedPowerRing.{u}}

/-- A PD map on a truncated presentation is determined on the polynomial ring. -/
public theorem cut_ext {f g : B[X,i,n] →+* T}
    (hf : B[X,i,n].dividedPowers.IsDPMorphism T.dividedPowers f)
    (hg : B[X,i,n].dividedPowers.IsDPMorphism T.dividedPowers g)
    (h : f.comp (gen X i n) = g.comp (gen X i n)) : f = g := by
  have he := dp_ext P[X,i] T (hf.comp _ (cut_dp X i n)) (hg.comp _ (cut_dp X i n)) h
  apply RingHom.ext
  intro y
  obtain ⟨z, rfl⟩ := (show Function.Surjective (cut X i n) from Ideal.Quotient.mk_surjective) y
  exact RingHom.congr_fun he z

/-- The localized substitution is PD if and only if it is PD on numerators. -/
public theorem loc_dp_iff {u : Poly[X]} (f : thick X i n u →+* T) :
    (thick X i n u).dividedPowers.IsDPMorphism T.dividedPowers f ↔
      B[X,i,n].dividedPowers.IsDPMorphism T.dividedPowers
        (f.comp (loc X i n.val u)) :=
  (cutPowers X i n).isDPMorphism_mapOfIsLocalization_iff
    (.powers (atSlot X i n.val 0 u)) (away X i n.val u) T.dividedPowers f

/-- The same generator test for maps on a localized truncation. -/
public theorem thick_ext {u : Poly[X]} {f g : thick X i n u →+* T}
    (hf : (thick X i n u).dividedPowers.IsDPMorphism T.dividedPowers f)
    (hg : (thick X i n u).dividedPowers.IsDPMorphism T.dividedPowers g)
    (h : (f.comp (loc X i n.val u)).comp (gen X i n) =
      (g.comp (loc X i n.val u)).comp (gen X i n)) : f = g := by
  have e := cut_ext ((loc_dp_iff f).mp hf) ((loc_dp_iff g).mp hg) h
  exact loc_ext (i := i) (n := n.val) (u := u) (fun z => RingHom.congr_fun e z)

/-- A map killing the distinguished ideal is PD to the trivial PD ring. -/
public theorem closed_dp {R : Type u} [CommRing R] (t : T →+* R)
    (ht : T.ideal ≤ RingHom.ker t) :
    T.dividedPowers.IsDPMorphism (botDPRing R).dividedPowers t := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr ht, ?_⟩
  intro k z hz
  have h : t z = 0 := ht hz
  have h' : t z ∈ (botDPRing R).ideal := by rw [h]; exact Ideal.zero_mem _
  by_cases hk : k = 0
  · erw [hk, T.dividedPowers.dpow_zero hz, (botDPRing R).dividedPowers.dpow_zero h', map_one]
  · erw [h, (botDPRing R).dividedPowers.dpow_eval_zero hk]
    exact (RingHom.mem_ker.mp (ht (T.dividedPowers.dpow_mem hk hz))).symm

/-- A prescription of lifts of the coordinates over a map of closed
fibres extends to the factorial quotient at the same order. -/
public theorem cut_lift (X : SmoothChart g) (i : Δ) (n : ℕ+)
    (T : DividedPowerRing.{u}) (hT : (pdSystem T.dividedPowers).level n.val = ⊥)
    {R : Type u} [CommRing R] (t : T →+* R) (ht : RingHom.ker t = T.ideal)
    (a : Γ(X.test, X.chart.U) →+* R) (b : MvPolynomial (slots[X,i]) (R₀) →+* T)
    (hb : t.comp b = a.comp ((aug X i n).comp (gen X i n))) :
    ∃ f : B[X,i,n] →+* T, B[X,i,n].dividedPowers.IsDPMorphism T.dividedPowers f ∧
      f.comp (gen X i n) = b ∧ t.comp f = a.comp (aug X i n) := by
  have he : (aug X i n).comp (gen X i n) =
      MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
        (fun v : slots[X,i] => v.2.val) :=
    (pdAugmentation_exists X.chart i n).exists.choose_spec.2
  have h : (RingHom.ker ((aug X i n).comp (gen X i n))).map b ≤ T.ideal := by
    rw [← ht, Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hb, RingHom.comp_apply,
      RingHom.mem_ker.mp hv, map_zero]
  rw [he] at h
  obtain ⟨k, hk, hd⟩ := AffineCharts.envelope_exists P[X,i] T b h
    (AffineCharts.isDPMorphism_bot _ _)
  have hu : F[X,i].level n.val ≤ RingHom.ker k := by
    have := pd_le hd n.val
    rw [hT] at this
    exact this
  let f : B[X,i,n] →+* T := Ideal.Quotient.lift _ k hu
  have hf : B[X,i,n].dividedPowers.IsDPMorphism T.dividedPowers f :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ (cut X i n) _ rfl (cut_dp X i n) hd
  have hg : f.comp (gen X i n) = b := hk
  refine ⟨f, hf, hg, cut_ext (T := botDPRing R) ((closed_dp t ht.ge).comp _ hf)
    (closed_dp (a.comp (aug X i n)) ?_) ?_⟩
  · intro z hz
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp ((aug_ker X i n).ge hz), map_zero]
  · exact (congrArg t.comp hg).trans hb


private theorem unit_lift {R : Type u} [CommRing R] (n : ℕ+)
    (hT : (pdSystem T.dividedPowers).level n.val = ⊥)
    (t : T →+* R) (ht : RingHom.ker t = T.ideal) (hs : Function.Surjective t)
    {z : T} (hz : IsUnit (t z)) : IsUnit z := by
  obtain ⟨y, hy⟩ := hs (↑hz.unit⁻¹)
  have h : z * y - 1 ∈ T.ideal := by
    rw [← ht, RingHom.mem_ker, map_sub, map_one, map_mul, hy, hz.mul_val_inv, sub_self]
  have hn : IsNilpotent (z * y - 1) := by
    refine ⟨n.val, Ideal.mem_bot.mp ?_⟩
    rw [← hT, ← T.dividedPowers.factorial_mul_dpow_eq_pow h]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, T.dividedPowers.dpow_mem_pdFiltration h, rfl⟩
  have hu := hn.isUnit_add_right_of_commute isUnit_one (Commute.all _ _)
  rw [sub_add_cancel] at hu
  exact (IsUnit.mul_iff.mp hu).1

/-- Substitution extends uniquely across the localization if its closed
fibre factors through the chosen open. -/
public theorem thick_lift (X : SmoothChart g) (i : Δ) (n : ℕ+) (u : Poly[X])
    (T : DividedPowerRing.{u}) (hT : (pdSystem T.dividedPowers).level n.val = ⊥)
    {R : Type u} [CommRing R] (t : T →+* R) (ht : RingHom.ker t = T.ideal)
    (hs : Function.Surjective t) (a : Γ(X.test, X.chart.U) →+* R) (hu : IsUnit (a (evaluate X u)))
    (b : MvPolynomial (slots[X,i]) (R₀) →+* T)
    (hb : t.comp b = a.comp ((aug X i n).comp (gen X i n))) :
    ∃ f : thick X i n u →+* T, (thick X i n u).dividedPowers.IsDPMorphism T.dividedPowers f ∧
      (f.comp (loc X i n.val u)).comp (gen X i n) = b ∧
      t.comp (f.comp (loc X i n.val u)) = a.comp (aug X i n) := by
  obtain ⟨p, hp, he, hg⟩ := cut_lift X i n T hT t ht a b hb
  let q : Q[X,i,n.val] →+* T := p
  have h : IsUnit (q (atSlot X i n.val 0 u)) :=
    unit_lift n hT t ht hs (by
      refine (show t (q (atSlot X i n.val 0 u)) = a (evaluate X u) from ?_).symm ▸ hu
      exact (RingHom.congr_fun hg _).trans (congrArg a (aug_slot X i n 0 u)))
  let f : away X i n.val u →+* T := IsLocalization.Away.lift _ h
  have hd : f.comp (loc X i n.val u) = q := RingHom.ext fun v =>
    IsLocalization.Away.lift_eq (S := away X i n.val u) (g := q) (atSlot X i n.val 0 u) h v
  refine ⟨f, (loc_dp_iff _).mpr ?_, ?_, ?_⟩
  · erw [hd]
    exact hp
  · erw [hd]
    exact he
  · erw [hd]
    exact hg

/-- Surjectivity descends to a pair of compatible principal localizations. -/
public theorem loc_surj {R S L U : Type u} [CommRing R] [CommRing S]
    [CommRing L] [CommRing U] (b : R →+* S) (hb : Function.Surjective b) (r : R)
    [Algebra R L] [IsLocalization.Away r L] [Algebra S U] [IsLocalization.Away (b r) U]
    (f : L →+* U) (e : ∀ v, f (algebraMap R L v) = algebraMap S U (b v)) :
    Function.Surjective f := by
  let M := Submonoid.powers r
  have : IsLocalization (M.map b) U := by
    rw [show M.map b = Submonoid.powers (b r) from Submonoid.map_powers b r]
    infer_instance
  have h : f = IsLocalization.map U b M.le_comap_map := by
    apply IsLocalization.ringHom_ext M
    exact RingHom.ext fun x => (e x).trans (IsLocalization.map_eq M.le_comap_map x).symm
  rw [h]
  exact IsLocalization.map_surjective_of_surjective M L U hb

/-- Every marked section on the actual open lifts to the localized
truncation of the original chart. -/
public theorem localized_surj (a : X ⟶ Z) (ha : IsOpenImmersion a.map)
    {u : Poly[X]} (hu : Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test))
    (i : Δ) (n : ℕ+) (t : thick X i n u →+* Γ(Z.test, Z.chart.U))
    (he : ∀ b : B[X,i,n], t (loc X i n.val u b) = a.map.appLE _ _ a.lands (aug X i n b)) :
    Function.Surjective t := by
  let := (a.map.appLE _ _ a.lands).hom.toAlgebra
  let b : Q[X,i,n.val] →+* Γ(X.test, X.chart.U) := aug X i n
  have : IsLocalization.Away (b (atSlot X i n.val 0 u)) Γ(Z.test, Z.chart.U) := by
    erw [show b (atSlot X i n.val 0 u) = evaluate X u from aug_slot X i n 0 u]
    exact principal a ha hu
  refine loc_surj (L := away X i n.val u) b ?_ (atSlot X i n.val 0 u) t he
  intro y
  obtain ⟨v, hv⟩ := X.chart.generates y
  exact ⟨atSlot X i n.val 0 v, (aug_slot X i n 0 v).trans hv⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
