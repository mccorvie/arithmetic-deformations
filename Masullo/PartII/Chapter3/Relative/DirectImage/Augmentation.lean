module

public import Masullo.PartII.Chapter3.Relative.MixedDiagonal
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Residue

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2. The augmentation of a completed chart and its finite splittings. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.Fibre
open AlgebraicGeometry CategoryTheory Crystalline
open scoped AlgebraicGeometry TensorProduct Pointwise
universe u

section Limit

private theorem unit_of_coordinates {R : Type u} [CommRing R] (F : System R) (x : F.limit)
    (h : ∀ i, IsUnit (x.val i)) : IsUnit x := by
  let y : F.limit := ⟨fun i => ↑(h i).unit⁻¹, TauCeti.mem_ringTowerLimit.mpr fun i => by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    have hw : F.step i (x.val (i+1)) = x.val i := TauCeti.mem_ringTowerLimit.mp x.property i
    rw [IsUnit.unit_spec, ← hw, ← map_mul, IsUnit.val_inv_mul, map_one]⟩
  exact isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext (funext fun i => (h i).mul_val_inv)⟩

private theorem local_of_nil {R S : Type u} [CommRing R] [CommRing S]
    (F : System R) (p : F.limit →+* S) (hp : Function.Surjective p)
    (hn : ∀ x ∈ RingHom.ker p, ∀ i, IsNilpotent (x.val i)) :
    IsLocalHom p := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := hp (↑hx.unit⁻¹)
  have h : 1 - x * y ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hy, IsUnit.mul_val_inv, sub_self]
  apply isUnit_of_mul_isUnit_left (y := y)
  apply unit_of_coordinates
  intro i
  have hi : IsNilpotent (1 - (x * y).val i) := hn _ h i
  simpa only [sub_sub_cancel] using hi.isUnit_one_sub

private theorem first_level (B : DividedPowerRing.{u}) :
    (pdSystem B.dividedPowers).level 1 = B.ideal := by
  change (Nat.factorial 1 : B) • B.dividedPowers.pdFiltration 1 = _
  rw [B.dividedPowers.pdFiltration_one, Nat.factorial_one, Nat.cast_one, one_smul]

private theorem local_first (B : DividedPowerRing.{u}) :
    let F := pdSystem B.dividedPowers
    IsLocalHom ((Pi.evalRingHom (fun k => B ⧸ F.level k) 1).comp F.limit.subtype) := by
  intro F
  refine local_of_nil F _ (fun z => ?_) (fun x hx i => ?_)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨F.of b, rfl⟩
  · have h1 : x.val 1 = 0 := RingHom.mem_ker.mp hx
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (i+1))
    have hz : b ∈ F.level 1 := Ideal.Quotient.eq_zero_iff_mem.mp
      ((congrArg (Ideal.Quotient.factor (F.anti (Nat.succ_pos i))) hb).trans
        ((F.compat x (Nat.succ_pos i)).trans h1))
    have hi : b ∈ B.ideal := (first_level B) ▸ hz
    have hbi : Ideal.Quotient.mk (F.level i) b = x.val i :=
      (congrArg (F.step i) hb).trans (F.compat x (Nat.le_succ i))
    refine ⟨i, ?_⟩
    rw [← hbi, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      ← B.dividedPowers.factorial_mul_dpow_eq_pow hi]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, B.dividedPowers.dpow_mem_pdFiltration hi, rfl⟩

private theorem reduction_properties {R B S : Type u} [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] (I : Ideal R) [Algebra (R ⧸ I) S] (p : B →+* S)
    (e : TensorProduct R (R ⧸ I) B ≃ₐ[R ⧸ I] S) (he : ∀ b, e (1 ⊗ₜ[R] b) = p b) :
    Function.Surjective p ∧ RingHom.ker p = I.map (algebraMap R B) := by
  let q := Ideal.Quotient.mk (I.map (algebraMap R B))
  let u := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  let v := Algebra.TensorProduct.comm R B (R ⧸ I)
  let w := (u.toRingEquiv.trans v.toRingEquiv).trans e.toRingEquiv
  have hw : p = w.toRingHom.comp q := by
    refine RingHom.ext fun b => ?_
    change p b = e (v (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
      (Ideal.Quotient.mk _ b)))
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
    exact (he b).symm
  rw [hw]
  exact ⟨w.surjective.comp Ideal.Quotient.mk_surjective,
    (RingHom.ker_comp_of_injective q w.injective).trans Ideal.mk_ker⟩

end Limit

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : Normalization G)
variable (C : DiagonalChart g) (a : SimplexCategory)
local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C (SimplexCategory.len a))
local notation "F" => pdSystem (DividedPowerRing.dividedPowers D)

/-- Evaluation at positive factorial order. -/
@[expose] public def projection (n : ℕ+) : C.completedPD a.len →+* factorialPDBase C a n :=
  (Pi.evalRingHom (fun k => (D) ⧸ (F).level k) n.val).comp (F).limit.subtype

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The chosen affine presentation admits
simultaneous sections of the residue maps at every positive order. -/
public theorem split [Smooth g] :
    ∃ s : Γ(Y, C.U) →+* C.completedPD a.len,
      ∀ n : ℕ+, (pdAugmentation_exists C a n).exists.choose.comp ((projection C a n).comp s) = RingHom.id _ := by
  classical
  let := (openScalars g C.U).toAlgebra
  let π : MvPolynomial (Fin (a.len+1) × C.V) (A ⧸ G.I) →ₐ[A ⧸ G.I] Γ(Y, C.U) :=
    MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨z,hz⟩ := C.generates b
    exact ⟨MvPolynomial.rename (fun v : C.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  have : Algebra.Smooth (A ⧸ G.I) Γ(Y, C.U) :=
    show (openScalars g C.U).Smooth from
      (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
        (g.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  obtain ⟨s, -, hs⟩ := PDCoordinate.smooth_section π (C.pdEnvelope a.len) hπ
  refine ⟨s, fun n => RingHom.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hπ x
  let w := (C.pdEnvelope a.len).algebraMap.toRingHom z
  let q := Ideal.Quotient.mk ((F).level n.val)
  obtain ⟨b, hb⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    ((s (π z)).val n.val)
  have he : Ideal.Quotient.mk ((F).level 1) b = Ideal.Quotient.mk _ w :=
    (congrArg (Ideal.Quotient.factor ((F).anti n.pos)) hb).trans
      (((F).compat (s (π z)) n.pos).trans (hs z))
  have hw : b - w ∈ (D).ideal := (first_level (D)) ▸ Ideal.Quotient.eq.mp he
  have hq : q (b - w) ∈ RingHom.ker (pdAugmentation_exists C a n).exists.choose := by
    rw [(pdAugmentation_exists C a n).exists.choose_spec.1]
    exact Ideal.mem_map_of_mem q hw
  have e : (pdAugmentation_exists C a n).exists.choose (q b) = (pdAugmentation_exists C a n).exists.choose (q w) := by
    rw [map_sub] at hq
    exact (RingHom.sub_mem_ker_iff _).mp hq
  exact (congrArg (pdAugmentation_exists C a n).exists.choose hb.symm).trans
    (e.trans (RingHom.congr_fun (pdAugmentation_exists C a n).exists.choose_spec.2 z))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The first augmentation identifies D₁ with R. -/
public theorem first_bijective [Smooth g] : Function.Bijective (pdAugmentation_exists C a 1).exists.choose := by
  obtain ⟨s, hs⟩ := split C a
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, fun x =>
    ⟨projection C a 1 (s x), RingHom.congr_fun (hs 1) x⟩⟩
  rw [(pdAugmentation_exists C a 1).exists.choose_spec.1]
  change (D).ideal.map (Ideal.Quotient.mk ((F).level 1)) = ⊥
  rw [first_level, Ideal.map_quotient_self]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The kernel of the reduction to the completed
PD ring is the extended base ideal, nilpotent at every finite precision. -/
private theorem local_reduction [Smooth g] (hc : G.IsICrystalline) :
    Function.Surjective (C.completedReduction a.len N) ∧ IsLocalHom (C.completedReduction a.len N) := by
  obtain ⟨e, he⟩ := C.completed_fibre a.len N hc
  obtain ⟨hs, hk⟩ := reduction_properties G.I _ e he
  refine ⟨hs, local_of_nil (C.precisionSystem a.len N) _ hs ?_⟩
  intro x hx i
  let T := C.precisionSystem a.len N
  let r := algebraMap A (C.envelope a.len N)
  let v := (Pi.evalRingHom (fun k => C.envelope a.len N ⧸ T.level k) i).comp T.limit.subtype
  have h : (G.I.map (T.of.comp r)) ^ (i+1) ≤ RingHom.ker v := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show (G.I ^ i.succPNat.val).map r ≤ T.level i from le_sup_left)
      (Ideal.mem_map_of_mem _ hz)
  have hmem : x ∈ G.I.map (T.of.comp r) := hk.le hx
  exact ⟨i+1, RingHom.mem_ker.mp (h (Ideal.pow_mem_pow hmem _))⟩

/-- The map to the open obtained by applying the two reductions and the first augmentation. -/
@[expose] public def evaluation [Smooth g] : C.completedEnvelope a.len N →+* Γ(Y, C.U) :=
  (pdAugmentation_exists C a 1).exists.choose.comp ((projection C a 1).comp (C.completedReduction a.len N))

/-- The augmentation to the open is surjective and reflects units. -/
public theorem evaluation_properties [Smooth g] (hc : G.IsICrystalline) :
    Function.Surjective (evaluation N C a) ∧ IsLocalHom (evaluation N C a) := by
  obtain ⟨hs, hl⟩ := local_reduction N C a hc
  have ht : Function.Surjective (projection C a 1) := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(F).of b, rfl⟩
  have h₁ : IsLocalHom (projection C a 1) := local_first (D)
  have h₂ : IsLocalHom (pdAugmentation_exists C a 1).exists.choose := by
    let e := RingEquiv.ofBijective (pdAugmentation_exists C a 1).exists.choose (first_bijective C a)
    exact ⟨fun x hx => (isUnit_map_iff e x).mp hx⟩
  exact ⟨(first_bijective C a).surjective.comp (ht.comp hs),
    ⟨fun x hx => hl.map_nonunit x (h₁.map_nonunit _ (h₂.map_nonunit _ hx))⟩⟩

end Masullo.ADIV.RelativeDiagonal.Fibre
