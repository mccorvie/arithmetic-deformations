module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Crystal
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! Synchronized vertex and edge tests at the same factorial order. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

section Tests
open AffineCharts

-- Use the construction in §4.1 with specified coordinates and order.
private theorem test_exists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (v : Fin (a.len+1) → C.V → T.B)
    (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ k : (C.pdEnvelope a.len).object ⟶ T.B,
      k.toRingHom.comp (C.pdEnvelope a.len).structureMap.toRingHom = algebraMap R₀ T.B ∧
      k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom =
        MvPolynomial.eval₂Hom (algebraMap R₀ T.B) (fun i => v i.1 i.2) ∧
      (ρ.toRingHom.comp T.augmentation.toRingHom).comp
        (k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom) =
          MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun i => i.2.val) := by
  let D := C.pdEnvelope a.len
  let base : (B.ring ⧸ B.prism.I) →+* T.B := algebraMap R₀ T.B
  let b : MvPolynomial (Fin (a.len+1) × C.V) (B.ring ⧸ B.prism.I) →+* T.B :=
    MvPolynomial.eval₂Hom base (fun i => v i.1 i.2)
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase C.U)
    (fun i : Fin (a.len+1) × C.V => i.2.val)
  have he : (ρ.toRingHom.comp T.augmentation.toRingHom).comp b = ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (congrArg ρ (T.augmentation.commutes z)).trans (RingHom.congr_fun hρ z)
    · intro i
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hv _ _
  have hK : (RingHom.ker ε).map b ≤ T.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.ker_eq]
    intro x hx
    exact RingHom.mem_ker.mpr (ρ.injective (((RingHom.congr_fun he x).trans
      (RingHom.mem_ker.mp hx)).trans (map_zero ρ).symm))
  obtain ⟨k, hk, hd⟩ := envelope_exists D T.B b hK (isDPMorphism_bot _ _)
  refine ⟨DividedPowers.DPMorphism.mk' hd, ?_, hk, ?_⟩
  · change k.comp D.structureMap.toRingHom = _
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, hk]
    exact RingHom.ext (fun z => MvPolynomial.eval₂Hom_C _ _ z)
  · change (ρ.toRingHom.comp T.augmentation.toRingHom).comp (k.comp D.algebraMap.toRingHom) = ε
    rw [hk]
    exact he

private theorem bound (T : Cris S) : ∃ n : ℕ+, (pdSystem T.B.dividedPowers).level n.val = ⊥ := by
  obtain ⟨m,n,h⟩ := T.bounded
  exact ⟨max m n, factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h⟩

private def level (T : Cris S) := (bound T).choose

private theorem make_test (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (m r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ k : (C.pdEnvelope a.len).object ⟶ T.B,
      IsEvaluation (B := B) (C := C) ρ T a m r k ∧
      ∀ i j, k.toRingHom ((C.pdEnvelope a.len).algebraMap.toRingHom
        (MvPolynomial.X (i,j))) = v i j := by
  obtain ⟨k, hb, hk, he⟩ := test_exists hρ T a v hv
  refine ⟨k, ⟨hb, he, ?_⟩, fun i j => (RingHom.congr_fun hk (MvPolynomial.X (i,j))).trans
    (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  let q := C.reduction a.len B.normalization
  change C.precisionIdeal a.len B.normalization m r ≤ RingHom.ker (k.toRingHom.comp q)
  rw [DiagonalChart.precisionIdeal]
  refine sup_le ?_ ?_
  · obtain ⟨e, he⟩ := C.discrete_fibre a.len B.normalization
    intro x hx
    have hx' := Ideal.map_mono (Ideal.pow_le_self m.ne_zero) hx
    show k.toRingHom (C.reduction a.len B.normalization x) = 0
    rw [← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero, map_zero]
  · intro x hx
    have hl := C.reduction_upper a.len B.normalization r (Ideal.mem_map_of_mem q hx)
    have hh := pd_le k.isDPMorphism r.val hl
    have hz : (pdSystem T.B.dividedPowers).level (level T).val = ⊥ := (bound T).choose_spec
    exact Ideal.mem_bot.mp (hz ▸ (pdSystem T.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr) hh)

/-- A list of lifts evaluated at first parameter precision. -/
structure ListTest (ρ : S.R ≃+* Γ(B.scheme, C.U)) (T : Cris S) (a : SimplexCategory) (n : ℕ+) where
  k : (C.pdEnvelope a.len).object ⟶ T.B
  good : IsEvaluation (B := B) (C := C) ρ T a 1 n k
  bound : (pdSystem T.B.dividedPowers).level n.val = ⊥

variable {T U : Cris S} {a b : SimplexCategory} {n : ℕ+}

/-- The chosen coordinate lift at the indicated position of the list. -/
@[expose] def ListTest.x (l : ListTest (C := C) ρ T a n) (i : Fin (a.len+1)) (v : C.V) :=
  l.k.toRingHom ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X (i,v)))

private theorem exists_list (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (n : ℕ+) (hn : level T ≤ n)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ l : ListTest (B := B) (C := C) ρ T a n, ∀ i j, l.x i j = v i j := by
  obtain ⟨k, hk, hx⟩ := make_test hρ T a 1 n hn v hv
  have hz : (pdSystem T.B.dividedPowers).level (level T).val = ⊥ := (bound T).choose_spec
  exact ⟨⟨k, hk, le_bot_iff.mp (((pdSystem T.B.dividedPowers).anti
    (show (level T).val ≤ n.val from hn)).trans hz.le)⟩, hx⟩

/-- A simplex vertex selecting one of the two first-order faces. -/
@[expose] def pick (s : WalkingPair) : SimplexCategory.mk 0 ⟶ .mk 1 :=
  SimplexCategory.Hom.mk (OrderHom.const _ (s.casesOn 0 1))

/-- Both first-order pullbacks are evaluations of the same pair of lifts. -/
theorem paired_lists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T U : Cris S) (f : WalkingPair → (T ⟶ U)) :
    ∃ (n : ℕ+) (l : ListTest (B := B) (C := C) ρ T (.mk 0) n)
      (r : ListTest (B := B) (C := C) ρ U (.mk 1) n),
      ∀ s i v, r.x ((pick s).toOrderHom i) v = (f s).hom (l.x i v) := by
  let n := max (level T) (level U)
  let x := fun v : C.V => (T.surjective (ρ.symm v.val)).choose
  have hx (v : C.V) : ρ (T.augmentation (x v)) = v.val :=
    (congrArg ρ (T.surjective (ρ.symm v.val)).choose_spec).trans (ρ.apply_symm_apply _)
  let w : Fin 2 → WalkingPair := Fin.cons .left (fun _ => .right)
  obtain ⟨l, hl⟩ := exists_list hρ T (.mk 0) n (le_max_left _ _) (fun _ => x) (fun _ => hx)
  obtain ⟨r, hr⟩ := exists_list hρ U (.mk 1) n (le_max_right _ _)
    (fun i v => (f (w i)).hom (x v)) (fun i v =>
      (congrArg ρ (DFunLike.congr_fun (f (w i)).over (x v))).trans (hx v))
  refine ⟨n, l, r, ?_⟩
  intro s i v
  rw [hr, hl]
  cases s <;> rfl

/-- The index of a list in the factorial diagram. -/
@[expose] def ix (C : DiagonalChart B.toBase) (a : SimplexCategory) (n : ℕ+) : Tower :=
  ((C,a), OrderDual.toDual n)

/-- Use the list as a test of the given affine reduction. -/
@[expose] def ListTest.test (l : ListTest (C := C) ρ T a n) : FibreTest B C S ρ :=
  ⟨⟨a, 1, n, T, l.k⟩, isFibreTest_iff.mpr l.good⟩

/-- The scalar of a test is evaluation on representatives. -/
theorem ListTest.scalar (l : ListTest (C := C) ρ T a n) (x : C.envelope a.len B.normalization) :
    l.test.scalar ((Scheme.ΓSpecIso _).inv
      (Ideal.Quotient.mk (C.precisionIdeal a.len B.normalization 1 n) x)) =
      l.k.toRingHom (C.reduction a.len B.normalization x) :=
  (l.test.scalar_apply x).trans (congrArg (fun k : (C.pdEnvelope a.len).object ⟶ T.B =>
    k.toRingHom (C.reduction a.len B.normalization x))
    (LiftedChart.lift_mk (B := B) (C := C) (S := S) (a := a) (m := 1) (r := n) l.k))

end Tests
end Masullo.ADIV.FibreConnection
