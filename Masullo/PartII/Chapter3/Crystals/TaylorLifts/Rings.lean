module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6. Ring maps connecting the two precision diagrams. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : Normalization G)
  (C : DiagonalChart f) (a : ℕ)
namespace DiagonalChart

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The reduction of the completed envelope
is the quotient by the extended base ideal. -/
theorem completedReduction_quotient [Smooth f] (hc : G.IsICrystalline) :
    ∃ e : (C.completedEnvelope a N ⧸ G.I.map (algebraMap A _)) ≃+* C.completedPD a,
      ∀ x, e (Ideal.Quotient.mk _ x) = C.completedReduction a N x := by
  obtain ⟨e, he⟩ := C.completed_fibre a N hc
  let q := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (C.completedEnvelope a N) G.I
  let v := Algebra.TensorProduct.comm A (C.completedEnvelope a N) (A ⧸ G.I)
  refine ⟨(q.toRingEquiv.trans v.toRingEquiv).trans e.toRingEquiv, fun x => ?_⟩
  change e (v (Algebra.TensorProduct.quotIdealMapEquivTensorQuot _ _ (Ideal.Quotient.mk _ x))) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  exact he x

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The finite projection as a ring map. -/
@[expose] def precisionProjection (m r : ℕ+) :
    C.completedEnvelope a N →+* C.coefficient a N m r where
  toFun := C.project a N m r
  map_zero' := map_zero (Ideal.Quotient.factor _)
  map_one' := map_one (Ideal.Quotient.factor _)
  map_add' _ _ := map_add (Ideal.Quotient.factor _) _ _
  map_mul' _ _ := map_mul (Ideal.Quotient.factor _) _ _

/-- Every finite coefficient has a representative in the ordinary envelope. -/
theorem precisionProjection_onto (m r : ℕ+) :
    Function.Surjective (C.precisionProjection N a m r) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := C.precisionIdeal a N m r) y
  exact ⟨(C.precisionSystem a N).of x, rfl⟩

/-- The projection to precision `(m,r)` kills the m-th power of the base ideal. -/
theorem precisionProjection_kills (m r : ℕ+) :
    (G.I.map (algebraMap A (C.completedEnvelope a N))) ^ m.val ≤
      RingHom.ker (C.precisionProjection N a m r) := by
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤ C.precisionIdeal a N m r
    from le_sup_left) (Ideal.mem_map_of_mem _ hz)

/-- Projection to diagonal precision agrees with evaluation of the compatible family. -/
theorem precisionProjection_diag (k : ℕ) (x : C.completedEnvelope a N) :
    C.precisionProjection N a k.succPNat k.succPNat x = x.val k := by
  exact (C.precisionSystem a N).compat x (le_max_left k k)

private theorem proj_repr (m r : ℕ+) (x : C.completedEnvelope a N) (z : C.envelope a N)
    (h : Ideal.Quotient.mk ((C.precisionSystem a N).level (max m.natPred r.natPred)) z =
      x.val (max m.natPred r.natPred)) :
    C.precisionProjection N a m r x = Ideal.Quotient.mk (C.precisionIdeal a N m r) z := by
  let n := max m.natPred r.natPred
  have hm : m ≤ n.succPNat := (PNat.succPNat_natPred m) ▸ Nat.succPNat_mono (le_max_left _ _)
  have hr : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
  exact (congrArg (Ideal.Quotient.factor (C.precisionIdeal_le a N hm hr)) h.symm).trans
    (Ideal.Quotient.factor_mk _ _)

variable {C} {D : DiagonalChart f} {s t : SimplexCategory}

private theorem map_repr [Smooth f] (h : C.Refines D) (θ : s ⟶ t)
    (x : C.completedEnvelope s.len N) (z : C.envelope s.len N) (j : ℕ)
    (hz : Ideal.Quotient.mk ((C.precisionSystem s.len N).level j) z = x.val j) :
    Ideal.Quotient.mk ((D.precisionSystem t.len N).level j) (envelopeMap N h θ z) =
      (completedMap N h θ x).val j :=
  Ideal.quotientMap_mk.symm.trans
    (congrArg (coefficientMap N h θ (le_refl j.succPNat) (le_refl j.succPNat)) hz)

/-- Projection commutes with simultaneous substitutions and changes of precision. -/
theorem precisionProjection_natural [Smooth f] (h : C.Refines D) (θ : s ⟶ t)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) (x : C.completedEnvelope s.len N) :
    coefficientMap N h θ hm hr (C.precisionProjection N s.len m r x) =
      D.precisionProjection N t.len m' r' (completedMap N h θ x) := by
  let i := max m.natPred r.natPred
  let j := max m'.natPred r'.natPred
  have hj : j ≤ i := max_le_max (Nat.sub_le_sub_right hm 1) (Nat.sub_le_sub_right hr 1)
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x.val i)
  have hz' : Ideal.Quotient.mk ((C.precisionSystem s.len N).level j) z = x.val j :=
    (congrArg (Ideal.Quotient.factor ((C.precisionSystem s.len N).anti hj)) hz).trans
      ((C.precisionSystem s.len N).compat x hj)
  rw [proj_repr N C _ m r x z hz, proj_repr N D _ m' r' _ _ (map_repr N h θ x z j hz')]
  exact Ideal.quotientMap_mk

end DiagonalChart
end

namespace AdicComparison
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Joint" => (DiagonalChart B.toBase × SimplexCategory) × (WithTop ℕ+)ᵒᵈ
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Prec" => PrecisionIndex B.toBase

/-- The inclusion of all positive powers in the diagram with infinity. -/
@[expose] def positive : Tower ⥤ Joint where
  obj i := (i.1, OrderDual.toDual (↑(OrderDual.ofDual i.2) : WithTop ℕ+))
  map t := (t.1, homOfLE (WithTop.coe_le_coe.mpr (leOfHom t.2)))

/-- The completed rings before either kind of reduction. -/
@[expose] def completed : J ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (i.1.completedEnvelope i.2.len B.normalization)
  map t := CommRingCat.ofHom (DiagonalChart.completedMap B.normalization (leOfHom t.1) t.2)
  map_id i := by
    ext x
    exact congrArg (fun p => p x) ((PrismaticOpen.completedDiagram B.toBase B.normalization).map_id i)
  map_comp p q := by
    ext x
    exact congrArg (fun t => t x)
      ((PrismaticOpen.completedDiagram B.toBase B.normalization).map_comp p q)

/-- Projection from the completed diagram at a finite index. -/
@[expose] def proj (i : Prec) := i.1.1.precisionProjection B.normalization i.1.2.len i.2.1 i.2.2

/-- The diagram of actual finite coefficient rings. -/
@[expose] def coeff : Prec ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (i.1.1.coefficient i.1.2.len B.normalization i.2.1 i.2.2)
  map t := CommRingCat.ofHom (DiagonalChart.coefficientMap B.normalization (leOfHom t.1.1)
    t.1.2 (leOfHom t.2).1 (leOfHom t.2).2)
  map_id i := by
    ext x
    obtain ⟨y,rfl⟩ := i.1.1.precisionProjection_onto B.normalization i.1.2.len i.2.1 i.2.2 x
    exact (DiagonalChart.precisionProjection_natural B.normalization (leOfHom (𝟙 i.1.1))
      (𝟙 i.1.2) le_rfl le_rfl y).trans (congrArg (proj B i)
        (ConcreteCategory.congr_hom ((completed B).map_id i.1) y))
  map_comp := by
    intro i j k t u
    ext x
    obtain ⟨y,rfl⟩ := i.1.1.precisionProjection_onto B.normalization i.1.2.len i.2.1 i.2.2 x
    have h {i j : Prec} (v : i ⟶ j) (z : (completed B).obj i.1) :=
      DiagonalChart.precisionProjection_natural B.normalization (leOfHom v.1.1)
        v.1.2 (leOfHom v.2).1 (leOfHom v.2).2 z
    exact (h (t ≫ u) y).trans ((congrArg (proj B k)
      (ConcreteCategory.congr_hom ((completed B).map_comp t.1 u.1) y)).trans
        ((h u ((completed B).map t.1 y)).symm.trans (congrArg
          (DiagonalChart.coefficientMap B.normalization (leOfHom u.1.1)
            u.1.2 (leOfHom u.2).1 (leOfHom u.2).2) (h t y).symm)))

/-- The two diagrams are related by the canonical projections. -/
theorem proj_natural {i j : Prec} (t : i ⟶ j) (x : (completed B).obj i.1) :
    (coeff B).map t (proj B i x) = proj B j ((completed B).map t.1 x) :=
  DiagonalChart.precisionProjection_natural B.normalization (leOfHom t.1.1)
    t.1.2 (leOfHom t.2).1 (leOfHom t.2).2 x

/-- Whole affine charts viewed in the finite-precision site. -/
@[expose] def whole : (Prec)ᵒᵖ ⥤ PrismaticOpen B.normalization B.toBase where
  obj i := ⟨i.unop, ⊤⟩
  map t := ⟨t.unop, le_top⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Compatibility of the affine identification with every finite substitution. -/
theorem sections_natural {i j : Prec} (t : (whole B).obj (op j) ⟶ (whole B).obj (op i))
    (x : (coeff B).obj i) :
    (PrismaticOpen.crystalRings B.toBase B.normalization).map t.op
      ((Scheme.ΓSpecIso ((coeff B).obj i)).inv x) =
      (Scheme.ΓSpecIso ((coeff B).obj j)).inv ((coeff B).map t.indices x) := by
  let g := (coeff B).map t.indices
  have htop : (Spec.map g).appLE ⊤ ⊤ le_top = (Spec.map g).appTop := (Spec.map g).appLE_eq_app
  change (Spec.map g).appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso _).inv x) = _
  rw [htop]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g).symm x

end AdicComparison
end Masullo.ADIV
