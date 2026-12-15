module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Connection
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.RowMaps
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Multiplication

/-!
# Proposition I.1.7.2.1, p. 50. The vertical differential on normalized rows

In the proof of Proposition I.1.7.2.1, the old copies give the
horizontal cosimplicial structure and the last copy supplies the differential.
We take the flat coefficient connections and their compatibilities as input.
Only maps of the old copies extended by fixing the last copy are required to be
horizontal. In particular this condition does not apply to the contracting fold.

`Vertical.formRows` and `Vertical.formAugmentation` reproduce the private row
functors of `Sec7f`. Keeping `deRhamMap` as the underlying function of
`Vertical.formPull` makes the two presentations definitionally equal.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory ToricPresentation
open scoped TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory

namespace Vertical

open KaehlerDifferential

/-- The forms of the distinguished copy, with their module structure over it. -/
@[expose] def forms (A : SmoothZ) (q : ℕ) : ModuleCat.{0} A.obj :=
  ModuleCat.of A.obj (⋀[A.obj]^q (Ω[A.obj⁄ℤ]))

/-- The pullback chosen in the de Rham functor agrees with the semilinear
pullback used to express horizontality of a connection. -/
theorem deRhamMap_apply {A B : SmoothZ} (f : A ⟶ B) (q : ℕ) (ω : forms A q) :
    (deRhamMap f).f q ω = Connection.mapForms f.hom.hom q ω := by
  have e : ((deRhamMap f).f q).hom =
      (Connection.mapForms f.hom.hom q).toAddMonoidHom.toIntLinearMap := by
    refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
      (D ℤ A.obj) (span_range_derivation ℤ A.obj) q) ?_
    rintro _ ⟨b, rfl⟩
    refine (deRhamMap_smul_ιMulti_D f q (b 0) (fun i => b i.succ)).trans ?_
    symm
    exact (map_smulₛₗ (Connection.mapForms f.hom.hom q) (b 0) _).trans
      (congrArg (f.hom.hom (b 0) • ·) (Connection.mapForms_ιMulti_D f.hom.hom q
        (fun i => b i.succ)))
  exact LinearMap.congr_fun e ω

/-- Semilinear pullback with underlying function `deRhamMap` in degree `q`. -/
@[expose] def formPull {A B : SmoothZ} (f : A ⟶ B) (q : ℕ) :
    forms A q →ₛₗ[f.hom.hom] forms B q where
  toFun := (deRhamMap f).f q
  map_add' := map_add _
  map_smul' a ω := by
    rw [deRhamMap_apply, deRhamMap_apply]
    exact map_smulₛₗ _ a ω

/-- Identify the form factor of `rowPull` with that of `Connection.map`. -/
theorem formPull_eq {A B : SmoothZ} (f : A ⟶ B) (q : ℕ) :
    formPull f q = Connection.mapForms f.hom.hom q :=
  LinearMap.ext (deRhamMap_apply f q)

/-- Paper: Proposition I.1.7.2.1, p. 50. The normalized horizontal row of W in
form degree `q`, functorial for all maps between smooth rings. -/
@[expose] def formRows (q : ℕ) : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj A := rowComplex A (forms A q)
  map f := rowComplexMap f (formPull f q)
  map_id A := rowComplexMap_id _ fun x =>
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_id A) q) x
  map_comp f g := rowComplexMap_comp _ _ _ _ _ fun x =>
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_comp f g) q) x

/-- Paper: Proposition I.1.7.2.1, p. 50. Ordinary forms included as constants
in the old copies. -/
@[expose] def formAugmentation (q : ℕ) :
    deRham ⋙ HomologicalComplex.eval (ModuleCat ℤ) (.up ℕ) q ⋙ CochainComplex.single₀ _ ⟶
      formRows q where
  app A := rowAugmentation A (forms A q)
  naturality _ _ f := rowAugmentation_naturality f (formPull f q) ((deRhamMap f).f q) (fun _ => rfl)

end Vertical

/-- Paper: Proposition I.1.7.2.1, p. 50. Hypotheses on differentiation in the last
copy of the completed envelope, before extension to forms or normalization. -/
structure SlotConnections where
  /-- The connection for the action through the last vertex. -/
  conn : ∀ (A : SmoothZ) (k : ℕ), Connection A.obj (slot A k)
  /-- Curvature vanishes on coefficients. -/
  flat : ∀ A k, (conn A k).IsFlat
  /-- The coefficient of a constant form is horizontal. -/
  one : ∀ A k, (conn A k).toLinearMap (1 : complete (envelope A k).object) = 0
  /-- Relabelling the old copies, leaving the last one separate, is horizontal. -/
  old : ∀ (A : SmoothZ) {n m : ℕ} (f : Fin (n+1) → Fin (m+1)),
    (conn A (n+1)).IsHorizontal (conn A (m+1))
      (slotMap A (keepStar f) (by rw [keepStar, Fin.lastCases_last]))
  /-- The connections are compatible with every algebra map. -/
  pull : ∀ {A B : SmoothZ} (f : A ⟶ B) (k : ℕ),
    (conn A k).IsHorizontal (conn B k) (slotPull f k)

namespace SlotConnections

open Vertical

variable (c : SlotConnections)

/-- Differentiation before normalization. Keeping the `rowTerm` types visible
allows the row operators to act directly on the result. -/
@[expose] def termD (A : SmoothZ) (q k : ℕ) :
    rowTerm A (forms A q) k →ₗ[ℤ] rowTerm A (forms A (q+1)) k :=
  (c.conn A k).d q

/-- The extended connection commutes with each old-copy map on the full row. -/
theorem rowMap_d (A : SmoothZ) (q : ℕ) {n m : ℕ} (f : Fin (n+1) → Fin (m+1))
    (x : rowTerm A (forms A q) (n+1)) :
    rowMap A (forms A (q+1)) (keepStar f) (by rw [keepStar, Fin.lastCases_last])
        (c.termD A q (n+1) x) =
      c.termD A q (m+1) (rowMap A (forms A q) (keepStar f)
        (by rw [keepStar, Fin.lastCases_last]) x) :=
  Connection.map_d_linear _ ((Connection.isHorizontal_iff_linear _ _ _).mp (c.old A f)) q x

section

private theorem keepStar_succAbove {n : ℕ} (i : Fin (n+2)) :
    keepStar i.succAbove = i.castSucc.succAbove := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]

end

/-- Commutation with an individual horizontal coface in the indexing of `rowStep`. -/
theorem coface_d (A : SmoothZ) (q n : ℕ) (i : Fin (n+2)) (x : rowTerm A (forms A q) (n+1)) :
    rowMap A (forms A (q+1)) i.castSucc.succAbove
        (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)) (c.termD A q (n+1) x) =
      c.termD A q (n+2) (rowMap A (forms A q) i.castSucc.succAbove
        (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)) x) := by
  simpa only [keepStar_succAbove] using c.rowMap_d A q i.succAbove x

/-- The vertical differential commutes with the alternating horizontal differential. -/
theorem rowStep_d (A : SmoothZ) (q n : ℕ) (x : rowTerm A (forms A q) (n+1)) :
    rowStep A (forms A (q+1)) (n+1) (c.termD A q (n+1) x) =
      c.termD A q (n+2) (rowStep A (forms A q) (n+1) x) := by
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, coface_d]

/-- Paper: Proposition I.1.7.2.1, p. 50. Compatibility with the codegeneracies
makes the connection differential preserve the intersection of their kernels. -/
theorem d_mem (A : SmoothZ) (q n : ℕ) (x : normalizedRow A (forms A q) n) :
    c.termD A q (n+1) x.val ∈ normalizedRow A (forms A (q+1)) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker, rowDegeneracy] at hx ⊢
    intro i
    rw [c.rowMap_d, hx i, map_zero]

section

private def normalizedD (A : SmoothZ) (q n : ℕ) :
    normalizedRow A (forms A q) n →ₗ[ℤ] normalizedRow A (forms A (q+1)) n :=
  (c.termD A q (n+1) ∘ₗ ((normalizedRow A (forms A q) n).subtype.restrictScalars ℤ)).codRestrict
    ((normalizedRow A (forms A (q+1)) n).restrictScalars ℤ) (c.d_mem A q n)

end

/-- Paper: Proposition I.1.7.2.1, p. 50. Differentiating in the distinguished
copy gives a cochain map between consecutive normalized horizontal rows. -/
def rowD (A : SmoothZ) (q : ℕ) :
    rowComplex A (forms A q) ⟶ rowComplex A (forms A (q+1)) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (c.normalizedD A q n)) fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    exact (rowComplex_d A _ n (c.normalizedD A q n x)).trans
      ((c.rowStep_d A q n x.val).trans
        (congrArg (c.termD A q (n+2)) (rowComplex_d A _ n x).symm))

/-- The underlying map on normalized elements is exactly the connection differential. -/
theorem rowD_apply (A : SmoothZ) (q n : ℕ) (x : normalizedRow A (forms A q) n) :
    ((c.rowD A q).f n x).val = c.termD A q (n+1) x.val := by rfl

/-- Pullback commutes with differentiation before normalization. -/
theorem rowPull_d {A B : SmoothZ} (f : A ⟶ B) (q k : ℕ)
    (x : rowTerm A (forms A q) k) :
    rowPull f (formPull f (q+1)) k (c.termD A q k x) =
      c.termD B q k (rowPull f (formPull f q) k x) := by
  rw [formPull_eq, formPull_eq]
  exact (Connection.map_apply (slotPull f k) (q+1) _).symm.trans
    ((LinearMap.congr_fun (Connection.map_d (c.pull f k) q) x).trans
      (congrArg ((c.conn B k).d q) (Connection.map_apply (slotPull f k) q x)))

/-- Naturality for the actual pullback of normalized cochains. -/
theorem rowD_naturality {A B : SmoothZ} (f : A ⟶ B) (q : ℕ) :
    rowComplexMap f (formPull f q) ≫ c.rowD B q =
      c.rowD A q ≫ rowComplexMap f (formPull f (q+1)) := by
  ext n x : 3
  apply Subtype.ext
  exact (congrArg (c.termD B q (n+1)) (rowComplexMap_apply f (formPull f q) n x)).trans
    ((c.rowPull_d f q _ x.val).symm.trans
      (rowComplexMap_apply f (formPull f (q+1)) n ((c.rowD A q).f n x)).symm)

/-- Successive differentials vanish already on the full tensor products. -/
theorem termD_sq (A : SmoothZ) (q k : ℕ) (x : rowTerm A (forms A q) k) :
    c.termD A (q+1) k (c.termD A q k x) = 0 :=
  LinearMap.congr_fun ((c.conn A k).d_comp_d (c.flat A k) q) x

/-- Flatness of the coefficient connections gives square zero on normalized rows. -/
theorem rowD_sq (A : SmoothZ) (q : ℕ) : c.rowD A q ≫ c.rowD A (q+1) = 0 := by
  ext n x : 3
  exact Subtype.ext (c.termD_sq A q (n+1) x.val)

/-- On a form included as a constant, the connection term vanishes. -/
theorem termD_constants (A : SmoothZ) (q : ℕ) (ω : forms A q) :
    c.termD A q 1 (rowConstants A (forms A q) ω).val =
      (rowConstants A (forms A (q+1)) (KaehlerDifferential.deRhamDifferential (A := ℤ) q ω)).val := by
  refine (congrArg (c.termD A q 1) (rowConstants_apply A _ ω)).trans
    (Eq.trans ?_ (rowConstants_apply A (forms A (q+1)) _).symm)
  let u : slot A 1 := (1 : complete (envelope A 1).object)
  refine ((c.conn A 1).d_tmul q u ω).trans ?_
  rw [c.one, map_zero, zero_add]
  rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. The vertical cochain maps extend the
ordinary de Rham differential through the row augmentations. -/
theorem rowD_comm (A : SmoothZ) (q : ℕ) :
    (CochainComplex.single₀ _).map ((deRham.obj A).d q (q+1)) ≫
        rowAugmentation A (forms A (q+1)) =
      rowAugmentation A (forms A q) ≫ c.rowD A q := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((CochainComplex.single₀ _).map ((KaehlerDifferential.deRhamComplex ℤ A.obj).d q (q+1))).f 0 ≫
      (rowAugmentation A (forms A (q+1))).f 0 =
    (rowAugmentation A (forms A q)).f 0 ≫ (c.rowD A q).f 0
  rw [CochainComplex.single₀_map_f_zero, KaehlerDifferential.deRhamComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  symm
  exact (congrArg (c.termD A q 1) (rowAugmentation_zero A (forms A q) ω)).trans
    ((c.termD_constants A q ω).trans (rowAugmentation_zero A (forms A (q+1)) _).symm)

/-- Paper: Proposition I.1.7.2.1, p. 50. The vertical differential of W, natural
on smooth rings, on the normalized rows augmented by the de Rham complex. -/
def vertical : VerticalDifferential deRham formRows formAugmentation where
  d q :=
    { app A := c.rowD A q
      naturality _ _ f := c.rowD_naturality f q }
  sq q A := c.rowD_sq A q
  comm q A := c.rowD_comm A q

/-- Pointwise formula on an arbitrary normalized term of bidegree `(n,q)`. -/
theorem vertical_apply (A : SmoothZ) (q n : ℕ) (x : normalizedRow A (forms A q) n) :
    (((c.vertical.d q).app A).f n x).val = (c.conn A (n+1)).d q x.val :=
  c.rowD_apply A q n x

/-- On a normalized simple tensor the connection one-form is wedged on the
left, and the second term is ordinary differentiation of the form. -/
theorem vertical_tmul (A : SmoothZ) (q n : ℕ) (x : slot A (n+1)) (ω : forms A q)
    (hx : x ⊗ₜ[A.obj] ω ∈ normalizedRow A (forms A q) n) :
    (((c.vertical.d q).app A).f n (⟨x ⊗ₜ[A.obj] ω, hx⟩ : normalizedRow A (forms A q) n)).val =
      TensorProduct.map LinearMap.id ((Crystalline.leftWedge q).flip ω)
        ((c.conn A (n+1)).toLinearMap x) +
      x ⊗ₜ[A.obj] KaehlerDifferential.deRhamDifferential (A := ℤ) q ω :=
  (c.vertical_apply A q n _).trans ((c.conn A (n+1)).d_tmul q x ω)

end SlotConnections

end Masullo.ADII.Affine.ClassicalCech
