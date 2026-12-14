module

public import Masullo.GeneralBases.Sec6_SlotSpan
public import Mathlib.Algebra.Category.Grp.Basic

/-! Evaluation of a complex on an affine chart and the product rule on
its coefficient-valued generators. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

variable (F : Crystal S)
local notation:max "V" X:arg k:arg => (F.value X ⊗[Cris.B X] Cris.forms X k)

/-- The differential on the actual tensors before restriction of scalars. -/
@[expose] public def diff (X : Cris S) (k : ℕ) : V X k →+ V X (k+1) :=
  (X.covariantDifferential (F.connection X) k).hom.toAddMonoidHom

public theorem diff_sq (X : Cris S) (k : ℕ) (x : V X k) :
    diff F X (k+1) (diff F X k x) = 0 :=
  ConcreteCategory.congr_hom (F.differential_comp X k) x

private theorem diff_mul (X : Cris S) (k : ℕ) (a : X.B) (m : F.value X) (w : Fin k → X.B) :
    diff F X k (word F X (a • m) w) =
      a • diff F X k (word F X m w) + word F X m (Fin.cons a w) := by
  let z := fun i ↦ X.d (w i)
  let g := (X.exists_wedgeLeft z).choose
  have hd (m : F.value X) : diff F X k (word F X m w) = g.lTensor (F.value X) (F.connection X m) :=
    (X.existsUnique_covariantDifferential (F.connection X) k).exists.choose_spec m w
  rw [hd,hd,(F.connection X).leibniz, map_add, map_smul, LinearMap.lTensor_tmul,
    (X.exists_wedgeLeft z).choose_spec]
  exact congrArg (fun v ↦ a • g.lTensor (F.value X) (F.connection X m) + m ⊗ₜ[X.B] X.wedge v)
    (Fin.comp_cons X.d.toDerivation a w).symm

/-- The affine description of the value, maps and differential of a diagram. -/
public structure Model where
  D : Cris S ⥤ CochainComplex AddCommGrpCat.{u} ℕ
  read : ∀ X k, V X k ≃+ (D.obj X).X k
  d : ∀ X k x, (D.obj X).d k (k+1) (read X k x) = read X (k+1) (diff F X k x)
  map : ∀ {X Y} (f : X ⟶ Y) k m (w : Fin k → X.B),
    (D.map f).f k (read X k (word F X m w)) =
    read Y k (word F Y (res F f m) (f.hom ∘ w))

variable {F} (M : Model F) {X Y Z : Cris S}

@[expose] public def Model.pull (f : X ⟶ Y) (k : ℕ) : V X k →+ V Y k :=
  (M.read Y k).symm.toAddMonoidHom.comp
    (((M.D.map f).f k).hom.comp (M.read X k).toAddMonoidHom)

public theorem Model.read_pull (f : X ⟶ Y) (k : ℕ) (x : V X k) :
    M.read Y k (M.pull f k x) = (M.D.map f).f k (M.read X k x) :=
  (M.read Y k).apply_symm_apply _

private theorem Model.pull_word (f : X ⟶ Y) (k : ℕ) (m : F.value X) (w : Fin k → X.B) :
    M.pull f k (word F X m w) = word F Y (res F f m) (f.hom ∘ w) :=
  (M.read Y k).injective ((M.read_pull f k _).trans (M.map f k m w))

public theorem Model.pull_id (k : ℕ) (x : V X k) : M.pull (𝟙 X) k x = x := by
  apply (M.read X k).injective
  rw [M.read_pull, M.D.map_id]; rfl

public theorem Model.pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) (x : V X k) :
    M.pull g k (M.pull f k x) = M.pull (f ≫ g) k x := by
  apply (M.read Z k).injective
  rw [M.read_pull, M.read_pull, M.read_pull, M.D.map_comp]; rfl

public theorem Model.pull_diff (f : X ⟶ Y) (k : ℕ) (x : V X k) :
    M.pull f (k+1) (diff F X k x) = diff F Y k (M.pull f k x) := by
  apply (M.read Y (k+1)).injective
  rw [M.read_pull, ← M.d, ← M.d, M.read_pull]
  exact ConcreteCategory.congr_hom ((M.D.map f).comm k (k+1)).symm _

public theorem Model.pull_smul (f : X ⟶ Y) (k : ℕ) (a : X.B) (x : V X k) :
    M.pull f k (a • x) = f.hom a • M.pull f k x := by
  let r := (DistribSMul.toAddMonoidHom (V X k) a)
  let s := (DistribSMul.toAddMonoidHom (V Y k) (f.hom a))
  suffices (M.pull f k).comp r = s.comp (M.pull f k) from DFunLike.congr_fun this x
  apply word_ext F X k
  intro m w
  change M.pull f k (a • word F X m w) = f.hom a • M.pull f k (word F X m w)
  have hw : a • word F X m w = word F X (a • m) w := TensorProduct.smul_tmul' ..
  rw [hw, M.pull_word, M.pull_word, map_smulₛₗ]
  exact (TensorProduct.smul_tmul' ..).symm

variable {n : ℕ} (C : Line X n)

/-- Horizontal forms with a divided power as coefficient. -/
@[expose] public def Model.row (j k : ℕ) : V X k →+ V C.Y k :=
  (DistribSMul.toAddMonoidHom (V C.Y k) (C.Y.B.dividedPowers.dpow j C.t)).comp (M.pull C.incl k)

public theorem Model.row_word (j k : ℕ) (m : F.value X) (w : Fin k → X.B) :
    M.row C j k (word F X m w) = word F C.Y (C.coeffPow F j m) (C.incl.hom ∘ w) := by
  change C.Y.B.dividedPowers.dpow j C.t • M.pull C.incl k _ = _
  rw [M.pull_word]; exact TensorProduct.smul_tmul' ..

public theorem Model.row_zero (k : ℕ) (x : V X k) : M.row C 0 k x = M.pull C.incl k x := by
  change C.Y.B.dividedPowers.dpow 0 C.t • M.pull C.incl k _ = _
  rw [C.Y.B.dividedPowers.dpow_zero C.mem, one_smul]

/-- Differentiating a horizontal monomial splits off its vertical term. -/
public theorem Model.row_diff (j k : ℕ) (m : F.value X) (w : Fin k → X.B) :
    diff F C.Y k (M.row C (j+1) k (word F X m w)) =
    M.row C (j+1) (k+1) (diff F X k (word F X m w)) +
      word F C.Y (C.coeffPow F j m) (Fin.cons C.t (C.incl.hom ∘ w)) := by
  rw [M.row_word, Line.coeffPow, diff_mul]
  change _ = C.Y.B.dividedPowers.dpow (j+1) C.t • M.pull C.incl (k+1) _ + _
  rw [M.pull_diff, M.pull_word]
  congr 1
  let z := fun i ↦ C.Y.d (C.incl.hom (w i))
  let g := (C.Y.exists_wedgeLeft z).choose
  have h (a : C.Y.B) (u : F.value C.Y) :
      word F C.Y u (Fin.cons a (C.incl.hom ∘ w)) = u ⊗ₜ[C.Y.B] g (C.Y.d a) := by
    rw [(C.Y.exists_wedgeLeft z).choose_spec]
    exact congrArg (fun v ↦ u ⊗ₜ[C.Y.B] C.Y.wedge v) (Fin.comp_cons C.Y.d.toDerivation a _)
  rw [h,h,C.Y.d.map_dpow _ (Nat.succ_pos _) _ C.mem, Nat.succ_sub_one, map_smul,
    ← TensorProduct.smul_tmul]
  rfl

end Masullo.Slot
