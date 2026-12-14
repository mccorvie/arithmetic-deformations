module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Rows

/-! Proposition I.1.7.2.1, p. 50. Naturality of the augmented rows of W
for simultaneous maps of smooth rings and semilinear maps on the coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory
open scoped TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory

section

variable {A B C : SmoothZ} {M : ModuleCat.{0} A.obj} {N : ModuleCat.{0} B.obj}
  {P : ModuleCat.{0} C.obj} (f : A ⟶ B)

/-- The map on completed coefficients is semilinear in the distinguished copy. -/
@[expose] def slotPull (k : ℕ) : slot A k →ₛₗ[f.hom.hom] slot B k where
  toFun := map f (id : Fin (k+1) → _)
  map_add' := map_add _
  map_smul' := by
    intro a x
    have h : map f (id : Fin (k+1) → _) (star A k a) = star B k (f.hom.hom a) :=
      (pdMap_of (reindex f id).isDPMorphism _).trans
        (congrArg (pdSystem (envelope B k).object.dividedPowers).of (reindex_vertex _ _ _ _))
    let z : complete (envelope A k).object := x
    change map f (id : Fin (k+1) → _) (star A k a * z) =
      star B k (f.hom.hom a) * map f (id : Fin (k+1) → _) z
    rw [map_mul, h]

variable (g : M →ₛₗ[f.hom.hom] N)

/-- Paper: Proposition I.1.7.2.1, p. 50. Both tensor factors vary with the algebra. -/
@[expose] def rowPull (k : ℕ) : rowTerm A M k →ₛₗ[f.hom.hom] rowTerm B N k :=
  TensorProduct.map (slotPull f k) g

private theorem pull_slot {k l : ℕ} (u : Fin (k+1) → Fin (l+1))
    (hu : u (Fin.last k) = Fin.last l) (x : slot A k) :
    slotPull f l (slotMap A u hu x) = slotMap B u hu (slotPull f k x) := by
  have e := map_comp (𝟙 A) f u (id : Fin (l+1) → _)
  have e' := map_comp f (𝟙 B) (id : Fin (k+1) → _) u
  rw [Category.id_comp] at e
  rw [Category.comp_id] at e'
  exact ConcreteCategory.congr_hom (e.trans e'.symm) x

private theorem rowTerm_induction {k : ℕ} {motive : rowTerm A M k → Prop}
    (x : rowTerm A M k) (tmul : ∀ a b, motive (a ⊗ₜ[A.obj] b : slot A k ⊗[A.obj] M))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  TensorProduct.inductionOn (motive := motive) x tmul add

/-- Naturality for any relabelling fixing the distinguished vertex. -/
theorem rowPull_map {k l : ℕ} (u : Fin (k+1) → Fin (l+1))
    (hu : u (Fin.last k) = Fin.last l) (x : rowTerm A M k) :
    rowPull f g l (rowMap A M u hu x) = rowMap B N u hu (rowPull f g k x) := by
  induction x using rowTerm_induction with
  | tmul a b => exact congrArg (fun z => z ⊗ₜ[B.obj] g b) (pull_slot f u hu a)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Pullback commutes with the alternating cofaces, including the augmentation. -/
theorem rowPull_step (k : ℕ) (x : rowTerm A M k) :
    rowPull f g (k+1) (rowStep A M k x) = rowStep B N k (rowPull f g k x) := by
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, rowPull_map]

/-- Pullback preserves the codegeneracy kernels. -/
theorem rowPull_mem (n : ℕ) (x : normalizedRow A M n) :
    rowPull f g (n+1) x.val ∈ normalizedRow B N n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker, rowDegeneracy] at hx ⊢
    intro i
    rw [← rowPull_map, hx i, map_zero]

private def normalizedPull (n : ℕ) : normalizedRow A M n →ₗ[ℤ] normalizedRow B N n :=
  (((rowPull f g (n+1)).comp (normalizedRow A M n).subtype).codRestrict _
    (rowPull_mem f g n)).toAddMonoidHom.toIntLinearMap

/-- Paper: Proposition I.1.7.2.1, p. 50. Pullback on normalized cochains in a fixed row. -/
def rowComplexMap : rowComplex A M ⟶ rowComplex B N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (normalizedPull f g n)) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    symm
    exact (rowComplex_d B N n (normalizedPull f g n x)).trans
      ((rowPull_step f g (n+1) x.val).symm.trans
        (congrArg (rowPull f g (n+2)) (rowComplex_d A M n x).symm)))

/-- On a normalized element the pullback acts by the two tensor factors. -/
theorem rowComplexMap_apply (n : ℕ) (x : normalizedRow A M n) :
    ((rowComplexMap f g).f n x).val = rowPull f g (n+1) x.val := by
  unfold rowComplexMap
  rfl

private theorem pull_identity (i : M →ₛₗ[RingHom.id A.obj] M) (hi : ∀ x, i x = x)
    (k : ℕ) (x : rowTerm A M k) : rowPull (𝟙 A) i k x = x := by
  induction x using rowTerm_induction with
  | tmul a b =>
    have ha : slotPull (𝟙 A) k a = a := ConcreteCategory.congr_hom (map_id A k) a
    exact congrArg₂ (fun z w => z ⊗ₜ[A.obj] w) ha (hi b)
  | add x y hx hy => rw [map_add, hx, hy]

/-- An identity on both factors gives the identity on normalized rows. -/
theorem rowComplexMap_id (i : M →ₛₗ[RingHom.id A.obj] M) (hi : ∀ x, i x = x) :
    rowComplexMap (M := M) (N := M) (𝟙 A) i = 𝟙 (rowComplex A M) := by
  ext n x : 3
  exact Subtype.ext ((rowComplexMap_apply (M := M) (N := M) (𝟙 A) i n x).trans (pull_identity i hi _ _))

variable (f' : B ⟶ C) (g' : N →ₛₗ[f'.hom.hom] P) (composite : M →ₛₗ[(f ≫ f').hom.hom] P)

private theorem pull_comp (he : ∀ x, composite x = g' (g x)) (k : ℕ) (x : rowTerm A M k) :
    rowPull (f ≫ f') composite k x = rowPull f' g' k (rowPull f g k x) := by
  induction x using rowTerm_induction with
  | tmul a b =>
    have ha : slotPull (f ≫ f') k a = slotPull f' k (slotPull f k a) :=
      ConcreteCategory.congr_hom (map_comp f f' (id : Fin (k+1) → _) id).symm a
    exact congrArg₂ (fun z w => z ⊗ₜ[C.obj] w) ha (he b)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Pullbacks on the actual normalized rows compose strictly. -/
theorem rowComplexMap_comp (he : ∀ x, composite x = g' (g x)) :
    rowComplexMap (f ≫ f') composite = rowComplexMap f g ≫ rowComplexMap f' g' := by
  ext n x : 3
  apply Subtype.ext
  exact (rowComplexMap_apply (f ≫ f') composite n x).trans ((pull_comp f g f' g' composite he _ _).trans
    ((congrArg (rowPull f' g' _) (rowComplexMap_apply f g n x).symm).trans
      (rowComplexMap_apply f' g' n _).symm))

/-- Pullback transports the inclusion of forms into the constants. -/
theorem rowPull_constants (x : M) :
    rowPull f g 1 (rowConstants A M x).val = (rowConstants B N (g x)).val := by
  rw [rowConstants_apply, rowConstants_apply]
  let a : slot A 1 := (1 : complete (envelope A 1).object)
  let b : slot B 1 := (1 : complete (envelope B 1).object)
  have e : slotPull f 1 a = b := map_one (map f (id : Fin (1+1) → _)).hom
  exact congrArg (fun z => z ⊗ₜ[B.obj] g x) e

/-- Paper: Proposition I.1.7.2.1, p. 50. The row augmentation is natural as a
cochain map for every algebra map and compatible pullback of forms. -/
theorem rowAugmentation_naturality (p : ModuleCat.of ℤ M ⟶ ModuleCat.of ℤ N)
    (hp : ∀ x, p x = g x) :
    (CochainComplex.single₀ _).map p ≫ rowAugmentation B N =
      rowAugmentation A M ≫ rowComplexMap f g := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((CochainComplex.single₀ _).map p).f 0 ≫ (rowAugmentation B N).f 0 =
    (rowAugmentation A M).f 0 ≫ (rowComplexMap f g).f 0
  rw [CochainComplex.single₀_map_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hA : (rowAugmentation A M).f 0 x = rowConstants A M x :=
    Subtype.ext (rowAugmentation_zero A M x)
  have hB : (rowAugmentation B N).f 0 (p x) = rowConstants B N (g x) :=
    (Subtype.ext (rowAugmentation_zero B N (p x))).trans (congrArg (rowConstants B N) (hp x))
  refine hB.trans ?_
  symm
  apply Subtype.ext
  exact (rowComplexMap_apply f g 0 _).trans
    ((congrArg (fun z : normalizedRow A M 0 => rowPull f g 1 z.val) hA).trans
      (rowPull_constants f g x))

end

end Masullo.ADII.Affine.ClassicalCech
