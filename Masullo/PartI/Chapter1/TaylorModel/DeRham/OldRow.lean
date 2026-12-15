module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.RowMaps
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Multiplication

/-! Proposition I.1.7.2.1, p. 50.
The horizontal part of the map from normalized classical cochains to W.
Adjoin the distinguished last copy and tensor with the unit in form degree zero.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory SimplexCategory ToricPresentation
open scoped Simplicial TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory

section

variable (A : SmoothZ) {p q : ℕ}

/-- Paper: Proposition I.1.7.2.1, p. 50. Include the old vertices of Vᵖ, leaving the
last copy of A free. The target carries its A-action through this last copy. -/
def oldSlot (p : ℕ) : (nerve A).obj ⦋p⦌ →+ slot A (p+1) :=
  (map (𝟙 A) (Fin.castSucc : Fin (p+1) → _)).hom.toLinearMap.toAddMonoidHom

/-- The underlying completed PD map uses the inclusion of the first p+1 vertices. -/
theorem oldSlot_apply (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    oldSlot A p x = map (𝟙 A) (Fin.castSucc : Fin (p+1) → _) x := by
  unfold oldSlot
  rfl

/-- An element of the ith old copy goes to the same copy in the larger envelope. -/
theorem oldSlot_vertex (i : Fin (p+1)) (a : A.obj) :
    oldSlot A p ((pdSystem (envelope A p).object.dividedPowers).of (vertex A i a)) =
      (pdSystem (envelope A (p+1)).object.dividedPowers).of (vertex A i.castSucc a) := by
  have h := reindex_vertex (𝟙 A) Fin.castSucc i a
  refine (pdMap_of (reindex (𝟙 A) Fin.castSucc).isDPMorphism (vertex A i a)).trans ?_
  exact congrArg (fun z => (pdSystem (envelope A (p+1)).object.dividedPowers).of z) h

/-- A square of label maps respecting the old vertices commutes after completion,
also when the algebra changes. -/
theorem oldSlot_map {B : SmoothZ} (f : A ⟶ B) (u : Fin (p+1) → Fin (q+1))
    (v : Fin (p+2) → Fin (q+2)) (hv : ∀ i, v i.castSucc = (u i).castSucc)
    (x : (nerve A).obj ⦋p⦌) :
    map f v (oldSlot A p x) = oldSlot B q (map f u x) := by
  have e := map_comp (𝟙 A) f (Fin.castSucc : Fin (p+1) → _) v
  have e' := map_comp f (𝟙 B) u Fin.castSucc
  rw [Category.id_comp, show v ∘ Fin.castSucc = Fin.castSucc ∘ u from funext hv] at e
  rw [Category.comp_id] at e'
  exact ConcreteCategory.congr_hom (e.trans e'.symm) x

/-- Identifying the distinguished vertex with the last old vertex retracts the inclusion. -/
theorem oldSlot_injective (p : ℕ) : Function.Injective (oldSlot A p) := by
  let r : Fin (p+2) → Fin (p+1) := Fin.lastCases (Fin.last p) id
  have hr : r ∘ Fin.castSucc = id := by
    funext i
    simp only [r, Function.comp_apply, Fin.lastCases_castSucc]
  have he := map_comp (𝟙 A) (𝟙 A) (Fin.castSucc : Fin (p+1) → _) r
  rw [Category.id_comp, hr, map_id] at he
  have hl : Function.LeftInverse (fun x : slot A (p+1) => map (𝟙 A) r x) (oldSlot A p) :=
    fun x => ConcreteCategory.congr_hom he x
  exact hl.injective

variable {M : ModuleCat.{0} A.obj} (m : M)

/-- Tensor the old coefficients with a fixed element on the distinguished copy. -/
def oldRowTerm (p : ℕ) : (nerve A).obj ⦋p⦌ →+ rowTerm A M (p+1) :=
  ((TensorProduct.mk A.obj (slot A (p+1)) M).flip m).toAddMonoidHom.comp (oldSlot A p)

/-- The component formula before normalization. -/
theorem oldRowTerm_apply (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    oldRowTerm A m p x = oldSlot A p x ⊗ₜ[A.obj] m := by
  unfold oldRowTerm
  rfl

/-- Horizontal cofaces skip an old vertex, fixing the last copy. -/
theorem oldRowTerm_coface (i : Fin (p+2)) (x : (nerve A).obj ⦋p⦌) :
    rowMap A M i.castSucc.succAbove (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i))
      (oldRowTerm A m p x) = oldRowTerm A m (p+1) ((nerve A).map (δ i) x) :=
  congrArg (fun z : slot A (p+2) => z ⊗ₜ[A.obj] m)
    (oldSlot_map A (𝟙 A) (δ i).toOrderHom i.castSucc.succAbove
      (fun _ => Fin.castSucc_succAbove_castSucc) x)

/-- Horizontal codegeneracies identify adjacent old vertices only. -/
theorem oldRowTerm_codegeneracy (i : Fin (p+1)) (x : (nerve A).obj ⦋p+1⦌) :
    rowDegeneracy A M i (oldRowTerm A m (p+1) x) =
      oldRowTerm A m p ((nerve A).map (σ i) x) :=
  congrArg (fun z : slot A (p+1) => z ⊗ₜ[A.obj] m)
    (oldSlot_map A (𝟙 A) (σ i).toOrderHom (keepStar (σ i).toOrderHom)
      (fun j => by rw [keepStar, Fin.lastCases_castSucc]) x)

/-- The inclusion takes normalized elements into the joint codegeneracy kernel. -/
theorem oldRowTerm_mem (p : ℕ) (x : normalizedTerm (nerve A) p) :
    oldRowTerm A m p x.val ∈ normalizedRow A M p := by
  cases p with
  | zero => exact Submodule.mem_top
  | succ p =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    rw [oldRowTerm_codegeneracy, hx i, map_zero]

/-- Naturality on coefficients for simultaneous maps of the ring and the module. -/
theorem oldRowTerm_pull {B : SmoothZ} {N : ModuleCat.{0} B.obj}
    (f : A ⟶ B) (g : M →ₛₗ[f.hom.hom] N) (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    rowPull f g (p+1) (oldRowTerm A m p x) =
      oldRowTerm B (g m) p ((diagram.map f).app ⦋p⦌ x) :=
  congrArg (fun z : slot B (p+1) => z ⊗ₜ[B.obj] g m)
    (oldSlot_map A f (id : Fin (p+1) → _) id (fun _ => rfl) x)

end

section

variable (A : SmoothZ) {M : ModuleCat.{0} A.obj} (m : M)

/-- The differential of the integral complex acts by the alternating cofaces of V. -/
theorem integral_d_val (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((integral.obj A).d p (p+1) x).val =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • (nerve A).map (δ i) x.val := by
  have hd : (normalize (nerve A)).d p (p+1) = ModuleCat.ofHom (differential (nerve A) p) :=
    CochainComplex.of_d (fun n => ModuleCat.of _ (normalizedTerm (nerve A) n))
      (fun n => ModuleCat.ofHom (differential (nerve A) n)) p
  change ((normalize (nerve A)).d p (p+1) x).val = _
  rw [hd]
  change (differential (nerve A) p x).val = _
  simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

/-- On normalized representatives, inclusion commutes with the alternating sum. -/
theorem oldRowTerm_step (p : ℕ) (x : normalizedTerm (nerve A) p) :
    oldRowTerm A m (p+1) ((integral.obj A).d p (p+1) x).val =
      rowStep A M (p+1) (oldRowTerm A m p x.val) := by
  simp only [integral_d_val, map_sum, map_zsmul, rowStep, LinearMap.sum_apply,
    LinearMap.smul_apply, oldRowTerm_coface]

-- The source has the restricted scalar action along ℤ → Ŝ.
private def integralHom {X Y : ModuleCat.{0} ℤ} (f : X →+ Y) : X ⟶ Y :=
  ModuleCat.ofHom (X := X) (Y := Y) { f with
    map_smul' := fun a x =>
      (congrArg f (int_smul_eq_zsmul X.isModule a x)).trans
        ((map_zsmul f a x).trans (int_smul_eq_zsmul Y.isModule a (f x)).symm) }

private def normalizedOld (p : ℕ) : normalizedTerm (nerve A) p →+ normalizedRow A M p :=
  ((oldRowTerm A m p).comp (normalizedTerm (nerve A) p).subtype.toAddMonoidHom).codRestrict
    (normalizedRow A M p).toAddSubmonoid (oldRowTerm_mem A m p)

/-- Include normalized cochains by tensoring with a fixed coefficient in the last slot. -/
def oldRowWith : integral.obj A ⟶ rowComplex A M :=
  CochainComplex.ofHom (fun p => integralHom (normalizedOld A m p)) (fun p => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (oldRowTerm_step A m p x).trans (rowComplex_d A M p (normalizedOld A m p x)).symm)

/-- The map on normalized cochains is the restriction of the coefficient formula. -/
theorem oldRowWith_apply (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((oldRowWith A m).f p x).val = oldRowTerm A m p x.val := by
  unfold oldRowWith
  rfl

/-- A map of algebras acts on the classical cochains by reindexing with the identity. -/
theorem integral_map_val {B : SmoothZ} (f : A ⟶ B) (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((integral.map f).f p x).val = (diagram.map f).app ⦋p⦌ x.val :=
  normalizeMap_apply_val (diagram.map f) p x

/-- A semilinear change of coefficients transports the horizontal inclusion. -/
theorem oldRowWith_naturality {B : SmoothZ} {N : ModuleCat.{0} B.obj} (f : A ⟶ B)
    (g : M →ₛₗ[f.hom.hom] N) (n : N) (h : g m = n) :
    integral.map f ≫ oldRowWith B n = oldRowWith A m ≫ rowComplexMap f g := by
  subst n
  ext p x : 3
  apply Subtype.ext
  refine (oldRowWith_apply B (g m) p ((integral.map f).f p x)).trans ?_
  refine (congrArg (oldRowTerm B (g m) p) (integral_map_val A f p x)).trans ?_
  refine (oldRowTerm_pull A m f g p x.val).symm.trans ?_
  exact ((rowComplexMap_apply f g p ((oldRowWith A m).f p x)).trans
    (congrArg (rowPull f g (p+1)) (oldRowWith_apply A m p x))).symm

end

section

variable (A : SmoothZ)

/-- Paper: Proposition I.1.7.2.1, p. 50. The horizontal inclusion with degree-zero
forms written as scalars. -/
def oldRow : integral.obj A ⟶ rowComplex A (ModuleCat.of A.obj A.obj) :=
  oldRowWith A (M := ModuleCat.of A.obj A.obj) (1 : A.obj)

/-- In degree p the normalized map includes the old vertices and tensors with 1. -/
theorem oldRow_apply (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((oldRow A).f p x).val = oldSlot A p x.val ⊗ₜ[A.obj] (1 : A.obj) :=
  (oldRowWith_apply A (M := ModuleCat.of A.obj A.obj) (1 : A.obj) p x).trans
    (oldRowTerm_apply A (M := ModuleCat.of A.obj A.obj) (1 : A.obj) p x.val)

/-- The inclusion with scalar coefficients is injective in every horizontal degree. -/
theorem oldRow_injective (p : ℕ) : Function.Injective ((oldRow A).f p) := by
  intro x y h
  have he := congrArg (fun z : normalizedRow A (ModuleCat.of A.obj A.obj) p => z.val) h
  have e := (oldRow_apply A p x).symm.trans (he.trans (oldRow_apply A p y))
  apply Subtype.ext
  apply oldSlot_injective A p
  have ht := congrArg (TensorProduct.rid A.obj (slot A (p+1))) e
  simpa only [TensorProduct.rid_tmul, one_smul] using ht

/-- Naturality with the scalar pullback on the last copy. -/
theorem oldRow_naturality {B : SmoothZ} (f : A ⟶ B) :
    integral.map f ≫ oldRow B =
      oldRow A ≫ rowComplexMap (M := ModuleCat.of A.obj A.obj) (N := ModuleCat.of B.obj B.obj)
        f f.hom.hom.toSemilinearMap :=
  oldRowWith_naturality A (M := ModuleCat.of A.obj A.obj) (N := ModuleCat.of B.obj B.obj)
    (1 : A.obj) f f.hom.hom.toSemilinearMap (1 : B.obj) (map_one f.hom.hom)

/-- The degree-zero row, with scalar coefficients, as a functor of A. -/
@[expose] def scalarRows : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj A := rowComplex A (ModuleCat.of A.obj A.obj)
  map f := rowComplexMap f f.hom.hom.toSemilinearMap
  map_id _ := rowComplexMap_id _ (fun _ => rfl)
  map_comp f g := rowComplexMap_comp f _ g _ _ (fun _ => rfl)

/-- Paper: Proposition I.1.7.2.1, p. 50. Natural inclusion into the horizontal scalar row. -/
@[expose] def oldRowNat : integral ⟶ scalarRows where
  app := oldRow
  naturality A _ f := oldRow_naturality A f

end

section

/-- Paper: Proposition I.1.7.2.1, p. 50. The actual module of forms in degree zero. -/
@[expose] def zeroForms (A : SmoothZ) : ModuleCat.{0} A.obj :=
  ModuleCat.of A.obj (⋀[A.obj]^0 (KaehlerDifferential ℤ A.obj))

/-- Identify a scalar with its multiple of the empty wedge. -/
@[expose] def zeroFormEquiv (A : SmoothZ) : A.obj ≃ₗ[A.obj] zeroForms A :=
  (exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)).symm

/-- The empty family realizes the degree-zero generator of the exterior power. -/
theorem zeroFormEquiv_apply (A : SmoothZ) (a : A.obj) (x : Fin 0 → A.obj) :
    zeroFormEquiv A a =
      a • exteriorPower.ιMulti A.obj 0 (fun i => KaehlerDifferential.D ℤ A.obj (x i)) := by
  apply (exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)).symm_apply_eq.mpr
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

variable {A B : SmoothZ}

/-- The identification of scalars with zero-forms intertwines de Rham pullback. -/
theorem zeroFormEquiv_naturality (f : A ⟶ B) (a : A.obj) :
    (deRhamMap f).f 0 (zeroFormEquiv A a) = zeroFormEquiv B (f.hom.hom a) := by
  let x : Fin 0 → A.obj := Fin.elim0
  rw [zeroFormEquiv_apply A a x, deRhamMap_smul_ιMulti_D,
    zeroFormEquiv_apply B _ (fun i => f.hom.hom (x i))]

/-- The semilinear pullback on Ω⁰, using the degree-zero component of de Rham pullback. -/
@[expose] def zeroFormPull (f : A ⟶ B) : zeroForms A →ₛₗ[f.hom.hom] zeroForms B where
  toFun := (deRhamMap f).f 0
  map_add' := map_add _
  map_smul' := by
    intro a ω
    obtain ⟨b, rfl⟩ := (zeroFormEquiv A).surjective ω
    rw [← map_smul, zeroFormEquiv_naturality, zeroFormEquiv_naturality, smul_eq_mul,
      map_mul, ← smul_eq_mul, map_smul]

/-- Pullback preserves the unit zero-form on the distinguished copy. -/
theorem zeroFormPull_one (f : A ⟶ B) :
    zeroFormPull f (zeroFormEquiv A 1) = zeroFormEquiv B 1 :=
  (zeroFormEquiv_naturality f 1).trans (congrArg (zeroFormEquiv B) (map_one f.hom.hom))

/-- Paper: Proposition I.1.7.2.1, p. 50. The old vertices in the normalized horizontal
row `W^{p,0}`, with the actual exterior power as coefficients. -/
def oldRowForms (A : SmoothZ) : integral.obj A ⟶ rowComplex A (zeroForms A) :=
  oldRowWith A (zeroFormEquiv A 1)

/-- The normalized map to `W^{p,0}` tensors the included coefficient with the empty wedge. -/
theorem oldRowForms_apply (A : SmoothZ) (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((oldRowForms A).f p x).val = oldSlot A p x.val ⊗ₜ[A.obj] zeroFormEquiv A 1 :=
  (oldRowWith_apply A (zeroFormEquiv A 1) p x).trans
    (oldRowTerm_apply A (zeroFormEquiv A 1) p x.val)

/-- Naturality with the de Rham map on degree-zero forms. -/
theorem oldRowForms_naturality (f : A ⟶ B) :
    integral.map f ≫ oldRowForms B = oldRowForms A ≫ rowComplexMap f (zeroFormPull f) :=
  oldRowWith_naturality A _ f (zeroFormPull f) _ (zeroFormPull_one f)

/-- Changing the last coefficient by A ≃ Ω⁰ gives the exterior-power inclusion. -/
theorem oldRow_to_forms (A : SmoothZ) :
    oldRow A ≫ rowComplexMap (M := ModuleCat.of A.obj A.obj) (𝟙 A)
      (zeroFormEquiv A).toLinearMap = oldRowForms A := by
  have he := oldRowWith_naturality A (M := ModuleCat.of A.obj A.obj) (N := zeroForms A)
    (1 : A.obj) (𝟙 A) (zeroFormEquiv A).toLinearMap (zeroFormEquiv A 1) rfl
  rw [integral.map_id, Category.id_comp] at he
  exact he.symm

/-- Reading the degree-zero form as a scalar recovers the scalar inclusion. -/
theorem oldRowForms_to_scalar (A : SmoothZ) :
    oldRowForms A ≫ rowComplexMap (N := ModuleCat.of A.obj A.obj) (𝟙 A)
      (zeroFormEquiv A).symm.toLinearMap = oldRow A := by
  have he := oldRowWith_naturality A (N := ModuleCat.of A.obj A.obj)
    (zeroFormEquiv A 1) (𝟙 A) (zeroFormEquiv A).symm.toLinearMap (1 : A.obj)
    ((zeroFormEquiv A).symm_apply_apply _)
  rw [integral.map_id, Category.id_comp] at he
  exact he.symm

/-- The old vertices embed in the normalized zero-form row in every degree. -/
theorem oldRowForms_injective (A : SmoothZ) (p : ℕ) :
    Function.Injective ((oldRowForms A).f p) := by
  intro x y h
  apply oldRow_injective A p
  rw [← oldRowForms_to_scalar, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, h]

/-- The normalized horizontal row in form degree zero as a functor of A. -/
@[expose] def zeroFormRows : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj A := rowComplex A (zeroForms A)
  map f := rowComplexMap f (zeroFormPull f)
  map_id A := by
    apply rowComplexMap_id
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_id A) 0) x
  map_comp f g := by
    apply rowComplexMap_comp
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_comp f g) 0) x

/-- Paper: Proposition I.1.7.2.1, p. 50. The natural horizontal map NV → W in form degree zero. -/
@[expose] def oldRowFormsNat : integral ⟶ zeroFormRows where
  app := oldRowForms
  naturality _ _ f := oldRowForms_naturality f

end

end Masullo.ADII.Affine.ClassicalCech
