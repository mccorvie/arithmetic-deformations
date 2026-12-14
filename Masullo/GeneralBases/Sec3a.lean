module

public import Masullo.GeneralBases.Sec3Presentation
public import Masullo.Foundations.Completion.Colon
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Connection.Basic
import Masullo.GeneralBases.Sec3a_Imports

/-! # Affine crystals and systems on a smooth presentation (GB §3, ADI A.3) -/

public section
noncomputable section
namespace Masullo

open CategoryTheory Opposite
open scoped TensorProduct Classical

universe u
variable {A : DividedPowerRing.{u}}

/-- Paper: GB Definition 3.1.1, p. 9. The structure presheaf on the opposite of the
category of ring thickenings, evaluated in the forward ring direction. -/
@[expose] def crystallineRings (S : CrisBase A) : (Cris S)ᵒᵖᵒᵖ ⥤ RingCat.{u} :=
  unopUnop _ ⋙ Cris.structureFunctor ⋙ forget₂ _ _

/-- Paper: GB Definition 3.1.1, p. 9. The adjoint of restriction, sending
`b' ⊗ s` to `b' • res(s)`, is invertible for every ring arrow. -/
@[expose] def IsCrystal {S : CrisBase A} (F : PresheafOfModules.{u} (crystallineRings S)) : Prop :=
  ∀ {X Y : Cris S} (f : X ⟶ Y), IsIso
    (((ModuleCat.extendRestrictScalarsAdj f.hom.toRingHom).homEquiv
      (F.obj (op (op X))) (F.obj (op (op Y)))).symm (F.map f.op.op))

/-- Paper: GB Definition 3.1.1, p. 9. Crystals form the full subcategory of
structure modules satisfying base change. -/
@[expose] def Crystal (S : CrisBase A) [Algebra.FiniteType A S.R] :=
  ObjectProperty.FullSubcategory (IsCrystal (S := S))

instance instCrystalCategory (S : CrisBase A) [Algebra.FiniteType A S.R] : Category (Crystal S) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (IsCrystal (S := S))))

/-- Paper: GB Definition 3.1.1, p. 9. The regular module on each thickening
with its ring transition maps satisfies the crystal condition. -/
theorem isCrystal_structure (S : CrisBase A) [Algebra.FiniteType A S.R] :
    IsCrystal (PresheafOfModules.unit (crystallineRings S)) := by
  intro X Y f
  let φ := f.hom.toRingHom
  let := φ.toAlgebra
  let : Module X.B Y.B := Module.compHom Y.B φ
  let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of X.B X.B) ≅ ModuleCat.of Y.B Y.B :=
    (TensorProduct.AlgebraTensorModule.rid X.B Y.B Y.B).toModuleIso
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of X.B X.B) (ModuleCat.of Y.B Y.B)
  have h : adj e.hom = (PresheafOfModules.unit (crystallineRings S)).map f.op.op := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one (φ x)
  change IsIso (adj.symm _)
  rw [← h, adj.symm_apply_apply]
  infer_instance

/-- Paper: GB §3.1, p. 9. The structure crystal on the given PD base. -/
@[expose] def structureCrystal (S : CrisBase A) [Algebra.FiniteType A S.R] : Crystal S :=
  ⟨PresheafOfModules.unit _, isCrystal_structure S⟩

/-- Paper: GB Definition 3.1.1, p. 9. Evaluation of a crystal at an affine thickening
as a module over the ring of that thickening. -/
@[expose] def Crystal.value {S : CrisBase A} [Algebra.FiniteType A S.R]
    (F : Crystal S) (X : Cris S) : ModuleCat.{u} X.B :=
  F.obj.obj (op (op X))

section

variable {S : CrisBase A} [Algebra.FiniteType A S.R]
open scoped ChangeOfRings

private def crystalRestriction (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y) :
    F.value X →ₛₗ[f.hom.toRingHom] F.value Y :=
  F.obj.restrictₛₗ f.op.op

private theorem crystalRestriction_comp (F : Crystal S) {X Y Z : Cris S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : F.value X) :
    crystalRestriction F g (crystalRestriction F f m) = crystalRestriction F (f ≫ g) m :=
  (F.obj.map_comp_apply f.op.op g.op.op m).symm

private theorem crystalRestriction_id (F : Crystal S) (X : Cris S) (m : F.value X) :
    crystalRestriction F (𝟙 X) m = m := by
  show F.obj.map (𝟙 (op (op X))) m = m
  rw [F.obj.map_id]
  rfl

private theorem crystalBaseChange (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y)
    (φ : X.B →+* Y.B) (hφ : f.hom.toRingHom = φ) :
    letI := φ.toAlgebra
    ∃ e : Y.B ⊗[X.B] F.value X ≃ₗ[Y.B] F.value Y,
      ∀ y m, e (y ⊗ₜ[X.B] m) = y • crystalRestriction F f m := by
  subst φ
  let φ := f.hom.toRingHom
  let : Algebra X.B Y.B := φ.toAlgebra
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv (F.value X) (F.value Y)
  let g := adj.symm (F.obj.map f.op.op)
  have : IsIso g := F.property f
  let e : Y.B ⊗[X.B] F.value X ≃ₗ[Y.B] F.value Y := (asIso g).toLinearEquiv
  have hunit (m : F.value X) : e ((1 : Y.B) ⊗ₜ[X.B,φ] m) = crystalRestriction F f m :=
    congrArg (fun h : F.value X ⟶ (ModuleCat.restrictScalars φ).obj (F.value Y) ↦ h m)
      (adj.apply_symm_apply (F.obj.map f.op.op))
  refine ⟨e, fun y m ↦ ?_⟩
  have hy : y • ((1 : Y.B) ⊗ₜ[X.B] m) = y ⊗ₜ[X.B] m :=
    (TensorProduct.smul_tmul' y (1 : Y.B) m).trans
      (congrArg (fun t ↦ t ⊗ₜ[X.B] m) (mul_one y))
  exact (congrArg e hy.symm).trans ((e.map_smul _ _).trans (congrArg (y • ·) (hunit m)))

private theorem tensorFirstOrderCoordinates
    {B H W M : Type*} [CommRing B] [CommRing H] [Algebra B H]
    [AddCommGroup W] [Module B W] [AddCommGroup M] [Module B M]
    (e : H ≃ₗ[B] B × W)
    (hmul : ∀ y z : H, e (y * z) = ((e y).1 * (e z).1, (e y).1 • (e z).2 + (e z).1 • (e y).2)) :
    ∃ C : H ⊗[B] M ≃ₗ[B] M × (M ⊗[B] W),
      (∀ y m, C (y ⊗ₜ[B] m) = ((e y).1 • m, m ⊗ₜ[B] (e y).2)) ∧
      ∀ y t, (C (y • t)).2 = (e y).1 • (C t).2 + (C t).1 ⊗ₜ[B] (e y).2 := by
  let C := TensorProduct.congr e (LinearEquiv.refl B M) ≪≫ₗ
    TensorProduct.prodLeft B B B W M ≪≫ₗ
    (TensorProduct.lid B M).prodCongr (TensorProduct.comm B W M)
  have hC (y : H) (m : M) : C (y ⊗ₜ[B] m) = ((e y).1 • m, m ⊗ₜ[B] (e y).2) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    obtain ⟨a, w⟩ := e y
    rfl
  refine ⟨C, hC, fun y t ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hC, hC, hmul]
      exact (TensorProduct.tmul_add _ _ _).trans (by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul])
  | add t t' ht ht' =>
      simp only [smul_add, map_add, Prod.snd_add, Prod.fst_add, TensorProduct.add_tmul, ht, ht',
        add_add_add_comm]

private theorem principalLeftCoordinates (X : Cris S) (b : X.B) :
    X.exists_principalParts_coordinates.choose
      (Ideal.Quotient.mk X.dividedSquare (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨h, hd⟩ := X.d_apply b
  let z : X.iOne.carrier := ⟨_, h⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  show e (q (X.inclusion .left b)) = _
  have hq : e (q z) = (0, X.d b) :=
    (X.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w ↦ ((0 : X.B), w)) hd.symm)
  have hr : e (q (X.inclusion .right b)) = (b, 0) :=
    X.exists_principalParts_coordinates.choose_spec.2.1 b
  rw [← hz, q.map_add, e.map_add, hq, hr]
  exact Prod.ext (zero_add _) (add_zero _)

private theorem crystalFirstOrderCoordinates (F : Crystal S) (X : Cris S)
    (p : X.firstOrder ⟶ X) (l r : X ⟶ X.firstOrder)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (hlp : l ≫ p = 𝟙 X) (hrp : r ≫ p = 𝟙 X) :
    let M := F.value X
    let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
    ∃ C : F.value X.firstOrder ≃+ M × (M ⊗[X.B] X.Omega),
      (∀ m, C (crystalRestriction F r m) = (m, 0)) ∧
      (∀ m, (C (crystalRestriction F l m)).1 = m) ∧
      (∀ m (z : X.iOne.carrier), let w : X.Omega := Submodule.Quotient.mk z
        C (q z • crystalRestriction F r m) = (0, m ⊗ₜ[X.B] w)) ∧
      ∀ b m, (C (crystalRestriction F l (b • m))).2 =
        b • (C (crystalRestriction F l m)).2 + m ⊗ₜ[X.B] X.d b := by
  intro M q
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨hfst, _, hker, _, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨g, hg⟩ := crystalBaseChange F r (q.comp (X.inclusion .right)) hr
  obtain ⟨t, ht, hact⟩ := tensorFirstOrderCoordinates (M := M) e hmul
  let C := g.symm.toAddEquiv.trans t.toAddEquiv
  have hC (y : X.firstOrder.B) (m : M) :
      C (y • crystalRestriction F r m) = ((e y).1 • m, m ⊗ₜ[X.B] (e y).2) :=
    (congrArg C (hg y m).symm).trans ((congrArg t (g.symm_apply_apply _)).trans (ht y m))
  have hCp (n : F.value X.firstOrder) : (C n).1 = crystalRestriction F p n := by
    obtain ⟨v, rfl⟩ := g.surjective n
    induction v using TensorProduct.inductionOn with
    | tmul y m =>
        rw [hg, hC, map_smulₛₗ, crystalRestriction_comp, hrp, crystalRestriction_id]
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact congrArg (· • m) ((hfst z).trans (DFunLike.congr_fun hp z).symm)
    | add v w hv hw => simp only [map_add, Prod.fst_add, hv, hw]
  refine ⟨C, fun m ↦ ?_, fun m ↦ ?_, fun m z ↦ ?_, fun b m ↦ ?_⟩
  · have he : e (1 : X.firstOrder.B) = (1, 0) :=
      (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 1)
    simpa only [one_smul, he, TensorProduct.tmul_zero] using hC 1 m
  · rw [hCp, crystalRestriction_comp, hlp, crystalRestriction_id]
  · dsimp only
    have hk : e (q z) = (0, (Submodule.Quotient.mk z : X.Omega)) := hker z
    rw [hC, hk]
    exact Prod.ext (zero_smul _ _) rfl
  · rw [map_smulₛₗ]
    have ha (y : X.firstOrder.B) (n : F.value X.firstOrder) :
        (C (y • n)).2 = (e y).1 • (C n).2 + (C n).1 ⊗ₜ[X.B] (e y).2 := by
      obtain ⟨v, rfl⟩ := g.surjective n
      have hv (v : _) : C (g v) = t v :=
        congrArg t (g.symm_apply_apply v)
      rw [← g.map_smul, hv, hv]
      exact hact y v
    rw [ha, hCp, crystalRestriction_comp, hlp, crystalRestriction_id]
    have he : e (l.hom.toRingHom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (principalLeftCoordinates X b)
    rw [he]

end

/-- Paper: GB §3.1, p. 9. The connection on a crystal is determined by its
first-order difference. The conormal inclusion uses the second splitting. -/
theorem Crystal.existsUnique_connection {S : CrisBase A} [Algebra.FiniteType A S.R]
    (F : Crystal S) (X : Cris S) :
    let M := F.value X
    let M' := F.value X.firstOrder
    let res : (X ⟶ X.firstOrder) → M → M' := fun f m ↦ F.obj.map f.op.op m
    let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
    ∃! c : TauCeti.ModuleConnection X.d.toDerivation M,
      ∀ (l r : X ⟶ X.firstOrder),
        l.hom.toRingHom = q.comp (X.inclusion .left) →
        r.hom.toRingHom = q.comp (X.inclusion .right) →
        ∃ (ι : M ⊗[X.B] X.Omega →+ M'), Function.Injective ι ∧
          (∀ (m : M) (z : X.iOne.carrier),
            ι (m ⊗ₜ[X.B] (Submodule.Quotient.mk z : X.Omega)) =
              q z • res r m) ∧
          ∀ m : M, ι (c m) = res l m - res r m := by
  intro M M' res q
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, hlp⟩ := hsec .left
  obtain ⟨r, hr, hrp⟩ := hsec .right
  obtain ⟨C, hCr, hCl, hCz, hCs⟩ := crystalFirstOrderCoordinates F X p l r hp hl hr hlp hrp
  let c : TauCeti.ModuleConnection X.d.toDerivation M :=
    { toAddMonoidHom := (AddMonoidHom.snd M (M ⊗[X.B] X.Omega)).comp
        (C.toAddMonoidHom.comp (crystalRestriction F l).toAddMonoidHom)
      leibniz' := hCs }
  let j := LinearMap.inr X.B M (M ⊗[X.B] X.Omega)
  let ι : M ⊗[X.B] X.Omega →+ F.value X.firstOrder :=
    C.symm.toAddMonoidHom.comp j.toAddMonoidHom
  have hι : Function.Injective ι := C.symm.injective.comp LinearMap.inr_injective
  have hιz (m : M) (z : X.iOne.carrier) :
      let w : X.Omega := Submodule.Quotient.mk z
      ι (m ⊗ₜ[X.B] w) = q z • crystalRestriction F r m :=
    C.symm_apply_eq.mpr (hCz m z).symm
  have hιc (m : M) : ι (c m) = crystalRestriction F l m - crystalRestriction F r m := by
    apply C.symm_apply_eq.mpr
    rw [map_sub, hCr]
    exact Prod.ext (by rw [Prod.fst_sub, hCl, sub_self]; rfl)
      (sub_zero _).symm
  refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
  · intro l' r' hl' hr'
    have hl'' : l' = l := Cris.Hom.ext (AlgHom.toRingHom_injective (hl'.trans hl.symm))
    have hr'' : r' = r := Cris.Hom.ext (AlgHom.toRingHom_injective (hr'.trans hr.symm))
    subst l'
    subst r'
    exact ⟨ι, hι, hιz, hιc⟩
  · obtain ⟨ι', _, hι'z, hι'c⟩ := hc' l r hl hr
    have hι' (v : M ⊗[X.B] X.Omega) : ι' v = ι v := by
      induction v using TensorProduct.inductionOn with
      | tmul m w =>
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
          exact (hι'z m z).trans (hιz m z).symm
      | add v w hv hw => rw [map_add, map_add, hv, hw]
    apply TauCeti.ModuleConnection.ext
    intro m
    exact hι ((hι' (c' m)).symm.trans ((hι'c m).trans (hιc m).symm))

/-- Paper: GB §3.1, p. 9. The PD connection induced by the crystal stratification. -/
@[expose] def Crystal.connection {S : CrisBase A} [Algebra.FiniteType A S.R]
    (F : Crystal S) (X : Cris S) : TauCeti.ModuleConnection X.d.toDerivation (F.value X) :=
  (F.existsUnique_connection X).exists.choose

section Forms
variable {S : CrisBase A} [Algebra.FiniteType A S.R]

namespace Cris
variable (X : Cris S)

/-- Paper: GB §3.1, p. 9. The alternating relations in the tensor power of PD
one-forms are generated by pure tensors with a repeated argument. -/
@[expose] def alternatingRelations (k : ℕ) :
    Submodule X.B (PiTensorProduct X.B (fun _ : Fin k ↦ X.Omega)) :=
  Submodule.span X.B (PiTensorProduct.tprod X.B '' {ω | ∃ i j, i ≠ j ∧ ω i = ω j})

/-- Paper: GB §3.1, p. 9. The kth exterior power of PD one-forms, presented
as a quotient of the kth tensor power. -/
@[expose] def forms (k : ℕ) : ModuleCat.{u} X.B :=
  ModuleCat.of X.B (_ ⧸ X.alternatingRelations k)

/-- Paper: GB §3.1, p. 9. The exterior product in the order of the arguments. -/
@[expose] def wedge {k : ℕ} (ω : Fin k → X.Omega) : X.forms k :=
  (X.alternatingRelations k).mkQ (PiTensorProduct.tprod X.B ω)

section

private def wedgeMultilinear (k : ℕ) :
    (Fin k → X.Omega) →ₘₗ[X.B] X.forms k :=
  (X.alternatingRelations k).mkQ.compMultilinearMap (PiTensorProduct.tprod X.B)

end

/-- Paper: GB §3.1, p. 10. Wedging one form on the left with a fixed list of
forms is linear. Its value on the list is the indicated exterior monomial. -/
theorem exists_wedgeLeft {k : ℕ} (ω : Fin k → X.Omega) :
    ∃ f : X.Omega →ₗ[X.B] X.forms (k+1), ∀ α, f α = X.wedge (Fin.cons α ω) := by
  refine ⟨(X.wedgeMultilinear (k+1)).toLinearMap (Fin.cons 0 ω) 0, fun α ↦ ?_⟩
  show X.wedgeMultilinear (k+1) (Function.update (Fin.cons 0 ω) 0 α) =
    X.wedge (Fin.cons α ω)
  rw [Fin.update_cons_zero]
  rfl

/-- Paper: GB (3.1.1), p. 10. Module-valued PD forms in degree k with scalars
restricted to the base ring, over which the differential is linear. -/
@[expose] def formsWith (V : ModuleCat.{u} X.B) (k : ℕ) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (algebraMap A X.B)).obj (ModuleCat.of X.B (V ⊗[X.B] X.forms k))

section

open Crystalline Stacks.DeRham.DifferentialDescent

private theorem formsEquivExteriorPower (k : ℕ) :
    ∃ E : X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega,
      ∀ ω, E (X.wedge ω) = exteriorPower.ιMulti X.B k ω := by
  let K := X.alternatingRelations k
  let a : X.Omega [⋀^Fin k]→ₗ[X.B] X.forms k :=
    { toMultilinearMap := X.wedgeMultilinear k
      map_eq_zero_of_eq' := fun ω i j h hij ↦ (Submodule.Quotient.mk_eq_zero K).mpr
        (Submodule.subset_span ⟨ω, ⟨i, j, hij, h⟩, rfl⟩) }
  let f₀ := PiTensorProduct.lift (exteriorPower.ιMulti X.B k (M := X.Omega)).toMultilinearMap
  have hK : K ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, h⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((PiTensorProduct.lift.tprod ω).trans
      ((exteriorPower.ιMulti X.B k).map_eq_zero_of_eq ω h hij))
  let f : X.forms k →ₗ[X.B] ⋀[X.B]^k X.Omega := K.liftQ f₀ hK
  let g := exteriorPower.alternatingMapLinearEquiv a
  have hf (ω : Fin k → X.Omega) : f (X.wedge ω) = exteriorPower.ιMulti X.B k ω :=
    (K.liftQ_apply f₀ _).trans (PiTensorProduct.lift.tprod ω)
  have hg (ω : Fin k → X.Omega) : g (exteriorPower.ιMulti X.B k ω) = X.wedge ω :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a ω
  have hgf : (g.comp f).comp K.mkQ = K.mkQ := by
    apply PiTensorProduct.ext
    exact MultilinearMap.ext fun ω ↦ (congrArg g (hf ω)).trans (hg ω)
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, hf⟩
  · apply exteriorPower.linearMap_ext
    exact AlternatingMap.ext fun ω ↦ (congrArg f (hg ω)).trans (hf ω)
  · apply LinearMap.ext
    intro ω
    obtain ⟨w, rfl⟩ := K.mkQ_surjective ω
    exact DFunLike.congr_fun hgf w

private theorem omegaComparison :
    ∃ π : Ω[X.B⁄A] →ₗ[X.B] X.Omega, Function.Surjective π ∧
      LinearMap.ker π = dividedPowerDifferentialRelations (A := A) X.B.dividedPowers ∧
      ∀ b, π (KaehlerDifferential.D A X.B b) = X.d b := by
  let D := universalDividedPowerDerivation (A := A) (B := X.B)
  let Q := dividedPowerDifferentialRelations (A := A) X.B.dividedPowers
  obtain ⟨h, hh, _⟩ := X.d_universal D
  obtain ⟨g, hg, _⟩ := dividedPowerDifferentials_lift X.B X.d
  obtain ⟨_, _, hu⟩ := X.d_universal X.d
  obtain ⟨_, _, gu⟩ := dividedPowerDifferentials_lift X.B D
  have hgh : g.comp h = LinearMap.id := hu (g.comp h)
    (fun b ↦ (congrArg g (hh b)).trans (hg b)) |>.trans (hu _ (fun _ ↦ rfl)).symm
  have hhg : h.comp g = LinearMap.id := gu (h.comp g)
    (fun b ↦ (congrArg h (hg b)).trans (hh b)) |>.trans (gu _ (fun _ ↦ rfl)).symm
  let e : dividedPowerDifferentials (A := A) X.B.dividedPowers ≃ₗ[X.B] X.Omega :=
    LinearEquiv.ofLinearMap g h hgh hhg
  have hg' : Function.Bijective g := e.bijective
  refine ⟨g.comp Q.mkQ, hg'.2.comp Q.mkQ_surjective, ?_, hg⟩
  refine le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact (Submodule.Quotient.mk_eq_zero Q).mp
      (hg'.1 ((LinearMap.mem_ker.mp hz).trans g.map_zero.symm))
  · exact LinearMap.mem_ker.mpr ((congrArg g ((Submodule.Quotient.mk_eq_zero Q).mpr hz)).trans
      g.map_zero)

private theorem forms_span_exact (k : ℕ) :
    Submodule.span X.B (Set.range fun b : Fin k → X.B ↦ X.wedge fun i ↦ X.d (b i)) = ⊤ := by
  obtain ⟨E, hE⟩ := X.formsEquivExteriorPower k
  obtain ⟨π, hπ, _, hd⟩ := X.omegaComparison
  have hD : SourceDeRham.targetD π = fun b ↦ X.d b := funext hd
  have hs : Submodule.span X.B (Set.range fun b ↦ X.d b) = ⊤ :=
    hD ▸ targetD_span π hπ
  have he : E.toLinearMap ∘ (fun b : Fin k → X.B ↦ X.wedge fun i ↦ X.d (b i)) =
      (fun b ↦ exteriorPower.ιMulti X.B k fun i ↦ X.d (b i)) := funext fun b ↦ hE _
  apply Submodule.map_injective_of_injective E.injective
  rw [Submodule.map_span, ← Set.range_comp, he, Submodule.map_top,
    LinearMap.range_eq_top.mpr E.surjective]
  exact span_range_ιMulti_eq_top (fun b ↦ X.d b) hs k

private theorem tensor_addHom_ext_generators {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul m w =>
      have hw : w ∈ Submodule.span B (Set.range e) := he ▸ Submodule.mem_top
      revert m
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨b, rfl⟩ := hw; exact fun m ↦ h m b
      | zero => intro m; rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add w w' _ _ hw hw' =>
          intro m
          rw [TensorProduct.tmul_add, map_add, map_add, hw m, hw' m]
      | smul a w _ hw =>
          intro m
          rw [← TensorProduct.smul_tmul a m w]
          exact hw (a • m)

private theorem formsHom_ext_exact {V : ModuleCat.{u} X.B} {Q : ModuleCat.{u} A}
    {k : ℕ} {f g : X.formsWith V k ⟶ Q}
    (h : ∀ (m : V) (b : Fin k → X.B),
      f (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) = g (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i)))) :
    f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact DFunLike.congr_fun (F := V ⊗[X.B] X.forms k →+ Q)
    (tensor_addHom_ext_generators _ (X.forms_span_exact k)
      (f := f.hom.toAddMonoidHom) (g := g.hom.toAddMonoidHom) h) t

private def formsTensorExteriorEquiv (V : ModuleCat.{u} X.B) {k : ℕ}
    (E : X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega) :
    X.formsWith V k ≃ₗ[A] RestrictScalars A X.B (V ⊗[X.B] (⋀[X.B]^k X.Omega)) :=
  let e := TensorProduct.congr (LinearEquiv.refl X.B V) E
  { e.toAddEquiv with map_smul' := fun a t ↦ e.map_smul (algebraMap A X.B a) t }

private def transportConnection {V : ModuleCat.{u} X.B}
    {P : SourceDeRham A X.B} {π : Ω[X.B⁄A] →ₗ[X.B] X.Omega}
    {c₀ : Crystalline.Connection A X.B π V} (C : ExtendedConnection P π c₀)
    (E : ∀ k, X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega) (k : ℕ) :
    X.formsWith V k ⟶ X.formsWith V (k+1) :=
  let T p := X.formsTensorExteriorEquiv V (E p)
  ModuleCat.ofHom (X := X.formsWith V k) (Y := X.formsWith V (k+1))
    ((T (k+1)).symm.toLinearMap.comp ((C.toLinearMap k).comp (T k).toLinearMap))

private theorem transportConnection_exact {V : ModuleCat.{u} X.B}
    {P : SourceDeRham A X.B} {π : Ω[X.B⁄A] →ₗ[X.B] X.Omega}
    {c₀ : Crystalline.Connection A X.B π V} (C : ExtendedConnection P π c₀)
    (hd : ∀ b, π (KaehlerDifferential.D A X.B b) = X.d b)
    (E : ∀ k, X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega)
    (hE : ∀ k ω, E k (X.wedge ω) = exteriorPower.ιMulti X.B k ω)
    (k : ℕ) (m : V) (b : Fin k → X.B) :
    let ω := fun i ↦ X.d (b i)
    X.transportConnection C E k (m ⊗ₜ[X.B] X.wedge ω) =
      ((X.exists_wedgeLeft ω).choose.lTensor V) (c₀ m) := by
  let T p := X.formsTensorExteriorEquiv V (E p)
  let g := X.transportConnection C E k
  intro ω
  let e := TensorProduct.congr (LinearEquiv.refl X.B V) (E (k+1))
  let w := exteriorPower.ιMulti X.B k ω
  have hz : C.deRhamDifferential k w = 0 := by
    let b' : Fin (k+1) → X.B := Fin.cons 1 b
    have hw : exteriorPower.map k π (srcGen (A := A) k b') = w := by
      dsimp only [srcGen, b']
      rw [map_smul, Fin.cons_zero, one_smul, exteriorPower.map_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti X.B k) (funext fun i ↦
        (congrArg (fun z ↦ π (KaehlerDifferential.D A X.B z)) (Fin.cons_succ _ _ _)).trans
          (hd (b i)))
    rw [← hw, C.commutes, P.gen]
    simp only [srcGenRes, exteriorPower.map_apply_ιMulti]
    exact (exteriorPower.ιMulti X.B (k+1)).map_coord_zero 0
      ((hd 1).trans X.d.toDerivation.map_one_eq_zero)
  let f := (X.exists_wedgeLeft ω).choose
  have hf : (leftWedge k).flip w = (E (k+1)).toLinearMap.comp f := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.flip_apply, leftWedge_ιMulti, LinearMap.comp_apply,
      (X.exists_wedgeLeft ω).choose_spec]
    exact (hE _ _).symm
  have hT : T k (m ⊗ₜ[X.B] X.wedge ω) = m ⊗ₜ[X.B] w :=
    congrArg (m ⊗ₜ[X.B] ·) (hE k ω)
  have hG : e (g (m ⊗ₜ[X.B] X.wedge ω)) =
      RestrictScalars.addEquiv A X.B _ (C.toLinearMap k (m ⊗ₜ[X.B] w)) := by
    exact congrArg (RestrictScalars.addEquiv A X.B _)
      (((T (k+1)).apply_symm_apply _).trans (congrArg (C.toLinearMap k) hT))
  apply e.injective
  rw [hG, C.map_tmul, hz, map_zero, TensorProduct.tmul_zero, add_zero, hf]
  exact LinearMap.lTensor_comp_apply V (E (k+1)).toLinearMap f (c₀ m)

end

open Crystalline Stacks.DeRham.DifferentialDescent in
/-- Paper: GB §3.1, p. 10. The covariant differential is determined on
m ⊗ db₁ ∧ ⋯ ∧ dbₖ by wedging the connection of m with the exact forms.
These monomials generate additively with the scalar coefficients absorbed into m. -/
theorem existsUnique_covariantDifferential {V : ModuleCat.{u} X.B}
    (c : TauCeti.ModuleConnection X.d.toDerivation V) (k : ℕ) :
    ∃! g : X.formsWith V k ⟶ X.formsWith V (k+1), ∀ (m : V) (b : Fin k → X.B),
      let ω := fun i ↦ X.d (b i)
      g (m ⊗ₜ[X.B] X.wedge ω) = ((X.exists_wedgeLeft ω).choose.lTensor V) (c m) := by
  obtain ⟨π, hπ, hker, hd⟩ := X.omegaComparison
  let S₀ := sourceDeRham A X.B
  let c₀ : Crystalline.Connection A X.B π V :=
    { toAddMonoidHom := c.toAddMonoidHom
      leibniz' := fun b m ↦ by rw [hd]; exact c.leibniz b m }
  let C := Crystalline.extendedConnection S₀ π hπ
    (generationHypothesis_of_ker_eq_relations X.B.dividedPowers S₀ π hker) c₀
  choose E hE using X.formsEquivExteriorPower
  let g := X.transportConnection C E k
  have hg (m : V) (b : Fin k → X.B) :
      let ω := fun i ↦ X.d (b i)
      g (m ⊗ₜ[X.B] X.wedge ω) = ((X.exists_wedgeLeft ω).choose.lTensor V) (c m) :=
    X.transportConnection_exact C hd E hE k m b
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact X.formsHom_ext_exact fun m b ↦ (hg' m b).trans (hg m b).symm

/-- Paper: GB §3.1, p. 10. The extension of a finite PD connection to forms. -/
@[expose] def covariantDifferential {V : ModuleCat.{u} X.B}
    (c : TauCeti.ModuleConnection X.d.toDerivation V) (k : ℕ) :
    X.formsWith V k ⟶ X.formsWith V (k+1) :=
  (X.existsUnique_covariantDifferential c k).exists.choose

/-- Paper: GB Definition 3.2.5, p. 12. At a finite thickening integrability
means that the composite from degree zero to degree two vanishes. -/
@[expose] def IsIntegrable {V : ModuleCat.{u} X.B} (c : TauCeti.ModuleConnection X.d.toDerivation V) :
    Prop := X.covariantDifferential c 0 ≫ X.covariantDifferential c 1 = 0

end Cris

section

open Crystalline

private theorem omegaMap {X Y : Cris S} (f : X ⟶ Y) :
    ∃ g : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega, ∀ b, g (X.d b) = Y.d (f.hom b) := by
  let φ := f.hom.toRingHom
  let : Algebra X.B Y.B := φ.toAlgebra
  let : Module X.B Y.Omega := Module.compHom Y.Omega φ
  let : IsScalarTower X.B Y.B Y.Omega := IsScalarTower.of_compHom X.B Y.B Y.Omega
  let D : DividedPowerDerivation A X.B (algebraMap A X.B) Y.Omega :=
    { toDerivation := Y.d.toDerivation.compAlgebraMap X.B
      map_ringHom' := fun a ↦ (congrArg Y.d (f.hom.commutes a)).trans (Y.d.map_ringHom a)
      map_dpow' := fun n hn x hx ↦
        (congrArg Y.d (f.pd.map_dpow hx)).trans
          ((Y.d.map_dpow n hn (φ x) (f.pd.ideal_comp (Ideal.mem_map_of_mem φ hx))).trans
            (congrArg (· • Y.d (φ x)) (f.pd.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := X.d_universal D
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem principalMap {X Y : Cris S} (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) :
    ∃ g : X.principalParts →+* Y.principalParts,
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (f.hom (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism Y.principalParts.dividedPowers g := by
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega :=
    f.hom.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (f.hom (e y).1, τ (e y).2) :=
    e'.apply_symm_apply _
  have he : e (1 : X.principalParts) = (1, 0) :=
    (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans (hsection 1)
  have he' : e' (1 : Y.principalParts) = (1, 0) :=
    (congrArg e' ((q'.comp (Y.inclusion .right)).map_one).symm).trans (hsection' 1)
  let g : X.principalParts →+* Y.principalParts :=
    { g₀ with
      map_one' := e'.injective (by
        show e' (g₀ 1) = e' 1
        rw [hg, he, he', map_one, map_zero])
      map_mul' := fun x y ↦ e'.injective (by
        show e' (g₀ (x * y)) = e' (g₀ x * g₀ y)
        rw [hg, hmul, hmul', hg, hg]
        exact Prod.ext (f.hom.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (f.hom (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact f.pd.ideal_comp (Ideal.mem_map_of_mem f.hom.toRingHom ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (f.hom (e y).1),
        Y.B.dividedPowers.dpow k (f.hom (e y).1) • τ (e y).2) := by
    have hmem : f.hom (e y).1 ∈ Y.B.ideal :=
      f.pd.ideal_comp (Ideal.mem_map_of_mem f.hom.toRingHom ((hideal y).mp hy))
    have h := Y.principalParts_dpow (f.hom (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (f.hom (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (f.pd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (f.pd.dpow_comp _ ((hideal y).mp hy)))

private theorem principalProjection_coord (X : Cris S) (p : X.firstOrder ⟶ X)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (y : X.firstOrder.B) : p.hom y = (X.exists_principalParts_coordinates.choose y).1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (DFunLike.congr_fun hp z).trans (X.exists_principalParts_coordinates.choose_spec.1 z).symm

private theorem firstOrderMap {X Y : Cris S} (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.hom b))
    (p : X.firstOrder ⟶ X) (p' : Y.firstOrder ⟶ Y)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (hp' : p'.hom.toRingHom.comp (Ideal.Quotient.mk Y.dividedSquare) = Y.multiplication.toRingHom)
    (l r : X ⟶ X.firstOrder) (l' r' : Y ⟶ Y.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (hl' : l'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .left))
    (hr' : r'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .right)) :
    ∃ g : X.firstOrder ⟶ Y.firstOrder,
      l ≫ g = f ≫ l' ∧ r ≫ g = f ≫ r' ∧
      ∀ y, Y.exists_principalParts_coordinates.choose (g.hom y) =
        (f.hom (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2) := by
  obtain ⟨g₀, hg₀, hpd⟩ := principalMap f τ
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  have hg (y : X.firstOrder.B) : e' (g₀ y) = (f.hom (e y).1, τ (e y).2) := hg₀ y
  have hL (b : X.B) : g₀ (l.hom b) = l'.hom (f.hom b) := e'.injective (by
    have h₁ : e (l.hom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (principalLeftCoordinates X b)
    have h₂ : e' (l'.hom (f.hom b)) = (f.hom b, Y.d (f.hom b)) :=
      (congrArg e' (DFunLike.congr_fun hl' (f.hom b))).trans (principalLeftCoordinates Y _)
    rw [hg, h₁, h₂]
    exact Prod.ext rfl (hτ b))
  have hR (b : X.B) : g₀ (r.hom b) = r'.hom (f.hom b) := e'.injective (by
    have h₁ : e (r.hom b) = (b, 0) := (congrArg e (DFunLike.congr_fun hr b)).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)
    have h₂ : e' (r'.hom (f.hom b)) = (f.hom b, 0) :=
      (congrArg e' (DFunLike.congr_fun hr' (f.hom b))).trans
        (Y.exists_principalParts_coordinates.choose_spec.2.1 (f.hom b))
    rw [hg, h₁, h₂]
    exact Prod.ext rfl τ.map_zero)
  let g₁ : X.firstOrder.B →ₐ[A] Y.firstOrder.B :=
    { __ := g₀
      commutes' := fun a ↦ (congrArg g₀ (r.hom.commutes a).symm).trans
        ((hR _).trans ((congrArg r'.hom (f.hom.commutes a)).trans (r'.hom.commutes a))) }
  have hP (y : X.firstOrder.B) : p'.hom (g₁ y) = f.hom (p.hom y) :=
    (principalProjection_coord Y p' hp' _).trans
      ((congrArg Prod.fst (hg y)).trans (congrArg f.hom (principalProjection_coord X p hp y).symm))
  let g : X.firstOrder ⟶ Y.firstOrder := ⟨g₁, hpd, AlgHom.ext fun y ↦
    (DFunLike.congr_fun p'.over (g₁ y)).symm.trans
      ((congrArg Y.augmentation (hP y)).trans
        ((DFunLike.congr_fun f.over (p.hom y)).trans (DFunLike.congr_fun p.over y)))⟩
  exact ⟨g, Cris.Hom.ext (AlgHom.ext hL), Cris.Hom.ext (AlgHom.ext hR), hg⟩

private theorem connection_natural {X Y : Cris S} (F : Crystal S) (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.hom b))
    (m : F.value X) :
    TensorProduct.map (crystalRestriction F f) τ (F.connection X m) =
      F.connection Y (crystalRestriction F f m) := by
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨p', hp', hsec'⟩ := Y.firstOrder_sections
  obtain ⟨l', hl', _⟩ := hsec' .left
  obtain ⟨r', hr', _⟩ := hsec' .right
  obtain ⟨g, hgl, hgr, hg⟩ := firstOrderMap f τ hτ p p' hp hp' l r l' r' hl hr hl' hr'
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.firstOrder.B := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨ι, _, hι, hιc⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨ι', hi', hι', hιc'⟩ := (F.existsUnique_connection Y).exists.choose_spec l' r' hl' hr'
  have hmap (t : F.value X ⊗[X.B] X.Omega) :
      crystalRestriction F g (ι t) = ι' (TensorProduct.map (crystalRestriction F f) τ t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, map_add, map_add, ht, hu]
    | tmul n w =>
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (τ (Submodule.Quotient.mk z))
        have hq (z : X.iOne.carrier) :
            X.exists_principalParts_coordinates.choose (q z) = (0, Submodule.Quotient.mk z) :=
          X.exists_principalParts_coordinates.choose_spec.2.2.1 z
        have hq' : Y.exists_principalParts_coordinates.choose (q' z') =
            (0, Submodule.Quotient.mk z') := Y.exists_principalParts_coordinates.choose_spec.2.2.1 z'
        have hgq : g.hom (q z) = q' z' :=
          Y.exists_principalParts_coordinates.choose.injective (by
            rw [hg, hq, hq']
            exact Prod.ext f.hom.map_zero hz'.symm)
        let α : X.Omega := Submodule.Quotient.mk z
        let β : Y.Omega := Submodule.Quotient.mk z'
        have hβα : β = τ α := hz'
        have hi : ι (n ⊗ₜ[X.B] α) =
            q z • crystalRestriction F r n := hι n z
        show crystalRestriction F g (ι (n ⊗ₜ[X.B] α)) =
          ι' (TensorProduct.map (crystalRestriction F f) τ (n ⊗ₜ[X.B] α))
        rw [hi, map_smulₛₗ, TensorProduct.map_tmul, ← hβα]
        refine Eq.trans ?_ (hι' _ _).symm
        rw [crystalRestriction_comp, hgr, ← crystalRestriction_comp]
        exact congrArg (· • crystalRestriction F r' (crystalRestriction F f n)) hgq
  have hc : ι (F.connection X m) = crystalRestriction F l m - crystalRestriction F r m := hιc m
  have hc' : ι' (F.connection Y (crystalRestriction F f m)) =
      crystalRestriction F l' (crystalRestriction F f m) -
        crystalRestriction F r' (crystalRestriction F f m) := hιc' _
  apply hi'
  rw [← hmap, hc, hc', map_sub, crystalRestriction_comp, crystalRestriction_comp, hgl, hgr,
    ← crystalRestriction_comp, ← crystalRestriction_comp]

end

section

open Crystalline Stacks.DeRham.DifferentialDescent

private def wedgePair (X : Cris S) :
    X.Omega →ₗ[X.B] X.Omega →ₗ[X.B] ⋀[X.B]^2 X.Omega :=
  LinearMap.compl₂ (leftWedge 1) (exteriorPower.oneEquiv X.B X.Omega).symm.toLinearMap

private theorem wedgePair_self (X : Cris S) (v : X.Omega) : wedgePair X v v = 0 := by
  show leftWedge 1 v (exteriorPower.ιMulti X.B 1 (fun _ ↦ v)) = 0
  rw [leftWedge_ιMulti]
  exact (exteriorPower.ιMulti X.B 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private theorem wedgePair_swap (X : Cris S) (u v : X.Omega) :
    wedgePair X u v + wedgePair X v u = 0 := by
  have h := wedgePair_self X (u + v)
  exact (add_comm _ _).trans (by
    simpa only [map_add, LinearMap.add_apply, wedgePair_self, zero_add, add_zero] using h)

private theorem oneFormDifferential (X : Cris S) {π : Ω[X.B⁄A] →ₗ[X.B] X.Omega}
    (hπ : Function.Surjective π) (hd : ∀ b, π (KaehlerDifferential.D A X.B b) = X.d b)
    {P : SourceDeRham A X.B}
    (d : ∀ k, TgtA A X.B X.Omega k →ₗ[A] TgtA A X.B X.Omega (k+1))
    (hc : P.Commutes π d) :
    ∃ D : X.Omega →+ ⋀[X.B]^2 X.Omega,
      (∀ ω, D ω = RestrictScalars.addEquiv A X.B _
        (d 1 ((exteriorPower.oneEquiv X.B X.Omega).symm ω))) ∧
      (∀ b, D (X.d b) = 0) ∧ ∀ a ω, D (a • ω) = a • D ω + wedgePair X (X.d a) ω := by
  let e := exteriorPower.oneEquiv X.B X.Omega
  let D : X.Omega →+ ⋀[X.B]^2 X.Omega :=
    (RestrictScalars.addEquiv A X.B _).toAddMonoidHom.comp
      ((d 1).toAddMonoidHom.comp
        ((RestrictScalars.addEquiv A X.B _).symm.toAddMonoidHom.comp e.symm.toAddMonoidHom))
  have hD (a b : X.B) : D (a • X.d b) = wedgePair X (X.d a) (X.d b) := by
    let β : Fin 2 → X.B := Fin.cons a (fun _ ↦ b)
    let ζ := fun i : Fin 2 ↦ X.d (β i)
    have hsrc : exteriorPower.map 1 π (srcGen (A := A) 1 β) = e.symm (a • X.d b) := by
      dsimp only [srcGen, β]
      rw [e.symm.map_smul, map_smul, Fin.cons_zero, exteriorPower.map_apply_ιMulti]
      exact congrArg (a • ·) (congrArg (exteriorPower.ιMulti X.B 1) (funext fun i ↦
        (congrArg (fun z ↦ π (KaehlerDifferential.D A X.B z)) (Fin.cons_succ _ _ _)).trans (hd b)))
    have hres : exteriorPower.map 2 π (srcGenRes (A := A) 1 β) =
        wedgePair X (X.d a) (X.d b) := by
      rw [srcGenRes, exteriorPower.map_apply_ιMulti]
      show exteriorPower.ιMulti X.B 2 (π ∘ fun i ↦ KaehlerDifferential.D A X.B (β i)) =
        leftWedge 1 (X.d a) (exteriorPower.ιMulti X.B 1 (fun _ ↦ X.d b))
      rw [leftWedge_ιMulti]
      exact congrArg (exteriorPower.ιMulti X.B 2) ((funext fun i ↦ hd (β i)).trans
        (Fin.comp_cons (fun b ↦ X.d b) a (fun _ ↦ b)))
    exact (congrArg (fun t : TgtA A X.B X.Omega 1 ↦
        RestrictScalars.addEquiv A X.B _ (d 1 t)) hsrc.symm).trans
      ((hc 1 (srcGen (A := A) 1 β)).trans
        ((congrArg (exteriorPower.map 2 π) (P.gen 1 β)).trans hres))
  have hz (b : X.B) : D (X.d b) = 0 := by
    have h := hD 1 b
    rw [one_smul, X.d.toDerivation.map_one_eq_zero, map_zero, LinearMap.zero_apply] at h
    exact h
  have hspan : Submodule.span X.B (Set.range fun b ↦ X.d b) = ⊤ :=
    (show SourceDeRham.targetD π = fun b ↦ X.d b from funext hd) ▸ targetD_span π hπ
  refine ⟨D, fun _ ↦ rfl, hz, fun a ω ↦ ?_⟩
  have hm : ω ∈ Submodule.span X.B (Set.range fun b ↦ X.d b) := hspan ▸ Submodule.mem_top
  revert a
  induction hm using Submodule.span_induction with
  | mem ω hω =>
      obtain ⟨b, rfl⟩ := hω
      intro a
      rw [hD, hz, smul_zero, zero_add]
  | zero => intro a; rw [smul_zero, map_zero, map_zero, smul_zero, add_zero]
  | add ω η _ _ hω hη =>
      intro a
      rw [smul_add, map_add, hω, hη, map_add, smul_add, map_add]
      abel
  | smul b ω _ hω =>
      intro a
      rw [smul_smul, hω (a*b), hω b, smul_add, smul_smul, X.d.leibniz, map_add]
      simp only [LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      abel

@[instance_reducible] private def coordinateModule {B H W P : Type*}
    [CommRing B] [CommRing H] [Module B H]
    [AddCommGroup W] [Module B W] [AddCommGroup P] [Module B P]
    (e : H ≃ₗ[B] B × W) (w : W →ₗ[B] W →ₗ[B] P) (h₁ : e 1 = (1, 0))
    (hmul : ∀ x y : H, e (x*y) = ((e x).1 * (e y).1, (e x).1 • (e y).2 + (e y).1 • (e x).2)) :
    Module H (W × P) :=
  let act (y : H) (v : W × P) := ((e y).1 • v.1, (e y).1 • v.2 + w v.1 (e y).2)
  { smul := act
    one_smul := fun v ↦ by
      show act 1 v = v
      simp only [act, h₁, one_smul, map_zero, add_zero]
    mul_smul := fun x y v ↦ by
      show act (x*y) v = act x (act y v)
      apply Prod.ext
      · simp only [act, hmul, mul_smul]
      · simp only [act, hmul, mul_smul, map_add, map_smul, LinearMap.smul_apply, smul_add]
        abel
    smul_zero := fun x ↦ by
      show act x 0 = 0
      simp only [act, Prod.fst_zero, Prod.snd_zero, smul_zero, map_zero, LinearMap.zero_apply, add_zero]
      rfl
    smul_add := fun x v u ↦ by
      show act x (v+u) = act x v + act x u
      exact Prod.ext (smul_add _ _ _) (by
        simp only [act, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add,
          add_add_add_comm])
    add_smul := fun x y v ↦ by
      show act (x+y) v = act x v + act y v
      exact Prod.ext (by simp only [act, map_add, Prod.fst_add, add_smul]) (by
        simp only [act, map_add, Prod.snd_add, Prod.fst_add, add_smul, add_add_add_comm])
    zero_smul := fun v ↦ by
      show act 0 v = 0
      simp only [act, map_zero, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
      rfl }

@[instance_reducible] private def principalAction (X : Cris S) :
    Module X.firstOrder.B (X.Omega × ⋀[X.B]^2 X.Omega) :=
  let e := X.exists_principalParts_coordinates.choose
  coordinateModule (H := X.principalParts) e (wedgePair X)
    ((congrArg e (((Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right)).map_one)).symm.trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 1))
    X.exists_principalParts_coordinates.choose_spec.2.2.2.2

private theorem principalAction_apply (X : Cris S) (y : X.firstOrder.B)
    (v : X.Omega × ⋀[X.B]^2 X.Omega) :
    letI := principalAction X
    let e := X.exists_principalParts_coordinates.choose
    y • v = ((e y).1 • v.1, (e y).1 • v.2 + wedgePair X v.1 (e y).2) := rfl

private theorem principalDerivation_mul (X : Cris S) (D : X.Omega →+ ⋀[X.B]^2 X.Omega)
    (hD : ∀ a ω, D (a • ω) = a • D ω + wedgePair X (X.d a) ω)
    (x y : X.firstOrder.B) :
    letI := principalAction X
    let e := X.exists_principalParts_coordinates.choose
    let δ := fun z : X.firstOrder.B ↦ (X.d (e z).1 - (e z).2, D (e z).2)
    δ (x*y) = x • δ y + y • δ x := by
  dsimp only
  let e := X.exists_principalParts_coordinates.choose
  have h : e (x*y) = ((e x).1 * (e y).1, (e x).1 • (e y).2 + (e y).1 • (e x).2) :=
    X.exists_principalParts_coordinates.choose_spec.2.2.2.2 x y
  rw [principalAction_apply, principalAction_apply, h]
  apply Prod.ext
  · simp only [Prod.fst_add, X.d.leibniz, smul_sub, add_sub_add_comm]
    rfl
  · simp only [Prod.snd_add, map_add, hD, map_sub, LinearMap.sub_apply]
    have hxy := wedgePair_swap X (e x).2 (e y).2
    rw [eq_neg_of_add_eq_zero_left hxy]
    abel

private theorem principalDpow_coord (X : Cris S) (y : X.firstOrder.B)
    (hy : y ∈ X.firstOrder.B.ideal) (n : ℕ) :
    let e := X.exists_principalParts_coordinates.choose
    e (X.firstOrder.B.dividedPowers.dpow (n+1) y) =
      (X.B.dividedPowers.dpow (n+1) (e y).1, X.B.dividedPowers.dpow n (e y).1 • (e y).2) := by
  let e := X.exists_principalParts_coordinates.choose
  have h := X.principalParts_dpow (e y).1
    ((X.exists_principalParts_coordinates.choose_spec.2.2.2.1 y).mp hy) (e y).2 n
  exact (congrArg (fun z ↦ e (X.firstOrder.B.dividedPowers.dpow (n+1) z))
    (e.symm_apply_apply y)).symm.trans h

private theorem principalDerivation_dpow (X : Cris S) (D : X.Omega →+ ⋀[X.B]^2 X.Omega)
    (hD : ∀ a ω, D (a • ω) = a • D ω + wedgePair X (X.d a) ω)
    (n : ℕ) (hn : 0 < n) (y : X.firstOrder.B) (hy : y ∈ X.firstOrder.B.ideal) :
    letI := principalAction X
    let e := X.exists_principalParts_coordinates.choose
    let δ := fun z : X.firstOrder.B ↦ (X.d (e z).1 - (e z).2, D (e z).2)
    δ (X.firstOrder.B.dividedPowers.dpow n y) =
      X.firstOrder.B.dividedPowers.dpow (n-1) y • δ y := by
  dsimp only
  let e := X.exists_principalParts_coordinates.choose
  let γ := X.firstOrder.B.dividedPowers
  have hx : (e y).1 ∈ X.B.ideal := (X.exists_principalParts_coordinates.choose_spec.2.2.2.1 y).mp hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  cases k with
  | zero =>
      rw [Nat.succ_sub_one, γ.dpow_one hy, γ.dpow_zero hy, one_smul]
  | succ k =>
      rw [Nat.succ_sub_one, principalAction_apply, principalDpow_coord X y hy (k+1),
        principalDpow_coord X y hy k]
      apply Prod.ext
      · exact (congrArg (· - _) (X.d.map_dpow ((k+1)+1) (Nat.zero_lt_succ _) _ hx)).trans
          (smul_sub _ _ _).symm
      · dsimp only
        rw [hD, X.d.map_dpow (k+1) (Nat.zero_lt_succ _) _ hx]
        simp only [Nat.add_sub_cancel, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
          wedgePair_self, sub_zero]
        rfl

private theorem principalPairDerivation (X : Cris S) (D : X.Omega →+ ⋀[X.B]^2 X.Omega)
    (hD : ∀ a ω, D (a • ω) = a • D ω + wedgePair X (X.d a) ω)
    (r : X ⟶ X.firstOrder)
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right)) :
    letI := principalAction X
    ∃ δ : DividedPowerDerivation A X.firstOrder.B (algebraMap A X.firstOrder.B)
        (X.Omega × ⋀[X.B]^2 X.Omega),
      ∀ y, let e := X.exists_principalParts_coordinates.choose
        δ y = (X.d (e y).1 - (e y).2, D (e y).2) := by
  let := principalAction X
  let e := X.exists_principalParts_coordinates.choose
  let δ : X.firstOrder.B →+ (X.Omega × ⋀[X.B]^2 X.Omega) :=
    { toFun := fun y ↦ (X.d (e y).1 - (e y).2, D (e y).2)
      map_zero' := by
        have h : e (0 : X.firstOrder.B) = 0 := e.map_zero
        simp only [h, Prod.fst_zero, Prod.snd_zero, X.d.map_zero, map_zero, sub_zero]
        rfl
      map_add' := fun x y ↦ by
        have h : e (x+y) = e x + e y := e.map_add _ _
        exact Prod.ext (by
          simp only [h, Prod.fst_add, Prod.snd_add, X.d.map_add]
          exact (sub_add_sub_comm _ _ _ _).symm)
          (by simp only [h, Prod.snd_add, map_add]) }
  have hbase (a : A) : e (algebraMap A X.firstOrder.B a) = (algebraMap A X.B a, 0) :=
    (congrArg e (r.hom.commutes a)).symm.trans
      ((congrArg e (DFunLike.congr_fun hr (algebraMap A X.B a))).trans
        (X.exists_principalParts_coordinates.choose_spec.2.1 _))
  refine ⟨{ toDerivation := Derivation.mk' δ.toIntLinearMap (principalDerivation_mul X D hD)
            map_ringHom' := fun a ↦ ?_
            map_dpow' := principalDerivation_dpow X D hD }, fun _ ↦ rfl⟩
  show δ (algebraMap A X.firstOrder.B a) = 0
  exact Prod.ext ((congrArg Prod.fst (congrArg
      (fun p : X.B × X.Omega ↦ (X.d p.1 - p.2, D p.2)) (hbase a))).trans
      ((sub_zero _).trans (X.d.map_ringHom a)))
    ((congrArg (fun p : X.B × X.Omega ↦ D p.2) (hbase a)).trans D.map_zero)

private theorem crystalCurvatureProjection (F : Crystal S) (X : Cris S)
    (r : X ⟶ X.firstOrder)
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right)) :
    letI := principalAction X
    ∀ H : X.firstOrder.Omega →ₗ[X.firstOrder.B] X.Omega × ⋀[X.B]^2 X.Omega,
      ∃ Ψ : F.value X.firstOrder ⊗[X.firstOrder.B] X.firstOrder.Omega →+
          F.value X ⊗[X.B] (⋀[X.B]^2 X.Omega),
        (∀ (y : X.firstOrder.B) m ω, Ψ ((y • crystalRestriction F r m) ⊗ₜ[X.firstOrder.B] ω) =
          m ⊗ₜ[X.B] (y • H ω).2) ∧
        ∀ m ω, H ω = 0 → Ψ (m ⊗ₜ[X.firstOrder.B] ω) = 0 := by
  intro H
  let Y := X.firstOrder
  let M := F.value X
  let N := F.value Y
  let J := X.Omega × ⋀[X.B]^2 X.Omega
  let q : X.bOne →+* Y.B := Ideal.Quotient.mk X.dividedSquare
  let : Algebra X.B Y.B := (q.comp (X.inclusion .right)).toAlgebra
  let : Module Y.B J := principalAction X
  have hact (b : X.B) (v : J) : (algebraMap X.B Y.B b) • v = b • v := by
    have h : X.exists_principalParts_coordinates.choose (algebraMap X.B Y.B b) = (b, 0) :=
      X.exists_principalParts_coordinates.choose_spec.2.1 b
    rw [principalAction_apply, h]
    exact Prod.ext rfl ((congrArg (b • v.2 + ·) (map_zero (wedgePair X v.1))).trans (add_zero _))
  let : IsScalarTower X.B Y.B J := IsScalarTower.of_algebraMap_smul hact
  obtain ⟨g, hg⟩ := crystalBaseChange F r _ hr
  let ρ : J →ₗ[X.B] ⋀[X.B]^2 X.Omega := LinearMap.snd _ _ _
  let Φ := ((ρ.lTensor M).toAddMonoidHom.comp (TensorProduct.comm X.B J M).toAddMonoidHom).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange X.B Y.B Y.B J M).toAddMonoidHom
  let Ψ₀ := Φ.comp (((TensorProduct.comm Y.B (Y.B ⊗[X.B] M) J).toAddMonoidHom).comp
    (g.symm.toLinearMap.rTensor J).toAddMonoidHom)
  let Ψ := Ψ₀.comp (H.lTensor N).toAddMonoidHom
  have hΨ₀ (y : Y.B) (m : M) (v : J) :
      Ψ₀ ((y • crystalRestriction F r m) ⊗ₜ[Y.B] v) = m ⊗ₜ[X.B] (y • v).2 := by
    have hy : g.symm (y • crystalRestriction F r m) = y ⊗ₜ[X.B] m :=
      g.symm_apply_eq.mpr (hg y m).symm
    show Φ (v ⊗ₜ[Y.B] g.symm (y • crystalRestriction F r m)) = _
    rw [hy]
    rfl
  refine ⟨Ψ, fun y m ω ↦ hΨ₀ y m (H ω), fun m ω hω ↦ ?_⟩
  show Ψ₀ (m ⊗ₜ[Y.B] H ω) = 0
  rw [hω, TensorProduct.tmul_zero, map_zero]

private theorem curvatureProjection_cancel (F : Crystal S) (X : Cris S)
    (l r : X ⟶ X.firstOrder)
    (τl : X.Omega →ₛₗ[l.hom.toRingHom] X.firstOrder.Omega)
    (τr : X.Omega →ₛₗ[r.hom.toRingHom] X.firstOrder.Omega)
    (htl : ∀ b, τl (X.d b) = X.firstOrder.d (l.hom b))
    (htr : ∀ b, τr (X.d b) = X.firstOrder.d (r.hom b))
    (hspan : Submodule.span X.B (Set.range fun b ↦ X.d b) = ⊤)
    (Ψ : F.value X.firstOrder ⊗[X.firstOrder.B] X.firstOrder.Omega →+
      F.value X ⊗[X.B] (⋀[X.B]^2 X.Omega))
    (hl : ∀ m b, Ψ (m ⊗ₜ[X.firstOrder.B] X.firstOrder.d (l.hom b)) = 0)
    (hr : ∀ m b, Ψ (crystalRestriction F r m ⊗ₜ[X.firstOrder.B] X.firstOrder.d (r.hom b)) = 0)
    (m : F.value X) :
    Ψ (F.connection X.firstOrder (crystalRestriction F l m - crystalRestriction F r m)) = 0 := by
  let D := F.connection X
  let Tl := TensorProduct.map (crystalRestriction F l) τl
  let Tr := TensorProduct.map (crystalRestriction F r) τr
  have hL : Ψ.comp Tl.toAddMonoidHom = 0 :=
    Cris.tensor_addHom_ext_generators _ hspan fun n b ↦
      (congrArg Ψ (TensorProduct.map_tmul (crystalRestriction F l) τl n (X.d b))).trans
        ((congrArg (fun v ↦ Ψ (crystalRestriction F l n ⊗ₜ[X.firstOrder.B] v)) (htl b)).trans (hl _ b))
  have hR : Ψ.comp Tr.toAddMonoidHom = 0 :=
    Cris.tensor_addHom_ext_generators _ hspan fun n b ↦
      (congrArg Ψ (TensorProduct.map_tmul (crystalRestriction F r) τr n (X.d b))).trans
        ((congrArg (fun v ↦ Ψ (crystalRestriction F r n ⊗ₜ[X.firstOrder.B] v)) (htr b)).trans (hr _ b))
  have hL' : Ψ (F.connection X.firstOrder (crystalRestriction F l m)) = 0 :=
    (congrArg Ψ (connection_natural F l τl htl m).symm).trans (DFunLike.congr_fun hL (D m))
  have hR' : Ψ (F.connection X.firstOrder (crystalRestriction F r m)) = 0 :=
    (congrArg Ψ (connection_natural F r τr htr m).symm).trans (DFunLike.congr_fun hR (D m))
  rw [map_sub, map_sub, hL', hR', sub_self]

private theorem curvatureProjection_smul (F : Crystal S) (X : Cris S) (r : X ⟶ X.firstOrder)
    (τ : X.Omega →ₛₗ[r.hom.toRingHom] X.firstOrder.Omega)
    (hspan : Submodule.span X.B (Set.range fun b ↦ X.d b) = ⊤)
    (y : X.firstOrder.B) (v : X.Omega)
    (hy : X.exists_principalParts_coordinates.choose y = (0, v)) :
    letI := principalAction X
    ∀ (H : X.firstOrder.Omega →ₗ[X.firstOrder.B] X.Omega × ⋀[X.B]^2 X.Omega)
      (Ψ : F.value X.firstOrder ⊗[X.firstOrder.B] X.firstOrder.Omega →+
        F.value X ⊗[X.B] (⋀[X.B]^2 X.Omega)),
      (∀ (y : X.firstOrder.B) m ω, Ψ ((y • crystalRestriction F r m) ⊗ₜ[X.firstOrder.B] ω) =
        m ⊗ₜ[X.B] (y • H ω).2) →
      (∀ b, H (τ (X.d b)) = (X.d b, 0)) →
      ∀ t, Ψ (y • (TensorProduct.map (crystalRestriction F r) τ) t) =
        ((wedgePair X).flip v).lTensor (F.value X) t := by
  intro H Ψ hΨ hH t
  let T := TensorProduct.map (crystalRestriction F r) τ
  let M := F.value X
  let g := ((wedgePair X).flip v).lTensor M
  let ψ := Ψ.comp (((LinearMap.lsmul X.firstOrder.B _ y).toAddMonoidHom).comp T.toAddMonoidHom)
  have h : ψ = g.toAddMonoidHom := by
    apply Cris.tensor_addHom_ext_generators _ hspan
    intro m b
    show Ψ (y • T (m ⊗ₜ[X.B] X.d b)) = g (m ⊗ₜ[X.B] X.d b)
    rw [show T (m ⊗ₜ[X.B] X.d b) =
      crystalRestriction F r m ⊗ₜ[X.firstOrder.B] τ (X.d b) from rfl]
    rw [TensorProduct.smul_tmul', hΨ, hH, principalAction_apply, hy, LinearMap.lTensor_tmul]
    exact congrArg (m ⊗ₜ[X.B] ·)
      ((congrArg (· + wedgePair X (X.d b) v)
        (zero_smul X.B (0 : ⋀[X.B]^2 X.Omega))).trans (zero_add _))
  exact DFunLike.congr_fun h t

private theorem principalConnectionIntegrable (F : Crystal S) (X : Cris S)
    {π : Ω[X.B⁄A] →ₗ[X.B] X.Omega} (P : SourceDeRham A X.B)
    (hπ : Function.Surjective π) (hgen : P.GenerationHypothesis π)
    (hd : ∀ b, π (KaehlerDifferential.D A X.B b) = X.d b)
    (c : Crystalline.Connection A X.B π (F.value X))
    (hc : ∀ m, c m = F.connection X m) : c.IsIntegrable P π hπ hgen := by
  let Y := X.firstOrder
  let M := F.value X
  let C := extendedConnection P π hπ hgen c
  let e := X.exists_principalParts_coordinates.choose
  let one := exteriorPower.oneEquiv X.B X.Omega
  let : Module Y.B (X.Omega × ⋀[X.B]^2 X.Omega) := principalAction X
  obtain ⟨_, _, hs⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hs .left
  obtain ⟨r, hr, _⟩ := hs .right
  obtain ⟨D, hD, hDz, hDs⟩ := oneFormDifferential X hπ hd C.deRhamDifferential C.commutes
  obtain ⟨δ, hδ⟩ := principalPairDerivation X D hDs r hr
  obtain ⟨H, hH, _⟩ := Y.d_universal δ
  obtain ⟨Ψ, hΨ, hΨ₀⟩ := crystalCurvatureProjection F X r hr H
  obtain ⟨τl, hτl⟩ := omegaMap l
  obtain ⟨τr, hτr⟩ := omegaMap r
  let q : X.bOne →+* Y.B := Ideal.Quotient.mk X.dividedSquare
  obtain ⟨ι, _, hι, hιc⟩ := (F.existsUnique_connection X).exists.choose_spec l r hl hr
  have hspan : Submodule.span X.B (Set.range fun b ↦ X.d b) = ⊤ :=
    (show SourceDeRham.targetD π = fun b ↦ X.d b from funext hd) ▸ targetD_span π hπ
  have hΨ₁ (m : M) (ω : Y.Omega) : Ψ (crystalRestriction F r m ⊗ₜ[Y.B] ω) = m ⊗ₜ[X.B] (H ω).2 := by
    have h := hΨ 1 m ω
    rwa [one_smul, one_smul] at h
  have hL (b : X.B) : H (Y.d (l.hom b)) = 0 := by
    have hlb : e (l.hom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (principalLeftCoordinates X b)
    exact (hH _).trans ((hδ _).trans (by rw [hlb]; exact Prod.ext (sub_self _) (hDz b)))
  have hR (b : X.B) : H (Y.d (r.hom b)) = (X.d b, 0) := by
    have hrb : e (r.hom b) = (b, 0) := (congrArg e (DFunLike.congr_fun hr b)).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)
    exact (hH _).trans ((hδ _).trans (by rw [hrb]; exact Prod.ext (sub_zero _) D.map_zero))
  let B₂ := RestrictScalars.addEquiv A X.B (M ⊗[X.B] (⋀[X.B]^2 X.Omega))
  let α := (B₂.toAddMonoidHom.comp (C.toLinearMap 1).toAddMonoidHom).comp
    (one.symm.toLinearMap.lTensor M).toAddMonoidHom
  let ψ := Ψ.comp ((F.connection Y).toAddMonoidHom.comp ι)
  have hα : ψ = α := by
    apply Cris.tensor_addHom_ext_generators _ hspan
    intro n b
    obtain ⟨hz, hdb⟩ := X.d_apply b
    let z : X.iOne.carrier := ⟨_, hz⟩
    have hqz : e (q z) = (0, X.d b) := (X.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w : X.Omega ↦ ((0 : X.B), w)) hdb.symm)
    have hιz : ι (n ⊗ₜ[X.B] X.d b) = q z • crystalRestriction F r n :=
      (congrArg (fun w : X.Omega ↦ ι (n ⊗ₜ[X.B] w)) hdb).trans (hι n z)
    have hzero : Ψ (crystalRestriction F r n ⊗ₜ[Y.B] Y.d (q z)) = 0 := by
      have h : H (Y.d (q z)) = (-X.d b, 0) := by
        refine (hH _).trans ((hδ _).trans ?_)
        rw [hqz]
        exact Prod.ext (by dsimp only; rw [X.d.map_zero, zero_sub]) (hDz b)
      rw [hΨ₁, h]
      exact TensorProduct.tmul_zero _ _
    have hleft : ψ (n ⊗ₜ[X.B] X.d b) =
        ((wedgePair X).flip (X.d b)).lTensor M (F.connection X n) := by
      show Ψ (F.connection Y (ι (n ⊗ₜ[X.B] X.d b))) = _
      rw [hιz, (F.connection Y).leibniz, map_add, hzero, add_zero,
        ← connection_natural F r τr hτr]
      exact curvatureProjection_smul F X r τr hspan _ _ hqz H Ψ hΨ
        (fun b ↦ (congrArg H (hτr b)).trans (hR b)) _
    have hright : α (n ⊗ₜ[X.B] X.d b) =
        ((wedgePair X).flip (X.d b)).lTensor M (F.connection X n) := by
      show B₂ (C.toLinearMap 1 (n ⊗ₜ[X.B] one.symm (X.d b))) = _
      rw [C.map_tmul, ← hD, hDz, TensorProduct.tmul_zero, add_zero, hc]
      rfl
    exact hleft.trans hright.symm
  apply Crystalline.Connection.isIntegrable_of_comp_eq_zero
  intro m
  apply B₂.injective
  have h := (DFunLike.congr_fun hα (F.connection X m)).symm
  show α (c m) = 0
  rw [hc, h]
  have hιm : ι (F.connection X m) = crystalRestriction F l m - crystalRestriction F r m := hιc m
  exact (congrArg (fun n ↦ Ψ (F.connection Y n)) hιm).trans
    (curvatureProjection_cancel F X l r τl τr hτl hτr hspan Ψ
      (fun n b ↦ hΨ₀ n _ (hL b)) (fun n b ↦
        (hΨ₁ n _).trans ((congrArg (fun v : X.Omega × ⋀[X.B]^2 X.Omega ↦
          n ⊗ₜ[X.B] v.2) (hR b)).trans (TensorProduct.tmul_zero _ _))) m)

end

open Crystalline Stacks.DeRham.DifferentialDescent in
/-- Paper: GB (3.1.1), p. 10. On every thickening the first-order connection
of a crystal squares to zero after extension to each degree of PD forms. -/
theorem Crystal.differential_comp (F : Crystal S) (X : Cris S) (k : ℕ) :
    X.covariantDifferential (F.connection X) k ≫ X.covariantDifferential (F.connection X) (k+1) = 0 :=
  by
    obtain ⟨π, hπ, hker, hd⟩ := X.omegaComparison
    let P := sourceDeRham A X.B
    let c : Crystalline.Connection A X.B π (F.value X) :=
      { toAddMonoidHom := (F.connection X).toAddMonoidHom
        leibniz' := fun b m ↦ by rw [hd]; exact (F.connection X).leibniz b m }
    let hgen := generationHypothesis_of_ker_eq_relations X.B.dividedPowers P π hker
    let C := extendedConnection P π hπ hgen c
    have hc := principalConnectionIntegrable F X P hπ hgen hd c (fun _ ↦ rfl)
    choose E hE using X.formsEquivExteriorPower
    have hEcomp (p : ℕ) :
        X.transportConnection C E p = X.covariantDifferential (F.connection X) p :=
      (X.existsUnique_covariantDifferential (F.connection X) p).unique
        (X.transportConnection_exact C hd E hE p)
        (X.existsUnique_covariantDifferential (F.connection X) p).exists.choose_spec
    rw [← hEcomp k, ← hEcomp (k+1)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    let T p := X.formsTensorExteriorEquiv (F.value X) (E p)
    have hz : C.toLinearMap (k+1) (C.toLinearMap k (T k t)) = 0 :=
      DFunLike.congr_fun (extendedConnection_comp_self_eq_zero P π hπ hgen c hc k) (T k t)
    show (T (k+2)).symm (C.toLinearMap (k+1)
      (T (k+1) ((T (k+1)).symm (C.toLinearMap k (T k t))))) = 0
    rw [(T (k+1)).apply_symm_apply, hz, map_zero]

/-- Paper: GB (3.1.1), p. 10. Evaluation of the crystalline de Rham complex
with crystal coefficients on an affine thickening. -/
@[expose] def Crystal.deRhamComplex (F : Crystal S) (X : Cris S) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (X.formsWith (F.value X)) (X.covariantDifferential (F.connection X))
    (F.differential_comp X)

section

private theorem exteriorMap {X Y : Cris S} (f : X ⟶ Y)
    (τ : X.Omega →ₛₗ[f.hom.toRingHom] Y.Omega) (k : ℕ) :
    ∃ g : X.forms k →ₛₗ[f.hom.toRingHom] Y.forms k,
      ∀ ω, g (X.wedge ω) = Y.wedge (fun i ↦ τ (ω i)) := by
  let g₀ := (Y.alternatingRelations k).mkQ.comp (PiTensorProduct.map (fun _ : Fin k ↦ τ))
  have hK : X.alternatingRelations k ≤ LinearMap.ker g₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, h⟩, rfl⟩
    refine LinearMap.mem_ker.mpr ((congrArg (Y.alternatingRelations k).mkQ
      (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω)).trans ?_)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨_, ⟨i, j, hij, congrArg τ h⟩, rfl⟩)
  exact ⟨(X.alternatingRelations k).liftQ g₀ hK, fun ω ↦
    ((X.alternatingRelations k).liftQ_apply g₀ _).trans
      (congrArg (Y.alternatingRelations k).mkQ (PiTensorProduct.map_tprod (fun _ : Fin k ↦ τ) ω))⟩

private theorem deRhamMap (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y) :
    ∃ g : F.deRhamComplex X ⟶ F.deRhamComplex Y,
      ∀ (k : ℕ) (m : F.value X) (b : Fin k → X.B),
        g.f k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
          crystalRestriction F f m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f.hom (b i))) := by
  obtain ⟨τ, hτ⟩ := omegaMap f
  choose σ hσ using exteriorMap f τ
  let t k := TensorProduct.map (crystalRestriction F f) (σ k)
  let q k : X.formsWith (F.value X) k ⟶ Y.formsWith (F.value Y) k :=
    ModuleCat.ofHom (X := X.formsWith (F.value X) k) (Y := Y.formsWith (F.value Y) k)
      { toFun := t k
        map_add' := (t k).map_add
        map_smul' := fun a v ↦ ((t k).map_smulₛₗ (algebraMap A X.B a) v).trans
          (congrArg (· • t k v) (f.hom.commutes a)) }
  have hq k (m : F.value X) (ω : Fin k → X.Omega) :
      q k (m ⊗ₜ[X.B] X.wedge ω) =
        crystalRestriction F f m ⊗ₜ[Y.B] Y.wedge (fun i ↦ τ (ω i)) :=
    (TensorProduct.map_tmul (crystalRestriction F f) (σ k) m _).trans
      (congrArg (crystalRestriction F f m ⊗ₜ[Y.B] ·) (hσ k ω))
  have hqb k (m : F.value X) (b : Fin k → X.B) :
      q k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
        crystalRestriction F f m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f.hom (b i))) :=
    (hq k m _).trans (congrArg (fun ω ↦ crystalRestriction F f m ⊗ₜ[Y.B] Y.wedge ω)
      (funext fun i ↦ hτ (b i)))
  refine ⟨CochainComplex.ofHom q ?_, hqb⟩
  intro k
  have hdx : (F.deRhamComplex X).d k (k+1) = X.covariantDifferential (F.connection X) k :=
    CochainComplex.of_d _ _ k
  have hdy : (F.deRhamComplex Y).d k (k+1) = Y.covariantDifferential (F.connection Y) k :=
    CochainComplex.of_d _ _ k
  rw [hdx, hdy]
  apply Cris.formsHom_ext_exact
  intro m b
  let ω := fun i ↦ X.d (b i)
  let ω' := fun i ↦ Y.d (f.hom (b i))
  let w := (X.exists_wedgeLeft ω).choose
  let w' := (Y.exists_wedgeLeft ω').choose
  have ht (v : F.value X ⊗[X.B] X.Omega) :
      q (k+1) (w.lTensor (F.value X) v) =
        w'.lTensor (F.value Y) ((TensorProduct.map (crystalRestriction F f) τ) v) := by
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
        have hv₁ : t (k+1) (w.lTensor (F.value X) v) =
            w'.lTensor (F.value Y) ((TensorProduct.map (crystalRestriction F f) τ) v) := hv
        have hv₂ : t (k+1) (w.lTensor (F.value X) v') =
            w'.lTensor (F.value Y) ((TensorProduct.map (crystalRestriction F f) τ) v') := hv'
        show t (k+1) (w.lTensor (F.value X) (v + v')) = _
        rw [map_add, map_add, map_add, map_add, hv₁, hv₂]
    | tmul n a =>
        rw [LinearMap.lTensor_tmul, (X.exists_wedgeLeft ω).choose_spec a, hq, TensorProduct.map_tmul,
          LinearMap.lTensor_tmul, (Y.exists_wedgeLeft ω').choose_spec (τ a)]
        have hω : (τ ∘ ω) = ω' := funext fun i ↦ hτ (b i)
        have hcons : (fun i ↦ τ ((Fin.cons a ω : Fin (k+1) → X.Omega) i)) = Fin.cons (τ a) ω' := by
          calc
            _ = Fin.cons (τ a) (τ ∘ ω) := Fin.comp_cons τ a ω
            _ = _ := by rw [hω]
        exact congrArg (fun v ↦ crystalRestriction F f n ⊗ₜ[Y.B] Y.wedge v) hcons
  have hd := (X.existsUnique_covariantDifferential (F.connection X) k).exists.choose_spec m b
  have hd' := (Y.existsUnique_covariantDifferential (F.connection Y) k).exists.choose_spec
    (crystalRestriction F f m) (fun i ↦ f.hom (b i))
  exact (congrArg (q (k+1)) hd).trans
    ((ht _).trans ((congrArg (w'.lTensor (F.value Y)) (connection_natural F f τ hτ m)).trans
      (hd'.symm.trans (congrArg (Y.covariantDifferential (F.connection Y) k) (hqb k m b).symm))))

end

/-- Paper: GB (3.1.1), p. 10. The complexes of a crystal form a functor on
ring thickenings. On an exact exterior monomial the chain map transports the
coefficient by the crystal and applies the ring arrow to each parameter. -/
theorem Crystal.exists_deRhamFunctor (F : Crystal S) :
    ∃ G : Cris S ⥤ CochainComplex (ModuleCat.{u} A) ℕ,
    ∃ e : ∀ X, G.obj X ≅ F.deRhamComplex X,
      ∀ {X Y : Cris S} (f : X ⟶ Y) (k : ℕ) (m : F.value X) (b : Fin k → X.B),
        let res : F.value X → F.value Y := fun x ↦ F.obj.map f.op.op x
        ((e X).inv ≫ G.map f ≫ (e Y).hom).f k (m ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) =
          res m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (f.hom (b i))) := by
  choose g hg using fun (X Y : Cris S) (f : X ⟶ Y) ↦ deRhamMap F f
  let G : Cris S ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
    { obj := F.deRhamComplex
      map := fun f ↦ g _ _ f
      map_id := fun X ↦ by
        apply HomologicalComplex.Hom.ext
        funext k
        apply Cris.formsHom_ext_exact
        intro m b
        exact (hg X X (𝟙 X) k m b).trans
          (congrArg (· ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (b i))) (crystalRestriction_id F X m))
      map_comp := fun {X Y Z} f f' ↦ by
        apply HomologicalComplex.Hom.ext
        funext k
        apply Cris.formsHom_ext_exact
        intro m b
        show (g X Z (f ≫ f')).f k _ = (g Y Z f').f k ((g X Y f).f k _)
        rw [hg, hg, hg, crystalRestriction_comp]
        rfl }
  refine ⟨G, fun _ ↦ Iso.refl _, fun f k m b ↦ ?_⟩
  rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact hg _ _ f k m b

end Forms

namespace CrystalPresentation
variable {S : CrisBase A} (T : CrystalPresentation S) [Algebra.FiniteType A S.R]

/-- Paper: GB (3.2.1), p. 10. The modules at the positive levels, scalar-compatible
projections from their limit and transition maps. Surjectivity and the kernel formula
express base change along the quotient of consecutive rings. The last two fields
identify the chosen limit with all compatible families. -/
structure ModuleSystem where
  limit : ModuleCat.{u} A
  [scalars : Module T.CompletedRing limit]
  base_smul : ∀ (a : A) (m : limit),
    a • m = T.toCompletion (algebraMap A T.P a) • m
  level : ∀ r, ModuleCat.{u} (T.fiber r).B
  proj : ∀ r, limit →ₛₗ[T.scalarProjection r] level r
  proj_surjective : ∀ r, Function.Surjective (proj r)
  step : ∀ r, level (r+1) →ₛₗ[T.ringStep r] level r
  compat : ∀ r m, step r (proj (r+1) m) = proj r m
  kernel : ∀ r (m : level (r+1)), step r m = 0 ↔
    m ∈ RingHom.ker (T.ringStep r) • (⊤ : Submodule (T.fiber (r+1)).B (level (r+1)))
  lift : ∀ x : ∀ r, level r, (∀ r, step r (x (r+1)) = x r) → ∃ m, ∀ r, proj r m = x r
  separated : ∀ m m' : limit, (∀ r, proj r m = proj r m') → m = m'

attribute [instance] ModuleSystem.scalars

section

private theorem baseChangeOfSurjective
    {R B V W : Type*} [CommRing R] [CommRing B]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module B W]
    (φ : R →+* B) (hφ : Function.Surjective φ)
    (g : V →ₛₗ[φ] W) (hg : Function.Surjective g)
    (hker : ∀ v, g v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule R V)) :
    letI := φ.toAlgebra
    ∃! e : B ⊗[R] V ≃ₗ[B] W, ∀ b v, e (b ⊗ₜ[R] v) = b • g v := by
  let : Algebra R B := φ.toAlgebra
  let : Module R W := Module.compHom W φ
  let : IsScalarTower R B W := IsScalarTower.of_compHom R B W
  let g₀ : V →ₗ[R] W := { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
  let q := TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (V →ₗ[R] W) g₀)
  have hq (b : B) (v : V) : q (b ⊗ₜ[R] v) = b • g v := rfl
  let u := TensorProduct.mk R B V 1
  have hu : Function.Surjective u := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b v =>
        obtain ⟨a, rfl⟩ := hφ b
        refine ⟨a • v, ?_⟩
        show (1 : B) ⊗ₜ[R] (a • v) = φ a ⊗ₜ[R] v
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
    | add x y hx hy =>
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        exact ⟨v + w, u.map_add _ _⟩
  have hqu (v : V) : q (u v) = g v := (hq 1 v).trans (one_smul _ _)
  have hku : RingHom.ker φ • (⊤ : Submodule R V) ≤ LinearMap.ker u := by
    refine Submodule.smul_le.mpr fun a ha v _ ↦ LinearMap.mem_ker.mpr ?_
    have ha' : algebraMap R B a = 0 := RingHom.mem_ker.mp ha
    show (1 : B) ⊗ₜ[R] (a • v) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, ha', zero_mul, TensorProduct.zero_tmul]
  have hqi : Function.Injective q := by
    intro x y hxy
    obtain ⟨v, rfl⟩ := hu x
    obtain ⟨w, rfl⟩ := hu y
    have hzero : g (v - w) = 0 := by
      rw [map_sub, ← hqu v, ← hqu w, hxy, sub_self]
    exact sub_eq_zero.mp ((u.map_sub v w).symm.trans (hku ((hker _).mp hzero)))
  have hqs : Function.Surjective q := fun w ↦
    let ⟨v, hv⟩ := hg w
    ⟨u v, (hqu v).trans hv⟩
  let e : B ⊗[R] V ≃ₗ[B] W := LinearEquiv.ofBijective q ⟨hqi, hqs⟩
  refine ⟨e, hq, fun e' he' ↦ ?_⟩
  apply LinearEquiv.toLinearMap_injective
  exact TensorProduct.AlgebraTensorModule.ext fun b v ↦ (he' b v).trans (hq b v).symm

end

/-- Paper: GB (3.2.1), p. 10. Every transition induces the canonical
base-change isomorphism of modules along the quotient of consecutive rings. -/
theorem ModuleSystem.step_baseChange (M : T.ModuleSystem) (r : ℕ) :
    letI := (T.ringStep r).toAlgebra
    ∃! e : (T.fiber r).B ⊗[(T.fiber (r+1)).B] M.level (r+1) ≃ₗ[(T.fiber r).B] M.level r,
      ∀ b m, e (b ⊗ₜ[(T.fiber (r+1)).B] m) = b • M.step r m := by
  have hφ : Function.Surjective (T.ringStep r) :=
    Ideal.Quotient.factor_surjective (T.filtration.anti (Nat.le_succ (r+1)))
  have hs : Function.Surjective (M.step r) := fun m ↦ by
    obtain ⟨x, rfl⟩ := M.proj_surjective r m
    exact ⟨M.proj (r+1) x, M.compat r x⟩
  exact baseChangeOfSurjective _ hφ (M.step r) hs (M.kernel r)

section

private theorem regularModuleLimitEquiv {R : Type*} [CommRing R] (F : System R) :
    ∃ e : F.limit ≃ₗ[F.limit] F.moduleLimit R, ∀ n x,
      Submodule.quotEquivOfEq _ _ (congrFun F.regular_levels n) ((e x).val n) = x.val n := by
  let Q (n : ℕ) := F.level n • (⊤ : Submodule R R)
  let b n := Submodule.quotEquivOfEq (Q n) (F.level n) (congrFun F.regular_levels n)
  have hb (n : ℕ) (x : R ⧸ F.level (n+1)) :
      Submodule.factor (Submodule.smul_mono (F.anti (Nat.le_succ n)) le_rfl)
        ((b (n+1)).symm x) = (b n).symm (F.step n x) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  let f : F.limit →ₗ[F.limit] F.moduleLimit R :=
    { toFun := fun x ↦ ⟨fun n ↦ (b n).symm (x.val n), by
        intro n
        exact (hb n (x.val (n+1))).trans (congrArg (b n).symm (F.compat x (Nat.le_succ n)))⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ (b n).symm.map_add _ _)
      map_smul' := fun a x ↦ Subtype.ext (funext fun n ↦ by
        have hx : ∀ (r s : R),
            (b n).symm (Ideal.Quotient.mk (F.level n) r * Ideal.Quotient.mk (F.level n) s) =
              Ideal.Quotient.mk (F.level n) r • (b n).symm (Ideal.Quotient.mk (F.level n) s) :=
          fun r s ↦ (congrArg (b n).symm ((Ideal.Quotient.mk (F.level n)).map_mul r s).symm).trans
            (_root_.Module.Quotient.mk_smul_mk R (F.level n) r s).symm
        refine (show (b n).symm (a.val n * x.val n) = a.val n • (b n).symm (x.val n) from ?_)
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val n)
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.val n)
        rw [← hr, ← hs]
        exact hx r s) }
  have hf (x : F.limit) (n : ℕ) : b n ((f x).val n) = x.val n := (b n).apply_symm_apply _
  have hi : Function.Injective f := fun x y h ↦ Subtype.ext (funext fun n ↦
    (hf x n).symm.trans ((congrArg (fun z : F.moduleLimit R ↦ b n (z.val n)) h).trans (hf y n)))
  have hs : Function.Surjective f := by
    intro y
    let x : F.limit := ⟨fun n ↦ b n (y.val n), by
      show (fun n ↦ b n (y.val n)) ∈ TauCeti.ringTowerLimit F.step
      rw [TauCeti.mem_ringTowerLimit]
      intro n
      apply (b n).symm.injective
      rw [← hb, (b (n+1)).symm_apply_apply, (b n).symm_apply_apply]
      exact y.property n⟩
    exact ⟨x, Subtype.ext (funext fun n ↦ (b n).symm_apply_apply (y.val n))⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, fun n x ↦ hf x n⟩

private theorem scalarProjection_coord (r : ℕ) (x : T.CompletedRing) :
    T.scalarProjection r x = (T.completionEquiv x).val (r+1) := rfl

private theorem scalarProjection_surjective (r : ℕ) :
    Function.Surjective (T.scalarProjection r) := by
  intro x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨T.completionEquiv.symm (T.filtration.of y),
    (T.scalarProjection_coord r _).trans (congrArg (fun z : T.filtration.limit ↦ z.val (r+1))
      (T.completionEquiv.apply_symm_apply _)) |>.trans hy⟩

private theorem regularLimit_lift (x : ∀ r, (T.fiber r).B)
    (hx : ∀ r, T.ringStep r (x (r+1)) = x r) :
    ∃ m : T.CompletedRing, ∀ r, T.scalarProjection r m = x r := by
  let F := T.filtration
  let y : (n : ℕ) → T.envelope.object ⧸ F.level n
    | 0 => F.step 0 (x 0)
    | n+1 => x n
  have hy : y ∈ F.limit := by
    show y ∈ TauCeti.ringTowerLimit F.step
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    cases n with
    | zero => rfl
    | succ n => exact hx n
  refine ⟨T.completionEquiv.symm ⟨y, hy⟩, fun r ↦ ?_⟩
  rw [T.scalarProjection_coord, T.completionEquiv.apply_symm_apply]

private theorem regularLimit_separated (x y : T.CompletedRing)
    (h : ∀ r, T.scalarProjection r x = T.scalarProjection r y) : x = y := by
  apply T.completionEquiv.injective
  refine Subtype.ext (funext fun n ↦ ?_)
  cases n with
  | succ n => exact h n
  | zero =>
      exact (T.filtration.compat (T.completionEquiv x) (Nat.le_succ 0)).symm.trans
        ((congrArg (T.filtration.step 0) (h 0)).trans
          (T.filtration.compat (T.completionEquiv y) (Nat.le_succ 0)))

end

/-- Paper: GB §3.2, p. 10. The regular system is the factorial completion of the
regular envelope module, with its canonical projections at every positive level. -/
theorem exists_regularSystem :
    letI := Module.compHom (T.filtration.moduleLimit T.envelope.object) T.completionEquiv.toRingHom
    ∃ (M : T.ModuleSystem) (e : M.limit ≃ₗ[T.CompletedRing]
        T.filtration.moduleLimit T.envelope.object)
      (b : ∀ r, M.level r ≃ₗ[(T.fiber r).B] (T.fiber r).B),
      ∀ r m, b r (M.proj r m) =
        (Submodule.quotEquivOfEq _ _ (congrFun T.filtration.regular_levels (r+1)))
          ((e m).val (r+1)) := by
  let : Module T.CompletedRing (T.filtration.moduleLimit T.envelope.object) :=
    Module.compHom _ T.completionEquiv.toRingHom
  let a := T.toCompletion.comp (algebraMap A T.P)
  let L := (ModuleCat.restrictScalars a).obj (ModuleCat.of T.CompletedRing T.CompletedRing)
  let M : T.ModuleSystem :=
    { limit := L
      scalars := inferInstanceAs (Module T.CompletedRing T.CompletedRing)
      base_smul := fun _ _ ↦ rfl
      level := fun r ↦ ModuleCat.of (T.fiber r).B (T.fiber r).B
      proj := fun r ↦
        { toFun := T.scalarProjection r
          map_add' := (T.scalarProjection r).map_add
          map_smul' := (T.scalarProjection r).map_mul }
      proj_surjective := T.scalarProjection_surjective
      step := fun r ↦
        { toFun := T.ringStep r
          map_add' := (T.ringStep r).map_add
          map_smul' := (T.ringStep r).map_mul }
      compat := fun r x ↦ T.filtration.compat (T.completionEquiv x) (Nat.le_succ (r+1))
      kernel := fun r m ↦ by
        show T.ringStep r m = 0 ↔ m ∈ RingHom.ker (T.ringStep r) •
          (⊤ : Submodule (T.fiber (r+1)).B (T.fiber (r+1)).B)
        rw [show RingHom.ker (T.ringStep r) •
            (⊤ : Submodule (T.fiber (r+1)).B (T.fiber (r+1)).B) = RingHom.ker (T.ringStep r) from
          Ideal.mul_top _]
        exact RingHom.mem_ker.symm
      lift := T.regularLimit_lift
      separated := T.regularLimit_separated }
  obtain ⟨e, he⟩ := regularModuleLimitEquiv T.filtration
  let c : M.limit ≃ₗ[T.CompletedRing] T.filtration.moduleLimit T.envelope.object :=
    { T.completionEquiv.toAddEquiv.trans e.toAddEquiv with
      map_smul' := fun x y ↦ (congrArg e (T.completionEquiv.map_mul x y)).trans (e.map_smul _ _) }
  exact ⟨M, c, fun _ ↦ LinearEquiv.refl _ _, fun r x ↦ (he (r+1) (T.completionEquiv x)).symm⟩

end CrystalPresentation
end Masullo
