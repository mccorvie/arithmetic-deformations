module

public import Masullo.GeneralBases.Sec6_SlotLine
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Masullo.GeneralBases.Sec6_SlotTangent
import Masullo.GeneralBases.Sec6_SlotIntegral
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Contraction in the direction of the new coordinate, followed by integration.
The horizontal derivatives are taken over the original PD base. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open scoped ChangeOfRings

/-- Semilinear coefficient restriction along an affine crystalline arrow. -/
@[expose] public def res (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y) :
    F.value X →ₛₗ[f.hom.toRingHom] F.value Y :=
  F.obj.restrictₛₗ f.op.op

private theorem res_comp (F : Crystal S) {X Y Z : Cris S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : F.value X) :
    res F g (res F f m) = res F (f ≫ g) m :=
  (F.obj.map_comp_apply f.op.op g.op.op m).symm

/-- Explicit base change on the coefficient module, as in GB §3. -/
public theorem crystalBaseChange (F : Crystal S) {X Y : Cris S} (f : X ⟶ Y)
    (φ : X.B →+* Y.B) (hφ : f.hom.toRingHom = φ) :
    letI := φ.toAlgebra
    ∃ e : Y.B ⊗[X.B] F.value X ≃ₗ[Y.B] F.value Y,
      ∀ y m, e (y ⊗ₜ[X.B] m) = y • res F f m := by
  subst φ
  let φ := f.hom.toRingHom
  let : Algebra X.B Y.B := φ.toAlgebra
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv (F.value X) (F.value Y)
  let g := adj.symm (F.obj.map f.op.op)
  have : IsIso g := F.property f
  let e : Y.B ⊗[X.B] F.value X ≃ₗ[Y.B] F.value Y := (asIso g).toLinearEquiv
  have hunit (m : F.value X) : e ((1 : Y.B) ⊗ₜ[X.B,φ] m) = res F f m :=
    congrArg (fun h : F.value X ⟶ (ModuleCat.restrictScalars φ).obj (F.value Y) ↦ h m)
      (adj.apply_symm_apply (F.obj.map f.op.op))
  refine ⟨e, fun y m ↦ ?_⟩
  have hy : y • ((1 : Y.B) ⊗ₜ[X.B] m) = y ⊗ₜ[X.B] m :=
    (TensorProduct.smul_tmul' y (1 : Y.B) m).trans
      (congrArg (fun t ↦ t ⊗ₜ[X.B] m) (mul_one y))
  exact (congrArg e hy.symm).trans ((e.map_smul _ _).trans (congrArg (y • ·) (hunit m)))
/-- Identify the alternating quotient of §3 with the exterior power on generators. -/
public theorem formsEquivExteriorPower (X : Cris S) (k : ℕ) :
    ∃ E : X.forms k ≃ₗ[X.B] ⋀[X.B]^k X.Omega,
      ∀ ω, E (X.wedge ω) = exteriorPower.ιMulti X.B k ω := by
  let K := X.alternatingRelations k
  let a : X.Omega [⋀^Fin k]→ₗ[X.B] X.forms k :=
    { toMultilinearMap := (X.alternatingRelations k).mkQ.compMultilinearMap (PiTensorProduct.tprod X.B)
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

private theorem pullAlt {R B W M N : Type u} [CommRing R] [CommRing B] [AddCommGroup W]
    [Module R W] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    {f : R →+* B} (k : ℕ) (v : W →ₛₗ[f] M) (a : M [⋀^Fin k]→ₗ[B] N) :
    ∃ g : (⋀[R]^k W) →ₛₗ[f] N, ∀ w, g (exteriorPower.ιMulti R k w) = a (v ∘ w) := by
  let : Module R N := Module.compHom _ f
  let b : W [⋀^Fin k]→ₗ[R] N := {
    toFun := fun w ↦ a (v ∘ w)
    map_update_add' := fun w i x y ↦ by
      simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
    map_update_smul' := fun w i r x ↦ by
      simp only [Function.comp_update, map_smulₛₗ, AlternatingMap.map_update_smul]
      rfl
    map_eq_zero_of_eq' := fun w i j h e ↦ a.map_eq_zero_of_eq _ (congrArg v h) e }
  let g := exteriorPower.alternatingMapLinearEquiv b
  exact ⟨{toFun := g, map_add' := g.map_add, map_smul' := g.map_smul},
    fun w ↦ exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b w⟩

private theorem extract {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (k : ℕ) :
    ∃ a : (R × V) [⋀^Fin (k+1)]→ₗ[R] ⋀[R]^k V,
      (∀ w, (∀ i, (w i : R × V).1 = 0) → a w = 0) ∧
      ∀ u w, (u : R × V).1 = 1 → (∀ i, (w i : R × V).1 = 0) →
        a (Fin.cons u w) = exteriorPower.ιMulti R k (fun i ↦ (w i).2) := by
  let b := (exteriorPower.ιMulti R k (M := V)).compLinearMap (LinearMap.snd R R V)
  let g : R × V →ₗ[R] (R × V) [⋀^Fin k]→ₗ[R] ⋀[R]^k V :=
    (LinearMap.fst R R V).smulRight b
  have hg (x : R × V) : g x = x.1 • b := rfl
  refine ⟨AlternatingMap.alternatizeUncurryFin g, fun w hw ↦ ?_, fun u w hu hw ↦ ?_⟩
  · simp only [AlternatingMap.alternatizeUncurryFin_apply, hg, hw, zero_smul,
      zero_apply, smul_zero, Finset.sum_const_zero]
  · rw [AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hg, hu, hw, Fin.val_zero, pow_zero, one_smul,
      zero_smul, zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
      Fin.removeNth_zero, Fin.tail_cons]
    rfl

variable {X : Cris S} {n : ℕ}

private theorem takeVertical (C : Line X (n+1)) (B : Line X n)
    (f : C.Y ⟶ B.Y) (hf : C.incl ≫ f = B.incl) (k : ℕ) :
    letI := B.incl.hom.toRingHom.toAlgebra
    ∃ g : C.Y.forms (k+1) →ₛₗ[f.hom.toRingHom] (B.Y.B ⊗[X.B] X.forms k),
      (∀ w : Fin (k+1) → X.B, g (C.Y.wedge fun i ↦ C.Y.d (C.incl.hom (w i))) = 0) ∧
      ∀ w : Fin k → X.B, g (C.Y.wedge (Fin.cons (C.Y.d C.t)
        (fun i ↦ C.Y.d (C.incl.hom (w i))))) = 1 ⊗ₜ[X.B] X.wedge (fun i ↦ X.d (w i)) := by
  let := B.incl.hom.toRingHom.toAlgebra
  let V := B.Y.B ⊗[X.B] X.Omega
  let j : X.Omega →ₛₗ[B.incl.hom.toRingHom] (B.Y.B × V) := {
    toFun := fun z ↦ (0, 1 ⊗ₜ[X.B] z)
    map_add' := fun x y ↦ Prod.ext (add_zero _).symm (TensorProduct.tmul_add _ _ _)
    map_smul' := fun r z ↦ Prod.ext (mul_zero _).symm (by
      change (1 : B.Y.B) ⊗ₜ[X.B] (r • z) = (algebraMap X.B B.Y.B r) • ((1 : B.Y.B) ⊗ₜ[X.B] z)
      rw [algebraMap_smul, TensorProduct.tmul_smul]) }
  obtain ⟨v,hv,ht⟩ := C.direction B.bound B.incl f hf j (1,0)
  obtain ⟨a,ha,hb⟩ := extract (R := ↑B.Y.B) (V := V) k
  obtain ⟨g,hg⟩ := pullAlt _ v a
  obtain ⟨e,he⟩ := formsEquivExteriorPower C.Y (k+1)
  obtain ⟨d,hd⟩ := formsEquivExteriorPower X k
  let s := (exteriorPower.baseChangeEquiv X.B X.Omega B.Y.B k).symm ≪≫ₗ d.symm.baseChange X.B B.Y.B _ _
  refine ⟨s.toLinearMap.comp (g.comp e.toLinearMap), fun w ↦ ?_, fun w ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, hg]
    rw [ha _ (fun i ↦ by rw [Function.comp_apply, hv]; rfl), map_zero]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, hg, Fin.comp_cons]
    rw [hb _ _ (by rw [ht]) (fun i ↦ by rw [Function.comp_apply, hv]; rfl)]
    simp only [Function.comp_apply, hv]
    change s (exteriorPower.ιMulti B.Y.B k (fun i ↦ (1 : B.Y.B) ⊗ₜ[X.B] X.d (w i))) = _
    rw [LinearEquiv.trans_apply, exteriorPower.baseChangeEquiv_symm_ιMulti_tmul
      (fun _ ↦ 1) (fun i ↦ X.d (w i)), Finset.prod_const_one, ← hd, LinearEquiv.baseChange_tmul,
      LinearEquiv.symm_apply_apply]


/-- Coefficient-valued exact monomials. -/
@[expose] public def word (F : Crystal S) (Y : Cris S) {k : ℕ} (m : F.value Y) (w : Fin k → Y.B) :
    F.value Y ⊗[Y.B] Y.forms k :=
  m ⊗ₜ[Y.B] Y.wedge (fun i ↦ Y.d (w i))

/-- The integral kills horizontal forms and raises the divided-power index
on forms beginning with the differential of the line coordinate. -/
public theorem Line.interior (F : Crystal S) (C : Line X (2*n+1+1)) (hX : Bound X n)
    (s : X.B) (hs : s ∈ X.B.ideal) (k : ℕ) :
    ∃ H : (F.value C.Y ⊗[C.Y.B] C.Y.forms (k+1)) →+ (F.value X ⊗[X.B] X.forms k),
      (∀ m (w : Fin (k+1) → X.B), H (word F C.Y m (C.incl.hom ∘ w)) = 0) ∧
      ∀ j m (w : Fin k → X.B),
        H (word F C.Y (C.Y.B.dividedPowers.dpow j C.t • res F C.incl m)
          (Fin.cons C.t (C.incl.hom ∘ w))) =
            word F X (X.B.dividedPowers.dpow (j+1) s • m) w := by
  obtain ⟨B⟩ := line_exists X (2*n+1)
  obtain ⟨f,⟨hf,ht⟩,-⟩ := C.lift B.incl (B.bound.mono (Nat.le_succ _)) B.t B.mem
  let := B.incl.hom.toRingHom.toAlgebra
  obtain ⟨I,hi⟩ := B.integrate hX s hs
  obtain ⟨g,hg,hd⟩ := takeVertical C B f hf k
  obtain ⟨e,he⟩ := crystalBaseChange F B.incl _ rfl
  let q := e.symm.toLinearMap.comp (res F f)
  let V := F.value X ⊗[X.B] X.forms k
  let p := (TensorProduct.AlgebraTensorModule.distribBaseChange X.B B.Y.B (F.value X) (X.forms k)).symm
  let J := (TensorProduct.lid X.B V).toLinearMap.comp (I.rTensor V)
  let H := J.toAddMonoidHom.comp (p.toAddMonoidHom.comp (TensorProduct.map q g).toAddMonoidHom)
  refine ⟨H, fun m w ↦ ?_, fun j m w ↦ ?_⟩
  · change J (p (q m ⊗ₜ[B.Y.B] g (C.Y.wedge fun i ↦ C.Y.d (C.incl.hom (w i))))) = _
    rw [hg, TensorProduct.tmul_zero, map_zero, map_zero]
  · have hq : q (C.Y.B.dividedPowers.dpow j C.t • res F C.incl m) =
        B.Y.B.dividedPowers.dpow j B.t ⊗ₜ[X.B] m := by
      apply e.injective
      rw [he]
      change e (e.symm (res F f _)) = _
      rw [LinearEquiv.apply_symm_apply, map_smulₛₗ, res_comp, hf, f.pd.map_dpow C.mem]
      exact congrArg (fun z ↦ B.Y.B.dividedPowers.dpow j z • res F B.incl m) ht
    have hw : (fun i ↦ C.Y.d ((Fin.cons C.t (C.incl.hom ∘ w) : Fin (k+1) → C.Y.B) i)) =
        Fin.cons (C.Y.d C.t) (fun i ↦ C.Y.d (C.incl.hom (w i))) :=
      Fin.comp_cons C.Y.d.toDerivation _ _
    dsimp only [H, word, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      TensorProduct.map_tmul]
    rw [hw, hq, hd]
    change J (p _) = _
    unfold J p
    rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, hi, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
      TensorProduct.smul_tmul']

end Masullo.Slot
