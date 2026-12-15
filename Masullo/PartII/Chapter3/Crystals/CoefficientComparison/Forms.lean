module

public import Masullo.PartII.Chapter3.Crystals.SpecialFibre

/-! The PD differential on an arbitrary trivial thickening and the ordinary
differential on the special-fibre chart. This also allows the base rings
and the closed rings of the two presentations to be different. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection

open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

section Differentials
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (T : Cris S) {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]

/-- The PD differential generates all PD one-forms. -/
theorem d_span : Submodule.span T.B (Set.range T.d) = ⊤ := by
  let W := Submodule.span T.B (Set.range T.d)
  let Q := T.Omega ⧸ W
  have h := T.d_universal (0 : DividedPowerDerivation A T.B (algebraMap A T.B) Q)
  have hz : W.mkQ = (0 : T.Omega →ₗ[T.B] Q) := h.unique
    (fun b => (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_range_self b)))
    (fun _ => rfl)
  apply top_unique
  intro z _
  exact (Submodule.Quotient.mk_eq_zero W).mp (DFunLike.congr_fun hz z)

private theorem forward (p : A →+* K) (q : T.B →+* R)
    (hb : ∀ x, q (algebraMap A T.B x) = algebraMap K R (p x)) (ht : T.B.ideal = ⊥) :
    ∃ l : T.Omega →ₛₗ[q] KaehlerDifferential K R,
      ∀ b, l (T.d b) = KaehlerDifferential.D K R (q b) := by
  let : Module T.B (KaehlerDifferential K R) := Module.compHom _ q
  let d : DividedPowerDerivation A T.B (algebraMap A T.B) (KaehlerDifferential K R) := {
    toFun := fun b => KaehlerDifferential.D K R (q b)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun n x => by rw [map_zsmul, map_zsmul, RingHom.id_apply]
    map_one_eq_zero' := by
      show KaehlerDifferential.D K R (q 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := fun x y => by
      show KaehlerDifferential.D K R (q (x * y)) =
        q x • KaehlerDifferential.D K R (q y) + q y • KaehlerDifferential.D K R (q x)
      rw [map_mul, Derivation.leibniz]
    map_ringHom' := fun x => by
      show KaehlerDifferential.D K R (q (algebraMap A T.B x)) = 0
      rw [hb, (KaehlerDifferential.D K R).map_algebraMap]
    map_dpow' := fun n hn x hx => by
      have hx0 : x = 0 := Ideal.mem_bot.mp (ht ▸ hx)
      rw [hx0, T.B.dividedPowers.dpow_eval_zero hn.ne', map_zero, smul_zero] }
  obtain ⟨l, hl⟩ := (T.d_universal d).exists
  exact ⟨{ toFun := l, map_add' := l.map_add, map_smul' := l.map_smul }, hl⟩

private theorem backward (q : T.B ≃+* R)
    (hb : ∀ a : K, T.d (q.symm (algebraMap K R a)) = 0) :
    ∃ l : KaehlerDifferential K R →ₛₗ[q.symm.toRingHom] T.Omega,
      ∀ x, l (KaehlerDifferential.D K R x) = T.d (q.symm x) := by
  let : Module R T.Omega := Module.compHom _ q.symm.toRingHom
  let : Module K T.Omega := Module.compHom _ (q.symm.toRingHom.comp (algebraMap K R))
  let : IsScalarTower K R T.Omega := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d : Derivation K R T.Omega := {
    toFun := fun x => T.d (q.symm x)
    map_add' := fun x y => by rw [map_add, DividedPowerDerivation.map_add]
    map_smul' := fun a x => by
      show T.d (q.symm (a • x)) = q.symm (algebraMap K R a) • T.d (q.symm x)
      rw [Algebra.smul_def, map_mul, DividedPowerDerivation.leibniz, hb, smul_zero, add_zero]
    map_one_eq_zero' := by
      show T.d (q.symm 1) = 0
      rw [map_one]
      exact T.d.toDerivation.map_one_eq_zero
    leibniz' := fun x y => by
      show T.d (q.symm (x * y)) = q.symm x • T.d (q.symm y) + q.symm y • T.d (q.symm x)
      rw [map_mul, DividedPowerDerivation.leibniz] }
  let l := d.liftKaehlerDifferential
  exact ⟨{ toFun := l, map_add' := l.map_add, map_smul' := l.map_smul },
    fun x => Derivation.liftKaehlerDifferential_comp_D d x⟩

/-- PD differentials of a trivial thickening, over an identified base. -/
theorem omega (p : A →+* K) (hp : Function.Surjective p) (q : T.B ≃+* R)
    (hb : ∀ x, q (algebraMap A T.B x) = algebraMap K R (p x)) (ht : T.B.ideal = ⊥) :
    letI : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
    letI : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
    ∃ l : T.Omega ≃ₛₗ[q.toRingHom] KaehlerDifferential K R,
      ∀ b, l (T.d b) = KaehlerDifferential.D K R (q b) := by
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  obtain ⟨f, hf⟩ := forward T p q.toRingHom hb ht
  obtain ⟨g, hg⟩ := backward T (K := K) q (by
    intro a
    obtain ⟨x, rfl⟩ := hp a
    rw [← hb, q.symm_apply_apply, T.d.map_ringHom])
  have h₁ : (g.comp f : T.Omega →ₗ[T.B] T.Omega) = LinearMap.id := by
    apply LinearMap.ext_on_range (d_span T)
    intro b
    exact (congrArg g (hf b)).trans ((hg _).trans (congrArg T.d (q.symm_apply_apply b)))
  have h₂ : (f.comp g : KaehlerDifferential K R →ₗ[R] KaehlerDifferential K R) = LinearMap.id := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K R)
    intro b
    exact (congrArg f (hg b)).trans ((hf _).trans
      (congrArg (KaehlerDifferential.D K R) (q.apply_symm_apply b)))
  exact ⟨LinearEquiv.ofLinearMap f g h₂ h₁, hf⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Transport the crystalline connection on
a trivial thickening to a prescribed module on its closed affine. -/
theorem closed_connection (E : Crystal S) (hT : Function.Bijective T.augmentation)
    (N : ModuleCat.{u} S.R) (e : E.value T ≃+ N)
    (he : ∀ (b : T.B) m, e (b • m) = T.augmentation b • e m) :
    ∃ (conn : TauCeti.ModuleConnection (KaehlerDifferential.D A S.R) N)
      (forms : E.value T ⊗[T.B] T.Omega ≃+ N ⊗[S.R] KaehlerDifferential A S.R),
      (∀ m b, forms (m ⊗ₜ[T.B] T.d b) =
        e m ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation b)) ∧
      ∀ m, forms (E.connection T m) = conn (e m) := by
  let q := RingEquiv.ofBijective T.augmentation.toRingHom hT
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  have ht : T.B.ideal = ⊥ := T.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mp hT.1)
  obtain ⟨l, hl⟩ := omega T (RingHom.id A) Function.surjective_id q T.augmentation.commutes ht
  let e' : E.value T ≃ₛₗ[q.toRingHom] N := { e with map_smul' := he }
  let forms := TensorProduct.congr e' l
  have hd (m : E.value T) (b : T.B) : forms (m ⊗ₜ[T.B] T.d b) =
      e m ⊗ₜ[S.R] KaehlerDifferential.D A S.R (T.augmentation b) :=
    (TensorProduct.congr_tmul e' l m (T.d b)).trans (congrArg (e m ⊗ₜ[S.R] ·) (hl b))
  let d := forms.toAddMonoidHom.comp ((E.connection T).toAddMonoidHom.comp e.symm.toAddMonoidHom)
  have hm (m : E.value T) : d (e m) = forms (E.connection T m) :=
    congrArg (fun x => forms (E.connection T x)) (e.symm_apply_apply m)
  refine ⟨⟨d, ?_⟩, forms.toAddEquiv, hd, fun m => (hm m).symm⟩
  intro b z
  obtain ⟨m, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := hT.2 b
  refine (congrArg d (he x m).symm).trans ((hm _).trans ?_)
  rw [TauCeti.ModuleConnection.leibniz, map_add, forms.map_smulₛₗ, hd, hm]
  rfl

end Differentials

section Comparison
variable {B : CrystalSpace.{u}} (C : DiagonalChart B.toBase)
local notation "A" => botDPRing (B.ring ⧸ B.prism.I)
local notation "c" => specialFibreChart B C

/-- Identify the base of the affine chart with the residue ring. -/
theorem chart_scalars :
    ∃ p : A →+* (c).A, Function.Surjective p ∧
      ∀ a, algebraMap (c).A (c).base.R (p a) = openScalars B.toBase C.U a := by
  let p : A →+* (c).A := DividedPowerScheme.specSectionHom (A) (c).V.1
  have h : p = (Scheme.ΓSpecIso (CommRingCat.of (A))).inv.hom := by
    change ((Spec (CommRingCat.of (A))).presheaf.map (𝟙 (op ⊤))).hom.comp _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨p, ?_, fun z => ?_⟩
  · rw [h]
    exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective
  · let H := specialFibreSituation B
    have hf : H.f = B.toBase := by
      change B.toBase ≫ Spec.map (𝟙 _) = _
      rw [Spec.map_id, Category.comp_id]
    have he : (algebraMap (c).A (c).base.R).comp p = openScalars B.toBase C.U := by
      refine (DividedPowerScheme.appLE_comp_specSectionHom B.scheme (A) H.f
        (c).V.1 (c).U.1 (c).over).trans ?_
      rw [hf]
      rfl
    exact RingHom.congr_fun he z

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. For any choice of the affine base and
any trivial thickening, a semilinear identification of coefficients gives
the required bijection on one-forms. -/
theorem forms_equiv {S : CrisBase (A)} [Algebra.FiniteType (A) S.R]
    (ρ : S.R ≃+* Γ(B.scheme, C.U))
    (hρ : ρ.toRingHom.comp (algebraMap (A) S.R) = openScalars B.toBase C.U)
    (E : Crystal S) (T : Cris S) (hT : Function.Bijective T.augmentation)
    (N : ModuleCat.{u} (c).base.R)
    (e : E.value T ≃+ N)
    (he : ∀ (b : T.B) m, e (b • m) =
      (show (c).base.R from ρ (T.augmentation b)) • e m) :
    ∃ forms : E.value T ⊗[T.B] T.Omega ≃+
        N ⊗[(c).base.R] KaehlerDifferential (c).A (c).base.R,
      (∀ b : T.B, ∀ z, forms (b • z) = (show (c).base.R from ρ (T.augmentation b)) • forms z) ∧
      ∀ m b, forms (m ⊗ₜ[T.B] T.d b) =
        e m ⊗ₜ[(c).base.R] KaehlerDifferential.D (c).A (c).base.R (ρ (T.augmentation b)) := by
  let q : T.B ≃+* (c).base.R :=
    (RingEquiv.ofBijective T.augmentation.toRingHom hT).trans ρ
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  obtain ⟨p, hp, h⟩ := chart_scalars C
  have ht : T.B.ideal = ⊥ := T.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mp hT.1)
  obtain ⟨l, hl⟩ := omega T p hp q (fun z => (congrArg ρ (T.augmentation.commutes z)).trans
    ((RingHom.congr_fun hρ z).trans (h z).symm)) ht
  let e' : E.value T ≃ₛₗ[q.toRingHom] N :=
    { e with map_smul' := he }
  exact ⟨(TensorProduct.congr e' l).toAddEquiv,
    fun b z => (TensorProduct.congr e' l).map_smulₛₗ b z, fun m b =>
    (TensorProduct.congr_tmul e' l m (T.d b)).trans
      (congrArg (e m ⊗ₜ[(c).base.R] ·) (hl b))⟩

end Comparison
end Masullo.ADIV.FibreConnection
