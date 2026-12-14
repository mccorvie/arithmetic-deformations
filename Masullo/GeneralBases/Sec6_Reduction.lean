module

public import Masullo.GeneralBases.Sec3a
public import Masullo.GeneralBases.Sec3Presentation
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Masullo.GeneralBases.Sec6_Reduction_Imports

/-! # Affine reduction of differential forms in GB Remark 6.3.6

Flat extension of the base divided powers identifies the compatible
envelope with the presenting algebra. To bound the kernel on one-forms,
descend the universal derivation modulo the factorial. For exterior powers,
descend alternating maps with values in modules killed by the factorial.
-/

public section
noncomputable section

namespace Masullo.GlobalCris
open Crystalline
open scoped TensorProduct Pointwise
universe u

section
variable {A B : DividedPowerRing.{u}}

private theorem compat_of_pd {f : A →+* B}
    (h : A.dividedPowers.IsDPMorphism B.dividedPowers f) :
    Crystalline.DividedPowerRing.IsCompatible A B f := by
  have he : B.ideal + A.ideal.map f = B.ideal := by
    rw [Ideal.add_eq_sup, sup_eq_left.mpr h.ideal_comp]
  unfold Crystalline.DividedPowerRing.IsCompatible
  rw [he]
  exact ⟨B.dividedPowers, h, ⟨by rw [Ideal.map_id], fun _ _ ↦ rfl⟩⟩

private theorem pd_of_compat {f : A →+* B}
    (h : Crystalline.DividedPowerRing.IsCompatible A B f) (hi : A.ideal.map f ≤ B.ideal) :
    A.dividedPowers.IsDPMorphism B.dividedPowers f := by
  obtain ⟨δ, hδ, hB⟩ := h
  exact ⟨hi, fun x hx ↦ (hB.dpow_comp (f x) (hi (Ideal.mem_map_of_mem _ hx))).symm.trans
    (hδ.dpow_comp x hx)⟩

variable {S : CrisBase A}

private theorem envelope_bijective (P : CrystalPresentation S)
    (h : RingHom.ker P.π.toRingHom = A.ideal.map (algebraMap A P.P)) :
    Function.Bijective P.envelope.map := by
  let D := P.envelope
  let J := RingHom.ker P.π.toRingHom
  let f := algebraMap A P.P
  let B := DividedPowerRing.of P.P _ (A.dividedPowers.mapOfFlat P.P)
  have ht : A.dividedPowers.IsDPMorphism B.dividedPowers f :=
    DividedPowers.isDPMorphism_mapOfFlat _
  let T : CompatibleTarget A f J := ⟨B, RingHom.id P.P, by
    change J.map (RingHom.id P.P) ≤ A.ideal.map f
    rw [Ideal.map_id]
    exact h.le, compat_of_pd (A := A) (B := B) (f := f) ht⟩
  have hd : A.ideal.map (D.map.comp f) ≤ D.object.ideal := by
    rw [← Ideal.map_map]
    exact (congrArg (Ideal.map D.map) h.symm).le.trans D.carries
  have hD : B.dividedPowers.IsDPMorphism D.object.dividedPowers D.map :=
    (DividedPowers.isDPMorphism_mapOfFlat_iff _ _ D.map).2 (pd_of_compat D.compat hd)
  have hu : IsCompatibleEnvelope A f J D := compatibleEnvelope_isCompatibleEnvelope A f J
  obtain ⟨g, ⟨hg, hgp⟩, _⟩ := hu T
  have he : D.map.comp g = RingHom.id D.object := by
    apply (hu D).unique
    · exact ⟨by rw [RingHom.comp_assoc, hg]; rfl, hD.comp _ hgp⟩
    · exact ⟨rfl, ⟨by rw [Ideal.map_id], fun _ _ ↦ rfl⟩⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, fun x ↦ RingHom.congr_fun hg x, fun x ↦ RingHom.congr_fun he x⟩

private theorem parameter_quotient [Algebra.FiniteType A S.R] (P : CrystalPresentation S)
    (h : RingHom.ker P.π.toRingHom = A.ideal.map (algebraMap A P.P)) (r : ℕ) :
    Function.Surjective (P.parameterMap r) ∧
      (∀ x, P.parameterMap r x = 0 → ∃ y, x = (r+1).factorial • y) := by
  obtain ⟨hi, hs⟩ := envelope_bijective P h
  refine ⟨Ideal.Quotient.mk_surjective.comp hs, fun x hx ↦ ?_⟩
  have hm : P.envelope.map x ∈ P.filtration.level (r+1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  obtain ⟨y, rfl⟩ := hs z
  exact ⟨y, hi ((show P.envelope.map x = (r+1).factorial • P.envelope.map y by
    rw [← Nat.cast_smul_eq_nsmul P.envelope.object]; exact hz.symm).trans
      (map_nsmul P.envelope.map _ _).symm)⟩
end

section
variable {R B M : Type*} [CommRing R] [CommRing B] [AddCommGroup M] [Module R M]

/-- A module killed by n descends through a quotient whose kernel is contained in nR. -/
private theorem descend_module (f : R →+* B) (hf : Function.Surjective f)
    (n : ℕ) (hk : ∀ x, f x = 0 → ∃ y, x = n • y) (hn : ∀ x : M, n • x = 0) :
    ∃ _act : Module B M, ∀ a : R, ∀ m : M, f a • m = a • m := by
  let : SMul B M := ⟨fun b m ↦ Function.surjInv hf b • m⟩
  have e (a : R) (m : M) : f a • m = a • m := by
    change Function.surjInv hf (f a) • m = _
    obtain ⟨y, hy⟩ := hk (Function.surjInv hf (f a) - a)
      (by rw [map_sub, Function.surjInv_eq hf, sub_self])
    rw [← sub_eq_zero, ← sub_smul, hy, smul_assoc, hn]
  exact ⟨hf.moduleLeft f e, e⟩

private theorem descend_derivation (f : R →+* B) (hf : Function.Surjective f)
    (n : ℕ) (hk : ∀ x, f x = 0 → ∃ y, x = n • y) (hn : ∀ x : M, n • x = 0)
    [Module B M] (ha : ∀ a : R, ∀ m : M, f a • m = a • m)
    (d : R →+ M) (hd : ∀ a b, d (a*b) = a • d b + b • d a) :
    ∃ D : Derivation ℤ B M, ∀ a, D (f a) = d a := by
  let g := fun b ↦ d (Function.surjInv hf b)
  have hg (a : R) : g (f a) = d a := by
    apply sub_eq_zero.mp
    unfold g
    rw [← map_sub]
    obtain ⟨y, hy⟩ := hk (Function.surjInv hf (f a) - a)
      (by rw [map_sub, Function.surjInv_eq hf, sub_self])
    rw [hy, map_nsmul, hn]
  let G : B →+ M := {
    toFun := g
    map_zero' := by rw [← f.map_zero, hg, d.map_zero]
    map_add' := by
      intro a b
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      rw [← map_add, hg, hg, hg, map_add] }
  have hG (a b : B) : G.toIntLinearMap (a*b) = a • G.toIntLinearMap b + b • G.toIntLinearMap a := by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    change g (f x * f y) = f x • g (f y) + f y • g (f x)
    rw [← map_mul, hg, hg, hg, hd, ha, ha]
  exact ⟨Derivation.mk' G.toIntLinearMap hG, hg⟩
end

section
variable {A B : DividedPowerRing.{u}} {M : Type u} [AddCommGroup M] [Module B M]
/-- For an ideal generated by p, the PD rule follows from the ordinary power rule and
the fact that all divided powers of p come from the base. -/
private theorem derivation_dpow (f : A →+* B) (hf : A.dividedPowers.IsDPMorphism B.dividedPowers f)
    (p : ℕ) (hA : A.ideal = Ideal.span ({(p : A)} : Set A))
    (hB : B.ideal = Ideal.span ({(p : B)} : Set B))
    (D : Derivation ℤ B M) (hd : ∀ a, D (f a) = 0)
    (n : ℕ) (hn : 0 < n) (x : B) (hx : x ∈ B.ideal) :
    D (B.dividedPowers.dpow n x) = B.dividedPowers.dpow (n - 1) x • D x := by
  have hp : (p : B) ∈ B.ideal := hB.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have ha : (p : A) ∈ A.ideal := hA.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hz (i : ℕ) : D (B.dividedPowers.dpow i (p : B)) = 0 := by
    rw [← map_natCast f p, hf.dpow_comp _ ha, hd]
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hB.le hx)
  have he : (n : B) * B.dividedPowers.dpow n p = B.dividedPowers.dpow (n-1) p * p := by
    simpa only [Nat.add_sub_cancel' hn, Nat.choose_one_right, B.dividedPowers.dpow_one hp,
      mul_comm (p : B)] using (B.dividedPowers.mul_dpow (m := 1) (n := n-1) hp).symm
  rw [mul_comm (p : B) y, B.dividedPowers.dpow_mul hp, B.dividedPowers.dpow_mul hp,
    D.leibniz, hz, smul_zero, zero_add, D.leibniz, D.map_natCast, smul_zero, zero_add, D.leibniz_pow]
  rw [← Nat.cast_smul_eq_nsmul B n]
  simp only [← mul_smul]
  rw [← mul_assoc, mul_comm _ (n : B), he]
  congr 1
  ac_rfl
end

section
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (P : CrystalPresentation S)
private theorem parameter_ideal (p : ℕ)
    (h : RingHom.ker P.π.toRingHom = Ideal.span ({(p : P.P)} : Set P.P)) (r : ℕ)
    (hs : Function.Surjective (P.parameterMap r)) :
    (P.fiber r).B.ideal = Ideal.span ({(p : (P.fiber r).B)} : Set (P.fiber r).B) := by
  let f := P.parameterMap r
  have hq : (P.fiber r).augmentation.toRingHom.comp f = P.π.toRingHom :=
    (Cris.presentation_augmentation S P.π P.surjective
      ⟨(r+1).factorial, Nat.factorial_pos _⟩ ⟨r+1, Nat.zero_lt_succ _⟩).choose_spec.1
  rw [← hq, ← RingHom.comap_ker, (P.fiber r).ker_eq] at h
  rw [← Ideal.map_comap_of_surjective f hs (P.fiber r).B.ideal, h, Ideal.map_span,
    Set.image_singleton, map_natCast]

private def kaehlerToOmega (r : ℕ) :
    letI : Module P.P (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (P.parameterMap r)
    KaehlerDifferential A P.P →ₗ[P.P] (P.fiber r).Omega :=
  letI : Module P.P (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (P.parameterMap r)
  letI : Module A (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (algebraMap A (P.fiber r).B)
  letI : IsScalarTower A P.P (P.fiber r).Omega :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let D : Derivation A P.P (P.fiber r).Omega :=
    { toFun := fun t ↦ (P.fiber r).d (P.parameterMap r t)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun a t ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [map_mul, (P.fiber r).d.leibniz]
        have h0 : (P.fiber r).d (P.parameterMap r (algebraMap A P.P a)) = 0 :=
          (P.fiber r).d.map_ringHom a
        rw [h0, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        change (P.fiber r).d (P.parameterMap r 1) = 0
        rw [map_one, (P.fiber r).d.toDerivation.map_one_eq_zero]
      leibniz' := fun x y ↦ by
        change (P.fiber r).d (P.parameterMap r (x * y)) = _
        rw [map_mul, (P.fiber r).d.leibniz]
        rfl }
  D.liftKaehlerDifferential

private theorem kaehlerToOmega_D (r : ℕ) (t : P.P) :
    letI : Module P.P (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (P.parameterMap r)
    kaehlerToOmega (P := P) r (KaehlerDifferential.D A P.P t) =
      (P.fiber r).d (P.parameterMap r t) := by
  let _ : Module P.P (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (P.parameterMap r)
  let _ : Module A (P.fiber r).Omega := Module.compHom (P.fiber r).Omega (algebraMap A (P.fiber r).B)
  let _ : IsScalarTower A P.P (P.fiber r).Omega :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Derivation.liftKaehlerDifferential_comp_D _ t

private theorem lift_d (r : ℕ) (p : ℕ)
    (ha : A.ideal = Ideal.span ({(p : A)} : Set A))
    (hp : (P.fiber r).B.ideal = Ideal.span ({(p : (P.fiber r).B)} : Set (P.fiber r).B))
    (hs : Function.Surjective (P.parameterMap r))
    (hk : ∀ x, P.parameterMap r x = 0 → ∃ y, x = (r+1).factorial • y)
    {M : Type u} [AddCommGroup M] [Module P.P M] [Module (P.fiber r).B M]
    (hsm : ∀ a : P.P, ∀ m : M, P.parameterMap r a • m = a • m)
    (hn : ∀ x : M, (r+1).factorial • x = 0)
    (q : KaehlerDifferential A P.P →ₗ[P.P] M) :
    ∃ g : (P.fiber r).Omega →ₗ[(P.fiber r).B] M,
      ∀ a, g ((P.fiber r).d (P.parameterMap r a)) = q (KaehlerDifferential.D A P.P a) := by
  let X := P.fiber r
  let d := q.toAddMonoidHom.comp (KaehlerDifferential.D A P.P).toLinearMap.toAddMonoidHom
  have hd (a b : P.P) : d (a*b) = a • d b + b • d a := by
    simp only [d, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe,
      Derivation.leibniz, map_add, map_smul]
  obtain ⟨D, hD⟩ := descend_derivation _ hs _ hk hn hsm d hd
  have he (a : A) : D (algebraMap A X.B a) = 0 := by
    refine (hD (algebraMap A P.P a)).trans ?_
    change q (KaehlerDifferential.D A P.P (algebraMap A P.P a)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  have hi : A.ideal.map (algebraMap A X.B) ≤ X.B.ideal := by
    rw [ha, Ideal.map_span, Set.image_singleton, map_natCast]
    exact hp.ge
  let D' : DividedPowerDerivation A X.B (algebraMap A X.B) M := {
    toDerivation := D
    map_ringHom' := he
    map_dpow' := derivation_dpow _ (pd_of_compat X.compatible hi) p ha hp D he }
  obtain ⟨g, hg, _⟩ := X.d_universal D'
  exact ⟨g, fun a ↦ (hg _).trans (hD a)⟩

end

section
variable {R B V W : Type u} [CommRing R] [CommRing B] [AddCommGroup V]
    [AddCommGroup W] [Module R V] [Module B W] {φ : R →+* B}

private theorem surj_span {I : Type*} (f : V →ₛₗ[φ] W) (hφ : Function.Surjective φ)
    (x : I → W) (hx : Submodule.span B (Set.range x) = ⊤)
    (h : ∀ i, ∃ y, f y = x i) : Function.Surjective f := by
  intro w
  have hw : w ∈ Submodule.span B (Set.range x) := by rw [hx]; trivial
  induction hw using Submodule.span_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => exact ⟨0, f.map_zero⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u + v, map_add f _ _⟩
  | smul a _ _ hv =>
    obtain ⟨r, rfl⟩ := hφ a
    obtain ⟨v, rfl⟩ := hv
    exact ⟨r • v, map_smulₛₗ f _ _⟩

/-- Detect divisibility in the kernel by factoring the map to the quotient by n. -/
private theorem kernel_span {I : Type*} (f : V →ₛₗ[φ] W) (hφ : Function.Surjective φ)
    (n : ℕ) (hk : ∀ a, φ a = 0 → ∃ b, a = n • b)
    (x : I → V) (hx : Submodule.span R (Set.range x) = ⊤)
    (h : ∀ {M : Type u} [AddCommGroup M] [Module R M] [Module B M],
      (∀ a : R, ∀ m : M, φ a • m = a • m) → (∀ m : M, n • m = 0) →
      ∀ q : V →ₗ[R] M, ∃ g : W →ₗ[B] M, ∀ i, g (f (x i)) = q (x i)) :
    ∀ v, f v = 0 → ∃ w, v = n • w := by
  let N := (n : R) • (⊤ : Submodule R V)
  let Q := V ⧸ N
  have mem (v : V) : (n : R) • v ∈ N := Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hn (y : Q) : n • y = 0 := by
    obtain ⟨v, rfl⟩ := N.mkQ_surjective y
    rw [← Nat.cast_smul_eq_nsmul R, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (mem v)
  obtain ⟨act, ha⟩ := descend_module φ hφ n hk hn
  obtain ⟨g, hg⟩ := h ha hn N.mkQ
  have he (v : V) : g (f v) = N.mkQ v := by
    have hv : v ∈ Submodule.span R (Set.range x) := by rw [hx]; trivial
    induction hv using Submodule.span_induction with
    | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hg i
    | zero => rw [map_zero, map_zero, map_zero]
    | add _ _ _ _ hu hv => rw [map_add, map_add, map_add, hu, hv]
    | smul a _ _ hv => rw [map_smulₛₗ, map_smul, hv, ha, map_smul]
  intro v hv
  have hv' : N.mkQ v = 0 := by rw [← he, hv, map_zero]
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero N).mp hv')
  exact ⟨y, hy.symm.trans (Nat.cast_smul_eq_nsmul R _ _)⟩
end

section
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem span_range_d_eq_top (X : Cris S) :
    Submodule.span X.B (Set.range X.d) = ⊤ := by
  let p := Submodule.span X.B (Set.range X.d)
  have hq : p.mkQ = 0 := (X.d_universal (0 : Crystalline.DividedPowerDerivation A X.B
      (algebraMap A X.B) (X.Omega ⧸ p))).unique
    (fun b ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span ⟨b, rfl⟩))
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  have : p.mkQ ω = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero p).mp this

private theorem omega_quotient (P : CrystalPresentation S) (p : ℕ)
    (ha : A.ideal = Ideal.span ({(p : A)} : Set A))
    (hp : RingHom.ker P.π.toRingHom = Ideal.span ({(p : P.P)} : Set P.P)) (r : ℕ) :
    let φ := P.parameterMap r
    let n := (r+1).factorial
    Function.Surjective φ ∧ (∀ a, φ a = 0 → ∃ b, a = n • b) ∧
    ∃ f : KaehlerDifferential A P.P →ₛₗ[φ] (P.fiber r).Omega,
      (∀ a, f (KaehlerDifferential.D A P.P a) = (P.fiber r).d (φ a)) ∧
      Function.Surjective f ∧ ∀ x, f x = 0 → ∃ y, x = n • y := by
  intro φ n
  have h : RingHom.ker P.π.toRingHom = A.ideal.map (algebraMap A P.P) := by
    rw [ha, Ideal.map_span, Set.image_singleton, map_natCast, hp]
  obtain ⟨hs, hk⟩ := parameter_quotient P h r
  let : Module P.P (P.fiber r).Omega := Module.compHom _ φ
  let f : KaehlerDifferential A P.P →ₛₗ[φ] (P.fiber r).Omega :=
    { toFun := kaehlerToOmega P r
      map_add' := (kaehlerToOmega P r).map_add
      map_smul' := (kaehlerToOmega P r).map_smul }
  have he (a) : f (KaehlerDifferential.D A P.P a) = (P.fiber r).d (φ a) :=
    kaehlerToOmega_D P r a
  refine ⟨hs, hk, f, he, surj_span f hs _ (span_range_d_eq_top _) ?_,
    kernel_span f hs n hk _ (KaehlerDifferential.span_range_derivation A P.P) ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨_, he a⟩
  · intro M _ _ _ hm hn q
    obtain ⟨g, hg⟩ := lift_d P r p ha (parameter_ideal P p hp r hs) hs hk hm hn q
    exact ⟨g, fun a ↦ (congrArg g (he a)).trans (hg a)⟩
end

section
open Function
variable {R B V W : Type u} [CommRing R] [CommRing B] [AddCommGroup V]
    [AddCommGroup W] [Module R V] [Module B W] {φ : R →+* B}

/-- Changing each entry by a multiple of n preserves an alternating form with n-torsion values. -/
private theorem congrAlternating {M : Type u} [AddCommGroup M] [Module R M]
    (f : V →ₛₗ[φ] W) (n : ℕ) (hk : ∀ x, f x = 0 → ∃ y, x = n • y)
    (hn : ∀ x : M, n • x = 0)
    {k : ℕ} (a : V [⋀^Fin k]→ₗ[R] M) (v w : Fin k → V)
    (h : ∀ i, f (v i) = f (w i)) : a v = a w := by
  suffices ∀ s : Finset (Fin k), a (fun i ↦ if i ∈ s then v i else w i) = a w by
    simpa only [Finset.mem_univ, ↓reduceIte] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte]
  | @insert i s hi ih =>
    let z := fun i ↦ if i ∈ s then v i else w i
    have e : (fun j ↦ if j ∈ insert i s then v j else w j) = update z i (v i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp only [Finset.mem_insert, hj, false_or, update_of_ne hj, z]
    have e' : update z i (w i) = z := by
      have : z i = w i := ite_eq_right hi
      rw [← this, update_eq_self]
    obtain ⟨y, hy⟩ := hk (v i - w i) (by rw [map_sub, h, sub_self])
    have hz : a (update z i (v i)) - a (update z i (w i)) = 0 := by
      rw [← a.map_update_sub, hy, ← Nat.cast_smul_eq_nsmul R, a.map_update_smul,
        Nat.cast_smul_eq_nsmul, hn]
    rw [e, sub_eq_zero.mp hz, e']
    exact ih

private theorem descendAlternating {M : Type u} [AddCommGroup M] [Module R M] [Module B M]
    (f : V →ₛₗ[φ] W) (hf : Surjective f) (hφ : Surjective φ)
    (n : ℕ) (hk : ∀ x, f x = 0 → ∃ y, x = n • y)
    (hm : ∀ a : R, ∀ m : M, φ a • m = a • m) (hn : ∀ x : M, n • x = 0)
    {k : ℕ} (a : V [⋀^Fin k]→ₗ[R] M) :
    ∃ b : W [⋀^Fin k]→ₗ[B] M, ∀ v, b (f ∘ v) = a v := by
  let g := surjInv hf
  let b := fun w : Fin k → W ↦ a (g ∘ w)
  have hb (v : Fin k → V) : b (f ∘ v) = a v :=
    congrAlternating f n hk hn a _ _ fun i ↦ surjInv_eq hf (f (v i))
  have hl [DecidableEq (Fin k)] (w : Fin k → W) (i : Fin k) (x : V) :
      b (update w i (f x)) = a (update (g ∘ w) i x) := by
    have h : f ∘ (g ∘ w) = w := funext fun j ↦ surjInv_eq hf (w j)
    rw [← hb, comp_update, h]
  refine ⟨{ toFun := b
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := ?_ }, hb⟩
  · intro _ w i x y
    obtain ⟨v, rfl⟩ := hf x
    obtain ⟨u, rfl⟩ := hf y
    rw [← map_add, hl, hl, hl, a.map_update_add]
  · intro _ w i c y
    obtain ⟨r, rfl⟩ := hφ c
    obtain ⟨v, rfl⟩ := hf y
    rw [RingHom.id_apply, ← map_smulₛₗ f r, hl, hl, a.map_update_smul, hm]
  · intro w i j he hij
    exact a.map_eq_zero_of_eq (g ∘ w) (congrArg g he) hij
end

section
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R] (X : Cris S)

private def wedgeAlt (k : ℕ) : X.Omega [⋀^Fin k]→ₗ[X.B] X.forms k where
  toMultilinearMap := (X.alternatingRelations k).mkQ.compMultilinearMap (PiTensorProduct.tprod X.B)
  map_eq_zero_of_eq' ω i j h hij := (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨ω, ⟨i, j, hij, h⟩, rfl⟩)

private theorem wedge_span (k : ℕ) :
    Submodule.span X.B (Set.range (wedgeAlt X k)) = ⊤ := by
  let K := X.alternatingRelations k
  change Submodule.span X.B (Set.range (K.mkQ ∘ PiTensorProduct.tprod X.B)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, PiTensorProduct.span_tprod_eq_top,
    Submodule.map_top, Submodule.range_mkQ]

private theorem wedge_lift {k : ℕ} {M : Type u} [AddCommGroup M] [Module X.B M]
    (b : X.Omega [⋀^Fin k]→ₗ[X.B] M) :
    ∃ g : X.forms k →ₗ[X.B] M, ∀ v, g (wedgeAlt X k v) = b v := by
  let K := X.alternatingRelations k
  let l := PiTensorProduct.lift b.toMultilinearMap
  have hK : K ≤ LinearMap.ker l := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, ⟨i, j, hij, h⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((PiTensorProduct.lift.tprod ω).trans
      (b.map_eq_zero_of_eq ω h hij))
  exact ⟨K.liftQ l hK, fun v ↦ (K.liftQ_apply l _).trans (PiTensorProduct.lift.tprod v)⟩
end

section
variable {R B V W Z : Type u} [CommRing R] [CommRing B] [AddCommGroup V]
    [AddCommGroup W] [Module R V] [Module B W] [AddCommGroup Z] [Module B Z] {φ : R →+* B}

private theorem wedge_map (f : V →ₛₗ[φ] W) {k : ℕ} (a : W [⋀^Fin k]→ₗ[B] Z) :
    ∃ F : (⋀[R]^k V) →ₛₗ[φ] Z, ∀ v, F (exteriorPower.ιMulti R k v) = a (f ∘ v) := by
  let : Module R Z := Module.compHom Z φ
  let b : V [⋀^Fin k]→ₗ[R] Z := {
    toFun := fun v ↦ a (f ∘ v)
    map_update_add' := fun v i x y ↦ by
      rw [Function.comp_update, Function.comp_update, Function.comp_update,
        map_add, a.map_update_add]
    map_update_smul' := fun v i r x ↦ by
      rw [Function.comp_update, Function.comp_update, map_smulₛₗ, a.map_update_smul]
      rfl
    map_eq_zero_of_eq' := fun v i j h he ↦ a.map_eq_zero_of_eq _ (congrArg f h) he }
  let G := exteriorPower.alternatingMapLinearEquiv b
  exact ⟨{ toFun := G, map_add' := G.map_add, map_smul' := G.map_smul },
    fun v ↦ exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b v⟩

end

/-- Paper: GB Remark 6.3.6, p. 43. On a smooth affine lift of its reduction
modulo p the parameter map induces a quotient of exterior forms. Reduction
modulo the factorial still factors through that quotient. -/
theorem affine_reduction {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (p : ℕ)
    (ha : A.ideal = Ideal.span ({(p : A)} : Set A))
    (hp : RingHom.ker P.π.toRingHom = Ideal.span ({(p : P.P)} : Set P.P)) (r k : ℕ) :
    ∃ f : (⋀[P.P]^k (KaehlerDifferential A P.P)) →+ (P.fiber r).forms k,
      (∀ (m : P.P) (t : Fin k → P.P),
        f (m • exteriorPower.ιMulti P.P k (fun i ↦ KaehlerDifferential.D A P.P (t i))) =
          P.parameterMap r m • (P.fiber r).wedge (fun i ↦ (P.fiber r).d (P.parameterMap r (t i)))) ∧
      Function.Surjective f ∧ (∀ x, f x = 0 → ∃ y, x = (r+1).factorial • y) := by
  obtain ⟨hφ, hker, f, hd, hs, hk⟩ := omega_quotient P p ha hp r
  let X := P.fiber r
  let n := (r+1).factorial
  obtain ⟨F, hF⟩ := wedge_map f (wedgeAlt X k)
  refine ⟨F.toAddMonoidHom, ?_, surj_span F hφ _ (wedge_span X k) ?_,
    kernel_span F hφ n hker _ (exteriorPower.ιMulti_span P.P k (KaehlerDifferential A P.P)) ?_⟩
  · intro m t
    let v := fun i ↦ KaehlerDifferential.D A P.P (t i)
    have h : f ∘ v = fun i ↦ X.d (P.parameterMap r (t i)) := funext fun i ↦ hd _
    change F (m • exteriorPower.ιMulti P.P k v) = _
    rw [map_smulₛₗ, hF, h]
    rfl
  · intro w
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun i ↦ hs (w i)
    exact ⟨_, (hF v).trans (congrArg (wedgeAlt X k) (funext hv))⟩
  · intro M _ _ _ hm hn q
    obtain ⟨b, hb⟩ := descendAlternating f hs hφ n hk hm hn
      (q.compAlternatingMap (exteriorPower.ιMulti P.P k))
    obtain ⟨g, hg⟩ := wedge_lift X b
    exact ⟨g, fun v ↦ (congrArg g (hF v)).trans ((hg _).trans (hb v))⟩

end Masullo.GlobalCris
