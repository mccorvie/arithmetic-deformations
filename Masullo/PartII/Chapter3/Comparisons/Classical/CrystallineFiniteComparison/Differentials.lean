module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Forms
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.AffineObjectCompletedFormsComparison
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerRelations
import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-!
Ordinary forms and crystalline forms on an affine thickening whose ideal
comes from the base. The argument on generators uses the span lemma of
StacksFrontier, Crystalline.DividedPowerRelations, as in SmoothLiftingDifferentials.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline Opposite KaehlerDifferential
open Crystalline.GlobalCrystallineSituation

universe u

section Algebra

variable {R L A B : Type u} [CommRing R] [CommRing L] [CommRing A] [CommRing B]
  [Algebra R L] [Algebra A B]

private theorem relations_vanish {I : Ideal A} {J : Ideal B} {γ : DividedPowers I}
    {δ : DividedPowers J} (h : DividedPowers.IsDPMorphism γ δ (algebraMap A B))
    (hJ : Ideal.map (algebraMap A B) I = J) :
    dividedPowerDifferentialRelations (A := A) δ = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨⟨x,n⟩, rfl⟩
  let d := (D A B).toAddMonoidHom
  have hm : ∀ x y, d (x * y) = x • d y + y • d x := (D A B).leibniz
  have hs : algebraMap A B '' (I : Set A) ⊆ (J : Set B) := by
    rintro _ ⟨a,ha,rfl⟩
    exact hJ ▸ Ideal.mem_map_of_mem (algebraMap A B) ha
  have hx : x.val ∈ Submodule.span B (algebraMap A B '' (I : Set A)) := hJ.symm ▸ x.property
  have hz : ∀ a : A, d (algebraMap A B a) = 0 := (D A B).map_algebraMap
  refine (Submodule.mem_bot _).mp (dpRelation_mem_of_mem_span (hJ := δ) hm ⊥ hs ?_ hx n)
  rintro _ ⟨a,ha,rfl⟩ k
  rw [Submodule.mem_bot, dpRelation_eq, h.dpow_comp a ha, hz, hz, smul_zero, sub_zero]

private theorem changeRings (e : R ≃+* A) (t : L ≃+* B)
    (ht : ∀ x : R, t (algebraMap R L x) = algebraMap A B (e x)) :
    ∃ g : Ω[L⁄R] →ₛₗ[t.toRingHom] Ω[B⁄A], ∀ x, g (D R L x) = D A B (t x) := by
  let := e.toRingHom.toAlgebra
  let := t.toRingHom.toAlgebra
  let := ((algebraMap A B).comp e.toRingHom).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R L B := IsScalarTower.of_algebraMap_eq fun x => (ht x).symm
  let g := KaehlerDifferential.map R A L B
  exact ⟨⟨g.toAddHom, fun a b => (g.map_smul a b).trans (algebraMap_smul B a (g b)).symm⟩,
    map_D R A L B⟩

private theorem inverse_change (t : L ≃+* B) (g : Ω[L⁄R] →ₛₗ[t.toRingHom] Ω[B⁄A])
    (k : Ω[B⁄A] →ₛₗ[t.symm.toRingHom] Ω[L⁄R]) (hg : ∀ x, g (D R L x) = D A B (t x))
    (hk : ∀ x, k (D A B x) = D R L (t.symm x)) :
    Function.LeftInverse k g := by
  intro x
  have h : x ∈ Submodule.span L (Set.range (D R L)) := by
    rw [span_range_derivation]; trivial
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨u,rfl⟩ := hy; rw [hg, hk, t.symm_apply_apply]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul a y _ hy => rw [map_smulₛₗ, map_smulₛₗ, hy]; exact congrArg (· • y) (t.symm_apply_apply a)

private theorem bijective_change (e : R ≃+* A) (t : L ≃+* B)
    (ht : ∀ x : R, t (algebraMap R L x) = algebraMap A B (e x)) :
    ∃ g : Ω[L⁄R] →ₛₗ[t.toRingHom] Ω[B⁄A], Function.Bijective g ∧
      ∀ x, g (D R L x) = D A B (t x) := by
  obtain ⟨g,hg⟩ := changeRings e t ht
  obtain ⟨k,hk⟩ := changeRings e.symm t.symm fun x => by
    apply t.injective
    rw [t.apply_symm_apply, ht, e.apply_symm_apply]
  exact ⟨g, ⟨(inverse_change t g k hg hk).injective,
    Function.RightInverse.surjective (inverse_change t.symm k g hk hg)⟩, hg⟩

end Algebra

private theorem compare_quotient {R L A B P : Type u} [CommRing R] [CommRing L]
    [CommRing A] [CommRing B] [Algebra R L] [Algebra A B] [AddCommGroup P] [Module B P]
    (e : R ≃+* A) (t : L ≃+* B) (ht : ∀ x, t (algebraMap R L x) = algebraMap A B (e x))
    {I : Ideal A} {J : Ideal B} {γ : DividedPowers I} {δ : DividedPowers J}
    (hd : DividedPowers.IsDPMorphism γ δ (algebraMap A B)) (hJ : Ideal.map (algebraMap A B) I = J)
    (k : dividedPowerDifferentials (A := A) δ →ₗ[B] P) (hk : Function.Bijective k) :
    ∃ g : Ω[L⁄R] →ₛₗ[t.toRingHom] P, Function.Bijective g ∧
      ∀ x, g (D R L x) = k (dividedPowerDifferential (A := A) δ (t x)) := by
  let Q := dividedPowerDifferentialRelations (A := A) δ
  have hz : Q = ⊥ := relations_vanish hd hJ
  have hq : Function.Bijective Q.mkQ :=
    ⟨LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ Q).trans hz), Q.mkQ_surjective⟩
  obtain ⟨g,hg,hgd⟩ := bijective_change e t ht
  refine ⟨(k.comp Q.mkQ).comp g, (hk.comp hq).comp hg, fun x => ?_⟩
  rw [LinearMap.comp_apply, hgd]
  rfl

private theorem power_bijective {L B M P : Type u} [CommRing L] [CommRing B] [AddCommGroup M]
    [AddCommGroup P] [Module L M] [Module B P] (t : L ≃+* B)
    (g : M →ₛₗ[t.toRingHom] P) (hg : Function.Bijective g) (n : ℕ) :
    Function.Bijective (ExteriorAlgebra.powMapₛₗ n t.toRingHom g) := by
  have : RingHomInvPair t.toRingHom t.symm.toRingHom := RingHomInvPair.of_ringEquiv t
  have : RingHomInvPair t.symm.toRingHom t.toRingHom := RingHomInvPair.of_ringEquiv_symm t
  let f := LinearEquiv.ofBijective g hg
  let k : P →ₛₗ[t.symm.toRingHom] M := f.symm.toLinearMap
  have h₁ (x : ⋀[L]^n M) : ExteriorAlgebra.powMapₛₗ n t.symm.toRingHom k
      (ExteriorAlgebra.powMapₛₗ n t.toRingHom g x) = x :=
    (ExteriorAlgebra.powMapₛₗ_eq_comp n g k LinearMap.id
      (fun r => (t.symm_apply_apply r).symm) (fun y => (f.symm_apply_apply y).symm) x).symm.trans
      (ExteriorAlgebra.powMapₛₗ_eq_self n _ (fun _ => rfl) (fun _ => rfl) x)
  have h₂ (x : ⋀[B]^n P) : ExteriorAlgebra.powMapₛₗ n t.toRingHom g
      (ExteriorAlgebra.powMapₛₗ n t.symm.toRingHom k x) = x :=
    (ExteriorAlgebra.powMapₛₗ_eq_comp n k g LinearMap.id
      (fun r => (t.apply_symm_apply r).symm) (fun y => (f.apply_symm_apply y).symm) x).symm.trans
      (ExteriorAlgebra.powMapₛₗ_eq_self n _ (fun _ => rfl) (fun _ => rfl) x)
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

variable {S : GlobalCrystallineSituation.{u}} (C : Thickening S)
  {R : Type u} [CommRing R] (e : R ≃+* Γ(S.S.scheme, ⊤))

section Compare

variable [IsAffine S.S.scheme] [IsAffine C.thickening.target.scheme]
variable {L : Type u} [CommRing L] [Algebra R L] (t : L ≃+* (crysFormRing S C))

private theorem compare_one
  (ht : ∀ x : R, t (algebraMap R L x) = crysBase S C (e x))
  (hJ : Ideal.map (crysBaseAppLE S C).hom (S.S.ideal.obj (op ⊤)) =
    C.thickening.target.ideal.obj (op ⊤)) :
    ∃ g : Ω[L⁄R] →ₛₗ[t.toRingHom] ((crysDifferentials S).obj (op C)), Function.Bijective g ∧
      ∀ x, g (D R L x) = crysD S C (t x) := by
  let : Algebra (Γ(S.S.scheme, ⊤) : Type u) (crysFormRing S C) := crysTopAlgebra S C
  have hd : DividedPowers.IsDPMorphism (S.S.dividedPowers.dividedPowers (op ⊤))
      (crysDividedPowers S C) (algebraMap (Γ(S.S.scheme, ⊤) : Type u) (crysFormRing S C)) := by
    change DividedPowers.IsDPMorphism _ _ (C.toBase.hom.appLE ⊤ ⊤ le_rfl).hom
    have hh : C.toBase.hom.appLE ⊤ ⊤ le_rfl = C.toBase.hom.appTop := Scheme.Hom.appLE_eq_app _
    rw [hh]
    exact C.toBase.compatible ⊤
  obtain ⟨g,hg,hgd⟩ := compare_quotient (A := (Γ(S.S.scheme, ⊤) : Type u))
    (B := crysFormRing S C) (P := ((crysDifferentials S).obj (op C))) e t ht hd hJ
    (affineFormsOneInv C) (affineFormsOneInv_bijective C)
  exact ⟨g, hg, fun x => (hgd x).trans (affineFormsOneInv_d C (t x))⟩

private theorem compare_wedges
  (ht : ∀ x : R, t (algebraMap R L x) = crysBase S C (e x))
  (hJ : Ideal.map (crysBaseAppLE S C).hom (S.S.ideal.obj (op ⊤)) =
    C.thickening.target.ideal.obj (op ⊤)) (n : ℕ) :
    ∃ g : (⋀[L]^n Ω[L⁄R]) →ₛₗ[t.toRingHom]
        (⋀[crysFormRing S C]^n ((crysDifferentials S).obj (op C))), Function.Bijective g ∧
      ∀ x : Fin n → L, g (exteriorPower.ιMulti L n fun j => D R L (x j)) =
        exteriorPower.ιMulti (crysFormRing S C) n fun j => crysD S C (t (x j)) := by
  obtain ⟨g,hg,hgd⟩ := compare_one C e t ht hJ
  refine ⟨_, power_bijective t g hg n, fun x => ?_⟩
  rw [ExteriorAlgebra.powMapₛₗ_ιMulti]
  simp only [hgd]

end Compare


/-- The module of crystalline forms evaluated at an object, with scalars
restricted along the specified identification of the base. -/
@[expose] public def pdTerm (n : ℕ) : ModuleCat.{u} R :=
  letI := Module.compHom (↥(⋀[crysFormRing S C]^n ((crysDifferentials S).obj (op C))))
    (show R →+* (crysFormRing S C) from (crysBaseAppLE S C).hom.comp e.toRingHom)
  ModuleCat.of R ↥(⋀[crysFormRing S C]^n ((crysDifferentials S).obj (op C)))

/-- The PD differential with its base-linear action. -/
@[expose] public def pdDifferential (n : ℕ) : pdTerm C e n ⟶ pdTerm C e (n+1) :=
  ModuleCat.ofHom (R := R) (X := pdTerm C e n) (Y := pdTerm C e (n+1))
    { toFun := (crysDeRhamComplex S).differential n C
      map_add' := map_add _
      map_smul' := fun x y => (crysDeRhamComplex S).differential_base_smul n C (e x) y }

/-- Exterior forms on an object of the crystalline site, with the PD
differential and with explicit coefficients in the original base ring. -/
@[expose] public def pdForms : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (pdTerm C e) (pdDifferential C e) fun n =>
    ModuleCat.hom_ext (LinearMap.ext ((crysDeRhamComplex S).differential_squared n C))

private theorem pdForms_d (n : ℕ) : (pdForms C e).d n (n+1) = pdDifferential C e n := by
  exact CochainComplex.of_d (pdTerm C e) (pdDifferential C e) n

/-- Pullback of PD forms. -/
@[expose] public def pdFormsMap {C' : Thickening S} (k : C' ⟶ C) :
    pdForms C e ⟶ pdForms C' e where
  f n := ModuleCat.ofHom (R := R) (X := pdTerm C e n) (Y := pdTerm C' e n)
    { toFun := crysFormMap S k
      map_add' := map_add _
      map_smul' := fun x y =>
        (crysFormMap_smul S k (crysBase S C (e x)) y).trans
          (congrArg (· • crysFormMap S k y) (crysRingMap_crysBase S k (e x))) }
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [pdForms_d, pdForms_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((crysDeRhamComplex S).differential_naturality i k x).symm)

/-- The comparison from ordinary forms to crystalline forms is a
base-linear isomorphism of complexes. It sends each ordered wedge of
exact differentials to the matching crystalline generator. -/
public theorem formsComparison [IsAffine S.S.scheme] [IsAffine C.thickening.target.scheme]
    {L : Type u} [CommRing L] [Algebra R L] (t : L ≃+* (crysFormRing S C))
    (ht : ∀ x : R, t (algebraMap R L x) = crysBase S C (e x))
    (hJ : Ideal.map (crysBaseAppLE S C).hom (S.S.ideal.obj (op ⊤)) =
      C.thickening.target.ideal.obj (op ⊤)) :
    ∃ g : deRhamComplex R L ≅ pdForms C e, ∀ n (x : Fin (n+1) → L),
      g.hom.f n (wedge R x) = (crysGen S C n (t ∘ x) : pdTerm C e n) := by
  choose g bg hg using compare_wedges C e t ht hJ
  let j (n : ℕ) : (deRhamComplex R L).X n →ₗ[R] pdTerm C e n :=
    { toFun := g n
      map_add' := map_add _
      map_smul' := fun a b => by
        let z : ↥(⋀[L]^n Ω[L⁄R]) := b
        change g n (a • z) = crysBase S C (e a) • g n z
        rw [← algebraMap_smul L, map_smulₛₗ]
        exact congrArg (· • g n b) (ht a) }
  have hj (n : ℕ) (x : Fin (n+1) → L) :
      j n (wedge R x) = (crysGen S C n (t ∘ x) : pdTerm C e n) := by
    exact ((g n).map_smulₛₗ _ _).trans (congrArg (t (x 0) • ·) (hg n (fun i => x i.succ)))
  let w : ∀ n, (deRhamComplex R L).X n ≅ (pdForms C e).X n :=
    fun n => (LinearEquiv.ofBijective (j n) (bg n)).toModuleIso
  refine ⟨HomologicalComplex.Hom.isoOfComponents w ?_, hj⟩
  rintro i j' (rfl : i + 1 = j')
  rw [pdForms_d]
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on (span_range_smul_ιMulti_eq_top (R := R) (D R L)
    (span_range_derivation R L) i) ?_
  rintro _ ⟨x,rfl⟩
  change (pdDifferential C e i).hom (j i (wedge R x)) =
    j (i+1) (((deRhamComplex R L).d i (i+1)).hom (wedge R x))
  rw [hj, wedge, deRhamComplex_d_smul_ιMulti_D]
  exact ((crysDeRhamComplex S).differential_generator i C (t ∘ x)).trans (hg (i+1) x).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
