module

public import Masullo.PartII.Chapter1.Adams.Fractions
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.DeltaRing.Quotient
import Masullo.PartII.Chapter1.Adams.Divisions_Imports

/-! Complete, Part II, Chapter 1.

ADIV v1, §2.1. Ordinary presentations of the divisions and the primewise envelope. -/

public section
noncomputable section
namespace Masullo.ADIV

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v w t
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
variable {P : Type v} [CommRing P] [Algebra A P] {L : LambdaAlgebra G P}
variable {R : Type w} [CommRing R] [Algebra A R] (U : AdamsPresentation L R)
local instance instFactPrimeSec2b (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace AdamsPresentation

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The ideal K of all equations. -/
@[expose] def K : Ideal P := RingHom.ker U.ε.toRingHom

local notation "Vars" => Fin U.equations.length × ℕ
local notation "Free" => MvPolynomial Vars P
local notation "F" => N.fractions L U.K
local notation "E" => N.envelope L U.K

section

private theorem primeDenom_mem (p : Nat.Primes) :
    algebraMap A P (N.d p) ∈ N.primeDenoms P p :=
  (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p)
    (Submonoid.subset_closure ⟨0, rfl⟩)

private theorem localized_prime_isUnit (p : Nat.Primes) :
    IsUnit (p.val : Localization (N.primeDenoms P p)) := by
  simpa only [map_natCast] using IsLocalization.map_units (Localization (N.primeDenoms P p))
    (⟨(p.val : P), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p)
      (Submonoid.mem_powers _)⟩ : N.primeDenoms P p)

private theorem localizedDelta_algebraMap (p : Nat.Primes) (x : P) :
    (N.localizedDelta L p).delta (algebraMap P (Localization (N.primeDenoms P p)) x) =
      algebraMap P (Localization (N.primeDenoms P p)) (canonicalDelta L.lambda p x) := by
  have h := (N.existsUnique_localizedDelta L p).exists.choose_spec x
  apply (localized_prime_isUnit N p).mul_left_cancel
  symm
  simpa only [adams_eq_pow_add_delta L.lambda L.special p x, map_add, map_mul, map_pow,
    map_natCast, add_right_inj] using h

private theorem mul_fraction (p : Nat.Primes) (x : P) :
    algebraMap P (Localization (N.primeDenoms P p)) (algebraMap A P (N.d p)) *
      N.fraction L p x =
    algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val x) := by
  rw [Normalization.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' (Localization (N.primeDenoms P p)) _ _

private theorem adjoin_deltaStable (p : Nat.Primes) {s : Set (Localization (N.primeDenoms P p))}
    (hs : ∀ z ∈ s, (N.localizedDelta L p).delta z ∈ Algebra.adjoin P s)
    {z : Localization (N.primeDenoms P p)} (hz : z ∈ Algebra.adjoin P s) :
    (N.localizedDelta L p).delta z ∈ Algebra.adjoin P s := by
  let B := Algebra.adjoin P s
  let : DeltaRing p.val (Localization (N.primeDenoms P p)) := N.localizedDelta L p
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap x => rw [localizedDelta_algebraMap]; exact B.algebraMap_mem _
  | add x y hx hy hdx hdy =>
    have hc : DeltaRing.addCorrection p.val x y ∈ B := by
      have he : (B.val (DeltaRing.addCorrection p.val ⟨x, hx⟩ ⟨y, hy⟩)) =
          DeltaRing.addCorrection p.val x y :=
        DeltaRing.map_addCorrection B.val ⟨x, hx⟩ ⟨y, hy⟩
      exact he ▸ Subtype.property _
    rw [DeltaRing.delta_add]
    exact B.add_mem (B.add_mem hdx hdy) hc
  | mul x y hx hy hdx hdy =>
    rw [DeltaRing.delta_mul]
    exact B.add_mem (B.add_mem (B.mul_mem (B.pow_mem hx _) hdy)
      (B.mul_mem (B.pow_mem hy _) hdx))
      (B.mul_mem (B.mul_mem (B.natCast_mem _) hdx) hdy)

private theorem fraction_ideal (p : Nat.Primes)
    (B : Subalgebra P (Localization (N.primeDenoms P p))) :
    ∃ J : Ideal P, (∀ x, x ∈ J ↔ N.fraction L p x ∈ B) ∧ G.I.map (algebraMap A P) ≤ J := by
  let T := Localization (N.primeDenoms P p)
  let f := L.special.adamsRingHom p.property.ne_zero
  let q := algebraMap P T
  let d := algebraMap A P (N.d p)
  have hu : IsUnit (q d) := IsLocalization.map_units T (⟨d, primeDenom_mem N p⟩ : N.primeDenoms P p)
  have hfrac (x : P) : q d * N.fraction L p x = q (f x) := by
    rw [L.special.coe_adamsRingHom]
    exact mul_fraction N p x
  let J : Ideal P :=
    { carrier := {x | N.fraction L p x ∈ B}
      zero_mem' := by
        have h : N.fraction L p 0 = 0 := hu.mul_left_cancel (by rw [hfrac, map_zero, map_zero, mul_zero])
        exact show N.fraction L p 0 ∈ B from h.symm ▸ B.zero_mem
      add_mem' := by
        intro x y hx hy
        have h : N.fraction L p (x + y) = N.fraction L p x + N.fraction L p y :=
          hu.mul_left_cancel (by rw [mul_add, hfrac, hfrac, hfrac, map_add, map_add])
        exact show N.fraction L p (x + y) ∈ B from h.symm ▸ B.add_mem hx hy
      smul_mem' := by
        intro a x hx
        have h : N.fraction L p (a * x) = q (f a) * N.fraction L p x :=
          hu.mul_left_cancel (by rw [hfrac, map_mul, map_mul, mul_left_comm, hfrac])
        exact show N.fraction L p (a * x) ∈ B from
          h.symm ▸ B.mul_mem (B.algebraMap_mem _) hx }
  refine ⟨J, fun _ => Iff.rfl, Ideal.map_le_iff_le_comap.mpr ?_⟩
  intro x hx
  have hd : G.phi p x ∈ Ideal.span {N.d p} := by
    rw [N.generates]
    exact G.map_I_le p (Ideal.mem_map_of_mem (G.phi p) hx)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hd
  have hmap : f (algebraMap A P x) = algebraMap A P (G.phi p x) := by
    rw [L.special.coe_adamsRingHom, GlobalPrism.phi, G.special.coe_adamsRingHom]
    simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly, L.map_lambda]
    exact (MvPolynomial.comp_aeval_apply (fun i : ℕ => G.lambda.lambda (i + 1) x)
      (IsScalarTower.toAlgHom ℤ A P) _).symm
  have h : N.fraction L p (algebraMap A P x) = q (algebraMap A P y) :=
    hu.mul_left_cancel (by rw [hfrac, hmap, hy, map_mul, map_mul])
  exact show N.fraction L p (algebraMap A P x) ∈ B from h.symm ▸ B.algebraMap_mem _

end

/-- Paper: ADIV Definition 2.1.3, p. 8. The primewise algebra can also be generated
by the fractions of the chosen equations and all their iterated p-derivatives. -/
theorem primeFractions_equations (p : Nat.Primes) :
    N.primeFractions L U.K p = Algebra.adjoin P
      {z | ∃ x ∈ U.equations, ∃ j : ℕ,
        ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} := by
  let T := Localization (N.primeDenoms P p)
  let δ := (N.localizedDelta L p).delta
  let s : Set T := {z | ∃ x ∈ U.equations, ∃ j : ℕ, δ^[j] (N.fraction L p x) = z}
  let B := Algebra.adjoin P s
  have hs : ∀ z ∈ s, δ z ∈ B := by
    rintro z ⟨x, hx, j, rfl⟩
    exact Algebra.subset_adjoin ⟨x, hx, j + 1, Function.iterate_succ_apply' δ j _⟩
  rw [Normalization.primeFractions]
  apply le_antisymm
  · apply sInf_le
    refine ⟨?_, fun _ hz => adjoin_deltaStable N p hs hz⟩
    obtain ⟨J, hJ, hI⟩ := fraction_ideal N p B
    have hK : U.K ≤ J := by
      rw [K, U.kernel]
      exact sup_le hI (Ideal.span_le.mpr fun x hx =>
        (hJ x).mpr (Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩))
    exact fun x hx => (hJ x).mp (hK hx)
  · apply le_sInf
    rintro C ⟨hC, hδ⟩
    apply Algebra.adjoin_le
    rintro z ⟨x, hx, j, rfl⟩
    show δ^[j] (N.fraction L p x) ∈ C
    induction j with
    | zero =>
      exact hC x (by
        rw [K, U.kernel]
        exact (le_sup_right : Ideal.span {x | x ∈ U.equations} ≤ _) (Ideal.subset_span hx))
    | succ j ih => simpa only [Function.iterate_succ_apply'] using hδ _ ih

section

private theorem fraction_regular {h : A} (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap P F (algebraMap A P h)) := by
  let T := Localization (N.allDenoms P)
  have : Module.Flat A P := U.flat
  have : Module.Flat P T := IsLocalization.flat T (N.allDenoms P)
  have hp : IsSMulRegular P (algebraMap A P h) := hh.isSMulRegular.of_flat
  have ht : IsLeftRegular (algebraMap P T (algebraMap A P h)) := hp.of_flat
  intro x y hxy
  exact Subtype.ext (ht (congrArg Subtype.val hxy))

end

section

open CategoryTheory.Pretriangulated
variable {B : Type u} [CommRing B]

/-- The degree-zero complex of a classically complete module is derived complete. -/
private theorem single_complete {I : Ideal B} (M : ModuleCat.{u} B)
    [IsAdicComplete I M] : _root_.IsDerivedComplete I ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M) := by
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat.{u} B) (I := ℕ)
  have : PreservesLimitsOfShape (Discrete ℕ) (CochainComplex.singleFunctor (ModuleCat.{u} B) 0) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 0))
  have : PreservesLimitsOfShape (Discrete ℕ)
      (CochainComplex.singleFunctor (ModuleCat.{u} B) 0 ⋙ DerivedCategory.Q) :=
    comp_preservesLimitsOfShape _ _
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0) :=
    preservesLimitsOfShape_of_natIso (DerivedCategory.singleFunctorIsoCompQ _ 0).symm
  intro h hh
  apply isDerivedCompleteAt_map (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0) M h
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let t := ModuleCat.ofHom (telescope M h)
  have ht : e.inv ≫ oneSubSmulShift M h = t ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    ext x
    exact (telescope_apply h x n).symm
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff e.inv, ht, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  exact (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := M)).bijective hh

/-- A derived-complete object receives only the zero map from an object on which the
completing element acts invertibly. -/
private theorem hom_zero_of_invertible_scalar {X Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h)
    (hi : IsIso (h • 𝟙 X)) (f : X ⟶ Y) : f = 0 := by
  let ψ (n : ℕ) : X ⟶ Y := (inv (h • 𝟙 X) ≫ ·)^[n] f
  have hp (n : ℕ) : (h • 𝟙 X) ≫ ψ (n + 1) = ψ n := by
    dsimp only [ψ]
    rw [Function.iterate_succ_apply', ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hz : Pi.lift ψ ≫ oneSubSmulShift Y h = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul, Pi.lift_comp_π,
      Pi.lift_comp_π, zero_comp, ← hp n, Linear.smul_comp, Category.id_comp, sub_self]
  have : IsIso (oneSubSmulShift Y h) := hc
  have hψ : Pi.lift ψ = 0 := by rw [← cancel_mono (oneSubSmulShift Y h), hz, zero_comp]
  simpa only [Pi.lift_comp_π, zero_comp, ψ, Function.iterate_zero_apply] using
    congrArg (· ≫ Pi.π (fun _ : ℕ => Y) 0) hψ

private theorem precomp_triangle {T : Triangle (DerivedCategory (ModuleCat.{u} B))} (hd : T ∈ distTriang (DerivedCategory (ModuleCat.{u} B)))
    {Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h) (hi : IsIso (h • 𝟙 T.obj₃)) :
    Function.Bijective (fun f : T.obj₂ ⟶ Y => T.mor₁ ≫ f) := by
  constructor
  · intro f g he
    apply sub_eq_zero.mp
    obtain ⟨k, hk⟩ := T.yoneda_exact₂ hd (f - g)
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr he)
    rw [hk, hom_zero_of_invertible_scalar hc hi k, comp_zero]
  · intro f
    have hshift : IsIso (h • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨k, hk⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hd) f
      (hom_zero_of_invertible_scalar hc hshift _)
    exact ⟨k, hk.symm⟩

private theorem precomp_single_of_ker_coker {M N : Type u} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (f : M →ₗ[B] N) {h : B}
    (hk : Function.Bijective (fun x : LinearMap.ker f => h • x))
    (hq : Function.Bijective (fun x : N ⧸ LinearMap.range f => h • x))
    (Y : DerivedCategory (ModuleCat.{u} B)) (hc : IsDerivedCompleteAt Y h) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} B) 0
    Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y => S.map (ModuleCat.ofHom f) ≫ g) := by
  let u := f.rangeRestrict
  let v := f.range.subtype
  have hker : LinearMap.ker u = LinearMap.ker f := LinearMap.ker_rangeRestrict f
  let s := ModuleCat.shortComplexOfCompEqZero u.ker.subtype u u.comp_ker_subtype
  have hs : s.ShortExact := ModuleCat.shortComplex_shortExact s u.exact_subtype_ker_map
    u.ker.subtype_injective f.surjective_rangeRestrict
  let t := ModuleCat.shortComplexOfCompEqZero v f.range.mkQ (LinearMap.exact_subtype_mkQ f.range).linearMap_comp_eq_zero
  have ht : t.ShortExact := ModuleCat.shortComplex_shortExact t (LinearMap.exact_subtype_mkQ _)
    f.range.subtype_injective f.range.mkQ_surjective
  have hiso (M' : ModuleCat.{u} B) (hb : Function.Bijective (fun x : M' => h • x)) :
      IsIso (h • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M')) := by
    have : IsIso (h • 𝟙 M') := (ConcreteCategory.isIso_iff_bijective _).mpr hb
    rw [← (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).map_id, ← Functor.map_smul]
    infer_instance
  have hk' : Function.Bijective (fun x : u.ker => h • x) := hker.symm ▸ hk
  have h₁ := hiso s.X₁ hk'
  have h₁' : IsIso (h • 𝟙 (((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj s.X₁)⟦(1 : ℤ)⟧)) := by
    rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (1 : ℤ)).map_id, ← Functor.map_smul]
    infer_instance
  have h₂ := precomp_triangle (rot_of_distTriang _ hs.singleTriangle_distinguished) hc h₁'
  have h₃ := precomp_triangle ht.singleTriangle_distinguished hc (hiso t.X₃ hq)
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} B) 0
  have hh : Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y =>
      S.map (ModuleCat.ofHom u) ≫ S.map (ModuleCat.ofHom v) ≫ g) := h₂.comp h₃
  change Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y => S.map (ModuleCat.ofHom (v.comp u)) ≫ g)
  have he : S.map (ModuleCat.ofHom (v.comp u)) = S.map (ModuleCat.ofHom u) ≫
      S.map (ModuleCat.ofHom v) := S.map_comp (ModuleCat.ofHom u) (ModuleCat.ofHom v)
  simpa only [he, Category.assoc] using hh

private theorem reflection_iso_of_precomp {I : Ideal B} (hI : I.FG) {X Z : DerivedCategory (ModuleCat.{u} B)} (i : X ⟶ Z)
    (hz : _root_.IsDerivedComplete I Z)
    (hi : ∀ Y : DerivedCategory (ModuleCat.{u} B), _root_.IsDerivedComplete I Y → Function.Bijective (fun g : Z ⟶ Y => i ≫ g)) :
    ∃ e : (completionFunctor I hI).obj X ≅ Z, (completionUnit I hI).app X ≫ e.hom = i := by
  have H := DerivedCompletion.derivedCompletion_isReflection B (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let C := (completionFunctor I hI).obj X
  let η := (completionUnit I hI).app X
  have hη (Y : DerivedCategory (ModuleCat.{u} B)) (hY : _root_.IsDerivedComplete I Y) :
      Function.Bijective (fun g : C ⟶ Y => η ≫ g) := H.2 X Y hY
  have hC : _root_.IsDerivedComplete I C := H.1 X
  obtain ⟨f, hf : η ≫ _ = i⟩ := (hη Z hz).surjective i
  obtain ⟨g, hg : i ≫ _ = η⟩ := (hi C hC).surjective η
  refine ⟨⟨f, g, (hη C hC).injective ?_, (hi Z hz).injective ?_⟩, hf⟩
  · change η ≫ f ≫ g = η ≫ 𝟙 C
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · change i ≫ g ≫ f = i ≫ 𝟙 Z
    rw [← Category.assoc, hg, hf, Category.comp_id]

/-- A regular generator acts bijectively on the kernel and cokernel of ordinary completion. -/
private theorem principal_kernel_cokernel (h : B) (hr : IsLeftRegular h) :
    let i := AdicCompletion.of (Ideal.span {h}) B
    Function.Bijective (fun x : LinearMap.ker i => h • x) ∧
      Function.Bijective (fun x : AdicCompletion (Ideal.span {h}) B ⧸ LinearMap.range i => h • x) := by
  let I := Ideal.span {h}
  let C := AdicCompletion I B
  let i := AdicCompletion.of I B
  have hfg : I.FG := Submodule.fg_span_singleton h
  have hc : IsSMulRegular C h := hr.isSMulRegular.adicCompletion
  have hk (x : B) : x ∈ i.ker ↔ ∀ n : ℕ, h ^ n ∣ x := AdicCompletion.of_span_singleton_eq_zero_iff
  refine ⟨⟨fun x y hxy => Subtype.ext (hr (congrArg Subtype.val hxy)), ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ : h ∣ x.val := by simpa only [pow_one] using (hk _).mp x.property 1
    have hy' : y ∈ i.ker := (hk _).mpr (fun n => by
      obtain ⟨z, hz⟩ := (hk _).mp x.property (n + 1)
      exact ⟨z, hr (by change h * y = h * (h ^ n * z); rw [← hy, hz, pow_succ', mul_assoc])⟩)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy.symm⟩
  constructor
  · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap B (C ⧸ i.range) h)).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show Submodule.Quotient.mk (h • x) = (0 : C ⧸ i.range) from hz)
    have hm := AdicCompletion.comap_of_smul_top_le hfg B
    have ha' : a ∈ I • (⊤ : Submodule B B) := hm (show i a ∈ I • (⊤ : Submodule B C) from
      ha ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self h) Submodule.mem_top)
    rw [Submodule.ideal_span_singleton_smul] at ha'
    obtain ⟨b, -, hb⟩ := ha'
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hc ((i.map_smul h b).symm.trans ((congrArg i hb).trans ha))⟩
  · intro z
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    have hx : x ∈ i.range ⊔ I • (⊤ : Submodule B C) := by
      rw [AdicCompletion.range_of_sup_smul_top_eq_top hfg B]; exact Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.ideal_span_singleton_smul] at hy
    obtain ⟨b, -, rfl⟩ := hy
    have ha : i.range.mkQ (i a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    exact ⟨i.range.mkQ b, by rw [map_add, ha, zero_add]; exact (i.range.mkQ.map_smul h b).symm⟩

private theorem discrete_completion (I : Ideal B) (hI : I.FG)
    (hpr : I = ⊥ ∨ ∃ h : B, IsLeftRegular h ∧ I = Ideal.span {h}) :
    let M := (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)
    ∃ e : (completionFunctor I hI).obj M ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B (AdicCompletion I B)),
      (completionUnit I hI).app M ≫ e.hom =
        (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).map (ModuleCat.ofHom (AdicCompletion.of I B)) := by
  have : IsAdicComplete I (AdicCompletion I B) := AdicCompletion.isAdicComplete hI
  apply reflection_iso_of_precomp hI _ (single_complete _)
  intro Y hY
  rcases hpr with rfl | ⟨h, hr, rfl⟩
  · have hi : IsIso (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal B) B)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (AdicCompletion.ofLinearEquiv ⊥ B).bijective
    let w := (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).map
      (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal B) B))
    exact ⟨fun _ _ he => (cancel_epi w).mp he, fun f => ⟨inv w ≫ f, by simp [w]⟩⟩
  · obtain ⟨hk, hq⟩ := principal_kernel_cokernel h hr
    exact precomp_single_of_ker_coker _ hk hq Y (hY h (Ideal.mem_span_singleton_self h))

end

/-- Paper: ADIV Definition 2.1.3, p. 8. The classical limit defining E represents
the derived I-completion of F, including its unit map. -/
theorem derivedCompletion_fractions :
    let J := N.fractionIdeal L U.K
    let hJ : J.FG := Ideal.FG.map (Ideal.FG.map G.locallyPrincipal.fg (algebraMap A P))
      (algebraMap P F)
    let S := DerivedCategory.singleFunctor (ModuleCat.{v} F) 0
    let M := S.obj (ModuleCat.of F F)
    let C := AdicCompletion J F
    ∃ e : (completionFunctor J hJ).obj M ≅ S.obj (ModuleCat.of F C),
      (completionUnit J hJ).app M ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of J F)) :=
  by
    apply discrete_completion
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · left
      simp only [Normalization.fractionIdeal, hI, Ideal.map_bot]
    · exact Or.inr ⟨_, fraction_regular N U hh, by
        simp only [Normalization.fractionIdeal, hI, Ideal.map_span, Set.image_singleton]⟩

section

open MvPolynomial

private theorem polynomial_closure {B : Type*} [CommRing B] (σ : Type*) :
    Subring.closure (Set.range (C : B → MvPolynomial σ B) ∪ Set.range X) = ⊤ := by
  have hmem (z : MvPolynomial σ B) :
      z ∈ Subring.closure (Set.range (C : B → MvPolynomial σ B) ∪ Set.range X) := by
    induction z using MvPolynomial.induction_on with
    | C x => exact Subring.subset_closure (Or.inl ⟨x, rfl⟩)
    | add _ _ hx hy => exact add_mem hx hy
    | mul_X _ i hx => exact mul_mem hx (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  exact top_unique fun z _ => hmem z

private theorem regular_polynomial_delta {q : ℕ} [Fact q.Prime]
    {B : Type*} [CommRing B] [DeltaRing q B] (hB : IsLeftRegular (q : B)) (σ : Type*) :
    ∃ d : DeltaRing q (MvPolynomial (σ × ℕ) B),
      (∀ x : B, d.delta (C x) = C (DeltaRing.delta q x)) ∧
      ∀ i : σ × ℕ, d.delta (X i) = X (i.1, i.2 + 1) := by
  let M := MvPolynomial (σ × ℕ) B
  let φ : M →+* M := eval₂Hom (C.comp (DeltaRing.frobenius q B)) fun i =>
    X i ^ q + (q : M) * X (i.1, i.2 + 1)
  have hC (x : B) : φ (C x) = C x ^ q + (q : M) * C (DeltaRing.delta q x) := by
    rw [eval₂Hom_C, RingHom.comp_apply, DeltaRing.frobenius_apply, map_add, map_pow,
      map_mul, map_natCast]
  have hX (i : σ × ℕ) : φ (X i) = X i ^ q + (q : M) * X (i.1, i.2 + 1) :=
    eval₂Hom_X' _ _ _
  have hφ : DeltaRing.IsFrobeniusLift q φ :=
    DeltaRing.isFrobeniusLift_of_closure_eq_top (polynomial_closure (B := B) (σ × ℕ)) φ (by
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
      · rw [hC, add_sub_cancel_left]
        exact dvd_mul_right _ _
      · rw [hX, add_sub_cancel_left]
        exact dvd_mul_right _ _)
  have hreg : IsRegular (q : M) := by
    apply (Commute.isRegular_iff (Commute.all (q : M))).mpr
    intro x y hxy
    apply MvPolynomial.ext
    intro i
    apply hB
    have hxy' : (C (q : B) * x : M) = C (q : B) * y := by
      simpa only [C_eq_natCast] using hxy
    exact (coeff_C_mul i (q : B) x).symm.trans
      ((congrArg (fun z : M => z.coeff i) hxy').trans (coeff_C_mul i (q : B) y))
  let δ := DeltaRing.ofFrobeniusLift hreg φ hφ
  have hδ (z y : M) (hy : φ z = z ^ q + (q : M) * y) : δ.delta z = y :=
    hreg.left ((DeltaRing.natCast_mul_delta_ofFrobeniusLift hreg φ hφ z).trans
      (by rw [hy, add_sub_cancel_left]))
  exact ⟨δ, fun x => hδ _ _ (hC x), fun i => hδ _ _ (hX i)⟩

private theorem polynomial_map_ker {B D : Type*} [CommRing B] [CommRing D]
    (σ : Type*) (f : B →+* D) :
    RingHom.ker (MvPolynomial.map (σ := σ) f) =
      Ideal.span (C '' (RingHom.ker f : Set B)) := by
  apply le_antisymm
  · intro z hz
    rw [z.as_sum]
    apply Ideal.sum_mem
    intro i _
    rw [monomial_eq]
    apply Ideal.mul_mem_right
    apply Ideal.subset_span
    refine ⟨z.coeff i, RingHom.mem_ker.mpr ?_, rfl⟩
    simpa only [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
      congrArg (fun z : MvPolynomial σ D => z.coeff i) (RingHom.mem_ker.mp hz)
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_C, RingHom.mem_ker.mp hx, map_zero]

@[instance_reducible] private def pullbackDelta {q : ℕ} {B D : Type*} [CommRing B] [CommRing D] [DeltaRing q D]
    (e : B ≃+* D) : DeltaRing q B where
  delta x := e.symm (DeltaRing.delta q (e x))
  delta_zero := by rw [map_zero, DeltaRing.delta_zero, map_zero]
  delta_one := by rw [map_one, DeltaRing.delta_one, map_zero]
  delta_add x y := by
    apply e.injective
    simp only [map_add, RingEquiv.apply_symm_apply, DeltaRing.delta_add, DeltaRing.map_addCorrection]
  delta_mul x y := by
    apply e.injective
    simp only [map_mul, map_add, map_pow, map_natCast, RingEquiv.apply_symm_apply,
      DeltaRing.delta_mul]

private theorem polynomial_delta {q : ℕ} [Fact q.Prime] {B : Type*} [CommRing B] [DeltaRing q B]
    (σ : Type*) :
    ∃ d : DeltaRing q (MvPolynomial (σ × ℕ) B),
      (∀ x : B, d.delta (C x) = C (DeltaRing.delta q x)) ∧
      ∀ i : σ × ℕ, d.delta (X i) = X (i.1, i.2 + 1) := by
  -- The free cover allows cancellation before passing to coefficients with torsion.
  let T := FreeDeltaRing q B
  let f := FreeDeltaRing.lift q B B id
  have hf : Function.Surjective f.val := fun x =>
    ⟨FreeDeltaRing.X x 0, by rw [FreeDeltaRing.lift_apply_X, Function.iterate_zero_apply, id_eq]⟩
  have hreg : IsLeftRegular (q : T) :=
    fun _ _ => mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  obtain ⟨d, hC, hX⟩ := regular_polynomial_delta hreg σ
  let : DeltaRing q (MvPolynomial (σ × ℕ) T) := d
  let g := MvPolynomial.map (σ := σ × ℕ) f.val
  have hg : Function.Surjective g := MvPolynomial.map_surjective _ hf
  have hstable : ∀ z ∈ RingHom.ker g, DeltaRing.delta q z ∈ RingHom.ker g := by
    rw [polynomial_map_ker]
    apply DeltaRing.forall_delta_mem_span_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [hC]
    exact Ideal.subset_span ⟨_, f.property.delta_mem_ker x hx, rfl⟩
  let : DeltaRing q (_ ⧸ RingHom.ker g) := DeltaRing.quotient _ hstable
  let e := RingHom.quotientKerEquivOfSurjective hg
  let δ := pullbackDelta (q := q) e.symm
  have hd (z) : δ.delta (g z) = g (DeltaRing.delta q z) := by
    have he (x) : e (Ideal.Quotient.mk (RingHom.ker g) x) = g x := rfl
    show e (DeltaRing.delta q (e.symm (g z))) = _
    rw [← he z, RingEquiv.symm_apply_apply, DeltaRing.delta_quotient_mk, he]
  refine ⟨δ, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := hf x
    simpa only [g, map_C, hC, f.property.map_delta] using hd (C y)
  · intro i
    simpa only [g, map_X, hX] using hd (X i)

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The free δ-algebra on the finite list uses independent
polynomial symbols for every iterate. Coefficients and shifts determine δ. -/
theorem freeDelta_exists (p : Nat.Primes) :
    ∃! δ : DeltaRing p.val Free,
      (∀ x : P, δ.delta (MvPolynomial.C x) = MvPolynomial.C (canonicalDelta L.lambda p x)) ∧
      ∀ (i : Fin U.equations.length) (j : ℕ),
        δ.delta (MvPolynomial.X (i,j)) = MvPolynomial.X (i,j+1) := by
  obtain ⟨d, hd⟩ := canonicalDelta_isDeltaRing L.lambda L.special p
  let : DeltaRing p.val P := d
  obtain ⟨δ, hC, hX⟩ := polynomial_delta (q := p.val) (B := P) (Fin U.equations.length)
  have hC' (x : P) :
      δ.delta (MvPolynomial.C x) = MvPolynomial.C (canonicalDelta L.lambda p x) := by
    rw [hC, hd]
  refine ⟨δ, ⟨hC', fun i j => hX (i, j)⟩, ?_⟩
  rintro δ' ⟨hC'', hX'⟩
  have he : @DeltaRing.IsDeltaMap p.val Free _ Free _ δ' δ (RingHom.id Free) := by
    let : DeltaRing p.val Free := δ'
    exact @DeltaRing.isDeltaMap_of_closure_eq_top p.val Free _ Free _ δ' δ _
      (polynomial_closure Vars) (RingHom.id Free) (by
        rintro _ (⟨x, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
        · exact (hC'' x).trans (hC' x).symm
        · exact (hX' i j).trans (hX (i, j)).symm)
  apply DeltaRing.ext
  funext x
  exact @DeltaRing.IsDeltaMap.map_delta p.val Free _ Free _ δ' δ _ he x

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The primewise formal adjunction is the polynomial
algebra of iterates modulo the δ-ideal generated by the displayed equations. -/
@[expose] def formalFactor (p : Nat.Primes) : CommAlgCat.{v} P :=
  letI := (U.freeDelta_exists p).exists.choose
  let rel : Ideal Free := Ideal.span (Set.range fun i : Fin U.equations.length =>
    MvPolynomial.C (algebraMap A P (N.d p)) * MvPolynomial.X (i,0) -
      MvPolynomial.C (L.lambda.adams p.val (U.equations.get i)))
  CommAlgCat.of P (Free ⧸ DeltaRing.deltaStabilization p.val rel)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The jth iterate of the ith divided variable in Uₚ. -/
@[expose] def formalVariable (p : Nat.Primes) (i : Fin U.equations.length) (j : ℕ) :
    U.formalFactor N p :=
  Ideal.Quotient.mk _ (MvPolynomial.X (i,j) : Free)

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The ordinary coproduct over P of the separate
primewise adjunctions, equivalently the filtered colimit of finite tensor products. -/
@[expose] def formalTensor : CommAlgCat.{v} P := ∐ U.formalFactor N

section

private def factorRelations (p : Nat.Primes) : Ideal Free :=
  Ideal.span (Set.range fun i : Fin U.equations.length =>
    MvPolynomial.C (algebraMap A P (N.d p)) * MvPolynomial.X (i, 0) -
      MvPolynomial.C (L.lambda.adams p.val (U.equations.get i)))

private def factorMk (p : Nat.Primes) : Free →ₐ[P] U.formalFactor N p :=
  let : DeltaRing p.val Free := (U.freeDelta_exists p).exists.choose
  Ideal.Quotient.mkₐ P (DeltaRing.deltaStabilization p.val (factorRelations N U p))

private theorem factorMk_surjective (p : Nat.Primes) :
    Function.Surjective (factorMk N U p) := by
  let : DeltaRing p.val Free := (U.freeDelta_exists p).exists.choose
  exact Ideal.Quotient.mkₐ_surjective P (DeltaRing.deltaStabilization p.val (factorRelations N U p))

private def fractionVariables (p : Nat.Primes) (i : Vars) :
    Localization (N.primeDenoms P p) :=
  ((N.localizedDelta L p).delta)^[i.2] (N.fraction L p (U.equations.get i.1))

private theorem primeFractions_eq_range (p : Nat.Primes) :
    N.primeFractions L U.K p = (MvPolynomial.aeval (fractionVariables N U p)).range := by
  rw [U.primeFractions_equations N p, MvPolynomial.aeval_range]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, j, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    exact ⟨(i, j), congrArg (fun y => ((N.localizedDelta L p).delta)^[j]
      (N.fraction L p y)) hi⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨U.equations.get i, List.get_mem _ _, j, rfl⟩

private def includePrimeAlgHom (p : Nat.Primes) :
    Localization (N.primeDenoms P p) →ₐ[P] Localization (N.allDenoms P) where
  toRingHom := N.includeLocalization p
  commutes' x :=
    IsLocalization.map_eq (S := Localization (N.primeDenoms P p))
      (Q := Localization (N.allDenoms P)) (g := RingHom.id P) (T := N.allDenoms P)
      (N.primeDenoms_le p) x

private theorem factorEval_toLocalization (p : Nat.Primes) :
    ∃ g : U.formalFactor N p →ₐ[P] Localization (N.primeDenoms P p),
      g.comp (factorMk N U p) = MvPolynomial.aeval (fractionVariables N U p) := by
  let T := Localization (N.primeDenoms P p)
  let : DeltaRing p.val T := N.localizedDelta L p
  let : DeltaRing p.val Free := (U.freeDelta_exists p).exists.choose
  obtain ⟨hC, hX⟩ := (U.freeDelta_exists p).exists.choose_spec
  let g : Free →ₐ[P] T := MvPolynomial.aeval (fractionVariables N U p)
  have gC (x : P) : g.toRingHom (MvPolynomial.C x) = algebraMap P T x :=
    MvPolynomial.aeval_C _ _
  have gX (i : Vars) : g.toRingHom (MvPolynomial.X i) = fractionVariables N U p i :=
    MvPolynomial.aeval_X _ _
  have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := by
    apply DeltaRing.isDeltaMap_of_closure_eq_top (polynomial_closure Vars)
    rintro _ (⟨x, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · rw [hC, gC, gC]
      exact (localizedDelta_algebraMap (L := L) N p x).symm
    · rw [hX, gX, gX]
      exact Function.iterate_succ_apply' (N.localizedDelta L p).delta j _
  have hrel : factorRelations N U p ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, gC, gC, gX]
    exact sub_eq_zero.mpr (mul_fraction N p _)
  have hk : DeltaRing.deltaStabilization p.val (factorRelations N U p) ≤ RingHom.ker g.toRingHom :=
    (ClosureOperator.IsClosed.closure_le_iff (DeltaRing.isClosed_deltaStabilization_iff.mpr
      hg.delta_mem_ker)).mpr hrel
  exact ⟨Ideal.Quotient.liftₐ _ g fun x hx => RingHom.mem_ker.mp (hk hx), rfl⟩

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Evaluation on every iterated variable specifies
the primewise map to the common fraction algebra. -/
theorem factorEval_exists (p : Nat.Primes) :
    ∃! f : U.formalFactor N p →ₐ[P] F, ∀ i j,
      (f (U.formalVariable N p i j)).val = N.includeLocalization p
        (((N.localizedDelta L p).delta)^[j] (N.fraction L p (U.equations.get i))) := by
  obtain ⟨g, hg⟩ := factorEval_toLocalization N U p
  have hmem (x : U.formalFactor N p) : N.includeLocalization p (g x) ∈ F := by
    apply Algebra.subset_adjoin
    apply Set.mem_iUnion.mpr
    refine ⟨p, g x, ?_, rfl⟩
    obtain ⟨z, rfl⟩ := factorMk_surjective N U p x
    rw [primeFractions_eq_range]
    exact ⟨z, (DFunLike.congr_fun hg z).symm⟩
  let f := ((includePrimeAlgHom N p).comp g).codRestrict F hmem
  have hf (i j) : (f (U.formalVariable N p i j)).val =
      N.includeLocalization p (fractionVariables N U p (i, j)) := by
    have he := DFunLike.congr_fun hg (MvPolynomial.X (i, j))
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X] at he
    exact congrArg (N.includeLocalization p) he
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  have he : f'.comp (factorMk N U p) = f.comp (factorMk N U p) :=
    MvPolynomial.algHom_ext fun ⟨i, j⟩ => Subtype.ext ((hf' i j).trans (hf i j).symm)
  apply DFunLike.ext
  intro x
  obtain ⟨z, rfl⟩ := factorMk_surjective N U p x
  exact DFunLike.congr_fun he z

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The evaluation on the tensor product is induced
by evaluation on each prime factor. -/
@[expose] def evaluation : U.formalTensor N →ₐ[P] F :=
  (Sigma.desc (f := U.formalFactor N) fun p =>
    (CommAlgCat.ofHom ((U.factorEval_exists N p).exists.choose) : _ ⟶ CommAlgCat.of P F)).hom

section

private theorem factorEval_polynomial (p : Nat.Primes) :
    ((Subalgebra.val F).comp (U.factorEval_exists N p).exists.choose).comp (factorMk N U p) =
      (includePrimeAlgHom N p).comp (MvPolynomial.aeval (fractionVariables N U p)) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
  exact (U.factorEval_exists N p).exists.choose_spec i j

private theorem evaluation_factor (p : Nat.Primes) (x : U.formalFactor N p) :
    U.evaluation N ((Sigma.ι (U.formalFactor N) p).hom x) =
      (U.factorEval_exists N p).exists.choose x :=
  DFunLike.congr_fun
    (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc (f := U.formalFactor N)
      (fun q => (CommAlgCat.ofHom ((U.factorEval_exists N q).exists.choose) :
        _ ⟶ CommAlgCat.of P F)) p)) x

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Evaluation is surjective before completion. -/
theorem evaluation_surjective : Function.Surjective (U.evaluation N) := by
  let g := (Subalgebra.val F).comp (U.evaluation N)
  have hle : F ≤ g.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := hp
    rw [primeFractions_eq_range] at hy
    obtain ⟨z, rfl⟩ := hy
    refine ⟨(Sigma.ι (U.formalFactor N) p).hom (factorMk N U p z), ?_⟩
    have hval := congrArg (fun x : F => x.val) (evaluation_factor N U p (factorMk N U p z))
    exact hval.trans (DFunLike.congr_fun (factorEval_polynomial N U p) z)
  intro x
  obtain ⟨y, hy⟩ := hle x.property
  exact ⟨y, Subtype.ext hy⟩

section

private theorem factorHom_ext_of_units (p : Nat.Primes) {T : Type*} [CommRing T] [Algebra P T]
    (hu : ∀ s : N.primeDenoms P p, IsUnit (algebraMap P T s.val))
    (f g : U.formalFactor N p →ₐ[P] T) : f = g := by
  let B := U.formalFactor N p
  let q := factorMk N U p
  let : DeltaRing p.val Free := (U.freeDelta_exists p).exists.choose
  let : DeltaRing p.val B := DeltaRing.instDeltaRingQuotientDeltaStabilization
    (I := factorRelations N U p)
  let φ := DeltaRing.frobenius p.val B
  let φn : ℕ → B →+* B := Nat.rec (RingHom.id B) fun _ prev => prev.comp φ
  have hφ (a : P) : φ (algebraMap P B a) = algebraMap P B (L.lambda.adams p.val a) := by
    have hδ := DeltaRing.delta_mk_deltaStabilization (p := p.val) (factorRelations N U p)
      (MvPolynomial.C a)
    rw [(U.freeDelta_exists p).exists.choose_spec.1] at hδ
    rw [adams_eq_pow_add_delta L.lambda L.special, map_add, map_mul, map_pow, map_natCast]
    rw [DeltaRing.frobenius_apply]
    exact congrArg (fun y : B => (algebraMap P B a) ^ p.val + p.val * y) hδ
  let ψ := L.special.adamsRingHom p.property.ne_zero
  have hφn (n : ℕ) (a : P) :
      φn n (algebraMap P B a) = algebraMap P B (ψ^[n] a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change φn n (φ (algebraMap P B a)) = _
      rw [hφ, Function.iterate_succ_apply]
      simpa only [ψ, L.special.coe_adamsRingHom] using ih (ψ a)
  have hψ (a : A) : ψ (algebraMap A P a) = algebraMap A P (G.phi p a) := by
    simp only [ψ, GlobalPrism.phi, L.special.coe_adamsRingHom, G.special.coe_adamsRingHom]
    simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
    rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
    simp only [RingHom.toIntAlgHom_coe, L.map_lambda]
  have hd (n : ℕ) : ψ^[n] (algebraMap A P (N.d p)) = algebraMap A P (N.denom p n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hψ]
      simp only [Normalization.denom, Function.iterate_succ_apply']
  have hp : IsUnit (p.val : T) := by
    simpa only [map_natCast] using hu ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p)
      (Submonoid.mem_powers (p.val : P))⟩
  have hX (i : Fin U.equations.length) (j n : ℕ) :
      f (φn n (U.formalVariable N p i j)) = g (φn n (U.formalVariable N p i j)) := by
    induction j generalizing n with
    | zero =>
      have hr : algebraMap P B (algebraMap A P (N.d p)) * U.formalVariable N p i 0 =
          algebraMap P B (L.lambda.adams p.val (U.equations.get i)) := by
        apply sub_eq_zero.mp
        exact DeltaRing.mk_deltaStabilization_eq_zero (p := p.val) (I := factorRelations N U p)
          (Ideal.subset_span ⟨i, rfl⟩)
      have he := congrArg (φn n) hr
      rw [map_mul, hφn, hφn, hd] at he
      have coeff (m : B →ₐ[P] T) :
          algebraMap P T (algebraMap A P (N.denom p n)) * m (φn n (U.formalVariable N p i 0)) =
            algebraMap P T (ψ^[n] (L.lambda.adams p.val (U.equations.get i))) := by
        rw [← m.commutes, ← m.commutes, ← map_mul, he]
      have hf := coeff f
      have hg := coeff g
      exact (hu ⟨_, (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p)
        (Submonoid.subset_closure ⟨n, rfl⟩)⟩).mul_left_cancel (hf.trans hg.symm)
    | succ j ih =>
      let x := U.formalVariable N p i j
      have hδ : DeltaRing.delta p.val x = U.formalVariable N p i (j + 1) := by
        rw [show DeltaRing.delta p.val x = q (DeltaRing.delta p.val (MvPolynomial.X (i,j))) from
          DeltaRing.delta_mk_deltaStabilization (p := p.val) (factorRelations N U p) _,
          (U.freeDelta_exists p).exists.choose_spec.2 i j]
        rfl
      have hs : φ x = x ^ p.val + p.val * U.formalVariable N p i (j + 1) := by
        rw [DeltaRing.frobenius_apply, hδ]
      have hf := congrArg f (congrArg (φn n) hs)
      have hg := congrArg g (congrArg (φn n) hs)
      simp only [map_add, map_pow, map_mul, map_natCast] at hf hg
      have he := hf.symm.trans ((ih (n + 1)).trans hg)
      rw [ih n] at he
      exact hp.mul_left_cancel (add_left_cancel he)
  apply AlgHom.cancel_right (show Function.Surjective q from factorMk_surjective N U p) |>.mp
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  exact hX i j 0

/-- After inverting the denominators, maps out of every formal factor agree on its
variables. Consequently each element in the evaluation kernel has a denominator annihilator. -/
private theorem evaluation_ker_torsion {x : U.formalTensor N}
    (hx : U.evaluation N x = 0) :
    ∃ s : N.denoms, algebraMap P (U.formalTensor N) (algebraMap A P s.val) * x = 0 := by
  let B := U.formalTensor N
  let S := (N.allDenoms P).map (algebraMap P B)
  let T := Localization S
  let i := IsScalarTower.toAlgHom P B T
  have hu (s : N.allDenoms P) : IsUnit (algebraMap P T s.val) := by
    rw [IsScalarTower.algebraMap_apply P B T]
    exact IsLocalization.map_units T (⟨_, s.val, s.property, rfl⟩ : S)
  let k : Localization (N.allDenoms P) →ₐ[P] T :=
    { toRingHom := IsLocalization.lift hu
      commutes' := IsLocalization.lift_eq hu }
  let v := (k.comp (Subalgebra.val F)).comp (U.evaluation N)
  have he : (CommAlgCat.ofHom i : B ⟶ CommAlgCat.of P T) = CommAlgCat.ofHom v := by
    apply Sigma.hom_ext
    intro p
    apply CommAlgCat.hom_ext
    exact factorHom_ext_of_units N U p (fun s => hu ⟨_, N.primeDenoms_le p s.property⟩) _ _
  have hx' : algebraMap B T x = 0 :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x).trans
      (by change (k.comp (Subalgebra.val F)) (U.evaluation N x) = 0
          rw [hx, map_zero])
  obtain ⟨⟨_, y, ⟨s, hs, rfl⟩, rfl⟩, hy⟩ := (IsLocalization.map_eq_zero_iff S T x).mp hx'
  exact ⟨⟨s, hs⟩, hy⟩

private theorem denoms_regular : N.denoms ≤ nonZeroDivisors A := by
  have : IsAdicComplete G.I A := N.complete
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : Module.Flat A G.I := by
    rcases N.principal with h | ⟨h, hh, he⟩
    · rw [h]
      infer_instance
    · let f := LinearMap.toSpanSingleton A A h
      have hf : Function.Injective f := fun a b hab => (isLeftRegular_iff_isRegular.mp hh).right hab
      let e := LinearEquiv.ofInjective f hf ≪≫ₗ
        LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton h).trans he.symm)
      exact Module.Flat.of_linearEquiv e.symm
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply isLeftRegular_iff_isRegular.mp
    apply (TauCeti.IsDerivedComplete.of_isAdicComplete (I := G.I) (M := A)).isLeftRegular_of_quotient
      G.locallyPrincipal.fg
    change IsLeftRegular (Ideal.Quotient.mk G.I (z : A))
    rw [map_intCast, isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (nonZeroDivisors.ne_zero hz)).mp
      (by simpa only [zsmul_eq_mul] using hy)
  · rintro _ ⟨⟨p, j⟩, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp (N.denom_regular p j))

private theorem primeDenoms_outside (q : PrimeSpectrum A) (hq : G.I ≤ q.asIdeal)
    (ℓ : Nat.Primes) (hℓ : (ℓ.val : A) ∉ q.asIdeal) :
    N.primeDenoms A ℓ ≤ q.asIdeal.primeCompl := by
  have hres (j : ℕ) :
      Ideal.Quotient.mk G.I (N.denom ℓ j) = (ℓ.val : A ⧸ G.I) := by
    induction j with
    | zero => exact N.residue ℓ
    | succ j ih =>
      let φ := G.phi ℓ
      let ψ := Ideal.quotientMap G.I φ (Ideal.map_le_iff_le_comap.mp
        (N.adams_I ℓ.val ℓ.property.ne_zero))
      exact (congrArg (Ideal.Quotient.mk G.I) (Function.iterate_succ_apply' φ j (N.d ℓ))).trans
        ((congrArg ψ ih).trans (map_natCast ψ _))
  refine sup_le (Submonoid.powers_le.mpr hℓ) (Submonoid.closure_le.mpr ?_)
  rintro _ ⟨j, rfl⟩ hd
  apply hℓ
  have hsub := hq (Ideal.Quotient.eq.mp ((hres j).trans
    (map_natCast (Ideal.Quotient.mk G.I) ℓ.val).symm))
  exact sub_sub_cancel (N.denom ℓ j) (ℓ.val : A) ▸ q.asIdeal.sub_mem hd hsub

/-- Over the vanishing locus of I, all but at most one prime factor can be eliminated. -/
private theorem exists_primeDenoms_outside (q : PrimeSpectrum A) (hq : G.I ≤ q.asIdeal) :
    ∃ p : Nat.Primes, ∀ ℓ : Nat.Primes, ℓ ≠ p → ∀ s ∈ N.primeDenoms A ℓ, s ∉ q.asIdeal := by
  classical
  by_cases h : ∃ p : Nat.Primes, (p.val : A) ∈ q.asIdeal
  · obtain ⟨p, hp⟩ := h
    refine ⟨p, fun ℓ hn => primeDenoms_outside N q hq ℓ ?_⟩
    have hc := (Nat.coprime_primes p.property ℓ.property).mpr
      (fun e => hn (Subtype.ext e.symm))
    have hc' : IsCoprime (p.val : A) (ℓ.val : A) := by
      simpa only [map_natCast] using hc.isCoprime.map (Int.castRingHom A)
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hc' hp
  · exact ⟨⟨2, Nat.prime_two⟩, fun ℓ _ => primeDenoms_outside N q hq ℓ (fun hℓ => h ⟨ℓ, hℓ⟩)⟩

private def orderRelations {B σ : Type*} [CommRing B] {q : ℕ} [DeltaRing q B]
    (r : σ → B) (n : ℕ) : Ideal B :=
  Ideal.span {x | ∃ i j, j ≤ n ∧ (DeltaRing.delta q)^[j] (r i) = x}

private theorem orderRelations_mono {B σ : Type*} [CommRing B] {q : ℕ} [DeltaRing q B]
    (r : σ → B) : Monotone (orderRelations (q := q) r) := by
  intro n m h
  exact Ideal.span_mono fun x ⟨i, j, hj, he⟩ => ⟨i, j, hj.trans h, he⟩

private theorem stabilization_eq_iSup {B σ : Type*} [CommRing B] (q : ℕ) [DeltaRing q B]
    (r : σ → B) : DeltaRing.deltaStabilization q (Ideal.span (Set.range r)) =
      ⨆ n, orderRelations (q := q) r n := by
  let δ := DeltaRing.delta q (A := B)
  let S : Set B := {x | ∃ i j, δ^[j] (r i) = x}
  have he : Ideal.span S = ⨆ n, orderRelations (q := q) r n := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, j, rfl⟩
      exact (le_iSup (orderRelations (q := q) r) j) (Ideal.subset_span ⟨i, j, le_rfl, rfl⟩)
    · exact iSup_le fun n => Ideal.span_mono fun _ ⟨i, j, _, h⟩ => ⟨i, j, h⟩
  rw [← he]
  apply le_antisymm
  · apply (ClosureOperator.IsClosed.closure_le_iff ((DeltaRing.isClosed_deltaStabilization_iff (p := q) (J := Ideal.span S)).mpr
      (DeltaRing.forall_delta_mem_span_iff.mpr (by
        rintro _ ⟨i, j, rfl⟩
        exact Ideal.subset_span ⟨i, j+1, Function.iterate_succ_apply' δ j _⟩)))).mpr
    exact Ideal.span_mono fun _ ⟨i, h⟩ => ⟨i, 0, h⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    exact DeltaRing.iterate_delta_mem_deltaStabilization (p := q)
      (Ideal.subset_span (Set.mem_range_self i)) j

private theorem flat_quotient_iSup {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (J : ℕ → Ideal B) (hm : Monotone J) (hf : ∀ n, ((Ideal.Quotient.mk (J n)).comp f).Flat) :
    ((Ideal.Quotient.mk (⨆ n, J n)).comp f).Flat := by
  let := f.toAlgebra
  let K := ⨆ n, J n
  let π (I : Ideal B) := (Ideal.Quotient.mkₐ A I).toLinearMap
  apply Module.Flat.of_forall_isTrivialRelation (R := A) (M := B ⧸ K)
  intro l a x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have h0 : π K (∑ i, a i • y i) = 0 := by
    rw [map_sum]
    simpa only [map_smul, π, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hy] using hx
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hrel : ∑ i, a i • π (J n) (y i) = 0 := by
    have he : π (J n) (∑ i, a i • y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa only [map_sum, map_smul] using he
  have : Module.Flat A (B ⧸ J n) := hf n
  obtain ⟨k, b, z, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := a) (x := fun i => π (J n) (y i)) hrel
  let g := (Ideal.quotientMapₐ K (AlgHom.id A B) (show J n ≤ K from le_iSup J n)).toLinearMap
  refine ⟨k, b, fun j => g (z j), fun i => ?_, hz⟩
  calc x i = g (π (J n) (y i)) := (hy i).symm
    _ = _ := by
      have h : π (J n) (y i) = _ := he i
      rw [h, map_sum]
      simp only [map_smul]

private theorem flat_localized_stabilization {A B σ : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : ℕ) [DeltaRing p B] (r : σ → B)
    (q : PrimeSpectrum (B ⧸ DeltaRing.deltaStabilization p (Ideal.span (Set.range r)))) :
    let J := DeltaRing.deltaStabilization p (Ideal.span (Set.range r))
    let z := q.asIdeal.comap (Ideal.Quotient.mk J)
    let W := Localization.AtPrime z
    let l := algebraMap B W
    (∀ n, ((Ideal.Quotient.mk ((orderRelations (q := p) r n).map l)).comp (l.comp f)).Flat) →
      ((algebraMap (B ⧸ J) (Localization.AtPrime q.asIdeal)).comp ((Ideal.Quotient.mk J).comp f)).Flat := by
  let J := DeltaRing.deltaStabilization p (Ideal.span (Set.range r))
  let z := q.asIdeal.comap (Ideal.Quotient.mk J)
  let W := Localization.AtPrime z
  let l := algebraMap B W
  let V := W ⧸ J.map l
  let L := Localization.AtPrime q.asIdeal
  dsimp only
  intro h
  have : IsLocalization.AtPrime V q.asIdeal := isLocalization_atPrime_quotient z W J q.asIdeal rfl
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl V L
  have hflat : ((Ideal.Quotient.mk (J.map l)).comp (l.comp f)).Flat := by
    have he : J.map l = ⨆ n, (orderRelations (q := p) r n).map l := by
      exact (congrArg (Ideal.map l) (stabilization_eq_iSup p r)).trans (Ideal.map_iSup ..)
    rw [he]
    exact flat_quotient_iSup _ _ (fun _ _ h => Ideal.map_mono (orderRelations_mono r h)) h
  have he : e.toRingEquiv.toRingHom.comp ((Ideal.Quotient.mk (J.map l)).comp (l.comp f)) =
      (algebraMap (B ⧸ J) L).comp ((Ideal.Quotient.mk J).comp f) :=
    RingHom.ext fun x => e.commutes (Ideal.Quotient.mk J (f x))
  exact he ▸ hflat.comp (RingHom.Flat.of_bijective (f := e.toRingEquiv.toRingHom) e.bijective)

/-- The undifferentiated division equation indexed by one of the chosen generators. -/
private def divisionRelation (p : Nat.Primes) (i : Fin U.equations.length) : Free :=
  MvPolynomial.C (algebraMap A P (N.d p)) * MvPolynomial.X (i, 0) -
    MvPolynomial.C (L.lambda.adams p.val (U.equations.get i))

section
open DeltaRing
variable {A L : Type*} [CommRing A] [CommRing L] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem correction_mem_subring (B : Subring A) {a b : A}
    (ha : a ∈ B) (hb : b ∈ B) : addCorrection p a b ∈ B := by
  rw [addCorrection_def]
  apply B.neg_mem
  exact B.sum_mem fun i _ => B.mul_mem (B.mul_mem (B.pow_mem ha _) (B.pow_mem hb _)) (natCast_mem B _)

private def jetLow (B : Subring A) (u : ℕ → A) (n : ℕ) : Subring A :=
  Subring.closure ((B : Set A) ∪ (u '' Set.Iio n))

private theorem jetLow_mono (B : Subring A) (u : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    jetLow B u m ≤ jetLow B u n :=
  Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h)))

private theorem jetLow_delta (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    {z : A} (hz : z ∈ jetLow B u n) : delta p z ∈ jetLow B u (n+1) := by
  let K := jetLow B u (n+1)
  have hle : jetLow B u n ≤ K := jetLow_mono B u (Nat.le_succ _)
  induction hz using Subring.closure_induction with
  | mem a ha =>
    rcases ha with h | ⟨i, hi, rfl⟩
    · exact Subring.subset_closure (Or.inl (hB _ h))
    · exact hu i ▸ Subring.subset_closure (Or.inr ⟨i+1, Nat.succ_lt_succ hi, rfl⟩)
  | zero => rw [delta_zero]; exact K.zero_mem
  | one => rw [delta_one]; exact K.zero_mem
  | add x y hx hy dx dy =>
    rw [delta_add]
    exact K.add_mem (K.add_mem dx dy) (correction_mem_subring K (hle hx) (hle hy))
  | neg x hx dx =>
    rw [delta_neg]
    exact K.sub_mem (K.neg_mem dx) (correction_mem_subring K (hle hx) (K.neg_mem (hle hx)))
  | mul x y hx hy dx dy =>
    rw [delta_mul]
    exact K.add_mem (K.add_mem (K.mul_mem (K.pow_mem (hle hx) _) dy)
      (K.mul_mem (K.pow_mem (hle hy) _) dx)) (K.mul_mem (K.mul_mem (natCast_mem K _) dx) dy)


/-- The last variable enters linearly with the iterated Frobenius of the denominator.
The remainder only involves strictly earlier variables. -/
private theorem division_jet_lower (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (d u : ℕ → A) (hd : ∀ n, d n ∈ B) (hφ : ∀ n, frobenius p A (d n) = d (n+1))
    (hu : ∀ n, delta p (u n) = u (n+1)) {b : A} (hb : b ∈ B) (n : ℕ) :
    ∃ z ∈ jetLow B u n, (delta p)^[n] (d 0 * u 0 - b) = d n * u n + z := by
  induction n with
  | zero => exact ⟨-b, Subring.subset_closure (Or.inl (B.neg_mem hb)), sub_eq_add_neg ..⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    let K := jetLow B u (n+1)
    have hn : u n ∈ K := Subring.subset_closure (Or.inr ⟨n, Nat.lt_succ_self _, rfl⟩)
    have hBK : B ≤ K := fun _ ha => Subring.subset_closure (Or.inl ha)
    refine ⟨(u n)^p * delta p (d n) + delta p z + addCorrection p (d n * u n) z,
      K.add_mem (K.add_mem (K.mul_mem (K.pow_mem hn _) (hBK (hB _ (hd n)))) (jetLow_delta B hB u hu _ hz))
        (correction_mem_subring K (K.mul_mem (hBK (hd n)) hn) (jetLow_mono B u (Nat.le_succ _) hz)), ?_⟩
    rw [Function.iterate_succ_apply', he, delta_add, delta_mul, hu, ← hφ, frobenius_apply]
    ring

private theorem jetLow_image (g : A →+* L) (B : Subring A) (u : ℕ → A) (n : ℕ)
    (K : Subring L) (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K) :
    jetLow B u n ≤ K.comap g := by
  apply Subring.closure_le.mpr
  rintro a (ha|⟨i, hi, rfl⟩)
  · exact hc _ ha
  · exact hx i hi

/-- Modulo p the derivative of a lower-order polynomial has degree at most one
in the next symbol. This also covers p = 2. -/
private theorem jetLow_delta_affine (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    (g : A →+* L) (hpL : (p:L) = 0) (K : Subring L)
    (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K)
    {z : A} (hz : z ∈ jetLow B u n) :
    ∃ a ∈ K, ∃ b ∈ K, g (delta p z) = a * g (u n) + b := by
  have hlo := jetLow_image g B u n K hc hx
  have const {y : L} (hy : y ∈ K) : ∃ a ∈ K, ∃ b ∈ K, y = a*g (u n)+b :=
    ⟨0, K.zero_mem, y, hy, by rw [zero_mul, zero_add]⟩
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with h | ⟨i, hi, rfl⟩
    · exact const (hc _ (hB _ h))
    · rw [hu]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h|h
      · exact const (hx _ h)
      · exact ⟨1, K.one_mem, 0, K.zero_mem, by rw [one_mul, add_zero]; exact congrArg (g ∘ u) h⟩
  | zero => rw [delta_zero, map_zero]; exact const K.zero_mem
  | one => rw [delta_one, map_zero]; exact const K.zero_mem
  | add x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    refine ⟨a+c, K.add_mem ha hc, b+d+addCorrection p (g x) (g y), K.add_mem (K.add_mem hb hd)
      (correction_mem_subring K (hlo hx) (hlo hy)), ?_⟩
    rw [delta_add, map_add, map_add, map_addCorrection, e, f]
    ring
  | neg x hx dx =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    refine ⟨-a, K.neg_mem ha, -b-addCorrection p (g x) (-g x), K.sub_mem (K.neg_mem hb)
      (correction_mem_subring K (hlo hx) (K.neg_mem (hlo hx))), ?_⟩
    rw [delta_neg, map_sub, map_neg, map_addCorrection, map_neg, e]
    ring
  | mul x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    have xl := K.pow_mem (hlo hx) p
    have yl := K.pow_mem (hlo hy) p
    refine ⟨g x ^p*c + g y ^p*a, K.add_mem (K.mul_mem xl hc) (K.mul_mem yl ha),
      g x ^p*d + g y ^p*b, K.add_mem (K.mul_mem xl hd) (K.mul_mem yl hb), ?_⟩
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hpL, zero_mul, add_zero, e, f]
    ring

end

section
open MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

-- Replace one symbol by the indeterminate in a univariate polynomial ring.
-- Evaluating at its original value recovers the quotient map.
private def variableProbe [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    MvPolynomial ι A →+* Polynomial B :=
  eval₂Hom (Polynomial.C.comp (q.comp C))
    (fun i => if i = k then Polynomial.X else Polynomial.C (q (X i)))

private theorem probe_eval [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    (Polynomial.evalRingHom (q (X k))).comp (variableProbe q k) = q := by
  apply ringHom_ext
  · intro a
    change Polynomial.eval _ (eval₂Hom _ _ (C a)) = _
    rw [eval₂Hom_C]
    exact Polynomial.eval_C
  · intro i
    change Polynomial.eval _ (eval₂Hom _ _ (X i)) = _
    rw [eval₂Hom_X']
    split_ifs with h
    · subst i; exact Polynomial.eval_X
    · exact Polynomial.eval_C

private theorem regular_quotient_of_probe [DecidableEq ι] (I : Ideal (MvPolynomial ι A))
    (k : ι) (r : MvPolynomial ι A)
    (hc : ∀ z ∈ I, variableProbe (Ideal.Quotient.mk I) k z = 0)
    (hr : IsRegular (variableProbe (Ideal.Quotient.mk I) k r)) : IsRegular (Ideal.Quotient.mk I r) := by
  let q := Ideal.Quotient.mk I
  let test := variableProbe q k
  let G := Ideal.Quotient.lift I test hc
  have hG : Function.Injective G := by
    apply Function.LeftInverse.injective (g := Polynomial.eval (q (X k)))
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    exact RingHom.congr_fun (probe_eval q k) x
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  apply hG
  apply hr.left
  exact (map_mul G _ y).symm.trans ((congrArg G hyz).trans (map_mul G _ z))

private theorem monic_with_affine_tail (k : ℕ) (hk : 1 < k) (a b : A) :
    IsRegular ((Polynomial.X : Polynomial A) ^ k + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  rw [add_assoc]
  apply Polynomial.Monic.isRegular
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (Polynomial.degree_linear_le) (by exact_mod_cast hk)
end

section
open MvPolynomial DeltaRing

private theorem denominator_jet_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  induction j with
  | zero => exact N.residue p
  | succ j ih =>
    let φ := G.phi p
    let ψ := Ideal.quotientMap G.I φ (Ideal.map_le_iff_le_comap.mp (N.adams_I _ p.property.ne_zero))
    exact (congrArg (Ideal.Quotient.mk G.I) (Function.iterate_succ_apply' φ j (N.d p))).trans
      ((congrArg ψ ih).trans (map_natCast ψ _))

private theorem delta_denom_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (canonicalDelta G.lambda p (N.denom p j)) =
      1 - (p.val : A ⧸ G.I)^(p.val-1) := by
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have he := denominator_jet_residue N p (j+1)
  rw [show N.denom p (j+1) = G.phi p (N.denom p j) from Function.iterate_succ_apply' _ _ _,
    GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special,
    map_add, map_pow, map_mul, map_natCast, denominator_jet_residue] at he
  apply eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _)
  simp only [nsmul_eq_mul, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel p.property.one_le]
  exact eq_sub_of_add_eq' he

/-- Probing a finite order division in a characteristic-p fibre. At order j+1 only
an affine term and a monic p-th power can involve the variable of order j. -/
private theorem fibre_jet_shape (p : Nat.Primes) (i : Fin U.equations.length)
    {T : Type*} [CommRing T] (g : Free →+* T)
    (hI : G.I ≤ RingHom.ker ((g.comp MvPolynomial.C).comp (algebraMap A P)))
    (hp : (p.val : T) = 0) (K : Subring T) (hK : ∀ x : P, g (C x) ∈ K)
    (n : ℕ) (hx : ∀ j < n, g (X (i,j)) ∈ K) :
    letI := (U.freeDelta_exists p).exists.choose
    let r := divisionRelation N U p i
    g ((delta p.val)^[n] r) ∈ K ∧ ∃ a ∈ K, ∃ b ∈ K,
      g ((delta p.val)^[n+1] r) = g (X (i,n)) ^ p.val + a * g (X (i,n)) + b := by
  let := (U.freeDelta_exists p).exists.choose
  let C' := C (σ := Vars) (R := P)
  let c := C'.comp (algebraMap A P)
  let d (j : ℕ) := c (N.denom p j)
  let u (j : ℕ) : Free := X (i,j)
  let b := C' (L.lambda.adams p.val (U.equations.get i))
  have hδ (x : A) : delta p.val (c x) = c (canonicalDelta G.lambda p x) := by
    change delta p.val (C' _) = C' _
    rw [(U.freeDelta_exists p).exists.choose_spec.1]
    congr 1
    rw [canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
    simp only [RingHom.toIntAlgHom_coe, L.map_lambda]
  have hφ (j : ℕ) : frobenius p.val Free (d j) = d (j+1) := by
    change _ = c (N.denom p (j+1))
    rw [show N.denom p (j+1) = G.phi p (N.denom p j) from Function.iterate_succ_apply' _ _ _,
      GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special,
      map_add, map_mul, map_natCast, map_pow, frobenius_apply, hδ]
  have hd (j : ℕ) : d j ∈ C'.range := C'.mem_range_self _
  have hB : ∀ x ∈ C'.range, delta p.val x ∈ C'.range := by
    rintro _ ⟨y,rfl⟩
    exact (U.freeDelta_exists p).exists.choose_spec.1 y ▸ C'.mem_range_self _
  have hu (j : ℕ) : delta p.val (u j) = u (j+1) := (U.freeDelta_exists p).exists.choose_spec.2 i j
  let k := Ideal.Quotient.lift G.I (g.comp c) hI
  have hd0 : g (d n) = 0 := (congrArg k (denominator_jet_residue N p n)).trans ((map_natCast k _).trans hp)
  have hd1 : g (delta p.val (d n)) = 1 := by
    rw [show delta p.val (d n) = c _ from hδ _]
    exact (congrArg k (delta_denom_residue N p n)).trans (by
      rw [map_sub, map_one, map_pow, map_natCast, hp, zero_pow (Nat.sub_ne_zero_of_lt p.property.one_lt), sub_zero])
  obtain ⟨z,hz,he⟩ := division_jet_lower C'.range hB d u hd hφ hu (C'.mem_range_self (L.lambda.adams p.val (U.equations.get i))) n
  have hc : ∀ x ∈ C'.range, g x ∈ K := fun _ ⟨y,hy⟩ => hy ▸ hK y
  change g ((delta p.val)^[n] (d 0*u 0-b)) ∈ K ∧ _
  constructor
  · rw [he, map_add, map_mul, hd0, zero_mul, zero_add]
    exact jetLow_image g C'.range u n K hc hx hz
  · obtain ⟨a,ha,b',hb',hz'⟩ := jetLow_delta_affine C'.range hB u hu n g hp K hc hx hz
    refine ⟨a,ha,b',hb',?_⟩
    change g ((delta p.val)^[n+1] (d 0*u 0-b)) = _
    rw [Function.iterate_succ_apply', he, delta_add, delta_mul]
    simp only [map_add, map_mul, map_addCorrection, map_pow, map_natCast, hd0, hd1, hp,
      zero_pow p.property.ne_zero, zero_mul, add_zero, zero_add, mul_one, addCorrection_zero_left, hz', add_assoc, u]
end

section
open RingTheory.Sequence

private theorem flat_quotient_compare {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) {J : Ideal C} (h : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

private theorem flat_push_regular {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (x : B) (h : IsRegular x) : IsRegular (f x) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (S := C) (show IsSMulRegular B x from h.left))

/-- For the finite model, regularity modulo the base ideal and the previous equations
survives flat extension to the local fibre. -/
private theorem append_on_fibre {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (I : Ideal B) (fs : List B) (x : B)
    (h₁ : RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      (fs.map ((Ideal.Quotient.mk (I.map f)).comp f)))
    (h₂ : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) x)) :
    RingTheory.Sequence.IsWeaklyRegular (C ⧸ I.map f)
      ((fs ++ [x]).map ((Ideal.Quotient.mk (I.map f)).comp f)) := by
  let π := Ideal.Quotient.mk (I.map f)
  rw [List.map_append, List.map_singleton, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨h₁, ?_⟩
  let J := Ideal.ofList fs
  have h : (I ⊔ J).map f = I.map f ⊔ J.map f := Ideal.map_sup ..
  let g := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp h.le)
  let e := (DoubleQuot.quotQuotEquivQuotSup (I.map f) (J.map f)).symm
  have hr := flat_push_regular g (flat_quotient_compare f hf _ h) _ h₂
  have hr' := flat_push_regular e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ hr
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ← Ideal.map_map]
  exact hr'.left

/-- Apply the local flatness criterion at the contraction of the prime to the Noetherian base. -/
private theorem finite_model_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] (q : Ideal B) [q.IsPrime]
    (fs : List B) (hm : ∀ x ∈ fs, x ∈ q) :
    let W := Localization.AtPrime q
    let l := algebraMap B W
    let a := q.comap (algebraMap A B)
    let I := a.map (algebraMap A W)
    RingTheory.Sequence.IsWeaklyRegular (W ⧸ I) (fs.map ((Ideal.Quotient.mk I).comp l)) →
    ((Ideal.Quotient.mk ((Ideal.ofList fs).map l)).comp (algebraMap A W)).Flat := by
  intro W l a I hreg
  have : a.IsPrime := Ideal.comap_isPrime _ _
  have : q.LiesOver a := ⟨rfl⟩
  let V := Localization.AtPrime a
  let : Algebra V W := Localization.AtPrime.algebraOfLiesOver a q
  have : IsLocalHom (algebraMap V W) := Localization.isLocalHom_localRingHom a q _ rfl
  have : Module.Flat V W := (Module.flat_iff_of_isLocalization V a.primeCompl W).mpr inferInstance
  have hmax : (IsLocalRing.maximalIdeal V).map (algebraMap V W) = I := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal a V, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hle : I ≤ IsLocalRing.maximalIdeal W := by
    rw [← hmax, Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
  have : Nontrivial (W ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal W).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have H := RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (W ⧸ I) (rs := fs.map ((Ideal.Quotient.mk I).comp l))
    (by
      rintro _ hx
      obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
      change l x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk I)
      rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal q W]
      exact Ideal.mem_map_of_mem l (hm x hmem)) hreg
  have hreg' : RingTheory.Sequence.IsRegular (W ⧸ (IsLocalRing.maximalIdeal V).map (algebraMap V W))
      ((fs.map l).map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal V).map (algebraMap V W)))) := by
    rw [hmax, List.map_map]
    exact H
  have hh := (Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
    (R := V) (S := W) hreg').2 (fs.map l).length
  rw [List.take_length, ← Ideal.map_ofList] at hh
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans A V _)
end

section
open MvPolynomial DeltaRing
/-- Negate the order-zero equation so that its closed-fibre image is the positive p-th power. -/
private def jetEquation (p : Nat.Primes) (j : Vars) : Free :=
  letI := (U.freeDelta_exists p).exists.choose
  let r := (delta p.val)^[j.2] (divisionRelation N U p j.1)
  if j.2 = 0 then -r else r

private def truncateVars {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    MvPolynomial σ P →ₐ[P] MvPolynomial s P :=
  aeval (fun j => if h : j ∈ s then X ⟨j,h⟩ else 0)

private theorem truncateVars_X {σ : Type*} [DecidableEq σ] (s : Finset σ) (j : σ) :
    truncateVars (P := P) s (X j) = if h : j ∈ s then X ⟨j,h⟩ else 0 := aeval_X _ _

private theorem rename_truncateVars {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (r : MvPolynomial σ P) (hr : r.vars ⊆ s) : rename Subtype.val (truncateVars s r) = r := by
  obtain ⟨v,rfl⟩ := exists_rename_eq_of_vars_subset_range r (Subtype.val : s → σ) Subtype.val_injective
    (fun j hj => ⟨⟨j,hr hj⟩,rfl⟩)
  have h : (truncateVars (P := P) s).comp (rename Subtype.val) = AlgHom.id P _ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, truncateVars_X, dite_eq_left j.property]
    rfl
  exact congrArg (rename Subtype.val) (DFunLike.congr_fun h v)

/-- Earlier equations remain constant when probing the newest variable. The next
relation gives a monic polynomial in that variable in the quotient by the earlier equations. -/
private theorem monic_after_prefix (p : Nat.Primes) (s : Finset Vars) (a : Ideal A)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) (js : List Vars) (i : Fin U.equations.length) (m : ℕ)
    (hi : (i,m) ∈ s) (hprev : ∀ j ∈ js, ∀ t < j.2, (j.1,t) ≠ (i,m)) :
    let B := MvPolynomial s P
    let I := a.map ((C : P →+* B).comp (algebraMap A P))
    let r (j : Vars) := truncateVars s (jetEquation N U p j)
    IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList (js.map r)) (r (i,m+1))) := by
  classical
  intro B I r
  let J := I ⊔ Ideal.ofList (js.map r)
  let T := B ⧸ J
  let q := Ideal.Quotient.mk J
  let k : s := ⟨(i,m), hi⟩
  let probe := variableProbe q k
  let g := probe.comp (truncateVars (P := P) s).toRingHom
  let K := (Polynomial.C : T →+* Polynomial T).range
  have coeff (x : P) : g (C x) = Polynomial.C (q (C x)) := by
    change probe (truncateVars s (C x)) = _
    rw [show truncateVars s (C x) = C x from (truncateVars s).commutes x]
    exact eval₂Hom_C ..
  have base (x : A) (hx : x ∈ a) : g (C (algebraMap A P x)) = 0 := by
    rw [coeff, Ideal.Quotient.eq_zero_iff_mem.mpr (show C (algebraMap A P x) ∈ J from
      (le_sup_left : I ≤ J) (Ideal.mem_map_of_mem _ hx)), map_zero]
  have hI' : G.I ≤ RingHom.ker ((g.comp C).comp (algebraMap A P)) := fun x hx => base x (hI hx)
  have hp' : (p.val : Polynomial T) = 0 := by simpa only [map_natCast] using base _ hp
  have const (j : Vars) (hj : j ≠ (i,m)) : g (X j) ∈ K := by
    change probe (truncateVars s (X j)) ∈ K
    rw [truncateVars_X]
    split_ifs with h
    · change eval₂Hom _ _ (X _) ∈ K
      rw [eval₂Hom_X', ite_eq_right (show (⟨j,h⟩ : s) ≠ k from fun he => hj (congrArg Subtype.val he))]
      exact RingHom.mem_range_self _ _
    · rw [map_zero]; exact K.zero_mem
  have self : g (X (i,m)) = Polynomial.X := by
    change probe (truncateVars s (X (i,m))) = _
    rw [truncateVars_X, dite_eq_left hi]
    change eval₂Hom _ _ (X k) = _
    rw [eval₂Hom_X', ite_eq_left rfl]
  have hK (x : P) : g (C x) ∈ K := coeff x ▸ RingHom.mem_range_self _ _
  apply regular_quotient_of_probe J k
  · change J ≤ RingHom.ker probe
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      exact (show probe (C (algebraMap A P x)) = _ from eval₂Hom_C ..).trans ((coeff _).symm.trans (base x hx))
    · apply Ideal.span_le.mpr
      rintro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show y ∈ js.map r from hy)
      have h := (fibre_jet_shape N U p j.1 g hI' hp' K hK j.2 (fun t ht => const _ (hprev j hj t ht))).1
      have hc : probe (r j) ∈ K := by
        change g (jetEquation N U p j) ∈ K
        unfold jetEquation
        split_ifs
        · rw [map_neg]; exact K.neg_mem h
        · exact h
      obtain ⟨v,hv⟩ := hc
      have eq := RingHom.congr_fun (probe_eval q k) (r j)
      change Polynomial.eval _ (probe (r j)) = q (r j) at eq
      rw [← hv, Polynomial.eval_C] at eq
      change probe (r j) = 0
      rw [← hv, eq, show q (r j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.ofList (js.map r) ≤ J) (Ideal.subset_span (show r j ∈ js.map r from List.mem_map.mpr ⟨j,hj,rfl⟩))), map_zero]
  · obtain ⟨b,⟨b',hb⟩,c,⟨c',hc⟩,he⟩ := (fibre_jet_shape N U p i g hI' hp' K hK m
      (fun j hj => const _ (fun e => hj.ne (congrArg Prod.snd e)))).2
    change IsRegular (g (jetEquation N U p (i,m+1)))
    unfold jetEquation
    rw [ite_eq_right (Nat.succ_ne_zero m), he, self, ← hb, ← hc]
    exact monic_with_affine_tail _ p.property.one_lt _ _
end

section
open RingTheory.Sequence

private theorem local_powers {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (n : ℕ) (hn : 0 < n) (xs ys : List B) (hr : IsWeaklyRegular B (xs ++ ys))
    (hm : ∀ x ∈ xs ++ ys, x ∈ IsLocalRing.maximalIdeal B) :
    IsWeaklyRegular B (xs.map (· ^ n) ++ ys) := by
  induction xs generalizing ys with
  | nil => exact hr
  | cons x xs ih =>
    let rest := xs ++ ys
    have hp : ((x :: xs) ++ ys).Perm (rest ++ [x]) := List.perm_append_comm (l₁ := [x]) (l₂ := rest)
    have h := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal hr hp hm
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    have hy : IsWeaklyRegular B (rest ++ [x^n]) := by
      rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
      exact ⟨h.1, h.2.pow _⟩
    have hmem : ∀ y ∈ rest ++ [x^n], y ∈ IsLocalRing.maximalIdeal B := by
      intro y hy'
      rcases List.mem_append.mp hy' with h'|h'
      · exact hm _ (List.mem_cons_of_mem _ h')
      · obtain rfl := List.mem_singleton.mp h'
        exact Ideal.pow_mem_of_mem _ (hm _ (List.mem_cons_self)) _ hn
    have ih' := ih (ys ++ [x^n]) (by simpa only [List.append_assoc, rest] using hy)
      (by simpa only [List.append_assoc, rest] using hmem)
    rw [← List.append_assoc] at ih'
    apply IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal ih'
      (List.perm_append_comm (l₁ := xs.map (· ^ n) ++ ys) (l₂ := [x^n]))
    intro y hy'
    rcases List.mem_append.mp hy' with hy'|hy'
    · rcases List.mem_append.mp hy' with hy'|hy'
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy'
        exact Ideal.pow_mem_of_mem _ (hm _ (List.mem_cons_of_mem _ (List.mem_append_left _ hv))) _ hn
      · exact hm _ (List.mem_append_right _ hy')
    · exact hmem _ (List.mem_append_right _ hy')

private theorem flat_map_weak {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C) (hf : f.Flat)
    (xs : List B) (hs : IsWeaklyRegular B xs) : IsWeaklyRegular C (xs.map f) := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  exact hs.of_flat

open scoped TensorProduct in
open Algebra.TensorProduct in
private theorem fibre_equiv_coeff {A P : Type*} [CommRing A] [CommRing P] [Algebra A P]
    (a : Ideal A) [a.IsPrime] (Q : Ideal (a.Fiber P)) [Q.IsPrime] (b : P) :
    Ideal.Fiber.algEquivAux₂ a Q (algebraMap _ (Localization.AtPrime Q) ((1 : a.ResidueField) ⊗ₜ[A] b)) =
      algebraMap P (Localization.AtPrime (Q.comap includeRight) ⧸ _) b := by
  let : Algebra P (a.Fiber P) := rightAlgebra
  unfold Ideal.Fiber.algEquivAux₂
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  rw [← AlgEquiv.restrictScalars_apply P, ← right_algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, AlgEquiv.commutes]

include N in
open Algebra.TensorProduct in
private theorem coefficient_regular (p : Nat.Primes) (a : Ideal A) [a.IsPrime]
    (r : Ideal P) [r.IsPrime] (hr : r.comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) (hm : ∀ x ∈ U.equations, x ∈ r) :
    let V := Localization.AtPrime r
    let π := (Ideal.Quotient.mk (a.map (algebraMap A V))).comp (algebraMap P V)
    IsWeaklyRegular (V ⧸ a.map (algebraMap A V)) (U.equations.map (fun x => π x ^ p.val)) := by
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : Ideal (a.Fiber P), Q.IsPrime ∧ Q.comap includeRight = r := by
    let e := PrimeSpectrum.preimageEquivFiber A P ⟨a, ‹_›⟩
    refine ⟨(e ⟨⟨r, ‹_›⟩, PrimeSpectrum.ext hr⟩).asIdeal, inferInstance, ?_⟩
    have := congrArg Subtype.val (e.symm_apply_apply ⟨⟨r, ‹_›⟩, PrimeSpectrum.ext hr⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at this
  let r := Q.comap (includeRight : P →ₐ[A] a.Fiber P)
  let V := Localization.AtPrime r
  let := Localization.AtPrime.algebraOfLiesOver a r
  let e := (Ideal.Fiber.localizationAlgEquivQuotient a Q).toRingEquiv
  let inc : P →+* a.Fiber P := includeRight.toRingHom
  let f := (algebraMap (a.Fiber P) (Localization.AtPrime Q)).comp inc
  let π := (Ideal.Quotient.mk (a.map (algebraMap A V))).comp (algebraMap P V)
  have he (x : P) : e (f x) = π x := by
    simp [e, V, r, f, inc, π, Ideal.Fiber.localizationAlgEquivQuotient,
      fibre_equiv_coeff, ← Ideal.Quotient.mk_algebraMap]
  have H := (U.regular p ⟨a, inferInstance⟩ hp hI ⟨Q,hQ⟩ hm).toIsWeaklyRegular
  have hw := flat_map_weak e.toRingHom (RingHom.Flat.of_bijective e.bijective) _ H
  have hb : IsWeaklyRegular (V ⧸ a.map (algebraMap A V)) (U.equations.map π) := by
    rw [List.map_map] at hw
    convert hw using 1
    exact List.map_congr_left (fun x _ => (he x).symm)
  -- Power the sequence in the Noetherian local quotient.
  have : IsNoetherianRing A := N.noetherian
  have : Algebra.FiniteType A P := U.finiteType
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing A P
  let I := a.map (algebraMap A V)
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    dsimp only [I]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal r V, ← hr, IsScalarTower.algebraMap_eq A P V, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  have : Nontrivial (V ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal V).lt_top).ne
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hx : ∀ x ∈ U.equations.map π, x ∈ IsLocalRing.maximalIdeal (V ⧸ I) := by
    rintro _ h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    change algebraMap P V x ∈ (IsLocalRing.maximalIdeal _).comap (Ideal.Quotient.mk I)
    rw [IsLocalRing.maximalIdeal_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal r V]
    exact Ideal.mem_map_of_mem _ (hm x hx)
  simpa only [List.append_nil, List.map_map, Function.comp_def] using
    local_powers p.val p.property.pos (U.equations.map π) [] (by simpa only [List.append_nil] using hb)
      (by simpa only [List.append_nil] using hx)
end

section
private def jetList (k : ℕ) : ℕ → List (Fin k × ℕ)
  | 0 => (List.finRange k).map (fun i => (i,0))
  | m+1 => jetList k m ++ (List.finRange k).map (fun i => (i,m+1))

private theorem mem_jetList {k : ℕ} (j : Fin k × ℕ) (n : ℕ) : j ∈ jetList k n ↔ j.2 ≤ n := by
  rcases j with ⟨i,t⟩
  induction n with
  | zero => simp [jetList, eq_comm]
  | succ n ih =>
    simp [jetList, ih]
    omega

private theorem jetList_induction {k : ℕ} (Q : List (Fin k × ℕ) → Prop) (n : ℕ)
    (h₀ : Q (jetList k 0))
    (hs : ∀ m < n, ∀ i : Fin k, ∀ js, Q js → (∀ j ∈ js, ∀ t < j.2, (j.1,t) ≠ (i,m)) →
      Q (js ++ [(i,m+1)])) : Q (jetList k n) := by
  suffices h : ∀ b ≤ n, Q (jetList k b) from h _ le_rfl
  intro b
  induction b with
  | zero => exact fun _ => h₀
  | succ b ih =>
    intro hb
    have row (ys : List (Fin k)) (hy : ys.Nodup) :
        Q (jetList k b ++ ys.map (fun i => (i,b+1))) := by
      induction ys using List.reverseRecOn with
      | nil => simpa only [List.map_nil, List.append_nil] using ih (by omega)
      | append_singleton ys i ih' =>
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        apply hs b (by omega) i _ (ih' (List.nodup_append'.mp hy).1)
        rintro ⟨v,j⟩ h t ht he
        obtain ⟨hvi,htb⟩ := Prod.mk.inj he
        subst i t
        rcases List.mem_append.mp h with h|h
        · have hh := (mem_jetList (v,j) b).mp h
          change j ≤ b at hh
          exact (Nat.not_lt_of_ge hh) ht
        · obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
          exact (List.nodup_append'.mp hy).2.2 hw (List.mem_singleton.mpr (congrArg Prod.fst eq))
    exact row _ (List.nodup_finRange k)

open MvPolynomial in
private theorem jet_zero_image (p : Nat.Primes) {T : Type*} [CommRing T] (g : Free →+* T)
    (hI : G.I ≤ RingHom.ker ((g.comp C).comp (algebraMap A P))) (hp : (p.val : T) = 0)
    (i : Fin U.equations.length) :
    g (jetEquation N U p (i,0)) = g (C (U.equations.get i)) ^ p.val := by
  let f := (g.comp C).comp (algebraMap A P)
  let k := Ideal.Quotient.lift G.I f hI
  have hd : f (N.d p) = 0 := (congrArg k (N.residue p)).trans ((map_natCast k _).trans hp)
  change g (-(C (algebraMap A P (N.d p)) * X (i,0) - C (L.lambda.adams p.val (U.equations.get i)))) = _
  rw [adams_eq_pow_add_delta L.lambda L.special, map_neg, map_sub, map_mul,
    show g (C (algebraMap A P (N.d p))) = 0 from hd, zero_mul, zero_sub, neg_neg, map_add,
    map_pow, map_mul, map_natCast, map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]
end

section
open MvPolynomial
private theorem jet_mem_prime (p : Nat.Primes) (q : PrimeSpectrum (U.formalFactor N p)) (j : Vars) :
    jetEquation N U p j ∈ q.asIdeal.comap (factorMk N U p).toRingHom := by
  let := (U.freeDelta_exists p).exists.choose
  let J := DeltaRing.deltaStabilization p.val (factorRelations N U p)
  have h : (DeltaRing.delta p.val)^[j.2] (divisionRelation N U p j.1) ∈ J :=
    DeltaRing.iterate_delta_mem_deltaStabilization (p := p.val) (Ideal.subset_span (Set.mem_range_self j.1)) _
  have hj : jetEquation N U p j ∈ J := by
    unfold jetEquation
    split_ifs
    · exact J.neg_mem h
    · exact h
  change Ideal.Quotient.mk J (jetEquation N U p j) ∈ q.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj]
  exact q.asIdeal.zero_mem

private theorem zero_fibre_regular (p : Nat.Primes) (s : Finset Vars)
    (z : Ideal (MvPolynomial s P)) [z.IsPrime]
    (a : Ideal A) [a.IsPrime] (ha : (z.comap C).comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a)
    (hz : ∀ i, truncateVars s (jetEquation N U p (i,0)) ∈ z) :
    let B := MvPolynomial s P
    let W := Localization.AtPrime z
    let l := algebraMap B W
    let I := a.map ((C : P →+* B).comp (algebraMap A P))
    let π := (Ideal.Quotient.mk (I.map l)).comp l
    let r := fun j => truncateVars s (jetEquation N U p j)
    RingTheory.Sequence.IsWeaklyRegular (W ⧸ I.map l) (((jetList U.equations.length 0).map r).map π) := by
  intro B W l I π r
  let zP := z.comap (C : P →+* B)
  let V := Localization.AtPrime zP
  let I₀ := a.map (algebraMap A V)
  let c := Localization.localRingHom zP z (C : P →+* B) rfl
  have hc (x : P) : c (algebraMap P V x) = l (C x) := Localization.localRingHom_to_map ..
  have he : I₀.map c = I.map l := by
    dsimp only [I₀, I]
    rw [Ideal.map_map, Ideal.map_map]
    apply congrArg (fun f => a.map f)
    exact RingHom.ext fun x => (congrArg c (IsScalarTower.algebraMap_apply A P V x)).trans (hc _)
  let g := Ideal.quotientMap (I.map l) c (Ideal.map_le_iff_le_comap.mp he.le)
  have cflat : c.Flat := RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat P B)) z zP rfl
  have hg := flat_quotient_compare c cflat I₀ he
  have coeff (x : P) : truncateVars s (C x) = C x := (truncateVars s).commutes x
  let b := (Ideal.Quotient.mk z).comp (truncateVars (P := P) s).toRingHom
  have bz (x : A) (hx : x ∈ a) : b (C (algebraMap A P x)) = 0 := by
    change Ideal.Quotient.mk z (truncateVars s (C _)) = 0
    rw [coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ (z.comap C).comap (algebraMap A P) from ha.symm ▸ hx)
  have bp : (p.val : B ⧸ z) = 0 := by simpa only [map_natCast] using bz _ hp
  have hm (x : P) (hx : x ∈ U.equations) : x ∈ zP := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    have h := jet_zero_image N U p b (fun x hx => bz x (hI hx)) bp i
    have hh : b (C (U.equations.get i)) ^ p.val = 0 := h.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hz i))
    have h' := eq_zero_of_pow_eq_zero hh
    change Ideal.Quotient.mk z (truncateVars s (C _)) = 0 at h'
    change C (U.equations.get i) ∈ z
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((congrArg (Ideal.Quotient.mk z) (coeff _)).symm.trans h')
  have hw := flat_map_weak g hg _ (coefficient_regular N U p a zP ha hp hI hm)
  let γ := π.comp (truncateVars (P := P) s).toRingHom
  have γa (x : A) (hx : x ∈ a) : γ (C (algebraMap A P x)) = 0 := by
    change Ideal.Quotient.mk _ (l (truncateVars s (C _))) = 0
    rw [coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem l (Ideal.mem_map_of_mem _ hx))
  have γp : (p.val : W ⧸ I.map l) = 0 := by simpa only [map_natCast] using γa _ hp
  have hpow (i : Fin U.equations.length) :
      π (r (i,0)) = g ((Ideal.Quotient.mk I₀ (algebraMap P V (U.equations.get i))) ^ p.val) := by
    change γ (jetEquation N U p (i,0)) = _
    rw [jet_zero_image N U p γ (fun x hx => γa x (hI hx)) γp i, map_pow]
    apply congrArg (· ^ p.val)
    change Ideal.Quotient.mk _ (l (truncateVars s (C _))) = Ideal.Quotient.mk _ (c (algebraMap P V _))
    rw [coeff, hc]
  rw [jetList, List.map_map, List.map_map, ← List.ofFn_id, List.map_ofFn]
  rw [List.map_map, ← List.ofFn_getElem_eq_map] at hw
  convert hw using 1
  exact congrArg List.ofFn (funext hpow)
end

section
open MvPolynomial

private theorem finite_model_relations (p : Nat.Primes) (n : ℕ) :
    letI := (U.freeDelta_exists p).exists.choose
    Ideal.ofList ((jetList U.equations.length n).map (jetEquation N U p)) =
      orderRelations (q := p.val) (divisionRelation N U p) n := by
  let := (U.freeDelta_exists p).exists.choose
  let js := jetList U.equations.length n
  let d := DeltaRing.delta p.val (A := Free)
  let r := divisionRelation N U p
  let J := Ideal.ofList (js.map (jetEquation N U p))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x hx
    obtain ⟨⟨i,t⟩,hj,rfl⟩ := List.mem_map.mp (show x ∈ js.map _ from hx)
    have h : d^[t] (r i) ∈ orderRelations (q := p.val) r n :=
      Ideal.subset_span ⟨i,t,(mem_jetList (i,t) n).mp hj,rfl⟩
    unfold jetEquation
    split_ifs
    · exact (orderRelations (q := p.val) r n).neg_mem h
    · exact h
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,t,ht,rfl⟩
    have h : jetEquation N U p (i,t) ∈ J := Ideal.subset_span
      (show jetEquation N U p (i,t) ∈ js.map _ from List.mem_map.mpr ⟨(i,t),(mem_jetList _ _).mpr ht,rfl⟩)
    unfold jetEquation at h
    split_ifs at h
    · exact (Submodule.neg_mem_iff _).mp h
    · exact h

private theorem flat_jet_model (p : Nat.Primes) (n : ℕ) (s : Finset Vars)
    (hzs : ∀ j ∈ jetList U.equations.length n, j ∈ s)
    (z : Ideal (MvPolynomial s P)) [z.IsPrime]
    (hz : ∀ j ∈ jetList U.equations.length n, truncateVars s (jetEquation N U p j) ∈ z)
    (a : Ideal A) [a.IsPrime] (ha : (z.comap C).comap (algebraMap A P) = a)
    (hp : (p.val : A) ∈ a) (hI : G.I ≤ a) :
    let B := MvPolynomial s P
    let W := Localization.AtPrime z
    let l := algebraMap B W
    let r := fun j => truncateVars s (jetEquation N U p j)
    ((Ideal.Quotient.mk ((Ideal.ofList ((jetList U.equations.length n).map r)).map l)).comp
      (algebraMap A W)).Flat := by
  intro B W l r
  have : IsNoetherianRing A := N.noetherian
  have : Algebra.FiniteType A P := U.finiteType
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing A P
  have : Module.Flat A P := U.flat
  have : Module.Flat A B := Module.Flat.trans A P B
  let I := a.map ((C : P →+* B).comp (algebraMap A P))
  let π := (Ideal.Quotient.mk (I.map l)).comp l
  let test (js : List Vars) := RingTheory.Sequence.IsWeaklyRegular (W ⧸ I.map l) ((js.map r).map π)
  have h := jetList_induction test n
    (zero_fibre_regular N U p s z a ha hp hI (fun i => hz _ ((mem_jetList (i,0) n).mpr (Nat.zero_le _))))
    (by
      intro m hm i js hprev hbefore
      have hr := monic_after_prefix N U p s a hp hI js i m
        (hzs _ ((mem_jetList (i,m) n).mpr hm.le)) hbefore
      have h := append_on_fibre l (RingHom.flat_algebraMap_iff.mpr inferInstance) I (js.map r)
        (r (i,m+1)) hprev hr
      simpa only [test, List.map_append, List.map_singleton] using h)
  apply finite_model_flat z _ (by
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hz j hj)
  have hideal : I.map l = (z.comap (algebraMap A B)).map (algebraMap A W) := by
    rw [show z.comap (algebraMap A B) = a from ha]
    dsimp only [I]
    rw [Ideal.map_map]
    rfl
  rw [← hideal]
  exact h

/-- Descend the finite list to a polynomial ring on a finite set of variables.
Renaming into the full polynomial ring is flat, also after localization and quotient. -/
private theorem flat_jet_localization (p : Nat.Primes) (n : ℕ) (z : Ideal Free) [z.IsPrime]
    (hz : ∀ j, jetEquation N U p j ∈ z)
    (hp : (p.val : A) ∈ (z.comap C).comap (algebraMap A P))
    (hI : G.I ≤ (z.comap C).comap (algebraMap A P)) :
    letI := (U.freeDelta_exists p).exists.choose
    let l := algebraMap Free (Localization.AtPrime z)
    ((Ideal.Quotient.mk ((orderRelations (q := p.val) (divisionRelation N U p) n).map l)).comp
      (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat := by
  classical
  let := (U.freeDelta_exists p).exists.choose
  let l := algebraMap Free (Localization.AtPrime z)
  let js := jetList U.equations.length n
  let raw := jetEquation N U p
  let s := js.toFinset ∪ js.toFinset.biUnion (fun j => (raw j).vars)
  let B := MvPolynomial s P
  let ρ : B →ₐ[P] Free := rename Subtype.val
  let r (j : Vars) := truncateVars s (raw j)
  have liftEq (j : Vars) (hj : j ∈ js) : ρ (r j) = raw j := by
    apply rename_truncateVars
    exact (Finset.subset_biUnion_of_mem (fun j => (raw j).vars) (List.mem_toFinset.mpr hj)).trans
      (Finset.subset_union_right (s₁ := js.toFinset) (s₂ := js.toFinset.biUnion (fun j => (raw j).vars)))
  let z₀ := z.comap ρ.toRingHom
  let W := Localization.AtPrime z₀
  let l₀ := algebraMap B W
  let a := (z.comap C).comap (algebraMap A P)
  have ha : (z₀.comap C).comap (algebraMap A P) = a := by
    apply Ideal.ext
    intro x
    change ρ (C _) ∈ z ↔ C _ ∈ z
    rw [show ∀ y : P, ρ (C y) = C y from ρ.commutes]
  have hf := flat_jet_model N U p n s (fun j hj => Finset.mem_union_left _ (List.mem_toFinset.mpr hj))
    z₀ (fun j hj => show ρ (r j) ∈ z from liftEq j hj ▸ hz j) a ha hp hI
  let g := Localization.localRingHom z₀ z ρ.toRingHom rfl
  have hg : g.Flat := RingHom.Flat.localRingHom (MvPolynomial.flat_rename Subtype.val_injective) _ _ rfl
  let I := (Ideal.ofList (js.map r)).map l₀
  let J := (orderRelations (q := p.val) (divisionRelation N U p) n).map l
  have he : I.map g = J := by
    dsimp only [I,J]
    rw [Ideal.map_map, ← finite_model_relations N U p n, Ideal.map_ofList, Ideal.map_ofList,
      List.map_map, List.map_map]
    apply congrArg Ideal.ofList
    apply List.map_congr_left
    intro j hj
    exact (Localization.localRingHom_to_map z₀ z ρ.toRingHom rfl (r j)).trans (congrArg l (liftEq j hj))
  let k := Ideal.quotientMap J g (Ideal.map_le_iff_le_comap.mp he.le)
  have hmap : k.comp ((Ideal.Quotient.mk I).comp (algebraMap A W)) =
      (Ideal.Quotient.mk J).comp (l.comp ((algebraMap P Free).comp (algebraMap A P))) := by
    apply RingHom.ext
    intro x
    apply congrArg (Ideal.Quotient.mk J)
    exact (Localization.localRingHom_to_map z₀ z ρ.toRingHom rfl (C (algebraMap A P x))).trans
      (congrArg l (ρ.commutes _))
  change ((Ideal.Quotient.mk J).comp (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat
  rw [← hmap]
  exact hf.comp (flat_quotient_compare g hg I he)
end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. At a prime of the formal factor over V(p,I), imposing the
division equations through order n on the localized polynomial ring gives a flat A-module.
The variables of higher order are free. The fibre calculation in (2.1.4) concerns this
finite list of relations. -/
private theorem finiteDivision_flatAt (p : Nat.Primes) (q : PrimeSpectrum (U.formalFactor N p))
    (n : ℕ) :
    letI := (U.freeDelta_exists p).exists.choose
    let z := q.asIdeal.comap (factorMk N U p).toRingHom
    let W := Localization.AtPrime z
    let l := algebraMap Free W
    let c := (algebraMap P (U.formalFactor N p)).comp (algebraMap A P)
    (p.val : A) ∈ q.asIdeal.comap c → G.I ≤ q.asIdeal.comap c →
      ((Ideal.Quotient.mk ((orderRelations (q := p.val) (divisionRelation N U p) n).map l)).comp
        (l.comp ((algebraMap P Free).comp (algebraMap A P)))).Flat := by
  let := (U.freeDelta_exists p).exists.choose
  let z := q.asIdeal.comap (factorMk N U p).toRingHom
  dsimp only
  intro hp hI
  exact flat_jet_localization N U p n z (jet_mem_prime N U p q) hp hI

private theorem formalFactor_flatAt_closedFiber (p : Nat.Primes) (q : PrimeSpectrum (U.formalFactor N p)) :
    let c := (algebraMap P (U.formalFactor N p)).comp (algebraMap A P)
    (p.val : A) ∈ q.asIdeal.comap c → G.I ≤ q.asIdeal.comap c →
      ((algebraMap _ (Localization.AtPrime q.asIdeal)).comp c).Flat := by
  let := (U.freeDelta_exists p).exists.choose
  dsimp only
  intro hp hI
  exact flat_localized_stabilization ((algebraMap P Free).comp (algebraMap A P)) p.val
    (divisionRelation N U p) q (fun n => finiteDivision_flatAt N U p q n hp hI)

private def quotientEval {B C : Type*} [CommRing B] [CommRing C] [Algebra P B] [Algebra P C]
    (J : Ideal P) (f : B →ₐ[P] C) :
    (B ⧸ J.map (algebraMap P B)) →ₐ[P] (C ⧸ J.map (algebraMap P C)) :=
  Ideal.quotientMapₐ _ f (Ideal.map_le_iff_le_comap.mp (by
    show (J.map (algebraMap P B)).map f.toRingHom ≤ J.map (algebraMap P C)
    exact ((Ideal.map_map (algebraMap P B) f.toRingHom).trans
      (congrArg (fun g : P →+* C => J.map g) f.comp_algebraMap)).le))

private theorem quotientEval_bijective {B C : Type*} [CommRing B] [CommRing C]
    [Algebra P B] [Algebra P C] (J : Ideal P) (f : B →ₐ[P] C)
    (hf : Function.Surjective f) (hk : RingHom.ker f.toRingHom ≤ J.map (algebraMap P B)) :
    Function.Bijective (quotientEval J f) := by
  have he : (J.map (algebraMap P C)).comap f.toRingHom = J.map (algebraMap P B) := by
    have hm : (J.map (algebraMap P B)).map f.toRingHom = J.map (algebraMap P C) := by
      exact (Ideal.map_map (algebraMap P B) f.toRingHom).trans
        (congrArg (fun g : P →+* C => J.map g) f.comp_algebraMap)
    calc (J.map (algebraMap P C)).comap f.toRingHom =
        ((J.map (algebraMap P B)).map f.toRingHom).comap f.toRingHom :=
          congrArg (Ideal.comap f.toRingHom) hm.symm
      _ = J.map (algebraMap P B) ⊔ RingHom.ker f.toRingHom :=
        Ideal.comap_map_of_surjective f.toRingHom hf _
      _ = J.map (algebraMap P B) := sup_eq_left.mpr hk
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [← he]
    apply Ideal.mem_comap.mpr
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hxy
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

private theorem flat_localRingHom_iff {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (q : Ideal T) [q.IsPrime] :
    (Localization.localRingHom _ q f rfl).Flat ↔
      ((algebraMap T (Localization.AtPrime q)).comp f).Flat := by
  let m := q.comap f
  let V := Localization.AtPrime q
  let l := Localization.localRingHom m q f rfl
  let := ((algebraMap T V).comp f).toAlgebra
  let := l.toAlgebra
  have : IsScalarTower S (Localization.AtPrime m) V :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext (fun x =>
      (Localization.localRingHom_to_map m q f rfl x).symm))
  exact Module.flat_iff_of_isLocalization (S := Localization.AtPrime m) (M := V) (p := m.primeCompl)

private theorem localRingHom_bijective_of_lift {C B : Type*} [CommRing C] [CommRing B]
    (f : C →+* B) (Q : Ideal B) [Q.IsPrime] (r : B →+* Localization.AtPrime (Q.comap f))
    (hr : ∀ x, r (f x) = algebraMap _ _ x)
    (hs : ∀ x, Localization.localRingHom _ Q f rfl (r x) = algebraMap _ _ x) :
    Function.Bijective (Localization.localRingHom _ Q f rfl) := by
  let j := Localization.localRingHom _ Q f rfl
  have hu (s : Q.primeCompl) : IsUnit (r s) := isUnit_of_map_unit j _ <|
    (hs s).symm ▸ IsLocalization.map_units (Localization.AtPrime Q) s
  let k := IsLocalization.lift (S := Localization.AtPrime Q) hu
  have hk (x : B) : k (algebraMap _ _ x) = r x := IsLocalization.lift_eq hu x
  have hkj : k.comp j = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Q.comap f).primeCompl
    exact RingHom.ext fun x => (congrArg k (Localization.localRingHom_to_map _ Q f rfl x)).trans
      ((hk _).trans (hr x))
  have hjk : j.comp k = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    exact RingHom.ext fun x => (congrArg j (hk x)).trans (hs x)
  exact ⟨(show Function.LeftInverse k j from RingHom.congr_fun hkj).injective,
    (show Function.RightInverse k j from RingHom.congr_fun hjk).surjective⟩

private theorem primeDenoms_units_of_base {T : Type*} [CommRing T] [Algebra P T] (ℓ : Nat.Primes)
    (hu : ∀ s ∈ N.primeDenoms A ℓ, IsUnit (algebraMap P T (algebraMap A P s))) :
    ∀ s : N.primeDenoms P ℓ, IsUnit (algebraMap P T s.val) := by
  have hle : N.primeDenoms P ℓ ≤ (IsUnit.submonoid T).comap (algebraMap P T) := by
    refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
    · simpa only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, map_natCast] using
        hu (ℓ.val : A) ((le_sup_left : Submonoid.powers _ ≤ N.primeDenoms A ℓ)
          (Submonoid.mem_powers _))
    · rintro _ ⟨j, rfl⟩
      exact hu _ ((le_sup_right : Submonoid.closure _ ≤ N.primeDenoms A ℓ)
        (Submonoid.subset_closure ⟨j, rfl⟩))
  exact fun s => hle s.property

private theorem formalFactor_flatAt (p : Nat.Primes) (q : PrimeSpectrum (U.formalFactor N p)) :
    let c := (algebraMap P (U.formalFactor N p)).comp (algebraMap A P)
    G.I ≤ q.asIdeal.comap c → ((algebraMap _ (Localization.AtPrime q.asIdeal)).comp c).Flat := by
  let C := U.formalFactor N p
  let f := algebraMap P C
  let c := f.comp (algebraMap A P)
  let V := Localization.AtPrime q.asIdeal
  let z := q.asIdeal.comap f
  let T := Localization.AtPrime z
  let j := Localization.localRingHom z q.asIdeal f rfl
  change G.I ≤ q.asIdeal.comap c → _
  intro hI
  by_cases hp : (p.val : A) ∈ q.asIdeal.comap c
  · exact formalFactor_flatAt_closedFiber N U p q hp hI
  have hs := primeDenoms_outside N (PrimeSpectrum.comap c q) hI p hp
  have hu (s : N.primeDenoms P p) : IsUnit (algebraMap P T s.val) :=
    primeDenoms_units_of_base N p (fun a ha => IsLocalization.map_units T
      (⟨algebraMap A P a, hs ha⟩ : z.primeCompl)) s
  let r := (({ toRingHom := IsLocalization.lift hu
               commutes' := IsLocalization.lift_eq hu } :
    Localization (N.primeDenoms P p) →ₐ[P] T).comp (factorEval_toLocalization N U p).choose)
  let j' : T →ₐ[P] V :=
    { toRingHom := j
      commutes' := fun a => (Localization.localRingHom_to_map z q.asIdeal f rfl a).trans
        (IsScalarTower.algebraMap_apply P C V a).symm }
  have hv (s : N.primeDenoms P p) : IsUnit (algebraMap P V s.val) :=
    j'.commutes s.val ▸ (hu s).map j'.toMonoidHom
  have hr := factorHom_ext_of_units N U p hv (j'.comp r) (IsScalarTower.toAlgHom P C V)
  have hj := localRingHom_bijective_of_lift f q.asIdeal r.toRingHom r.commutes
    (fun x => DFunLike.congr_fun hr x)
  have hf : (algebraMap P T).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat T z.primeCompl)
  have he : (algebraMap C V).comp c = j.comp ((algebraMap P T).comp (algebraMap A P)) :=
    RingHom.ext fun x => (Localization.localRingHom_to_map z q.asIdeal f rfl _).symm
  exact he ▸ (((RingHom.flat_algebraMap_iff.mpr U.flat).comp hf).comp
    (RingHom.Flat.of_bijective hj))

private theorem formalTensor_flatAt (Q : PrimeSpectrum (U.formalTensor N)) :
    let c := (algebraMap P (U.formalTensor N)).comp (algebraMap A P)
    G.I ≤ Q.asIdeal.comap c → ((algebraMap _ (Localization.AtPrime Q.asIdeal)).comp c).Flat := by
  classical
  let B := U.formalTensor N
  let c := (algebraMap P B).comp (algebraMap A P)
  change G.I ≤ Q.asIdeal.comap c → _
  intro hQ
  obtain ⟨p, hp⟩ := exists_primeDenoms_outside N (PrimeSpectrum.comap c Q) hQ
  let C := U.formalFactor N p
  let ι : C →ₐ[P] B := (Sigma.ι (U.formalFactor N) p).hom
  let q := PrimeSpectrum.comap ι.toRingHom Q
  let T := Localization.AtPrime q.asIdeal
  let V := Localization.AtPrime Q.asIdeal
  let j := Localization.localRingHom q.asIdeal Q.asIdeal ι.toRingHom rfl
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : (Q.asIdeal.comap ι.toRingHom).IsPrime := q.isPrime
  have : IsLocalHom j := Localization.isLocalHom_localRingHom q.asIdeal Q.asIdeal ι.toRingHom rfl
  have hι (a : P) : ι (algebraMap P C a) = algebraMap P B a := ι.commutes a
  let j' : T →ₐ[P] V :=
    { toRingHom := j
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply P C T, IsScalarTower.algebraMap_apply P B V]
        exact (Localization.localRingHom_to_map q.asIdeal Q.asIdeal ι.toRingHom rfl _).trans
          (congrArg (algebraMap B V) (hι _)) }
  have hbase (ℓ : Nat.Primes) (hn : ℓ ≠ p) (s : A) (hs : s ∈ N.primeDenoms A ℓ) :
      IsUnit (algebraMap P V (algebraMap A P s)) := by
    rw [IsScalarTower.algebraMap_apply P B V]
    exact IsLocalization.map_units V (⟨_, hp ℓ hn s hs⟩ : Q.asIdeal.primeCompl)
  have hu (ℓ : Nat.Primes) (hn : ℓ ≠ p) (s : N.primeDenoms P ℓ) :
      IsUnit (algebraMap P T s.val) := by
    apply isUnit_of_map_unit j
    change IsUnit (j' (algebraMap P T s.val))
    rw [j'.commutes]
    exact primeDenoms_units_of_base N ℓ (hbase ℓ hn) s
  let m (ℓ : Nat.Primes) : U.formalFactor N ℓ ⟶ CommAlgCat.of P T :=
    if h : ℓ = p then eqToHom (congrArg (U.formalFactor N) h) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T)
    else CommAlgCat.ofHom
      (({ toRingHom := IsLocalization.lift (hu ℓ h)
          commutes' := IsLocalization.lift_eq (hu ℓ h) } :
          Localization (N.primeDenoms P ℓ) →ₐ[P] T).comp
        (factorEval_toLocalization N U ℓ).choose)
  let r := (Sigma.desc m).hom
  have hr (x : C) : r (ι x) = algebraMap C T x := by
    have hm := Sigma.ι_comp_desc m p
    have hpos : m p = eqToHom (congrArg (U.formalFactor N) (show p = p from rfl)) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T) := dite_eq_left (c := p = p) rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm.trans
      (hpos.trans (Category.id_comp (CommAlgCat.ofHom (IsScalarTower.toAlgHom P C T)))))) x
  have hs : (CommAlgCat.ofHom (j'.comp r) : B ⟶ CommAlgCat.of P V) =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom P B V) := by
    apply Sigma.hom_ext
    intro ℓ
    apply CommAlgCat.hom_ext
    by_cases h : ℓ = p
    · subst ℓ
      exact AlgHom.ext fun x => (congrArg j (hr x)).trans
        (Localization.localRingHom_to_map q.asIdeal Q.asIdeal ι.toRingHom rfl x)
    · exact factorHom_ext_of_units N U ℓ (primeDenoms_units_of_base N ℓ (hbase ℓ h)) _ _
  have hj : Function.Bijective j := localRingHom_bijective_of_lift ι.toRingHom Q.asIdeal
    r.toRingHom hr (fun x => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hs) x)
  let d := (algebraMap P C).comp (algebraMap A P)
  have hd : G.I ≤ q.asIdeal.comap d := fun a ha =>
    show ι (algebraMap P C (algebraMap A P a)) ∈ Q.asIdeal from hι _ ▸ hQ ha
  have he : (algebraMap B V).comp c = j.comp ((algebraMap C T).comp d) := by
    ext a
    exact ((Localization.localRingHom_to_map q.asIdeal Q.asIdeal ι.toRingHom rfl (d a)).trans
      (congrArg (algebraMap B V) (hι _))).symm
  rw [he]
  exact (formalFactor_flatAt N U p q hd).comp (.of_bijective hj)

private theorem evaluation_ker_local (Q : PrimeSpectrum (U.formalTensor N))
    (hQ : G.I ≤ Q.asIdeal.comap ((algebraMap P _).comp (algebraMap A P))) :
    RingHom.ker (U.evaluation N).toRingHom ≤
      RingHom.ker (algebraMap _ (Localization.AtPrime Q.asIdeal)) := by
  let B := U.formalTensor N
  let T := Localization.AtPrime Q.asIdeal
  let c := ((algebraMap B T).comp (algebraMap P B)).comp (algebraMap A P)
  have hf : c.Flat := formalTensor_flatAt N U Q hQ
  let := c.toAlgebra
  have : Module.Flat A T := hf
  intro x hx
  obtain ⟨s, hs⟩ := evaluation_ker_torsion N U (RingHom.mem_ker.mp hx)
  have hreg : IsSMulRegular T (algebraMap A T s.val) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N s.property)).isSMulRegular.of_flat
  apply (show IsLeftRegular (c s.val) from hreg).mul_left_eq_zero_iff.mp
  exact ((map_mul (algebraMap B T) _ _).symm.trans
    ((congrArg (algebraMap B T) hs).trans (map_zero _)))

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Evaluation modulo I^b is an isomorphism, with
the indicated map on all representatives. -/
theorem evaluation_mod_I (b : ℕ+) :
    let IP := G.I.map (algebraMap A P)
    let IU := IP.map (algebraMap P (U.formalTensor N))
    ∃ e : (U.formalTensor N ⧸ IU ^ b.val) ≃+* (F ⧸ (N.fractionIdeal L U.K) ^ b.val),
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (U.evaluation N x) := by
  let B := U.formalTensor N
  let J := (G.I.map (algebraMap A P)) ^ b.val
  let k := J.map (algebraMap P B)
  have hk : RingHom.ker (U.evaluation N).toRingHom ≤ k := by
    apply le_trans _ (Ideal.iInf_ker_le k)
    refine le_iInf fun q => le_iInf fun hq => le_iInf fun hle => ?_
    apply evaluation_ker_local N U ⟨q, hq⟩
    intro a ha
    apply hq.mem_of_pow_mem b.val
    change (algebraMap P B (algebraMap A P a)) ^ b.val ∈ q
    simpa only [map_pow] using hle (Ideal.mem_map_of_mem (algebraMap P B)
      (Ideal.pow_mem_pow (Ideal.mem_map_of_mem (algebraMap A P) ha) b.val))
  let e := RingEquiv.ofBijective (quotientEval J (U.evaluation N)).toRingHom
    (quotientEval_bijective J _ (U.evaluation_surjective N) hk)
  exact ⟨(Ideal.quotEquivOfEq (Ideal.map_pow _ _ _).symm).trans
    (e.trans (Ideal.quotEquivOfEq (Ideal.map_pow _ _ _))), fun _ => rfl⟩

section

private theorem factorEval_inclusion (p : Nat.Primes)
    (g : U.formalFactor N p →ₐ[P] Localization (N.primeDenoms P p))
    (hg : g.comp (factorMk N U p) = MvPolynomial.aeval (fractionVariables N U p))
    (x : U.formalFactor N p) :
    (((U.factorEval_exists N p).exists.choose) x).val = N.includeLocalization p (g x) := by
  obtain ⟨z, rfl⟩ := factorMk_surjective N U p x
  exact (DFunLike.congr_fun (factorEval_polynomial N U p) z).trans
    (congrArg (N.includeLocalization p) (DFunLike.congr_fun hg z).symm)

private def primeIdeal (G : GlobalPrism A) (p : Nat.Primes) : Ideal A :=
  Ideal.span {(p.val : A)} ⊔ G.I

private def primeLevel (P : Type v) [CommRing P] [Algebra A P] (G : GlobalPrism A)
    (p : Nat.Primes) (b : ℕ+) : Ideal P :=
  (primeIdeal G p ^ b.val).map (algebraMap A P)

private theorem other_prime_units {B : Type*} [CommRing B] [Algebra P B]
    (p ℓ : Nat.Primes) (b : ℕ+) (hne : p ≠ ℓ) :
    let C := B ⧸ (primeLevel P G p b).map (algebraMap P B)
    ∀ s : N.primeDenoms P ℓ, IsUnit (algebraMap P C s.val) := by
  let C := B ⧸ (primeLevel P G p b).map (algebraMap P B)
  let q := (algebraMap P C).comp (algebraMap A P)
  have hq : ∀ a ∈ primeIdeal G p ^ b.val, q a = 0 := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (algebraMap P B) (Ideal.mem_map_of_mem (algebraMap A P) ha))
  let Q := Ideal.Quotient.lift _ q hq
  have hℓ : IsUnit (algebraMap P C (ℓ.val : P)) := by
    have hu := (N.prime_unit_mod p ℓ hne b).map Q
    have he : Q (ℓ.val : A ⧸ primeIdeal G p ^ b.val) = algebraMap P C (ℓ.val : P) := by
      rw [map_natCast, map_natCast]
    exact he ▸ hu
  have hd (j : ℕ) : IsUnit (algebraMap P C (algebraMap A P (N.denom ℓ j))) :=
    (N.denom_unit_mod p ℓ hne j b).map Q
  have hle : N.primeDenoms P ℓ ≤ (IsUnit.submonoid C).comap (algebraMap P C) := by
    rw [Normalization.primeDenoms]
    apply sup_le
    · rintro _ ⟨n, rfl⟩
      show IsUnit (algebraMap P C ((ℓ.val : P) ^ n))
      rw [map_pow]
      exact hℓ.pow n
    · apply Submonoid.closure_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hd j
  exact fun s => hle s.property

private theorem factorEval_localized_reduction (p ℓ : Nat.Primes) (b : ℕ+)
    (g : U.formalFactor N ℓ →ₐ[P] Localization (N.primeDenoms P ℓ))
    (hg : g.comp (factorMk N U ℓ) = MvPolynomial.aeval (fractionVariables N U ℓ))
    (k : Localization (N.primeDenoms P ℓ) →ₐ[P] (F ⧸ (primeLevel P G p b).map (algebraMap P F)))
    (x : U.formalFactor N ℓ) :
    k (g x) = Ideal.Quotient.mk _ (((U.factorEval_exists N ℓ).exists.choose) x) := by
  let f := (U.factorEval_exists N ℓ).exists.choose
  let Q := F ⧸ (primeLevel P G p b).map (algebraMap P F)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (N.primeDenoms P ℓ) (g x)
  have h₁ : algebraMap P Q s.val * k (g x) = algebraMap P Q a := by
    have he := congrArg k hs
    simpa only [map_mul, k.commutes, mul_comm] using he
  have h₂ : algebraMap P F s.val * f x = algebraMap P F a := by
    apply Subtype.ext
    show algebraMap P (Localization (N.allDenoms P)) s.val * (f x).val =
      algebraMap P (Localization (N.allDenoms P)) a
    rw [factorEval_inclusion N U ℓ g hg]
    have he : algebraMap P (Localization (N.allDenoms P)) s.val *
        includePrimeAlgHom N ℓ (g x) = algebraMap P (Localization (N.allDenoms P)) a := by
      simpa only [map_mul, AlgHom.commutes, mul_comm] using
        congrArg (includePrimeAlgHom N ℓ) hs
    exact he
  have hu : IsUnit (algebraMap P Q s.val) :=
    k.commutes s.val ▸ (IsLocalization.map_units (Localization (N.primeDenoms P ℓ)) s).map k
  have h₂' := congrArg (Ideal.Quotient.mk ((primeLevel P G p b).map (algebraMap P F))) h₂
  rw [map_mul, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap] at h₂'
  exact hu.mul_left_cancel (h₁.trans h₂'.symm)

private theorem evaluation_ker_le_primeLevel (p : Nat.Primes) (b : ℕ+) :
    RingHom.ker (U.evaluation N).toRingHom ≤
      (primeLevel P G p b).map (algebraMap P (U.formalTensor N)) := by
  let J := primeLevel P G p b
  let B := U.formalTensor N
  obtain ⟨e, he⟩ := U.evaluation_mod_I N b
  intro x hx
  have hzero := (he x).trans (congrArg (Ideal.Quotient.mk _) (RingHom.mem_ker.mp hx))
  have hIx : x ∈ ((G.I.map (algebraMap A P)).map (algebraMap P B)) ^ b.val :=
    Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hzero.trans (map_zero e).symm))
  have hi : G.I ^ b.val ≤ (Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val :=
    pow_le_pow_left' le_sup_right _
  have hle : ((G.I.map (algebraMap A P)).map (algebraMap P B)) ^ b.val ≤
      J.map (algebraMap P B) := by
    rw [← Ideal.map_pow, ← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.map_mono hi)
  exact hle hIx

private theorem primeLevel_coproduct (p : Nat.Primes) (b : ℕ+) :
    let J := primeLevel P G p b
    let B := U.formalTensor N
    let C := U.formalFactor N p
    let QB := B ⧸ J.map (algebraMap P B)
    let QC := C ⧸ J.map (algebraMap P C)
    let f := (U.factorEval_exists N p).exists.choose
    ∃ r : QB →ₐ[P] QC,
      (∀ x : C, r (Ideal.Quotient.mk _ ((Sigma.ι (U.formalFactor N) p).hom x)) =
        Ideal.Quotient.mk _ x) ∧
      ∀ x : QB, quotientEval J f (r x) = quotientEval J (U.evaluation N) x := by
  classical
  let J := primeLevel P G p b
  let B := U.formalTensor N
  let C := U.formalFactor N p
  let QB := B ⧸ J.map (algebraMap P B)
  let QC := C ⧸ J.map (algebraMap P C)
  let QF := F ⧸ J.map (algebraMap P F)
  let f := (U.factorEval_exists N p).exists.choose
  let eB := quotientEval J (U.evaluation N)
  let eC := quotientEval J f
  choose g hg using factorEval_toLocalization N U
  let k (ℓ : Nat.Primes) (hne : p ≠ ℓ) : Localization (N.primeDenoms P ℓ) →ₐ[P] QC :=
    { toRingHom := IsLocalization.lift (other_prime_units (B := C) N p ℓ b hne)
      commutes' := fun x => IsLocalization.lift_eq (other_prime_units (B := C) N p ℓ b hne) x }
  let qC : C →ₐ[P] QC := Ideal.Quotient.mkₐ P (J.map (algebraMap P C))
  let atPrime (ℓ : Nat.Primes) : U.formalFactor N ℓ ⟶ CommAlgCat.of P QC :=
    if h : ℓ = p then eqToHom (congrArg (U.formalFactor N) h) ≫ CommAlgCat.ofHom qC
    else CommAlgCat.ofHom ((k ℓ (Ne.symm h)).comp (g ℓ))
  let m := Sigma.desc atPrime
  have hm (ℓ : Nat.Primes) : Sigma.ι (U.formalFactor N) ℓ ≫ m = atPrime ℓ :=
    Sigma.ι_comp_desc _ ℓ
  let toC : B →ₐ[P] QC := m.hom
  let r : QB →ₐ[P] QC := Ideal.Quotient.liftₐ _ toC (by
    intro x hx
    apply RingHom.mem_ker.mp
    refine Ideal.map_le_iff_le_comap.mpr ?_ hx
    intro a ha
    apply RingHom.mem_ker.mpr
    show toC (algebraMap P B a) = 0
    rw [AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap P C) ha))
  have hrx (x : C) : m.hom ((Sigma.ι (U.formalFactor N) p).hom x) = Ideal.Quotient.mk _ x := by
    have hpos : atPrime p =
        eqToHom (congrArg (U.formalFactor N) (show p = p from rfl)) ≫ CommAlgCat.ofHom qC :=
      dite_eq_left (c := p = p) rfl
    have h := (hm p).trans (hpos.trans (Category.id_comp (CommAlgCat.ofHom qC)))
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  have hc : (eC.comp toC) = eB.comp (Ideal.Quotient.mkₐ P _) := by
    let qB : B →ₐ[P] QB := Ideal.Quotient.mkₐ P (J.map (algebraMap P B))
    have hh : (CommAlgCat.ofHom (eC.comp toC) : B ⟶ CommAlgCat.of P QF) =
        CommAlgCat.ofHom (eB.comp qB) := by
      apply Sigma.hom_ext
      intro ℓ
      apply CommAlgCat.hom_ext
      apply DFunLike.ext
      intro x
      have hh := evaluation_factor N U ℓ x
      by_cases h : ℓ = p
      · subst ℓ
        change eC (m.hom ((Sigma.ι (U.formalFactor N) p).hom x)) =
          Ideal.Quotient.mk _ (U.evaluation N ((Sigma.ι (U.formalFactor N) p).hom x))
        rw [hrx, hh]
        rfl
      · change eC (m.hom ((Sigma.ι (U.formalFactor N) ℓ).hom x)) =
          Ideal.Quotient.mk _ (U.evaluation N ((Sigma.ι (U.formalFactor N) ℓ).hom x))
        rw [hh]
        have hkℓ : atPrime ℓ = CommAlgCat.ofHom ((k ℓ (Ne.symm h)).comp (g ℓ)) :=
          dite_eq_right (c := ℓ = p) h
        have hx' : m.hom ((Sigma.ι (U.formalFactor N) ℓ).hom x) =
            (k ℓ (Ne.symm h)) (g ℓ x) :=
          DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((hm ℓ).trans hkℓ)) x
        rw [hx']
        exact factorEval_localized_reduction N U p ℓ b (g ℓ) (hg ℓ) (eC.comp (k ℓ (Ne.symm h))) x
    exact congrArg CommAlgCat.Hom.hom hh
  have hcomp (x : QB) : eC (r x) = eB x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hc z
  exact ⟨r, hrx, hcomp⟩

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. Evaluation from just Uₚ gives the entire
fraction algebra modulo (p,I)^b. -/
theorem factorEval_mod_prime (p : Nat.Primes) (b : ℕ+) :
    let HP := (Ideal.span {(p.val : A)} ⊔ G.I).map (algebraMap A P)
    let HU := HP.map (algebraMap P (U.formalFactor N p))
    let HF := HP.map (algebraMap P F)
    ∃ e : (U.formalFactor N p ⧸ HU ^ b.val) ≃+* (F ⧸ HF ^ b.val),
      ∀ x, e (Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk _ ((U.factorEval_exists N p).exists.choose x) := by
  let J := primeLevel P G p b
  let C := U.formalFactor N p
  let f := (U.factorEval_exists N p).exists.choose
  let eB := quotientEval J (U.evaluation N)
  let eC := quotientEval J f
  have heB : Function.Bijective eB :=
    quotientEval_bijective J _ (U.evaluation_surjective N) (evaluation_ker_le_primeLevel N U p b)
  obtain ⟨r, hrx, hcomp⟩ := primeLevel_coproduct N U p b
  have heC : Function.Bijective eC := by
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      let ι := (Sigma.ι (U.formalFactor N) p).hom
      have hr₁ : r (Ideal.Quotient.mk _ (ι x)) = Ideal.Quotient.mk _ x := hrx x
      have hr₂ : r (Ideal.Quotient.mk _ (ι y)) = Ideal.Quotient.mk _ y := hrx y
      apply Eq.trans hr₁.symm
      refine (congrArg r (heB.injective ?_)).trans hr₂
      rw [← hcomp, ← hcomp, hr₁, hr₂]
      exact hxy
    · intro y
      obtain ⟨x, rfl⟩ := heB.surjective y
      exact ⟨r x, hcomp x⟩
  have hmap (D : Type v) [CommRing D] [Algebra P D] :
      ((Ideal.map (algebraMap P D)) ((primeIdeal G p).map (algebraMap A P))) ^ b.val =
        J.map (algebraMap P D) :=
    (Ideal.map_pow (algebraMap P D) _ _).symm.trans
      (congrArg (Ideal.map (algebraMap P D)) (Ideal.map_pow (algebraMap A P) _ _).symm)
  exact ⟨(Ideal.quotEquivOfEq (hmap C)).trans
    ((RingEquiv.ofBijective eC.toRingHom heC).trans (Ideal.quotEquivOfEq (hmap F).symm)),
    fun _ => rfl⟩

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The map on local rings is flat at each point
of F above the vanishing locus of I. -/
theorem fractions_flatAt (z : PrimeSpectrum F) :
    let c := (algebraMap P F).comp (algebraMap A P)
    let a := PrimeSpectrum.comap c z
    G.I ≤ a.asIdeal → (Localization.localRingHom a.asIdeal z.asIdeal c rfl).Flat := by
  let B := U.formalTensor N
  let f := (U.evaluation N).toRingHom
  let Q := PrimeSpectrum.comap f z
  let T := Localization.AtPrime Q.asIdeal
  let V := Localization.AtPrime z.asIdeal
  let d := (algebraMap P B).comp (algebraMap A P)
  let c := (algebraMap P F).comp (algebraMap A P)
  let a := PrimeSpectrum.comap c z
  let j := Localization.localRingHom Q.asIdeal z.asIdeal f rfl
  change G.I ≤ a.asIdeal → _
  intro ha
  have hfd (x : A) : f (d x) = c x := (U.evaluation N).commutes _
  have hQ : G.I ≤ Q.asIdeal.comap d := fun x hx =>
    show f (d x) ∈ z.asIdeal from hfd x ▸ ha hx
  let r := f.liftOfSurjective (U.evaluation_surjective N)
    ⟨algebraMap B T, evaluation_ker_local N U Q hQ⟩
  have hr (x : B) : r (f x) = algebraMap B T x := f.liftOfSurjective_comp_apply _ _ x
  have hj : Function.Bijective j := by
    apply localRingHom_bijective_of_lift f z.asIdeal r hr
    intro x
    obtain ⟨y, rfl⟩ := U.evaluation_surjective N x
    exact (congrArg j (hr y)).trans (Localization.localRingHom_to_map _ _ f rfl y)
  have he : j.comp ((algebraMap B T).comp d) = (algebraMap F V).comp c :=
    RingHom.ext fun x => (Localization.localRingHom_to_map _ _ f rfl (d x)).trans
      (congrArg (algebraMap F V) (hfd x))
  have hf : ((algebraMap F V).comp c).Flat := he ▸
    (formalTensor_flatAt N U Q hQ).comp (RingHom.Flat.of_bijective hj)
  exact (flat_localRingHom_iff c z.asIdeal).mpr hf

section

private theorem quotient_flat_of_local {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (I : Ideal S) (h : ∀ (q : PrimeSpectrum T), I ≤ q.asIdeal.comap f →
      ((algebraMap T (Localization.AtPrime q.asIdeal)).comp f).Flat) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat := by
  let J := I.map f
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  apply Module.flat_of_isLocalized_maximal (R := S ⧸ I) (T ⧸ J) (T ⧸ J)
    (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
  intro m hm
  let q := m.comap (Ideal.Quotient.mk J)
  let V := Localization.AtPrime q
  let W := V ⧸ J.map (algebraMap T V)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : J ≤ q := fun a ha => show Ideal.Quotient.mk J a ∈ m from
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha) ▸ m.zero_mem
  have hf := h ⟨q, inferInstance⟩ (Ideal.map_le_iff_le_comap.mp hq)
  let l := (algebraMap T V).comp f
  have he := Ideal.map_map f (algebraMap T V) (I := I)
  let e := Ideal.quotEquivOfEq he.symm
  have : IsLocalization.AtPrime W m := isLocalization_atPrime_quotient q V J m rfl
  let e' := IsLocalization.algEquiv m.primeCompl W (Localization.AtPrime m)
  have hflat := ((RingHom.flat_quotientMap l hf I).comp
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (RingHom.Flat.of_bijective (f := e'.toRingEquiv.toRingHom) e'.bijective)
  apply RingHom.flat_algebraMap_iff.mp
  convert hflat using 1
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ((IsScalarTower.algebraMap_apply (S ⧸ I) (T ⧸ J) (Localization.AtPrime m) _).trans
    (e'.commutes (Ideal.Quotient.mk J (f a))).symm)

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : S)
    [Module.Flat (S ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap S T))] :
    Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap S T))
  apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap S T)
  have he : h • (⊤ : Submodule S T) = J.restrictScalars S :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)

private theorem flat_principal_completion {S B : Type*} [CommRing S] [CommRing B]
    [IsNoetherianRing S] (f : S →+* B) (I : Ideal S) (hI : I.FG)
    (hpr : I = ⊥ ∨ ∃ h : S, IsLeftRegular (f h) ∧ I = Ideal.span {h})
    (hf : ∀ (q : PrimeSpectrum B), I ≤ q.asIdeal.comap f →
      ((algebraMap B (Localization.AtPrime q.asIdeal)).comp f).Flat) :
    ((algebraMap B (AdicCompletion (I.map f) B)).comp f).Flat := by
  let J := I.map f
  let C := AdicCompletion J B
  let i := algebraMap B C
  let c := i.comp f
  rcases hpr with rfl | ⟨h, hreg, rfl⟩
  · have hflat : f.Flat := by
      let := f.toAlgebra
      apply Module.flat_of_isLocalized_maximal (R := S) B B
        (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
      intro q hq
      exact RingHom.flat_algebraMap_iff.mp (hf ⟨q, inferInstance⟩ bot_le)
    have : IsAdicComplete J B := by
      dsimp only [J]
      rw [Ideal.map_bot]
      infer_instance
    exact hflat.comp (.of_bijective (AdicCompletion.ofAlgEquiv J).bijective)
  let I := Ideal.span {h}
  let := c.toAlgebra
  have hJ : J = Ideal.span {f h} := by simp only [J, Ideal.map_span, Set.image_singleton]
  have hregC : IsSMulRegular C h := by
    change IsLeftRegular (algebraMap B (AdicCompletion J B) (f h))
    rw [hJ]
    exact (isLeftRegular_iff_isRegular.mp hreg).adicCompletion.left
  have hmap : J.map i = I.map c := Ideal.map_map _ _
  have hfg := hI.map f
  have hC : IsAdicComplete (J.map i) C :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete I C := (IsAdicComplete.map_algebraMap_iff _ _).mp (hmap ▸ hC)
  have hb := quotient_flat_of_local f I hf
  let g := Ideal.quotientMap (J.map i) i Ideal.le_comap_map
  have hg : g.Flat := RingHom.Flat.of_bijective (AdicCompletion.quotientMap_algebraMap_bijective_one hfg)
  let e := Ideal.quotEquivOfEq hmap
  have he : Ideal.quotientMap (I.map c) c Ideal.le_comap_map =
      e.toRingHom.comp (g.comp (Ideal.quotientMap J f Ideal.le_comap_map)) := by
    ext x
    rfl
  have hflat : Module.Flat (S ⧸ I) (C ⧸ I.map (algebraMap S C)) :=
    RingHom.flat_algebraMap_iff.mp (show (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat from
      he.symm ▸ (hb.comp hg).comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective))
  have : Module.Flat (S ⧸ I) (QuotSMulTop h C) := flat_quotSMulTop_of_flat_quotient h
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hregC

end

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The completed envelope is flat over the base. -/
theorem envelope_flat : ((algebraMap P E).comp (algebraMap A P)).Flat := by
  let c := (algebraMap P F).comp (algebraMap A P)
  have : IsNoetherianRing A := N.noetherian
  have hpr : G.I = ⊥ ∨ ∃ h : A, IsLeftRegular (c h) ∧ G.I = Ideal.span {h} := by
    rcases N.principal with hI | ⟨h, hh, hI⟩
    · exact Or.inl hI
    · exact Or.inr ⟨h, fraction_regular N U hh, hI⟩
  have hf := flat_principal_completion c G.I G.locallyPrincipal.fg hpr
    (fun q h => (flat_localRingHom_iff c q.asIdeal).mp (U.fractions_flatAt N q h))
  have he : G.I.map c = N.fractionIdeal L U.K := (Ideal.map_map _ _).symm
  change ((algebraMap F (AdicCompletion (N.fractionIdeal L U.K) F)).comp c).Flat
  rw [← he]
  exact hf

/-- Paper: Complete Lemma II.1.3.2.3, p. 144. The completion map from F to E induces an
isomorphism at every positive I-adic precision. -/
theorem completion_mod_I (b : ℕ+) :
    let J := N.fractionIdeal L U.K
    let i := N.toEnvelope L U.K
    ∃ e : (F ⧸ J ^ b.val) ≃+* (E ⧸ (J.map i.toRingHom) ^ b.val),
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (i x) := by
  let J := N.fractionIdeal L U.K
  let C := AdicCompletion J F
  let q := AdicCompletion.evalₐ J b.val
  have hJ : J.FG :=
    Ideal.FG.map (Ideal.FG.map G.locallyPrincipal.fg (algebraMap A P)) (algebraMap P F)
  have hker : RingHom.ker q.toRingHom = (J.map (algebraMap F C)) ^ b.val :=
    (AdicCompletion.ker_evalₐ_eq_map_powTC hJ b.val).trans (Ideal.map_pow _ _ _)
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ J b.val))
  refine ⟨e.symm, fun x => ?_⟩
  have hx : e (Ideal.Quotient.mk _ (algebraMap F C x)) = Ideal.Quotient.mk _ x :=
    AdicCompletion.evalₐ_of J b.val x
  exact (congrArg e.symm hx.symm).trans (e.symm_apply_apply _)

variable (p : Nat.Primes)
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HE" => Ideal.map (algebraMap P E) HP
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HE E

section

private theorem regular_on_ideal_powers {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (I : Ideal B) [IsAddTorsionFree (B ⧸ I)] (p : Nat.Primes)
    (hp : IsSMulRegular C (p.val : C)) (hI : I = ⊥ ∨ ∃ h : B, IsLeftRegular h ∧ I = Ideal.span {h})
    (m : ℕ) : IsSMulRegular (C ⧸ ((I.map (algebraMap B C)) ^ m • ⊤ : Submodule C C)) (p.val : C) := by
  rcases hI with rfl | ⟨h, hh, rfl⟩
  · cases m with
    | zero =>
      rw [pow_zero, one_smul, isSMulRegular_quotient_iff_mem_of_smul_mem]
      exact fun _ _ => Submodule.mem_top
    | succ n =>
      rw [Ideal.map_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero _), zero_smul]
      exact ((Submodule.quotEquivOfEqBot _ rfl).isSMulRegular_congr _).mpr hp
  have hr : IsSMulRegular (B ⧸ Ideal.span {h}) (p.val : B) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  have hs : RingTheory.Sequence.IsWeaklyRegular B [h, (p.val : B)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hh.isSMulRegular, ((QuotSMulTop.equivQuotSpanSingleton h).isSMulRegular_congr _).mpr hr⟩
  have hs' := hs.of_flat (S := C)
  simp only [List.map_cons, List.map_nil, map_natCast] at hs'
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using hs'.isSMulRegular_quotSMulTop_pow m 1

private theorem principal_sup_equiv {B : Type u} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (h : B)
    (hp : ∀ m : ℕ, IsSMulRegular (B ⧸ (I ^ m • ⊤ : Submodule B B)) h) :
    let J := Ideal.span {h}
    ∃ e : AdicCompletion J B ≃ₗ[B] AdicCompletion (J ⊔ I) B, ∀ x,
      e (AdicCompletion.of J B x) = AdicCompletion.of (J ⊔ I) B x := by
  let J := Ideal.span {h}
  let c := ((AdicCompletion.congr J (AdicCompletion.ofLinearEquiv I B)).restrictScalars B).trans
    (AdicCompletion.iteratedEquivSup B hp)
  refine ⟨c, fun x => ?_⟩
  exact (AdicCompletion.iteratedEquivSup_apply hp
    (AdicCompletion.of J _ (AdicCompletion.of I B x))).trans (AdicCompletion.iteratedToSup_of_of J I B x)

private theorem envelope_p_model :
    let J := Ideal.span {(p.val : E)}
    IsLeftRegular (p.val : E) ∧ ∃ c : AdicCompletion J E ≃ₗ[E] D,
      ∀ x, c (AdicCompletion.of J E x) = AdicCompletion.of HE E x := by
    let c := (algebraMap P E).comp (algebraMap A P)
    let := c.toAlgebra
    have : Module.Flat A E := U.envelope_flat N
    have ha : (p.val : A) ∈ N.denoms := le_sup_left (a := (nonZeroDivisors ℤ).map
      (Int.castRingHom A).toMonoidHom) ⟨(p.val : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
        (Int.natCast_ne_zero.mpr p.property.ne_zero), by simp⟩
    have hpA := (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N ha)).left
    have hp : IsSMulRegular E (p.val : E) := by
      simpa only [map_natCast] using (hpA.isSMulRegular.of_flat (S := E))
    let J := G.I.map c
    let : Algebra F E := inferInstanceAs (Algebra F (AdicCompletion (N.fractionIdeal L U.K) F))
    have hJ : (N.fractionIdeal L U.K).map (algebraMap F E) = J := by
      simp only [Normalization.fractionIdeal, Ideal.map_map]
      rfl
    have hfg := (G.locallyPrincipal.fg.map (algebraMap A P)).map (algebraMap P F)
    have : IsAdicComplete J E := by
      rw [← hJ]
      let C := AdicCompletion (N.fractionIdeal L U.K) F
      exact (IsAdicComplete.map_algebraMap_iff (S := C) (N.fractionIdeal L U.K) C).mpr
        (AdicCompletion.isAdicComplete hfg)
    have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
    have he : HE = Ideal.span {(p.val : E)} ⊔ J := by
      simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_map, J, c]
    refine ⟨hp, ?_⟩
    rw [he]
    exact principal_sup_equiv J _ (regular_on_ideal_powers G.I p hp N.principal)

end

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. The derived p-completion of E is the
ordinary (p,I)-adic limit in degree zero, compatibly with the map from E. -/
theorem envelope_pCompletion :
    let S := DerivedCategory.singleFunctor (ModuleCat.{v} E) 0
    let J : Ideal E := Ideal.span {(p.val : E)}
    let M := S.obj (ModuleCat.of E E)
    ∃ e : (completionFunctor J (Submodule.fg_span_singleton _)).obj M ≅
          S.obj (ModuleCat.of E D),
      (completionUnit J _).app M ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of HE E)) :=
  by
    let J := Ideal.span {(p.val : E)}
    let S := DerivedCategory.singleFunctor (ModuleCat.{v} E) 0
    obtain ⟨hp, c, hc⟩ := envelope_p_model N U p
    obtain ⟨e, he⟩ := discrete_completion J (Submodule.fg_span_singleton _) (Or.inr ⟨_, hp, rfl⟩)
    refine ⟨e ≪≫ S.mapIso c.toModuleIso, ?_⟩
    rw [Iso.trans_hom, ← Category.assoc, he]
    change S.map _ ≫ S.map _ = S.map _
    rw [← Functor.map_comp]
    exact congrArg S.map (ModuleCat.hom_ext (LinearMap.ext hc))

section

private theorem completion_open_quotient {B : Type*} [CommRing B] {I J : Ideal B}
    (hI : I.FG) (hJ : ∃ n : ℕ, I ^ n ≤ J) :
    let C := AdicCompletion I B
    ∃ e : B ⧸ J ≃+* C ⧸ J.map (algebraMap B C),
      ∀ x : B, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap B C x) := by
  let q := AdicCompletion.toQuotient I hJ
  have hs : Function.Surjective q := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨AdicCompletion.of I B x, AdicCompletion.toQuotient_of I hJ x⟩
  let e := (Ideal.quotEquivOfEq (AdicCompletion.ker_toQuotient I hJ hI).symm).trans
    (RingHom.quotientKerEquivOfSurjective hs)
  refine ⟨e.symm, fun x => ?_⟩
  have hx : e (Ideal.Quotient.mk _ (AdicCompletion.of I B x)) = Ideal.Quotient.mk _ x :=
    AdicCompletion.toQuotient_of I hJ x
  exact (congrArg e.symm hx.symm).trans (e.symm_apply_apply _)

private theorem completionMap_delta {B C S : Type*} [CommRing S] [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] {q : ℕ} [Fact q.Prime] [DeltaRing q B] [DeltaRing q C]
    {I : Ideal B} {J : Ideal C} (hp : (q : B) ∈ I) (hp' : (q : C) ∈ J)
    (f : B →ₐ[S] C) (hf : I ≤ J.comap f) (hd : DeltaRing.IsDeltaMap q f.toRingHom) :
    @DeltaRing.IsDeltaMap q _ _ _ _ (DeltaRing.adicCompletion hp) (DeltaRing.adicCompletion hp')
      (AdicCompletion.mapₐ f hf).toRingHom := by
  let := DeltaRing.adicCompletion hp
  let := DeltaRing.adicCompletion hp'
  refine ⟨fun x => ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n+1) x)
  change AdicCompletion.evalₐ J n (AdicCompletion.mapₐ f hf ((DeltaRing.adicCompletion hp).delta x)) =
    AdicCompletion.evalₐ J n ((DeltaRing.adicCompletion hp').delta (AdicCompletion.mapₐ f hf x))
  simp only [AdicCompletion.evalₐ_mapₐ, DeltaRing.evalₐ_delta_adicCompletion,
    ← ha, Ideal.quotientMap_mk, DeltaRing.quotientDelta_mk, hd.map_delta]

private theorem completion_equiv_of_quotients {S B C : Type*} [CommRing S] [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] (I : Ideal B) (J : Ideal C) (f : B →ₐ[S] C) (hf : I ≤ J.comap f)
    (h : ∀ b : ℕ+, ∃ e : B ⧸ I ^ b.val ≃+* C ⧸ J ^ b.val,
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) :
    ∃ e : AdicCompletion I B ≃ₐ[S] AdicCompletion J C, ∀ x,
      e (AdicCompletion.of I B x) = AdicCompletion.of J C (f x) := by
  refine ⟨AdicCompletion.mapEquivOfBijective f hf ?_, fun x =>
    (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans (AdicCompletion.mapₐ_of f hf x)⟩
  intro n
  cases n with
  | zero =>
    have hB : Subsingleton (B ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    have hC : Subsingleton (C ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    exact ⟨Function.injective_of_subsingleton _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n =>
    obtain ⟨e, he⟩ := h ⟨n+1, Nat.succ_pos _⟩
    let g := Ideal.quotientMap (J ^ (n+1)) f.toRingHom
      ((Ideal.pow_right_mono hf _).trans (Ideal.le_comap_pow _ _))
    have eq : (e : B ⧸ I ^ (n+1) → C ⧸ J ^ (n+1)) = g := by
      funext x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact he z
    exact eq ▸ e.bijective

private theorem factorCompletion_equiv :
    let C := U.formalFactor N p
    let HC := (HP).map (algebraMap P C)
    let f := (N.toEnvelope L U.K).comp (U.factorEval_exists N p).exists.choose
    ∃ e : AdicCompletion HC C ≃ₐ[P] D, ∀ x : C,
      e (AdicCompletion.of HC C x) = AdicCompletion.of HE E (f x) := by
  let C := U.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  let HF := (HP).map (algebraMap P F)
  let J := N.fractionIdeal L U.K
  let t := N.toEnvelope L U.K
  let f := t.comp (U.factorEval_exists N p).exists.choose
  have hf : HC ≤ (HE).comap f := Ideal.map_le_iff_le_comap.mp
    (((Ideal.map_map _ _).trans (congrArg (fun g : P →+* E => (HP).map g) f.comp_algebraMap)).le)
  have ht : HF.map t.toRingHom = HE := (Ideal.map_map _ _).trans
    (congrArg (fun g : P →+* E => (HP).map g) t.comp_algebraMap)
  have hJ : J.FG := (G.locallyPrincipal.fg.map (algebraMap A P)).map (algebraMap P F)
  have hj : J ≤ HF := Ideal.map_mono (Ideal.map_mono le_sup_right)
  apply completion_equiv_of_quotients HC HE f hf
  intro b
  obtain ⟨e, he⟩ := U.factorEval_mod_prime N p b
  obtain ⟨g, hg⟩ := completion_open_quotient hJ ⟨b.val, Ideal.pow_right_mono hj b.val⟩
  have eq : (HF ^ b.val).map t.toRingHom = HE ^ b.val := (Ideal.map_pow _ _ _).trans
    (congrArg (· ^ b.val) ht)
  let eq' : (E ⧸ (HF ^ b.val).map t.toRingHom) ≃+* E ⧸ HE ^ b.val := Ideal.quotEquivOfEq eq
  let g' : F ⧸ HF ^ b.val ≃+* E ⧸ (HF ^ b.val).map t.toRingHom := g
  refine ⟨(e.trans g').trans eq', fun x => ?_⟩
  change eq' (g' (e (Ideal.Quotient.mk _ x))) = _
  rw [he]
  exact congrArg eq' (hg _)

private theorem envelope_completion_flat :
    ((algebraMap E D).comp ((algebraMap P E).comp (algebraMap A P))).Flat := by
  let f := (algebraMap P E).comp (algebraMap A P)
  let := f.toAlgebra
  have : IsNoetherianRing A := N.noetherian
  let I := Ideal.span {(p.val : A)}
  let J := Ideal.span {(p.val : E)}
  obtain ⟨hp, e, -⟩ := envelope_p_model N U p
  have hp' : IsLeftRegular (f (p.val : A)) := by simpa only [map_natCast] using hp
  have hf := flat_principal_completion f I (Submodule.fg_span_singleton _) (Or.inr ⟨_, hp', rfl⟩)
    (fun q _ => (U.envelope_flat N).comp (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl)))
  have he : I.map f = J := by simp only [I, J, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he] at hf
  have : Module.Flat A (AdicCompletion J E) := hf
  exact Module.Flat.of_linearEquiv (e.symm.restrictScalars A)

private theorem torsionBound_flat {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (p : Nat.Primes) {c : ℕ} (hb : TorsionBound p c B) (x : C) {n : ℕ}
    (hx : (p.val : C) ^ n * x = 0) : (p.val : C) ^ c * x = 0 := by
  let r := (p.val : B) ^ n
  let s := (p.val : B) ^ c
  have ha (z : B) (hz : r * z = 0) : s * z = 0 := by
    cases n with
    | zero =>
      have he : z = 0 := by simpa only [r, pow_zero, one_mul] using hz
      rw [he, mul_zero]
    | succ n =>
      simpa only [nsmul_eq_mul, Nat.cast_pow] using
        hb z ⟨n+1, Nat.succ_pos _, by simpa only [nsmul_eq_mul, Nat.cast_pow] using hz⟩
  have hr : r • x = 0 := by simpa only [r, Algebra.smul_def, map_pow, map_natCast] using hx
  obtain ⟨k, a, y, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => r) (x := fun _ : Unit => x) (by simpa using hr)
  have hs : s • x = 0 := by
    have he' : x = ∑ j, a () j • y j := he ()
    rw [he', Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_smul, ha _ (by simpa using hz j), zero_smul]
  simpa only [s, Algebra.smul_def, map_pow, map_natCast] using hs

private theorem cofinal_complete {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {I J : Ideal B} (hI : I.FG) (hJ : J.FG) (h : I.radical = J.radical)
    [IsAdicComplete (I.map f) C] : IsAdicComplete (J.map f) C := by
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ I.le_radical : I ≤ J.radical) hI
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h.symm ▸ J.le_radical : J ≤ I.radical) hJ
  apply IsAdicComplete.of_pow_le_of_pow_le (I := I.map f) (k := n) (l := m)
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hn
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hm

include N in
private theorem prism_of_flat_complete {B : Type*} [CommRing B] [DeltaRing p.val B]
    (f : A →+* B) (hf : f.Flat) (hc : IsAdicComplete ((H).map f) B)
    (hφ : f.comp (G.phi p) = (DeltaRing.frobenius p.val B).comp f) :
    ∃ Q : Prism p.val B, Q.IsBounded ∧ Q.ideal = (G.J p).map f := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  let J := (G.J p).map f
  have hJ : J = Ideal.span {f (N.d p)} := by
    simp only [J, ← N.generates p, Ideal.map_span, Set.image_singleton]
  have hr : IsLeftRegular (f (N.d p)) := (N.denom_regular p 0).isSMulRegular.of_flat
  have hi : Module.Invertible B J := by
    rw [hJ]
    let l := LinearMap.toSpanSingleton B B (f (N.d p))
    have hl : Function.Injective l := (isLeftRegular_iff_isRegular.mp hr).right
    exact Module.Invertible.congr ((LinearEquiv.ofInjective l hl).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _)))
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  have hK : K.map f = Ideal.span {(p.val : B)} ⊔ J := by
    simp only [K, J, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomplete : IsAdicComplete (Ideal.span {(p.val : B)} ⊔ J) B := hK ▸
    cofinal_complete f ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
      ((Submodule.fg_span_singleton _).sup (G.fg_J p)) (G.radical_eq p)
  have hprime : (p.val : B) ∈ J ⊔ J.map (DeltaRing.frobenius p.val B) := by
    have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
    simpa only [map_natCast, Ideal.map_sup, J, Ideal.map_map, ← hφ, GlobalPrism.phi] using hp
  let Q : Prism p.val B := ⟨J, hi, TauCeti.IsDerivedComplete.of_isAdicComplete, hprime⟩
  refine ⟨Q, ?_, rfl⟩
  obtain ⟨c, hb⟩ := N.bounded p
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat (A ⧸ G.J p) (B ⧸ J) := RingHom.flat_quotientMap f hf (G.J p)
  apply Q.isBounded_iff.mpr
  exact ⟨c, fun x ⟨_, hx⟩ => torsionBound_flat p hb (x : B ⧸ J) hx⟩

private theorem marked_fractions (x : P) (hx : x ∈ U.K) :
    algebraMap P F (algebraMap A P (N.d p)) ∣
      algebraMap P F (L.special.adamsRingHom p.property.ne_zero x) := by
  let T := Localization (N.allDenoms P)
  let g := includePrimeAlgHom (P := P) N p
  let u := N.fraction L p x
  have hu : u ∈ N.primeFractions L U.K p := by
    rw [Normalization.primeFractions, Algebra.mem_sInf]
    exact fun B hB => hB.1 x hx
  have hmem : g u ∈ F := Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, u, hu, rfl⟩)
  refine ⟨⟨g u, hmem⟩, Subtype.ext ?_⟩
  rw [L.special.coe_adamsRingHom]
  change algebraMap P T (L.lambda.adams p.val x) = algebraMap P T (algebraMap A P (N.d p)) * g u
  have eq := congrArg g (mul_fraction (L := L) N p x)
  simp only [map_mul, AlgHom.commutes] at eq
  exact eq.symm

@[instance_reducible] private def factorDelta (p : Nat.Primes) : DeltaRing p.val (U.formalFactor N p) :=
  @DeltaRing.instDeltaRingQuotientDeltaStabilization p.val Free _ (U.freeDelta_exists p).exists.choose
    (factorRelations N U p)

private theorem factor_maps_of_divisions {T : Type*} [CommRing T] [DeltaRing p.val T]
    (f : P →+* T) (hf : ∀ x, f (canonicalDelta L.lambda p x) = DeltaRing.delta p.val (f x))
    (hd : IsLeftRegular (f (algebraMap A P (N.d p))))
    (hy : ∀ i : Fin U.equations.length, f (algebraMap A P (N.d p)) ∣
      f (L.lambda.adams p.val (U.equations.get i))) :
    letI := factorDelta N U p
    ∃! g : U.formalFactor N p →+* T, DeltaRing.IsDeltaMap p.val g ∧
      g.comp (algebraMap P (U.formalFactor N p)) = f := by
  let C := U.formalFactor N p
  let := f.toAlgebra
  let := (U.freeDelta_exists p).exists.choose
  let := factorDelta N U p
  choose y he using hy
  let δ := DeltaRing.delta p.val (A := T)
  let v (z : Vars) := δ^[z.2] (y z.1)
  let h : Free →ₐ[P] T := MvPolynomial.aeval v
  have hC (x : P) : h.toRingHom (MvPolynomial.C x) = f x := MvPolynomial.aeval_C _ _
  have hX (i : Vars) : h.toRingHom (MvPolynomial.X i) = v i := MvPolynomial.aeval_X _ _
  obtain ⟨hcoeff, hvar⟩ := (U.freeDelta_exists p).exists.choose_spec
  have hδ : DeltaRing.IsDeltaMap p.val h.toRingHom := by
    apply DeltaRing.isDeltaMap_of_closure_eq_top (polynomial_closure Vars)
    rintro _ (⟨a, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
    · rw [hcoeff, hC, hC]; exact hf _
    · rw [hvar, hX, hX]; exact Function.iterate_succ_apply' δ j _
  have hkill : factorRelations N U p ≤ RingHom.ker h.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, hC, hC, hX]
    exact sub_eq_zero.mpr (he i).symm
  let J := DeltaRing.deltaStabilization p.val (factorRelations N U p)
  have hJ : J ≤ RingHom.ker h.toRingHom := (ClosureOperator.IsClosed.closure_le_iff
    (DeltaRing.isClosed_deltaStabilization_iff.mpr hδ.delta_mem_ker)).mpr hkill
  let g := Ideal.Quotient.lift J h.toRingHom (fun x hx => RingHom.mem_ker.mp (hJ hx))
  have hg : g.comp (factorMk N U p).toRingHom = h.toRingHom := rfl
  have hdg : DeltaRing.IsDeltaMap p.val g := DeltaRing.isDeltaMap_quotient_lift _ hδ _
  refine ⟨g, ⟨hdg, RingHom.ext fun a => (RingHom.congr_fun hg (MvPolynomial.C a)).trans (hC a)⟩, ?_⟩
  rintro g' ⟨hδ', hg'⟩
  have hgen (i : Fin U.equations.length) (j : ℕ) :
      g' (U.formalVariable N p i j) = v (i,j) := by
    induction j with
    | zero =>
      apply hd
      have hr : algebraMap P C (algebraMap A P (N.d p)) * U.formalVariable N p i 0 =
          algebraMap P C (L.lambda.adams p.val (U.equations.get i)) :=
        sub_eq_zero.mp (DeltaRing.mk_deltaStabilization_eq_zero (p := p.val) (I := factorRelations N U p)
          (Ideal.subset_span ⟨i, rfl⟩))
      have hc (a : P) : g' (algebraMap P C a) = f a := RingHom.congr_fun hg' a
      have he' := congrArg g' hr
      rw [map_mul, hc, hc] at he'
      exact he'.trans (he i)
    | succ j ih =>
      have hnext : DeltaRing.delta p.val (U.formalVariable N p i j) = U.formalVariable N p i (j+1) :=
        (DeltaRing.delta_mk_deltaStabilization (p := p.val) (factorRelations N U p) _).trans
          (congrArg (factorMk N U p) (hvar i j))
      rw [← hnext, hδ'.map_delta, ih]
      exact (Function.iterate_succ_apply' δ j _).symm
  have he' : g'.comp (factorMk N U p).toRingHom = h.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · exact fun a => (RingHom.congr_fun hg' a).trans (hC a).symm
    · exact fun ⟨i,j⟩ => (hgen i j).trans (hX _).symm
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := factorMk_surjective N U p x
  exact RingHom.congr_fun (he'.trans hg.symm) z

private theorem completed_delta_maps :
    letI := G.completedDeltaRing p (N.bounded p)
    ∃ (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (a : Ap →+* Pp) (i : Pp →+* D),
      letI := δP
      letI := δD
      (∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta L.lambda p x)) ∧
      a.comp (algebraMap A Ap) = (algebraMap P Pp).comp (algebraMap A P) ∧
      i.comp (algebraMap P Pp) = (algebraMap E D).comp (algebraMap P E) ∧
      DeltaRing.IsDeltaMap p.val a ∧ DeltaRing.IsDeltaMap p.val i ∧
      letI := factorDelta N U p
      let C := U.formalFactor N p
      let HC := (HP).map (algebraMap P C)
      ∃ e : AdicCompletion HC C ≃+* D,
        let k := e.toRingHom.comp (algebraMap C (AdicCompletion HC C))
        DeltaRing.IsDeltaMap p.val k ∧ k.comp (algebraMap P C) = i.comp (algebraMap P Pp) := by
  let hA : (p.val : A) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hP : (p.val : P) ∈ HP := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap A P) hA
  obtain ⟨dA, hdA⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  obtain ⟨dP, hdP⟩ := canonicalDelta_isDeltaRing L.lambda L.special p
  let := dA
  let := dP
  let f := Algebra.ofId A P
  have hf : DeltaRing.IsDeltaMap p.val f.toRingHom := by
    refine ⟨fun x => ?_⟩
    change algebraMap A P (dA.delta x) = dP.delta (algebraMap A P x)
    rw [hdA, hdP, canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe,
      MvPolynomial.comp_aeval_apply]
    simp only [RingHom.toIntAlgHom_coe, L.map_lambda]
  let δP := DeltaRing.adicCompletion hP
  let a := AdicCompletion.mapₐ f (show H ≤ (HP).comap f from Ideal.le_comap_map)
  have ha := completionMap_delta hA hP f Ideal.le_comap_map hf
  have hA' : G.completedDeltaRing p (N.bounded p) = DeltaRing.adicCompletion hA :=
    DeltaRing.eq_adicCompletion ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) hA _
      (fun x => by rw [G.completedDeltaRing_apply, ← hdA])
  let C := U.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  have hC : (p.val : C) ∈ HC := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap P C) hP
  let : DeltaRing p.val Free := (U.freeDelta_exists p).exists.choose
  let : DeltaRing p.val C :=
    @DeltaRing.instDeltaRingQuotientDeltaStabilization p.val Free _ (U.freeDelta_exists p).exists.choose
      (factorRelations N U p)
  let g := Algebra.ofId P C
  have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := by
    refine ⟨fun x => ?_⟩
    let mk := factorMk N U p
    change mk (MvPolynomial.C (dP.delta x)) = _
    have he := (U.freeDelta_exists p).exists.choose_spec.1 x
    exact (congrArg mk ((congrArg MvPolynomial.C (congrFun hdP x)).trans he.symm)).trans
      ((DeltaRing.isDeltaMap_mk_deltaStabilization (p := p.val) (I := factorRelations N U p)).map_delta _)
  let j := AdicCompletion.mapₐ g (show HP ≤ HC.comap g from Ideal.le_comap_map)
  have hj := completionMap_delta hP hC g Ideal.le_comap_map hg
  obtain ⟨e, he⟩ := factorCompletion_equiv N U p
  let := DeltaRing.adicCompletion hC
  let δD : DeltaRing p.val D := pullbackDelta e.toRingEquiv.symm
  have hd : @DeltaRing.IsDeltaMap p.val _ _ _ _ _ δD e.toRingEquiv.toRingHom :=
    ⟨fun x => congrArg (fun z => e (DeltaRing.delta p.val z)) (e.symm_apply_apply x).symm⟩
  refine ⟨δP, δD, a.toRingHom, e.toRingEquiv.toRingHom.comp j.toRingHom,
    fun x => (DeltaRing.delta_adicCompletion_algebraMap hP x).trans (congrArg _ (congrFun hdP x)),
    RingHom.ext (AdicCompletion.mapₐ_of f _), ?_, hA'.symm ▸ ha, hd.comp hj, e.toRingEquiv,
    hd.comp ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap hC x).symm⟩,
    RingHom.ext fun x => congrArg e (AdicCompletion.mapₐ_of g _ x).symm⟩
  apply RingHom.ext
  intro x
  change e (j (AdicCompletion.of HP P x)) = _
  rw [AdicCompletion.mapₐ_of, he]
  exact congrArg (AdicCompletion.of HE E) (((N.toEnvelope L U.K).comp
    (U.factorEval_exists N p).exists.choose).commutes x)

private theorem marked_le_span {B : Type*} [CommRing B] (k : F →+* B) :
    (Ideal.span {algebraMap A P (N.d p)} ⊔ U.K.map (L.special.adamsRingHom p.property.ne_zero)).map
        (k.comp (algebraMap P F)) ≤ Ideal.span {k (algebraMap P F (algebraMap A P (N.d p)))} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  refine sup_le le_rfl ?_
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.mem_span_singleton.mpr (map_dvd k (marked_fractions N U p x hx))

private theorem marked_target_orientation {T : Type*} [CommRing T] [DeltaRing p.val T]
    (Z : Prism p.val T) (f : P →+* T)
    (hf : ∀ x, f (canonicalDelta L.lambda p x) = DeltaRing.delta p.val (f x))
    (hm : (Ideal.span {algebraMap A P (N.d p)} ⊔ U.K.map (L.special.adamsRingHom p.property.ne_zero)).map f ≤
      Z.ideal) :
    Z.ideal = Ideal.span {f (algebraMap A P (N.d p))} := by
  let c := f.comp (algebraMap A P)
  let J := (G.J p).map c
  have he : J = Ideal.span {f (algebraMap A P (N.d p))} := by
    simp only [J, ← N.generates p, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, c]
  have hφ : c.comp (G.phi p) = (DeltaRing.frobenius p.val T).comp c := by
    apply RingHom.ext
    intro x
    have hx : algebraMap A P (canonicalDelta G.lambda p x) =
        canonicalDelta L.lambda p (algebraMap A P x) := by
      rw [canonicalDelta, canonicalDelta, ← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
      simp only [RingHom.toIntAlgHom_coe, L.map_lambda]
    simp only [RingHom.comp_apply, GlobalPrism.phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special, map_add, map_pow, map_mul, map_natCast,
      DeltaRing.frobenius_apply, c, hx, hf]
  have hp := Ideal.mem_map_of_mem c (G.prime_mem p)
  have hmem : (p.val : T) ∈ J ⊔ J.map (DeltaRing.frobenius p.val T) := by
    simpa only [map_natCast, Ideal.map_sup, J, Ideal.map_map, ← hφ, GlobalPrism.phi] using hp
  have hle : J ≤ Z.ideal := he.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr
    (hm (Ideal.mem_map_of_mem f (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))
  exact (DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius hle Z.ideal_le_jacobson
    Z.natCast_mem_jacobson hmem).symm.trans he

/-- Agreement on the coefficient ring determines a map from its completion to a separated ring. -/
private theorem completion_ext {R T : Type*} [CommRing R] [CommRing T]
    {I : Ideal R} (hI : I.FG) {J : Ideal T} [IsHausdorff J T]
    {g h : AdicCompletion I R →+* T} (he : g.comp (algebraMap R _) = h.comp (algebraMap R _))
    (hh : I.map (h.comp (algebraMap R _)) ≤ J) : g = h := by
  apply AdicCompletion.ringHom_ext (J := J) hI _ _ he
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).le.trans (he.symm ▸ hh))
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).le.trans hh)

/-- A homomorphism into a separated δ-ring commutes with δ if it does so on a dense subring. -/
private theorem delta_of_dense {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p R] [DeltaRing p B] [DeltaRing p T]
    {I : Ideal R} (hI : I.FG) (hp : (p : R) ∈ I)
    (e : AdicCompletion I R ≃+* B) (k : R →+* B) (he : e.toRingHom.comp (algebraMap R _) = k)
    (hk : DeltaRing.IsDeltaMap p k) (g : B →+* T) (hb : DeltaRing.IsDeltaMap p (g.comp k))
    {J : Ideal T} [IsHausdorff J T] (hJ : I.map (g.comp k) ≤ J) : DeltaRing.IsDeltaMap p g := by
  let K := I.map k
  have hpK : (p : B) ∈ K := by simpa only [map_natCast] using Ideal.mem_map_of_mem k hp
  have hle : K ≤ J.comap g := Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).le.trans hJ)
  have hpJ : (p : T) ∈ J := by simpa only [map_natCast] using hJ (Ideal.mem_map_of_mem (g.comp k) hp)
  refine ⟨fun x => congrFun (IsHausdorff.funext' J (f := fun y : B => g (DeltaRing.delta p y))
    (g := fun y => DeltaRing.delta p (g y)) ?_) x⟩
  intro n y
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI (n+1) z
  have hkr : e (algebraMap R (AdicCompletion I R) r) = k r := RingHom.congr_fun he r
  have he' : (e : AdicCompletion I R →+* B).comp (algebraMap R _) = k := he
  have hdiff : e z - k r ∈ K ^ (n+1) := by
    have h := Ideal.mem_map_of_mem e.toRingHom hr
    simpa only [map_sub, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Ideal.map_map, he', Ideal.map_pow, hkr, K] using h
  have hm {m : ℕ} {a : B} (ha : a ∈ K ^ m) : g a ∈ J ^ m :=
    ((Ideal.pow_right_mono hle m).trans (Ideal.le_comap_pow _ m)) ha
  have h₁ := hm (DeltaRing.delta_sub_delta_mem_pow hpK hdiff)
  have h₂ := DeltaRing.delta_sub_delta_mem_pow hpJ
    (show g (e z) - g (k r) ∈ J ^ (n+1) from (map_sub g _ _) ▸ hm hdiff)
  have heq : g (DeltaRing.delta p (k r)) = DeltaRing.delta p (g (k r)) :=
    (congrArg g (hk.map_delta r)).symm.trans (hb.map_delta r)
  rw [map_sub, heq] at h₁
  exact (Ideal.Quotient.eq.mpr h₁).trans (Ideal.Quotient.eq.mpr h₂).symm

/-- Extension to a classically complete target preserves δ by approximation. -/
private theorem complete_delta_lift {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p R] [DeltaRing p B] [DeltaRing p T]
    {I : Ideal R} (hI : I.FG) (hp : (p : R) ∈ I) (e : AdicCompletion I R ≃+* B)
    (k : R →+* B) (he : e.toRingHom.comp (algebraMap R _) = k) (hk : DeltaRing.IsDeltaMap p k)
    (b : R →+* T) (hb : DeltaRing.IsDeltaMap p b) {J : Ideal T} [IsAdicComplete J T]
    (hJ : I.map b ≤ J) : ∃! g : B →+* T, DeltaRing.IsDeltaMap p g ∧ g.comp k = b := by
  let l := AdicCompletion.liftOfComplete b hJ
  let g := l.comp e.symm.toRingHom
  have hg : g.comp k = b := by
    apply RingHom.ext
    intro x
    rw [← he]
    change l (e.symm (e (algebraMap R _ x))) = _
    rw [e.symm_apply_apply]
    exact AdicCompletion.liftOfComplete_algebraMap b hJ x
  refine ⟨g, ⟨delta_of_dense hI hp e k he hk g (hg.symm ▸ hb) (hg.symm ▸ hJ), hg⟩, ?_⟩
  rintro h ⟨_, hh⟩
  have eq : (h.comp e.toRingHom).comp (algebraMap R _) = (g.comp e.toRingHom).comp (algebraMap R _) := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, he, hg, hh]
  have := completion_ext hI eq (show I.map ((g.comp e.toRingHom).comp (algebraMap R _)) ≤ J by
    rw [RingHom.comp_assoc, he, hg]; exact hJ)
  exact RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact RingHom.congr_fun this y

section
variable {B M V T : Type*} [CommRing B]
  [AddCommGroup M] [Module B M] [AddCommGroup V] [Module B V] [AddCommGroup T] [Module B T]

/-- Extending a linear map across a morphism whose kernel and cokernel are uniquely
divisible by the completing scalar. Compatible telescope expansions give its graph. -/
private theorem telescope_extend (j : M →ₗ[B] V) (r : B)
    (hk : Function.Surjective (fun x : j.ker => r • x))
    (hq : Function.Bijective (fun x : V ⧸ j.range => r • x))
    (ht : Function.Bijective (telescope T r)) (b : M →ₗ[B] T) :
    ∃! g : V →ₗ[B] T, g.comp j = b := by
  classical
  let graph (x : V) (y : T) := ∃ (s : ℕ → V) (t : ℕ → T) (a : ℕ → M),
    s 0 = x ∧ t 0 = y ∧ telescope V r s = j ∘ a ∧ telescope T r t = b ∘ a
  have existsGraph (x : V) : ∃ y, graph x y := by
    have step (z : V) : ∃ z' a, z - r • z' = j a := by
      obtain ⟨q, hq'⟩ := hq.surjective (j.range.mkQ z)
      obtain ⟨w, rfl⟩ := j.range.mkQ_surjective q
      change r • j.range.mkQ w = _ at hq'
      have hw : j.range.mkQ (z - r • w) = 0 := by rw [map_sub, map_smul, hq', sub_self]
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero j.range).mp hw
      exact ⟨w, a, ha.symm⟩
    choose next digit hstep using step
    let s (n : ℕ) := next^[n] x
    obtain ⟨t, ht'⟩ := ht.surjective (b ∘ digit ∘ s)
    exact ⟨t 0, s, t, digit ∘ s, rfl, rfl, funext (fun n => by
      simpa only [telescope_apply, s, Function.iterate_succ_apply', Function.comp_apply] using
        hstep (s n)), ht'⟩
  have kill {a : M} (ha : j a = 0) : b a = 0 := by
    let f : j.ker →ₗ[B] T := b.comp j.ker.subtype
    let s := Function.surjInv hk
    let w (n : ℕ) := s^[n] (⟨a, ha⟩ : j.ker)
    have h : telescope T r (f ∘ w) = 0 := by
      funext n
      rw [telescope_apply, Function.comp_apply, Function.comp_apply, ← f.map_smul]
      exact sub_eq_zero.mpr (congrArg f (by
        dsimp only [w]; rw [Function.iterate_succ_apply']; exact (Function.rightInverse_surjInv hk _).symm))
    exact congrFun (ht.injective (h.trans (map_zero _).symm)) 0
  have onlyZero {y : T} (hy : graph 0 y) : y = 0 := by
    obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hy
    have hq0 (n : ℕ) : j.range.mkQ (s n) = 0 := by
      induction n with
      | zero => rw [hs, map_zero]
      | succ n ih =>
        apply hq.injective
        have h := congrArg j.range.mkQ (congrFun hs' n)
        have hz : j.range.mkQ (j (a n)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
        simpa only [telescope_apply, map_sub, map_smul, ih, Function.comp_apply,
          hz, zero_sub, neg_eq_zero, smul_zero] using h
    choose w hw using fun n => (Submodule.Quotient.mk_eq_zero j.range).mp (hq0 n)
    have hw' : telescope T r (b ∘ w) = b ∘ a := by
      funext n
      have h : j ((w n - r • w (n+1)) - a n) = 0 := by
        rw [map_sub, map_sub, map_smul, hw, hw]
        exact sub_eq_zero.mpr (by simpa only [telescope_apply, Function.comp_apply] using congrFun hs' n)
      simpa only [telescope_apply, Function.comp_apply, map_sub, map_smul, sub_eq_zero] using kill h
    rw [← ht₀, congrFun (ht.injective (ht'.trans hw'.symm)) 0]
    exact kill ((hw 0).trans hs)
  have add {x x' y y'} (h : graph x y) (h' : graph x' y') : graph (x+x') (y+y') := by
    obtain ⟨s,t,a,rfl,rfl,hs,ht'⟩ := h
    obtain ⟨s',t',a',rfl,rfl,hs',ht''⟩ := h'
    exact ⟨s+s', t+t', a+a', rfl, rfl, by rw [map_add, hs, hs']; exact funext fun _ => (map_add ..).symm,
      by rw [map_add, ht', ht'']; exact funext fun _ => (map_add ..).symm⟩
  have smul (c : B) {x y} (h : graph x y) : graph (c • x) (c • y) := by
    obtain ⟨s,t,a,rfl,rfl,hs,ht'⟩ := h
    exact ⟨c • s, c • t, c • a, rfl, rfl, by
      rw [map_smul, hs]; exact funext fun _ => (j.map_smul c _).symm, by
      rw [map_smul, ht']; exact funext fun _ => (b.map_smul c _).symm⟩
  have uniq {x y z} (h : graph x y) (h' : graph x z) : y = z := by
    have hd := add h (smul (-1) h')
    simp only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at hd
    exact sub_eq_zero.mp (onlyZero hd)
  choose g hg using existsGraph
  let G : V →ₗ[B] T := ⟨⟨g, fun x y => uniq (hg _) (add (hg x) (hg y))⟩,
    fun c x => uniq (hg _) (smul c (hg x))⟩
  have ext' (a : M) : graph (j a) (b a) := by
    let w : ℕ → M := fun _ => a
    exact ⟨j ∘ w, b ∘ w, telescope M r w, rfl, rfl,
      funext (telescope_apply_compLeft r j w), funext (telescope_apply_compLeft r b w)⟩
  refine ⟨G, LinearMap.ext fun x => uniq (hg _) (ext' x), ?_⟩
  intro l hl
  apply LinearMap.ext
  intro x
  obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hg x
  have hh : telescope T r (l ∘ s) = b ∘ a := funext fun n => (telescope_apply_compLeft r l s n).trans
    ((congrArg l (congrFun hs' n)).trans (LinearMap.congr_fun hl _))
  exact (congrArg l hs.symm).trans ((congrFun (ht.injective (hh.trans ht'.symm)) 0).trans ht₀)
end

section
/-- A linear model for completion at a regular element has the ring extension property
for targets on which the telescope of that element is bijective. -/
private theorem principal_extend {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] (h : R) (hr : IsLeftRegular h)
    (e : AdicCompletion (Ideal.span {h}) R ≃ₗ[R] B)
    (he : ∀ x, e (AdicCompletion.of (Ideal.span {h}) R x) = algebraMap R B x)
    (b : R →+* T) (ht : Function.Bijective (telescope T (b h))) :
    ∃ g : B →+* T, g.comp (algebraMap R B) = b := by
  let := b.toAlgebra
  let I := Ideal.span {h}
  have ht' : Function.Bijective (telescope T h) := by
    have hw : ⇑(telescope T h) = ⇑(telescope T (b h)) := by
      funext s n; simp only [telescope_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply]
    rw [hw]; exact ht
  obtain ⟨hk,hq⟩ := principal_kernel_cokernel h hr
  have inj (l m : B →ₗ[R] T) (hl : l 1 = m 1) : l = m := by
    let j := AdicCompletion.of I R
    let b' := (l.comp e.toLinearMap).comp j
    obtain ⟨_, _, hu⟩ := telescope_extend j h hk.surjective hq ht' b'
    have same (x : R) : l (algebraMap R B x) = m (algebraMap R B x) := by
      rw [Algebra.algebraMap_eq_smul_one, l.map_smul, m.map_smul, hl]
    have eq := (hu (l.comp e.toLinearMap) rfl).trans (hu (m.comp e.toLinearMap)
      (LinearMap.ext fun x => by change m (e (j x)) = l (e (j x)); rw [he]; exact (same x).symm)).symm
    exact LinearMap.ext fun x => by obtain ⟨y,rfl⟩ := e.surjective x; exact LinearMap.congr_fun eq y
  obtain ⟨a,ha,_⟩ := telescope_extend (AdicCompletion.of I R) h hk.surjective hq ht'
    (Algebra.linearMap R T)
  let l := a.comp e.symm.toLinearMap
  have hl (x : R) : l (algebraMap R B x) = b x := by
    rw [← he]
    change a (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact LinearMap.congr_fun ha x
  have h1 : l 1 = 1 := by simpa only [map_one] using hl 1
  refine ⟨{ __ := l.toAddMonoidHom, map_one' := h1, map_mul' := fun x y => ?_ },
    RingHom.ext hl⟩
  have hm := inj (l.comp (Algebra.lmul R B x))
    (((Algebra.lmul R T) (l x)).comp l) (by
      change l (x * 1) = l x * l 1; rw [mul_one, h1, mul_one])
  exact LinearMap.congr_fun hm y
end

section

private theorem derived_radical {R : Type*} [CommRing R] {I : Ideal R}
    (hc : TauCeti.IsDerivedComplete I R) : TauCeti.IsDerivedComplete I.radical R := by
  apply TauCeti.isDerivedComplete_iff.mpr
  intro r hr
  obtain ⟨n,hn⟩ := hr
  let W := LinearMap.funLeft R R Nat.succ
  let V : Module.End R (ℕ → R) := r • W
  have hh : Function.Bijective ⇑(1 - V ^ n) := by
    rw [show V ^ n = r ^ n • W ^ n from smul_pow ..]
    exact (TauCeti.IsDerivedComplete.pi (fun _ : ℕ => hc)).bijective_one_sub_smul hn _
  have hneg : Function.Bijective ⇑(V ^ n - 1) :=
    (Module.End.isUnit_iff _).mp (by simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hh).neg)
  have hb : Function.Bijective ⇑(V - 1) := by
    constructor
    · intro x y hxy
      apply hneg.injective
      rw [← geom_sum_mul V n, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
    · intro y
      obtain ⟨x,hx⟩ := hneg.surjective y
      rw [← mul_geom_sum V n, mul_apply_eq_comp] at hx
      exact ⟨_, hx⟩
  have hEq : telescope R r = 1 - V := LinearMap.ext fun s => funext fun n => by
    rw [telescope_apply]; rfl
  rw [hEq]
  exact (Module.End.isUnit_iff _).mp (by simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hb).neg)

private theorem dense_linear_zero {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    {I : Ideal R} (hI : I.FG) (hc : TauCeti.IsDerivedComplete I T)
    (u : AdicCompletion I R →ₗ[R] T) (h : ∀ x, u (AdicCompletion.of I R x) = 0) :
    ∀ x, u x = 0 := by
  let X := AdicCompletion I R
  let K := u.ker
  have : IsAdicComplete I X := AdicCompletion.isAdicComplete hI
  have hd : TauCeti.IsDerivedComplete I X := TauCeti.IsDerivedComplete.of_isAdicComplete
  have hQ : TauCeti.IsDerivedComplete I (X ⧸ K) := by
    have h' := (hd.ker hc u).quotient_range hd K.subtype
    rwa [Submodule.range_subtype] at h'
  have hle : (AdicCompletion.of I R).range ≤ K := fun _ ⟨a,ha⟩ => ha ▸ h a
  have hs : K ⊔ I • (⊤ : Submodule R X) = ⊤ :=
    top_unique ((AdicCompletion.range_of_sup_smul_top_eq_top hI R).ge.trans
      (sup_le_sup_right hle _))
  have hz : Subsingleton (X ⧸ K) := hQ.subsingleton_of_smul_top_eq_top hI (by
    have hK : K.map K.mkQ = ⊥ := bot_unique fun _ ⟨a,ha,he⟩ => he ▸ (Submodule.Quotient.mk_eq_zero _).mpr ha
    have hm := congrArg (Submodule.map K.mkQ) hs
    simpa only [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr K.mkQ_surjective, hK, bot_sup_eq] using hm)
  exact fun x => (Submodule.Quotient.mk_eq_zero _).mp (hz.elim (K.mkQ x) 0)

private theorem derived_completion_ext {R T : Type*} [CommRing R] [CommRing T]
    {I : Ideal R} (hI : I.FG) (g f : AdicCompletion I R →+* T)
    (he : g.comp (algebraMap R _) = f.comp (algebraMap R _))
    (hc : TauCeti.IsDerivedComplete (I.map (f.comp (algebraMap R _))) T) : g = f := by
  let b := f.comp (algebraMap R _)
  let := b.toAlgebra
  let g' : AdicCompletion I R →ₐ[R] T := { toRingHom := g, commutes' := RingHom.congr_fun he }
  let f' : AdicCompletion I R →ₐ[R] T := { toRingHom := f, commutes' := fun _ => rfl }
  exact RingHom.ext fun x => sub_eq_zero.mp (dense_linear_zero hI
    (TauCeti.IsDerivedComplete.of_map (I := I) (S := T) hc) (g'.toLinearMap - f'.toLinearMap)
    (fun a => sub_eq_zero.mpr (RingHom.congr_fun he a)) x)

private theorem derived_delta_dense {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p R] [DeltaRing p B] [DeltaRing p T]
    {I : Ideal R} (hI : I.FG) (hp : (p : R) ∈ I)
    (e : AdicCompletion I R ≃+* B) (g : B →+* T)
    (hk : DeltaRing.IsDeltaMap p (e.toRingHom.comp (algebraMap R _)))
    (hb : DeltaRing.IsDeltaMap p ((g.comp e.toRingHom).comp (algebraMap R _)))
    (hc : TauCeti.IsDerivedComplete (I.map ((g.comp e.toRingHom).comp (algebraMap R _))) T) :
    DeltaRing.IsDeltaMap p g := by
  let X := AdicCompletion I R
  let b := (g.comp e.toRingHom).comp (algebraMap R X)
  let k := e.toRingHom.comp (algebraMap R X)
  let φ := DeltaRing.frobenius p T
  let := (φ.comp b).toAlgebra
  let u : X →ₗ[R] T :=
    { toFun x := g (DeltaRing.delta p (e x)) - DeltaRing.delta p (g (e x))
      map_add' x y := by
        simp only [map_add, DeltaRing.delta_add, DeltaRing.map_addCorrection]; abel
      map_smul' a x := by
        rw [Algebra.smul_def, Algebra.smul_def]
        simp only [map_mul, DeltaRing.delta_mul, map_add, map_pow, map_natCast,
          RingHom.id_apply, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          DeltaRing.frobenius_apply, φ, b]
        have he : g (DeltaRing.delta p (e (algebraMap R X a))) =
            DeltaRing.delta p (g (e (algebraMap R X a))) :=
          (congrArg g (hk.map_delta a)).symm.trans (hb.map_delta a)
        rw [he]; simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]; ring }
  have hφ : I.map (φ.comp b) ≤ I.map b := Ideal.map_le_iff_le_comap.mpr fun x hx => by
    change φ (b x) ∈ I.map b
    rw [DeltaRing.frobenius_apply]
    apply Ideal.add_mem
    · exact Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem b hx) _ (Fact.out : p.Prime).pos
    · apply Ideal.mul_mem_right
      simpa only [map_natCast] using Ideal.mem_map_of_mem b hp
  have hzero := dense_linear_zero hI
    (TauCeti.IsDerivedComplete.of_map (S := T) (I := I) (hc.of_le hφ)) u
    (fun a => sub_eq_zero.mpr ((congrArg g (hk.map_delta a)).symm.trans (hb.map_delta a)))
  refine ⟨fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  exact sub_eq_zero.mp (hzero y)
end

/-- Other primes already have invertible denominators in the target. Localizing the
ordinary factor at the preimage of the units keeps the coproduct in its own universe. -/
private theorem fractions_lift {T : Type*} [CommRing T]
    (b : U.formalFactor N p →+* T)
    (c : A →+* T) (hc : c = (b.comp (algebraMap P (U.formalFactor N p))).comp (algebraMap A P))
    (hJ : (H).map c ≤ Ring.jacobson T) :
    ∃ a : F →+* T, a.comp (U.factorEval_exists N p).exists.choose.toRingHom = b := by
  classical
  let C := U.formalFactor N p
  let B := U.formalTensor N
  let S := (IsUnit.submonoid T).comap b
  let V := Localization S
  let v : V →+* T := IsLocalization.lift (fun s : S => (s.property : IsUnit (b s)))
  have hv (x : C) : v (algebraMap C V x) = b x := IsLocalization.lift_eq _ _
  have hu (ℓ : Nat.Primes) (hℓ : ℓ ≠ p) (s : A) (hs : s ∈ N.primeDenoms A ℓ) :
      IsUnit (algebraMap P V (algebraMap A P s)) := by
    rw [IsScalarTower.algebraMap_apply P C V]
    apply IsLocalization.map_units V (⟨_, ?_⟩ : S)
    change IsUnit (b (algebraMap P C (algebraMap A P s)))
    rw [show b (algebraMap P C (algebraMap A P s)) = c s from RingHom.congr_fun hc.symm s]
    by_contra h
    obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits h
    let q := PrimeSpectrum.comap c ⟨m, hm.isPrime⟩
    have hH : H ≤ q.asIdeal := Ideal.map_le_iff_le_comap.mp (hJ.trans (Ring.jacobson_le_of_isMaximal m))
    have hc' := (Nat.coprime_primes p.property ℓ.property).mpr (fun he => hℓ (Subtype.ext he.symm))
    have hcop : IsCoprime (p.val : A) (ℓ.val : A) := by
      simpa only [map_natCast] using hc'.isCoprime.map (Int.castRingHom A)
    exact primeDenoms_outside N q (le_sup_right.trans hH) ℓ
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop
        (hH (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))) hs hsm
  let m (ℓ : Nat.Primes) : U.formalFactor N ℓ ⟶ CommAlgCat.of P V :=
    if h : ℓ = p then eqToHom (congrArg (U.formalFactor N) h) ≫
      CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V)
    else CommAlgCat.ofHom (({ toRingHom := IsLocalization.lift (primeDenoms_units_of_base N ℓ (hu ℓ h))
                              commutes' := IsLocalization.lift_eq _ } :
      Localization (N.primeDenoms P ℓ) →ₐ[P] V).comp (factorEval_toLocalization N U ℓ).choose)
  let j := (Sigma.desc m).hom
  have hj (x : C) : j ((Sigma.ι (U.formalFactor N) p).hom x) = algebraMap C V x := by
    have hm := Sigma.ι_comp_desc m p
    have hpos : m p = eqToHom (congrArg (U.formalFactor N) (show p = p from rfl)) ≫
        CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V) := dite_eq_left (c := p = p) rfl
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm.trans
      (hpos.trans (Category.id_comp (CommAlgCat.ofHom (IsScalarTower.toAlgHom P C V)))))) x
  let g := v.comp j.toRingHom
  have hg (x : A) : g (algebraMap P B (algebraMap A P x)) = c x := by
    rw [hc]
    exact (congrArg v (j.commutes _)).trans ((congrArg v
      (IsScalarTower.algebraMap_apply P C V _)).trans (hv _))
  have hker : RingHom.ker (U.evaluation N).toRingHom ≤ RingHom.ker g := by
    intro x hx
    apply eq_zero_of_localization
    intro m hm
    let Q := PrimeSpectrum.comap g ⟨m, hm.isPrime⟩
    have hQ : G.I ≤ Q.asIdeal.comap ((algebraMap P B).comp (algebraMap A P)) := fun a ha =>
      show g (algebraMap P B (algebraMap A P a)) ∈ m from
        hg a ▸ Ring.jacobson_le_of_isMaximal m (hJ (Ideal.mem_map_of_mem c (Ideal.mem_sup_right ha)))
    have hz := RingHom.mem_ker.mp (evaluation_ker_local N U Q hQ hx)
    let l := Localization.localRingHom Q.asIdeal m g rfl
    exact (Localization.localRingHom_to_map Q.asIdeal m g rfl x).symm.trans
      ((congrArg l hz).trans (map_zero _))
  let a := (U.evaluation N).toRingHom.liftOfSurjective (U.evaluation_surjective N) ⟨g, hker⟩
  refine ⟨a, RingHom.ext fun x => ?_⟩
  change a ((U.factorEval_exists N p).exists.choose x) = _
  rw [← evaluation_factor N U]
  exact ((U.evaluation N).toRingHom.liftOfSurjective_comp_apply _ _ _).trans
    ((congrArg v (hj x)).trans (hv x))

private theorem lift_ordinary_completion {B T : Type*} [CommRing B] [CommRing T]
    (J : Ideal B) (hpr : J = ⊥ ∨ ∃ r : B, IsLeftRegular r ∧ J = Ideal.span {r})
    (b : B →+* T) (hc : TauCeti.IsDerivedComplete (J.map b) T) :
    ∃ g : AdicCompletion J B →+* T, g.comp (algebraMap B _) = b := by
  rcases hpr with rfl | ⟨r,hr,rfl⟩
  · let e := AdicCompletion.ofAlgEquiv (⊥ : Ideal B)
    exact ⟨b.comp e.symm.toRingEquiv.toRingHom,
      RingHom.ext fun x => congrArg b (e.symm_apply_apply x)⟩
  · exact principal_extend r hr (LinearEquiv.refl _ _) (fun _ => rfl) b
      (hc.bijective (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))

private theorem completion_lift_of_fractions {T : Type*} [CommRing T]
    (a : F →+* T) (c : A →+* T)
    (h : c = a.comp ((algebraMap P F).comp (algebraMap A P)))
    (hc : TauCeti.IsDerivedComplete ((H).map c) T) :
    ∃ g : D →+* T, (g.comp (algebraMap E D)).comp (N.toEnvelope L U.K).toRingHom = a := by
  let J := N.fractionIdeal L U.K
  have he : J = G.I.map ((algebraMap P F).comp (algebraMap A P)) := Ideal.map_map _ _
  have hpr : J = ⊥ ∨ ∃ r : F, IsLeftRegular r ∧ J = Ideal.span {r} := by
    rcases N.principal with hI | ⟨r,hr,hI⟩
    · exact Or.inl (by rw [he, hI, Ideal.map_bot])
    · exact Or.inr ⟨_, fraction_regular N U hr, by rw [he, hI, Ideal.map_span, Set.image_singleton]; rfl⟩
  have hJ : J.map a ≤ (H).map c := by rw [he, Ideal.map_map, ← h]; exact Ideal.map_mono le_sup_right
  obtain ⟨l,hl⟩ := lift_ordinary_completion J hpr a (hc.of_le hJ)
  let l' : E →+* T := l
  obtain ⟨hp, e, he'⟩ := envelope_p_model N U p
  have ht : Function.Bijective (telescope T (l' (p.val : E))) := by
    rw [map_natCast]
    apply hc.bijective
    simpa only [map_natCast] using Ideal.mem_map_of_mem c
      (show (p.val : A) ∈ H from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨g,hg⟩ := principal_extend _ hp e he' l' ht
  exact ⟨g, by rw [hg]; exact hl⟩

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. Extend compatible δ-maps from the ordinary formal
factor and the completed coefficients across the (p,I)-adic completion of the factor.
This case concerns an oriented, derived-complete prism whose underlying ring is
not classically complete at the image of the coefficient ideal. -/
private theorem extend_factor_to_noncomplete_prism
    (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (i : Pp →+* D)
    (hi : DeltaRing.IsDeltaMap p.val i)
    (e : AdicCompletion ((HP).map (algebraMap P (U.formalFactor N p))) (U.formalFactor N p) ≃+* D)
    (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : Prism p.val T)
    (f : Pp →+* T) (hf : DeltaRing.IsDeltaMap p.val f)
    (hn : ¬ IsAdicComplete ((HP).map (f.comp (algebraMap P Pp))) T)
    (hZ : Z.ideal = Ideal.span {f (algebraMap P Pp (algebraMap A P (N.d p)))}) :
    letI := factorDelta N U p
    let C := U.formalFactor N p
    let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
    DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) →
    ∀ b : C →+* T, DeltaRing.IsDeltaMap p.val b → b.comp (algebraMap P C) = f.comp (algebraMap P Pp) →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ g.comp i = f ∧ g.comp k = b := by
  let := factorDelta N U p
  let C := U.formalFactor N p
  let HC := (HP).map (algebraMap P C)
  let k := e.toRingHom.comp (algebraMap C (AdicCompletion HC C))
  change DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) → _
  intro hk hki b hb hb₀
  let c := (f.comp (algebraMap P Pp)).comp (algebraMap A P)
  have hZ' : (Ideal.span {(p.val : A)} ⊔ G.J p).map c = Ideal.span {(p.val : T)} ⊔ Z.ideal := by
    rw [Ideal.map_sup, ← N.generates p, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, map_natCast, hZ]
    rfl
  have hT : TauCeti.IsDerivedComplete ((H).map c) T := by
    apply (derived_radical Z.isDerivedComplete).of_le
    rw [← hZ']
    exact (Ideal.map_mono (show H ≤ (Ideal.span {(p.val : A)} ⊔ G.J p).radical by
      rw [← G.radical_eq]; exact Ideal.le_radical)).trans (Ideal.map_radical_le ..)
  have hc : c = (b.comp (algebraMap P C)).comp (algebraMap A P) := congrArg (·.comp (algebraMap A P)) hb₀.symm
  let v := (U.factorEval_exists N p).exists.choose
  obtain ⟨a,ha⟩ := fractions_lift N U p b c hc hT.le_jacobson
  have hva : c = a.comp ((algebraMap P F).comp (algebraMap A P)) := by
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun hc x).trans ((RingHom.congr_fun ha (algebraMap P C (algebraMap A P x))).symm.trans
      (congrArg a (v.commutes _)))
  obtain ⟨g₀,hg₀⟩ := completion_lift_of_fractions N U p a c hva hT
  obtain ⟨e₀,he₀⟩ := factorCompletion_equiv N U p
  let g := (g₀.comp e₀.toRingEquiv.toRingHom).comp e.symm.toRingHom
  have hgk : g.comp k = b := by
    apply RingHom.ext
    intro x
    change g₀ (e₀ (e.symm (e (AdicCompletion.of HC C x)))) = b x
    rw [e.symm_apply_apply, he₀]
    exact (RingHom.congr_fun hg₀ (v x)).trans (RingHom.congr_fun ha x)
  have hJ : HC.map b = (H).map c := by
    dsimp only [HC]
    rw [Ideal.map_map, hb₀, Ideal.map_map]
  have hfg : (HP).FG := Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _
  have hp : (p.val : C) ∈ HC := by
    have hP : (p.val : P) ∈ HP := by
      simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap A P)
        (show (p.val : A) ∈ H from Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap P C) hP
  have hh : (g.comp e.toRingHom).comp (algebraMap C _) = b := hgk
  have hg := derived_delta_dense (hfg.map _) hp e g hk (hh.symm ▸ hb) (hh.symm ▸ hJ.symm ▸ hT)
  have hgP : (g.comp i).comp (algebraMap P Pp) = f.comp (algebraMap P Pp) := by
    rw [RingHom.comp_assoc, ← hki, ← RingHom.comp_assoc, hgk, hb₀]
  have hP : (HP).map (f.comp (algebraMap P Pp)) = (H).map c := Ideal.map_map _ _
  refine ⟨g, ⟨hg, derived_completion_ext hfg _ _ hgP (hP.symm ▸ hT), hgk⟩, ?_⟩
  rintro l ⟨_,_,hl⟩
  have eq := derived_completion_ext (hfg.map (algebraMap P C)) (l.comp e.toRingHom) (g.comp e.toRingHom)
    (hl.trans hgk.symm) (hh.symm ▸ hJ.symm ▸ hT)
  exact RingHom.ext fun x => by
    obtain ⟨y,rfl⟩ := e.surjective x
    exact RingHom.congr_fun eq y

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. Extend compatible δ-maps from the ordinary formal
factor and the completed coefficients across the (p,I)-adic completion of the factor.
The target is an oriented prism. Its completeness is the derived completeness in the
definition of a prism. -/
private theorem extend_factor_to_prism
    (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (i : Pp →+* D)
    (hi : DeltaRing.IsDeltaMap p.val i)
    (e : AdicCompletion ((HP).map (algebraMap P (U.formalFactor N p))) (U.formalFactor N p) ≃+* D)
    (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : Prism p.val T)
    (f : Pp →+* T) (hf : DeltaRing.IsDeltaMap p.val f)
    (hZ : Z.ideal = Ideal.span {f (algebraMap P Pp (algebraMap A P (N.d p)))}) :
    letI := factorDelta N U p
    let C := U.formalFactor N p
    let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
    DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) →
    ∀ b : C →+* T, DeltaRing.IsDeltaMap p.val b → b.comp (algebraMap P C) = f.comp (algebraMap P Pp) →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ g.comp i = f ∧ g.comp k = b := by
  let := factorDelta N U p
  let C := U.formalFactor N p
  let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
  change DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) → _
  intro hk hki b hb hb₀
  let J := (HP).map (f.comp (algebraMap P Pp))
  by_cases hc : IsAdicComplete J T
  · let := hc
    have hfg : (HP).FG := Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _
    have hpH : (p.val : A) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    have hpP : (p.val : P) ∈ HP := by simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap A P) hpH
    have hpC : (p.val : C) ∈ (HP).map (algebraMap P C) := by
      simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap P C) hpP
    have hJ : ((HP).map (algebraMap P C)).map b = J := by rw [Ideal.map_map, hb₀]
    obtain ⟨g, ⟨hg, hgk⟩, hu⟩ := complete_delta_lift (hfg.map _) hpC e k rfl hk b hb hJ.le
    have hgP : (g.comp i).comp (algebraMap P Pp) = f.comp (algebraMap P Pp) := by
      rw [RingHom.comp_assoc, ← hki, ← RingHom.comp_assoc, hgk, hb₀]
    exact ⟨g, ⟨hg, completion_ext hfg (J := J) hgP le_rfl, hgk⟩, fun g' h => hu g' ⟨h.1, h.2.2⟩⟩
  · exact extend_factor_to_noncomplete_prism N U p δP δD i hi e T Z f hf hc hZ hk hki b hb hb₀

private theorem lift_marked_delta_map
    (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D) (i : Pp →+* D)
    (hP : ∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta L.lambda p x))
    (hδ : DeltaRing.IsDeltaMap p.val i)
    (e : AdicCompletion ((HP).map (algebraMap P (U.formalFactor N p))) (U.formalFactor N p) ≃+* D)
    (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : Prism p.val T)
    (f : Pp →+* T) (hf : DeltaRing.IsDeltaMap p.val f)
    (hm : ((Ideal.span {algebraMap A P (N.d p)} ⊔ U.K.map (L.special.adamsRingHom p.property.ne_zero)).map
      (algebraMap P Pp)).map f ≤ Z.ideal) :
    letI := factorDelta N U p
    let C := U.formalFactor N p
    let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
    DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) →
      ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ g.comp i = f := by
  let := factorDelta N U p
  let C := U.formalFactor N p
  let k := e.toRingHom.comp (algebraMap C (AdicCompletion ((HP).map (algebraMap P C)) C))
  change DeltaRing.IsDeltaMap p.val k → k.comp (algebraMap P C) = i.comp (algebraMap P Pp) → _
  intro hk hki
  let f₀ := f.comp (algebraMap P Pp)
  have hf₀ (x : P) : f₀ (canonicalDelta L.lambda p x) = DeltaRing.delta p.val (f₀ x) :=
    (congrArg f (hP x).symm).trans (hf.map_delta _)
  let M := Ideal.span {algebraMap A P (N.d p)} ⊔ U.K.map (L.special.adamsRingHom p.property.ne_zero)
  have hm₀ : M.map f₀ ≤ Z.ideal := (Ideal.map_map (algebraMap P Pp) f (I := M)) ▸ hm
  have hZ := marked_target_orientation N U p Z f₀ hf₀ hm₀
  let o : Z.Orientation := ⟨_, hZ⟩
  have hy (j : Fin U.equations.length) : f₀ (algebraMap A P (N.d p)) ∣ f₀ (L.lambda.adams p.val (U.equations.get j)) := by
    have hx : U.equations.get j ∈ U.K := by
      rw [K, U.kernel]; exact Ideal.mem_sup_right (Ideal.subset_span (List.get_mem _ _))
    apply Ideal.mem_span_singleton.mp
    rw [← hZ]
    have he := hm₀ (Ideal.mem_map_of_mem f₀ (Ideal.mem_sup_right
      (Ideal.mem_map_of_mem (L.special.adamsRingHom p.property.ne_zero) hx)))
    simpa only [L.special.coe_adamsRingHom] using he
  obtain ⟨b, ⟨hb, hb₀⟩, hbuni⟩ := factor_maps_of_divisions N U p f₀ hf₀ o.isRegular.left hy
  obtain ⟨g, ⟨hg, hgi, hgk⟩, huni⟩ := extend_factor_to_prism N U p δP δD i hδ e T Z f hf hZ hk hki b hb hb₀
  refine ⟨g, ⟨hg, hgi⟩, fun g' ⟨hg', hgi'⟩ => huni g' ⟨hg', hgi', hbuni _ ⟨hg'.comp hk, ?_⟩⟩⟩
  rw [RingHom.comp_assoc, hki, ← RingHom.comp_assoc, hgi']

end

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. Over the ordinary model of Bₚ of Theorem 1.2.2,
the completed pair has marked ideal (dₚ,φₚ(K)). The completed envelope is a
bounded prism and is initial for δ-maps of this pair into prisms. -/
theorem primewise_prismaticEnvelope :
    letI := G.completedDeltaRing p (N.bounded p)
    let marked := (Ideal.span {algebraMap A P (N.d p)} ⊔
      U.K.map (L.special.adamsRingHom p.property.ne_zero)).map (algebraMap P Pp)
    ∃ (δP : DeltaRing p.val Pp) (δD : DeltaRing p.val D)
      (a : Ap →+* Pp) (i : Pp →+* D),
      letI := δP
      letI := δD
      (∀ x : P, δP.delta (algebraMap P Pp x) = algebraMap P Pp (canonicalDelta L.lambda p x)) ∧
      a.comp (algebraMap A Ap) = (algebraMap P Pp).comp (algebraMap A P) ∧
      i.comp (algebraMap P Pp) = (algebraMap E D).comp (algebraMap P E) ∧
      DeltaRing.IsDeltaMap p.val a ∧ DeltaRing.IsDeltaMap p.val i ∧
      ∃ Q : Prism p.val D, Q.IsBounded ∧
        Q.ideal = Ideal.span {i (a (algebraMap A Ap (N.d p)))} ∧
        marked.map i ≤ Q.ideal ∧
        ∀ (T : Type t) [CommRing T] [DeltaRing p.val T] (Z : Prism p.val T)
          (f : Pp →+* T), DeltaRing.IsDeltaMap p.val f → marked.map f ≤ Z.ideal →
          ∃! g : D →+* T, DeltaRing.IsDeltaMap p.val g ∧ Q.ideal.map g ≤ Z.ideal ∧
            g.comp i = f := by
  let b := (algebraMap P E).comp (algebraMap A P)
  let c := (algebraMap E D).comp b
  let := G.completedDeltaRing p (N.bounded p)
  obtain ⟨δP, δD, a, i, hP, ha, hi, hδa, hδi, eC, hk, hki⟩ := completed_delta_maps N U p
  let := δP
  let := δD
  have Hc : (i.comp a).comp (algebraMap A Ap) = c := by
    rw [RingHom.comp_assoc, ha, ← RingHom.comp_assoc, hi, RingHom.comp_assoc]
  obtain ⟨dA, hdA⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  let := dA
  have hδ : DeltaRing.IsDeltaMap p.val (algebraMap A Ap) := ⟨fun x => by
    change algebraMap A Ap (dA.delta x) = _
    rw [hdA, G.completedDeltaRing_apply]⟩
  have hφ : c.comp (G.phi p) = (DeltaRing.frobenius p.val D).comp c := by
    have hg := ((hδi.comp hδa).comp hδ).comp_frobenius
    have he : DeltaRing.frobenius p.val A = G.phi p := by
      apply RingHom.ext
      intro x
      rw [DeltaRing.frobenius_apply, GlobalPrism.phi, G.special.coe_adamsRingHom,
        adams_eq_pow_add_delta G.lambda G.special p x]
      exact congrArg (fun y => x ^ p.val + (p.val : A) * y) (congrFun hdA x)
    rwa [Hc, he] at hg
  have hfg : (HP).FG := Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _
  have hc : IsAdicComplete ((H).map c) D := by
    have he : (HE).map (algebraMap E D) = (H).map c := by simp only [Ideal.map_map, c, b]
    rw [← he]
    exact (IsAdicComplete.map_algebraMap_iff HE D).mpr (AdicCompletion.isAdicComplete (hfg.map _))
  obtain ⟨Q, hbound, hQ⟩ := prism_of_flat_complete N p c (envelope_completion_flat N U p) hc hφ
  have he : Q.ideal = Ideal.span {i (a (algebraMap A Ap (N.d p)))} := by
    rw [hQ, ← N.generates p, Ideal.map_span, Set.image_singleton, ← Hc]
    rfl
  refine ⟨δP, δD, a, i, hP, ha, hi, hδa, hδi, Q, hbound, he, ?_, ?_⟩
  · let K' := Ideal.span {algebraMap A P (N.d p)} ⊔ U.K.map (L.special.adamsRingHom p.property.ne_zero)
    let k := (algebraMap E D).comp (N.toEnvelope L U.K).toRingHom
    calc (K'.map (algebraMap P Pp)).map i = K'.map (i.comp (algebraMap P Pp)) := Ideal.map_map _ _
      _ = K'.map (k.comp (algebraMap P F)) := congrArg K'.map hi
      _ ≤ Ideal.span {c (N.d p)} := marked_le_span N U p k
      _ = Q.ideal := by rw [hQ, ← N.generates p, Ideal.map_span, Set.image_singleton]
  · intro T _ _ Z f hf hm
    obtain ⟨g, ⟨hg, hgi⟩, huni⟩ := lift_marked_delta_map N U p δP δD i hP hδi eC T Z f hf hm hk hki
    refine ⟨g, ⟨hg, ?_, hgi⟩, fun g' hg' => huni g' ⟨hg'.1, hg'.2.2⟩⟩
    rw [he, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    change (g.comp i) (a (algebraMap A Ap (N.d p))) ∈ Z.ideal
    rw [hgi]
    have ha' := RingHom.congr_fun ha (N.d p)
    change a (algebraMap A Ap (N.d p)) = _ at ha'
    rw [ha']
    exact hm (Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem (algebraMap P Pp)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))

end AdamsPresentation
end Masullo.ADIV
