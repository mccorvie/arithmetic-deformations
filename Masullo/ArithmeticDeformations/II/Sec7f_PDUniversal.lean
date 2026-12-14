module

public import Masullo.Foundations.DividedPowers.Factorial
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DividedPowerDerivation
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
import Masullo.ArithmeticDeformations.II.Sec7f_PDUniversal_Imports

/-!
# Extending the distinguished derivation before factorial completion

ADII v1, Proposition 7.2.2, pp. 15–16 (`prop:classfun`, TeX lines 898–920).
The ordinary envelope of `(P, J)` is taken over `P` with zero PD ideal. The derivations are
relative to ℤ, so the map from `P` to a first-order extension can have a nonzero
second component.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.PDVertical

open Crystalline

universe u v w

section OrdinaryEnvelope

variable {P : Type u} [CommRing P] {J : Ideal P}

/-- Over the zero PD ideal the structure map is determined by the map on the
presentation. In particular we are free to lift the graph of a derivation. -/
private theorem lift_pair
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    (T : DividedPowerRing.{u}) (f : P →+* T)
    (hf : J.map f ≤ T.ideal) :
    ∃ g : E.object →+* T, g.comp E.algebraMap.toRingHom = f ∧
      E.object.dividedPowers.IsDPMorphism T.dividedPowers g := by
  have hpd : (botDPRing P).dividedPowers.IsDPMorphism T.dividedPowers f :=
    DividedPowers.IsDPMorphism.on_span _ _ (S := ∅) Ideal.span_empty.symm
      (fun x hx ↦ (Set.notMem_empty x hx).elim) (fun x hx ↦ (Set.notMem_empty x hx).elim)
  let a := DividedPowers.DPMorphism.mk' hpd
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id P) hJ)
      (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom f hf, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (E.homEquiv T a).symm t
  refine ⟨g.val.toRingHom, ?_, g.val.isDPMorphism⟩
  have he := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at he
  exact congrArg IdealPair.Hom.toRingHom he

private theorem hom_ext
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    (T : DividedPowerRing.{u}) {f g : E.object →+* T}
    (hf : E.object.dividedPowers.IsDPMorphism T.dividedPowers f)
    (hg : E.object.dividedPowers.IsDPMorphism T.dividedPowers g)
    (h : ∀ x : P, f (E.algebraMap.toRingHom x) = g (E.algebraMap.toRingHom x)) : f = g := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hf) (.mk' hg) ?_ (RingHom.ext h))
  apply DividedPowers.DPMorphism.ext
  funext x
  change f (E.structureMap.toRingHom x) = g (E.structureMap.toRingHom x)
  rw [← E.algebraMap_comp]
  exact h x

end OrdinaryEnvelope

section FirstOrder

variable {B : DividedPowerRing.{u}} {M : Type u} [AddCommGroup M] [Module B M]
  [Module Bᵐᵒᵖ M] [IsCentralScalar B M]

private theorem extension_dpow (k : ℕ) (z : TrivSqZeroExt B M)
    (hz : z ∈ firstOrderExtensionIdeal B M) :
    (firstOrderExtension_dividedPowers B M).choose.dpow (k + 1) z =
      (B.dividedPowers.dpow (k + 1) z.fst, B.dividedPowers.dpow k z.fst • z.snd) := by
  cases k with
  | zero =>
    have hz' : z.fst ∈ B.ideal := hz
    rw [(firstOrderExtension_dividedPowers B M).choose.dpow_one hz,
      B.dividedPowers.dpow_one hz', B.dividedPowers.dpow_zero hz', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨h₁, h₂⟩ :=
      (firstOrderExtension_dividedPowers B M).choose_spec.1 (k + 2) z (by omega) hz
    exact TrivSqZeroExt.ext h₁ h₂

private theorem projection_pd :
    (firstOrderExtension_dividedPowers B M).choose.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B M).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn z hz ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow (B := B) k z hz)).symm

/-- The second coordinate of a PD section satisfies the PD chain rule, and
conversely the chain rule makes the graph a PD map. -/
private theorem graph_pd_iff (g : B →+* TrivSqZeroExt B M) (hg : ∀ x, (g x).fst = x) :
    B.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers B M).choose g ↔
      ∀ (k : ℕ) (x : B), x ∈ B.ideal →
        (g (B.dividedPowers.dpow (k + 1) x)).snd = B.dividedPowers.dpow k x • (g x).snd := by
  rw [DividedPowers.isDPMorphism_iff]
  have hmem (x : B) (hx : x ∈ B.ideal) : g x ∈ firstOrderExtensionIdeal B M := by
    change (g x).fst ∈ B.ideal
    rwa [hg]
  refine ⟨fun h k x hx ↦ ?_, fun h ↦
    ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn x hx ↦ ?_⟩⟩
  · have he := h.2 (k + 1) (Nat.succ_ne_zero k) x hx
    rw [extension_dpow k _ (hmem x hx), hg] at he
    exact (congrArg TrivSqZeroExt.snd he).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [extension_dpow k _ (hmem x hx), hg]
    exact TrivSqZeroExt.ext (hg _).symm (h k x hx).symm

end FirstOrder

section SmallCoefficients

variable {P : Type u} [CommRing P] {J : Ideal P}

/-- The first projection of the lift of the graph is the identity by initiality. -/
private theorem lift_graph
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type u} [AddCommGroup M] [Module E.object M]
    [Module E.objectᵐᵒᵖ M] [IsCentralScalar E.object M]
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M) :
    ∃ g : E.object →+* TrivSqZeroExt E.object M,
      E.object.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers E.object M).choose g ∧
      (∀ x, (g x).fst = x) ∧ ∀ p, (g (E.algebraMap.toRingHom p)).snd = d p := by
  let _ := Module.compHom M E.algebraMap.toRingHom
  let f := E.algebraMap.toRingHom
  let T := DividedPowerRing.of (TrivSqZeroExt E.object M) _
    (firstOrderExtension_dividedPowers E.object M).choose
  let g₀ : P →+* TrivSqZeroExt E.object M :=
    { toFun := fun p ↦ (f p, d p)
      map_one' := TrivSqZeroExt.ext (map_one f) d.map_one_eq_zero
      map_mul' := fun x y ↦ TrivSqZeroExt.ext (map_mul f x y) (by
        change d (x * y) = f x • d y + MulOpposite.op (f y) • d x
        rw [op_smul_eq_smul]
        exact d.leibniz x y)
      map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero d)
      map_add' := fun x y ↦ TrivSqZeroExt.ext (map_add f x y) (map_add d x y) }
  obtain ⟨g, hg, hpd⟩ := lift_pair E T g₀ (Ideal.map_le_iff_le_comap.mpr fun p hp ↦
    show f p ∈ E.object.ideal from E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hp))
  have hfst : (TrivSqZeroExt.fstHom E.object E.object M).toRingHom.comp g =
      RingHom.id E.object :=
    hom_ext E E.object (projection_pd.comp _ hpd)
      (DividedPowers.DPMorphism.id _).isDPMorphism
      (fun p ↦ congrArg TrivSqZeroExt.fst (DFunLike.congr_fun hg p))
  exact ⟨g, hpd, fun x ↦ DFunLike.congr_fun hfst x,
    fun p ↦ congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hg p)⟩

private theorem existsUnique_small
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type u} [AddCommGroup M] [Module E.object M]
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M) :
    ∃! D : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M,
      ∀ p : P, D (E.algebraMap.toRingHom p) = d p := by
  let _ : Module E.objectᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite E.object).symm.toRingHom
  let _ : IsCentralScalar E.object M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨g, hpd, hfst, hsnd⟩ := lift_graph E d
  let L := ((TrivSqZeroExt.sndHom E.object M).toAddMonoidHom.comp
    g.toAddMonoidHom).toIntLinearMap
  let D : Derivation ℤ E.object M := Derivation.mk' L (fun x y ↦ by
    change (g (x * y)).snd = x • (g y).snd + y • (g x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hfst, hfst])
  let Δ : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M :=
    { toDerivation := D
      map_ringHom' := D.map_algebraMap
      map_dpow' := fun n hn x hx ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact (graph_pd_iff g hfst).mp hpd k x hx }
  refine ⟨Δ, hsnd, fun D' hD' ↦ ?_⟩
  let g' : E.object →+* TrivSqZeroExt E.object M :=
    { toFun := fun x ↦ (x, D' x)
      map_one' := TrivSqZeroExt.ext rfl D'.toDerivation.map_one_eq_zero
      map_mul' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.leibniz x y)
      map_zero' := TrivSqZeroExt.ext rfl D'.map_zero
      map_add' := fun x y ↦ TrivSqZeroExt.ext rfl (D'.map_add x y) }
  have hpd' := (graph_pd_iff g' (fun _ ↦ rfl)).mpr
    (fun k x hx ↦ D'.map_dpow (k + 1) (Nat.succ_pos k) x hx)
  have he : g' = g := hom_ext E (.of (TrivSqZeroExt E.object M) _
      (firstOrderExtension_dividedPowers E.object M).choose) hpd' hpd
    (fun p ↦ TrivSqZeroExt.ext (hfst _).symm ((hD' p).trans (hsnd p).symm))
  exact DividedPowerDerivation.ext fun x ↦
    congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he x)

end SmallCoefficients

section Coefficients

/-- To use the envelope's same-universe universal property, factor through
the span of the values. This also applies to the difference of two extensions. -/
private theorem factor_derivation {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {M : Type v} [AddCommGroup M] [Module S M]
    (d : letI := Module.compHom M f
         Derivation ℤ R M) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module S L) (i : L →ₗ[S] M)
      (d' : letI := Module.compHom L f
            Derivation ℤ R L), Function.Injective i ∧ ∀ x, i (d' x) = d x := by
  let _ := Module.compHom M f
  let N := Submodule.span S (Set.range d)
  have : Small.{u} N := Submodule.small_span _
  let e := Shrink.linearEquiv.{u} S N
  let i := N.subtype.comp e.toLinearMap
  have hi : Function.Injective i := N.subtype_injective.comp e.injective
  let _ := Module.compHom (Shrink.{u} N) f
  let g : R →ₗ[ℤ] Shrink.{u} N := (e.symm.toLinearMap.restrictScalars ℤ).comp
    (d.toLinearMap.codRestrict (N.restrictScalars ℤ)
      (fun x ↦ Submodule.subset_span (Set.mem_range_self x)))
  have hg (x : R) : i (g x) = d x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨d x, Submodule.subset_span (Set.mem_range_self x)⟩)
  refine ⟨Shrink.{u} N, inferInstance, inferInstance, i, Derivation.mk' g ?_, hi, hg⟩
  intro x y
  apply hi
  change i (g (x * y)) = i (f x • g y + f y • g x)
  rw [hg, map_add, map_smul, map_smul, hg, hg]
  exact d.leibniz x y

private def postcompose {B : DividedPowerRing.{u}} {M : Type v} {N : Type w}
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (D : DividedPowerDerivation ℤ B (algebraMap ℤ B) M) (i : M →ₗ[B] N) :
    DividedPowerDerivation ℤ B (algebraMap ℤ B) N where
  toDerivation := i.compDer D.toDerivation
  map_ringHom' := (i.compDer D.toDerivation).map_algebraMap
  map_dpow' n hn x hx := by
    change i (D _) = _ • i (D x)
    rw [D.map_dpow n hn x hx, map_smul]

end Coefficients

section Extension

variable {P : Type u} [CommRing P] {J : Ideal P}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Two PD derivations agree on the
ordinary envelope as soon as they agree on the presentation. -/
theorem envelopeDerivation_ext
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type v} [AddCommGroup M] [Module E.object M]
    {D D' : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M}
    (h : ∀ p : P, D (E.algebraMap.toRingHom p) = D' (E.algebraMap.toRingHom p)) :
    D = D' := by
  let Δ := D - D'
  obtain ⟨L, _, _, i, d, hi, hd⟩ :=
    factor_derivation (RingHom.id E.object) (M := M) Δ.toDerivation
  let δ : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) L :=
    { toDerivation := d
      map_ringHom' := d.map_algebraMap
      map_dpow' := fun n hn x hx ↦ by
        apply hi
        rw [map_smul, hd, hd]
        exact Δ.map_dpow n hn x hx }
  have hδ (p : P) : δ (E.algebraMap.toRingHom p) = 0 := by
    apply hi
    rw [map_zero]
    exact (hd _).trans (sub_eq_zero.mpr (h p))
  have hz : δ = 0 := (existsUnique_small E (M := L) 0).unique hδ (fun _ ↦ rfl)
  apply DividedPowerDerivation.ext
  intro x
  apply sub_eq_zero.mp
  refine (hd x).symm.trans ?_
  change i (δ x) = 0
  rw [hz]
  exact map_zero i

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A ℤ-derivation on the presentation
with values in an envelope module extends uniquely by the PD chain rule. -/
theorem existsUnique_envelopeDerivation
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type v} [AddCommGroup M] [Module E.object M]
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M) :
    ∃! D : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M,
      ∀ p : P, D (E.algebraMap.toRingHom p) = d p := by
  obtain ⟨L, _, _, i, d', _, hi⟩ := factor_derivation E.algebraMap.toRingHom d
  obtain ⟨D, hD⟩ := (existsUnique_small E d').exists
  have he (p : P) : postcompose D i (E.algebraMap.toRingHom p) = d p :=
    (congrArg i (hD p)).trans (hi p)
  exact ⟨postcompose D i, he, fun _ h ↦ envelopeDerivation_ext E
    (fun p ↦ (h p).trans (he p).symm)⟩

end Extension

section Naturality

private def precompose {B : DividedPowerRing.{u}} {T : DividedPowerRing.{v}}
    (φ : DividedPowers.DPMorphism B.dividedPowers T.dividedPowers)
    {N : Type w} [AddCommGroup N] [Module T N]
    (D : DividedPowerDerivation ℤ T (algebraMap ℤ T) N) :
    letI := Module.compHom N φ.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) N :=
  letI := Module.compHom N φ.toRingHom
  let d : Derivation ℤ B N :=
    Derivation.mk' (D.toDerivation.toLinearMap.comp φ.toRingHom.toIntAlgHom.toLinearMap)
      (fun x y ↦ by
        change D (φ.toRingHom (x * y)) = _
        rw [map_mul]
        exact D.leibniz _ _)
  { toDerivation := d
    map_ringHom' := d.map_algebraMap
    map_dpow' := fun n hn x hx ↦ by
      have hx' : φ.toRingHom x ∈ T.ideal := φ.ideal_comp (Ideal.mem_map_of_mem _ hx)
      change D (φ.toRingHom (B.dividedPowers.dpow n x)) =
        φ.toRingHom (B.dividedPowers.dpow (n - 1) x) • D (φ.toRingHom x)
      rw [φ.isDPMorphism.map_dpow hx, D.map_dpow n hn _ hx', φ.isDPMorphism.map_dpow hx] }

variable {P : Type u} [CommRing P] {J : Ideal P}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The same extension property holds
with coefficients in a module over a PD target, restricted along the given PD map. -/
theorem existsUnique_envelopeDerivation_along
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    (T : DividedPowerRing.{v})
    (φ : DividedPowers.DPMorphism E.object.dividedPowers T.dividedPowers)
    {N : Type w} [AddCommGroup N] [Module T N]
    (d : letI := Module.compHom N (φ.toRingHom.comp E.algebraMap.toRingHom)
         Derivation ℤ P N) :
    letI := Module.compHom N φ.toRingHom
    ∃! D : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) N,
      ∀ p : P, D (E.algebraMap.toRingHom p) = d p := by
  let _ := Module.compHom N φ.toRingHom
  exact existsUnique_envelopeDerivation E d

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. For a PD map to any target
and a semilinear coefficient map, compatibility of the two derivations on
the presentation implies compatibility on the whole envelope. -/
theorem envelopeDerivation_natural
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type*} [AddCommGroup M] [Module E.object M]
    (T : DividedPowerRing.{v})
    (φ : DividedPowers.DPMorphism E.object.dividedPowers T.dividedPowers)
    {N : Type w} [AddCommGroup N] [Module T N] (F : M →ₛₗ[φ.toRingHom] N)
    (D : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M)
    (D' : DividedPowerDerivation ℤ T (algebraMap ℤ T) N)
    (h : ∀ p : P, F (D (E.algebraMap.toRingHom p)) = D' (φ.toRingHom (E.algebraMap.toRingHom p)))
    (x : E.object) : F (D x) = D' (φ.toRingHom x) := by
  let _ := Module.compHom N φ.toRingHom
  let i : M →ₗ[E.object] N :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := F.map_smulₛₗ }
  have he : postcompose D i = precompose φ D' := envelopeDerivation_ext E h
  exact congrArg (fun d : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) N ↦ d x) he

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A derivation in the distinguished
factor that kills the old presentation kills the image of its entire PD envelope. -/
theorem envelopeDerivation_zero_on_image
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    (T : DividedPowerRing.{v})
    (φ : DividedPowers.DPMorphism E.object.dividedPowers T.dividedPowers)
    {N : Type w} [AddCommGroup N] [Module T N]
    (D : DividedPowerDerivation ℤ T (algebraMap ℤ T) N)
    (h : ∀ p : P, D (φ.toRingHom (E.algebraMap.toRingHom p)) = 0)
    (x : E.object) : D (φ.toRingHom x) = 0 := by
  let _ := Module.compHom N φ.toRingHom
  have he : precompose φ D = 0 := envelopeDerivation_ext E h
  exact congrArg (fun d : DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) N ↦ d x) he

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The PD extension of the given
derivation on the presenting ring, before factorial completion. -/
def extend
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type*} [AddCommGroup M] [Module E.object M]
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M) :
    DividedPowerDerivation ℤ E.object (algebraMap ℤ E.object) M :=
  (existsUnique_envelopeDerivation E d).exists.choose

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. On any copy in the presentation,
the extension takes exactly the prescribed values. -/
@[simp] theorem extend_algebraMap
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type*} [AddCommGroup M] [Module E.object M]
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M) (p : P) :
    extend E d (E.algebraMap.toRingHom p) = d p :=
  (existsUnique_envelopeDerivation E d).exists.choose_spec p

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The extension commutes with
maps of presentations and their PD envelopes whenever the given derivations
commute with the corresponding semilinear map on coefficients. -/
theorem extend_natural
    {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
    (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
    {M : Type*} [AddCommGroup M] [Module E.object M]
    {Q : Type v} [CommRing Q] {K : Ideal Q}
    {hK : (botDPRing Q).ideal.map (RingHom.id Q) ≤ K}
    (E' : DividedPowerEnvelope (botDPRing Q) (RingHom.id Q) K hK)
    (f : P →+* Q) (φ : DividedPowers.DPMorphism E.object.dividedPowers E'.object.dividedPowers)
    (hφ : φ.toRingHom.comp E.algebraMap.toRingHom = E'.algebraMap.toRingHom.comp f)
    {N : Type w} [AddCommGroup N] [Module E'.object N] (F : M →ₛₗ[φ.toRingHom] N)
    (d : letI := Module.compHom M E.algebraMap.toRingHom
         Derivation ℤ P M)
    (d' : letI := Module.compHom N E'.algebraMap.toRingHom
          Derivation ℤ Q N)
    (h : ∀ p : P, F (d p) = d' (f p)) (x : E.object) :
    F (extend E d x) = extend E' d' (φ.toRingHom x) := by
  refine envelopeDerivation_natural E E'.object φ F (extend E d) (extend E' d') ?_ x
  intro p
  have hp : φ.toRingHom (E.algebraMap.toRingHom p) = E'.algebraMap.toRingHom (f p) :=
    DFunLike.congr_fun hφ p
  rw [hp, extend_algebraMap, extend_algebraMap, h]

end Naturality

section Filtration

open scoped Pointwise

variable {A : Type*} [CommRing A] {B : DividedPowerRing.{u}} {f : A →+* B}
  {M : Type*} [AddCommGroup M] [Module B M] (D : DividedPowerDerivation A B f M)

/-- Using truncated subtraction keeps the induction valid for the empty product
and for factors of weight zero. -/
private theorem derivation_prod_mem (l : List (ℕ × B)) (hl : ∀ p ∈ l, p.2 ∈ B.ideal) :
    D (l.map fun p ↦ B.dividedPowers.dpow p.1 p.2).prod ∈
      B.dividedPowers.pdFiltration ((l.map Prod.fst).sum - 1) • (⊤ : Submodule B M) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, D.toDerivation.map_one_eq_zero,
      Submodule.zero_mem]
  | cons p l ih =>
    obtain ⟨k, y⟩ := p
    have hy : y ∈ B.ideal := hl _ (List.mem_cons_self ..)
    have hl' : ∀ p ∈ l, p.2 ∈ B.ideal := fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, D.leibniz]
    refine Submodule.add_mem _ ?_ ?_
    · have h := Submodule.smul_mem_smul (B.dividedPowers.dpow_mem_pdFiltration (n := k) hy)
        (ih hl')
      rw [← smul_assoc, smul_eq_mul] at h
      exact Submodule.smul_mono_left
        ((B.dividedPowers.pdFiltration_mul_le _ _).trans
          (B.dividedPowers.pdFiltration_antitone (by omega))) h
    · cases k with
      | zero =>
        rw [B.dividedPowers.dpow_zero hy, D.toDerivation.map_one_eq_zero, smul_zero]
        exact Submodule.zero_mem _
      | succ k =>
        rw [D.map_dpow _ (Nat.succ_pos k) y hy, Nat.succ_sub_one, smul_smul]
        have h := B.dividedPowers.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul
          (B.dividedPowers.list_prod_dpow_mem_pdFiltration l hl' le_rfl)
          (B.dividedPowers.dpow_mem_pdFiltration (n := k) hy))
        exact Submodule.smul_mem_smul
          (B.dividedPowers.pdFiltration_antitone (by omega) h) Submodule.mem_top

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. A PD derivation lowers
divided order by at most one. -/
theorem pdDerivation_mem_pdFiltration_smul (n : ℕ) {x : B}
    (hx : x ∈ B.dividedPowers.pdFiltration (n + 1)) :
    D x ∈ B.dividedPowers.pdFiltration n • (⊤ : Submodule B M) := by
  obtain ⟨m, c, l, hl, hw, rfl⟩ := B.dividedPowers.mem_pdFiltration_iff.mp hx
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [D.leibniz]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
  · exact Submodule.smul_mono_left
      (B.dividedPowers.pdFiltration_antitone (Nat.le_sub_one_of_lt (hw i)))
      (derivation_prod_mem D (l i) (hl i))
  · exact Submodule.smul_mem_smul
      (B.dividedPowers.list_prod_dpow_mem_pdFiltration (l i) (hl i)
        ((Nat.le_succ n).trans (hw i))) Submodule.mem_top

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. For the factorial
filtration `F n = n! I^[n]`, a PD derivation carries `F (n+1)` into
`F n • M`. This gives the continuity estimate before completion. -/
theorem pdDerivation_mem_pdSystem_smul (n : ℕ) {x : B}
    (hx : x ∈ (pdSystem B.dividedPowers).level (n + 1)) :
    D x ∈ (pdSystem B.dividedPowers).level n • (⊤ : Submodule B M) := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hd : D (((n + 1).factorial : B) • y) = ((n + 1).factorial : B) • D y := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul D.toDerivation _ y
  rw [hd]
  refine Submodule.smul_induction_on (pdDerivation_mem_pdFiltration_smul D n hy)
    (fun c hc z _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
  · rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have hc' : (n.factorial : B) * c ∈ (pdSystem B.dividedPowers).level n :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, hc, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ hc') Submodule.mem_top
  · rw [smul_add]
    exact Submodule.add_mem _ h₁ h₂

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. For a module restricted
along a PD map, the same estimate holds with the target's factorial filtration. -/
theorem pdDerivation_mem_pdSystem_smul_along (T : DividedPowerRing.{v})
    (φ : DividedPowers.DPMorphism B.dividedPowers T.dividedPowers)
    {N : Type w} [AddCommGroup N] [Module T N]
    (δ : letI := Module.compHom N φ.toRingHom
         DividedPowerDerivation A B f N)
    (n : ℕ) {x : B} (hx : x ∈ (pdSystem B.dividedPowers).level (n + 1)) :
    δ x ∈ (pdSystem T.dividedPowers).level n • (⊤ : Submodule T N) := by
  let _ := Module.compHom N φ.toRingHom
  refine Submodule.smul_induction_on (pdDerivation_mem_pdSystem_smul δ n hx)
    (fun c hc z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
  have hφc : φ.toRingHom c ∈ (pdSystem T.dividedPowers).level n :=
    pd_le φ.isDPMorphism n hc
  exact Submodule.smul_mem_smul hφc Submodule.mem_top

end Filtration

end Masullo.ADII.Affine.ClassicalCech.PDVertical
