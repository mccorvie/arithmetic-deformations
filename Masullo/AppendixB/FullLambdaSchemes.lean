module

public import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalLambda
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Over
import Masullo.AppendixB.FullLambdaSchemes_Imports

/-! Complete, Appendix B, §B.1.2, pp. 600–601. Full Λ-structures, periodic loci,
and their rings of global functions. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Section B.1.2: Base schemes, fibres, and full `Λ_A`-structures -/

section BaseSchemes

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.1.2, p. 600. The affine base scheme `Spec A = Spec 𝓞_F`. -/
@[expose] def specA : Scheme.{u} :=
  Spec (CommRingCat.of (𝓞 F))

/-- Paper: Complete B.1.2, p. 600. The spectrum of the number field `Spec F`. -/
@[expose] def specF : Scheme.{u} :=
  Spec (CommRingCat.of F)

/-- Paper: Complete B.1.2, p. 600. The generic-point morphism `Spec F ⟶ Spec A`. -/
@[expose] def specFToSpecA : specF F ⟶ specA F :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F))

/-- Paper: Complete B.1.2, p. 600. The residue-field scheme `Spec k_v = Spec (A/v)` for a finite
prime `v ∈ M_F`. -/
@[expose] def specResidue (v : HeightOneSpectrum (𝓞 F)) : Scheme.{u} :=
  Spec (CommRingCat.of (𝓞 F ⧸ v.asIdeal))

/-- Paper: Complete B.1.2, p. 600. The closed point morphism `Spec k_v ⟶ Spec A` at `v ∈ M_F`. -/
@[expose] def specResidueToSpecA (v : HeightOneSpectrum (𝓞 F)) : specResidue F v ⟶ specA F :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal))

/-- Paper: Complete B.1.2, p. 601. The spectrum of an algebraic closure `Spec F̄`. -/
@[expose] def specOmega (Ω : Type u) [Field Ω] : Scheme.{u} :=
  Spec (CommRingCat.of Ω)

/-- Paper: Complete B.1.2, p. 601. The morphism `Spec F̄ ⟶ Spec F`. -/
@[expose] def specOmegaToSpecF (Ω : Type u) [Field Ω] [Algebra F Ω] :
    specOmega Ω ⟶ specF F :=
  Spec.map (CommRingCat.ofHom (algebraMap F Ω))

/-- Paper: Complete B.1.2, p. 601. The morphism `Spec F̄ ⟶ Spec A` factoring through `Spec F`. -/
@[expose] def specOmegaToSpecA (Ω : Type u) [Field Ω] [Algebra F Ω] :
    specOmega Ω ⟶ specA F :=
  specOmegaToSpecF F Ω ≫ specFToSpecA F

/-- Paper: Complete B.1.2, p. 600. The `v`-fibre `𝒳_{k_v} = 𝒳 ×_{Spec A} Spec k_v` of an
`A`-scheme `𝒳` at a finite prime `v ∈ M_F`. -/
@[expose] def residueFiber (X : Scheme.{u}) [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) : Scheme.{u} :=
  pullback (X ↘ specA F) (specResidueToSpecA F v)

/-- Paper: Complete B.1.2, p. 600. The endomorphism induced on the `v`-fibre `𝒳_{k_v}` by an
`A`-scheme endomorphism `ψ` of `𝒳`. -/
@[expose] def residueFiberEndo {X : Scheme.{u}} [X.Over (specA F)]
    (ψ : End (X.asOver (specA F))) (v : HeightOneSpectrum (𝓞 F)) :
    residueFiber F X v ⟶ residueFiber F X v :=
  pullback.map (X ↘ specA F) (specResidueToSpecA F v)
    (X ↘ specA F) (specResidueToSpecA F v)
    ψ.asHom.left (𝟙 (specResidue F v)) (𝟙 (specA F))
    (by rw [Category.comp_id]; exact (Over.w ψ.asHom).symm)
    (by rw [Category.id_comp, Category.comp_id])

/-- Paper: Complete B.1.2, p. 601. The generic fibre `𝒳_F = 𝒳 ×_{Spec A} Spec F` of an
`A`-scheme `𝒳`. -/
@[expose] def genericFiber (X : Scheme.{u}) [X.Over (specA F)] : Scheme.{u} :=
  pullback (X ↘ specA F) (specFToSpecA F)

/-- Paper: Complete B.1.2, p. 600. A scheme endomorphism `f : Y ⟶ Y` is the `q`-power Frobenius
when it acts as the identity on the underlying topological space and raises every section on every
open set to the `q`-th power. -/
@[expose] def IsPowerFrobenius {Y : Scheme.{u}} (q : ℕ) (f : Y ⟶ Y) : Prop :=
  ∃ hf : ∀ y : Y, f y = y,
    ∀ (U : Y.Opens) (s : Γ(Y, U)),
      f.appLE U U (fun y (hy : y ∈ U) ↦ show f y ∈ U by rw [hf y]; exact hy) s = s ^ q

/-- Paper: Complete B.1.2, p. 600. A full `Λ_A`-structure on a flat
separated `A`-scheme `𝒳`: commuting
`A`-scheme endomorphisms `ψ_v` for every finite prime `v ∈ M_F`, composed with multiplicities
`ord_v(𝔞)` to a monoid homomorphism `𝔞 ↦ ψ_𝔞` on nonzero integral ideals `(Ideal (𝓞 F))⁰`, such
that at every `v ∈ M_F`, `ψ_v` induces the `q_v`-power Frobenius on the `v`-fibre `𝒳_{k_v}`
(with `q_v = #k_v = Ideal.absNorm v.asIdeal`). -/
structure FullLambdaStructure (X : Scheme.{u}) [X.Over (specA F)] where
  /-- Flatness of the structure morphism. -/
  flat_over : Flat (X ↘ specA F)
  /-- Separation of the structure morphism. -/
  separated_over : IsSeparated (X ↘ specA F)
  /-- The commuting `A`-endomorphisms `ψ_𝔞` indexed by nonzero integral ideals. -/
  psi : (Ideal (𝓞 F))⁰ →* End (X.asOver (specA F))
  /-- For every finite prime `v ∈ M_F`, `ψ_v` induces `q_v`-power Frobenius on the `v`-fibre. -/
  frobenius (v : HeightOneSpectrum (𝓞 F)) :
    IsPowerFrobenius (Ideal.absNorm v.asIdeal) (residueFiberEndo F (psi (primeIdeal v)) v)

/-- Paper: Complete B.1.2, p. 600. The Frobenius lifts `ψ_𝔞` and `ψ_𝔟` commute. -/
theorem FullLambdaStructure.psi_comm {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (a b : (Ideal (𝓞 F))⁰) :
    (L.psi a).asHom.left ≫ (L.psi b).asHom.left = (L.psi b).asHom.left ≫ (L.psi a).asHom.left := by
  have h := congrArg L.psi (mul_comm b a)
  simpa only [map_mul, End.mul_asHom, Over.comp_left] using
    congrArg (fun e : End (X.asOver (specA F)) ↦ e.asHom.left) h

/-- Paper: Complete B.1.2, pp. 600–601. A flat separated finite-type `A`-scheme equipped with a
full `Λ_A`-structure (the class of candidate schemes `𝒳` in `(Q1)`–`(Q4)`, Lemma B.2.2.1,
Theorem B.2.2.2, and Theorem B.2.2.3). -/
structure FullLambdaScheme where
  /-- The underlying scheme `𝒳`. -/
  scheme : Scheme.{u}
  /-- The `A`-scheme structure morphism `𝒳 ⟶ Spec A`. -/
  over : scheme.Over (specA F)
  /-- `𝒳` is flat over `Spec A`. -/
  flat : @Flat scheme (specA F) (over.hom)
  /-- `𝒳` is separated over `Spec A`. -/
  separated : @IsSeparated scheme (specA F) (over.hom)
  /-- `𝒳` is locally of finite type over `Spec A`. -/
  locallyOfFiniteType : @LocallyOfFiniteType scheme (specA F) (over.hom)
  /-- `𝒳` is quasi-compact over `Spec A` (together with `locallyOfFiniteType`, finite type). -/
  quasiCompact : @QuasiCompact scheme (specA F) (over.hom)
  /-- The full `Λ_A`-structure on `𝒳`. -/
  lambda : @FullLambdaStructure F _ _ scheme over

attribute [instance] FullLambdaScheme.over FullLambdaScheme.flat
  FullLambdaScheme.separated FullLambdaScheme.locallyOfFiniteType
  FullLambdaScheme.quasiCompact

end BaseSchemes

/-! ### Section B.1.2: Periodic loci, periodic rings, and periodic fields -/

section PeriodicLoci

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.1.2, (B.1.2.2), p. 601. The kernel of the equalizer morphism of two
`A`-endomorphisms `f, g` in `Over (Spec A)`. For `𝒳` separated over `Spec A`, the equalizer
morphism is a closed immersion and this ideal sheaf cuts out `Eq(f, g)`. -/
@[expose] def equalizerIdealSheaf {X : Scheme.{u}} [X.Over (specA F)]
    (f g : End (X.asOver (specA F))) : X.IdealSheafData :=
  (Limits.equalizer.ι f.asHom g.asHom).left.ker

/-- Paper: Complete B.1.2, (B.1.2.2), p. 601. The ideal sheaf on `𝒳` cutting out the `𝔣`-periodic
locus `𝒳(𝔣) = ⋂_{𝔟 ~_𝔣 𝔠} Eq(ψ_𝔟, ψ_𝔠)`, as the supremum of equalizer ideal sheaves over all
pairs `(𝔟, 𝔠)` representing the same element in `DR(𝔣)`. -/
@[expose] def periodicIdealSheaf {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    X.IdealSheafData :=
  ⨆ p : {p : (Ideal (𝓞 F))⁰ × (Ideal (𝓞 F))⁰ // DeligneRibetRel I S p.1 p.2},
    equalizerIdealSheaf F (L.psi p.val.1) (L.psi p.val.2)

/-- Paper: Complete B.1.2, (B.1.2.2), p. 601. The periodic locus
`𝒳(𝔣) = ⋂_{𝔟 ~_𝔣 𝔠} Eq(ψ_𝔟, ψ_𝔠)` as a closed subscheme of `𝒳`. -/
@[expose] def periodicLocus {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Scheme.{u} :=
  (periodicIdealSheaf F L I S).subscheme

/-- Paper: Complete B.1.2, (B.1.2.2), p. 601. The closed immersion `𝒳(𝔣) ↪ 𝒳`. -/
@[expose] def periodicLocusι {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    periodicLocus F L I S ⟶ X :=
  (periodicIdealSheaf F L I S).subschemeι

instance instOverPeriodicLocusAppendixB {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (periodicLocus F L I S).Over (specA F) where
  hom := periodicLocusι F L I S ≫ (X ↘ specA F)

section ModulusDivisibility

private theorem ideal_factor_of_le {F : Type u} [Field F] [NumberField F]
    {a D : (Ideal (𝓞 F))⁰} (h : a.val ≤ D.val) :
    ∃ c : (Ideal (𝓞 F))⁰, a = D * c := by
  obtain ⟨c, hc⟩ := Ideal.dvd_iff_le.mpr h
  have ha : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.prop
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ ha)
  exact ⟨⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc0⟩, Subtype.ext hc⟩

private theorem modulus_cofactor_le {A : Type*} [CommRing A] [IsDedekindDomain A]
    {a I I' D' J J' : Ideal A} (hI : I' ≤ I) (ha : a ≤ D')
    (hD : a ⊔ I ≠ 0) (hJ : I = (a ⊔ I) * J) (hJ' : I' = D' * J') :
    J' ≤ J := by
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_left hD).mp
  apply Ideal.dvd_iff_le.mpr
  rw [← hJ, Ideal.sup_mul]
  refine sup_le ?_ Ideal.mul_le_left
  calc
    a * J' ≤ D' * J' := Ideal.mul_mono_left ha
    _ = I' := hJ'.symm
    _ ≤ I := hI

private theorem deligneRibetRel_of_dvd {F : Type u} [Field F] [NumberField F]
    {I I' a b : (Ideal (𝓞 F))⁰} (hI : I.val ∣ I'.val)
    {S S' : Set {τ : InfinitePlace F // τ.IsReal}} (hS : S ⊆ S')
    (h : DeligneRibetRel I' S' a b) : DeligneRibetRel I S a b := by
  obtain ⟨D', J', a', b', hDa', hDb', hI', ha', hb', hr⟩ := h
  have hle := Ideal.dvd_iff_le.mp hI
  have ha0 : a.val ≠ (⊥ : Ideal (𝓞 F)) := mem_nonZeroDivisors_iff_ne_zero.mp a.prop
  let D : (Ideal (𝓞 F))⁰ :=
    ⟨a.val ⊔ I.val, mem_nonZeroDivisors_iff_ne_zero.mpr (ne_bot_of_le_ne_bot ha0 le_sup_left)⟩
  have hDa : D.val = a.val ⊔ I.val := rfl
  have hDb : D.val = b.val ⊔ I.val := calc
    D.val = D'.val ⊔ I.val := by rw [hDa, hDa', sup_assoc, sup_eq_right.mpr hle]
    _ = b.val ⊔ I.val := by rw [hDb', sup_assoc, sup_eq_right.mpr hle]
  obtain ⟨J, hDJ⟩ := ideal_factor_of_le (show I.val ≤ D.val by rw [hDa]; exact le_sup_right)
  obtain ⟨a₀, ha₀⟩ := ideal_factor_of_le (show a.val ≤ D.val by rw [hDa]; exact le_sup_left)
  obtain ⟨b₀, hb₀⟩ := ideal_factor_of_le (show b.val ≤ D.val by rw [hDb]; exact le_sup_left)
  have hJ : J'.val ≤ J.val := by
    have hDJv : I.val = (a.val ⊔ I.val) * J.val := congrArg Subtype.val hDJ
    have hD'J'v : I'.val = D'.val * J'.val := congrArg Subtype.val hI'
    refine modulus_cofactor_le hle ?_ (mem_nonZeroDivisors_iff_ne_zero.mp D.prop) hDJv hD'J'v
    rw [hDa']
    exact le_sup_left
  have hratio (d x y : (Ideal (𝓞 F))⁰) :
      FractionalIdeal.mk0 F (d * x) / FractionalIdeal.mk0 F (d * y) =
        FractionalIdeal.mk0 F x / FractionalIdeal.mk0 F y := by
    rw [map_mul, map_mul, mul_div_mul_left_eq_div]
  have heq : FractionalIdeal.mk0 F a₀ / FractionalIdeal.mk0 F b₀ =
      FractionalIdeal.mk0 F a' / FractionalIdeal.mk0 F b' := by
    calc
      _ = FractionalIdeal.mk0 F a / FractionalIdeal.mk0 F b := by
        rw [ha₀, hb₀, hratio]
      _ = _ := by rw [ha', hb', hratio]
  refine ⟨D, J, a₀, b₀, hDa, hDb, hDJ, ha₀, hb₀, ?_⟩
  rw [heq]
  obtain ⟨z, hz, hpos, n, d, hd, hu, hn, hnd⟩ := hr
  refine ⟨z, hz, fun τ hτ ↦ hpos τ (hS hτ), n, d, hd, ?_, hn, hJ hnd⟩
  simpa only [Ideal.Quotient.factor_mk] using hu.map (Ideal.Quotient.factor hJ)

end ModulusDivisibility

/-- Paper: Complete B.1.2, p. 601. Monotonicity of periodic loci: if `I ∣ I'` and `S ⊆ S'`
(i.e. `𝔣 ∣ 𝔣'` with both finite and infinite parts dividing), every Deligne–Ribet relation for `𝔣'`
holds for `𝔣`, so the ideal sheaf of `𝒳(𝔣')` is contained in that of `𝒳(𝔣)` and
`𝒳(𝔣) ⊆ 𝒳(𝔣')`. -/
theorem periodicIdealSheaf_mono {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    {I I' : (Ideal (𝓞 F))⁰} (hI : I.val ∣ I'.val)
    {S S' : Set {τ : InfinitePlace F // τ.IsReal}} (hS : S ⊆ S') :
    periodicIdealSheaf F L I' S' ≤ periodicIdealSheaf F L I S := by
  simp only [periodicIdealSheaf]
  refine iSup_le fun p ↦ ?_
  exact le_iSup
    (fun q : {q : (Ideal (𝓞 F))⁰ × (Ideal (𝓞 F))⁰ // DeligneRibetRel I S q.1 q.2} ↦
      equalizerIdealSheaf F (L.psi q.val.1) (L.psi q.val.2))
    ⟨p.val, deligneRibetRel_of_dvd hI hS p.prop⟩

/-- Paper: Complete B.1.2, p. 601. The closed immersion `𝒳(𝔯I) ↪ 𝒳(𝔯I')` for `I ∣ I'`. -/
@[expose] def periodicLocusInclusion {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    periodicLocus F L I S ⟶ periodicLocus F L I' S :=
  Scheme.IdealSheafData.inclusion (periodicIdealSheaf_mono F L h Set.Subset.rfl)

section EqualizerFactorization

private theorem equalizer_ker_le_iff {T : Scheme.{u}} {U V W : Over T}
    [IsSeparated V.hom] (f g : U ⟶ V) (k : W ⟶ U) :
    (equalizer.ι f g).left.ker ≤ k.left.ker ↔ k.left ≫ f.left = k.left ≫ g.left := by
  constructor
  · intro h
    have he := congrArg (fun m : equalizer f g ⟶ V ↦ m.left) (equalizer.condition f g)
    simp only [Over.comp_left] at he
    rw [← IsClosedImmersion.lift_fac (equalizer.ι f g).left k.left h]
    simp only [Category.assoc, he]
  · intro h
    have hw : k ≫ f = k ≫ g := Over.OverMorphism.ext h
    have hl := congrArg (fun m : W ⟶ U ↦ m.left) (equalizer.lift_ι k hw)
    rw [Over.comp_left] at hl
    rw [← hl]
    exact Scheme.Hom.le_ker_comp _ _

end EqualizerFactorization

/-- Paper: Complete B.1.2, p. 601. Since the lifts `ψ_𝔞` commute, each `ψ_𝔞` maps `𝒳(𝔣)` into
itself: the ideal sheaf of `𝒳(𝔣)` is contained in the kernel of `𝒳(𝔣) ↪ 𝒳 →^{ψ_𝔞} 𝒳`. -/
theorem periodicIdealSheaf_le_ker_psi {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) :
    periodicIdealSheaf F L I S ≤
      (periodicLocusι F L I S ≫ (L.psi a).asHom.left).ker := by
  let Y := periodicLocus F L I S
  let i : Y.asOver (specA F) ⟶ X.asOver (specA F) :=
    Over.homMk (periodicLocusι F L I S) rfl
  have hi : i.left.ker = periodicIdealSheaf F L I S :=
    Scheme.IdealSheafData.ker_subschemeι _
  have : IsSeparated (X.asOver (specA F)).hom := ‹IsSeparated (X ↘ specA F)›
  unfold periodicIdealSheaf
  refine iSup_le fun p ↦ ?_
  have hp : equalizerIdealSheaf F (L.psi p.val.1) (L.psi p.val.2) ≤ i.left.ker := by
    rw [hi, periodicIdealSheaf]
    exact le_iSup
      (fun q : {q : (Ideal (𝓞 F))⁰ × (Ideal (𝓞 F))⁰ // DeligneRibetRel I S q.1 q.2} ↦
        equalizerIdealSheaf F (L.psi q.val.1) (L.psi q.val.2)) p
  have he := (equalizer_ker_le_iff (L.psi p.val.1).asHom (L.psi p.val.2).asHom i).mp hp
  apply (equalizer_ker_le_iff (L.psi p.val.1).asHom (L.psi p.val.2).asHom
    (i ≫ (L.psi a).asHom)).mpr
  simp only [Over.comp_left, Category.assoc, L.psi_comm F a p.val.1, L.psi_comm F a p.val.2]
  simp only [← Category.assoc]
  exact congrArg (fun f ↦ f ≫ (L.psi a).asHom.left) he

/-- Paper: Complete B.1.2, p. 601. The restricted `A`-endomorphism `ψ_𝔞 : 𝒳(𝔣) ⟶ 𝒳(𝔣)`. -/
@[expose] def periodicLocusPsi {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) :
    periodicLocus F L I S ⟶ periodicLocus F L I S :=
  (periodicLocusι F L I S ≫ (L.psi a).asHom.left).toImage ≫
    Scheme.IdealSheafData.inclusion (periodicIdealSheaf_le_ker_psi F L I S a)

section ImageFactorization

private theorem toImage_inclusion_comp {Y X : Scheme.{u}} (f : Y ⟶ X)
    {J : X.IdealSheafData} (h : J ≤ f.ker) :
    (f.toImage ≫ Scheme.IdealSheafData.inclusion h) ≫ J.subschemeι = f := by
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  exact f.toImage_imageι

end ImageFactorization

/-- Paper: Complete B.1.2, p. 601. The restricted morphism `ψ_𝔞` on `𝒳(𝔣)` commutes with the
closed immersion `𝒳(𝔣) ↪ 𝒳`. -/
theorem periodicLocusPsi_comp_ι {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) :
    periodicLocusPsi F L I S a ≫ periodicLocusι F L I S =
      periodicLocusι F L I S ≫ (L.psi a).asHom.left := by
  exact toImage_inclusion_comp _ (periodicIdealSheaf_le_ker_psi F L I S a)

/-- Paper: Complete B.1.2, p. 601. The ring of global functions `B_𝔣 = Γ(𝒳(𝔣), 𝒪)` of the
periodic locus. -/
@[expose] def PeriodicRing {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Type u :=
  Γ(periodicLocus F L I S, ⊤)

instance instCommRingPeriodicRingAppendixB {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    CommRing (PeriodicRing F L I S) :=
  inferInstanceAs (CommRing Γ(periodicLocus F L I S, ⊤))

instance instAlgebraPeriodicRingAppendixB {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra (𝓞 F) (PeriodicRing F L I S) :=
  let φ : 𝓞 F →+* PeriodicRing F L I S :=
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 F))).inv ≫
      (periodicLocus F L I S ↘ specA F).appTop).hom
  φ.toAlgebra

/-- Paper: Complete B.1.2, p. 601. Characterizing lemma: `PeriodicRing` is the ring of global
sections `Γ(𝒳(𝔣), 𝒪)`. -/
theorem periodicRing_def {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    PeriodicRing F L I S = Γ(periodicLocus F L I S, ⊤) :=
  rfl

section GlobalSections

private theorem appTop_comp_apply_eq {X Y T : Scheme.{u}} {R : CommRingCat.{u}}
    {f : X ⟶ Y} {x : X ⟶ T} {y : Y ⟶ T} (h : f ≫ y = x)
    (r : R ⟶ Γ(T, ⊤)) (c : R) :
    f.appTop.hom ((r ≫ y.appTop).hom c) = (r ≫ x.appTop).hom c := by
  rw [← h, Scheme.Hom.comp_appTop, ← Category.assoc]
  rfl

end GlobalSections

/-- Paper: Complete B.1.2, p. 601. The global-sections pullback of `ψ_𝔞` on `𝒳(𝔣)` is an
`A`-algebra endomorphism of `B_𝔣`. -/
theorem periodicLocusPsi_appTop_commutes {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) (c : 𝓞 F) :
    (periodicLocusPsi F L I S a).appTop.hom (algebraMap (𝓞 F) (PeriodicRing F L I S) c) =
      algebraMap (𝓞 F) (PeriodicRing F L I S) c := by
  let ψ : X ⟶ X := (L.psi a).asHom.left
  have hψ : ψ ≫ (X ↘ specA F) = (X ↘ specA F) := Over.w (L.psi a).asHom
  have hcomp : periodicLocusPsi F L I S a ≫ periodicLocusι F L I S =
      periodicLocusι F L I S ≫ ψ := periodicLocusPsi_comp_ι F L I S a
  have hbase : (periodicLocus F L I S ↘ specA F) =
      periodicLocusι F L I S ≫ (X ↘ specA F) := rfl
  have h : periodicLocusPsi F L I S a ≫ (periodicLocus F L I S ↘ specA F) =
      (periodicLocus F L I S ↘ specA F) := by
    rw [hbase, ← Category.assoc, hcomp, Category.assoc, hψ]
  exact appTop_comp_apply_eq h (Scheme.ΓSpecIso (CommRingCat.of (𝓞 F))).inv c

/-- Paper: Complete B.1.2, p. 601. The `A`-algebra endomorphism of `B_𝔣 = Γ(𝒳(𝔣), 𝒪)` induced by
`ψ_𝔞`. -/
@[expose] def periodicRingPsiAt {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) :
    PeriodicRing F L I S →ₐ[𝓞 F] PeriodicRing F L I S where
  toRingHom := (periodicLocusPsi F L I S a).appTop.hom
  commutes' := periodicLocusPsi_appTop_commutes F L I S a

theorem periodicRingPsiAt_one {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    periodicRingPsiAt F L I S 1 = 1 := by
  let Y := periodicLocus F L I S
  let i : Y ⟶ X := periodicLocusι F L I S
  let g : Y ⟶ Y := periodicLocusPsi F L I S 1
  have : Mono i := inferInstanceAs (Mono (periodicIdealSheaf F L I S).subschemeι)
  have hψ : (L.psi 1).asHom.left = 𝟙 (X.asOver (specA F)).left := by
    rw [map_one, End.one_asHom, Over.id_left]
  have hc : g ≫ i = i ≫ 𝟙 X :=
    (periodicLocusPsi_comp_ι F L I S 1).trans (congrArg (fun f : X ⟶ X ↦ i ≫ f) hψ)
  have h : g = 𝟙 Y :=
    (cancel_mono i).mp (hc.trans ((Category.comp_id i).trans (Category.id_comp i).symm))
  apply AlgHom.ext
  intro c
  let s : Γ(Y, ⊤) := c
  have hs : g.appTop.hom s = s := by
    rw [h, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
  exact hs

theorem periodicRingPsiAt_mul {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a b : (Ideal (𝓞 F))⁰) :
    periodicRingPsiAt F L I S (a * b) =
      periodicRingPsiAt F L I S a * periodicRingPsiAt F L I S b := by
  let Y := periodicLocus F L I S
  let i : Y ⟶ X := periodicLocusι F L I S
  let g (d : (Ideal (𝓞 F))⁰) : Y ⟶ Y := periodicLocusPsi F L I S d
  let ψ (d : (Ideal (𝓞 F))⁰) : X ⟶ X := (L.psi d).asHom.left
  have : Mono i := inferInstanceAs (Mono (periodicIdealSheaf F L I S).subschemeι)
  have hcomp (d : (Ideal (𝓞 F))⁰) : g d ≫ i = i ≫ ψ d := periodicLocusPsi_comp_ι F L I S d
  have hψ : ψ (a * b) = ψ a ≫ ψ b := by
    have hm : L.psi (a * b) = L.psi b * L.psi a := by rw [mul_comm a b, map_mul]
    exact congrArg (fun e : End (X.asOver (specA F)) ↦ e.asHom.left) hm
  have h : g (a * b) = g a ≫ g b := by
    apply (cancel_mono i).mp
    calc
      g (a * b) ≫ i = i ≫ ψ a ≫ ψ b := by rw [hcomp, hψ]
      _ = (g a ≫ i) ≫ ψ b := by rw [hcomp a, Category.assoc]
      _ = (g a ≫ g b) ≫ i := by
        rw [Category.assoc (g a) i (ψ b), Category.assoc (g a) (g b) i, hcomp b]
  apply AlgHom.ext
  intro c
  let s : Γ(Y, ⊤) := c
  have hs : (g (a * b)).appTop.hom s = (g a).appTop.hom ((g b).appTop.hom s) := by
    rw [h, Scheme.Hom.comp_appTop]
    rfl
  exact hs

/-- Paper: Complete B.1.2, p. 601. The monoid homomorphism `(Ideal (𝓞 F))⁰ →* (B_𝔣 →ₐ[A] B_𝔣)`
induced by the lifts `ψ_𝔞` on `B_𝔣 = Γ(𝒳(𝔣), 𝒪)`. -/
@[expose] def periodicRingPsi {X : Scheme.{u}} [X.Over (specA F)]
    [IsSeparated (X ↘ specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (Ideal (𝓞 F))⁰ →* (PeriodicRing F L I S →ₐ[𝓞 F] PeriodicRing F L I S) where
  toFun := periodicRingPsiAt F L I S
  map_one' := periodicRingPsiAt_one F L I S
  map_mul' := periodicRingPsiAt_mul F L I S

theorem periodicLocusInclusion_appTop_commutes {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) {I I' : (Ideal (𝓞 F))⁰} (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (c : 𝓞 F) :
    (periodicLocusInclusion F L h S).appTop.hom (algebraMap (𝓞 F) (PeriodicRing F L I' S) c) =
      algebraMap (𝓞 F) (PeriodicRing F L I S) c := by
  let i : periodicLocus F L I S ⟶ periodicLocus F L I' S := periodicLocusInclusion F L h S
  have hi : i ≫ periodicLocusι F L I' S = periodicLocusι F L I S :=
    Scheme.IdealSheafData.inclusion_subschemeι (periodicIdealSheaf_mono F L h Set.Subset.rfl)
  have hbase : (periodicLocus F L I S ↘ specA F) =
      periodicLocusι F L I S ≫ (X ↘ specA F) := rfl
  have hbase' : (periodicLocus F L I' S ↘ specA F) =
      periodicLocusι F L I' S ≫ (X ↘ specA F) := rfl
  have hw : i ≫ (periodicLocus F L I' S ↘ specA F) = (periodicLocus F L I S ↘ specA F) := by
    rw [hbase', hbase, ← Category.assoc, hi]
  exact appTop_comp_apply_eq hw (Scheme.ΓSpecIso (CommRingCat.of (𝓞 F))).inv c

/-- Paper: Complete B.1.2, p. 601. For `I ∣ I'`, the transition homomorphism `B_{𝔯I'} → B_{𝔯I}`
induced on global sections by the closed immersion `𝒳(𝔯I) ↪ 𝒳(𝔯I')`. -/
@[expose] def periodicRingTransition {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (I I' : (Ideal (𝓞 F))⁰) (h : I.val ∣ I'.val)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    PeriodicRing F L I' S →ₐ[𝓞 F] PeriodicRing F L I S where
  toRingHom := (periodicLocusInclusion F L h S).appTop.hom
  commutes' := periodicLocusInclusion_appTop_commutes F L h S

/-- Paper: Complete B.1.2, p. 601 and B.2.2, (B.2.2.2), p. 604. The ring of global functions
`Γ(𝒳(𝔣)_F, 𝒪)` on the generic fibre of the periodic locus. -/
@[expose] def GenericPeriodicRing {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Type u :=
  Γ(genericFiber F (periodicLocus F L I S), ⊤)

instance instCommRingGenericPeriodicRingAppendixB {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    CommRing (GenericPeriodicRing F L I S) :=
  inferInstanceAs (CommRing Γ(genericFiber F (periodicLocus F L I S), ⊤))

instance instAlgebraGenericPeriodicRingAppendixB {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra F (GenericPeriodicRing F L I S) :=
  let φ : F →+* GenericPeriodicRing F L I S :=
    ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
      (pullback.snd (periodicLocus F L I S ↘ specA F) (specFToSpecA F)).appTop).hom
  φ.toAlgebra

/-- Paper: Complete B.1.2, p. 601 and B.2.2, (B.2.2.2), p. 604. Characterizing lemma:
`GenericPeriodicRing` is the ring of global sections `Γ(𝒳(𝔣)_F, 𝒪)`. -/
theorem genericPeriodicRing_def {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    GenericPeriodicRing F L I S = Γ(genericFiber F (periodicLocus F L I S), ⊤) :=
  rfl

end PeriodicLoci

end Masullo.AppendixB
