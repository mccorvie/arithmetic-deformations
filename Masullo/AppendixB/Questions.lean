module

public import Masullo.AppendixB.InverseLimit
public import Masullo.PartIII.Chapter3.MaximalAbelian.SignedTower
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.AlgebraicGeometry.ResidueField

/-! Complete, Appendix B, §B.1.2, pp. 601–602. Periodic point fields and
the full-context questions (Q1)–(Q4), (Q6), and (Q7). -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

section

private theorem equalizer_ker_le_iff {A : Scheme.{u}} {X Y : Over A}
    [IsSeparated X.hom] (f g : X ⟶ X) (x : Y ⟶ X) :
    (equalizer.ι f g).left.ker ≤ x.left.ker ↔ x.left ≫ f.left = x.left ≫ g.left := by
  constructor
  · intro h
    let lift := IsClosedImmersion.lift (equalizer.ι f g).left x.left h
    have hLift : lift ≫ (equalizer.ι f g).left = x.left :=
      IsClosedImmersion.lift_fac (equalizer.ι f g).left x.left h
    have hEq : (equalizer.ι f g).left ≫ f.left = (equalizer.ι f g).left ≫ g.left :=
      congrArg (fun k ↦ k.left) (equalizer.condition f g)
    rw [← hLift, Category.assoc, Category.assoc, hEq]
  · intro h
    have hOver : x ≫ f = x ≫ g := Over.OverMorphism.ext h
    have hLift : (equalizer.lift x hOver).left ≫ (equalizer.ι f g).left = x.left :=
      congrArg (fun k ↦ k.left) (equalizer.lift_ι x hOver)
    rw [← hLift]
    exact Scheme.Hom.le_ker_comp _ _

end

section PeriodicFields

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.1.2, p. 601. A geometric generic point `x ∈ 𝒳(F̄)`: a morphism
`Spec Ω ⟶ 𝒳` over `Spec A` (equivalently, `Spec Ω ⟶ 𝒳_F` over `Spec F`). -/
@[expose] def GeomPoint (Ω : Type u) [Field Ω] [Algebra F Ω]
    (X : Scheme.{u}) [X.Over (specA F)] : Type u :=
  { x : specOmega Ω ⟶ X // x ≫ (X ↘ specA F) = specOmegaToSpecA F Ω }

/-- Paper: Complete B.1.2, (B.1.2.2)–(B.1.2.3), p. 601. The subset `𝒳(𝔣)(F̄) ⊆ 𝒳(F̄)` of
geometric points lying in the `𝔣`-periodic locus `𝒳(𝔣)`. -/
@[expose] def periodicGeomPoints (Ω : Type u) [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Set (GeomPoint F Ω X) :=
  { x | ∃ y : GeomPoint F Ω (periodicLocus F L I S), y.val ≫ periodicLocusι F L I S = x.val }

/-- Paper: Complete B.1.2, (B.1.2.2), p. 601. Characterizing lemma: a geometric point `x ∈ 𝒳(F̄)`
lies in `𝒳(𝔣)(F̄)` if and only if `ψ_𝔟(x) = ψ_𝔠(x)` whenever `𝔟 ~_𝔣 𝔠` in `DR(𝔣)`. -/
theorem mem_periodicGeomPoints_iff (Ω : Type u) [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] [IsSeparated (X ↘ specA F)]
    (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (x : GeomPoint F Ω X) :
    x ∈ periodicGeomPoints F Ω L I S ↔
      ∀ b c : (Ideal (𝓞 F))⁰, DeligneRibetRel I S b c →
        x.val ≫ (L.psi b).asHom.left = x.val ≫ (L.psi c).asHom.left := by
  let xOver : Over.mk (specOmegaToSpecA F Ω) ⟶ X.asOver (specA F) :=
    Over.homMk x.val x.property
  have : IsSeparated (X.asOver (specA F)).hom := ‹IsSeparated (X ↘ specA F)›
  have hKer : x ∈ periodicGeomPoints F Ω L I S ↔ periodicIdealSheaf F L I S ≤ x.val.ker := by
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      calc
        periodicIdealSheaf F L I S = (periodicLocusι F L I S).ker :=
          (periodicIdealSheaf F L I S).ker_subschemeι.symm
        _ ≤ _ := y.val.le_ker_comp _
    · intro h
      have : IsClosedImmersion (periodicLocusι F L I S) :=
        inferInstanceAs (IsClosedImmersion (periodicIdealSheaf F L I S).subschemeι)
      have hι : (periodicLocusι F L I S).ker ≤ x.val.ker :=
        (periodicIdealSheaf F L I S).ker_subschemeι.le.trans h
      let y := IsClosedImmersion.lift (periodicLocusι F L I S) x.val hι
      have hy := IsClosedImmersion.lift_fac (periodicLocusι F L I S) x.val hι
      refine ⟨⟨y, ?_⟩, hy⟩
      calc
        y ≫ (periodicLocus F L I S ↘ specA F) =
            (y ≫ periodicLocusι F L I S) ≫ (X ↘ specA F) := (Category.assoc _ _ _).symm
        _ = specOmegaToSpecA F Ω :=
          (congrArg (fun z ↦ z ≫ (X ↘ specA F)) hy).trans x.property
  rw [hKer, periodicIdealSheaf, iSup_le_iff]
  constructor
  · intro h b c hbc
    exact (equalizer_ker_le_iff (L.psi b).asHom (L.psi c).asHom xOver).mp
      (h ⟨(b, c), hbc⟩)
  · intro h p
    exact (equalizer_ker_le_iff (L.psi p.val.1).asHom (L.psi p.val.2).asHom xOver).mpr
      (h p.val.1 p.val.2 p.property)

/-- Paper: Complete B.1.2, (B.1.2.3), p. 601. The field of definition `F(x) ⊆ F̄` of a geometric
point `x : Spec Ω ⟶ 𝒳`, generated over `F` by the image of the residue field embedding
`κ(x) ↪ Ω`. -/
@[expose] def geomPointField {Ω : Type u} [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] (x : GeomPoint F Ω X) :
    IntermediateField F Ω :=
  IntermediateField.adjoin F (Set.range (Scheme.SpecToEquivOfField Ω X x.val).2.hom)

/-- Paper: Complete B.1.2, (B.1.2.3), p. 601. The compositum `F(𝒳(𝔣)(F̄))` of the fields of
definition of all geometric points of the periodic locus `𝒳(𝔣)`. -/
@[expose] def periodicFieldAt (Ω : Type u) [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IntermediateField F Ω :=
  ⨆ x ∈ periodicGeomPoints F Ω L I S, geomPointField F x

/-- Paper: Complete B.1.2, (B.1.2.3), p. 601. The periodic field
`F_Per(𝒳) = ⋃_𝔣 F(𝒳(𝔣)(F̄))` of a `Λ_A`-scheme `𝒳`, taken over all moduli `𝔣 = (I, S)` with
both finite and infinite parts varying. -/
@[expose] def periodicField (Ω : Type u) [Field Ω] [Algebra F Ω]
    {X : Scheme.{u}} [X.Over (specA F)] (L : FullLambdaStructure F X) :
    IntermediateField F Ω :=
  ⨆ (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}),
    periodicFieldAt F Ω L I S

end PeriodicFields

section SevenQuestions

/-- Paper: Complete B.1.2, (Q2)–(Q3), p. 601. Existence of an `A`-algebra isomorphism between two
`A`-algebras intertwining their commuting Frobenius lifts `ψ_𝔞` (an isomorphism of `Λ_A`-rings). -/
@[expose] def ExistsLambdaAlgEquiv {F : Type u} [Field F] [NumberField F]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra (𝓞 F) R₁] [Algebra (𝓞 F) R₂]
    (ψ₁ : (Ideal (𝓞 F))⁰ →* (R₁ →ₐ[𝓞 F] R₁))
    (ψ₂ : (Ideal (𝓞 F))⁰ →* (R₂ →ₐ[𝓞 F] R₂)) : Prop :=
  ∃ e : R₁ ≃ₐ[𝓞 F] R₂, ∀ (a : (Ideal (𝓞 F))⁰) (x : R₁), e (ψ₁ a x) = ψ₂ a (e x)

/-- Paper: Complete B.1.2, (Q3), p. 601. The canonical `A`-algebra homomorphism `B →ₐ[A] O`
sending `b ↦ 1 ⊗ b` when `1 ⊗ b ∈ O` for a subalgebra `O ≤ F ⊗_A B`. -/
@[expose] def toSubalgebraTensor {F : Type u} [Field F] [NumberField F]
    {B : Type u} [CommRing B] [Algebra (𝓞 F) B]
    (O : Subalgebra (𝓞 F) (F ⊗[𝓞 F] B))
    (hmem : ∀ b : B, ((1 : F) ⊗ₜ[𝓞 F] b) ∈ O) :
    B →ₐ[𝓞 F] O :=
  (Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := F) (B := B)).codRestrict O hmem

/-- Paper: Complete B.1.2, (Q1), p. 601. Question `(Q1)` in the full context `(A, M_F, 𝔯)`:
whether there is a flat separated finite-type full `Λ_A`-scheme `𝒳` whose field factors in
`Γ(𝒳(𝔣)_F, 𝒪)` generate `F(𝔣)` at every modulus `𝔣 = 𝔯𝔞` with infinite part `𝔯`. -/
@[expose] def QuestionQ1 (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∃ 𝒳 : FullLambdaScheme F, ∀ I : (Ideal (𝓞 F))⁰,
    allPointField F (GenericPeriodicRing F 𝒳.lambda I S) Ω = rayClassField F Ω I S

/-- Paper: Complete B.1.2, (Q2), p. 601. Question `(Q2)` in the full context `(A, M_F, 𝔯)`:
whether there is a flat separated finite-type full `Λ_A`-scheme `𝒳` satisfying `B_𝔣 ≃ R(𝔣)` as
`Λ_A`-rings at every modulus `𝔣 = 𝔯𝔞` with infinite part `𝔯`. -/
@[expose] def QuestionQ2 (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∃ 𝒳 : FullLambdaScheme F,
    letI : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
    ∀ I : (Ideal (𝓞 F))⁰,
      ExistsLambdaAlgEquiv (periodicRingPsi F 𝒳.lambda I S) (integralRayClassLambda F Ω I S).psi

/-- Paper: Complete B.1.2, (Q3), (B.1.2.4), p. 601. Condition (i) of `(Q3)`: `B_𝔣` embeds in
`B̃_𝔣` with finite additive index `[B̃_𝔣 : B_𝔣] < ∞`.
Deviation: E-045 makes the injectivity required by the index notation explicit. Flatness of
`𝒳` alone does not force `B_𝔣 ↪ F ⊗_A B_𝔣`. For `ℤ[ε]/(ε²)` with `ψ_m(ε) = mε`,
the relations at `(3)∞` kill `3ε` and the resulting `ε` maps to zero in the generic fibre. -/
@[expose] def Q3FiniteIndex {F : Type u} [Field F] [NumberField F]
    (𝒳 : FullLambdaScheme F) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (Btilde : ∀ I : (Ideal (𝓞 F))⁰,
      Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S))
    (hmem : ∀ (I : (Ideal (𝓞 F))⁰) (b : PeriodicRing F 𝒳.lambda I S),
      ((1 : F) ⊗ₜ[𝓞 F] b) ∈ Btilde I) : Prop :=
  ∀ I : (Ideal (𝓞 F))⁰,
    Function.Injective (toSubalgebraTensor (Btilde I) (hmem I)) ∧
    Finite (Btilde I ⧸ (toSubalgebraTensor (Btilde I) (hmem I)).toRingHom.toAddMonoidHom.range)

/-- Paper: Complete B.1.2, (Q3), (B.1.2.4), p. 601. Condition (ii) of `(Q3)`:
`{B_𝔣}_𝔣 →~ {B̃_𝔣}_𝔣` is an isomorphism in pro-rings, characterized by levelwise liftings
`g : B̃_{I'} →+* B_I` making both transition triangles commute. -/
@[expose] def Q3ProRingIso {F : Type u} [Field F] [NumberField F]
    (𝒳 : FullLambdaScheme F) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (Btilde : ∀ I : (Ideal (𝓞 F))⁰,
      Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S))
    (hmem : ∀ (I : (Ideal (𝓞 F))⁰) (b : PeriodicRing F 𝒳.lambda I S),
      ((1 : F) ⊗ₜ[𝓞 F] b) ∈ Btilde I) : Prop :=
  ∀ I : (Ideal (𝓞 F))⁰, ∃ (I' : (Ideal (𝓞 F))⁰) (h : I.val ∣ I'.val)
    (g : Btilde I' →+* PeriodicRing F 𝒳.lambda I S),
    (∀ y : Btilde I',
      ((toSubalgebraTensor (Btilde I) (hmem I) (g y) : Btilde I) :
        F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S) =
        periodicRingBaseChangeTransition F 𝒳.lambda I I' h S y.val) ∧
    (∀ x : PeriodicRing F 𝒳.lambda I' S,
      g (toSubalgebraTensor (Btilde I') (hmem I') x) =
        periodicRingTransition F 𝒳.lambda I I' h S x)

/-- Paper: Complete B.1.2, (Q3), (B.1.2.4), p. 601. Condition (iii) of `(Q3)`:
`B̃_𝔣 ≃ R(𝔣)` as `Λ_A`-rings (respecting the lifts `ψ_𝔞`) at every modulus `𝔣 = 𝔯I`. -/
@[expose] def Q3MaxOrderIso {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (𝒳 : FullLambdaScheme F) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (Btilde : ∀ I : (Ideal (𝓞 F))⁰,
      Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S)) : Prop :=
  letI : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
  ∀ I : (Ideal (𝓞 F))⁰, ∃ L : LambdaAStructure F (Btilde I),
    (∀ (a : (Ideal (𝓞 F))⁰) (y : Btilde I),
      (L.psi a y : F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S) =
        periodicRingBaseChangePsi F 𝒳.lambda I S a y.val) ∧
    ExistsLambdaAlgEquiv L.psi (integralRayClassLambda F Ω I S).psi

/-- Paper: Complete B.1.2, (Q3), (B.1.2.4), p. 601. Question `(Q3)` in the full context
`(A, M_F, 𝔯)`: whether there is a flat separated finite-type full `Λ_A`-scheme `𝒳` such that the
maximal integral `Λ_A`-orders `B̃_𝔣` in `F ⊗_A B_𝔣` exist at every modulus `𝔣 = 𝔯𝔞` and satisfy
all three conditions of (B.1.2.4). -/
@[expose] def QuestionQ3 (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∃ (𝒳 : FullLambdaScheme F)
    (Btilde : ∀ I : (Ideal (𝓞 F))⁰,
      Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S)),
    letI : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
    (∀ I, IsMaximalIntegralLambdaOrder F (periodicRingBaseChangePsi F 𝒳.lambda I S) (Btilde I)) ∧
    ∃ (hmem : ∀ (I : (Ideal (𝓞 F))⁰) (b : PeriodicRing F 𝒳.lambda I S),
      ((1 : F) ⊗ₜ[𝓞 F] b) ∈ Btilde I),
      Q3FiniteIndex 𝒳 S Btilde hmem ∧
      Q3ProRingIso 𝒳 S Btilde hmem ∧
      Q3MaxOrderIso (Ω := Ω) 𝒳 S Btilde

/-- Paper: Complete B.1.2, (Q4), p. 601. A subextension `L` of `F̄/F` is `Λ`-geometric if it is
contained in `F_Per(𝒳)` for some flat separated finite-type full `Λ_A`-scheme `𝒳 / 𝓞_F`. -/
@[expose] def IsLambdaGeometric (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (L : IntermediateField F Ω) : Prop :=
  ∃ 𝒳 : FullLambdaScheme F, L ≤ periodicField F Ω 𝒳.lambda

/-- Paper: Complete B.1.2, (Q4), p. 601. Question `(Q4)` for a fixed number field `F`: whether
`F^ab` is `Λ`-geometric (contained in `F_Per(𝒳)` for some flat separated finite-type full
`Λ_{𝓞_F}`-scheme `𝒳`). -/
@[expose] def QuestionQ4For (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] : Prop :=
  IsLambdaGeometric F Ω (maxAbelian F Ω)

/-- Paper: Complete B.1.2, (Q4), p. 601. Question `(Q4)` in full: whether `F^ab` is `Λ`-geometric
for some number field `F` other than `ℚ` and the imaginary quadratic fields (equivalently, of
positive unit rank `r_1 + r_2 - 1 > 0`). -/
@[expose] def QuestionQ4 : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F),
    0 < NumberField.Units.rank F ∧ QuestionQ4For F (AlgebraicClosure F)

-- TODO(later): specialize to Shimura's extension in BdS3 §12.2.
/-- Paper: Complete B.1.2, (Q5), p. 601. An intermediate field `L` admits a
`Λ`-geometric enlargement of infinite relative degree if it lies in such a field `K`
with `[K : L]` infinite. -/
@[expose] def HasInfiniteLambdaEnlargement (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (L : IntermediateField F Ω) : Prop :=
  ∃ (K : IntermediateField F Ω) (h : L ≤ K), IsLambdaGeometric F Ω K ∧
    letI : Algebra L K :=
      (Subalgebra.inclusion (show L.toSubalgebra ≤ K.toSubalgebra from h)).toRingHom.toAlgebra
    ¬ Module.Finite L K

/-- Paper: Complete B.1.2, (Q6), pp. 601–602. Question `(Q6)` for fixed infinite part `𝔯`:
whether `varprojlim_𝔞 R(𝔯𝔞)` contains a finitely generated `A`-subalgebra `C` dense in the
images of the inverse limit at every finite level `I`. -/
@[expose] def QuestionQ6 (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∃ C : Subalgebra (𝓞 F) (RayClassInverseLimit F Ω S),
    Algebra.FiniteType (𝓞 F) C ∧
    ∀ (I : (Ideal (𝓞 F))⁰) (x : RayClassInverseLimit F Ω S),
      ∃ c ∈ C, rayClassInverseLimitProj F Ω S I c = rayClassInverseLimitProj F Ω S I x

/-- Paper: Complete B.1.2, (Q6), p. 601. Strengthened Question `(Q6)`: whether such a dense
finitely generated `A`-subalgebra of `varprojlim_𝔞 R(𝔯𝔞)` can be chosen stable under all
the lifts `ψ_𝔞`. -/
@[expose] def QuestionQ6Stable (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Prop :=
  ∃ C : Subalgebra (𝓞 F) (RayClassInverseLimit F Ω S),
    Algebra.FiniteType (𝓞 F) C ∧
    (∀ (I : (Ideal (𝓞 F))⁰) (x : RayClassInverseLimit F Ω S),
      ∃ c ∈ C, rayClassInverseLimitProj F Ω S I c = rayClassInverseLimitProj F Ω S I x) ∧
    (∀ (a : (Ideal (𝓞 F))⁰) (c : RayClassInverseLimit F Ω S),
      c ∈ C → rayClassInverseLimitPsi F Ω S a c ∈ C)

/-- Paper: Complete B.1.2, (Q7), (B.1.2.5), pp. 601–602. Question `(Q7)` for fixed infinite part
`𝔯` and fixed maximal ideal `𝔮` of `R(𝔯)`: whether `d_𝔮(𝔞)` becomes constant for all multiples
`𝔞` of some nonzero ideal `𝔞₀`. -/
@[expose] def QuestionQ7 (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal] : Prop :=
  ∃ (a₀ : (Ideal (𝓞 F))⁰) (d : ℕ),
    ∀ a : (Ideal (𝓞 F))⁰, a₀.val ∣ a.val → conormalDim F Ω S q a = d

/-- Paper: Complete B.1.2, (Q7), pp. 601–602. Question `(Q7)` with the suggested limiting value
`r_1 + r_2 = Fintype.card (InfinitePlace F)` (the number of infinite places of `F`). -/
@[expose] def QuestionQ7SuggestedValue (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal] : Prop :=
  ∃ a₀ : (Ideal (𝓞 F))⁰,
    ∀ a : (Ideal (𝓞 F))⁰, a₀.val ∣ a.val →
      conormalDim F Ω S q a = Fintype.card (InfinitePlace F)

end SevenQuestions

end Masullo.AppendixB
