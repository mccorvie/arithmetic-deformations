module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartIII.Chapter4.CompletedDeformation_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.4 ("The deformation and the order of the two
completions") through §III.4.2.4.1 ("The site of the deformation"), PDF pp. 321–322;
TeX lines 28927–29033.

Covers:
* The Milnor cochain models for derived completion `LΛ_t` and `LΛ_{(t₁, t₂)}` in any `Λ`-linear
  abelian category with countable products. Their termwise products compute the derived
  products for modules, and on étale sheaves they are applied to K-injective replacements.
* Theorem III.4.2.4.1 (`3lt:commute`, Commutation of completions and torsion, p. 321):
  colon ideal `(G_r : h^m) = b_r M_{max(r-m, 0)}` and `h^∞`-torsion `(E/G_r)[h^∞] = b_r E / G_r`
  `(III.4.2.4.1)` (`3lt:colons`); `h`-regularity on `E`, `Ê`, `E^h`, `(Ê)^h`, and
  `lim_r E^h / G_r E^h`; natural isomorphisms `Ê / h^m ≃ lim_r E / (h^m, G_r)` `(III.4.2.4.2)`
  (`3lt:modh`) and `(Ê)^h ≃ lim_m lim_r E / (h^m, G_r) ≃ lim_r E^h / G_r E^h` `(III.4.2.4.3)`
  (`3lt:commutations`); and agreement with derived `h`-completions and derived limits.
* §III.4.2.4.1 (p. 322): the presentation charts `T_{Y,U,a,r} = Spec(E(P^a, K^a)/G_r)`, the
  ringed deformation site `𝒮_G(X)` (`DeformationSiteObj`, `deformationSiteTopology`,
  `deformationStructureSheaf`), its derived global sections, and the comparison
  `RΓ(𝒮_G(X), 𝒪) ≃ C_Ad(X)` `(III.4.2.4.4)` (`3lt:deformedsite`).

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, etc.) are passed explicitly rather than via proposition-typed
`variable` binders. Continued in `Masullo.PartIII.Chapter4.DeformedDeRhamFiltration`
(§§III.4.2.4.2–III.4.2.4.3). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct Simplicial

/-! ### Functorial cochain-level derived completion `LΛ_t` and `LΛ_{(t₁, t₂)}` -/

section DerivedCompletion

variable {Λ : Type*} [CommRing Λ]
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

/-- Paper: Complete §III.4.2.4, pp. 321–323. Stage `m` of derived `t`-adic completion: the
mapping cone `K /ᴸ t^{m+1}` of multiplication by `t^{m+1}` on a cochain complex `K`. -/
@[expose] def derivedElemStage (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCone ((t ^ (m + 1)) • 𝟙 K)

/-- Canonical inclusion `K ⟶ K /ᴸ t^{m+1}` into stage `m` of derived `t`-adic completion. -/
def derivedElemInr (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    K ⟶ derivedElemStage t K m :=
  CochainComplex.mappingCone.inr ((t ^ (m + 1)) • 𝟙 K)

section DerivedElemStepHelpers

private theorem derivedElemStep_square (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    ((t ^ (m + 2)) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ ((t ^ (m + 1)) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul]
  congr 1
  ring

end DerivedElemStepHelpers

/-- Paper: Complete §III.4.2.4, pp. 321–323. Transition map `K /ᴸ t^{m+2} ⟶ K /ᴸ t^{m+1}`. -/
def derivedElemStep (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemStage t K (m + 1) ⟶ derivedElemStage t K m :=
  CochainComplex.mappingCone.map _ _ (t • 𝟙 K) (𝟙 K) (derivedElemStep_square t K m)

/-- Paper: Complete §III.4.2.4, pp. 321–323. The Milnor shift endomorphism on `∏_m (K /ᴸ t^{m+1})`. -/
def derivedElemOneMinusShift (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    (∏ᶜ derivedElemStage t K) ⟶ (∏ᶜ derivedElemStage t K) :=
  Pi.lift fun m ↦ Pi.π (derivedElemStage t K) m -
    Pi.π (derivedElemStage t K) (m + 1) ≫ derivedElemStep t K m

/-- The elementary transition is induced by multiplication by `t` and the identity. -/
theorem derivedElemStep_def (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemStep t K m =
      CochainComplex.mappingCone.map _ _ (t • 𝟙 K) (𝟙 K) (by
        simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (m + 1)]) := by
  rfl

/-- Projection of the elementary Milnor operator to stage `m`. -/
theorem derivedElemOneMinusShift_π (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemOneMinusShift t K ≫ Pi.π (derivedElemStage t K) m =
      Pi.π (derivedElemStage t K) m -
        Pi.π (derivedElemStage t K) (m + 1) ≫ derivedElemStep t K m :=
  Pi.lift_comp_π _ _

section DerivedElemAugmentHelpers

private theorem derivedElemInr_comp_step (t : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedElemInr t K (m + 1) ≫ derivedElemStep t K m = derivedElemInr t K m := by
  simp only [derivedElemInr, derivedElemStep, derivedElemStage, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.inr_desc, Category.id_comp]

private theorem derivedElemAugment_comp (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    (Pi.lift (derivedElemInr t K)) ≫ derivedElemOneMinusShift t K = 0 := by
  apply Pi.hom_ext
  intro m
  simp only [derivedElemOneMinusShift, Category.assoc, Pi.lift_comp_π,
    Preadditive.comp_sub, Pi.lift_comp_π_assoc, derivedElemInr_comp_step,
    sub_self, Limits.zero_comp]

end DerivedElemAugmentHelpers

/-- Paper: Complete §III.4.2.4, pp. 321–323. Cochain-level derived `t`-adic completion
`LΛ_t K = R lim_m (K /ᴸ t^{m+1})` realized as the Milnor mapping cocone. -/
@[expose] def derivedElemCompletion (t : Λ) (K : CochainComplex 𝒜 ℤ) : CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCocone (derivedElemOneMinusShift t K)

/-- Paper: Complete §III.4.2.4, pp. 321–323. Canonical completion morphism `K ⟶ LΛ_t K`. -/
def derivedElemCompletionMap (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    K ⟶ derivedElemCompletion t K :=
  CochainComplex.mappingCocone.lift _ (Pi.lift (derivedElemInr t K)) 0
    (by simp [derivedElemAugment_comp])

/-- Paper: Complete §III.4.2.4, pp. 321–323. Derived `t`-completeness of a cochain complex `K`:
the canonical completion map `K ⟶ LΛ_t K` is an isomorphism in `D(𝒜)`. -/
@[expose] def IsDerivedElemComplete [HasDerivedCategory 𝒜] (t : Λ) (K : CochainComplex 𝒜 ℤ) :
    Prop :=
  IsIso (DerivedCategory.Q.map (derivedElemCompletionMap t K))

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Stage `m` of derived `(t₁, t₂)`-adic
completion: the iterated Koszul cone `K /ᴸ (t₁^{m+1}, t₂^{m+1})`. -/
@[expose] def derivedPairStage (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCone ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m))

/-- Canonical inclusion `K ⟶ K /ᴸ (t₁^{m+1}, t₂^{m+1})`. -/
def derivedPairInr (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    K ⟶ derivedPairStage t₁ t₂ K m :=
  derivedElemInr t₁ K m ≫
    CochainComplex.mappingCone.inr ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m))

section DerivedPairStepHelpers

private theorem derivedPairStep_square (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    ((t₂ ^ (m + 2)) • 𝟙 (derivedElemStage t₁ K (m + 1))) ≫ derivedElemStep t₁ K m =
      (t₂ • derivedElemStep t₁ K m) ≫ ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m)) := by
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul]
  congr 1
  ring

end DerivedPairStepHelpers

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Transition map between consecutive
stages of derived `(t₁, t₂)`-adic completion. -/
def derivedPairStep (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairStage t₁ t₂ K (m + 1) ⟶ derivedPairStage t₁ t₂ K m :=
  CochainComplex.mappingCone.map _ _
    (t₂ • derivedElemStep t₁ K m) (derivedElemStep t₁ K m)
    (derivedPairStep_square t₁ t₂ K m)

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Milnor shift endomorphism for
derived `(t₁, t₂)`-adic completion. -/
def derivedPairOneMinusShift (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    (∏ᶜ derivedPairStage t₁ t₂ K) ⟶ (∏ᶜ derivedPairStage t₁ t₂ K) :=
  Pi.lift fun m ↦ Pi.π (derivedPairStage t₁ t₂ K) m -
    Pi.π (derivedPairStage t₁ t₂ K) (m + 1) ≫ derivedPairStep t₁ t₂ K m

/-- The pair transition uses the first transition on both summands, scaled by `t₂`
on the shifted summand. -/
theorem derivedPairStep_def (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairStep t₁ t₂ K m =
      CochainComplex.mappingCone.map _ _ (t₂ • derivedElemStep t₁ K m)
        (derivedElemStep t₁ K m) (by
          simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id,
            smul_smul, pow_succ t₂ (m + 1)]) := by
  rfl

/-- Projection of the two-element Milnor operator to stage `m`. -/
theorem derivedPairOneMinusShift_π (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) (m : ℕ) :
    derivedPairOneMinusShift t₁ t₂ K ≫ Pi.π (derivedPairStage t₁ t₂ K) m =
      Pi.π (derivedPairStage t₁ t₂ K) m -
        Pi.π (derivedPairStage t₁ t₂ K) (m + 1) ≫ derivedPairStep t₁ t₂ K m :=
  Pi.lift_comp_π _ _

section DerivedPairAugmentHelpers

private theorem derivedPairAugment_comp (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    (Pi.lift (derivedPairInr t₁ t₂ K)) ≫ derivedPairOneMinusShift t₁ t₂ K = 0 := by
  apply Pi.hom_ext
  intro m
  simp only [derivedPairOneMinusShift, Category.assoc, Pi.lift_comp_π,
    Preadditive.comp_sub, Pi.lift_comp_π_assoc, Limits.zero_comp]
  apply sub_eq_zero.mpr
  symm
  simp only [derivedPairInr, derivedPairStep, derivedPairStage, Category.assoc,
    CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_desc]
  rw [← Category.assoc, derivedElemInr_comp_step]

end DerivedPairAugmentHelpers

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Cochain-level derived `(t₁, t₂)`-adic
completion `LΛ_{(t₁, t₂)} K = R lim_m (K /ᴸ (t₁^{m+1}, t₂^{m+1}))`. -/
@[expose] def derivedPairCompletion (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) : CochainComplex 𝒜 ℤ :=
  CochainComplex.mappingCocone (derivedPairOneMinusShift t₁ t₂ K)

/-- Paper: Complete §III.4.2.4.3, (III.4.2.4.6), p. 323. Canonical completion morphism
`K ⟶ LΛ_{(t₁, t₂)} K`. -/
def derivedPairCompletionMap (t₁ t₂ : Λ) (K : CochainComplex 𝒜 ℤ) :
    K ⟶ derivedPairCompletion t₁ t₂ K :=
  CochainComplex.mappingCocone.lift _ (Pi.lift (derivedPairInr t₁ t₂ K)) 0
    (by simp [derivedPairAugment_comp])

/-- The completion map is the Milnor lift of the two successive cone inclusions. -/
theorem derivedPairCompletionMap_lift (a b : Λ) (K : CochainComplex 𝒜 ℤ) :
    ∃ h, derivedPairCompletionMap a b K =
      CochainComplex.mappingCocone.lift (derivedPairOneMinusShift a b K)
        (Pi.lift (fun n : ℕ => CochainComplex.mappingCone.inr ((a ^ (n + 1)) • 𝟙 K) ≫
          CochainComplex.mappingCone.inr ((b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)))) 0 h := by
  have h : CochainComplex.HomComplex.δ (-1) 0 0 +
      CochainComplex.HomComplex.Cochain.ofHom
        (Pi.lift (derivedPairInr a b K) ≫ derivedPairOneMinusShift a b K) = 0 := by
    simp only [CochainComplex.HomComplex.δ_zero, derivedPairAugment_comp,
      CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]
  exact ⟨h, rfl⟩

end DerivedCompletion

/-! ### §III.4.2.4: Theorem III.4.2.4.1 (Commutation of completions and torsion) -/

section MilnorTowerModel

variable {Λ : Type} [CommRing Λ]

/-- The 2-term Milnor cochain complex computing `R lim_r X_r` of an inverse tower
`X_0 ← X_1 ← X_2 ← …` of `Λ`-modules, concentrated in degrees `0` and `1` with differential
`1 - T : (x_r) ↦ (x_r - step_r(x_{r+1}))`. -/
@[expose] def milnorTowerComplex (X : ℕ → ModuleCat.{0} Λ) (step : ∀ r : ℕ, X (r + 1) ⟶ X r) :
    CochainComplex (ModuleCat.{0} Λ) ℤ :=
  let P : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, X r)
  let oneMinusT : P ⟶ P := ModuleCat.ofHom
    { toFun := fun x r ↦ x r - (step r).hom (x (r + 1))
      map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]; abel
      map_smul' := fun a x ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub] }
  CochainComplex.mappingCocone
    (HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map oneMinusT)
      ComplexShape.embeddingUpNat)

/-- The Milnor complex of a decreasing ideal system, with the actual quotient transitions. -/
def systemMilnorComplex (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : CochainComplex (ModuleCat.{0} Λ) ℤ :=
  let X := fun n ↦ ModuleCat.of Λ (A ⧸ T.level n)
  let d : ∀ n : ℕ, X (n + 1) ⟶ X n := fun n ↦
    ModuleCat.ofHom (Ideal.quotientMapₐ (T.level n) (AlgHom.id Λ A)
      (T.anti (Nat.le_succ n))).toLinearMap
  milnorTowerComplex X d

/-- Paper: Complete Theorem III.4.2.4.1, pp. 321–322. A tower of quotient modules
with surjective quotient transitions has derived limit concentrated in degree zero. -/
def SystemDerivedAgreement (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} Λ)
  letI : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  Nonempty (DerivedCategory.Q.obj (systemMilnorComplex Λ A T) ≅
    (DerivedCategory.singleFunctor (ModuleCat.{0} Λ) 0).obj (ModuleCat.of Λ T.limit))

section SystemDerivedHelpers

private theorem systemMilnor_shortExact {A : Type} [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) :
    letI : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
    ∃ S₀ : ShortComplex (ModuleCat.{0} Λ), S₀.ShortExact ∧
      ∃ (_e : S₀.X₁ ≅ ModuleCat.of Λ T.limit),
        let F := CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙
          ComplexShape.embeddingUpNat.extendFunctor _
        CochainComplex.mappingCocone (F.map S₀.g) = systemMilnorComplex Λ A T := by
  let : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  let P := ModuleCat.of Λ (∀ n, A ⧸ T.level n)
  let ι : ModuleCat.of Λ T.limit ⟶ P := ModuleCat.ofHom
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, Algebra.smul_def]; rfl }
  let d : P ⟶ P := ModuleCat.ofHom
    { toFun := fun x n ↦ x n - T.step n (x (n + 1))
      map_add' := fun x y ↦ funext fun n ↦ by simp only [Pi.add_apply, map_add]; abel
      map_smul' := fun a x ↦ funext fun n ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
        congr 1
        exact map_smul (Ideal.quotientMapₐ (T.level n) (AlgHom.id Λ A)
          (T.anti (Nat.le_succ n))).toLinearMap a (x (n + 1)) }
  have hd (x : T.limit) (n : ℕ) : d (ι x) n = 0 :=
    sub_eq_zero.mpr (T.compat x (Nat.le_succ n)).symm
  have w : ι ≫ d = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x ↦ funext (hd x))
  refine ⟨ShortComplex.mk ι d w, ?_, Iso.refl _, rfl⟩
  apply ModuleCat.shortComplex_shortExact
  · intro x
    constructor
    · intro hx
      refine ⟨⟨x, TauCeti.mem_ringTowerLimit.mpr fun n ↦ ?_⟩, rfl⟩
      exact (sub_eq_zero.mp (congrFun hx n)).symm
    · rintro ⟨y, rfl⟩
      exact funext (hd y)
  · exact Subtype.val_injective
  · exact Stacks.InverseSystem.surjective_pi_sub_shift (fun n x ↦ T.step n x)
      (fun n ↦ Ideal.Quotient.factor_surjective (T.anti (Nat.le_succ n)))

end SystemDerivedHelpers

/-- Paper: Complete Theorem III.4.2.4.1, pp. 321–322. The derived limit of the
quotient tower is its ordinary limit in degree zero. -/
theorem system_derived (Λ A : Type) [CommRing Λ] [CommRing A] [Algebra Λ A]
    (T : Masullo.System A) : SystemDerivedAgreement Λ A T := by
  let := HasDerivedCategory.standard (ModuleCat.{0} Λ)
  let : Algebra Λ T.limit := (T.of.comp (algebraMap Λ A)).toAlgebra
  obtain ⟨S₀, hS₀, e₀, he⟩ := systemMilnor_shortExact (Λ := Λ) T
  let F := CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _
  let e := ComplexShape.Embedding.singleUpNatCompExtendFunctorIso (ModuleCat.{0} Λ)
  have hS : (S₀.map F).ShortExact := ShortComplex.shortExact_of_iso
    (S₀.mapNatIso e.symm)
    (hS₀.map_of_exact (CochainComplex.singleFunctor _ 0))
  let f := CochainComplex.mappingCocone.liftShortComplex (S₀.map F)
  have hf : QuasiIso f := CochainComplex.mappingCocone.quasiIso_lift_of_shortExact hS
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf
  dsimp only [SystemDerivedAgreement]
  rw [← he]
  exact ⟨(asIso (DerivedCategory.Q.map f)).symm ≪≫
    DerivedCategory.Q.mapIso (e.app S₀.X₁) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e₀⟩

end MilnorTowerModel

section CommutationOfCompletions

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- Paper: Complete III.4.2.4, p. 321. The `h`-adic completion `E^h` of the global Adams envelope
`E = adamsEnvelope M K`. Structured type with `inferInstanceAs`. -/
@[expose] def adamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) : Type :=
  AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) (adamsEnvelope M K)

instance instCommRingAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    CommRing (adamsEnvelopeHAdic M K) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K)))

instance instAlgebraSAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    Algebra S (adamsEnvelopeHAdic M K) :=
  letI : Algebra S
      (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
        (adamsEnvelope M K)) :=
    ((algebraMap (adamsEnvelope M K)
        (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
          (adamsEnvelope M K))).comp (algebraMap S (adamsEnvelope M K))).toAlgebra
  inferInstanceAs (Algebra S
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K)))

/-- Paper: Complete III.4.2.4, p. 321. Canonical `S`-algebra map `E →ₐ[S] E^h`. -/
def toAdamsEnvelopeHAdic {ι : Type} (K : Ideal P[ι]) :
    adamsEnvelope M K →ₐ[S] adamsEnvelopeHAdic M K where
  __ := algebraMap (adamsEnvelope M K)
    (AdicCompletion (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (adamsEnvelope M K))
  commutes' _ := rfl

/-- Paper: Complete III.4.2.4, p. 321. The `h`-adic completion `(Ê)^h` of the `h`-factorial
completion `Ê = factorialCompletion M K hh`. Structured type with `inferInstanceAs`. -/
@[expose] def factorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type :=
  AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
    (factorialCompletion M K hh)

instance instCommRingFactorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (factorialCompletionHAdic M K hh) :=
  inferInstanceAs (CommRing
    (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
      (factorialCompletion M K hh)))

instance instAlgebraSFactorialCompletionHAdic {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (factorialCompletionHAdic M K hh) :=
  letI : Algebra S
      (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
        (factorialCompletion M K hh)) :=
    ((algebraMap (factorialCompletion M K hh)
        (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
          (factorialCompletion M K hh))).comp
      (algebraMap S (factorialCompletion M K hh))).toAlgebra
  inferInstanceAs (Algebra S
    (AdicCompletion (Ideal.span {algebraMap S (factorialCompletion M K hh) PowerSeries.X})
      (factorialCompletion M K hh)))

section DoubleLimitSystems

/-- The factorial ideal decreases with level even after adding a fixed power of h. -/
theorem modHFactorialSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) :
    Antitone (fun r : ℕ ↦
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
        hFactorialFiltration M K hh r) := by
  intro i j hij
  apply sup_le_sup_left
  simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.2), p. 321. Filtration `r ↦ (h^m, G_r)` on `E`. -/
@[expose] def modHFactorialSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m : ℕ) : Masullo.System (adamsEnvelope M K) where
  level r := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
    hFactorialFiltration M K hh r
  anti := modHFactorialSystem_anti M K hh m

private theorem hAdicExtendedSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Antitone (fun r : ℕ ↦
      (hFactorialFiltration M K hh r).map (toAdamsEnvelopeHAdic M K).toRingHom) := by
  intro i j hij
  apply Ideal.map_mono
  simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. Extended `h`-factorial filtration
`r ↦ G_r E^h` on `E^h`. -/
def hAdicExtendedSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Masullo.System (adamsEnvelopeHAdic M K) where
  level r := (hFactorialFiltration M K hh r).map (toAdamsEnvelopeHAdic M K).toRingHom
  anti := hAdicExtendedSystem_anti M K hh

private theorem diagonalMixedSystem_anti {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Antitone (fun n : ℕ ↦
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
        hFactorialFiltration M K hh n) := by
  intro i j hij
  apply sup_le_sup
  · exact Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd _ (pow_dvd_pow PowerSeries.X hij))
  · simpa only [hFactorialSystem_level] using (hFactorialSystem M K hh).anti hij

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. Diagonal system `n ↦ (h^n, G_n)` on `E`,
whose limit computes the iterated limit `lim_m lim_r E / (h^m, G_r)`. -/
def diagonalMixedSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Masullo.System (adamsEnvelope M K) where
  level n := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
    hFactorialFiltration M K hh n
  anti := diagonalMixedSystem_anti M K hh

/-- The diagonal chooses the same index for the power of `h` and the factorial level. -/
theorem diagonalMixedSystem_level {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) :
    (diagonalMixedSystem M K hh).level n = (modHFactorialSystem M K hh n).level n := by
  rfl

end DoubleLimitSystems

/-- Paper: Complete III.4.2.4, (III.4.2.4.3), p. 321. The completed envelope
`lim_r E^h / G_r E^h` (first `h`-adically completed, then `h`-factorially completed).
Structured type with `inferInstanceAs`. -/
@[expose] def hAdicThenFactorialCompletion {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type :=
  (hAdicExtendedSystem M K hh).limit

instance instCommRingHAdicThenFactorial {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (hAdicThenFactorialCompletion M K hh) :=
  inferInstanceAs (CommRing (hAdicExtendedSystem M K hh).limit)

instance instAlgebraSHAdicThenFactorial {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (hAdicThenFactorialCompletion M K hh) :=
  letI : Algebra S (hAdicExtendedSystem M K hh).limit :=
    ((hAdicExtendedSystem M K hh).of.comp (algebraMap S (adamsEnvelopeHAdic M K))).toAlgebra
  inferInstanceAs (Algebra S (hAdicExtendedSystem M K hh).limit)

/-- Paper: Complete Theorem III.4.2.4.1 (colon ideal & `h^∞`-torsion), (III.4.2.4.1), p. 321.
For a finite polynomial presentation `P = S[X_i] ↠ R` of a smooth `B`-algebra `R` and `m, r ≥ 1`:
`(G_r : h^m) = b_r M_{max(r - m, 0)}` and `(E / G_r)[h^∞] = b_r E / G_r`.
(Here `r - m` on `ℕ` equals `max(r - m, 0)` and `M_0 = orderIdeal M K hh 0 = ⊤`.) -/
theorem hFactorialFiltration_colon_and_torsion {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let E := adamsEnvelope M K
    let hE : E := algebraMap S E PowerSeries.X
    let br : E := algebraMap S E (factorialSeries M r)
    let Gr := hFactorialFiltration M K hh r
    (∀ x : E, hE ^ m * x ∈ Gr ↔ x ∈ Ideal.span {br} * orderIdeal M K hh (r - m)) ∧
    (∀ x : E ⧸ Gr, (∃ k : ℕ, (PowerSeries.X ^ k : S) • x = 0) ↔
      x ∈ (Ideal.span {br}).map (Ideal.Quotient.mk Gr)) := by sorry

/-- Paper: Complete Theorem III.4.2.4.1 (`h`-regularity), p. 321. Multiplication by `h` is
injective on `E`, `Ê`, `E^h`, `(Ê)^h`, and `lim_r E^h / G_r E^h`. -/
theorem h_isSMulRegular_completions {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    IsSMulRegular (adamsEnvelope M K) (PowerSeries.X : S) ∧
    IsSMulRegular (factorialCompletion M K hh) (PowerSeries.X : S) ∧
    IsSMulRegular (adamsEnvelopeHAdic M K) (PowerSeries.X : S) ∧
    IsSMulRegular (factorialCompletionHAdic M K hh) (PowerSeries.X : S) ∧
    IsSMulRegular (hAdicThenFactorialCompletion M K hh) (PowerSeries.X : S) := by sorry

/-- Paper: Complete Theorem III.4.2.4.1 (reduction mod `h^m`), (III.4.2.4.2), p. 321. For
`m ≥ 1`, there is a natural `S`-algebra isomorphism `Ê / h^m Ê ≃ lim_r E / (h^m, G_r)`. -/
theorem factorialCompletion_mod_hPow_iso {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (m : ℕ) (hm : 1 ≤ m) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    letI : Algebra S (modHFactorialSystem M K hh m).limit :=
      ((modHFactorialSystem M K hh m).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    ∃ e : (factorialCompletion M K hh ⧸
        Ideal.span {algebraMap S (factorialCompletion M K hh) (PowerSeries.X ^ m)}) ≃ₐ[S]
        (modHFactorialSystem M K hh m).limit,
      ∀ (x : factorialCompletion M K hh) (r : ℕ),
        (e (Ideal.Quotient.mk _ x)).val r =
          Ideal.Quotient.factor (show (hFactorialSystem M K hh).level r ≤
            (modHFactorialSystem M K hh m).level r from by
              rw [hFactorialSystem_level]; exact le_sup_right) (x.val r) := by sorry

/-- Paper: Complete III.4.2.4, p. 322. The mixed quotient tower with fixed
factorial level `r` and varying `h`-adic level. -/
@[expose] def fixedFactorialSystem {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Masullo.System (adamsEnvelope M K) where
  level m := Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ m)} ⊔
    hFactorialFiltration M K hh r
  anti := fun _ _ hij ↦ sup_le_sup_right
    (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (pow_dvd_pow PowerSeries.X hij))) _

private theorem diagonalMixed_level_le {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (diagonalMixedSystem M K hh).level (max m r) ≤
      (modHFactorialSystem M K hh m).level r := by
  apply sup_le_sup
  · exact Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd _ (pow_dvd_pow PowerSeries.X (le_max_left m r)))
  · simpa only [hFactorialSystem_level] using
      (hFactorialSystem M K hh).anti (le_max_right m r)

/-- Paper: Complete Theorem III.4.2.4.1, (III.4.2.4.3), p. 321. Projection
from the cofinal diagonal to the mixed quotient at levels `(m,r)`. -/
def diagonalMixedProjection {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ)
    (x : (diagonalMixedSystem M K hh).limit) :
    adamsEnvelope M K ⧸ (modHFactorialSystem M K hh m).level r :=
  Ideal.Quotient.factor (diagonalMixed_level_le M K hh m r) (x.val (max m r))

/-- Projection from the ordinary adic quotient to a mixed quotient. -/
theorem adicPow_le_mixed {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X} ^ m ≤
      (fixedFactorialSystem M K hh r).level m := by
  rw [Ideal.span_singleton_pow, ← map_pow]
  exact le_sup_left

/-- Projection from the factorial quotient to a mixed quotient. -/
theorem factorial_level_le_mixed {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (m r : ℕ) :
    (hFactorialSystem M K hh).level r ≤ (modHFactorialSystem M K hh m).level r := by
  rw [hFactorialSystem_level]
  exact le_sup_right

/-- Paper: Complete Theorem III.4.2.4.1 (commutation of completions), (III.4.2.4.3), p. 321.
Natural `S`-algebra isomorphisms
`(Ê)^h ≃ lim_m lim_r E / (h^m, G_r) ≃ lim_r E^h / G_r E^h`,
together with closedness `E^h / G_r E^h ≃ lim_m E / (h^m, G_r)` at each level `r ≥ 1`. -/
theorem completions_commute_iso {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    letI : Algebra S (diagonalMixedSystem M K hh).limit :=
      ((diagonalMixedSystem M K hh).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra
    let E := adamsEnvelope M K
    let Ē := factorialCompletion M K hh
    let hE : Ideal E := Ideal.span {algebraMap S E PowerSeries.X}
    let hĒ : Ideal Ē := Ideal.span {algebraMap S Ē PowerSeries.X}
    letI (r : ℕ) : Algebra S (fixedFactorialSystem M K hh r).limit :=
      ((fixedFactorialSystem M K hh r).of.comp (algebraMap S E)).toAlgebra
    ∃ (eL : factorialCompletionHAdic M K hh ≃ₐ[S] (diagonalMixedSystem M K hh).limit)
      (eR : hAdicThenFactorialCompletion M K hh ≃ₐ[S] (diagonalMixedSystem M K hh).limit)
      (e : ∀ r : ℕ, (adamsEnvelopeHAdic M K ⧸ (hAdicExtendedSystem M K hh).level r) ≃ₐ[S]
        (fixedFactorialSystem M K hh r).limit),
      (∀ (x : factorialCompletionHAdic M K hh) (y : Ē) (m r : ℕ),
        AdicCompletion.evalₐ hĒ m x = Ideal.Quotient.mk _ y →
        diagonalMixedProjection M K hh m r (eL x) =
          Ideal.Quotient.factor (factorial_level_le_mixed M K hh m r) (y.val r)) ∧
      (∀ (x : hAdicThenFactorialCompletion M K hh) (m r : ℕ),
        diagonalMixedProjection M K hh m r (eR x) = (e r (x.val r)).val m) ∧
      (∀ (x : adamsEnvelopeHAdic M K) (m r : ℕ),
        (e r (Ideal.Quotient.mk _ x)).val m =
          Ideal.Quotient.factor (adicPow_le_mixed M K hh m r) (AdicCompletion.evalₐ hE m x)) := by sorry

section DerivedAgreementHelpers

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem III.4.2.4.1 (derived completions and derived limits), p. 321.
The derived `h`-completions of `E` and `Ê`, and the derived inverse limits of the towers
`r ↦ E / G_r`, `r ↦ E / (h^m, G_r)`, and `r ↦ E^h / G_r E^h`, agree in `D(S)` with the
corresponding ordinary completions placed in degree `0`. -/
theorem completions_derived_agreement {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let single (A : Type) [CommRing A] [Algebra S A] : CochainComplex (ModuleCat.{0} S) ℤ :=
      ((CochainComplex.single₀ (ModuleCat.{0} S)).obj (ModuleCat.of S A)).extend
        ComplexShape.embeddingUpNat
    Nonempty (DerivedCategory.Q.obj
        (derivedElemCompletion (PowerSeries.X : S) (single (adamsEnvelope M K))) ≅
      DerivedCategory.Q.obj (single (adamsEnvelopeHAdic M K))) ∧
    Nonempty (DerivedCategory.Q.obj
        (derivedElemCompletion (PowerSeries.X : S) (single (factorialCompletion M K hh))) ≅
      DerivedCategory.Q.obj (single (factorialCompletionHAdic M K hh))) ∧
    IsDerivedElemComplete (PowerSeries.X : S) (single (factorialCompletionHAdic M K hh)) ∧
    IsDerivedElemComplete (PowerSeries.X : S) (single (hAdicThenFactorialCompletion M K hh)) ∧
    SystemDerivedAgreement S _ (hFactorialSystem M K hh) ∧
    (∀ m, SystemDerivedAgreement S _ (modHFactorialSystem M K hh m)) ∧
    SystemDerivedAgreement S _ (diagonalMixedSystem M K hh) ∧
    SystemDerivedAgreement S _ (hAdicExtendedSystem M K hh) ∧
    (∀ r, SystemDerivedAgreement S _ (fixedFactorialSystem M K hh r)) := by sorry

end DerivedAgreementHelpers

end CommutationOfCompletions

/-! ### §III.4.2.4.1: The site of the deformation `𝒮_G(X)` and `(III.4.2.4.4)` -/

section DeformationSite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "memH" => presentationMap_ker_mem_h (H := H)

/-- Paper: Complete III.4.2.4.1, p. 322. A chart index `(Y, U, a, r)` of the deformation site
`𝒮_G(X)`: an affine étale chart `Y = Spec R → X`, a finite generating set `U ⊂ R` over `B`,
a simplex degree `a ≥ 0`, and a factorial level `r ≥ 1`. -/
structure DeformationChart (X : (smoothBSchemes H).FullSubcategory) where
  Y : X.obj.left.AffineEtale
  U : Finset Y.left.unop
  gen :
    letI : Algebra (𝓞 H) Y.left.unop :=
      (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U : Set Y.left.unop) = ⊤
  a : SimplexCategory
  r : ℕ+

/-- Paper: Complete III.4.2.4.1, p. 322. An arrow of charts `(Y', U', a', r') ⟶ (Y, U, a, r)` in
the scheme direction: a morphism `Y' → Y` over `X` carrying `U` into `U'` on pullback, a simplex
arrow `θ : [a] ⟶ [a']`, and `r' ≤ r`. -/
@[ext] structure DeformationChartHom {X : (smoothBSchemes H).FullSubcategory}
    (c' c : DeformationChart X) where
  y : c'.Y ⟶ c.Y
  genMap : ∀ u ∈ c.U, y.left.unop.hom u ∈ c'.U
  θ : c.a ⟶ c'.a
  levelLE : c'.r ≤ c.r

instance instCategoryDeformationChart {X : (smoothBSchemes H).FullSubcategory} :
    Category.{0} (DeformationChart X) where
  Hom := DeformationChartHom
  id c := ⟨𝟙 c.Y, fun _ hu ↦ hu, 𝟙 c.a, le_rfl⟩
  comp f g := ⟨f.y ≫ g.y, fun u hu ↦ f.genMap _ (g.genMap u hu), g.θ ≫ f.θ,
    f.levelLE.trans g.levelLE⟩
  id_comp _ := DeformationChartHom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := DeformationChartHom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := DeformationChartHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

/-- Kernel ideal `K^a` of the repeated polynomial presentation `P^a = S[X_{j,u}] → R` for a
deformation chart `(Y, U, a, r)`. -/
@[expose] def deformationChartKer {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Ideal P[Fin (ch.a.len + 1) × ch.U] :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  RingHom.ker (presentationMap H fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val)

/-- Paper: Complete III.4.2.4.1, p. 322. Coordinate ring `E(P^a, K^a) / G_r` of the chart
`T_{Y,U,a,r}`. Structured type with `inferInstanceAs`. -/
def deformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Type :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val

instance instCommRingDeformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : CommRing (deformationChartRing M ch) :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  inferInstanceAs (CommRing (adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val))

instance instAlgebraSDeformationChartRing {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Algebra S (deformationChartRing M ch) :=
  letI : Algebra (𝓞 H) ch.Y.left.unop :=
    (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  inferInstanceAs (Algebra S (adamsEnvelope M (deformationChartKer ch) ⧸
    hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val))

section ChartMapHelpers

private theorem exists_deformationChartRingHom {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) ch'.Y.left.unop :=
      (Scheme.Spec.preimage (ch'.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    let φ : Fin (ch.a.len + 1) × ch.U → Fin (ch'.a.len + 1) × ch'.U :=
      fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)
    let K := deformationChartKer ch
    let L := deformationChartKer ch'
    let G := hFactorialFiltration M K (memH _) ch.r.val
    let G' := hFactorialFiltration M L (memH _) ch'.r.val
    ∃! ψ : deformationChartRing M ch →ₐ[S] deformationChartRing M ch',
      ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
        (hρ : G ≤ G'.comap ρ.toRingHom)
        (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
        (∀ x : adamsEnvelope M K,
          (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
        (∀ p : P[Fin (ch.a.len + 1) × ch.U],
          ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
        ψ = Ideal.quotientMapₐ G' ρ hρ := by sorry

end ChartMapHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. Induced `S`-algebra substitution map
`E(P^a, K^a)/G_r →ₐ[S] E(P'^{a'}, K'^{a'})/G_{r'}` sending each variable `X_{j,u}` to
`X_{θ(j), f*(u)}`. -/
def deformationChartRingHom {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    deformationChartRing M ch →ₐ[S] deformationChartRing M ch' :=
  (exists_deformationChartRingHom M f).exists.choose

/-- Paper: Complete III.4.2.4.1, p. 322. The affine scheme `T_{Y,U,a,r} = Spec(E(P^a, K^a)/G_r)`. -/
@[expose] def deformationChartScheme {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) : Scheme.{0} :=
  Scheme.Spec.obj (op (CommRingCat.of (deformationChartRing M ch)))

/-- Paper: Complete III.4.2.4.1, p. 322. Induced scheme morphism `T_{Y',U',a',r'} ⟶ T_{Y,U,a,r}`. -/
@[expose] def deformationChartSchemeMap {X : (smoothBSchemes H).FullSubcategory}
    {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    deformationChartScheme M ch' ⟶ deformationChartScheme M ch :=
  Scheme.Spec.map (CommRingCat.ofHom (deformationChartRingHom M f).toRingHom).op

section ChartArrowCongruence

-- Package the substitution with its source and target before comparing charts
-- over different bases. The existence witness is proof irrelevant.
private def arrowFromPresentation {ι κ : Type} (K : Ideal P[ι]) (L : Ideal P[κ])
    (r s : ℕ) (φ : ι → κ) (hK : MvPolynomial.C PowerSeries.X ∈ K)
    (hL : MvPolynomial.C PowerSeries.X ∈ L)
    (h : let G := hFactorialFiltration M K hK r
         let G' := hFactorialFiltration M L hL s
         ∃! ψ : (adamsEnvelope M K ⧸ G) →ₐ[S] (adamsEnvelope M L ⧸ G'),
           ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
             (hρ : G ≤ G'.comap ρ.toRingHom)
             (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
             (∀ x : adamsEnvelope M K,
               (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
             (∀ p : P[ι], ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
             ψ = Ideal.quotientMapₐ G' ρ hρ) : Arrow Scheme.{0} :=
  Arrow.mk (Scheme.Spec.map (@CommRingCat.ofHom
    (adamsEnvelope M K ⧸ hFactorialFiltration M K hK r)
    (adamsEnvelope M L ⧸ hFactorialFiltration M L hL s) _ _ h.exists.choose.toRingHom).op)

-- The three final arguments of arrowFromPresentation are all proofs.
private theorem arrowFromPresentation_congr
    {ι κ ι' κ' : Type} {K : Ideal P[ι]} {L : Ideal P[κ]} {r s : ℕ} {φ : ι → κ}
    {K' : Ideal P[ι']} {L' : Ideal P[κ']} {r' s' : ℕ} {φ' : ι' → κ'}
    (h : (⟨ι, κ, K, L, r, s, φ⟩ : Σ i j : Type, Ideal P[i] × Ideal P[j] × ℕ × ℕ × (i → j)) =
      ⟨ι', κ', K', L', r', s', φ'⟩)
    (hK hL hf hK' hL' hf') :
    arrowFromPresentation M K L r s φ hK hL hf =
      arrowFromPresentation M K' L' r' s' φ' hK' hL' hf' := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
  have ee := eq_of_heq e
  simp only [Prod.mk.injEq] at ee
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ee
  rfl

/-- The variable types, presentation kernels, factorial levels and variable substitution
determining a chart arrow, independent of the ambient smooth scheme. -/
@[expose] def chartArrowData {X : (smoothBSchemes H).FullSubcategory}
    {a b : DeformationChart X} (f : a ⟶ b) :
    Σ i j : Type, Ideal P[i] × Ideal P[j] × ℕ × ℕ × (i → j) :=
  ⟨Fin (b.a.len + 1) × b.U, Fin (a.a.len + 1) × a.U,
    deformationChartKer b, deformationChartKer a, b.r.val, a.r.val,
    fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)⟩

private theorem chartKer_mem {X : (smoothBSchemes H).FullSubcategory} (a : DeformationChart X) :
    MvPolynomial.C PowerSeries.X ∈ deformationChartKer a := by
  let : Algebra (𝓞 H) a.Y.left.unop :=
    (Scheme.Spec.preimage (a.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
  exact presentationMap_ker_mem_h (H := H) (fun p : Fin (a.a.len + 1) × a.U ↦ p.2.val)

/-- Equal substitution data give equal bundled scheme arrows, even across base schemes. -/
theorem chartArrow_congr {X Y : (smoothBSchemes H).FullSubcategory}
    {a b : DeformationChart X} {a' b' : DeformationChart Y}
    (f : a ⟶ b) (f' : a' ⟶ b')
    (e : chartArrowData f = chartArrowData f') :
    Arrow.mk (deformationChartSchemeMap M f) = Arrow.mk (deformationChartSchemeMap M f') :=
  arrowFromPresentation_congr M e
    (chartKer_mem b) (chartKer_mem a) (exists_deformationChartRingHom M f)
    (chartKer_mem b') (chartKer_mem a') (exists_deformationChartRingHom M f')

end ChartArrowCongruence

section ChartSchemeFunctorHelpers

private theorem deformationChartSchemeMap_id {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) :
    deformationChartSchemeMap M (𝟙 ch) = 𝟙 (deformationChartScheme M ch) := by
  obtain ⟨ρ, hρ, hd, hval, _, hquot⟩ :=
    (exists_deformationChartRingHom M (𝟙 ch)).exists.choose_spec
  have hloc : IsLocalization.map _ _ hd =
      RingHom.id (Localization (allDenoms M (Fin (ch.a.len + 1) × ch.U))) := by
    apply IsLocalization.ringHom_ext (allDenoms M (Fin (ch.a.len + 1) × ch.U))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]
    have hφ : (fun p : Fin (ch.a.len + 1) × ch.U ↦
        ((𝟙 ch : ch ⟶ ch).θ.toOrderHom p.1,
          ⟨(𝟙 ch : ch ⟶ ch).y.left.unop.hom p.2.val,
            (𝟙 ch : ch ⟶ ch).genMap p.2.val p.2.property⟩)) = id := by
      funext i
      exact Prod.ext rfl (Subtype.ext rfl)
    rw [hφ]
    exact congrArg (algebraMap _ _) (MvPolynomial.rename_id_apply p)
  have hρid (x : adamsEnvelope M (deformationChartKer ch)) : ρ x = x :=
    Subtype.ext (by simpa only [hloc, RingHom.id_apply] using hval x)
  have hring : deformationChartRingHom M (𝟙 ch) =
      AlgHom.id S (deformationChartRing M ch) := by
    rw [deformationChartRingHom, hquot]
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (hρid y)
  rw [deformationChartSchemeMap, hring]
  exact CategoryTheory.Functor.map_id Scheme.Spec (op (CommRingCat.of (deformationChartRing M ch)))

private theorem deformationChartSchemeMap_comp {X : (smoothBSchemes H).FullSubcategory}
    {c₁ c₂ c₃ : DeformationChart X} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    deformationChartSchemeMap M (f ≫ g) =
      deformationChartSchemeMap M f ≫ deformationChartSchemeMap M g := by
  obtain ⟨ρf, hρf, hdf, hvf, _, hqf⟩ := (exists_deformationChartRingHom M f).exists.choose_spec
  obtain ⟨ρg, hρg, hdg, hvg, _, hqg⟩ := (exists_deformationChartRingHom M g).exists.choose_spec
  obtain ⟨ρfg, hρfg, hdfg, hvfg, _, hqfg⟩ :=
    (exists_deformationChartRingHom M (f ≫ g)).exists.choose_spec
  let ι (ch : DeformationChart X) := Fin (ch.a.len + 1) × ch.U
  let φ {c' c : DeformationChart X} (k : c' ⟶ c) : ι c → ι c' :=
    fun p ↦ (k.θ.toOrderHom p.1,
      ⟨k.y.left.unop.hom p.2.val, k.genMap p.2.val p.2.property⟩)
  let loc (ch : DeformationChart X) := Localization (allDenoms M (ι ch))
  let lf : loc c₂ →+* loc c₁ := IsLocalization.map (loc c₁) (MvPolynomial.rename (φ f)).toRingHom hdf
  let lg : loc c₃ →+* loc c₂ := IsLocalization.map (loc c₂) (MvPolynomial.rename (φ g)).toRingHom hdg
  let lfg : loc c₃ →+* loc c₁ :=
    IsLocalization.map (loc c₁) (MvPolynomial.rename (φ (f ≫ g))).toRingHom hdfg
  have hloc : lfg = lf.comp lg := by
    apply IsLocalization.ringHom_ext (allDenoms M (ι c₃))
    apply RingHom.ext
    intro p
    simp only [lfg, lf, lg, RingHom.comp_apply, IsLocalization.map_eq]
    have hφ : φ (f ≫ g) = φ f ∘ φ g := by
      funext q
      exact Prod.ext rfl (Subtype.ext rfl)
    have hrename : MvPolynomial.rename (φ (f ≫ g)) p =
        MvPolynomial.rename (φ f) (MvPolynomial.rename (φ g) p) := by
      rw [hφ, MvPolynomial.rename_rename]
    exact congrArg (algebraMap _ _) hrename
  have hρ (x : adamsEnvelope M (deformationChartKer c₃)) : ρfg x = ρf (ρg x) := by
    apply Subtype.ext
    exact (hvfg x).trans ((DFunLike.congr_fun hloc x.val).trans
      ((congrArg lf (hvg x).symm).trans (hvf (ρg x)).symm))
  have hring : deformationChartRingHom M (f ≫ g) =
      (deformationChartRingHom M f).comp (deformationChartRingHom M g) := by
    rw [show deformationChartRingHom M (f ≫ g) = _ from hqfg,
      show deformationChartRingHom M f = _ from hqf,
      show deformationChartRingHom M g = _ from hqg]
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (hρ y)
  rw [deformationChartSchemeMap, hring, deformationChartSchemeMap, deformationChartSchemeMap]
  exact CategoryTheory.Functor.map_comp Scheme.Spec
    (CommRingCat.ofHom (deformationChartRingHom M f).toRingHom).op
    (CommRingCat.ofHom (deformationChartRingHom M g).toRingHom).op

end ChartSchemeFunctorHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. An object of the deformation site `𝒮_G(X)`: a chart
`T_{Y,U,a,r}` together with an étale scheme `W → T_{Y,U,a,r}` over it. -/
structure DeformationSiteObj (X : (smoothBSchemes H).FullSubcategory) where
  chart : DeformationChart X
  etale : (deformationChartScheme M chart).Etale

/-- Paper: Complete III.4.2.4.1, p. 322. A morphism in `𝒮_G(X)`: an arrow of charts together with
a compatible morphism of étale schemes over it. -/
@[ext] structure DeformationSiteHom {X : (smoothBSchemes H).FullSubcategory}
    (o' o : DeformationSiteObj M X) where
  chartHom : o'.chart ⟶ o.chart
  schemeHom : o'.etale.left ⟶ o.etale.left
  comm : schemeHom ≫ o.etale.hom = o'.etale.hom ≫ deformationChartSchemeMap M chartHom

instance instCategoryDeformationSiteObj {X : (smoothBSchemes H).FullSubcategory} :
    Category.{0} (DeformationSiteObj M X) where
  Hom := DeformationSiteHom M
  id o := ⟨𝟙 o.chart, 𝟙 o.etale.left, by
    rw [Category.id_comp, deformationChartSchemeMap_id M o.chart]
    exact (Category.comp_id o.etale.hom).symm⟩
  comp f g := ⟨f.chartHom ≫ g.chartHom, f.schemeHom ≫ g.schemeHom, by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
      deformationChartSchemeMap_comp M f.chartHom g.chartHom]⟩
  id_comp _ := DeformationSiteHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := DeformationSiteHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := DeformationSiteHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Paper: Complete III.4.2.4.1, p. 322. A sieve on an object `(chart, W)` of `𝒮_G(X)` contains
an étale covering at fixed index if it contains a jointly surjective family of étale maps
`W' → W` with identity chart arrow. -/
@[expose] def ContainsDeformationCover {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) (s : Sieve o) : Prop :=
  ∀ x : o.etale.left, ∃ (W' : (deformationChartScheme M o.chart).Etale)
    (f : DeformationSiteHom M ⟨o.chart, W'⟩ o),
    s f ∧ f.chartHom = 𝟙 o.chart ∧ AlgebraicGeometry.Etale f.schemeHom ∧
    x ∈ Set.range f.schemeHom.base

/-- Paper: Complete III.4.2.4.1, p. 322. The Grothendieck topology on `𝒮_G(X)` generated by
étale coverings at a fixed chart index. -/
@[expose] def deformationSiteTopology (X : (smoothBSchemes H).FullSubcategory) :
    GrothendieckTopology (DeformationSiteObj M X) :=
  sInf {J | ∀ (o : DeformationSiteObj M X) (s : Sieve o), ContainsDeformationCover M o s → s ∈ J o}

/-- Canonical `S = B⟦h⟧`-algebra structure ring homomorphism on `Γ(o.etale.left, ⊤)` for an
object `o` of `𝒮_G(X)`. -/
@[expose] def deformationObjAlgMap {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) : S →+* Γ(o.etale.left, ⊤) :=
  ((CommRingCat.ofHom (algebraMap S (deformationChartRing M o.chart))) ≫
    (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M o.chart))).inv ≫
    o.etale.hom.appTop).hom

section DeformationSheafHelpers

private theorem deformationObjAlgHom_comm {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : DeformationSiteHom M o' o) (s : S) :
    f.schemeHom.appTop.hom (deformationObjAlgMap M o s) = deformationObjAlgMap M o' s := by
  let R (ch : DeformationChart X) := CommRingCat.of (deformationChartRing M ch)
  let a (ch : DeformationChart X) : CommRingCat.of S ⟶ R ch :=
    CommRingCat.ofHom (algebraMap S (deformationChartRing M ch))
  let j : R o.chart ⟶ R o'.chart := CommRingCat.ofHom
    (deformationChartRingHom M f.chartHom).toRingHom
  let i (ch : DeformationChart X) := (Scheme.ΓSpecIso (R ch)).inv
  have ha : a o.chart ≫ j = a o'.chart :=
    CommRingCat.hom_ext (RingHom.ext (deformationChartRingHom M f.chartHom).commutes)
  have hi : i o.chart ≫ (deformationChartSchemeMap M f.chartHom).appTop = j ≫ i o'.chart :=
    (Scheme.ΓSpecIso_inv_naturality j).symm
  have hc : o.etale.hom.appTop ≫ f.schemeHom.appTop =
      (deformationChartSchemeMap M f.chartHom).appTop ≫ o'.etale.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun k ↦ k.appTop) f.comm
  have he : (a o.chart ≫ i o.chart ≫ o.etale.hom.appTop) ≫ f.schemeHom.appTop =
      a o'.chart ≫ i o'.chart ≫ o'.etale.hom.appTop := by
    let t := (deformationChartSchemeMap M f.chartHom).appTop
    calc
      _ = a o.chart ≫ i o.chart ≫ (o.etale.hom.appTop ≫ f.schemeHom.appTop) :=
        (Category.assoc _ _ _).trans (congrArg (a o.chart ≫ ·) (Category.assoc _ _ _))
      _ = a o.chart ≫ i o.chart ≫ t ≫ o'.etale.hom.appTop :=
        congrArg (fun k ↦ a o.chart ≫ i o.chart ≫ k) hc
      _ = a o.chart ≫ (i o.chart ≫ t) ≫ o'.etale.hom.appTop :=
        congrArg (a o.chart ≫ ·) (Category.assoc _ _ _).symm
      _ = a o.chart ≫ (j ≫ i o'.chart) ≫ o'.etale.hom.appTop :=
        congrArg (fun k ↦ a o.chart ≫ k ≫ o'.etale.hom.appTop) hi
      _ = (a o.chart ≫ j) ≫ i o'.chart ≫ o'.etale.hom.appTop :=
        (congrArg (a o.chart ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ i o'.chart ≫ o'.etale.hom.appTop) ha
  exact congrArg (fun k : CommRingCat.of S ⟶ Γ(o'.etale.left, ⊤) ↦ k.hom s) he

private def deformationObjAlgHom {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : DeformationSiteHom M o' o) :
    letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
    letI : Algebra S Γ(o'.etale.left, ⊤) := (deformationObjAlgMap M o').toAlgebra
    Γ(o.etale.left, ⊤) →ₐ[S] Γ(o'.etale.left, ⊤) :=
  letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
  letI : Algebra S Γ(o'.etale.left, ⊤) := (deformationObjAlgMap M o').toAlgebra
  { f.schemeHom.appTop.hom with commutes' := deformationObjAlgHom_comm M f }

private def deformationStructureObj {X : (smoothBSchemes H).FullSubcategory}
    (o : (DeformationSiteObj M X)ᵒᵖ) : ModuleCat.{1} (ULift.{1} S) :=
  letI : Algebra S Γ(o.unop.etale.left, ⊤) := (deformationObjAlgMap M o.unop).toAlgebra
  letI : Module S Γ(o.unop.etale.left, ⊤) := Algebra.toModule
  (moduleCatLift S).obj (ModuleCat.of S Γ(o.unop.etale.left, ⊤))

private def deformationStructureMap {X : (smoothBSchemes H).FullSubcategory}
    {o₁ o₂ : (DeformationSiteObj M X)ᵒᵖ} (f : o₁ ⟶ o₂) :
    deformationStructureObj M o₁ ⟶ deformationStructureObj M o₂ :=
  letI : Algebra S Γ(o₁.unop.etale.left, ⊤) := (deformationObjAlgMap M o₁.unop).toAlgebra
  letI : Algebra S Γ(o₂.unop.etale.left, ⊤) := (deformationObjAlgMap M o₂.unop).toAlgebra
  letI : Module S Γ(o₁.unop.etale.left, ⊤) := Algebra.toModule
  letI : Module S Γ(o₂.unop.etale.left, ⊤) := Algebra.toModule
  (moduleCatLift S).map
    (ModuleCat.ofHom (R := S) (X := ModuleCat.of S Γ(o₁.unop.etale.left, ⊤))
      (Y := ModuleCat.of S Γ(o₂.unop.etale.left, ⊤))
      (deformationObjAlgHom M f.unop).toLinearMap)

private theorem deformationStructurePresheaf_id {X : (smoothBSchemes H).FullSubcategory}
    (o : (DeformationSiteObj M X)ᵒᵖ) :
    deformationStructureMap M (𝟙 o) = 𝟙 (deformationStructureObj M o) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  apply ULift.ext
  exact ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := o.unop.etale.left)) x

private theorem deformationStructurePresheaf_comp {X : (smoothBSchemes H).FullSubcategory}
    {o₁ o₂ o₃ : (DeformationSiteObj M X)ᵒᵖ} (f : o₁ ⟶ o₂) (g : o₂ ⟶ o₃) :
    deformationStructureMap M (f ≫ g) =
      deformationStructureMap M f ≫ deformationStructureMap M g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  apply ULift.ext
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g.unop.schemeHom f.unop.schemeHom) x

end DeformationSheafHelpers

/-- Paper: Complete III.4.2.4.1, p. 322. The structure presheaf `𝒪 : o ↦ Γ(W, 𝒪_W)` on `𝒮_G(X)`
valued in `ModuleCat.{1} (ULift S)`. -/
def deformationStructurePresheaf (X : (smoothBSchemes H).FullSubcategory) :
    (DeformationSiteObj M X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S) where
  obj := deformationStructureObj M
  map := deformationStructureMap M
  map_id := deformationStructurePresheaf_id M
  map_comp := deformationStructurePresheaf_comp M

/-- Paper: Complete III.4.2.4.1, p. 322. The structure presheaf on `𝒮_G(X)` is a sheaf for
`deformationSiteTopology`. -/
theorem deformationStructurePresheaf_isSheaf (X : (smoothBSchemes H).FullSubcategory) :
    Presheaf.IsSheaf (deformationSiteTopology M X) (deformationStructurePresheaf M X) := by sorry

/-- Paper: Complete III.4.2.4.1, p. 322. The structure sheaf `𝒪` on `𝒮_G(X)`. -/
def deformationStructureSheaf (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  ⟨deformationStructurePresheaf M X, deformationStructurePresheaf_isSheaf M X⟩

section DeformationCohomology

attribute [local instance] HasDerivedCategory.standard

/-- Existence of an injective resolution of a sheaf of `S`-modules on `𝒮_G(X)`. -/
theorem exists_deformationSite_injectiveResolution (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    ∃ (I : CochainComplex (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) ℕ)
      (ι : (CochainComplex.single₀ _).obj ℱ ⟶ I), QuasiIso ι ∧ ∀ n, Injective (I.X n) := by sorry

private instance instDeformationGammaZero (X : (smoothBSchemes H).FullSubcategory) :
    (sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙
      lim).PreservesZeroMorphisms where
  map_zero ℱ 𝒢 := by
    apply limit.hom_ext
    intro o
    simp only [Functor.comp_map, lim_map, limMap_π, Limits.zero_comp]
    change limit.π _ o ≫ (0 : ℱ.obj.obj o ⟶ 𝒢.obj.obj o) = 0
    exact Limits.comp_zero

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Cochain complex computing derived global
sections `RΓ(𝒮_G(X), ℱ)` via an injective resolution on `𝒮_G(X)`. -/
def deformationSiteSheafComplex (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ :=
  let Γ := sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙ lim
  let I := (exists_deformationSite_injectiveResolution M X ℱ).choose
  ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Derived global sections
`RΓ(𝒮_G(X), 𝒪)` in `D(ULift S)`. -/
def deformationSiteCohomology (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  DerivedCategory.Q.obj (deformationSiteSheafComplex M X (deformationStructureSheaf M X))

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. For smooth `X / B`, the ringed
deformation site `𝒮_G(X)` computes `C_Ad(X)`: `RΓ(𝒮_G(X), 𝒪) ≃ C_Ad(X)`. -/
theorem deformationSite_comparison (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (deformationSiteCohomology M X ≅
      (moduleCatLift S).mapDerivedCategory.obj
        (etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M))) := by sorry

end DeformationCohomology

end DeformationSite

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4 through §III.4.2.4.1:
over `F = H = ℚ` at any rational prime `p`, on the smooth affine line `X = Spec B[x]`, the
hypotheses of Theorem III.4.2.4.1 are jointly satisfied with `h` regular on `E`, `Ê`, `E^h`,
`(Ê)^h`, and `lim_r E^h / G_r E^h`. The nonzero double completion is derived `h`-complete,
the factorial tower has derived and ordinary limits in agreement, and the deformation site
`𝒮_G(X)` is inhabited by a chart object `(Y, {x}, [0], 1)`. -/
theorem completedDeformation_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (R : (smoothBAlgebras ℚ).FullSubcategory)
      (X : (smoothBSchemes ℚ).FullSubcategory)
      (u : Unit → R.obj) (o : DeformationSiteObj M X),
      let K := RingHom.ker (presentationMap ℚ u)
      let hh := presentationMap_ker_mem_h (H := ℚ) u
      let h := (PowerSeries.X : PowerSeries (𝓞 ℚ))
      let single (A : Type) [CommRing A] [Algebra (PowerSeries (𝓞 ℚ)) A] :=
        ((CochainComplex.single₀ (ModuleCat.{0} (PowerSeries (𝓞 ℚ)))).obj
          (ModuleCat.of _ A)).extend ComplexShape.embeddingUpNat
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      (1 : R.obj) ≠ 0 ∧
      Function.Surjective (presentationMap ℚ u) ∧
      IsSMulRegular (adamsEnvelope M K) h ∧
      IsSMulRegular (factorialCompletion M K hh) h ∧
      IsSMulRegular (adamsEnvelopeHAdic M K) h ∧
      IsSMulRegular (factorialCompletionHAdic M K hh) h ∧
      IsSMulRegular (hAdicThenFactorialCompletion M K hh) h ∧
      (1 : factorialCompletionHAdic M K hh) ≠ 0 ∧
      IsDerivedElemComplete h (single (factorialCompletionHAdic M K hh)) ∧
      SystemDerivedAgreement (PowerSeries (𝓞 ℚ)) (adamsEnvelope M K) (hFactorialSystem M K hh) ∧
      IsIso o.chart.Y.hom ∧ IsIso o.etale.hom ∧ Nonempty o.etale.left ∧
      ContainsDeformationCover M o ⊤ ∧
      o.chart.a = ⦋0⦌ ∧ o.chart.r = 1 := by sorry

end NonVacuityWitness


section DeformationSitePublicAPI

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "memH" => presentationMap_ker_mem_h (H := H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing `S`-algebra equivalence identifying
`deformationChartRing M ch` with the quotient of `adamsEnvelope M (deformationChartKer ch)` by
`hFactorialFiltration`. -/
def deformationChartRingEquiv {X : (smoothBSchemes H).FullSubcategory}
    (ch : DeformationChart X) :
    letI : Algebra (𝓞 H) ch.Y.left.unop :=
      (Scheme.Spec.preimage (ch.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    (adamsEnvelope M (deformationChartKer ch) ⧸
      hFactorialFiltration M (deformationChartKer ch) (memH _) ch.r.val) ≃ₐ[S]
      deformationChartRing M ch :=
  AlgEquiv.refl

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing isomorphism identifying the sections of
`deformationStructureSheaf M X` at `o` with `Γ(o.etale.left, ⊤)` lifted to `ModuleCat.{1}`. -/
def deformationStructureSheaf_obj_iso {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) :
    letI : Algebra S Γ(o.etale.left, ⊤) := (deformationObjAlgMap M o).toAlgebra
    letI : Module S Γ(o.etale.left, ⊤) := Algebra.toModule
    (deformationStructureSheaf M X).obj.obj (op o) ≅
      (moduleCatLift S).obj (ModuleCat.of S Γ(o.etale.left, ⊤)) :=
  Iso.refl _

/-- Paper: Complete III.4.2.4.1, p. 322. Characterizing formula for the restriction maps of
`deformationStructureSheaf M X`. -/
theorem deformationStructureSheaf_map_apply {X : (smoothBSchemes H).FullSubcategory}
    {o' o : DeformationSiteObj M X} (f : o' ⟶ o)
    (x : (deformationStructureSheaf M X).obj.obj (op o)) :
    ((deformationStructureSheaf_obj_iso M o').hom
      ((deformationStructureSheaf M X).obj.map f.op x)).down =
      f.schemeHom.appTop.hom ((deformationStructureSheaf_obj_iso M o).hom x).down := by
  rfl

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Characterizing specification of
`deformationSiteSheafComplex M X ℱ` via an injective resolution of `ℱ` on `𝒮_G(X)`. -/
theorem deformationSiteSheafComplex_spec (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    ∃ (I : CochainComplex (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) ℕ)
      (ι : (CochainComplex.single₀ _).obj ℱ ⟶ I),
      QuasiIso ι ∧ (∀ n, Injective (I.X n)) ∧
      Nonempty (deformationSiteSheafComplex M X ℱ ≅
        (((sheafToPresheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⋙
          lim).mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
            ComplexShape.embeddingUpNat) := by
  let h := exists_deformationSite_injectiveResolution M X ℱ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2, ⟨Iso.refl _⟩⟩

/-- Paper: Complete III.4.2.4.1, (III.4.2.4.4), p. 322. Characterizing equality for
`deformationSiteCohomology`. -/
theorem deformationSiteCohomology_def (X : (smoothBSchemes H).FullSubcategory) :
    deformationSiteCohomology M X =
      DerivedCategory.Q.obj (deformationSiteSheafComplex M X (deformationStructureSheaf M X)) := by
  rfl

end DeformationSitePublicAPI

end Masullo.ADIII
