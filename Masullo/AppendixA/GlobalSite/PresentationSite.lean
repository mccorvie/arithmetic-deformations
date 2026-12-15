module

public import Masullo.AppendixA.GlobalSite.SmallEtaleHyperdescent
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Masullo.AppendixA.GlobalSite.PresentationSite_Imports

/-! Complete, Appendix A.

ADI v1, §5.7, p. 67 (TeX lines 4509–4545): the site of presentations with chosen equations over
a smooth scheme, Definition 5.7.1 (`def:i46-global-site`, TeX 4527–4545). Lemma 5.7.2 (the
projection) and Definition
5.7.3 and Lemma 5.7.4 are in `Sec5k`; Definition 5.7.5–Lemma 5.7.8 in `Sec5l`; §5.7.1 in
`Sec5m`–`Sec5o`.

Conventions (whole file).
* The paper fixes `X` smooth over `S` throughout §5.7 (TeX 4509–4512). The site machinery
  (`SiteTriple`, `siteTopology`, projections, restrictions) is stated for an arbitrary `S`-scheme
  `f : X → Spec S` as a general helper (Generality: no paper claim is made at that level); every
  paper claim of §5.7 binds `(_hf : Smooth f)` explicitly. The special fibre is
  `X₀ = EtaleSite.thickening f 0` as in `Sec5i`.
* The presentations with chosen equations are those of Definition 5.2.1 (`SitePresentation`), with
  ambient `A : CommAlgCat S` in the fixed universe; admissible ambient maps are
  `IsAdmissibleOver` (Definition 5.2.2). Objects of `𝒯_X` live in `Type 1`.
* Sheaves on the large sites `𝒯_X` and on `(X₀)_ét` with values in modules are taken in
  `ModuleCat.{1} SU`, `SU = ULift.{1} S`, so that sheafification exists (Mathlib's filtered colimits
  of modules require the ring and the modules in one universe). The concrete coefficient modules
  stay small (`ModuleCat.{0} S`) and are lifted by `liftSU`.

Deviation (whole file): Definition 5.7.1 allows every étale `V → U₀`; we take `V` affine étale
(`Scheme.AffineEtale`, `V = Spec C`). The affine étale objects form a dense subsite of the small
étale site (Mathlib `Scheme.AffineEtale.sheafEquiv`), so the categories of sheaves, the projection
`π_X` and all derived direct images are unchanged (the comparison of the two total sites is not
formalized here; see `.agent/REPORT.md`), and the sections formula (5.7.5) becomes
algebraic: on `V = Spec C`, `Γ(V_s(T), M̃|_{V_s(T)}) = C_s ⊗_A M` for the étale lift `C_s` of `C`.
-/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Coefficients on large sites -/

section Coefficients

/-- Paper: Complete §A.5.7 ("we work in a fixed universe"). The base ring `S = ℤ[q]` lifted to the
universe of the objects of `𝒯_X`, so that module-valued sheaves on `𝒯_X` can be sheafified. -/
@[expose] def SU : Type 1 := ULift.{1} S

/-- Paper: Complete §A.5.7. `SU` is a commutative ring. -/
instance instCommRingSUSec5j : CommRing SU := inferInstanceAs (CommRing (ULift.{1} S))

/-- Paper: Complete §A.5.7. The identification `SU ≅ S`. -/
@[expose] def downSU : SU →+* S := (ULift.ringEquiv (R := S)).toRingHom

/-- Paper: Complete §A.5.7. A small `S`-module as an `SU`-module in the universe of `𝒯_X`. -/
@[expose] def liftSU : ModuleCat.{0} S ⥤ ModuleCat.{1} SU :=
  ModuleCat.uliftFunctor.{1, 0} S ⋙ ModuleCat.restrictScalars downSU

/-- Paper: Complete §A.5.7. A small `Ŝ`-module as an `SU`-module (restriction of scalars along
`S → Ŝ`). -/
@[expose] def liftShSU : ModuleCat.{0} Sh ⥤ ModuleCat.{1} SU :=
  ModuleCat.restrictScalars (algebraMap S Sh) ⋙ liftSU

/-- Paper: Complete §A.5.7. `liftSU` preserves limits (so it preserves sheaves). -/
theorem liftSU_preservesLimits : PreservesLimitsOfSize.{0, 1} liftSU := by
  have h1 : PreservesLimitsOfSize.{0, 1} (ModuleCat.uliftFunctor.{1, 0} S) := by
    have : PreservesLimitsOfSize.{0, 1} (ModuleCat.uliftFunctor.{1, 0} S ⋙ forget _) := by
      change PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{0} S) ⋙
        CategoryTheory.uliftFunctor.{1})
      infer_instance
    have hl : HasLimitsOfSize.{0, 1} (ModuleCat.{1} S) :=
      ModuleCat.hasLimitsOfSize.{0, 1, 1, 0}
    have hr : ReflectsLimitsOfSize.{0, 1} (forget (ModuleCat.{1} S)) :=
      reflectsLimits_of_reflectsIsomorphisms
    exact preservesLimits_of_reflects_of_preserves (ModuleCat.uliftFunctor.{1, 0} S) (forget _)
  have h2 : PreservesLimitsOfSize.{0, 1}
      (ModuleCat.restrictScalars.{1} downSU) := inferInstance
  exact comp_preservesLimits _ _

/-- Paper: Complete §A.5.7. Lifting a small module is faithful on underlying elements: the value of
`liftSU` at `M` is `ULift M` with `s` acting as `s.down`. -/
theorem liftSU_obj_smul (M : ModuleCat.{0} S) (s : SU) (x : liftSU.obj M) :
    ((s • x : liftSU.obj M) : ULift.{1} M).down = downSU s • (x : ULift.{1} M).down := by
  rfl

end Coefficients

/-! ### Special fibres of affine charts -/

section Sec5jFibreHelpers

private theorem sec5j_fibreHom_id {R : Type} [CommRing R] [Algebra S R] :
    fibreHom (AlgHom.id S R) = RingHom.id (R ⧸ hIdeal R) := by
  refine Ideal.Quotient.ringHom_ext ?_
  ext x
  rfl

private theorem sec5j_fibreHom_comp {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R']
    [Algebra S R'] [CommRing R''] [Algebra S R''] (φ : R →ₐ[S] R') (ψ : R' →ₐ[S] R'') :
    fibreHom (ψ.comp φ) = (fibreHom ψ).comp (fibreHom φ) := by
  refine Ideal.Quotient.ringHom_ext ?_
  ext x
  rfl

end Sec5jFibreHelpers

section Fibres

/-- Paper: Complete §A.5.7. The special fibre `U₀ = Spec(R/hR)` of an affine `U = Spec R`. -/
@[expose] def fibreSpec (R : CommAlgCat.{0} S) : Scheme.{0} :=
  Spec (CommRingCat.of (R ⧸ hIdeal R))

/-- Paper: Complete §A.5.7. The identity induces the identity of special fibres. -/
theorem specMap_fibreHom_id (R : CommAlgCat.{0} S) :
    Spec.map (CommRingCat.ofHom (fibreHom (AlgHom.id S R))) = 𝟙 (fibreSpec R) := by
  rw [sec5j_fibreHom_id]
  exact Spec.map_id _

/-- Paper: Complete §A.5.7. Special fibres of composites compose. -/
theorem specMap_fibreHom_comp {R R' R'' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') (ψ : R' →ₐ[S] R'') :
    Spec.map (CommRingCat.ofHom (fibreHom (ψ.comp φ))) =
      (Spec.map (CommRingCat.ofHom (fibreHom ψ)) : fibreSpec R'' ⟶ fibreSpec R') ≫
        Spec.map (CommRingCat.ofHom (fibreHom φ)) := by
  rw [sec5j_fibreHom_comp, CommRingCat.ofHom_comp]
  exact Spec.map_comp _ _

/-- Paper: Complete §A.5.7. `Spec` of an identity algebra map. -/
theorem specMap_algHom_id (R : CommAlgCat.{0} S) :
    Spec.map (CommRingCat.ofHom (AlgHom.id S R).toRingHom) = 𝟙 _ :=
  Spec.map_id _

/-- Paper: Complete §A.5.7. `Spec` of a composite of algebra maps. -/
theorem specMap_algHom_comp {R R' R'' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') (ψ : R' →ₐ[S] R'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)

/-- Paper: Complete §A.5.7. The structure ring map `R/hR → C` of an affine étale `V = Spec C → U₀`. -/
@[expose] def strHom {R : CommAlgCat.{0} S} (V : (fibreSpec R).AffineEtale) :
    (R ⧸ hIdeal R) →+* V.left.unop :=
  (Spec.preimage (V.hom : Spec V.left.unop ⟶ Spec (CommRingCat.of (R ⧸ hIdeal R)))).hom

end Fibres

/-! ### Definition 5.7.1: the site of presentations with chosen equations -/

section Sec5jWitnessHelpers

/-- The affine line over `S` is smooth. -/
private theorem sec5j_line_smooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap S P[1]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- The toric ambient on `S[x]`. -/
private def sec5j_lineAmbient : Masullo.ADII.Ambient P[1] :=
  { lambda := (toric_polynomial (Fin 1)).choose
    special := (toric_polynomial (Fin 1)).choose_spec.1
    adams_q := fun _ hk ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hk
    flat := inferInstance }

/-- The identity presentation of `S[x]` with the empty chosen list. -/
private def sec5j_linePresentation : SitePresentation P[1] P[1] :=
  { toAmbient := sec5j_lineAmbient
    ε := AlgHom.id S P[1]
    onto := Function.surjective_id
    arity := 0
    equation := Fin.elim0
    generates := by
      rw [Set.range_eq_empty, Ideal.span_empty]
      exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm
    regular := by
      rw [List.ofFn_zero]
      exact RingTheory.Sequence.IsRegular.nil _ _ }

end Sec5jWitnessHelpers

section Site

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.7.1, p. 545, `def:i46-global-site`, display (A.5.7.1), ADI TeX lines 4527–4545. An
object `(U, T, V)` of `𝒯_X`: an affine étale chart `U = Spec R → X` (an `S`-morphism), a
presentation with chosen equations `T = (f : A ↠ R, v)` of `R` (Definition 5.2.1: `A` an `S`-flat
`Λ`-`S`-algebra, `v` a regular sequence generating `ker f`), and an (affine) étale `V → U₀`. -/
structure SiteTriple where
  /-- The coordinate ring of the chart `U`. -/
  R : CommAlgCat.{0} S
  /-- The étale chart `U = Spec R → X`. -/
  chart : Spec (CommRingCat.of R) ⟶ X
  /-- `U → X` is étale. -/
  etale : Etale chart
  /-- `U → X` is an `S`-morphism. -/
  over : chart ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S R))
  /-- The ambient algebra `A`. -/
  A : CommAlgCat.{0} S
  /-- The augmentation with chosen equations `T = (A ↠ R, v)`. -/
  T : SitePresentation A R
  /-- The étale neighbourhood `V → U₀`. -/
  V : (fibreSpec R).AffineEtale

variable {f}

/-- Paper: Complete Definition A.5.7.1, p. 545, ADI TeX lines 4537–4541. An arrow `(U', T', V') → (U, T, V)`: a map
`U' → U` over `X` (ring map `φ : R → R'`), an admissible `Λ`-`S`-map `ρ : A → A'` inducing `φ` on
the
quotients (`IsAdmissibleOver`: it carries `F^b D_v` into `F^b D_{v'}` for all `b ≥ 0`), and a map
`V' → V` over `U'₀ → U₀` (ring map `k : C → C'`). -/
@[ext]
structure SiteTriple.Hom (P Q : SiteTriple f) where
  /-- The ring map `R → R'` of `U' → U`. -/
  φ : Q.R →ₐ[S] P.R
  /-- `U' → U` is a map over `X`. -/
  chart_comm : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Q.chart = P.chart
  /-- The ambient map `A → A'`. -/
  ρ : Q.A →ₐ[S] P.A
  /-- The ambient map is admissible over `φ`. -/
  adm : IsAdmissibleOver Q.T P.T φ ρ
  /-- The map `V' → V` (on rings `C → C'`). -/
  k : P.V.left ⟶ Q.V.left
  /-- `V' → V` lies over `U'₀ → U₀`. -/
  k_comm : Scheme.Spec.map k ≫ Q.V.hom = P.V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom φ))

/-- Paper: Complete Definition A.5.7.1, p. 545. Identities of `𝒯_X` satisfy the conditions on arrows. -/
theorem SiteTriple.id_conditions (P : SiteTriple f) :
    Spec.map (CommRingCat.ofHom (AlgHom.id S P.R).toRingHom) ≫ P.chart = P.chart ∧
      Scheme.Spec.map (𝟙 P.V.left) ≫ P.V.hom =
        P.V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom (AlgHom.id S P.R))) := by
  refine ⟨?_, ?_⟩
  · rw [specMap_algHom_id, Category.id_comp]
  · rw [specMap_fibreHom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm

/-- Paper: Complete Definition A.5.7.1, p. 545 ("these arrows compose"). Composites satisfy the conditions on
arrows. -/
theorem SiteTriple.comp_conditions {P Q Q' : SiteTriple f} (a : SiteTriple.Hom P Q)
    (b : SiteTriple.Hom Q Q') :
    Spec.map (CommRingCat.ofHom (a.φ.comp b.φ).toRingHom) ≫ Q'.chart = P.chart ∧
      Scheme.Spec.map (a.k ≫ b.k) ≫ Q'.V.hom =
        P.V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom (a.φ.comp b.φ))) := by
  refine ⟨?_, ?_⟩
  · rw [specMap_algHom_comp, Category.assoc, b.chart_comm, a.chart_comm]
  · rw [specMap_fibreHom_comp, CategoryTheory.Functor.map_comp, Category.assoc, b.k_comm]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Spec.map (CommRingCat.ofHom (fibreHom b.φ))) a.k_comm).trans
        (Category.assoc _ _ _))

/-- Paper: Complete Definition A.5.7.1, p. 545. The category `𝒯_X`.

The paper notes that one *can* give each ambient by a specified isomorphic copy and transport the
arrows (as for the zigzags of §5.2). This is not needed here: the ambients already live in the
fixed universe and composition of algebra maps is associative on the nose. -/
instance instCategorySiteTripleSec5j : Category (SiteTriple f) where
  Hom := SiteTriple.Hom
  id P := ⟨AlgHom.id S P.R, P.id_conditions.1, AlgHom.id S P.A, isAdmissible_id P.T, 𝟙 _,
    P.id_conditions.2⟩
  comp a b := ⟨a.φ.comp b.φ, (SiteTriple.comp_conditions a b).1, a.ρ.comp b.ρ, b.adm.comp a.adm,
    a.k ≫ b.k, (SiteTriple.comp_conditions a b).2⟩
  id_comp _ := SiteTriple.Hom.ext rfl rfl (Category.id_comp _)
  comp_id _ := SiteTriple.Hom.ext rfl rfl (Category.comp_id _)
  assoc _ _ _ := SiteTriple.Hom.ext rfl rfl (Category.assoc _ _ _)

/-- Paper: Complete Definition A.5.7.1, p. 545. The inclusion of the arrows keeping `U, T` fixed: an arrow
`V → V'` of affine étale `U₀`-schemes gives `(U, T, V) → (U, T, V')`. -/
theorem SiteTriple.fibre_condition (P : SiteTriple f) {V V' : (fibreSpec P.R).AffineEtale}
    (u : V ⟶ V') :
    Scheme.Spec.map u.left ≫ V'.hom = V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom (AlgHom.id S P.R))) := by
  rw [specMap_fibreHom_id]
  exact u.w

/-- Paper: Complete Definition A.5.7.1, p. 545 ("a covering family of `(U, T, V)` is given by an étale covering
`(Vᵢ → V)ᵢ`, keeping `U, T` fixed"). The functor `V ↦ (U, T, V)` on affine étale `U₀`-schemes. -/
@[expose] def fibreIncl (P : SiteTriple f) : (fibreSpec P.R).AffineEtale ⥤ SiteTriple f where
  obj V := { P with V := V }
  map u := ⟨AlgHom.id S P.R, P.id_conditions.1, AlgHom.id S P.A, isAdmissible_id P.T, u.left,
    P.fibre_condition u⟩
  map_id _ := SiteTriple.Hom.ext rfl rfl rfl
  map_comp _ _ := SiteTriple.Hom.ext rfl rfl rfl

variable (f) in
/-- Paper: Complete Definition A.5.7.1, p. 545, ADI TeX lines 4544–4545. The Grothendieck topology on `𝒯_X`
generated by the coverings `(U, T, Vᵢ) → (U, T, V)` with `(Vᵢ → V)ᵢ` an étale covering: the smallest
topology in which the image of every covering sieve of the small (affine) étale site of `U₀`
covers. -/
@[expose] def siteTopology : GrothendieckTopology (SiteTriple f) :=
  sInf {J | ∀ (P : SiteTriple f) (Sv : Sieve P.V),
    Sv ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V →
      Sv.functorPushforward (fibreIncl P) ∈ J ((fibreIncl P).obj P.V)}

/-- Paper: Complete Definition A.5.7.1, p. 545 (non-vacuity). For the affine line `X = Spec S[x]`, smooth over
`S`, there is an object of `𝒯_X` with coordinate ring `S[x]` and empty chosen list. (The specific
object with the identity chart and `V = U₀` is fixed in `line_joint`, `Sec5l`.) -/
theorem siteTriple_witness :
    let f : Spec (CommRingCat.of P[1]) ⟶ Spec (CommRingCat.of S) :=
      Spec.map (CommRingCat.ofHom (algebraMap S P[1]))
    ∃ P : SiteTriple f, Smooth f ∧ P.R = CommAlgCat.of S P[1] ∧ P.T.arity = 0 ∧
      Nonempty (P ⟶ P) := by
  intro f
  have he : Etale (𝟙 (fibreSpec (CommAlgCat.of S P[1]))) := inferInstance
  exact ⟨⟨CommAlgCat.of S P[1], 𝟙 _, inferInstance, Category.id_comp _, CommAlgCat.of S P[1],
    sec5j_linePresentation,
    @Scheme.AffineEtale.mk _ (CommRingCat.of (P[1] ⧸ hIdeal P[1]))
      (𝟙 (fibreSpec (CommAlgCat.of S P[1]))) he⟩, sec5j_line_smooth, rfl, rfl, ⟨𝟙 _⟩⟩

end Site

end Masullo.ADI.Globalization
