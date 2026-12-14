module

public import Masullo.ArithmeticDeformations.II.Sec7h_Charts
public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleForms
import Masullo.ArithmeticDeformations.II.Sec7h_FormsSheaf_Imports

/-!
# Ordinary differential forms on the small étale site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 951 and 955).

On a smooth affine chart the module of forms is finite projective. Étale base change
transports it to all charts over it. Thus one can glue forms by gluing scalar coordinates
in a finite free module and applying the splitting, as in `Masullo.ADIV.projective_sheafFor`.
The coordinate rings satisfy descent by subcanonicity. The affine basis equivalence then
extends each row to the small étale site. No linearity over the chart rings is needed
for the differential.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open KaehlerDifferential TensorProduct
local notation "Forms" R:arg n:arg => (⋀[R]^(n) (Ω[R⁄ℤ]))

section ChartPullback

variable (Y : smoothSchemes.FullSubcategory)

local notation "CR" => chartRings Y ⋙ smoothRings.ι

variable {U V W : Y.obj.AffineEtaleᵒᵖ}

/-- Every morphism between affine étale charts induces an étale ring map. -/
theorem chartRings_map_etale (f : U ⟶ V) : ((CR).map f).hom.Etale := by
  have h : Etale ((Scheme.AffineEtale.Spec Y.obj).map f.unop).left := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := f.unop.left.unop)).mp h

/-- Restriction of the degree-`q` row, with source and target displayed as
exterior powers so that both coordinate ring actions are available. -/
@[expose] def chartFormsMap (f : U ⟶ V) (q : ℕ) :
    Forms ((CR).obj U) q →ₗ[ℤ] Forms ((CR).obj V) q :=
  (((chartComplex Y deRham).X q).map f).hom

/-- Restricting ordinary forms twice is restriction along the composite. -/
theorem chartFormsMap_comp (f : U ⟶ V) (g : V ⟶ W) (q : ℕ)
    (ω : Forms ((CR).obj U) q) :
    chartFormsMap Y (f ≫ g) q ω = chartFormsMap Y g q (chartFormsMap Y f q ω) :=
  ConcreteCategory.congr_hom (((chartComplex Y deRham).X q).map_comp f g) ω

/-- Paper: Theorem 7.3.1, p. 16. Evaluating the pullback of forms on
a simple tensor uses precisely the restriction map in the de Rham row. -/
theorem chartFormsEquiv_tmul (f : U ⟶ V) (q : ℕ)
    (b : (CR).obj V) (ω : Forms ((CR).obj U) q) :
    letI := ((CR).map f).hom.toAlgebra
    etaleFormsEquiv (chartRings_map_etale Y f) q (b ⊗ₜ[(CR).obj U] ω) =
      b • chartFormsMap Y f q ω := by
  exact etaleFormsEquiv_tmul_of_spec (q := q) (chartRings_map_etale Y f)
    (chartFormsMap Y f q) (deRhamMap_smul_ιMulti_D ((chartRings Y).map f) q) b ω

/-- The chart maps in each degree are semilinear over the chart rings. -/
theorem chartFormsMap_smul (f : U ⟶ V) (q : ℕ)
    (a : (CR).obj U) (ω : Forms ((CR).obj U) q) :
    chartFormsMap Y f q (a • ω) = ((CR).map f).hom a • chartFormsMap Y f q ω := by
  let := ((CR).map f).hom.toAlgebra
  let φ := formsMapLinear (q := q) ((CR).map f).hom (chartFormsMap Y f q)
    (deRhamMap_smul_ιMulti_D ((chartRings Y).map f) q)
  exact (map_smul φ a ω).trans (algebraMap_smul ((CR).obj V) a (φ ω)).symm

/-- The ring map in a triangle over a fixed chart is linear over its coordinate ring. -/
@[expose] def chartRingOverMap (f : U ⟶ V) (g : V ⟶ W) (k : U ⟶ W) (h : f ≫ g = k) :
    letI := ((CR).map f).hom.toAlgebra
    letI := ((CR).map k).hom.toAlgebra
    (CR).obj V →ₐ[(CR).obj U] (CR).obj W :=
  letI := ((CR).map f).hom.toAlgebra
  letI := ((CR).map k).hom.toAlgebra
  { ((CR).map g).hom with
    commutes' := fun a => by
      subst k
      rfl }

/-- Paper: Theorem 7.3.1, p. 16. Over a fixed affine chart, restriction of forms
corresponds to tensoring the map of coordinate rings with the identity on forms. -/
theorem chartFormsEquiv_naturality (f : U ⟶ V) (g : V ⟶ W) (k : U ⟶ W) (h : f ≫ g = k)
    (q : ℕ) :
    letI := ((CR).map f).hom.toAlgebra
    letI := ((CR).map k).hom.toAlgebra
    ∀ x : (CR).obj V ⊗[(CR).obj U] Forms ((CR).obj U) q,
      chartFormsMap Y g q (etaleFormsEquiv (chartRings_map_etale Y f) q x) =
        etaleFormsEquiv (chartRings_map_etale Y k) q
          (((chartRingOverMap Y f g k h).toLinearMap.rTensor _) x) := by
  let := ((CR).map f).hom.toAlgebra
  let := ((CR).map k).hom.toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b ω =>
    rw [LinearMap.rTensor_tmul, chartFormsEquiv_tmul, chartFormsEquiv_tmul, chartFormsMap_smul]
    subst k
    rw [chartFormsMap_comp]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end ChartPullback

section OverChart

variable (Y : smoothSchemes.FullSubcategory) (U : Y.obj.AffineEtale)
local notation "CR" => chartRings Y ⋙ smoothRings.ι

/-- On the slice over an affine chart, tensor a fixed module with the
coordinate rings of all charts over it. -/
@[expose] def chartTensor (M : Type) [AddCommGroup M] [Module ((CR).obj (op U)) M] :
    (Over U)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj V :=
    letI := ((CR).map V.unop.hom.op).hom.toAlgebra
    ModuleCat.of ℤ ((CR).obj (op V.unop.left) ⊗[(CR).obj (op U)] M)
  map {V W} g :=
    letI := ((CR).map V.unop.hom.op).hom.toAlgebra
    letI := ((CR).map W.unop.hom.op).hom.toAlgebra
    let φ := chartRingOverMap Y V.unop.hom.op g.unop.left.op W.unop.hom.op
      (congrArg Quiver.Hom.op (Over.w g.unop))
    ModuleCat.ofHom ((φ.toLinearMap.rTensor M).restrictScalars ℤ)
  map_id V := by
    let := ((CR).map V.unop.hom.op).hom.toAlgebra
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.rTensor_id_apply M ((CR).obj (op V.unop.left)) x
  map_comp {V W Z} g h := by
    let := ((CR).map V.unop.hom.op).hom.toAlgebra
    let := ((CR).map W.unop.hom.op).hom.toAlgebra
    let := ((CR).map Z.unop.hom.op).hom.toAlgebra
    let φ := chartRingOverMap Y V.unop.hom.op g.unop.left.op W.unop.hom.op
      (congrArg Quiver.Hom.op (Over.w g.unop))
    let ψ := chartRingOverMap Y W.unop.hom.op h.unop.left.op Z.unop.hom.op
      (congrArg Quiver.Hom.op (Over.w h.unop))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.rTensor_comp_apply M ψ.toLinearMap φ.toLinearMap x

/-- Paper: Theorem 7.3.1, p. 16. On the slice over an affine chart the
ordinary row is naturally the tensor presheaf of forms on the fixed chart. -/
def chartFormsTensorIso (q : ℕ) :
    chartTensor Y U (Forms ((CR).obj (op U)) q) ≅
      (Over.forget U).op ⋙ (chartComplex Y deRham).X q :=
  NatIso.ofComponents (fun V =>
    letI := ((CR).map V.unop.hom.op).hom.toAlgebra
    ((etaleFormsEquiv (chartRings_map_etale Y V.unop.hom.op) q).restrictScalars ℤ).toModuleIso)
    (fun {V W} g => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (chartFormsEquiv_naturality Y V.unop.hom.op g.unop.left.op W.unop.hom.op
        (congrArg Quiver.Hom.op (Over.w g.unop)) q x).symm)

/-- On elementary tensors the slice comparison multiplies ordinary
restriction by the coefficient on the source chart. -/
theorem chartFormsTensorIso_hom_tmul (q : ℕ) (V : (Over U)ᵒᵖ)
    (b : (CR).obj (op V.unop.left)) (ω : Forms ((CR).obj (op U)) q) :
    letI := ((CR).map V.unop.hom.op).hom.toAlgebra
    ((chartFormsTensorIso Y U q).hom.app V).hom (b ⊗ₜ[(CR).obj (op U)] ω) =
      b • chartFormsMap Y V.unop.hom.op q ω :=
  chartFormsEquiv_tmul Y V.unop.hom.op q b ω

end OverChart

section ScalarDescent

private theorem smallEtale_forget_continuous (S : Scheme.{0}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale) S le_rfl
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Full :=
    inferInstanceAs (Scheme.Etale.forget S).Full
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Faithful :=
    inferInstanceAs (Scheme.Etale.forget S).Faithful
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget @Etale ⊤ S) (S.overGrothendieckTopology @Etale)

private def affineLinePoints (A : CommRingCat.{0}) :
    (Spec A ⟶ Spec (CommRingCat.of (Polynomial ℤ))) ≃ A :=
  Spec.homEquiv.trans
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun a => CommRingCat.ofHom (Polynomial.aeval a).toRingHom
      left_inv := fun _ => CommRingCat.hom_ext
        (Polynomial.ringHom_ext' (Subsingleton.elim ..) (Polynomial.aeval_X _))
      right_inv := fun a => Polynomial.aeval_X a }

private theorem affineLinePoints_natural {A B : CommRingCat.{0}} (f : A ⟶ B)
    (g : Spec A ⟶ Spec (CommRingCat.of (Polynomial ℤ))) :
    affineLinePoints B (Spec.map f ≫ g) = f (affineLinePoints A g) := by
  change (Spec.preimage (Spec.map f ≫ g)).hom Polynomial.X =
    f.hom ((Spec.preimage g).hom Polynomial.X)
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

variable (Y : smoothSchemes.FullSubcategory)

local notation "CR" => chartRings Y ⋙ smoothRings.ι

/-- Regular functions on the affine étale charts form a sheaf. They are represented
on schemes by the affine line and the étale topology is coarser than the fppf topology. -/
theorem chartRings_isSheaf :
    Presieve.IsSheaf (Scheme.AffineEtale.topology Y.obj) (CR ⋙ forget CommRingCat) := by
  have h : Scheme.etaleTopology.{0} ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    exact Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{0}.Subcanonical := .of_le h
  have := smallEtale_forget_continuous Y.obj
  let L := Spec (CommRingCat.of (Polynomial ℤ))
  have hL : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj L) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h₁ := (Over.forget Y.obj).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over Y.obj) hL
  have h₂ := (Scheme.Etale.forget Y.obj).op_comp_isSheaf_of_isSheaf_type
    Y.obj.smallEtaleTopology h₁
  have h₃ := (Scheme.AffineEtale.Spec Y.obj).op_comp_isSheaf_of_isSheaf_type
    (Scheme.AffineEtale.topology Y.obj) h₂
  refine Presieve.isSheaf_iso _ ?_ h₃
  refine NatIso.ofComponents (fun U => (affineLinePoints U.unop.left.unop).toIso) ?_
  intro U V f
  ext g
  exact affineLinePoints_natural f.unop.left.unop g

end ScalarDescent

section ModuleSheaf

/-- Glue maps from a fixed module pointwise. The size of the site can exceed
the universe of the sections, so we do this directly on each covering sieve. -/
private theorem moduleSheaf_of_elements {C : Type 1} [Category.{0} C]
    {R : Type} [CommRing R] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ ModuleCat.{0} R)
    (h : Presieve.IsSheaf J (P ⋙ forget (ModuleCat R))) :
    Presheaf.IsSheaf J P := by
  intro E X S hS s hs
  have H := h S hS
  let x (e : E) : Presieve.FamilyOfElements (P ⋙ forget (ModuleCat R)) S.arrows :=
    fun _ f hf => ModuleCat.Hom.hom (s f hf) e
  have hx (e : E) : (x e).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).2
    intro U V f g hf
    exact ConcreteCategory.congr_hom (hs.to_sieveCompatible f g hf) e
  let a (e : E) : P.obj (op X) := H.amalgamate (x e) (hx e)
  have ha {U : C} (f : U ⟶ X) (hf : S f) (e : E) :
      (P.map f.op).hom (a e) = (s f hf : E ⟶ P.obj _).hom e :=
    H.valid_glue (hx e) f hf
  let l : E →ₗ[R] P.obj (op X) :=
    { toFun := a
      map_add' := by
        intro y z
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (y + z)) = (P.map f.op).hom (a y + a z)
        simp only [map_add, ha f hf]
      map_smul' := by
        intro n y
        apply H.isSeparatedFor.ext
        intro U f hf
        change (P.map f.op).hom (a (n • y)) = (P.map f.op).hom ((RingHom.id R) n • a y)
        simp only [RingHom.id_apply, map_smul, ha f hf] }
  refine ⟨ModuleCat.ofHom l, ?_, ?_⟩
  · intro U f hf
    exact ModuleCat.hom_ext (LinearMap.ext (ha f hf))
  · intro b hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro e
    apply H.isSeparatedFor.ext
    intro U f hf
    exact (ConcreteCategory.congr_hom (hb f hf) e).trans (ha f hf e).symm

end ModuleSheaf

section Cartesian

open Masullo.ADIV

private theorem forms_finite_projective (A : Type) [CommRing A] [Algebra.Smooth ℤ A] (q : ℕ) :
    Module.Finite A (Forms A q) ∧ Module.Projective A (Forms A q) := by
  have : Module.Projective A Ω[A⁄ℤ] := Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective A Ω[A⁄ℤ]
  refine ⟨inferInstance, Module.Projective.of_split (exteriorPower.map q i)
    (exteriorPower.map q p) ?_⟩
  rw [← exteriorPower.map_comp, hi, exteriorPower.map_id]

variable (Y : smoothSchemes.FullSubcategory)

local notation "CR" => chartRings Y ⋙ smoothRings.ι

private def formsModules (q : ℕ) : PresheafOfModulesOfCommRing.{0} (CR) :=
  let P := (chartComplex Y deRham).X q ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat
  let R := CR ⋙ forget₂ CommRingCat RingCat
  letI (U : Y.obj.AffineEtaleᵒᵖ) : Module (R.obj U) (P.obj U) :=
    inferInstanceAs (Module ((CR).obj U) (Forms ((CR).obj U) q))
  PresheafOfModules.ofPresheaf (R := R) P (fun _ _ f => chartFormsMap_smul Y f q)

private theorem formsModules_cartesian (q : ℕ) {U V : Y.obj.AffineEtaleᵒᵖ} (f : U ⟶ V) :
    IsIso (chartPullback (CR) (formsModules Y q) f) := by
  let := ((CR).map f).hom.toAlgebra
  let e : (ModuleCat.extendScalars ((CR).map f).hom).obj ((formsModules Y q).obj U) ≅
      (formsModules Y q).obj V :=
    (etaleFormsEquiv (chartRings_map_etale Y f) q).toModuleIso
  have he : chartPullback (CR) (formsModules Y q) f = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h := chartPullback_one_tmul (CR) (formsModules Y q) f x
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
    exact h.trans ((chartFormsEquiv_tmul Y f q 1 x).trans (one_smul _ _)).symm
  rw [he]
  infer_instance

private theorem formsModules_finiteCartesian (q : ℕ) : FiniteCartesian (CR) (formsModules Y q) := by
  refine ⟨fun U => ?_, fun f => formsModules_cartesian Y q f⟩
  have : Algebra.Smooth ℤ ((CR).obj U) := smooth_chart Y U.unop
  exact forms_finite_projective ((CR).obj U) q

end Cartesian

variable (Y : smoothSchemes.FullSubcategory) (q : ℕ)

/-- Paper: Theorem 7.3.1, p. 16. Each ordinary de Rham row satisfies the
sheaf condition on the affine étale basis. -/
theorem chartForms_isSheaf :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology Y.obj) ((chartComplex Y deRham).X q) := by
  apply moduleSheaf_of_elements
  intro U S hS
  exact Masullo.ADIV.projective_sheafFor (formsModules Y q) (formsModules_finiteCartesian Y q)
    S (chartRings_isSheaf Y S hS)

/-- Paper: Theorem 7.3.1, p. 16. The sheaf of ordinary integral `q`-forms
on the small étale site, extended from the affine basis. -/
def etaleFormsSheaf : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} ℤ) :=
  (Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} ℤ)).functor.obj
    ⟨_, chartForms_isSheaf Y q⟩

/-- Paper: Theorem 7.3.1, p. 16. On all affine charts, naturally in chart
morphisms, the sheaf recovers the given de Rham row. -/
def etaleFormsSheafIso :
    (restrictCharts Y ℤ).obj (etaleFormsSheaf Y q) ≅ (chartComplex Y deRham).X q :=
  (sheafToPresheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} ℤ)).mapIso
    ((Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} ℤ)).unitIso.symm.app
      ⟨_, chartForms_isSheaf Y q⟩)

/-- Paper: Theorem 7.3.1, p. 16. The ordinary row admits a sheaf on the
small étale site with its specified restriction to affine charts. -/
theorem exists_etaleFormsSheaf :
    ∃ F : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} ℤ),
      Nonempty ((restrictCharts Y ℤ).obj F ≅ (chartComplex Y deRham).X q) :=
  ⟨etaleFormsSheaf Y q, ⟨etaleFormsSheafIso Y q⟩⟩

end Masullo.ADII.Descent
