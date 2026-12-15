module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.Cone
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Layers
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. A split principal quotient.

For a regular generator the cone over the coefficient ring computes derived
extension. The comparison with ordinary extension on a given complex is
tested by the canonical chain map out of this cone. This retains the maps
needed for descent even when the terms have torsion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.GlobalFibre

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat

variable {A R : Type} [CommRing A] [CommRing R] (t : A) (ι : R →+* A) (π : A →+* R)

/-- Multiplication by the parameter on modules viewed over the base. -/
@[expose] def action : ModuleCat.restrictScalars.{0,0,0} ι ⟶ ModuleCat.restrictScalars ι where
  app M := (ModuleCat.restrictScalars.{0,0,0} ι).map (t • 𝟙 M)
  naturality M N f := by
    rw [← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.comp_id]

/-- The extension unit as a map of modules over the base, using the section. -/
@[expose] def projection (hs : π.comp ι = RingHom.id R) :
    ModuleCat.restrictScalars.{0,0,0} ι ⟶ ModuleCat.extendScalars π where
  app M := (ModuleCat.restrictScalars ι).map ((ModuleCat.extendRestrictScalarsAdj π).unit.app M) ≫
    (ModuleCat.restrictScalarsComp ι π).inv.app _ ≫ (ModuleCat.restrictScalarsId' _ hs).hom.app _
  naturality M N f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ConcreteCategory.congr_hom
      ((ModuleCat.extendRestrictScalarsAdj π).unit.naturality f) x

private theorem onto (hs : π.comp ι = RingHom.id R) : Function.Surjective π :=
  fun r => ⟨ι r, DFunLike.congr_fun hs r⟩

private theorem projection_zero_iff (hs : π.comp ι = RingHom.id R)
    (hk : RingHom.ker π = Ideal.span {t}) (M : ModuleCat.{0} A) (x : M) :
    (projection ι π hs).app M x = 0 ↔ ∃ y : M, t • y = x := by
  obtain ⟨e, he⟩ := Projectivity.scalar_quotient π (onto ι π hs) M
  change (ModuleCat.extendRestrictScalarsAdj π).unit.app M x = 0 ↔ _
  rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
    Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

/-- The coefficient projection kills multiplication by the parameter. -/
theorem action_projection (hs : π.comp ι = RingHom.id R)
    (hk : RingHom.ker π = Ideal.span {t}) (M : ModuleCat.{0} A) :
    (action t ι).app M ≫ (projection ι π hs).app M = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (projection_zero_iff t ι π hs hk M (t • (x : M))).mpr ⟨x, rfl⟩)

/-- The short complex on a complex of coefficients. It is termwise short
exact if multiplication by the parameter is injective in every degree. -/
@[expose] def sequence (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    {α : Type*} {c : ComplexShape α} (P : HomologicalComplex (ModuleCat.{0} A) c) :
    ShortComplex (HomologicalComplex (ModuleCat.{0} R) c) :=
  ShortComplex.mk (((action t ι).mapHomologicalComplex c).app P)
    (((projection ι π hs).mapHomologicalComplex c).app P)
    (by ext n : 1; exact action_projection t ι π hs hk _)

private theorem exact_flat (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hp : ∀ n, Module.Flat A (P.X n)) : (sequence t ι π hs hk P).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  have := hp n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (projection_zero_iff t ι π hs hk (P.X n) x).mp hx
  · exact (ModuleCat.mono_iff_injective ((action t ι).app (P.X n))).mpr
      (Module.Flat.isSMulRegular_of_isRegular hr : IsSMulRegular (P.X n) t)
  · apply (ModuleCat.epi_iff_surjective ((projection ι π hs).app (P.X n))).mpr
    obtain ⟨e, he⟩ := Projectivity.scalar_quotient π (onto ι π hs) (P.X n)
    intro y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem comparison_iff (K P : CochainComplex (ModuleCat.{0} A) ℤ)
    (q : P ⟶ K) (hP : P.KFlat) (hq : QuasiIso q) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app K) ↔
      QuasiIso (((ModuleCat.extendScalars.{0,0,0} π).mapHomologicalComplex upZ).map q) := by
  let T := totalDerivedExtensionScalars.{0,0,0} π
  have := T.comparison_isIso_of_kFlat P hP
  have : IsIso ((Q ⋙ T.functor).map q) := T.functor.map_isIso _
  rw [← isIso_Q_map_iff_quasiIso]
  change IsIso (T.comparison.app K) ↔ IsIso ((extensionOfScalarsComplexGeneral.{0,0,0} π).map q)
  rw [← isIso_comp_left_iff ((Q ⋙ T.functor).map q), T.comparison.naturality, isIso_comp_left_iff]

/-- A complex computes its own derived reduction exactly when the canonical
map from the cone of multiplication to the termwise reduction is a
quasi-isomorphism. No termwise flatness or boundedness is assumed. -/
theorem comparison_iff_desc (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app K) ↔
      QuasiIso (mappingCone.descShortComplex (sequence t ι π hs hk K)) := by
  obtain ⟨P, q, hP, hp, hq, _⟩ := KFlat.exists_kFlat_resolution K
  have hd := mappingCone.quasiIso_descShortComplex (exact_flat t ι π hs hk hr P hp)
  let u := ((ModuleCat.restrictScalars.{0,0,0} ι).mapHomologicalComplex upZ).map q
  have : QuasiIso u := by unfold u; infer_instance
  let a : sequence t ι π hs hk P ⟶ sequence t ι π hs hk K :=
    { τ₁ := u
      τ₂ := u
      τ₃ := ((ModuleCat.extendScalars.{0,0,0} π).mapHomologicalComplex upZ).map q
      comm₁₂ := ((action t ι).mapHomologicalComplex upZ).naturality q
      comm₂₃ := ((projection ι π hs).mapHomologicalComplex upZ).naturality q }
  have : QuasiIso a.τ₁ := ‹QuasiIso u›
  have : QuasiIso a.τ₂ := ‹QuasiIso u›
  have := quasiIso_coneMap _ _ a.τ₁ a.τ₂ a.comm₁₂.symm
  rw [comparison_iff π K P q hP hq]
  change QuasiIso a.τ₃ ↔ _
  rw [← quasiIso_iff_comp_left (mappingCone.descShortComplex (sequence t ι π hs hk P)) a.τ₃,
    ← mappingCone.descShortComplex_naturality a, quasiIso_iff_comp_left]

/-- The canonical test on a nonnegative complex, using extension by zero
after constructing the short complex. -/
theorem desc_of_comparison (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t) (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app (K.extend extN))) :
    QuasiIso (mappingCone.descShortComplex
      ((sequence t ι π hs hk K).map ((extN).extendFunctor _))) := by
  let U := ModuleCat.restrictScalars.{0,0,0} ι
  let E := ModuleCat.extendScalars.{0,0,0} π
  let a : sequence t ι π hs hk (K.extend extN) ⟶
      (sequence t ι π hs hk K).map ((extN).extendFunctor _) :=
    { τ₁ := (mapHomologicalComplexExtendIso U K extN).inv
      τ₂ := (mapHomologicalComplexExtendIso U K extN).inv
      τ₃ := (mapHomologicalComplexExtendIso E K extN).inv
      comm₁₂ := (mapHomologicalComplexExtendIso_inv_naturality_functor U K (action t ι) extN).symm
      comm₂₃ := (mapHomologicalComplexExtendIso_inv_naturality_functor U K
        (projection ι π hs) extN).symm }
  have hu : QuasiIso (mapHomologicalComplexExtendIso U K extN).inv := inferInstance
  have he : QuasiIso (mapHomologicalComplexExtendIso E K extN).inv := inferInstance
  apply (desc_iff_of_quasiIso a hu hu he).mp
  exact (comparison_iff_desc t ι π hs hk hr _).mp hc

/-- Derived reduction of a nonnegative complex is the cone of the parameter,
over the target ring. In particular this applies directly to the complex
obtained by evaluating an injective resolution. -/
theorem tensor_cone (hs : π.comp ι = RingHom.id R) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t) (K : CochainComplex (ModuleCat.{0} A) ℕ) :
    Nonempty ((totalDerivedExtensionScalars.{0,0,0} π).functor.obj (Q.obj (K.extend extN)) ≅
      Q.obj (mappingCone (extendMap (((action t ι).mapHomologicalComplex upN).app K) extN))) := by
  let T := totalDerivedExtensionScalars.{0,0,0} π
  obtain ⟨P, q, hP, hp, hq, _⟩ := KFlat.exists_kFlat_resolution (K.extend extN)
  have := T.comparison_isIso_of_kFlat P hP
  have := mappingCone.quasiIso_descShortComplex (exact_flat t ι π hs hk hr P hp)
  let U := ModuleCat.restrictScalars.{0,0,0} ι
  let u := (U.mapHomologicalComplex upZ).map q
  have : QuasiIso u := by unfold u; infer_instance
  let w := (((action t ι).mapHomologicalComplex upZ).naturality q).symm
  let v := (mapHomologicalComplexExtendIso U K extN).inv
  let z := mapHomologicalComplexExtendIso_inv_naturality_functor U K (action t ι) extN
  let b := ((action t ι).mapHomologicalComplex upZ).app P
  let c := ((action t ι).mapHomologicalComplex upZ).app (K.extend extN)
  let d := extendMap (((action t ι).mapHomologicalComplex upN).app K) extN
  have := quasiIso_coneMap b c u u w
  have := quasiIso_coneMap c d v v z
  let e := asIso (Q.map (mappingCone.map b c u u w))
  let e' := asIso (Q.map (mappingCone.map c d v v z))
  exact ⟨T.functor.mapIso (asIso (Q.map q)).symm ≪≫ asIso (T.comparison.app P) ≪≫
    (asIso (Q.map (mappingCone.descShortComplex (sequence t ι π hs hk P)))).symm ≪≫
    e ≪≫ e'⟩

end Masullo.ADII.Scholze.GlobalFibre
