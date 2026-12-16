module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionTransfer
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! Complete II.3.8.4.1. Transfer a mod-p quasi-isomorphism on the
individual tests to total cochains. Factor through an injective
presheaf resolution to handle an integral, nondivisible source. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite HomologicalComplex
open ArcResolution Generic PrimeComparison.FiniteFixed
attribute [local instance] AffineCris.cochainSigns
universe u

section
variable {V : Type*} [Category* V] [Abelian V]

private theorem extend (X : V) (P : InjectiveResolution X) (K : CochainComplex V ℕ)
    [∀ n, Injective (K.X n)] (t : (CochainComplex.single₀ V).obj X ⟶ K) :
    ∃ g : P.cocomplex ⟶ K, P.ι ≫ g = t := by
  let g₀ := Injective.factorThru (t.f 0) (P.ι.f 0)
  have comm₀ : P.ι.f 0 ≫ g₀ = t.f 0 := Injective.comp_factorThru _ _
  have kill₀ : P.ι.f 0 ≫ (g₀ ≫ K.d 0 1) = 0 := by
    rw [← Category.assoc, comm₀, t.comm, single_obj_d, zero_comp]
  let g₁ := P.exact₀.descToInjective _ kill₀
  refine ⟨CochainComplex.mkHom P.cocomplex K g₀ g₁ (P.exact₀.comp_descToInjective _ kill₀)
    (fun n ⟨f, f', w⟩ ↦ ?_), from_single_hom_ext comm₀⟩
  have kill : P.cocomplex.d n (n+1) ≫ (f' ≫ K.d (n+1) (n+2)) = 0 := by
    rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨(P.exact_succ n).descToInjective _ kill, (P.exact_succ n).comp_descToInjective _ kill⟩

end

variable {C : Type (u+1)} [Category.{u} C]

private theorem enough (C : Type (u+1)) [Category.{u} C] :
    EnoughInjectives (Cᵒᵖ ⥤ AddCommGrpCat.{u+1}) := by
  apply (sheafBotEquivalence (C := C) AddCommGrpCat.{u+1}).enoughInjectives_iff.mp
  have : IsGrothendieckAbelian.{u+1} (Sheaf (⊥ : GrothendieckTopology C) AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} _ AddCommGrpCat.{u+1}
  exact IsGrothendieckAbelian.enoughInjectives

private theorem divisible (m : ℕ) (hm : m ≠ 0)
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ) [∀ n, Injective (K.X n)] (X : Cᵒᵖ) :
    TorsionTotal.Divisible m (K.asFunctor.obj X) := by
  intro n
  let e := sheafBotEquivalence (C := C) AddCommGrpCat.{u+1}
  have : Injective (e.inverse.obj (K.X n)) := (e.symm.map_injective_iff _).mpr inferInstance
  exact TorsionTotal.epi_sections.{_,_,u+1} ⊥ m hm (e.inverse.obj (K.X n)) X.unop

/-- Reduction also preserves an integral equivalence. -/
public theorem mod_quasi (m : ℕ) {K L : CochainComplex AddCommGrpCat.{u+1} ℕ} (f : K ⟶ L) (h : QuasiIso f) :
    QuasiIso ((modCoefficients m).map f) :=
  quasiIso_reduction m _ ((quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr h)

variable (S : SimplexCategory ⥤ Cᵒᵖ)

/-- The cosimplicial map obtained by evaluating a morphism of presheaf complexes. -/
@[expose] public def restrictMap {K L : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ} (f : K ⟶ L) :
    S ⋙ K.asFunctor ⟶ S ⋙ L.asFunctor :=
  Functor.whiskerLeft S (complexOfFunctorsToFunctorToComplex.map f)

/-- An integral recovery map into a termwise injective presheaf complex
is an equivalence modulo m on total cochains as soon as it is so
at each simplex. -/
public theorem transfer (m : ℕ) (hm : m ≠ 0) {M : Cᵒᵖ ⥤ AddCommGrpCat.{u+1}}
    {K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ} [∀ n, Injective (K.X n)]
    (t : (CochainComplex.single₀ _).obj M ⟶ K)
    (ht : ∀ a, QuasiIso ((modCoefficients m).map ((restrictMap S t).app a))) :
    QuasiIso ((modCoefficients m).map ((totalCochains _).map (restrictMap S t))) := by
  have := enough C
  let P := InjectiveResolution.of M
  obtain ⟨g, rfl⟩ := extend M P K t
  have eq : restrictMap S (P.ι ≫ g) = restrictMap S P.ι ≫ restrictMap S g := by
    exact NatTrans.ext rfl
  have hi (a : SimplexCategory) : QuasiIso ((restrictMap S P.ι).app a) :=
    (quasiIso_iff_evaluation P.ι).mp P.quasiIso (S.obj a)
  rw [eq, Functor.map_comp, Functor.map_comp]
  have := mod_quasi m _ (TorsionTotal.total_map _ hi)
  apply (quasiIso_iff_comp_left _ _).mpr
  apply TorsionTotal.total_reduction m _ (fun a ↦ divisible m hm P.cocomplex (S.obj a))
    (fun a ↦ divisible m hm K (S.obj a))
  intro a
  have h := ht a
  rw [eq, NatTrans.comp_app, Functor.map_comp] at h
  have := mod_quasi m _ (hi a)
  exact (quasiIso_iff_comp_left ((modCoefficients m).map ((restrictMap S P.ι).app a))
    ((modCoefficients m).map ((restrictMap S g).app a))).mp h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
