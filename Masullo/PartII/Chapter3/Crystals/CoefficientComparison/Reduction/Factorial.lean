module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Diagram
import Masullo.PartII.Chapter1.Adams.DiagonalFibre_Imports
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Derived limits of factorial crystalline coefficients on opens

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
Adapt the two-precision resolution argument of Fibres to the single
positive factorial index on the crystalline side. Here surjectivity is
a consequence of the Taylor identification of this particular crystal.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
attribute [local instance] HasDerivedCategory.standard openLimits_additive
universe u
local notation "Prec" => ℕ+ᵒᵈ

section
variable {A : Type u} [CommRing A]
local notation "Fgt" => (forget₂ (ModuleCat A) AddCommGrpCat)

private theorem factorial_order :
    ∃ (d : ℕᵒᵖ ⥤ Prec) (m : Prec ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) := by
  let l (n : ℕᵒᵈ) : Prec := OrderDual.toDual (OrderDual.ofDual n).succPNat
  let r (p : Prec) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩⟩

private theorem factorial_injectives (A : Type u) [CommRing A] :
    EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (Prec ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Prec ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence (Prec)).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Prec ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

/-- No higher limits remain for a surjective factorial tower. -/
private theorem factorial_acyclic [IsAddTorsionFree A] (T : Prec ⥤ ModuleCat.{u} A)
    (hT : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) :
    letI := factorial_injectives A
    let L := lim (J := Prec) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    ∀ n : ℕ, 0 < n → IsZero ((L.rightDerived n).obj T) := by
  intro L n hn
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := factorial_injectives A
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨d, m, ⟨adj⟩⟩ := factorial_order
  have : d.Initial := Functor.initial_of_adjunction adj
  let W := (Functor.whiskeringLeft ℕᵒᵖ Prec (ModuleCat.{u} A)).obj d
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt
  let G := W ⋙ U
  let LA : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u} := lim
  have : U.PreservesInjectiveObjects := forgetTower_preservesInjectives
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (adj.whiskerLeft (ModuleCat.{u} A))
  have : G.PreservesInjectiveObjects := inferInstanceAs ((W ⋙ U).PreservesInjectiveObjects)
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ L := Functor.Initial.limIso d
  let α : G ⋙ LA ≅ L ⋙ Fgt :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso Fgt).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k Fgt
  have hML : ((G.obj T) ⋙ forget Ab.{u}).IsMittagLeffler :=
    Functor.isMittagLeffler_of_surjective _ (fun {_ _} g => hT (d.map g))
  have ha : IsZero ((LA.rightDerived n).obj (G.obj T)) :=
    Rlim.acyclic_lim_of_isMittagLeffler _ hML n hn
  let β := (Functor.rightDerivedIsoOfNatIso α n).app T
  let comp := (L.rightDerivedCompIso Fgt n).app T
  let pre := G.rightDerivedCompIsoOfPreservesInjectiveObjects LA T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (Fgt).map_injective
  exact (ha.of_iso (comp.symm ≪≫ β.symm ≪≫ pre)).eq_of_src _ _

end

section
variable (C : Type u) [SmallCategory C] (A : Type u) [CommRing A]

/-- Take a limit over factorial precision at each fixed index of C. -/
@[expose] def factorialLimit :
    (C × Prec ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj lim

/-- Taking the limit is right adjoint to ignoring the precision indices. -/
def factorialAdjunction :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.fst C Prec) ⊣
      factorialLimit C A := by
  let a := (constLimAdj (J := Prec) (C := ModuleCat.{u} A)).whiskerRight C
  let b : (Functor.uncurry : (C ⥤ Prec ⥤ ModuleCat.{u} A) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M =>
    NatIso.ofComponents (fun i => Iso.refl (M.obj i.1)) ?_) ?_)
  · intro i j g
    exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro M M' g
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Limits in the precision directions are additive. -/
theorem factorialLimit_additive : (factorialLimit C A).Additive :=
  (factorialAdjunction C A).right_adjoint_additive

/-- The precision limit preserves injectives in the category of diagrams. -/
theorem factorialLimit_injectives : (factorialLimit C A).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (factorialAdjunction C A)

private theorem eval_factorial_injectives (c : C) :
    ((evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := Prec ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

/-- A global injective diagram restricts to an injective tower at each
chart and simplex. This is evaluation in a category of tower-valued functors. -/
theorem factorialTower_injectives (c : C) :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (CategoryTheory.Prod.sectR c Prec)).PreservesInjectiveObjects := by
  have : (Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      Functor.currying.toAdjunction
  have := eval_factorial_injectives C A c
  exact inferInstanceAs (((Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    (evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects)


attribute [local instance] factorialLimit_additive factorialTower_injectives

private theorem factorial_quasiIso [IsAddTorsionFree A] (W : C × Prec ⥤ ModuleCat.{u} A)
    (h : ∀ (i : C) {n m : Prec} (g : n ⟶ m),
      Function.Surjective (((Functor.curry.obj W).obj i).map g))
    (J : InjectiveResolution W) :
    QuasiIso (((factorialLimit C A).mapHomologicalComplex (.up ℕ)).map J.ι) := by
  rw [quasiIso_iff_evaluation]
  intro i
  let E := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.sectR i Prec)
  let L := lim (J := Prec) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := factorial_injectives _
  refine quasiIso_after_exact E L J (Stacks.RightDerivedComp.quasiIso_mapι _ _ ?_)
  exact factorial_acyclic ((Functor.curry.obj W).obj i) (fun {_ _} g => h i g)

end

section
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
  factorialLimit_additive factorialLimit_injectives factorialTower_injectives
variable {B : CrystalSpace.{u}} {D : AdicCharts B}
  {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (Y : TaylorIdentification D M conn T)
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "W" => factorialDiagram Y.charts Y.crystal

/-- Factorial restriction is surjective because both evaluations from
the common completed module are surjective and commute with restriction. -/
theorem factorial_surjective (i : Pairs) {n m : Prec} (g : n ⟶ m) :
    Function.Surjective (((Functor.curry.obj W).obj i).map g) := by
  intro y
  obtain ⟨x, rfl⟩ := Y.eval_surjective (i, m) y
  exact ⟨Y.eval (i, n) x, (Y.eval_natural (i := (i, n)) (j := (i, m)) (𝟙 i, g) x).trans
    (congrArg (Y.eval (i, m)) (T.map_id_apply (op (op i)) x))⟩


/-- The factorial limit of a resolution resolves the crystalline chart
diagram, simultaneously for all charts and all simplices. -/
theorem factorialLimit_quasiIso (J : InjectiveResolution (factorialDiagram Y.charts Y.crystal)) :
    QuasiIso (((factorialLimit Pairs (A₀)).mapHomologicalComplex (.up ℕ)).map J.ι) := by
  have : IsAddTorsionFree (A₀) := B.normalization.torsionFree
  exact factorial_quasiIso Pairs (A₀) W (fun i {_ _} g => factorial_surjective Y i g) J

/-- Resolve the completed crystalline diagram by taking factorial limits. -/
@[expose] def crystallineResolution (J : InjectiveResolution W) : InjectiveResolution (crystallineLimit Y.charts Y.crystal) where
  cocomplex := ((factorialLimit Pairs (A₀)).mapHomologicalComplex _).obj J.cocomplex
  injective n := (factorialLimit Pairs (A₀)).injective_obj_of_injective (J.injective n)
  ι := Stacks.RightDerivedComp.mapι (factorialLimit Pairs (A₀)) J
  quasiIso := (quasiIso_mapι_iff (factorialLimit Pairs (A₀)) J).mpr (factorialLimit_quasiIso Y J)

end

section
attribute [local instance] factorialLimit_additive
variable {A : Type u} [CommRing A] {C O : Type u} [SmallCategory C] [SmallCategory O]
  (π : C ⥤ O)
local notation "f" => CategoryTheory.Prod.fst C Prec

/-- Resolve before taking factorial limits or keep all levels in the
diagram over an open. These agree naturally even on complexes. -/
def factorialOpenIso :
    openCochains (openLimits (f ⋙ π) A) ≅
      (factorialLimit C A).mapHomologicalComplex (.up ℕ) ⋙ openCochains (openLimits π A) := by
  let L := factorialLimit C A
  let R := openLimits π A
  let e : openLimits (f ⋙ π) A ≅ L ⋙ R :=
    (ranIsoOpenLimits (f ⋙ π) A).symm ≪≫
      ((f ⋙ π).ranAdjunction _).rightAdjointUniq
        ((π.ranAdjunction _).comp (factorialAdjunction C A)) ≪≫
      Functor.isoWhiskerLeft L (ranIsoOpenLimits π A)
  exact Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor _)
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ))
      complexOfFunctorsToFunctorToComplex) ≪≫
    Functor.isoWhiskerRight (L.mapExtendNatIso ComplexShape.embeddingUpNat)
      (R.mapHomologicalComplex (.up ℤ) ⋙ complexOfFunctorsToFunctorToComplex)

end

section
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
variable {B : CrystalSpace.{u}} {D : AdicCharts B}
  {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (Y : TaylorIdentification D M conn T)
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The resolved crystalline chart
diagram computes the derived limit of all finite crystalline evaluations
over each open, compatibly with every restriction. -/
theorem crystalline_derived_limits
    (K : InjectiveResolution (crystallineLimit Y.charts Y.crystal))
    (J : InjectiveResolution (factorialDiagram Y.charts Y.crystal)) :
    Nonempty (limitCochains (chartProjection B.toBase) K ⋙ DerivedCategory.Q ≅
      limitCochains (CategoryTheory.Prod.fst Pairs Prec ⋙ chartProjection B.toBase) J ⋙
        DerivedCategory.Q) := by
  obtain ⟨e⟩ := limitCochains_compare (chartProjection B.toBase) K (crystallineResolution Y J)
  let r := (factorialOpenIso (A := B.ring ⧸ B.prism.I) (chartProjection B.toBase)).app J.cocomplex
  exact ⟨e ≪≫ Functor.isoWhiskerRight r.symm DerivedCategory.Q⟩

end
end Masullo.ADIV.CoefficientReduction
