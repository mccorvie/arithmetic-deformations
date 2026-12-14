module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains
import Masullo.ArithmeticDeformations.II.Sec7d_ConstWeight_Imports

/-!
# Weighted totalization of a constant diagram

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–854).
For the usual resolution of the constant diagram, we verify the comparison
on constant inputs, allowing unbounded complexes. Since `⦋0⦌` is terminal in Δ,
evaluation there computes the colimit of a weight. Thus maps to a constant
input form the ordinary Hom complex from the evaluated weight.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CochainComplex CochainComplex.HomComplex HomologicalComplex
open scoped Simplicial

variable {R : Type} [CommRing R]

local notation "ev₀" => Functor.obj (evaluation SimplexCategory (ModuleCat R)) ⦋0⦌
local notation "Δc" => Functor.const SimplexCategory
local notation "𝕌" => Functor.obj (CochainComplex.singleFunctor _ 0) (simplexUnit R)

section Terminal

variable (F : SimplexCategory ⥤ ModuleCat.{0} R) (M : ModuleCat.{0} R)

/-- A map to a constant diagram is determined by the component at the terminal simplex. -/
private def atTerminalEquiv :
    (F ⟶ (Δc).obj M) ≃ₗ[R] (F.obj ⦋0⦌ ⟶ M) where
  toFun f := f.app ⦋0⦌
  invFun f :=
    { app a := F.map (SimplexCategory.isTerminalZero.from a) ≫ f
      naturality a b g := by
        rw [← Category.assoc, ← F.map_comp, SimplexCategory.isTerminalZero.hom_ext
          (g ≫ _) (SimplexCategory.isTerminalZero.from a), Functor.const_obj_map]
        exact (Category.comp_id _).symm }
  left_inv f := by
    refine NatTrans.ext (funext fun a => ?_)
    exact (f.naturality (SimplexCategory.isTerminalZero.from a)).trans (Category.comp_id _)
  right_inv f := by
    change F.map (SimplexCategory.isTerminalZero.from ⦋0⦌) ≫ f = f
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌)
      (𝟙 _), F.map_id, Category.id_comp]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)
variable (X : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Extend a map into a complex to a map into the constant diagram. -/
private def liftToConst (f : ((ev₀).mapHomologicalComplex _).obj K ⟶ X) :
    K ⟶ (transpose R).obj ((Δc).obj X) where
  f n := (atTerminalEquiv (K.X n) (X.X n)).symm (f.f n)
  comm' i j _ := by
    apply (atTerminalEquiv (K.X i) (X.X j)).injective
    change (atTerminalEquiv _ _ ((atTerminalEquiv _ _).symm (f.f i))) ≫ X.d i j =
      ((K.d i j).app ⦋0⦌) ≫ (atTerminalEquiv _ _ ((atTerminalEquiv _ _).symm (f.f j)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact f.comm i j

/-- A map to an acyclic complex lifts to a map to the acyclic constant diagram.
Evaluate a null homotopy of this lift at the terminal simplex. -/
private theorem isKProjective_eval [K.IsKProjective] :
    IsKProjective (((ev₀).mapHomologicalComplex _).obj K) where
  nonempty_homotopy_zero {L} f hL := by
    have h : ((transpose R).obj ((Δc).obj L)).Acyclic :=
      fun i => CategoryTheory.ShortComplex.Exact.map (hL i) (Functor.const SimplexCategory)
    have e : ((ev₀).mapHomologicalComplex _).map (liftToConst K L f) = f := by
      exact HomologicalComplex.Hom.ext (funext fun i =>
        (atTerminalEquiv (K.X i) (L.X i)).apply_symm_apply (f.f i))
    have ht := (ev₀).mapHomotopy (IsKProjective.homotopyZero (liftToConst K L f) h)
    exact ⟨(Homotopy.ofEq e.symm).trans ht⟩

variable (R) in
private theorem isKProjective_eval_unit :
    IsKProjective (((ev₀).mapHomologicalComplex _).obj 𝕌) := by
  apply (isKProjective_iff_of_iso ((singleMapHomologicalComplex (ev₀) (.up ℤ) 0).app
    (simplexUnit R))).mpr
  change IsKProjective ((single _ (.up ℤ) 0).obj (ModuleCat.of R R))
  exact isKProjective_of_projective _ 0

end Terminal

section EvalTotal

variable (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)
variable (X : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Evaluation at the terminal simplex, in every bidegree of the Hom complex. -/
private def evalTotalConst :
    (total K).obj ((Δc).obj X) ⟶
      linearHomComplex R (((ev₀).mapHomologicalComplex _).obj K) X where
  f n := ModuleCat.ofHom {
    toFun z := Cochain.map z (ev₀)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => (δ_map i j z (ev₀)).symm

private theorem evalTotalConst_isIso : IsIso (evalTotalConst K X) := by
  have (n : ℤ) : IsIso ((evalTotalConst K X).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro z w h
      refine Cochain.ext z w fun p q hpq => (atTerminalEquiv (K.X p) (X.X q)).injective ?_
      exact congrArg (fun f => Cochain.v f p q hpq) h
    · intro z
      refine ⟨Cochain.mk fun p q hpq => (atTerminalEquiv (K.X p) (X.X q)).symm
        (Cochain.v z p q hpq), ?_⟩
      exact Cochain.ext _ _ fun p q hpq =>
        (atTerminalEquiv (K.X p) (X.X q)).apply_symm_apply (Cochain.v z p q hpq)
  exact HomologicalComplex.Hom.isIso_of_components _

variable {K} {K' : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}

private theorem evalTotalConst_precomp (u : K' ⟶ K) :
    (precomp u).app ((Δc).obj X) ≫ evalTotalConst K' X =
      evalTotalConst K X ≫ homPrecomp R (((ev₀).mapHomologicalComplex _).map u) X := by
  refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  refine Cochain.ext _ _ fun p q hpq => ?_
  exact (precomp_app_f_v_app ((Δc).obj X) u n z p q hpq ⦋0⦌).trans
    (homPrecomp_f_v (R := R) (((ev₀).mapHomologicalComplex _).map u) X n
      (Cochain.map z (ev₀)) p q hpq).symm

/-- On constant diagrams it suffices that the map of weights be a homotopy
equivalence after evaluation at the terminal simplex. -/
private theorem quasiIso_precomp_const_of_eval (u : K' ⟶ K)
    (hu : homotopyEquivalences _ _ (((ev₀).mapHomologicalComplex _).map u)) :
    QuasiIso ((precomp u).app ((Δc).obj X)) := by
  have := evalTotalConst_isIso K X
  have := evalTotalConst_isIso K' X
  rw [← quasiIso_iff_comp_right _ (evalTotalConst K' X), evalTotalConst_precomp,
    quasiIso_iff_comp_left]
  obtain ⟨e, he⟩ := hu
  rw [← he]
  exact quasiIso_homPrecomp R e X

private theorem quasiIso_precomp_const_augmentation [K.IsKProjective]
    (ε : K ⟶ 𝕌) (hε : QuasiIso ε) :
    QuasiIso ((precomp ε).app ((Δc).obj X)) := by
  have := isKProjective_eval K
  have := isKProjective_eval_unit R
  apply quasiIso_precomp_const_of_eval
  exact (IsKProjective.quasiIso_iff _).mp ((quasiIso_iff_evaluation ε).mp hε ⦋0⦌)

end EvalTotal

section Unit

variable (X : CochainComplex (ModuleCat.{0} R) ℤ)

/-- An element specifies a map from the constant unit by scalar multiplication. -/
private def unitDesc (n : ℤ) :
    X.X n ≃ₗ[R] (simplexUnit R ⟶ ((transpose R).obj ((Δc).obj X)).X n) :=
  ((LinearMap.ringLmapEquivSelf R R (X.X n)).symm.trans
    (ModuleCat.homLinearEquiv (M := ModuleCat.of R R) (N := X.X n)).symm).trans
    (atTerminalEquiv (simplexUnit R) (X.X n)).symm

private theorem unitDesc_apply (n : ℤ) (x : X.X n) (a : SimplexCategory) (r : R) :
    (unitDesc X n x).app a r = r • x := rfl

/-- The constant diagram comparison for the unit concentrated in degree zero. -/
private def unitApp : X ⟶ (total 𝕌).obj ((Δc).obj X) where
  f n := ModuleCat.ofHom ((unitDesc X n).trans
    (Cochain.fromSingleLinearEquiv (R := R) (zero_add n)).symm).toLinearMap
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change δ i j (Cochain.fromSingleMk (unitDesc X i x) (zero_add i)) =
      Cochain.fromSingleMk (unitDesc X j (X.d i j x)) (zero_add j)
    rw [Cochain.δ_fromSingleMk _ _ j j (zero_add j)]
    congr 1
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_))
    exact map_smul (X.d i j).hom r x

private theorem unitApp_isIso : IsIso (unitApp X) := by
  have (n : ℤ) : IsIso ((unitApp X).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ((unitDesc X n).trans
      (Cochain.fromSingleLinearEquiv (R := R) (zero_add n)).symm).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem unitApp_v_zero (n : ℤ) (x : X.X n) :
    Cochain.v ((unitApp X).f n x) 0 n (zero_add n) = unitDesc X n x :=
  Cochain.fromSingleMk_v (unitDesc X n x) (zero_add n)

private theorem unitApp_naturality {Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
    f ≫ unitApp Y = unitApp X ≫ (total 𝕌).map ((Δc).map f) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply (Cochain.fromSingleEquiv (zero_add n)).injective
  rw [Cochain.fromSingleEquiv_apply, Cochain.fromSingleEquiv_apply]
  apply congrArg ((singleObjXSelf (.up ℤ) 0 (simplexUnit R)).inv ≫ ·)
  rw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    total_map_f_v, unitApp_v_zero, unitApp_v_zero]
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_))
  exact (map_smul (f.f n).hom r x).symm

end Unit

section Comparison

variable {K K' : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}

/-- Paper: Theorem 7.2.1, p. 14. The natural comparison from a complex to
the weighted total of its constant diagram, induced by the augmentation. -/
def constComparison (ε : K ⟶ (CochainComplex.singleFunctor _ 0).obj (simplexUnit R)) :
    𝟭 (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ Functor.const SimplexCategory ⋙ total K where
  app X := unitApp X ≫ (precomp ε).app ((Δc).obj X)
  naturality X Y f := by
    erw [Functor.id_map, Functor.comp_map, ← Category.assoc, unitApp_naturality X f,
      Category.assoc, (precomp ε).naturality, Category.assoc]

variable (ε : K ⟶ (CochainComplex.singleFunctor _ 0).obj (simplexUnit R))
variable (X : CochainComplex (ModuleCat.{0} R) ℤ)

/-- The comparison is contravariantly functorial in augmented weights. -/
theorem constComparison_precomp (u : K' ⟶ K) :
    (constComparison (u ≫ ε)).app X =
      (constComparison ε).app X ≫ (precomp u).app ((Δc).obj X) := by
  change unitApp X ≫ (precomp (u ≫ ε)).app _ = (unitApp X ≫ (precomp ε).app _) ≫ _
  rw [precomp_comp, NatTrans.comp_app, Category.assoc]

/-- Compatibility with precomposition as an equality of natural transformations. -/
theorem constComparison_comp (u : K' ⟶ K) :
    constComparison (u ≫ ε) =
      constComparison ε ≫ Functor.whiskerLeft (Functor.const SimplexCategory) (precomp u) :=
  NatTrans.ext (funext fun X => constComparison_precomp ε X u)

/-- In weight degree zero each element is multiplied by the augmented scalar. -/
theorem constComparison_app_f_zero (n : ℤ) (x : X.X n) (a : SimplexCategory)
    (v : (K.X 0).obj a) :
    (Cochain.v (((constComparison ε).app X).f n x) 0 n (zero_add n)).app a v =
      (let r : R := (ε.f 0).app a v; r • x) := by
  change (Cochain.v (((precomp ε).app ((Δc).obj X)).f n ((unitApp X).f n x))
    0 n (zero_add n)).app a v = _
  rw [precomp_app_f_v_app, unitApp_v_zero, ModuleCat.comp_apply]
  exact unitDesc_apply X n x a _

/-- All components in nonzero weight degrees vanish. -/
theorem constComparison_app_f_ne (n : ℤ) (x : X.X n) (p q : ℤ) (hpq : p + n = q)
    (hp : p ≠ 0) :
    Cochain.v (((constComparison ε).app X).f n x) p q hpq = 0 := by
  change Cochain.v (((precomp ε).app ((Δc).obj X)).f n ((unitApp X).f n x)) p q hpq = _
  rw [precomp_app_f_v, (isZero_single_obj_X (.up ℤ) 0 (simplexUnit R) p hp).eq_of_tgt
    (ε.f p) 0, Limits.zero_comp]

/-- A K-projective resolution of the unit computes the input on constant diagrams.
The target complex may be unbounded in both directions. -/
theorem quasiIso_constComparison_app [K.IsKProjective] (hε : QuasiIso ε) :
    QuasiIso ((constComparison ε).app X) := by
  have := unitApp_isIso X
  exact (quasiIso_iff_comp_left (unitApp X) _).mpr
    (quasiIso_precomp_const_augmentation X ε hε)

/-- Paper: Theorem 7.2.1, pp. 14–15. The standard simplex resolution gives
a quasi-isomorphism from any complex to the total of its constant diagram. -/
theorem quasiIso_constComparison_simplexChains :
    QuasiIso ((constComparison (simplexChainsAugmentation R)).app X) :=
  quasiIso_constComparison_app _ X (simplexChainsAugmentation_quasiIso R)

/-- Evaluation at any vertex recovers the original element. -/
theorem constComparison_simplexChains_gen (n : ℤ) (x : X.X n) {a : SimplexCategory}
    (f : ⦋0⦌ ⟶ a) :
    (Cochain.v (((constComparison (simplexChainsAugmentation R)).app X).f n x)
      0 n (zero_add n)).app a (simplexChainGen R f) = x := by
  rw [constComparison_app_f_zero, simplexChainsAugmentation_gen]
  exact one_smul R x

/-- Transport the constant comparison along any homotopy equivalence
of weights compatible with the augmentations. -/
theorem quasiIso_constComparison_of_homotopyEquiv (e : HomotopyEquiv K' K)
    (ε' : K' ⟶ (CochainComplex.singleFunctor _ 0).obj (simplexUnit R)) (he : e.hom ≫ ε = ε')
    (h : QuasiIso ((constComparison ε).app X)) :
    QuasiIso ((constComparison ε').app X) := by
  rw [← he, constComparison_precomp]
  exact (quasiIso_iff_comp_left _ _).mpr (quasiIso_precomp_app ((Δc).obj X) e)

end Comparison

end Masullo.ADII.Higher.Weighted
