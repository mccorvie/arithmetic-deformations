module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Maps
public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Reduction
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFubini
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Arrow
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The precision limits as a diagram
on smooth tests, with the comparison to the completed PD diagrams. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "R₀" => A ⧸ G.I

open Substitution

private theorem pd_self (X : SmoothChart g) {i j : Δ} (θ : i ⟶ j) :
    pd (𝟙 X) θ = (DiagonalChart.pdMap_exists X.chart.refines_refl θ).exists.choose := by
  apply (DiagonalChart.pdMap_exists X.chart.refines_refl θ).unique _
    (DiagonalChart.pdMap_exists X.chart.refines_refl θ).exists.choose_spec
  refine ⟨pd_dp _ _, (pd_polynomial _ _).trans ?_⟩
  have e : (𝟙 X.test : X.test ⟶ X.test).appLE X.chart.U X.chart.U le_rfl =
      X.test.presheaf.map (homOfLE (le_refl X.chart.U)).op := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  apply congrArg P[X,j].algebraMap.toRingHom.comp
  apply congrArg (fun u : Fin (i.len+1) × X.chart.V → Fin (j.len+1) × X.chart.V =>
    (MvPolynomial.rename (R := R₀) u).toRingHom)
  funext v
  exact Prod.ext rfl (Subtype.ext (ConcreteCategory.congr_hom e _))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Substitution on compatible families of PD residues. -/
@[expose] public def pdLimit (a : X ⟶ Z) (θ : i ⟶ j) :
    X.chart.completedPD i.len →+* Z.chart.completedPD j.len :=
  pdMap (pd_dp a θ)

/-- Each component of the limit map is the finite-order substitution. -/
public theorem pdLimit_val (a : X ⟶ Z) (θ : i ⟶ j) (v : X.chart.completedPD i.len) (n : ℕ) :
    (pdLimit a θ v).val n = pdLevel a θ n (v.val n) := rfl

/-- Base scalars on the special fibre are preserved. -/
public theorem pdLimit_scalar (a : X ⟶ Z) (θ : i ⟶ j) (v : R₀) :
    pdLimit a θ (algebraMap (R₀) _ v) = algebraMap (R₀) _ v := by
  change pdMap (pd_dp a θ) (F[X,i].of (P[X,i].structureMap.toRingHom v)) =
    F[Z,j].of (P[Z,j].structureMap.toRingHom v)
  rw [pdMap_of]
  apply congrArg F[Z,j].of
  rw [← P[X,i].algebraMap_comp, ← P[Z,j].algebraMap_comp]
  refine (RingHom.congr_fun (pd_polynomial a θ) (MvPolynomial.C v)).trans ?_
  exact congrArg P[Z,j].algebraMap.toRingHom (MvPolynomial.rename_C _ v)

/-- The simultaneous substitution as an A-linear map. -/
@[expose] public def lin (a : X ⟶ Z) (θ : i ⟶ j) :
    (pdDiagram X.chart).obj i ⟶ (pdDiagram Z.chart).obj j :=
  (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).map
    (ModuleCat.ofHom (show X.chart.completedPD i.len →ₐ[R₀] Z.chart.completedPD j.len from
      { pdLimit a θ with commutes' := pdLimit_scalar a θ }).toLinearMap)

/-- Pure changes of simplex agree with the original single-chart PD diagram. -/
public theorem lin_self (X : SmoothChart g) {i j : Δ} (θ : i ⟶ j) :
    lin (𝟙 X) θ = (pdDiagram X.chart).map θ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change pdMap (pd_dp (𝟙 X) θ) v = pdMap
    (DiagonalChart.pdMap_exists X.chart.refines_refl θ).exists.choose_spec.1 v
  congr 2
  exact pd_self X θ

private theorem lin_comp (a : X ⟶ Z) (b : Z ⟶ W) (θ : i ⟶ j) (η : j ⟶ k) :
    lin a θ ≫ lin b η = lin (a ≫ b) (θ ≫ η) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change pdLimit b η (pdLimit a θ v) = pdLimit (a ≫ b) (θ ≫ η) v
  apply Subtype.ext
  funext n
  exact (RingHom.congr_fun (pdLevel_comp a b θ η n)
    ((show X.chart.completedPD i.len from v).val n)).symm

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The entire cosimplicial PD diagram
on smooth affine tests. The object at each test is the same one used
in the change of generators comparison. -/
@[expose] public def special (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A where
  obj X := pdDiagram X.chart
  map {X Z} a :=
    { app i := lin a (𝟙 i)
      naturality {i j} θ := by
        rw [← lin_self, ← lin_self, lin_comp, lin_comp, Category.comp_id, Category.id_comp,
          Category.id_comp, Category.comp_id] }
  map_id X := by
    ext1 i
    exact (lin_self X (𝟙 i)).trans ((pdDiagram X.chart).map_id i)
  map_comp a b := by
    ext1 i
    exact ((lin_comp a b (𝟙 i) (𝟙 i)).trans
      (congrArg (lin (a ≫ b)) (Category.comp_id _))).symm

section Families
variable (T : SmoothSite g N)

/-- The limit over both independent precision indices on the given site. -/
@[expose] public def levels : SmoothChart g ⥤ Δ ⥤ ModuleCat.{u} A :=
  Functor.curry.obj (finite T) ⋙ fibreLimit Δ (Prec) A

private def tower (X : SmoothChart g) (i : Δ) : Prec ⥤ ModuleCat.{u} A :=
  (Functor.curry.obj ((Functor.curry.obj (finite T)).obj X)).obj i

private theorem tower_map (X : SmoothChart g) (i : Δ) {p q : Prec} (d : p ⟶ q)
    (x : (tower T X i).obj p) :
    (coordinates T X i q).hom ((tower T X i).map d x) =
      Ideal.Quotient.factor (X.chart.precisionIdeal_le i.len N (leOfHom d).1 (leOfHom d).2)
        ((coordinates T X i p).hom x) := by
  have h := enlargement_map T X.smooth X.whole X.whole X.chart.refines_refl (𝟙 i) d x
  refine h.trans ?_
  let s : PrecisionIndex (X.point ≫ g) := ((X.chart, i), q)
  have e : CommRingCat.ofHom (DiagonalChart.coefficientMap N X.chart.refines_refl (𝟙 i)
      (le_refl q.1) (le_refl q.2)) = 𝟙 _ :=
    Spec.map_eq_id.mp (PrecisionIndex.schemeMap_id N s)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := X.chart.precisionIdeal i.len N p.1 p.2)
    ((coordinates T X i p).hom x)
  rw [← hz]
  exact ConcreteCategory.congr_hom e (Ideal.Quotient.mk _ z)

/-- The whole-section diagram has surjective transitions in the two precision variables. -/
public theorem precision_surjective (X : SmoothChart g) (i : Δ) {p q : Prec} (d : p ⟶ q) :
    Function.Surjective ((finite T).map (X := (X,i,p)) (Y := (X,i,q)) (𝟙 X, 𝟙 i, d)) := by
  intro y
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := X.chart.precisionIdeal i.len N q.1 q.2)
    ((coordinates T X i q).hom y)
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (coordinates T X i p).hom).surjective
    (Ideal.Quotient.mk (X.chart.precisionIdeal i.len N p.1 p.2) v)
  refine ⟨x, (ConcreteCategory.bijective_of_isIso (coordinates T X i q).hom).injective ?_⟩
  refine (tower_map T X i d x).trans ?_
  rw [hx]
  exact hv

private def coordinate (X : SmoothChart g) (i : Δ) (p : Prec) :
    ((levels T).obj X).obj i ⟶ ModuleCat.of A (X.chart.coefficient i.len N p.1 p.2) :=
  limit.π (tower T X i) p ≫ (coordinates T X i p).hom

private theorem exists_family (X : SmoothChart g) (i : Δ) (x : ((levels T).obj X).obj i) :
    ∃! v : X.chart.completedEnvelope i.len N, ∀ p : Prec,
      X.chart.precisionProjection N i.len p.1 p.2 v = coordinate T X i p x := by
  let b (m r : ℕ+) := coordinate T X i (m,r) x
  have hb {m m' r r' : ℕ+} (hm : m ≤ m') (hr : r ≤ r') :
      Ideal.Quotient.factor (X.chart.precisionIdeal_le i.len N hm hr) (b m' r') = b m r := by
    let d : (show Prec from (m',r')) ⟶ (show Prec from (m,r)) := homOfLE ⟨hm, hr⟩
    exact (tower_map T X i d (limit.π (tower T X i) _ x)).symm.trans
      (congrArg (coordinates T X i _).hom (ConcreteCategory.congr_hom (limit.w (tower T X i) d) x))
  obtain ⟨v, hv, hv'⟩ := X.chart.completion_families i.len N b hb
  exact ⟨v, fun p => hv p.1 p.2, fun y hy => hv' y (fun m r => hy (m,r))⟩

private theorem proj_smul (N : Normalization G) (X : SmoothChart g) (i : Δ) (p : Prec)
    (r : A) (v : X.chart.completedEnvelope i.len N) :
    X.chart.precisionProjection N i.len p.1 p.2 (r • v) =
      r • X.chart.precisionProjection N i.len p.1 p.2 v := by
  erw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

private def assemble (X : SmoothChart g) (i : Δ) :
    ((levels T).obj X).obj i ⟶ ModuleCat.of A (X.chart.completedEnvelope i.len N) :=
  ModuleCat.ofHom
    { toFun := fun x => (exists_family T X i x).exists.choose
      map_add' := fun x y => by
        symm
        apply (exists_family T X i (x+y)).unique _ (exists_family T X i (x+y)).exists.choose_spec
        intro p
        rw [map_add, (exists_family T X i x).exists.choose_spec,
          (exists_family T X i y).exists.choose_spec]
        exact (map_add (coordinate T X i p).hom _ _).symm
      map_smul' := fun r x => by
        symm
        apply (exists_family T X i (r • x)).unique _ (exists_family T X i (r • x)).exists.choose_spec
        intro p
        erw [proj_smul N X i p]
        exact (congrArg (r • ·) ((exists_family T X i x).exists.choose_spec p)).trans
          (map_smul (coordinate T X i p).hom r x).symm }

private theorem assemble_proj (X : SmoothChart g) (i : Δ) (p : Prec)
    (x : ((levels T).obj X).obj i) :
    X.chart.precisionProjection N i.len p.1 p.2 (assemble T X i x) = coordinate T X i p x :=
  (exists_family T X i x).exists.choose_spec p

private theorem project_compat (N : Normalization G) (X : SmoothChart g) (i : Δ)
    {p q : Prec} (d : p ⟶ q) (v : X.chart.completedEnvelope i.len N) :
    Ideal.Quotient.factor (X.chart.precisionIdeal_le i.len N (leOfHom d).1 (leOfHom d).2)
      (X.chart.precisionProjection N i.len p.1 p.2 v) =
      X.chart.precisionProjection N i.len q.1 q.2 v := by
  let m := max p.1.natPred p.2.natPred
  let n := max q.1.natPred q.2.natPred
  have h : n ≤ m := max_le_max (Nat.sub_le_sub_right (leOfHom d).1 1)
    (Nat.sub_le_sub_right (leOfHom d).2 1)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (v.val m)
  have hz : Ideal.Quotient.mk ((X.chart.precisionSystem i.len N).level n) y = v.val n :=
    (congrArg (Ideal.Quotient.factor ((X.chart.precisionSystem i.len N).anti h)) hy).trans
      ((X.chart.precisionSystem i.len N).compat v h)
  change Ideal.Quotient.factor (X.chart.precisionIdeal_le i.len N (leOfHom d).1 (leOfHom d).2)
    (X.chart.project i.len N p.1 p.2 v) = X.chart.project i.len N q.1 q.2 v
  dsimp only [DiagonalChart.project]
  erw [← hy, ← hz]
  rfl

private def resid (N : Normalization G) (X : SmoothChart g) (i : Δ) (p : Prec) :
    ModuleCat.of A (X.chart.completedEnvelope i.len N) ⟶
      ModuleCat.of A (X.chart.coefficient i.len N p.1 p.2) :=
  ModuleCat.ofHom
    { toFun := X.chart.precisionProjection N i.len p.1 p.2
      map_add' := map_add _
      map_smul' := proj_smul N X i p }

private def cone (X : SmoothChart g) (i : Δ) : Cone (tower T X i) where
  pt := ModuleCat.of A (X.chart.completedEnvelope i.len N)
  π :=
    { app := fun p => resid N X i p ≫ (coordinates T X i p).inv
      naturality := fun {p q} d => by
        erw [Functor.const_obj_map, Category.id_comp]
        apply (cancel_mono (coordinates T X i q).hom).mp
        erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        erw [ModuleCat.comp_apply, ModuleCat.comp_apply, tower_map,
          ← ModuleCat.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (project_compat N X i d v).symm }

private theorem assemble_iso (X : SmoothChart g) (i : Δ) : IsIso (assemble T X i) := by
  let b := limit.lift (tower T X i) (cone T X i)
  have hb (p : Prec) : b ≫ coordinate T X i p = resid N X i p := by
    change b ≫ limit.π (tower T X i) p ≫ _ = _
    erw [← Category.assoc, limit.lift_π]
    change (resid N X i p ≫ (coordinates T X i p).inv) ≫ _ = _
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨b, ?_, ?_⟩
  · apply limit.hom_ext
    intro p
    apply (cancel_mono (coordinates T X i p).hom).mp
    erw [Category.id_comp, Category.assoc, Category.assoc]
    change assemble T X i ≫ b ≫ coordinate T X i p = coordinate T X i p
    erw [hb]
    exact ModuleCat.hom_ext (LinearMap.ext (assemble_proj T X i p))
  · refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    apply (exists_family T X i (b v)).unique (exists_family T X i (b v)).exists.choose_spec
    intro p
    exact (ConcreteCategory.congr_hom (hb p) v).symm

/-- The limit over both precision indices is the completed envelope on
each test. This identification retains the actual projections. -/
public def completedIso (X : SmoothChart g) (i : Δ) :
    ((levels T).obj X).obj i ≅ ModuleCat.of A (X.chart.completedEnvelope i.len N) :=
  have := assemble_iso T X i
  asIso (assemble T X i)

/-- The isomorphism to the completed envelope gives the section of the
original finite chart when projected to any pair of precisions. -/
public theorem completedIso_proj (X : SmoothChart g) (i : Δ) (p : Prec)
    (x : ((levels T).obj X).obj i) :
    X.chart.precisionProjection N i.len p.1 p.2 ((completedIso T X i).hom x) =
      (coordinates T X i p).hom (limit.π
        ((Functor.curry.obj ((Functor.curry.obj (finite T)).obj X)).obj i) p x) :=
  assemble_proj T X i p x

private def red (X : SmoothChart g) (i : Δ) :
    ((levels T).obj X).obj i ⟶ (pdDiagram X.chart).obj i :=
  (completedIso T X i).hom ≫
    (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv _ _
      (X.chart.tensorMap_exists i.len N).exists.choose

private theorem red_apply (X : SmoothChart g) (i : Δ) (x : ((levels T).obj X).obj i) :
    red T X i x = X.chart.completedReduction i.len N ((completedIso T X i).hom x) :=
  (X.chart.tensorMap_exists i.len N).exists.choose_spec _

private theorem red_residue (N : Normalization G) (X : SmoothChart g) (i : Δ)
    (v : X.chart.completedEnvelope i.len N) (n : ℕ) :
    (X.chart.completedReduction i.len N v).val n =
      reduce N X i n.succPNat n.succPNat (Nat.le_succ n) (v.val n) := by
  change Ideal.quotientMap _ _ (X.chart.precision_le_pd i.len N n) (v.val n) = _
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (v.val n)
  rw [← hy]
  exact (reduce_mk N X i n.succPNat n.succPNat (Nat.le_succ n) y).symm

private theorem red_val (X : SmoothChart g) (i : Δ) (x : ((levels T).obj X).obj i) (n : ℕ) :
    (show X.chart.completedPD i.len from red T X i x).val n =
      reduce N X i n.succPNat n.succPNat (Nat.le_succ n)
        (coordinate T X i (n.succPNat,n.succPNat) x) := by
  let v := (completedIso T X i).hom x
  have e : (show X.chart.completedEnvelope i.len N from v).val n =
      coordinate T X i (n.succPNat,n.succPNat) x :=
    (X.chart.precisionProjection_diag N i.len n v).symm.trans
      (completedIso_proj T X i (n.succPNat,n.succPNat) x)
  exact (congrArg (fun u : X.chart.completedPD i.len => u.val n) (red_apply T X i x)).trans
    ((red_residue N X i v n).trans (congrArg _ e))

private theorem red_natural (a : X ⟶ Z) (θ : i ⟶ j) (α : tower T X i ⟶ tower T Z j)
    (hα : ∀ p, α.app p = (finite T).map (X := (X,i,p)) (Y := (Z,j,p)) (a, θ, 𝟙 p)) :
    limMap α ≫ red T Z j = red T X i ≫ lin a θ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (show Z.chart.completedPD j.len from red T Z j (limMap α x)) =
    pdLimit a θ (red T X i x)
  apply Subtype.ext
  funext n
  let p : Prec := (n.succPNat,n.succPNat)
  have e : coordinate T Z j p (limMap α x) =
      (coordinates T Z j p).hom
        ((finite T).map (X := (X,i,p)) (Y := (Z,j,p)) (a, θ, 𝟙 p)
          (limit.π (tower T X i) p x)) :=
    congrArg (coordinates T Z j p).hom
      (ConcreteCategory.congr_hom ((limMap_π α p).trans (congrArg _ (hα p))) x)
  exact (red_val T Z j _ n).trans
    ((congrArg (reduce N Z j p.1 p.2 (Nat.le_succ n)) e).trans
      ((finite_natural T a θ (𝟙 p) (Nat.le_succ n) (limit.π (tower T X i) p x)).trans
        (congrArg (pdLevel a θ n) (red_val T X i x n).symm)))

private def onTest (X : SmoothChart g) : (levels T).obj X ⟶ pdDiagram X.chart where
  app := red T X
  naturality {i j} θ := by
    rw [← lin_self]
    exact red_natural T (𝟙 X) θ
      ((Functor.curry.obj ((Functor.curry.obj (finite T)).obj X)).map θ) (fun _ => rfl)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Reduction on the limits is a single
natural transformation of diagrams. Its naturality includes all four
restrictions of any intersection square and all simplex operators. -/
public def comparison : levels T ⟶ special g where
  app := onTest T
  naturality {X Z} a := by
    apply NatTrans.ext
    funext i
    exact red_natural T a (𝟙 i) ((Functor.curry.map ((Functor.curry.obj (finite T)).map a)).app i)
      (fun _ => rfl)

/-- On the chosen coordinates the comparison is precisely the completed
reduction of ADIV Theorem 3.2.3. -/
public theorem comparison_apply (X : SmoothChart g) (i : Δ) (x : ((levels T).obj X).obj i) :
    ((comparison T).app X).app i x =
      X.chart.completedReduction i.len N ((completedIso T X i).hom x) :=
  red_apply T X i x

end Families
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
