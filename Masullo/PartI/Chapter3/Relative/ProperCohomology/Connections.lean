module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections.Normalized
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete, Part I, Chapter 3.

ADII v1, Corollary 9.3.2, pp. 27–28 (TeX 1888–1924, `cor:s2-gm`).
For a relative frame the first block of the joint Jackson derivatives acts
coefficientwise on the relative Aomoto–Jackson complex. We construct the induced
connection on its cohomology and compute it on the identity chart. For derived
global sections we give criteria using either an explicit model or operators
on the cochains underlying `relEtaleSections`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {F : ZFrame d R}

namespace RelFrame

variable (L : RelFrame d e R E)

section Cochains

/-- Apply a base derivative to the coefficient of each increasing exterior symbol. -/
private def termConnection (n : ℕ) :
    QConnection L.base ((Fin n ↪o Fin e) → relCoeff R E) where
  D i :=
    { toFun := fun ω I => L.total.lift.partialOp (Fin.castAdd e i) (ω I)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  comm i j ω := funext fun I => L.total.lift.partial_commute
    (Fin.castAdd e i) (Fin.castAdd e j) (ω I)
  leibniz i r ω := funext fun I => L.basePartial_leibniz i r (ω I)

private theorem differential_apply (n : ℕ) (ω : (Fin n ↪o Fin e) → relCoeff R E)
    (I : Fin (n + 1) ↪o Fin e) :
    (L.relDifferential n).hom ω I = ∑ j : Fin (n + 1), ((-1 : ℤ) ^ j.val) •
      L.relPartial (I j) (ω (j.succAboveOrderEmb.trans I)) := by
  exact LinearMap.sum_apply _ _ _

private theorem differential_comm (n : ℕ) (i : Fin d)
    (ω : (Fin n ↪o Fin e) → relCoeff R E) :
    L.relDifferential n ((L.termConnection n).D i ω) =
      (L.termConnection (n + 1)).D i (L.relDifferential n ω) := by
  funext I
  change (L.relDifferential n).hom ((L.termConnection n).D i ω) I =
    L.total.lift.partialOp (Fin.castAdd e i) ((L.relDifferential n).hom ω I)
  rw [L.differential_apply, L.differential_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg (fun z : Ah(E) => ((-1 : ℤ) ^ j.val) • z)
    (L.basePartial_commute i (I j) (ω (j.succAboveOrderEmb.trans I))).symm

private theorem relComplex_d (n : ℕ) :
    L.relComplex.d n (n + 1) = L.relDifferential n :=
  CochainComplex.of_d (fun b => ModuleCat.of Ah(R) ((Fin b ↪o Fin e) → relCoeff R E))
    L.relDifferential n

end Cochains

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The common base directions on the
relative complex. A base derivative acts on the coefficients and fixes the exterior
symbols in the fibre directions. -/
def baseConnection (hF : L.base = F) : ComplexQConnection F L.relComplex := by
  subst F
  refine ⟨L.termConnection, fun m n i x => ?_⟩
  by_cases hmn : m + 1 = n
  · subst n
    rw [L.relComplex_d]
    exact L.differential_comm m i x
  · rw [L.relComplex.shape m n hmn]
    exact (map_zero ((L.termConnection n).D i)).symm

/-- The cochain operator is the indicated derivative in the joint frame. -/
theorem baseConnection_D (hF : L.base = F) (n : ℕ) (i : Fin d)
    (ω : (Fin n ↪o Fin e) → relCoeff R E) (I : Fin n ↪o Fin e) :
    ((L.baseConnection hF).term n).D i ω I =
      L.total.lift.partialOp (Fin.castAdd e i) (ω I) := by
  subst F
  rfl

/-- Paper: Complete Corollary I.3.5.5.2, p. 109, on a fixed relative chart. The connection on
each cohomology group of the relative Aomoto–Jackson complex. -/
def relCohConnection (hF : L.base = F) (n : ℕ) : QConnection F (L.relComplex.homology n) :=
  (L.baseConnection hF).homology n

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. On every exterior coefficient of a cycle
representing a class, apply the base Jackson operator to represent its derivative. -/
theorem relCohConnection_D (hF : L.base = F) (n : ℕ) (i : Fin d)
    (z : L.relComplex.cycles n) :
    ∃ w : L.relComplex.cycles n,
      (L.relCohConnection hF n).D i (L.relComplex.homologyπ n z) = L.relComplex.homologyπ n w ∧
      ∀ I : Fin n ↪o Fin e, L.relComplex.iCycles n w I =
        L.total.lift.partialOp (Fin.castAdd e i) (L.relComplex.iCycles n z I) := by
  refine ⟨_, (L.baseConnection hF).homology_D n i z, fun I => ?_⟩
  rw [(L.baseConnection hF).iCycles_D]
  exact L.baseConnection_D hF n i _ I

/-! ### Dilation in the common variables -/

section Shifts

/-- The completed scalar map carries a base coordinate to the corresponding joint
coordinate. -/
private theorem baseMap_coord (i : Fin d) :
    baseMap R E (L.base.lift.t i) = L.total.lift.t (Fin.castAdd e i) := by
  let f := Algebra.TensorProduct.map (AlgHom.id S S)
    ((IsScalarTower.toAlgHom R R E).restrictScalars ℤ)
  have he : f (L.base.lift.g (MvPolynomial.X i)) =
      L.total.lift.g (MvPolynomial.X (Fin.castAdd e i)) := by
    rw [ZFrame.lift_g_X, ZFrame.lift_g_X, Algebra.TensorProduct.map_tmul]
    change (1 : S) ⊗ₜ[ℤ] algebraMap R E (L.base.x (MvPolynomial.X i)) =
      (1 : S) ⊗ₜ[ℤ] MvPolynomial.aeval L.coords (MvPolynomial.X (Fin.castAdd e i))
    rw [MvPolynomial.aeval_X]
    exact congrArg _ (Fin.append_left (fun j => algebraMap R E (L.base.x (MvPolynomial.X j)))
      (fun j => L.y (MvPolynomial.X j)) i).symm
  exact (AdicCompletion.mapₐ_of _ _ _).trans (congrArg (AdicCompletion.of _ _) he)

private theorem term_dilation (hF : L.base = F) (n : ℕ) (i : Fin d)
    (ω : (Fin n ↪o Fin e) → relCoeff R E) (I : Fin n ↪o Fin e) :
    ((L.baseConnection hF).term n).dilation i ω I =
      (QConnection.unit L.total).dilation (Fin.castAdd e i) (ω I) := by
  have ht : baseMap R E (algebraMap S Ah(R) h * F.lift.t i) =
      algebraMap S Ah(E) h * L.total.lift.t (Fin.castAdd e i) := by
    rw [map_mul, AlgHom.commutes, ← hF, L.baseMap_coord]
  let v : Ah(E) := ω I
  exact congrArg₂ (fun t y : Ah(E) => v + t * y) ht (L.baseConnection_D hF n i ω I)

private theorem term_dilation_bijective (hF : L.base = F) (i : Fin d) (n : ℕ) :
    Function.Bijective (((L.baseConnection hF).term n).dilation i) := by
  have hb := (QConnection.unit L.total).dilation_bijective (Fin.castAdd e i)
  constructor
  · intro x y hxy
    funext I
    apply hb.injective
    exact (L.term_dilation hF n i x I).symm.trans
      ((congrArg (fun ω : L.relComplex.X n => ω I) hxy).trans (L.term_dilation hF n i y I))
  · intro y
    choose x hx using fun I => hb.surjective (y I)
    exact ⟨x, funext fun I => (L.term_dilation hF n i x I).trans (hx I)⟩

end Shifts

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The induced dilation of a class
scales the common variable on each coefficient of its representative. -/
theorem relCohConnection_dilation (hF : L.base = F) (n : ℕ) (i : Fin d)
    (z : L.relComplex.cycles n) :
    ∃ w : L.relComplex.cycles n,
      (L.relCohConnection hF n).dilation i (L.relComplex.homologyπ n z) =
        L.relComplex.homologyπ n w ∧
      ∀ I : Fin n ↪o Fin e, L.relComplex.iCycles n w I =
        L.total.lift.shift (Fin.castAdd e i) (L.relComplex.iCycles n z I) := by
  refine ⟨_, (L.baseConnection hF).homology_dilation n i z, fun I => ?_⟩
  rw [(L.baseConnection hF).iCycles_dilation]
  refine (L.term_dilation hF n i _ I).trans ?_
  exact (eq_add_of_sub_eq' (L.total.lift.partial_difference (Fin.castAdd e i)
    (L.relComplex.iCycles n z I)).symm).symm

/-- Each of the affine cohomology dilations is invertible. Finiteness is used
only for the coefficient algebra as a module over itself. -/
theorem relCohConnection_dilation_bijective (hF : L.base = F) (n : ℕ) (i : Fin d) :
    Function.Bijective ((L.relCohConnection hF n).dilation i) :=
  (L.baseConnection hF).homology_dilation_bijective n i (L.term_dilation_bijective hF i)

/-! ### The base in degree zero -/

/-- Evaluate a degree-zero class on the empty exterior symbol. -/
def evalH0 : L.relComplex.homology 0 →ₗ[Ah(R)] relCoeff R E :=
  (LinearMap.proj (R := Ah(R)) (φ := fun _ : Fin 0 ↪o Fin e => relCoeff R E)
    OrderEmbedding.ofIsEmpty).comp
      (L.relComplex.isoHomologyπ₀.inv ≫ L.relComplex.iCycles 0).hom

/-- Evaluation recovers the coefficient of the representing cocycle. -/
theorem evalH0_π (z : L.relComplex.cycles 0) :
    L.evalH0 (L.relComplex.homologyπ 0 z) =
      L.relComplex.iCycles 0 z OrderEmbedding.ofIsEmpty := by
  have he := ConcreteCategory.congr_hom
    (L.relComplex.isoHomologyπ₀.hom_inv_id_assoc (L.relComplex.iCycles 0)) z
  exact congrArg (fun x : L.relComplex.X 0 => x OrderEmbedding.ofIsEmpty) he

/-- There are no incoming boundaries and only one exterior symbol in degree zero. -/
theorem evalH0_injective : Function.Injective L.evalH0 := by
  intro x y hxy
  apply (ModuleCat.mono_iff_injective
    (L.relComplex.isoHomologyπ₀.inv ≫ L.relComplex.iCycles 0)).mp inferInstance
  funext I
  have hI : I = OrderEmbedding.ofIsEmpty := RelEmbedding.ext fun a => a.elim0
  rw [hI]
  exact hxy

/-- Evaluation identifies the degree-zero operators with the base derivatives on
the relatively constant coefficients. -/
theorem evalH0_D (hF : L.base = F) (i : Fin d) (x : L.relComplex.homology 0) :
    L.evalH0 ((L.relCohConnection hF 0).D i x) =
      L.total.lift.partialOp (Fin.castAdd e i) (L.evalH0 x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.relComplex.homologyπ 0)).mp inferInstance x
  obtain ⟨w, hw, hI⟩ := L.relCohConnection_D hF 0 i z
  rw [hw, L.evalH0_π, L.evalH0_π]
  exact hI _

section Unit

private theorem partial_one {k : ℕ} {B : Type} [CommRing B] (G : ZFrame k B) (i : Fin k) :
    G.lift.partialOp i 1 = 0 := by
  apply G.lift.ht_regular i
  beta_reduce
  rw [G.lift.partial_difference, map_one, sub_self, mul_zero]

private theorem partial_coord (G : ZFrame d R) (i : Fin d) :
    G.lift.partialOp i (G.lift.t i) = 1 := by
  have hh : algebraMap S Ah(R) h = algebraMap S Ah(R) Polynomial.X - 1 := by
    exact (map_sub (algebraMap S Ah(R)) Polynomial.X 1).trans (by rw [map_one])
  apply G.lift.ht_regular i
  beta_reduce
  rw [G.lift.partial_difference, G.lift.shift_t, ite_eq_left rfl, hh, sub_mul, one_mul, mul_one]

private theorem unit_closed :
    (fun _ : Fin 0 ↪o Fin e => (1 : Ah(E))) ∈ (L.relComplex.sc 0).g.hom.ker := by
  change L.relComplex.d 0 ((ComplexShape.up ℕ).next 0) _ = 0
  rw [CochainComplex.next, L.relComplex_d]
  funext I
  refine (L.differential_apply 0 (fun _ => (1 : Ah(E))) I).trans ?_
  exact Finset.sum_eq_zero fun j _ => by
    rw [show L.relPartial (I j) 1 = 0 from partial_one L.total _, smul_zero]
    rfl

end Unit

/-- The class of the constant coefficient `1`, for arbitrary fibre dimension. -/
def unitClass : L.relComplex.homology 0 :=
  L.relComplex.homologyπ 0 ((L.relComplex.sc 0).moduleCatCyclesIso.inv ⟨_, L.unit_closed⟩)

/-- The unit class evaluates to the unit of the completed coefficient algebra. -/
theorem evalH0_unitClass : L.evalH0 L.unitClass = (1 : Ah(E)) := by
  rw [unitClass, L.evalH0_π]
  have he := ConcreteCategory.congr_hom (L.relComplex.sc 0).moduleCatCyclesIso_inv_iCycles
    ⟨_, L.unit_closed⟩
  exact congrArg (fun x : L.relComplex.X 0 => x OrderEmbedding.ofIsEmpty) he

/-- The unit survives in degree zero on every nonzero relative chart. -/
theorem unitClass_ne_zero [Nontrivial E] : L.unitClass ≠ 0 := by
  intro he
  have hu := L.evalH0_unitClass
  rw [he, map_zero] at hu
  exact zero_ne_one ((map_zero (constAug E)).symm.trans
    ((congrArg (constAug E) hu).trans (map_one _)))

/-- The action of base scalars on the unit class, viewed as a linear map. -/
def baseClass : Ah(R) →ₗ[Ah(R)] L.relComplex.homology 0 :=
  LinearMap.toSpanSingleton _ _ L.unitClass

/-- Base classes are represented by the image of the completed base map. -/
theorem evalH0_baseClass (r : Ah(R)) : L.evalH0 (L.baseClass r) = baseMap R E r := by
  rw [baseClass, LinearMap.toSpanSingleton_apply, map_smul, L.evalH0_unitClass]
  exact mul_one (baseMap R E r)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Base classes differentiate by the
ordinary Jackson derivative of the chosen base frame. -/
theorem D_baseClass (hF : L.base = F) (i : Fin d) (r : Ah(R)) :
    (L.relCohConnection hF 0).D i (L.baseClass r) = L.baseClass (F.lift.partialOp i r) := by
  have hu : (L.relCohConnection hF 0).D i L.unitClass = 0 := by
    apply L.evalH0_injective
    rw [L.evalH0_D, L.evalH0_unitClass, map_zero]
    exact partial_one L.total _
  rw [baseClass, LinearMap.toSpanSingleton_apply, QConnection.leibniz, hu, smul_zero, add_zero,
    LinearMap.toSpanSingleton_apply]

/-- Each base direction differentiates the class of its own coordinate to the unit class. -/
theorem D_baseClass_coord (hF : L.base = F) (i : Fin d) :
    (L.relCohConnection hF 0).D i (L.baseClass (F.lift.t i)) = L.unitClass := by
  rw [L.D_baseClass, partial_coord, baseClass, LinearMap.toSpanSingleton_apply_one]

/-- On a nonzero chart every base-direction operator on degree-zero cohomology is nonzero. -/
theorem relCohConnection_D_ne_zero [Nontrivial E] (hF : L.base = F) (i : Fin d) :
    (L.relCohConnection hF 0).D i ≠ 0 := by
  intro he
  have hu := L.D_baseClass_coord hF i
  rw [he, AddMonoidHom.zero_apply] at hu
  exact L.unitClass_ne_zero hu.symm

end RelFrame

/-! ### The identity chart -/

namespace ZFrame

variable (F : ZFrame d R)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The base as a chart over itself, with no fibre variables. -/
@[expose] def identityChart : RelFrame d 0 R R :=
  ⟨F, (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toAlgHom,
    RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).bijective⟩

section Identity

private theorem baseMap_self (r : Ah(R)) : baseMap R R r = r := by
  let I := Ideal.span {algebraMap S (S ⊗[ℤ] R) h}
  have hi : I ≤ I.comap (AlgHom.id S (S ⊗[ℤ] R)) := fun _ hx => hx
  have hm : Algebra.TensorProduct.map (AlgHom.id S S)
      ((IsScalarTower.toAlgHom R R R).restrictScalars ℤ) = AlgHom.id S (S ⊗[ℤ] R) :=
    Algebra.TensorProduct.map_id
  rw [baseMap]
  exact (AdicCompletion.mapₐ_congr (hf₂ := hi) (AlgHom.congr_fun hm) r).trans
    (AlgHom.congr_fun (AdicCompletion.mapₐ_id hi) r)

private theorem identityChart_bijective : Function.Bijective F.identityChart.baseClass := by
  have he (r : Ah(R)) : F.identityChart.evalH0 (F.identityChart.baseClass r) = r :=
    (F.identityChart.evalH0_baseClass r).trans (baseMap_self r)
  constructor
  · intro r s h
    exact (he r).symm.trans ((congrArg F.identityChart.evalH0 h).trans (he s))
  · intro x
    exact ⟨F.identityChart.evalH0 x, F.identityChart.evalH0_injective (he _)⟩

end Identity

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. On the identity chart, the class
of a base scalar identifies the completed base with degree-zero cohomology. -/
def identityH0 : Ah(R) ≃ₗ[Ah(R)] F.identityChart.relComplex.homology 0 :=
  LinearEquiv.ofBijective _ F.identityChart_bijective

/-- The identity chart comparison sends each scalar to its own class. -/
theorem identityH0_apply (r : Ah(R)) : F.identityH0 r = F.identityChart.baseClass r :=
  LinearEquiv.ofBijective_apply F.identityChart.baseClass (hf := F.identityChart_bijective) r

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The connection on the identity
chart is the unit connection, with the usual Jackson derivatives in all directions. -/
theorem identityH0_D (i : Fin d) (r : Ah(R)) :
    (F.identityChart.relCohConnection (F := F) rfl 0).D i (F.identityH0 r) =
      F.identityH0 ((QConnection.unit F).D i r) :=
  F.identityChart.D_baseClass rfl i r

/-- Positive-degree cohomology of the identity chart vanishes. -/
theorem identityChart_isZero (n : ℕ) (hn : 0 < n) :
    Limits.IsZero (F.identityChart.relComplex.homology n) :=
  (F.identityChart.relComplex.sc n).isZero_homology_of_isZero_X₂
    ((relComplex_zero F.identityChart).2 n hn)

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. On the identity chart of a nonzero one-variable
base, the degree-zero group and its base operator are both nonzero. -/
theorem identityChart_witness [Nontrivial R] (G : ZFrame 1 R) :
    Nontrivial (G.identityChart.relComplex.homology 0) ∧
      (G.identityChart.relCohConnection (F := G) rfl 0).D 0 ≠ 0 :=
  ⟨⟨⟨_, _, G.identityChart.unitClass_ne_zero⟩⟩, G.identityChart.relCohConnection_D_ne_zero rfl 0⟩

end ZFrame

/-! ### Passing from a model of derived sections to `relCoh` -/

section Sections

open AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
  {K : CochainComplex (ModuleCat.{0} Ah(R)) ℤ}

/-- A comparison from a cochain model to derived sections induces the indicated
module isomorphism in every integer degree. -/
def relCohModelIso (a : DerivedCategory.Q.obj K ≅ relEtaleSections f G) (j : ℤ) :
    K.homology j ≅ relCoh f G j :=
  (DerivedCategory.homologyFunctorFactors _ j).symm.app K ≪≫
    (DerivedCategory.homologyFunctor _ j).mapIso a

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. It suffices to construct the base operators
on a cochain model of sections, for instance a total complex for an affine hypercover,
and supply its comparison with derived sections. -/
def relCohConnectionOfModel (a : DerivedCategory.Q.obj K ≅ relEtaleSections f G)
    (C : ComplexQConnection F K) (j : ℤ) : QConnection F (relCoh f G j) :=
  (C.homology j).ofIso (relCohModelIso f G a j)

/-- The comparison identifies the action on `relCoh` with the action on representatives
in the model. -/
theorem relCohConnectionOfModel_D (a : DerivedCategory.Q.obj K ≅ relEtaleSections f G)
    (C : ComplexQConnection F K) (j : ℤ) (i : Fin d) (z : K.cycles j) :
    (relCohConnectionOfModel f G a C j).D i ((relCohModelIso f G a j).hom (K.homologyπ j z)) =
      (relCohModelIso f G a j).hom (K.homologyπ j ((C.cycles j).D i z)) := by
  rw [relCohConnectionOfModel, QConnection.ofIso_D, C.homology_D]

/-- A horizontal map of models compatible with the comparisons to derived sections
gives the same operators on `relCoh`. -/
theorem relCohConnectionOfModel_independent
    {K' : CochainComplex (ModuleCat.{0} Ah(R)) ℤ}
    (a : DerivedCategory.Q.obj K ≅ relEtaleSections f G)
    (b : DerivedCategory.Q.obj K' ≅ relEtaleSections f G)
    (C : ComplexQConnection F K) (C' : ComplexQConnection F K') (g : K ⟶ K')
    (ha : DerivedCategory.Q.map g ≫ b.hom = a.hom)
    (hg : ∀ n i x, g.f n ((C.term n).D i x) = (C'.term n).D i (g.f n x))
    (j : ℤ) (i : Fin d) :
    (relCohConnectionOfModel f G a C j).D i = (relCohConnectionOfModel f G b C' j).D i := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Ah(R)) j
  let α := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Ah(R)) j
  have hα : HomologicalComplex.homologyMap g j ≫ α.inv.app K' =
      α.inv.app K ≫ H.map (DerivedCategory.Q.map g) := α.inv.naturality g
  have he : HomologicalComplex.homologyMap g j ≫ (relCohModelIso f G b j).hom =
      (relCohModelIso f G a j).hom := by
    change HomologicalComplex.homologyMap g j ≫ α.inv.app K' ≫ H.map b.hom =
      α.inv.app K ≫ H.map a.hom
    rw [← Category.assoc, hα, Category.assoc, ← H.map_comp, ha]
  have hv (x : K.homology j) : (relCohModelIso f G a j).hom x =
      (relCohModelIso f G b j).hom (HomologicalComplex.homologyMap g j x) :=
    ConcreteCategory.congr_hom he.symm x
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (relCohModelIso f G a j).hom).mp inferInstance x
  rw [relCohConnectionOfModel, relCohConnectionOfModel, QConnection.ofIso_D, hv, hv,
    QConnection.ofIso_D, C.homologyMap_D C' g hg]

/-- The actual complex underlying the object `relEtaleSections f G` in the standard
localization. Its objects are the original cochain complexes. -/
def relSectionsCochains : CochainComplex (ModuleCat.{0} Ah(R)) ℤ :=
  (Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso (ModuleCat.{0} Ah(R)) (.up ℤ))).symm (relEtaleSections f G)

/-- Localizing the sections cochains recovers the specified derived sections. -/
theorem relSectionsCochains_eq :
    DerivedCategory.Q.obj (relSectionsCochains f G) = relEtaleSections f G :=
  Localization.Construction.objEquiv_apply_symm_apply
    (HomologicalComplex.quasiIso (ModuleCat.{0} Ah(R)) (.up ℤ)) (relEtaleSections f G)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. A criterion on the sections model itself.
Only the additive operators, their commutations and the scalar rule are required.
In particular there is no assumption about a connection on cohomology. -/
theorem relCoh_of_operators (F : ZFrame d R)
    (D : ∀ n, Fin d → (relSectionsCochains f G).X n →+ (relSectionsCochains f G).X n)
    (comm : ∀ n i j x, D n i (D n j x) = D n j (D n i x))
    (leibniz : ∀ n i (r : Ah(R)) x,
      D n i (r • x) = F.lift.partialOp i r • x + F.lift.shift i r • D n i x)
    (comm_d : ∀ m n i x, (relSectionsCochains f G).d m n (D m i x) =
      D n i ((relSectionsCochains f G).d m n x)) (j : ℤ) :
    Nonempty (QConnection F (relCoh f G j)) :=
  ⟨relCohConnectionOfModel f G (eqToIso (relSectionsCochains_eq f G))
    ⟨fun n => ⟨D n, comm n, leibniz n⟩, comm_d⟩ j⟩

section Hypercover

open scoped Simplicial

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. A sufficient condition at the level
of the individual terms of an affine hypercover. The cofaces must intertwine
the column operators, and the additive total must compute derived sections.
No operators on the chosen injective resolution are needed. -/
@[expose] def relCohConnectionOfCofaces
    {Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}
    (a : DerivedCategory.Q.obj
      (((Descent.additiveTotal Ah(R)).obj Y).extend ComplexShape.embeddingUpNat) ≅
        relEtaleSections f G)
    (C : ∀ p : ℕ, ComplexQConnection F (Y.obj ⦋p⦌))
    (hδ : ∀ p (j : Fin (p + 2)) q i x,
      (Y.map (SimplexCategory.δ j)).f q (((C p).term q).D i x) =
        ((C (p + 1)).term q).D i ((Y.map (SimplexCategory.δ j)).f q x))
    (k : ℤ) : QConnection F (relCoh f G k) :=
  relCohConnectionOfModel f G a
    ((ComplexQConnection.ofCofaces C hδ).extend ComplexShape.embeddingUpNat) k

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. A criterion before normalization.
Given the module diagram in hypercover and presentation degrees, it suffices to
differentiate each individual term compatibly with presentation maps and hypercover
cofaces and identify the normalized total with derived sections. -/
@[expose] def relCohConnectionOfNormalized
    {Y : SimplexCategory ⥤ CosimplicialObject (ModuleCat.{0} Ah(R))}
    (a : DerivedCategory.Q.obj (((Descent.additiveTotal Ah(R)).obj
      (Y ⋙ RelNormalization.functor Ah(R))).extend ComplexShape.embeddingUpNat) ≅
        relEtaleSections f G)
    (C : ∀ p q : ℕ, QConnection F ((Y.obj ⦋p⦌).obj ⦋q⦌))
    (hC : ∀ p, RelNormalization.Compatible (C p)) (hδ : RelNormalization.CompatibleCofaces C)
    (j : ℤ) : QConnection F (relCoh f G j) :=
  relCohConnectionOfModel f G a
    ((RelNormalization.totalConnection C hC hδ).extend ComplexShape.embeddingUpNat) j

end Hypercover

section Affine

variable (L : RelFrame d e R E)
  (a : DerivedCategory.Q.obj (L.relComplex.extend ComplexShape.embeddingUpNat) ≅
    relEtaleSections f G)

/-- An affine comparison with the relative Jackson complex suffices to give the
connection on sections in all integer degrees without operators on a resolution. -/
def relCohConnectionOfFrame (hF : L.base = F) (j : ℤ) : QConnection F (relCoh f G j) :=
  relCohConnectionOfModel f G a ((L.baseConnection hF).extend ComplexShape.embeddingUpNat) j

/-- The affine comparison, on cohomology, from sections to the original nonnegative complex. -/
def relCohFrameIso (n : ℕ) : relCoh f G n ≅ L.relComplex.homology n :=
  (relCohModelIso f G a n).symm ≪≫
    L.relComplex.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := n) rfl

/-- The connection obtained from an affine comparison acts exactly as the original
base operator under that comparison. -/
theorem relCohConnectionOfFrame_D (hF : L.base = F) (n : ℕ) (i : Fin d) (x : relCoh f G n) :
    (relCohFrameIso f G L a n).hom ((relCohConnectionOfFrame f G L a hF n).D i x) =
      (L.relCohConnection hF n).D i ((relCohFrameIso f G L a n).hom x) := by
  let b := relCohModelIso f G a n
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective b.hom).mp inferInstance x
  have hb (z) : (relCohFrameIso f G L a n).hom (b.hom z) =
      (L.relComplex.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := n) rfl).hom z :=
    ConcreteCategory.congr_hom (b.hom_inv_id_assoc
      (L.relComplex.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := n) rfl).hom) z
  let C := (L.baseConnection hF).extend ComplexShape.embeddingUpNat
  have hD : (relCohConnectionOfFrame f G L a hF n).D i (b.hom y) =
      b.hom ((C.homology n).D i y) := (C.homology n).ofIso_D b i y
  rw [hD, hb, hb]
  exact (L.baseConnection hF).extendHomologyIso_D ComplexShape.embeddingUpNat
    (m := n) (n := n) rfl i y

/-- Over a nonzero affine chart the transported degree-zero group and every base
direction remain nonzero. This applies in particular to an affine comparison for
`Spec R` with `F.identityChart`. -/
theorem relCohConnectionOfFrame_nontrivial [Nontrivial E] (hF : L.base = F) (i : Fin d) :
    Nontrivial (relCoh f G 0) ∧ (relCohConnectionOfFrame f G L a hF 0).D i ≠ 0 := by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (relCohFrameIso f G L a 0).hom).mp
    inferInstance (L.baseClass (F.lift.t i))
  have hx' := relCohConnectionOfFrame_D f G L a hF 0 i x
  rw [hx, L.D_baseClass_coord] at hx'
  have hne : (relCohConnectionOfFrame f G L a hF (0 : ℕ)).D i x ≠ 0 := by
    intro he
    rw [he, map_zero] at hx'
    exact L.unitClass_ne_zero hx'.symm
  exact ⟨⟨⟨_, _, hne⟩⟩, fun he => hne (DFunLike.congr_fun he x)⟩

end Affine
end Sections

end Masullo.ADII.Scholze
