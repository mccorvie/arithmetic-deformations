module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Equalizer
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.PDForms
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing

/-! Degree-zero evaluation in ordinary relative coordinates, Complete
I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

open AlgebraicTopology
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" i "]" => Functor.obj (SN) ⦋i⦌
local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "alts" => alternatingCofaceMapComplex (ModuleCat R)
local notation "raw" => Functor.obj (alts) (SN)
local notation "fo[" i "]" => forms F E (f[1]) (rational R 1) (parameter_nilpotent R 1) i

open CategoryTheory.Limits
local notation "U(" V "," a ")" => Functor.obj (stage F V) a
local notation "J(" D ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier D) H}
local notation "Nv" => RelativeNerve.nerve F E
local notation "inV(" V "," a ")" => NatTrans.app (RelativeNerve.inclusion F V) a
local notation "tr(" u "," a ")" => NatTrans.app (Functor.map (stages F E) u) a
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

open Crystalline DividedPowers Affine.ClassicalCech MvPolynomial
variable (V : generators F E)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "T[" n "]" => MvPolynomial (Fin (n+1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" n "]" => RelativeNerve.ordinary F V ⦋n⦌
local notation "D[" n "]" => DividedPowerEnvelope.object (O[n])
local notation "c[" n "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (O[n]))
local notation "ε[" n "]" => evaluation₀ F V ⦋n⦌
local notation "δ[" i "]" => ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ (i : Fin 2))

local notation "U₀" => toric F V ⦋0⦌
local notation "γ₀" => MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))

private theorem const_lift (p : P[d]) :
    constAug R (algebraMap (RQ) (A) (F.liftMap p)) = F.x (γ₀ p) := by
  suffices he : ((constAug R).comp (algebraMap (RQ) (A))).comp F.liftMap.toRingHom =
      F.x.toRingHom.comp (γ₀) from RingHom.congr_fun he p
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · change constAug R (algebraMap (RQ) (A) (F.liftMap (C Polynomial.X))) =
        F.x (γ₀ (C Polynomial.X))
      rw [map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, map_one]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      apply sub_eq_zero.mp
      rw [← map_one (constAug R), ← map_sub, ← map_one (algebraMap S (A)), ← map_sub]
      exact constAug_h R
  · intro i
    change constAug R (algebraMap (RQ) (A) (F.liftMap (X i))) = F.x (γ₀ (X i))
    rw [ZFrame.liftMap, aeval_X, MvPolynomial.map_X]
    exact constAug_constIncl (F.x (X i))

/-- Read the augmentation of the ordinary presentation directly on
the original Habiro stage. -/
def readVertex (π : D[0] ⟶ botDPRing E.obj) : (U₀).habiroEnvelope →+* E.obj :=
  (completedAug (D[0]) π).comp (stageSpecialize F V ⦋0⦌)

theorem readVertex_bound (π : D[0] ⟶ botDPRing E.obj) :
    StageBound (U₀) (readVertex F V π) := by
  refine ⟨1, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  have hx := stageSpecialize_residue F V ⦋0⦌ x 1 z hz.symm
  have hy := stageSpecialize_residue F V ⦋0⦌ y 1 z (h.symm.trans hz.symm)
  exact (completedAug_val _ π _ 0 _ hx).trans (completedAug_val _ π _ 0 _ hy).symm

private theorem readVertex_polynomial (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (p : T[0]) :
    completedAug (D[0]) π (pdCoefficient F V ⦋0⦌ p) = ε[0] p :=
  (completedAug_val _ π _ 0 (c[0] p) rfl).trans (hπ p)

/-- The base block acts by the original frame, and labels evaluate
in the smooth algebra. -/
theorem readVertex_word (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (p : P[d]) (x : Fin 1 → List V.val) :
    readVertex F V π (coefficient F V ⦋0⦌ (presentationWord F V 0 p x)) =
      algebraMap R E.obj (F.x (γ₀ p)) * ((x 0).map Subtype.val).prod := by
  let f := (readVertex F V π).comp (coefficient F V ⦋0⦌)
  have hb : f (basePolynomial F V ⦋0⦌ p) = algebraMap R E.obj (F.x (γ₀ p)) := by
    change completedAug (D[0]) π
      (stageSpecialize F V ⦋0⦌ (coefficient F V ⦋0⦌ (basePolynomial F V ⦋0⦌ p))) = _
    erw [stageSpecialize_base, readVertex_polynomial F V π hπ, evaluation₀, eval₂Hom_C]
    rfl
  have hy (v : V.val) : f (Y F V ⦋0⦌ 0 v) = v.val := by
    change completedAug (D[0]) π
      (stageSpecialize F V ⦋0⦌ (coefficient F V ⦋0⦌ (Y F V ⦋0⦌ 0 v))) = _
    erw [stageSpecialize_Y, readVertex_polynomial F V π hπ, evaluation₀, eval₂Hom_X']
  change f (presentationWord F V 0 p x) = _
  erw [presentationWord, map_mul, hb, Fin.prod_univ_one, map_list_prod]
  simp only [List.map_map, Function.comp_def, hy]

private def zeroForm (E : Sm) : E.obj →+ ((relDeRham R).obj E).X 0 :=
  (exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)).symm.toLinearMap.toAddMonoidHom

private theorem zeroForm_wedge (x : Fin 1 → E.obj) :
    zeroForm E (x 0) = wedge E (n := 0) x := by
  let e := exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)
  apply e.symm_apply_eq.mpr
  rw [wedge, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

private theorem zeroForm_mul (r : R) (x : E.obj) :
    zeroForm E (algebraMap R E.obj r * x) = r • zeroForm E x := by
  let e := exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)
  change e.symm (algebraMap R E.obj r • x) = r • (e.symm x)
  rw [map_smul, IsScalarTower.algebraMap_smul]

private theorem readVertex_gen (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (p : P[d]) (y : Fin 1 → List V.val) :
    (f[1]) (algebraMap (RQ) (A) (F.liftMap p)) •
      gen (g[1]) DX[0] (wedge E (n := 0) (fun i => ((y i).map Subtype.val).prod)) =
      gen (g[1]) DX[0] (zeroForm E (readVertex F V π
        (coefficient F V ⦋0⦌ (presentationWord F V 0 p y)))) := by
  rw [readVertex_word F V π hπ, zeroForm_mul, RelFrame.Precision.gen_smul,
    ← RingHom.congr_fun (first_factors R) (algebraMap (RQ) (A) (F.liftMap p)),
    RingHom.comp_apply, const_lift]
  exact congrArg (fun z => g[1] (F.x (γ₀ p)) • gen (g[1]) DX[0] z)
    (zeroForm_wedge (E := E) (fun i => ((y i).map Subtype.val).prod)).symm

private theorem readVertex_eval (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (x : (U₀).habiroEnvelope) :
    pdForm F V 0 (projectPD (U₀) x) = gen (g[1]) DX[0] (zeroForm E (readVertex F V π x)) := by
  let : Module ℚ ↥(M[g[1],DX[0]]) := Module.compHom _ (rational R 1)
  let a := (completedAug (D[0]) π).comp
    ((stagePD F V ⦋0⦌).toRingHom.comp (residueIso (U₀)).symm.toRingHom)
  let v := (gen (g[1]) DX[0]).comp ((zeroForm E).comp a.toAddMonoidHom)
  have hv (z : (U₀).habiroEnvelope) :
      v (projectPD (U₀) z) = gen (g[1]) DX[0] (zeroForm E (readVertex F V π z)) := by
    have hz : a (projectPD (U₀) z) = readVertex F V π z :=
      congrArg (fun t => completedAug (D[0]) π (stagePD F V ⦋0⦌ t))
        ((residueIso (U₀)).symm_apply_apply (Ideal.Quotient.mk _ z))
    exact congrArg (fun t => gen (g[1]) DX[0] (zeroForm E t)) hz
  have hb : StageBound (U₀) (fun z => v (projectPD (U₀) z)) := by
    obtain ⟨i, hi⟩ := readVertex_bound F V π
    refine ⟨i, fun z w h => ?_⟩
    exact (hv z).trans ((congrArg ((gen (g[1]) DX[0]).comp (zeroForm E)) (hi z w h)).trans
      (hv w).symm)
  suffices h : pdForm F V 0 = v from (DFunLike.congr_fun h _).trans (hv x)
  refine pdForm_ext F V 0 _ _ (pdForm_bounded F V 0) hb ?_
  intro p y
  let z := coefficient F V ⦋0⦌ (presentationWord F V 0 p y)
  exact (pdForm_monomial F V 0 p y).trans ((readVertex_gen F V π hπ p y).trans
    ((hv z).symm.trans (congrArg v (projectPD_poly (U₀) (presentationWord F V 0 p y)))))

/-- At the first precision the kernel of the ordered degree-zero map is
exactly the kernel of the classical augmentation. Smoothness gives
torsion freeness over the integers. -/
theorem stageForm_zero_iff (π : D[0] ⟶ botDPRing E.obj)
    (hπ : ∀ p, π (c[0] p) = ε[0] p) (x : (stageComplex F V).X 0) :
    stageForm F V 0 x = 0 ↔ completedAug (D[0]) π (stagePD F V ⦋0⦌ x) = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (show ↥((U₀).habiroEnvelope) ⧸ fibreIdeal (U₀).habiroEnvelope from x)
  have hz := (stageForm_mk F V 0 z).trans
    ((pdForm_project F V 0 z).symm.trans (readVertex_eval F V π hπ z))
  erw [hz]
  let t := readVertex F V π z
  change gen (g[1]) DX[0] (zeroForm E t) = 0 ↔ t = 0
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := rat_zero DX[0] (g[1]) (first_localization R) _ h
    have h₀ : k • t = 0 := by
      apply (exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)).symm.injective
      exact (map_zsmul (zeroForm E) k t).trans (he.trans (map_zero (zeroForm E)).symm)
    have := smooth_int F E
    have : Module.IsTorsionFree ℤ E.obj := Module.Flat.isTorsionFree
    exact smul_right_injective E.obj hk (h₀.trans (smul_zero k).symm)
  · intro ht
    rw [ht, map_zero, map_zero]


end Masullo.ADII.Scholze.RelativeTotal.Precision
