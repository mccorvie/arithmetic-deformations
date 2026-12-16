module

public import Masullo.PartIV.Chapter1.LocalCompletionPoints
import Masullo.PartIV.Chapter1.LocalCompletionCoefficients_Imports

/-! Complete IV.1.6 (2026-12-13), monodromy on constant covers (pp. 391–393). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

variable {Q : Presentation D} {L : Type u} [Field L]

/-- Paper: Complete IV.1.6.3, pp. 391–393. A coefficient cover attached to a
finite étale L-algebra. The same elements of T occur on every test, and
all arrows, including the scalar descent maps, preserve them. -/
structure Constants (l : L →+* Q.base.R) (T : CommAlgCat.FiniteEtale.{u} L)
    (Y : Cover M Q) where
  inc : ∀ U : X M Q.base, T.obj →+* (Y.alg U).obj
  baseChange : ∀ U : X M Q.base,
    letI := (U.coeff.comp l).toAlgebra
    ∃ e : (U.test.carrier ⊗[L] T.obj) ≃ₐ[U.test.carrier] (Y.alg U).obj,
      ∀ t, e (1 ⊗ₜ[L] t) = inc U t
  natural : ∀ {U W : X M Q.base} (f : Arrow Q U W), (Y.pull f).comp (inc U) = inc W

section ConstantCover

open Algebra.TensorProduct

private theorem tensorRingHom_ext {R B C S : Type*} [CommRing R] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R B] [Algebra R C]
    {f h : B ⊗[R] C →+* S}
    (heq : ∀ b t, f (b ⊗ₜ[R] t) = h (b ⊗ₜ[R] t)) : f = h := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t => exact heq b t
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[reducible] private def constantFamily {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) : Family M Q where
  alg U :=
    letI := (U.coeff.comp l).toAlgebra
    CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[R] T.obj)
  pull {U W} f :=
    letI := (U.coeff.comp l).toAlgebra
    letI := (W.coeff.comp l).toAlgebra
    mapRingHom (RingHom.id R) f.φ.toRingHom (RingHom.id T.obj)
      (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff) rfl

private theorem constantFamily_pull_tmul {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) {U W : X M Q.base}
    (f : Arrow Q U W) (b : U.test.carrier) (t : T.obj) :
    letI := (U.coeff.comp l).toAlgebra
    letI := (W.coeff.comp l).toAlgebra
    (constantFamily l T).pull f (b ⊗ₜ[R] t) = f.φ.toRingHom b ⊗ₜ[R] t := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := (W.coeff.comp l).toAlgebra
  exact mapRingHom_tmul (RingHom.id R) f.φ.toRingHom (RingHom.id T.obj)
    (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff) rfl b t

private theorem constantFamily_cartesian {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) {U W : X M Q.base} (f : Arrow Q U W) :
    Cartesian (R := (constantFamily l T).alg U) (S := (constantFamily l T).alg W)
      f ((constantFamily l T).pull f) := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := (W.coeff.comp l).toAlgebra
  let _ := f.φ.toRingHom.toAlgebra
  let _ : IsScalarTower R U.test.carrier W.test.carrier :=
    IsScalarTower.of_algebraMap_eq'
      (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff).symm
  refine ⟨cancelBaseChange R U.test.carrier W.test.carrier W.test.carrier T.obj, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      rw [cancelBaseChange_tmul, constantFamily_pull_tmul, Algebra.smul_def, mul_one]
      rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem constantFamily_continuous {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) :
    (constantFamily (M := M) l T).ContinuousAction := by
  intro U S z
  let _ := (U.coeff.comp l).toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[R] T.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[R] T.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[R] T.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[R] T.obj)
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      have h := (S.continuous b).smul
        (continuous_const (y := (1 : U.test.carrier) ⊗ₜ[R] t))
      refine h.congr fun a ↦ ?_
      calc
        _ = (S.act a).φ.toRingHom b ⊗ₜ[R] t := by
          exact (TensorProduct.smul_tmul' _ (1 : U.test.carrier) t).trans
            (congrArg (fun s ↦ s ⊗ₜ[R] t) (mul_one _))
        _ = _ := (constantFamily_pull_tmul l T (S.act a) b t).symm
  | add x y hx hy =>
      exact (hx.add hy).congr fun a ↦ (map_add ((constantFamily l T).pull (S.act a)) x y).symm

@[reducible] private def constantCover {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) : Cover M Q where
  toFamily := constantFamily l T
  descent :=
    { cartesian := constantFamily_cartesian l T
      identity := by
        intro U f _ hφ
        let _ := (U.coeff.comp l).toAlgebra
        apply tensorRingHom_ext
        intro b t
        rw [constantFamily_pull_tmul, hφ]
        rfl
      composition := by
        intro U W Z f h j _ hφ
        let _ := (U.coeff.comp l).toAlgebra
        let _ := (W.coeff.comp l).toAlgebra
        let _ := (Z.coeff.comp l).toAlgebra
        apply tensorRingHom_ext
        intro b t
        rw [RingHom.comp_apply, constantFamily_pull_tmul, constantFamily_pull_tmul,
          constantFamily_pull_tmul, hφ]
        rfl
      continuous := constantFamily_continuous l T }

@[reducible] private def constantCoverConstants (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) :
    Constants l T (constantCover (M := M) l T) where
  inc U :=
    letI := (U.coeff.comp l).toAlgebra
    includeRight.toRingHom
  baseChange U := by
    let _ := (U.coeff.comp l).toAlgebra
    exact ⟨AlgEquiv.refl, fun _ ↦ rfl⟩
  natural := by
    intro U W f
    let _ := (W.coeff.comp l).toAlgebra
    apply RingHom.ext
    intro t
    exact (constantFamily_pull_tmul l T f 1 t).trans
      (congrArg (fun b ↦ b ⊗ₜ[L] t) (map_one f.φ.toRingHom))

end ConstantCover

/-- Coefficient extension produces a cover with the stated base change on every test. -/
theorem constants_exist (M : IntegralModel c) (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) :
    ∃ Y : Cover M Q, Nonempty (Constants l T Y) :=
  ⟨constantCover l T, ⟨constantCoverConstants l T⟩⟩

/-- Evaluate a section at a sheet of a geometric fibre. -/
@[expose] def Point.value (p : Point M Q) (Y : Cover M Q) (x : p.fiber.obj Y)
    (b : (Y.alg p.x).obj) : p.Ω :=
  (show (Y.alg p.x).obj →ₐ[p.x.test.carrier] p.Ω from x) b

/-- Paper: Complete Theorem IV.1.6.3.1, pp. 391–393. The coefficient
projection is specified by how it permutes *each embedding* of *each*
finite étale algebra, relative to the prescribed algebraic closure. -/
@[expose] def OnConstants (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω)
    (r : Aut p.fiber →ₜ* Gal(AlgebraicClosure L / L)) : Prop :=
  j.comp (algebraMap L (AlgebraicClosure L)) =
    (algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l) ∧
  ∀ (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (s : Constants l T Y)
    (σ : Aut p.fiber) (x : p.fiber.obj Y) (t : T.obj) (b : AlgebraicClosure L),
    p.value Y x (s.inc p.x t) = j b →
      p.value Y (σ.asIso.hom.app Y x) (s.inc p.x t) = j (r σ b)

section CoefficientProjection

open Algebra.TensorProduct CategoryTheory.PreGaloisCategory FintypeCatDiscrete

private theorem cartesian_algebraMap {U W : X M Q.base} (Y : Cover M Q)
    (f : Arrow Q U W) (a : U.test.carrier) :
    Y.pull f (algebraMap _ _ a) = algebraMap W.test.carrier (Y.alg W).obj (f.φ.toRingHom a) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  rw [← he]
  calc
    _ = e ((a • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one a)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (f.φ.toRingHom a)

private def tensorCoverMap {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) (Y : Cover M Q)
    (i : ∀ U : X M Q.base, T.obj →+* (Y.alg U).obj)
    (hbase : ∀ U, (i U).comp (algebraMap R T.obj) =
      (algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l))
    (hnat : ∀ {U W} (f : Arrow Q U W), (Y.pull f).comp (i U) = i W) :
    Y ⟶ constantCover l T where
  app U :=
    letI := (U.coeff.comp l).toAlgebra
    letI := ((algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l)).toAlgebra
    letI : IsScalarTower R U.test.carrier (Y.alg U).obj := .of_algebraMap_eq' rfl
    let i' : T.obj →ₐ[R] (Y.alg U).obj :=
      { toRingHom := i U
        commutes' := fun a ↦ DFunLike.congr_fun (hbase U) a }
    lift (Algebra.ofId U.test.carrier (Y.alg U).obj) i' (fun _ _ ↦ .all _ _)
  natural {U W} f z := by
    let _ := (U.coeff.comp l).toAlgebra
    let _ := (W.coeff.comp l).toAlgebra
    let _ := ((algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l)).toAlgebra
    let _ := ((algebraMap W.test.carrier (Y.alg W).obj).comp (W.coeff.comp l)).toAlgebra
    let _ : IsScalarTower R U.test.carrier (Y.alg U).obj := .of_algebraMap_eq' rfl
    let _ : IsScalarTower R W.test.carrier (Y.alg W).obj := .of_algebraMap_eq' rfl
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
        rw [constantFamily_pull_tmul, lift_tmul, lift_tmul, map_mul]
        exact congrArg₂ (· * ·) (cartesian_algebraMap Y f a).symm
          (DFunLike.congr_fun (hnat f) t).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorCoverMap_inc {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) (Y : Cover M Q) (i) (hbase) (hnat)
    (U : X M Q.base) (t : T.obj) :
    letI := (U.coeff.comp l).toAlgebra
    (tensorCoverMap l T Y i hbase hnat).app U (1 ⊗ₜ[R] t) = i U t := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := ((algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l)).toAlgebra
  let _ : IsScalarTower R U.test.carrier (Y.alg U).obj := .of_algebraMap_eq' rfl
  dsimp only [tensorCoverMap]
  rw [lift_tmul, map_one, one_mul]
  rfl

private theorem constants_algebraMap (l : L →+* Q.base.R) {T : CommAlgCat.FiniteEtale.{u} L}
    {Y : Cover M Q} (s : Constants l T Y) (U : X M Q.base) :
    (s.inc U).comp (algebraMap L T.obj) =
      (algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l) := by
  let _ := (U.coeff.comp l).toAlgebra
  obtain ⟨e, he⟩ := s.baseChange U
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply, ← he, ← Algebra.TensorProduct.algebraMap_apply',
    Algebra.TensorProduct.algebraMap_apply]
  exact e.commutes ((U.coeff.comp l) a)

private def constantCoverFunctor (l : L →+* Q.base.R) :
    (CommAlgCat.FiniteEtale.{u} L)ᵒᵖ ⥤ Cover M Q where
  obj T := constantCover l T.unop
  map {T S} f :=
    { app U :=
        letI := (U.coeff.comp l).toAlgebra
        Algebra.TensorProduct.map (AlgHom.id _ _) f.unop.hom.hom
      natural := by
        intro U W a z
        let _ := (U.coeff.comp l).toAlgebra
        let _ := (W.coeff.comp l).toAlgebra
        induction z using TensorProduct.inductionOn with
        | tmul b t =>
            simp only [mapRingHom_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              RingHom.id_apply]
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy] }
  map_id T := by
    apply Cover.Hom.ext
    funext U
    let _ := (U.coeff.comp l).toAlgebra
    apply AlgHom.toRingHom_injective
    apply tensorRingHom_ext
    intro a t
    exact Algebra.TensorProduct.map_tmul _ _ a t
  map_comp {T S B} f g := by
    apply Cover.Hom.ext
    funext U
    let _ := (U.coeff.comp l).toAlgebra
    apply AlgHom.toRingHom_injective
    apply tensorRingHom_ext
    intro a t
    simp only [RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

private def restrictAut {C : Type*} {B : Type*} [Category C] [Category B]
    (P : B ⥤ C) (Φ : C ⥤ FintypeCat.{u}) : Aut Φ →ₜ* Aut (P ⋙ Φ) where
  toMonoidHom := ((Functor.whiskeringLeft _ _ _).obj P).mapAut Φ
  continuous_toFun := continuous_mapAut_whiskeringLeft P Φ

private theorem restrictAut_app {C : Type*} {B : Type*} [Category C] [Category B]
    (P : B ⥤ C) (Φ : C ⥤ FintypeCat.{u}) (σ : Aut Φ) (T : B) :
    (restrictAut P Φ σ).asIso.hom.app T = σ.asIso.hom.app (P.obj T) :=
  Functor.mapAut_whiskeringLeft_asIso_hom_app P Φ σ T

private theorem restrictAut_bijective {C : Type*} {B : Type*} [Category C] [Category B]
    (P : B ⥤ C) [P.IsEquivalence] (Φ : C ⥤ FintypeCat.{u}) :
    Function.Bijective (restrictAut P Φ) :=
  P.asEquivalence.symm.toAdjunction.mapAut_whiskeringLeft_bijective Φ

private theorem closureComp_bijective {Ω : Type u} [Field Ω] [Algebra L Ω]
    (j : AlgebraicClosure L →ₐ[L] Ω) (T : CommAlgCat.FiniteEtale.{u} L) :
    Function.Bijective (fun f : T.obj →ₐ[L] AlgebraicClosure L ↦ j.comp f) := by
  refine ⟨fun f g h ↦ AlgHom.ext fun t ↦ j.injective (DFunLike.congr_fun h t), ?_⟩
  intro f
  let e : AlgebraicClosure L ≃ₐ[L] j.fieldRange := AlgEquiv.ofInjectiveField j
  have hmem (t : T.obj) : f t ∈ j.fieldRange := by
    have hintegral : IsIntegral L (f t) := (Algebra.IsIntegral.isIntegral t).map f
    apply hintegral.mem_intermediateField_of_minpoly_splits
    have he : e.toRingHom.comp (algebraMap L (AlgebraicClosure L)) =
        algebraMap L j.fieldRange := e.toAlgHom.comp_algebraMap
    rw [← he, ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map e.toRingHom
  let g := f.codRestrict j.fieldRange.toSubalgebra hmem
  refine ⟨e.symm.toAlgHom.comp g, AlgHom.ext fun t ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g t))

private def coefficientSheets (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω)
    (hj : j.comp (algebraMap L (AlgebraicClosure L)) =
      (algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l))
    (T : CommAlgCat.FiniteEtale.{u} L) :
    (T.obj →ₐ[L] AlgebraicClosure L) ≃ p.fiber.obj (constantCover l T) :=
  letI := (p.x.coeff.comp l).toAlgebra
  letI := ((algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l)).toAlgebra
  letI : IsScalarTower L p.x.test.carrier p.Ω := .of_algebraMap_eq' rfl
  let j' : AlgebraicClosure L →ₐ[L] p.Ω :=
    { toRingHom := j
      commutes' := fun a ↦ DFunLike.congr_fun hj a }
  (Equiv.ofBijective _ (closureComp_bijective j' T)).trans
    (liftEquivRight L p.x.test.carrier T.obj p.Ω)

private theorem coefficientSheets_tmul (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω) (hj) (T : CommAlgCat.FiniteEtale.{u} L)
    (f : T.obj →ₐ[L] AlgebraicClosure L) (a : p.x.test.carrier) (t : T.obj) :
    letI := (p.x.coeff.comp l).toAlgebra
    p.value (constantCover l T) (coefficientSheets p l j hj T f) (a ⊗ₜ[L] t) =
      algebraMap p.x.test.carrier p.Ω a * j (f t) := by
  let _ := (p.x.coeff.comp l).toAlgebra
  let _ := ((algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l)).toAlgebra
  let _ : IsScalarTower L p.x.test.carrier p.Ω := .of_algebraMap_eq' rfl
  exact lift_tmul _ _ (fun _ _ ↦ .all _ _) _ _

private theorem coefficientSheets_inc (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω) (hj) (T : CommAlgCat.FiniteEtale.{u} L)
    (f : T.obj →ₐ[L] AlgebraicClosure L) (t : T.obj) :
    p.value (constantCover l T) (coefficientSheets p l j hj T f)
      ((constantCoverConstants l T).inc p.x t) = j (f t) := by
  exact (coefficientSheets_tmul p l j hj T f 1 t).trans
    (by rw [map_one, one_mul])

private theorem point_value_map (p : Point M Q) {Y Z : Cover M Q}
    (f : Y ⟶ Z) (x : p.fiber.obj Y) (b : (Z.alg p.x).obj) :
    p.value Z (p.fiber.map f x) b = p.value Y x (f.app p.x b) := rfl

@[reducible] private def coefficientGalFiber (L : Type u) [Field L] :
    (CommAlgCat.FiniteEtale.{u} L)ᵒᵖ ⥤ FintypeCat.{u} :=
  galoisFiber L (AlgebraicClosure L) ⋙
    forget₂ (ContAction FintypeCat.{u} Gal(AlgebraicClosure L / L)) FintypeCat.{u}

private def coefficientFiberIso (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω)
    (hj : j.comp (algebraMap L (AlgebraicClosure L)) =
      (algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l)) :
    coefficientGalFiber L ≅ constantCoverFunctor l ⋙ p.fiber :=
  NatIso.ofComponents
    (fun T ↦ FintypeCat.equivEquivIso (coefficientSheets p l j hj T.unop))
    (fun {T S} f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      let χ : T.unop.obj →ₐ[L] AlgebraicClosure L := x
      let _ := (p.x.coeff.comp l).toAlgebra
      refine AlgHom.toRingHom_injective (tensorRingHom_ext fun a t ↦ ?_)
      change p.value (constantCover l S.unop)
          (coefficientSheets p l j hj S.unop (χ.comp f.unop.hom.hom)) (a ⊗ₜ[L] t) =
        p.value (constantCover l S.unop)
          (p.fiber.map ((constantCoverFunctor l).map f) (coefficientSheets p l j hj T.unop χ))
          (a ⊗ₜ[L] t)
      have hm : ((constantCoverFunctor (M := M) l).map f).app p.x (a ⊗ₜ[L] t) =
          a ⊗ₜ[L] f.unop.hom.hom t := Algebra.TensorProduct.map_tmul _ _ _ _
      have hmap := point_value_map p ((constantCoverFunctor l).map f)
        (coefficientSheets p l j hj T.unop χ) (a ⊗ₜ[L] t)
      refine Eq.trans ?_ hmap.symm
      rw [hm]
      exact (coefficientSheets_tmul p l j hj S.unop (χ.comp f.unop.hom.hom) a t).trans
        (coefficientSheets_tmul p l j hj T.unop χ a (f.unop.hom.hom t)).symm)

private def coefficientGaloisEquiv (L : Type u) [Field L] [PerfectField L] :
    Gal(AlgebraicClosure L / L) ≃ₜ* Aut (coefficientGalFiber L) :=
  let G := Gal(AlgebraicClosure L / L)
  letI : T2Space G := krullTopology_t2
  let Φ := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  let P := galoisFiber L (AlgebraicClosure L)
  let e := toAutContinuousMulEquiv Φ G
  let r := restrictAut P Φ
  e.trans (ContinuousMulEquiv.ofBijectiveOfCompact r r.continuous (restrictAut_bijective P Φ))

private theorem coefficientGaloisEquiv_app [PerfectField L]
    (σ : Gal(AlgebraicClosure L / L)) (T : CommAlgCat.FiniteEtale.{u} L)
    (x : T.obj →ₐ[L] AlgebraicClosure L) (t : T.obj) :
    (show T.obj →ₐ[L] AlgebraicClosure L from
      ((coefficientGaloisEquiv L σ).asIso.hom.app (op T)) x) t = σ (x t) := by
  let P := galoisFiber L (AlgebraicClosure L)
  let Φ := forget₂ (ContAction FintypeCat.{u} Gal(AlgebraicClosure L / L)) FintypeCat.{u}
  let _ : T2Space Gal(AlgebraicClosure L / L) := krullTopology_t2
  simp only [coefficientGaloisEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact]
  rw [restrictAut_app, toAutContinuousMulEquiv_apply]
  exact (congrArg (fun y : Φ.obj (P.obj (op T)) ↦
    (show T.obj →ₐ[L] AlgebraicClosure L from y) t)
      (toAut_hom_app_apply Φ σ (X := P.obj (op T)) x)).trans
    (AlgEquiv.smul_algHom_apply σ x t)

private theorem conjugated_action {C : Type*} {B : Type*} [Category C] [Category B]
    (P : B ⥤ C) {Φ : B ⥤ FintypeCat.{u}} {Ψ : C ⥤ FintypeCat.{u}}
    (e : Φ ≅ P ⋙ Ψ) (σ : Aut Ψ) (τ : Aut Φ)
    (h : e.continuousConjAut τ = restrictAut P Ψ σ) (T : B) (x : Φ.obj T) :
    σ.asIso.hom.app (P.obj T) (e.hom.app T x) = e.hom.app T (τ.asIso.hom.app T x) := by
  have happ := congrArg (fun z ↦ z.asIso.hom.app T) h
  rw [restrictAut_app, Iso.continuousConjAut_apply, Iso.conjAut_apply] at happ
  have hx := ConcreteCategory.congr_hom happ (e.hom.app T x)
  have hxinv : e.inv.app T (e.hom.app T x) = x :=
    ConcreteCategory.congr_hom (e.hom_inv_id_app T) x
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, FintypeCat.comp_apply, hxinv] using
    hx.symm

private theorem existsUnique_coefficientProjection [PerfectField L]
    (p : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* p.Ω)
    (hj : j.comp (algebraMap L (AlgebraicClosure L)) =
      (algebraMap p.x.test.carrier p.Ω).comp (p.x.coeff.comp l)) :
    ∃! r, OnConstants p l j r := by
  let e := coefficientFiberIso p l j hj
  let g := coefficientGaloisEquiv L
  let a := restrictAut (constantCoverFunctor l) p.fiber
  let r := (g.symm.toContinuousMonoidHom.comp e.continuousConjAut.symm.toContinuousMonoidHom).comp a
  have hr (σ : Aut p.fiber) : e.continuousConjAut (g (r σ)) = a σ := by
    exact (congrArg e.continuousConjAut (g.apply_symm_apply _)).trans
      (e.continuousConjAut.apply_symm_apply _)
  have hcanon (σ : Aut p.fiber) (T : CommAlgCat.FiniteEtale.{u} L)
      (x : T.obj →ₐ[L] AlgebraicClosure L) (t : T.obj) :
      let Y := constantCover (M := M) l T
      let s := constantCoverConstants (M := M) l T
      p.value Y (σ.asIso.hom.app Y (coefficientSheets p l j hj T x)) (s.inc p.x t) =
        j (r σ (x t)) := by
    have hx := conjugated_action (constantCoverFunctor l) e σ (g (r σ)) (hr σ) (op T) x
    refine (congrArg (fun z ↦ p.value (constantCover l T) z
      ((constantCoverConstants l T).inc p.x t)) hx).trans ?_
    exact (coefficientSheets_inc p l j hj T _ t).trans
      (congrArg j (coefficientGaloisEquiv_app (r σ) T x t))
  have hspec : OnConstants p l j r := by
    refine ⟨hj, ?_⟩
    intro T Y s σ x t b hb
    let f : Y ⟶ constantCover l T :=
      tensorCoverMap l T Y s.inc (constants_algebraMap l s) s.natural
    obtain ⟨y, hy⟩ := (coefficientSheets p l j hj T).surjective (p.fiber.map f x)
    have hinc : f.app p.x ((constantCoverConstants l T).inc p.x t) = s.inc p.x t :=
      tensorCoverMap_inc l T Y s.inc (constants_algebraMap l s) s.natural p.x t
    have hvalue (z : p.fiber.obj Y) :
        p.value (constantCover l T) (p.fiber.map f z) ((constantCoverConstants l T).inc p.x t) =
          p.value Y z (s.inc p.x t) :=
      (point_value_map p f z _).trans (congrArg (p.value Y z) hinc)
    have hyt : y t = b := j.injective
      ((coefficientSheets_inc p l j hj T y t).symm.trans ((congrArg
        (fun z ↦ p.value (constantCover l T) z ((constantCoverConstants l T).inc p.x t)) hy).trans
          ((hvalue x).trans hb)))
    have hn := ConcreteCategory.congr_hom (σ.asIso.hom.naturality f) x
    simp only [FintypeCat.comp_apply] at hn
    rw [← hvalue, ← hn, ← hy, ← hyt]
    exact hcanon σ T y t
  refine ⟨r, hspec, fun r' hr' ↦ ContinuousMonoidHom.ext fun σ ↦ AlgEquiv.ext fun b ↦ ?_⟩
  let B := FiniteGaloisIntermediateField.adjoin L ({b} : Set (AlgebraicClosure L))
  let _ : Algebra.Etale L B :=
    ⟨Algebra.FormallyEtale.of_isSeparable L B, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of L B
  let t : B := ⟨b, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
  let x := coefficientSheets p l j hj T B.toIntermediateField.val
  let s := constantCoverConstants (M := M) l T
  have ht := coefficientSheets_inc p l j hj T B.toIntermediateField.val t
  exact j.injective ((hr'.2 T _ s σ x t b ht).symm.trans (hspec.2 T _ s σ x t b ht))

private theorem induced_refl_eq_restrictAut
    {B C : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} C]
    (P : B ⥤ C) (Φ : C ⥤ FintypeCat.{u}) (σ : Aut Φ) :
    induced P (Iso.refl (P ⋙ Φ)) σ = restrictAut P Φ σ := by
  rw [induced_apply]
  apply Aut.ext
  simp only [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rfl

@[reducible] private def unitCover (M : IntegralModel c) (Q : Presentation D) : Cover M Q :=
  constantCover (RingHom.id Q.base.R) (CommAlgCat.FiniteEtale.of Q.base.R Q.base.R)

private def unitSheet (p : Point M Q) : p.fiber.obj (unitCover M Q) :=
  letI := (p.x.coeff.comp (RingHom.id Q.base.R)).toAlgebra
  (Algebra.ofId p.x.test.carrier p.Ω).comp
    (Algebra.TensorProduct.rid Q.base.R p.x.test.carrier p.x.test.carrier).toAlgHom

private theorem unitSheet_unique (p : Point M Q) (x : p.fiber.obj (unitCover M Q)) :
    x = unitSheet p := by
  let _ := (p.x.coeff.comp (RingHom.id Q.base.R)).toAlgebra
  let f : (p.x.test.carrier ⊗[Q.base.R] Q.base.R) →ₐ[p.x.test.carrier] p.Ω := x
  let e := Algebra.TensorProduct.rid Q.base.R p.x.test.carrier p.x.test.carrier
  change f = (Algebra.ofId p.x.test.carrier p.Ω).comp e.toAlgHom
  apply AlgHom.ext
  intro z
  obtain ⟨a, rfl⟩ := e.symm.surjective z
  have h : e.symm a = algebraMap p.x.test.carrier (p.x.test.carrier ⊗[Q.base.R] Q.base.R) a :=
    rid_symm_apply _ _ _
  exact (congrArg f h).trans ((f.commutes a).trans
    (congrArg (algebraMap p.x.test.carrier p.Ω) (e.apply_symm_apply a).symm))

private def constantSection {R : Type u} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) (f : T.obj →+* Q.base.R)
    (hf : f.comp (algebraMap R T.obj) = l) : unitCover M Q ⟶ constantCover l T := by
  let Y := unitCover M Q
  let i (U : X M Q.base) :=
    (algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp f)
  refine tensorCoverMap l T Y i ?_ ?_
  · intro U
    exact congrArg (fun ψ : R →+* Q.base.R ↦
      (algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp ψ)) hf
  · intro U W a
    apply RingHom.ext
    intro t
    exact (cartesian_algebraMap Y a (U.coeff (f t))).trans
      (congrArg (algebraMap W.test.carrier (Y.alg W).obj) (DFunLike.congr_fun a.coeff (f t)))

private theorem constantSection_value {R : Type u} [CommRing R] (p : Point M Q)
    (l : R →+* Q.base.R) (T : CommAlgCat.FiniteEtale.{u} R)
    (f : T.obj →+* Q.base.R) (hf) (t : T.obj) :
    letI := (p.x.coeff.comp l).toAlgebra
    p.value (constantCover l T) (p.fiber.map (constantSection l T f hf) (unitSheet p))
      (1 ⊗ₜ[R] t) = algebraMap p.x.test.carrier p.Ω (p.x.coeff (f t)) := by
  let _ := (p.x.coeff.comp l).toAlgebra
  refine (point_value_map p (constantSection l T f hf) (unitSheet p) _).trans ?_
  have he : (constantSection (M := M) l T f hf).app p.x (1 ⊗ₜ[R] t) =
      algebraMap p.x.test.carrier ((unitCover M Q).alg p.x).obj (p.x.coeff (f t)) := by
    dsimp only [constantSection]
    apply tensorCoverMap_inc
  exact (congrArg (p.value _ (unitSheet p)) he).trans
    ((show ((unitCover M Q).alg p.x).obj →ₐ[p.x.test.carrier] p.Ω from unitSheet p).commutes _)

end CoefficientProjection

section IntegralConstants

open Algebra.TensorProduct

variable {R : Type u} [CommRing R]

private def tensorValue (q : Point M Q) (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) (x : q.fiber.obj (constantCover l T))
    (t : T.obj) : q.Ω :=
  letI := (q.x.coeff.comp l).toAlgebra
  q.value (constantCover l T) x (1 ⊗ₜ[R] t)

private theorem tensorValue_ext (q : Point M Q) (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} R) (x y : q.fiber.obj (constantCover l T))
    (h : ∀ t, tensorValue q l T x t = tensorValue q l T y t) : x = y := by
  let _ := (q.x.coeff.comp l).toAlgebra
  let f : q.x.test.carrier ⊗[R] T.obj →ₐ[q.x.test.carrier] q.Ω := x
  let g : q.x.test.carrier ⊗[R] T.obj →ₐ[q.x.test.carrier] q.Ω := y
  refine AlgHom.toRingHom_injective (ringHom_ext ?_ (RingHom.ext h))
  exact f.comp_algebraMap.trans g.comp_algebraMap.symm

-- Both restrictions of the integral cover carry the original elements of T.
private theorem tensorValue_action (q : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* q.Ω) (r : Aut q.fiber →ₜ* Gal(AlgebraicClosure L / L))
    (hr : OnConstants q l j r) (i : R →+* L) (T : CommAlgCat.FiniteEtale.{u} R)
    (σ : Aut q.fiber) (x : q.fiber.obj (constantCover (l.comp i) T))
    (t : T.obj) (b : AlgebraicClosure L)
    (hb : tensorValue q (l.comp i) T x t = j b) :
    tensorValue q (l.comp i) T (σ.asIso.hom.app _ x) t = j (r σ b) := by
  let _ := i.toAlgebra
  let Y : Cover M Q := constantCover (l.comp i) T
  let S := CommAlgCat.FiniteEtale.of L (L ⊗[R] T.obj)
  let e (U : X M Q.base) :=
    letI := (U.coeff.comp l).toAlgebra
    letI := (U.coeff.comp (l.comp i)).toAlgebra
    letI : IsScalarTower R L U.test.carrier := .of_algebraMap_eq' rfl
    cancelBaseChange R L U.test.carrier U.test.carrier T.obj
  let inc (U : X M Q.base) : S.obj →+* (Y.alg U).obj :=
    letI := (U.coeff.comp l).toAlgebra
    (e U).toRingHom.comp includeRight.toRingHom
  have hi (U : X M Q.base) (a : L) (z : T.obj) :
      letI := (U.coeff.comp (l.comp i)).toAlgebra
      inc U (a ⊗ₜ[R] z) = (U.coeff.comp l) a ⊗ₜ[R] z := by
    let _ := (U.coeff.comp l).toAlgebra
    let _ := (U.coeff.comp (l.comp i)).toAlgebra
    let _ : IsScalarTower R L U.test.carrier := .of_algebraMap_eq' rfl
    exact (cancelBaseChange_tmul R L U.test.carrier _ _ 1 a z).trans
      (congrArg (· ⊗ₜ[R] z) ((Algebra.smul_def a (1 : U.test.carrier)).trans (mul_one _)))
  have hn {U W : X M Q.base} (f : Arrow Q U W) : (Y.pull f).comp (inc U) = inc W := by
    let _ := (U.coeff.comp (l.comp i)).toAlgebra
    let _ := (W.coeff.comp (l.comp i)).toAlgebra
    apply tensorRingHom_ext
    intro a z
    rw [RingHom.comp_apply, hi, hi, constantFamily_pull_tmul]
    exact congrArg (· ⊗ₜ[R] z) (DFunLike.congr_fun f.coeff (l a))
  let s : Constants l S Y := ⟨inc, fun U ↦ ⟨e U, fun _ ↦ rfl⟩, hn⟩
  let _ := (q.x.coeff.comp (l.comp i)).toAlgebra
  have ht : s.inc q.x (1 ⊗ₜ[R] t) = 1 ⊗ₜ[R] t :=
    (hi _ 1 t).trans (congrArg (· ⊗ₜ[R] t) (map_one _))
  have h := hr.2 S Y s σ x (1 ⊗ₜ[R] t) b
  rw [ht] at h
  exact h hb

private theorem tensorValue_eqToHom (q : Point M Q) {l l' : R →+* Q.base.R} (hl : l = l')
    (T : CommAlgCat.FiniteEtale.{u} R)
    (h : constantCover (M := M) l T = constantCover l' T)
    (m : constantCover (M := M) l T ⟶ constantCover l' T) (hm : m = eqToHom h)
    (x : q.fiber.obj (constantCover l T)) (t : T.obj) :
    tensorValue q l' T (q.fiber.map m x) t = tensorValue q l T x t := by
  subst m l'
  rfl

end IntegralConstants

section SeparableLift

open Polynomial IsLocalRing

-- Lift a Bézout identity over the residue field to show the derivative is a unit.
private theorem monic_separable_of_separable_residue {R : Type*} [CommRing R] [IsLocalRing R]
    {f : R[X]} (hf : f.Monic) (hsep : (f.map (residue R)).Separable) : f.Separable := by
  rw [separable_iff_isUnit_mk_derivative]
  by_contra hunit
  obtain ⟨J, hJ, hspan⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hunit)
  obtain ⟨a', b', hab⟩ := (separable_def' _).mp hsep
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective _ residue_surjective a'
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective _ residue_surjective b'
  let _ : Module.Finite R (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
  have hunder : (J.under R).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal J
  have hmap : (maximalIdeal R).map (algebraMap R (AdjoinRoot f)) ≤ J := by
    rw [← IsLocalRing.eq_maximalIdeal hunder]
    exact Ideal.map_comap_le
  have hcoeff : a * f + b * derivative f - 1 ∈ (maximalIdeal R).map C := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [← residue_eq_zero_iff, ← coeff_map, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hab, Polynomial.map_one,
      sub_self, coeff_zero]
  have herr : AdjoinRoot.mk f (a * f + b * derivative f - 1) ∈ J := by
    apply hmap
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hcoeff
  simp only [map_sub, map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, zero_add] at herr
  have hder := hspan (Ideal.mem_span_singleton_self (AdjoinRoot.mk f (derivative f)))
  have hone := J.sub_mem (J.mul_mem_left (AdjoinRoot.mk f b) hder) herr
  rw [sub_sub_cancel] at hone
  apply hJ.ne_top
  rwa [Ideal.eq_top_iff_one]

end SeparableLift

section UnramifiedLift

open Polynomial

variable (A : ClosureData D)
local notation "OC" => normedFieldPlus A.C

-- The roots of a monic lift already lie in the algebraic part of the valuation ring.
private theorem integral_splits (i : V →+* (normedFieldPlus A.C).comap A.emb)
    (hi : A.emb.comp (((normedFieldPlus A.C).comap A.emb).subtype.comp i) =
      (normedFieldPlus A.C).subtype.comp A.integers)
    (f : Polynomial V) (hf : f.Monic) : (f.map i).Splits := by
  let R := (normedFieldPlus A.C).comap A.emb
  apply Splits.of_splits_map_of_injective (f := f.map i)
    (i := R.subtype) Subtype.coe_injective
  · rw [map_map]
    exact IsAlgClosed.splits _
  · intro x hx
    refine ⟨⟨x, normedFieldPlus_isIntegrallyClosed A.C (A.emb x) ?_⟩, rfl⟩
    refine ⟨f.map A.integers, hf.map _, ?_⟩
    rw [Algebra.algebraMap_ofSubring, eval₂_map, ← hi, ← eval₂_map, ← eval_map]
    rw [map_map] at hx
    exact (eval_map_apply (p := f.map (R.subtype.comp i)) A.emb x).trans
      ((congrArg A.emb (mem_roots'.mp hx).2).trans (map_zero A.emb))

-- Lift the minimal polynomial and choose a root above b. Keeping the map χ on
-- the entire algebra lets us compare the two generic sheets by extensionality.
private theorem residue_has_finite_etale_lift [PerfectField k] (b : AlgebraicClosure k) :
    ∃ (T : CommAlgCat.FiniteEtale.{u} V) (r : T.obj →+* OC) (χ : T.obj →+* AlgebraicClosure K),
      r.comp (algebraMap V T.obj) = A.integers ∧ (∀ t, A.emb (χ t) = r t) ∧
      ∃ t, A.red (r t) = b := by
  have hb := Algebra.IsIntegral.isIntegral (R := k) b
  obtain ⟨f, hfmap, _, hf⟩ := lifts_and_degree_eq_and_monic
    (map_surjective _ IsLocalRing.residue_surjective (minpoly k b)) (minpoly.monic hb)
  let j := (algebraMap K (AlgebraicClosure K)).comp (D.w.w.adicCompletionIntegers H).subtype
  have hj : A.emb.comp j = (normedFieldPlus A.C).subtype.comp A.integers := by
    rw [← RingHom.comp_assoc, A.extendsK, A.over]
  let R := (normedFieldPlus A.C).comap A.emb
  let e : R →+* OC := (A.emb.comp R.subtype).codRestrict _ fun r ↦ r.property
  let i : V →+* R := j.codRestrict _ fun v ↦ by
    apply Subring.mem_comap.mpr
    have hv : A.emb (j v) = (A.integers v : A.C) := DFunLike.congr_fun hj v
    exact hv.symm ▸ (A.integers v).property
  have hei : e.comp i = A.integers :=
    RingHom.ext fun v ↦ Subtype.ext (DFunLike.congr_fun hj v)
  have hs := integral_splits A i hj f hf
  let ρ := A.red.comp e
  have hred : (f.map i).map ρ = (minpoly k b).map (algebraMap k (AlgebraicClosure k)) := by
    rw [map_map]
    have hρ : ρ.comp i = A.red.comp A.integers :=
      (RingHom.comp_assoc i e A.red).trans (congrArg A.red.comp hei)
    rw [hρ, A.residue, ← map_map, hfmap]
  have hbroot : b ∈ ((f.map i).map ρ).roots := by
    rw [hred, mem_roots ((minpoly.monic hb).map _).ne_zero, IsRoot.def, eval_map_algebraMap,
      minpoly.aeval]
  rw [hs.roots_map_of_ne_zero (by rw [hred]; exact ((minpoly.monic hb).map _).ne_zero)] at hbroot
  obtain ⟨z, hz, hzb⟩ := Multiset.mem_map.mp hbroot
  have hsep : (f.map (IsLocalRing.residue V)).Separable :=
    hfmap ▸ Algebra.IsSeparable.isSeparable k b
  let _ : Algebra.IsStandardEtale V (AdjoinRoot f) :=
    hf.isStandardEtale_adjoinRoot (monic_separable_of_separable_residue hf hsep)
  let _ : Module.Finite V (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
  have hzroot : eval₂ i z f = 0 := (eval_map ..).symm.trans (mem_roots'.mp hz).2
  let v := AdjoinRoot.lift i z hzroot
  refine ⟨CommAlgCat.FiniteEtale.of _ (AdjoinRoot f), e.comp v, R.subtype.comp v,
    ?_, fun _ ↦ rfl, AdjoinRoot.root f, ?_⟩
  · exact (congrArg e.comp (AdjoinRoot.lift_comp_of hzroot)).trans hei
  · exact (congrArg ρ (AdjoinRoot.lift_root hzroot)).trans hzb

-- Apply the Galois element to the whole lift, then use the defining residue action.
private theorem conjugate_lift (σ : GK) (T : CommAlgCat.FiniteEtale.{u} V)
    (r : T.obj →+* OC) (χ : T.obj →+* AlgebraicClosure K)
    (hr : r.comp (algebraMap V T.obj) = A.integers) (hχ : ∀ t, A.emb (χ t) = r t) :
    ∃ r' : T.obj →+* OC, r'.comp (algebraMap V T.obj) = A.integers ∧
      (∀ t, A.emb (σ (χ t)) = r' t) ∧ ∀ t, A.red (r' t) = res A σ (A.red (r t)) := by
  choose z hz hzred using fun t ↦ res_spec A σ (χ t) (r t) (hχ t)
  let r' : T.obj →+* OC := (A.emb.comp (σ.toRingHom.comp χ)).codRestrict _ fun t ↦ by
    exact (hz t).symm ▸ (z t).property
  refine ⟨r', RingHom.ext fun v ↦ Subtype.ext ?_, fun _ ↦ rfl, fun t ↦ ?_⟩
  · have hv : χ (algebraMap V T.obj v) = algebraMap K (AlgebraicClosure K) v := by
      apply A.emb.injective
      exact (hχ _).trans ((congrArg Subtype.val (DFunLike.congr_fun hr v)).trans
        ((DFunLike.congr_fun A.over v).trans (DFunLike.congr_fun A.extendsK (v : K)).symm))
    exact (congrArg A.emb ((congrArg σ hv).trans (σ.commutes _))).trans
      ((DFunLike.congr_fun A.extendsK (v : K)).trans (DFunLike.congr_fun A.over v).symm)
  · exact (congrArg A.red (Subtype.ext (hz t) : r' t = z t)).trans (hzred t)

end UnramifiedLift

namespace Points

variable {A : ClosureData D} (p : Points M A)

/-- The geometric generic point includes the specified algebraic closure of K. -/
@[expose] def genericEmbedding : AlgebraicClosure K →+* p.pc.Ω :=
  (algebraMap p.pc.x.test.carrier p.pc.Ω).comp (p.pc.x.coeff.comp A.emb)

/-- The geometric special point includes the specified algebraic closure of k. -/
@[expose] def specialEmbedding : AlgebraicClosure k →+* p.pb.Ω :=
  (algebraMap p.pb.x.test.carrier p.pb.Ω).comp p.pb.x.coeff

/-- The actions on generic coefficient covers determine one continuous projection. -/
theorem existsUnique_genericProjection :
    ∃! r : Aut p.η →ₜ* GK,
      OnConstants (p.pc.over (cToη A)) (RingHom.id K) p.genericEmbedding r := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  refine existsUnique_coefficientProjection (p.pc.over (cToη A)) (RingHom.id K)
    p.genericEmbedding ?_
  apply RingHom.ext
  intro b
  exact congrArg (fun x ↦ algebraMap p.pc.x.test.carrier p.pc.Ω (p.pc.x.coeff x))
    (DFunLike.congr_fun A.extendsK b)

/-- Paper: Complete IV.1.6.3, p. 391. The projection induced by the
coefficient field K, even when K and E agree. -/
def genericProjection : Aut p.η →ₜ* GK :=
  p.existsUnique_genericProjection.exists.choose

/-- The chosen generic projection acts as prescribed on every coefficient algebra. -/
theorem genericProjection_spec :
    OnConstants (p.pc.over (cToη A)) (RingHom.id K) p.genericEmbedding p.genericProjection :=
  p.existsUnique_genericProjection.exists.choose_spec

/-- The actions on special coefficient covers determine one continuous projection. -/
theorem existsUnique_specialProjection :
    ∃! r : Aut p.s →ₜ* Gk,
      OnConstants (p.pb.over (barToS D)) (RingHom.id k) p.specialEmbedding r := by
  let _ : Finite k :=
    Finite.of_equiv _ (@HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers
      (𝓞 H) _ _ H _ _ _ D.w.w).toEquiv
  exact existsUnique_coefficientProjection (p.pb.over (barToS D)) (RingHom.id k)
    p.specialEmbedding rfl

/-- Paper: Complete IV.1.6.3, p. 393. The second projection on the closed
fibre is the action on constants, with no choice of sign for a lift of Frobenius. -/
def specialProjection : Aut p.s →ₜ* Gk :=
  p.existsUnique_specialProjection.exists.choose

/-- The chosen special projection acts as prescribed on every coefficient algebra. -/
theorem specialProjection_spec :
    OnConstants (p.pb.over (barToS D)) (RingHom.id k) p.specialEmbedding p.specialProjection :=
  p.existsUnique_specialProjection.exists.choose_spec

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The actual closed-fibre
inclusion induces an isomorphism. -/
theorem fromS_bijective : Function.Bijective p.fromS := by
  let _ := germs D M
  have h : (p.fromS : Aut p.s → Aut p.integralFiber) =
      restrictAut ((sToV D).restrict M) p.s :=
    funext (induced_refl_eq_restrictAut ((sToV D).restrict M) p.s)
  rw [h]
  exact restrictAut_bijective ((sToV D).restrict M) p.s

/-- The topological isomorphism from the special to the integral quotient. -/
@[expose] def specialIso : Aut p.s ≃ₜ* Aut p.integralFiber :=
  ContinuousMulEquiv.ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective

/-- Paper: Complete IV.1.6.3, p. 393. The coefficient map over V is read
on the closed fibre using (IV.1.6.3.5). -/
@[expose] def integralProjection : Aut p.integralFiber →ₜ* Gk :=
  p.specialProjection.comp p.specialIso.symm.toContinuousMonoidHom

section SheetTransport

local notation "OC" => normedFieldPlus A.C

-- Naturality at the section over 𝓞_C identifies the marked sheets.
private theorem path_section (T : CommAlgCat.FiniteEtale.{u} V) (r : T.obj →+* OC)
    (hr : r.comp (algebraMap V T.obj) = A.integers) :
    let f := constantSection (M := M) (Q := ZOC A) A.integers T r hr
    let s := p.pb.over (barToOC A)
    let q := p.pc.over (cToOC A)
    p.path.hom.app (constantCover A.integers T) (s.fiber.map f (unitSheet s)) =
      q.fiber.map f (unitSheet q) := by
  intro f s q
  have h := ConcreteCategory.congr_hom (p.path.hom.naturality f) (unitSheet s)
  exact h.trans (congrArg (q.fiber.map f) (unitSheet_unique q _))

-- Evaluate the section after each of the two coefficient squares in integralPath.
private theorem matched_sheets (T : CommAlgCat.FiniteEtale.{u} V) (r : T.obj →+* OC)
    (hr : r.comp (algebraMap V T.obj) = A.integers) :
    let Y : Cover M (Z D) := constantCover (RingHom.id V) T
    ∃ y : p.integralFiber.obj Y,
      (∀ t, tensorValue (p.pb.over (barToS D)) (IsLocalRing.residue V) T y t =
        p.specialEmbedding (A.red (r t))) ∧
      ∀ t, tensorValue (p.pc.over (cToη A)) (D.w.w.adicCompletionIntegers H).subtype T
        (p.integralPath.hom.app Y y) t =
          algebraMap p.pc.x.test.carrier p.pc.Ω (p.pc.x.coeff (r t : A.C)) := by
  intro Y
  let f := constantSection (M := M) (Q := ZOC A) A.integers T r hr
  let s := p.pb.over (barToOC A)
  let q := p.pc.over (cToOC A)
  let u := s.fiber.map f (unitSheet s)
  let v := q.fiber.map f (unitSheet q)
  let a := Functor.isoWhiskerRight (eqToIso (special_square A M)) p.pb.fiber
  let d := Functor.isoWhiskerRight (eqToIso (generic_square A M).symm) p.pc.fiber
  let y := a.inv.app Y u
  have hy : a.hom.app Y y = u := ConcreteCategory.congr_hom (a.inv_hom_id_app Y) u
  have hx : p.integralPath.hom.app Y y = d.hom.app Y v :=
    congrArg (d.hom.app Y) ((congrArg (p.path.hom.app (((ocToV A).restrict M).obj Y))
      hy).trans (p.path_section T r hr))
  refine ⟨y, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hm := eqToHom_app (special_square A M).symm Y
    have h := tensorValue_eqToHom p.pb A.residue T
      (Functor.congr_obj (special_square A M).symm Y) _ hm u t
    exact h.trans (constantSection_value s A.integers T r hr t)
  · rw [hx]
    have hm := eqToHom_app (generic_square A M).symm Y
    have h := tensorValue_eqToHom p.pc A.over T
      (Functor.congr_obj (generic_square A M).symm Y) _ hm v t
    exact h.trans (constantSection_value q A.integers T r hr t)

private theorem special_action_of_generic (γ : Aut p.η) (Y : Cover M (Z D))
    (y y' : p.integralFiber.obj Y)
    (h : γ.asIso.hom.app (((ηToV D).restrict M).obj Y) (p.integralPath.hom.app Y y) =
      p.integralPath.hom.app Y y') :
    (p.specialIso.symm (p.fromη γ)).asIso.hom.app (((sToV D).restrict M).obj Y) y = y' := by
  let τ := p.specialIso.symm (p.fromη γ)
  have hfrom : p.specialIso τ = p.fromS τ :=
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous
      p.fromS_bijective) τ
  have hτ : restrictAut ((sToV D).restrict M) p.s τ = p.fromη γ :=
    (induced_refl_eq_restrictAut ((sToV D).restrict M) p.s τ).symm.trans
      (hfrom.symm.trans (p.specialIso.apply_symm_apply (p.fromη γ)))
  have ha : (p.fromη γ).asIso.hom.app Y y = y' := by
    rw [fromη, induced_apply]
    exact (congrArg (p.integralPath.inv.app Y) h).trans
      (ConcreteCategory.congr_hom (p.integralPath.hom_inv_id_app Y) y')
  rw [← hτ, restrictAut_app] at ha
  exact ha

end SheetTransport

/-- Paper: Complete Theorem IV.1.6.3.1, p. 392. On the coefficient factor the generic open
induces reduction. -/
theorem coefficient_residue (γ : Aut p.η) :
    p.integralProjection (p.fromη γ) = res A (p.genericProjection γ) := by
  let _ : Finite k :=
    Finite.of_equiv _ (@HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers
      (𝓞 H) _ _ H _ _ _ D.w.w).toEquiv
  apply AlgEquiv.ext
  intro b
  obtain ⟨T, r, χ, hr, hχ, t, rfl⟩ := residue_has_finite_etale_lift A b
  obtain ⟨r', hr', hχ', hred⟩ := conjugate_lift A (p.genericProjection γ) T r χ hr hχ
  obtain ⟨y, hy, hx⟩ := p.matched_sheets T r hr
  obtain ⟨y', hy', hx'⟩ := p.matched_sheets T r' hr'
  let Y : Cover M (Z D) := constantCover (RingHom.id V) T
  let q := p.pc.over (cToη A)
  let i := (D.w.w.adicCompletionIntegers H).subtype
  let j := (algebraMap p.pc.x.test.carrier p.pc.Ω).comp p.pc.x.coeff
  have hγ : γ.asIso.hom.app (((ηToV D).restrict M).obj Y) (p.integralPath.hom.app Y y) =
      p.integralPath.hom.app Y y' := by
    refine tensorValue_ext q i T _ _ fun a ↦ ?_
    have ha : tensorValue q i T (p.integralPath.hom.app Y y) a = p.genericEmbedding (χ a) :=
      (hx a).trans (congrArg j (hχ a).symm)
    exact (tensorValue_action q (RingHom.id K) p.genericEmbedding p.genericProjection
      p.genericProjection_spec i T γ _ a (χ a) ha).trans
        ((congrArg j (hχ' a)).trans (hx' a).symm)
  have hτ := p.special_action_of_generic γ Y y y' hγ
  let s := p.pb.over (barToS D)
  have ht := tensorValue_action s (RingHom.id k) p.specialEmbedding p.specialProjection
    p.specialProjection_spec (IsLocalRing.residue V) T (p.specialIso.symm (p.fromη γ)) y t
    (A.red (r t)) (hy t)
  have he := congrArg (fun z ↦ tensorValue s (IsLocalRing.residue V) T z t) hτ
  exact (p.specialEmbedding.injective (ht.symm.trans (he.trans (hy' t)))).trans (hred t)

/-- Paper: Complete Theorem IV.1.6.3.1, p. 392. The geometric group acts trivially on generic
constants. -/
theorem geometric_coefficients (γ : Aut p.pc.fiber) :
    p.genericProjection (p.fromC γ) = 1 := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  apply AlgEquiv.ext
  intro b
  let B := FiniteGaloisIntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))
  let _ : Algebra.Etale K B :=
    ⟨Algebra.FormallyEtale.of_isSeparable K B, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of K B
  let t : B := ⟨b, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
  let Y : Cover M (Zη D) := constantCover (RingHom.id K) T
  let s : Constants (RingHom.id K) T Y := constantCoverConstants _ _
  let P := (cToη A).restrict M
  let l : K →+* (ZC A).base.R := (cToη A).coeff.hom.comp (RingHom.id K)
  let a : T.obj →+* A.C := A.emb.comp B.toIntermediateField.val.toRingHom
  have ha : a.comp (algebraMap K T.obj) = l :=
    (congrArg A.emb.comp B.toIntermediateField.val.comp_algebraMap).trans A.extendsK
  let f : unitCover M (ZC A) ⟶ P.obj Y := constantSection (M := M) (Q := ZC A) l T a ha
  let x : p.η.obj Y := p.pc.fiber.map f (unitSheet p.pc)
  let q := p.pc.over (cToη A)
  have hx : q.value Y x (s.inc q.x t) = p.genericEmbedding b :=
    constantSection_value p.pc l T a ha t
  have hfix : (p.fromC γ).asIso.hom.app Y x = x := by
    have hC : p.fromC γ = restrictAut P p.pc.fiber γ :=
      induced_refl_eq_restrictAut P p.pc.fiber γ
    rw [hC, restrictAut_app]
    have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality f) (unitSheet p.pc)
    refine hn.trans ?_
    exact congrArg (p.pc.fiber.map f) (unitSheet_unique p.pc _)
  have he := p.genericProjection_spec.2 T Y s (p.fromC γ) x t b hx
  exact p.genericEmbedding.injective (he.symm.trans ((congrArg (q.value Y · (s.inc q.x t))
    hfix).trans hx))

end Points

end Masullo.PartIV.Chapter1.LocalCompletion
