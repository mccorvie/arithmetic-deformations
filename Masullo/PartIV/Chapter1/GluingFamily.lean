module

public import Masullo.PartIV.Chapter1.LocalCharts
import Masullo.PartIV.Chapter1.GluingFamily_Imports

/-! Complete IV.1.5.1 (2026-12-13), the scheme J and extension on a tail (pp. 387–388). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

namespace HorizontalComparison.Normalization

variable (P : C.Normalization) (U : TestOverX M)

/-- Paper: Complete IV.1.5.1, p. 387. Coordinate algebra of J = Isom(Y, P_B) over U.
The first equivalence represents the functor on *all* algebras. On analytic tests
the second uses the cover's base-change maps, as checked on pure tensors. -/
structure IsomScheme where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  classify : ∀ (S : Type u) [CommRing S] [Algebra U.test.carrier S],
    letI := U.test.algebraMapB.toAlgebra
    (alg.obj →ₐ[U.test.carrier] S) ≃
      ((S ⊗[U.test.carrier] (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj)) ≃ₐ[S]
        (S ⊗[U.test.carrier] (C.Y.cover.alg U).obj))
  natural : ∀ {S T : Type u} [CommRing S] [CommRing T]
    [Algebra U.test.carrier S] [Algebra U.test.carrier T]
    (φ : S →ₐ[U.test.carrier] T) (x : alg.obj →ₐ[U.test.carrier] S) (s : P.P.V.unop.obj),
    letI := U.test.algebraMapB.toAlgebra
    Algebra.TensorProduct.map φ (AlgHom.id _ (C.Y.cover.alg U).obj)
        (classify S x (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s))) =
      classify T (φ.comp x) (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s))
  points : ∀ {V : TestOverX M} (φ : U ⟶ V),
    letI := V.test.algebraMapB.toAlgebra
    letI := φ.hom.toRingHom.toAlgebra
    (alg.obj →ₐ[U.test.carrier] V.test.carrier) ≃
      ((V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] (C.Y.cover.alg V).obj)
  points_spec : ∀ {V : TestOverX M} (φ : U ⟶ V),
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI := φ.hom.toRingHom.toAlgebra
    ∀ (x : alg.obj →ₐ[U.test.carrier] V.test.carrier) (s : P.P.V.unop.obj),
      points φ x (1 ⊗ₜ[𝓞 H] s) =
        baseChangeHom M φ (C.Y.cover.pullbackMap φ) (C.Y.cover.pullbackMap_algebraMap φ)
          (classify V.test.carrier x (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s)))

/-- Paper: Complete IV.1.5.1, p. 387. Apply finiteEtale_isom_representable
to the normalized coefficient cover and the given cover. -/
theorem isomScheme_nonempty : Nonempty (P.IsomScheme U) := by
  let R := U.test.carrier
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let B := P.P.V.unop.obj
  let E := (C.Y.cover.alg U).obj
  obtain ⟨I, iC, iA, iF, iE, rep, hrep⟩ :=
    finiteEtale_isom_representable (R := R) (R ⊗[𝓞 H] B) E
  let points {V : TestOverX M} (φ : U ⟶ V) :=
    let S := V.test.carrier
    letI : Algebra (𝓞 H) S := V.test.algebraMapB.toAlgebra
    letI : Algebra R S := φ.hom.toRingHom.toAlgebra
    have : IsScalarTower (𝓞 H) R S :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (RingHom.congr_fun φ.hom.commutes a).symm
    (rep S).trans (AlgEquiv.equivCongr
      (Algebra.TensorProduct.cancelBaseChange (𝓞 H) R S S B)
      (AlgEquiv.ofBijective
        (baseChangeHom M φ (C.Y.cover.pullbackMap φ) (C.Y.cover.pullbackMap_algebraMap φ))
        (C.Y.cover.isBaseChange φ)))
  refine ⟨{
    alg := CommAlgCat.FiniteEtale.of R I
    classify := rep
    natural := fun φ x s ↦ hrep φ x (1 ⊗ₜ[𝓞 H] s)
    points := @points
    points_spec := ?_ }⟩
  intro V φ x s
  simp only [points, Equiv.trans_apply, AlgEquiv.equivCongr, Equiv.coe_fn_mk, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, AlgEquiv.ofBijective_apply]
  rfl

/-- Paper: Complete IV.1.5.1, p. 387. Fix a representing scheme on each test. -/
@[expose] def J : P.IsomScheme U := (P.isomScheme_nonempty U).some

/-- Paper: Complete IV.1.5.1, p. 387. The rational point of J at x
corresponding to the prescription of IV.1.4. -/
theorem prescribedPoint_exists {ϖ : U.test.carrier} (x : RankOneSpectrum U.test ϖ ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    letI := x.residueMap.toAlgebra
    ∃! z : (P.J U).alg.obj →ₐ[U.test.carrier] x.CompletedResidueField,
      ∀ e, z e = (((P.J U).points (U.toRankOne x hρ hρ')).symm
        (P.prescribedAt U x hρ hρ')).toFun e := by
  let : Algebra U.test.carrier (U.atRankOne x hρ hρ').test.carrier :=
    (U.toRankOne x hρ hρ').hom.toRingHom.toAlgebra
  let z := ((P.J U).points (U.toRankOne x hρ hρ')).symm (P.prescribedAt U x hρ hρ')
  have hz (a : U.test.carrier) : z (algebraMap U.test.carrier (P.J U).alg.obj a) = x.residueMap a :=
    (z.commutes a).trans (RingHom.congr_fun (x.residueFieldTestHom_toRingHom hρ hρ') a)
  let : Algebra U.test.carrier x.CompletedResidueField := x.residueMap.toAlgebra
  let w : (P.J U).alg.obj →ₐ[U.test.carrier] x.CompletedResidueField :=
    { z.toRingHom with commutes' := hz }
  exact ⟨w, fun _ ↦ rfl, fun _ h ↦ AlgHom.ext h⟩

/-- Paper: Complete IV.1.5.1, p. 387. The prescription as a rational point
over the algebra structure given by the residue map. -/
def prescribedPoint {ϖ : U.test.carrier} (x : RankOneSpectrum U.test ϖ ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :=
  (P.prescribedPoint_exists U x hρ hρ').exists.choose

/-- Paper: Complete IV.1.5.1, p. 387. The representing point decodes to the field prescription. -/
theorem prescribedPoint_spec {ϖ : U.test.carrier} (x : RankOneSpectrum U.test ϖ ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (e : (P.J U).alg.obj) :
    letI := x.residueMap.toAlgebra
    P.prescribedPoint U x hρ hρ' e = (((P.J U).points (U.toRankOne x hρ hρ')).symm
      (P.prescribedAt U x hρ hρ')).toFun e :=
  (P.prescribedPoint_exists U x hρ hρ').exists.choose_spec e

/-- Paper: Complete IV.1.5.1, p. 388. A section of J over a tail of R,
with its reduction fixed by the *same* horizontal comparison C. -/
structure Tail (A : AdmissibleFamily M ρ) where
  start : ℕ
  lift : letI : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail start)) :=
           (tailRingHom A start).toAlgebra
         (P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier] FamilyTestRing (A.tail start)
  boundary :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    letI : Algebra (familyTestObj A).test.carrier (HorizontalField H) :=
      (familyTestToHorizontal A).toRingHom.toAlgebra
    letI : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail start)) :=
      (tailRingHom A start).toAlgebra
    ∃ x : (P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier] HorizontalField H,
      (∀ e, x e = (familyTestToHorizontal (A.tail start)).toRingHom (lift e)) ∧
      ∀ s : P.P.V.unop.obj, (P.J (familyTestObj A)).points (familyTestToHorizontalHom A) x (1 ⊗ₜ[𝓞 H] s) =
        C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)

section

private theorem coeffIso_ext {R S B E : Type*} [CommRing R] [CommRing S] [CommRing B]
    [CommRing E] [Algebra R S] [Algebra R B] [Algebra S E]
    {f g : S ⊗[R] B ≃ₐ[S] E} (h : ∀ b, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro s b
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end

/-- Paper: Complete IV.1.5.1, p. 388. The horizontal identification
of C gives the initial point over R/I, using the generic fibre of P. -/
theorem boundaryPoint_exists (A : AdmissibleFamily M ρ) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    letI := (familyTestToHorizontalHom A).hom.toRingHom.toAlgebra
    ∃! x : (P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier]
        (horizontalTestObj M).test.carrier,
      ∀ s : P.P.V.unop.obj,
        (P.J (familyTestObj A)).points (familyTestToHorizontalHom A) x (1 ⊗ₜ[𝓞 H] s) =
          C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
  let T := HorizontalField H
  let B := P.P.V.unop.obj
  let : Algebra (𝓞 H) T := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let : Algebra (familyTestObj A).test.carrier T :=
    (familyTestToHorizontalHom A).hom.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 H) H T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b := (Algebra.TensorProduct.cancelBaseChange (𝓞 H) H T T B).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) P.generic)
  have hb (s : B) : b (1 ⊗ₜ[𝓞 H] s) = (1 : T) ⊗ₜ[H] P.ι s := by
    simp only [b, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, P.generic_spec]
  let h : T ⊗[H] C.P.V.unop.obj ≃ₐ[T] ((restrictToHorizontal M).obj C.Y).alg.obj :=
    AlgEquiv.ofAlgHom C.e.hom.toAlgHom C.e.inv.toAlgHom
      (congrArg (fun f : (restrictToHorizontal M).obj C.Y ⟶ _ ↦ f.toAlgHom) C.e.hom_inv_id)
      (congrArg (fun f : (horizontalPullback c).obj C.P ⟶ _ ↦ f.toAlgHom) C.e.inv_hom_id)
  let points : ((P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier] T) ≃
      (T ⊗[𝓞 H] B ≃ₐ[T] ((restrictToHorizontal M).obj C.Y).alg.obj) :=
    (P.J (familyTestObj A)).points (familyTestToHorizontalHom A)
  refine existsUnique_of_exists_of_unique ⟨points.symm (b.trans h), fun s ↦ ?_⟩
    (fun x y hx hy ↦ points.injective (coeffIso_ext fun s ↦ (hx s).trans (hy s).symm))
  exact (congrArg (fun q ↦ q (1 ⊗ₜ[𝓞 H] s)) (points.apply_symm_apply (b.trans h))).trans
    (congrArg h (hb s))

/-- Paper: Complete IV.1.5.1, p. 388. Apply tail_section_exists
literally to J over R. The comparison below allows every such choice. -/
def chosenTail (A : AdmissibleFamily M ρ) : P.Tail A :=
  let E : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A) := (P.J (familyTestObj A)).alg
  let x := (P.boundaryPoint_exists A).exists.choose
  let ext := tail_section_exists A E.obj x
  ⟨ext.choose, ext.choose_spec.choose,
    x, fun e ↦ (ext.choose_spec.choose_spec e).symm, (P.boundaryPoint_exists A).exists.choose_spec⟩

section

private def coverChange (Y : FiniteEtaleCover M) {U V : TestOverX M} (φ : U ⟶ V) :=
  baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ)

private theorem coverChange_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M} (φ : U ⟶ V)
    (a : V.test.carrier) (r : (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    coverChange Y φ (a ⊗ₜ[U.test.carrier] r) =
      algebraMap V.test.carrier (Y.alg V).obj a * Y.pullbackMap φ r := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private def extendRight {R S E D T : Type u} [CommRing R] [CommRing S] [CommRing E]
    [CommRing D] [CommRing T] [Algebra R S] [Algebra R E] [Algebra R T]
    [Algebra S T] [Algebra S D] [IsScalarTower R S T] (b : S ⊗[R] E ≃ₐ[S] D) :
    T ⊗[R] E ≃ₐ[T] T ⊗[S] D :=
  (Algebra.TensorProduct.cancelBaseChange R S T T E).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl b)

private theorem extendRight_tmul {R S E D T : Type u} [CommRing R] [CommRing S] [CommRing E]
    [CommRing D] [CommRing T] [Algebra R S] [Algebra R E] [Algebra R T]
    [Algebra S T] [Algebra S D] [IsScalarTower R S T] (b : S ⊗[R] E ≃ₐ[S] D)
    (a : T) (r : E) : extendRight b (a ⊗ₜ[R] r) = a ⊗ₜ[S] b (1 ⊗ₜ[R] r) := by
  rw [extendRight, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

private theorem coverChange_map (Y : FiniteEtaleCover M) {U V W : TestOverX M}
    (φ : U ⟶ V) (ψ : V ⟶ W) (T : Type u) [CommRing T] [Algebra V.test.carrier T] :
    letI := φ.hom.toRingHom.toAlgebra
    letI := ψ.hom.toRingHom.toAlgebra
    letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
    letI := ((algebraMap V.test.carrier T).comp φ.hom.toRingHom).toAlgebra
    ∀ (x : T →ₐ[V.test.carrier] W.test.carrier),
      let xU : T →ₐ[U.test.carrier] W.test.carrier :=
        { x.toRingHom with commutes' := fun a ↦ x.commutes (φ.hom.toRingHom a) }
      haveI : IsScalarTower U.test.carrier V.test.carrier T :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      ∀ z, coverChange Y (φ ≫ ψ) (Algebra.TensorProduct.map xU (AlgHom.id _ _) z) =
        coverChange Y ψ (Algebra.TensorProduct.map x (AlgHom.id _ _)
          (extendRight (AlgEquiv.ofBijective (coverChange Y φ) (Y.isBaseChange φ)) z)) := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra V.test.carrier W.test.carrier := ψ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier W.test.carrier := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier T := ((algebraMap V.test.carrier T).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier T :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro x xU z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a r =>
    have hr : (AlgEquiv.ofBijective (coverChange Y φ) (Y.isBaseChange φ))
        (1 ⊗ₜ[U.test.carrier] r) = Y.pullbackMap φ r :=
      (coverChange_tmul Y φ 1 r).trans (by rw [map_one, one_mul])
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, extendRight_tmul, coverChange_tmul, hr]
    exact congrArg (algebraMap W.test.carrier (Y.alg W).obj (x a) * ·)
      (RingHom.congr_fun (Y.pullbackMap_comp φ ψ) r)

-- Compare the two representing algebras by transporting the universal isomorphism over V.
private theorem isomScheme_transition {U V : TestOverX M} (φ : U ⟶ V) :
    letI := ((algebraMap V.test.carrier (P.J V).alg.obj).comp φ.hom.toRingHom).toAlgebra
    ∃ α : (P.J U).alg.obj →ₐ[U.test.carrier] (P.J V).alg.obj,
      ∀ {W : TestOverX M} (ψ : V ⟶ W) (ζ : U ⟶ W), φ ≫ ψ = ζ →
        letI := ψ.hom.toRingHom.toAlgebra
        letI := ζ.hom.toRingHom.toAlgebra
        letI := W.test.algebraMapB.toAlgebra
        ∀ (x : (P.J V).alg.obj →ₐ[V.test.carrier] W.test.carrier)
          (y : (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier),
        (∀ s : P.P.V.unop.obj, (P.J U).points ζ y (1 ⊗ₜ[𝓞 H] s) =
          (P.J V).points ψ x (1 ⊗ₜ[𝓞 H] s)) ↔ ∀ e, y e = x (α e) := by
  let R := U.test.carrier
  let S := V.test.carrier
  let T := (P.J V).alg.obj
  let B := P.P.V.unop.obj
  let Y := C.Y.cover
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) S := V.test.algebraMapB.toAlgebra
  let : Algebra R S := φ.hom.toRingHom.toAlgebra
  let : Algebra R T := ((algebraMap S T).comp φ.hom.toRingHom).toAlgebra
  let : Algebra (𝓞 H) T := ((algebraMap S T).comp V.test.algebraMapB).toAlgebra
  have : IsScalarTower (𝓞 H) R S :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (RingHom.congr_fun φ.hom.commutes a).symm
  have : IsScalarTower (𝓞 H) S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b := Algebra.TensorProduct.cancelBaseChange (𝓞 H) R S S B
  let l := extendRight (T := T) b
  let r := extendRight (T := T) (AlgEquiv.ofBijective (coverChange Y φ) (Y.isBaseChange φ))
  let v := (P.J V).classify T (AlgHom.id S T)
  let η := (l.trans v).trans r.symm
  let α := ((P.J U).classify T).symm η
  have hl (s : B) : l (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s)) = 1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] s) := by
    simp only [l, extendRight_tmul, b, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hv (s : B) : r ((P.J U).classify T α (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))) =
      v (1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] s)) :=
    (congrArg (fun θ ↦ r (θ (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))))
      (((P.J U).classify T).apply_symm_apply η)).trans
      ((r.apply_symm_apply (v (l (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))))).trans (congrArg v (hl s)))
  refine ⟨α, ?_⟩
  rintro W ψ _ rfl x y
  let : Algebra S W.test.carrier := ψ.hom.toRingHom.toAlgebra
  let : Algebra R W.test.carrier := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let : Algebra (𝓞 H) W.test.carrier := W.test.algebraMapB.toAlgebra
  let xU : T →ₐ[R] W.test.carrier :=
    { x.toRingHom with commutes' := fun a ↦ x.commutes (φ.hom.toRingHom a) }
  let z (s : B) := (P.J U).classify T α (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))
  let p := (P.J U).points (φ ≫ ψ)
  let q := (P.J V).points ψ
  have hd (s : B) : p (xU.comp α) (1 ⊗ₜ[𝓞 H] s) = q x (1 ⊗ₜ[𝓞 H] s) := calc
    _ = coverChange Y (φ ≫ ψ) (Algebra.TensorProduct.map xU (AlgHom.id R _) (z s)) :=
      ((P.J U).points_spec (φ ≫ ψ) (xU.comp α) s).trans
        (congrArg (coverChange Y (φ ≫ ψ)) ((P.J U).natural xU α s).symm)
    _ = coverChange Y ψ (Algebra.TensorProduct.map x (AlgHom.id S _) (r (z s))) :=
      coverChange_map Y φ ψ T x (z s)
    _ = coverChange Y ψ (Algebra.TensorProduct.map x (AlgHom.id S _)
          (v (1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] s)))) :=
      congrArg (coverChange Y ψ ∘ Algebra.TensorProduct.map x (AlgHom.id S _)) (hv s)
    _ = coverChange Y ψ ((P.J V).classify W.test.carrier (x.comp (AlgHom.id S T))
          (1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] s))) :=
      congrArg (coverChange Y ψ) ((P.J V).natural x (AlgHom.id S T) s)
    _ = _ := (congrArg (fun χ ↦ coverChange Y ψ ((P.J V).classify W.test.carrier χ
      (1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] s)))) (AlgHom.comp_id x)).trans ((P.J V).points_spec ψ x s).symm
  exact ⟨fun h e ↦ DFunLike.congr_fun (p.injective (coeffIso_ext fun s ↦
      (h s).trans (hd s).symm)) e,
    fun h s ↦ (congrArg (fun χ ↦ p χ (1 ⊗ₜ[𝓞 H] s)) (AlgHom.ext h)).trans (hd s)⟩

private theorem isomScheme_pullback {U V W : TestOverX M} (φ : U ⟶ V) (ψ : V ⟶ W) :
    letI := φ.hom.toRingHom.toAlgebra
    letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    ∀ (x : (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier)
      (y : (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier),
    (∀ e, y e = ψ.hom.toRingHom (x e)) →
    ∀ s : P.P.V.unop.obj, C.Y.cover.pullbackMap ψ ((P.J U).points φ x (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points (φ ≫ ψ) y (1 ⊗ₜ[𝓞 H] s) := by
  let R := U.test.carrier
  let Y := C.Y.cover
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let : Algebra R V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra R W.test.carrier := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let χ : V.test.carrier →ₐ[R] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  intro x y hy s
  have hχ : y = χ.comp x := AlgHom.ext hy
  have hm (z : V.test.carrier ⊗[R] (Y.alg U).obj) :
      Y.pullbackMap ψ (coverChange Y φ z) =
        coverChange Y (φ ≫ ψ) (Algebra.TensorProduct.map χ (AlgHom.id R _) z) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact (congrArg (Y.pullbackMap ψ) (coverChange_tmul Y φ a r)).trans
        ((map_mul (Y.pullbackMap ψ) _ _).trans
          ((congrArg₂ (· * ·) (RingHom.congr_fun (Y.pullbackMap_algebraMap ψ) a)
            (RingHom.congr_fun (Y.pullbackMap_comp φ ψ) r).symm).trans
              (coverChange_tmul Y (φ ≫ ψ) (χ a) r).symm))
  let z := (P.J U).classify V.test.carrier x (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))
  exact (congrArg (Y.pullbackMap ψ) ((P.J U).points_spec φ x s)).trans
    ((hm z).trans ((congrArg (coverChange Y (φ ≫ ψ)) ((P.J U).natural χ x s)).trans
      ((congrArg (fun q ↦ coverChange Y (φ ≫ ψ)
        ((P.J U).classify W.test.carrier q (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s)))) hχ.symm).trans
          ((P.J U).points_spec (φ ≫ ψ) y s).symm)))

private theorem familyNorm_le_iff (A : AdmissibleFamily M ρ) (f : BoundedProduct A) (b : ℝ) :
    BoundedProduct.norm A f ≤ b ↔ ∀ i, A.memberNorm i (f.val i) ≤ b := by
  obtain ⟨r, hr⟩ := f.property
  exact (csSup_le_iff ⟨r, Set.forall_mem_range.mpr hr⟩ (Set.range_nonempty _)).trans
    Set.forall_mem_range

private theorem familyTest_transition {A D : AdmissibleFamily M ρ} (σ : ℕ → ℕ)
    (φ : ∀ i, A.member (σ i) ⟶ D.member i)
    (f : FamilyTestRing A →+* FamilyTestRing D) (hc : Continuous f)
    (hf : ∀ i a, (familyTestProj D i).toRingHom (f a) =
      (φ i).hom.toRingHom ((familyTestProj A (σ i)).toRingHom a)) :
    ∃ ψ : familyTestObj A ⟶ familyTestObj D, ψ.hom.toRingHom = f ∧
      ∀ i, ψ ≫ familyTestProjHom D i = familyTestProjHom A (σ i) ≫ φ i := by
  have eval_ext {a b : FamilyTestRing D}
      (h : ∀ i, (familyTestProj D i).toRingHom a = (familyTestProj D i).toRingHom b) :
      a = b := Subtype.ext (Subtype.ext (funext h))
  let ψ : familyTest A ⟶ familyTest D :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ by
        have hp (i : ℕ) : (familyTestProj D i).toRingHom (f a) ∈ (D.member i).test.plus :=
          (hf i a).symm ▸ (φ i).hom.map_mem_plus _ (((mem_compatiblePlus_iff A a).mp ha).2 (σ i))
        exact (mem_compatiblePlus_iff D (f a)).mpr
          ⟨(familyNorm_le_iff D _ 1).mpr (fun i ↦
            Real.iSup_le (fun v ↦ v.le_one_on_plus _ (hp i)) zero_le_one), hp⟩
      commutes := RingHom.ext fun b ↦ eval_ext fun i ↦
        (hf i ((familyTest A).algebraMapB b)).trans (RingHom.congr_fun (φ i).hom.commutes b) }
  have hpt : (familyTestObj A).pt.map ψ = (familyTestObj D).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ eval_ext fun i ↦ ?_)
    refine (hf i ((familyTestObj A).pt.coord n)).trans ?_
    exact (congrArg (φ i).hom.toRingHom
      (congrArg (fun p ↦ p.coord n) ((familyTestObj_spec A).1 (σ i)))).trans
      ((congrArg (fun p ↦ p.coord n) (φ i).map_pt).trans
        (congrArg (fun p ↦ p.coord n) ((familyTestObj_spec D).1 i)).symm)
  exact ⟨⟨ψ, hpt⟩, rfl, fun i ↦
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext (hf i)))⟩

private theorem subfamilyTest_transition (A : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) :
    let D := A.subfamily σ hσ
    ∃ ψ : familyTestObj A ⟶ familyTestObj D,
      ψ.hom.toRingHom = subfamilyRingHom A σ hσ ∧
      ψ ≫ familyTestToHorizontalHom D = familyTestToHorizontalHom A ∧
      ∀ i, ψ ≫ familyTestProjHom D i = familyTestProjHom A (σ i) := by
  intro D
  let f := subfamilyRingHom A σ hσ
  have hf := (subfamilyRingHom_spec A σ hσ).1
  have hn (a : FamilyTestRing A) : BoundedProduct.norm D (f a).val ≤ BoundedProduct.norm A a.val :=
    (familyNorm_le_iff D _ _).mpr fun i ↦ (congrArg (A.memberNorm (σ i)) (hf a i)).trans_le
      ((familyNorm_le_iff A _ _).mp le_rfl (σ i))
  have hfcont : Continuous f := by
    let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
    let : MetricSpace (FamilyTestRing D) := inferInstanceAs (MetricSpace (familyTestSubring D))
    have hL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (congrArg (fun a : FamilyTestRing D ↦ BoundedProduct.norm D a.val)
        (f.map_sub x y)).symm.le.trans (hn (x - y))
    exact hL.continuous
  obtain ⟨ψ, hψ, hproj⟩ := familyTest_transition (D := D) σ
    (fun i ↦ 𝟙 (A.member (σ i))) f hfcont (fun i a ↦ hf a i)
  refine ⟨ψ, hψ, TestOverX.Hom.ext (UniformTateTest.Hom.ext ?_), fun i ↦ ?_⟩
  · exact (congrArg ((familyTestToHorizontal D).toRingHom.comp) hψ).trans
      (subfamilyRingHom_spec A σ hσ).2
  · exact (hproj i).trans (Category.comp_id _)

private theorem evaluationTest_transition {A D : AdmissibleFamily M ρ} (Φ : FamilyHom A D)
    (φ : ∀ i, A.member i ⟶ D.member i) (hφ : ∀ i, Φ.memberHom i = (φ i).hom)
    (h₀ : Φ.boundaryMap = RingHom.id _) (hc : Continuous Φ.toRingHom) :
    ∃ ψ : familyTestObj A ⟶ familyTestObj D, ψ.hom.toRingHom = Φ.toRingHom ∧
      ψ ≫ familyTestToHorizontalHom D = familyTestToHorizontalHom A ∧
      ∀ i, ψ ≫ familyTestProjHom D i = familyTestProjHom A i ≫ φ i := by
  obtain ⟨ψ, hψ, hproj⟩ := familyTest_transition (fun i ↦ i) φ Φ.toRingHom hc (fun i a ↦
    (Φ.proj_comm i a).trans (congrArg (fun m ↦ m.toRingHom ((familyTestProj A i).toRingHom a)) (hφ i)))
  refine ⟨ψ, hψ, TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦ ?_)), hproj⟩
  exact (congrArg (fun f : FamilyTestRing A →+* FamilyTestRing D ↦
    (familyTestToHorizontal D).toRingHom (f a)) hψ).trans
    ((RingHom.congr_fun Φ.boundary_comm a).trans (RingHom.congr_fun h₀ _))

end

namespace Tail

variable {P : C.Normalization} {A : AdmissibleFamily M ρ} (t : P.Tail A)

/-- Paper: Complete IV.1.5.1, p. 388. Projection at the original index i.
The offset is used only after verifying that i survives the cut. -/
theorem projection_exists (i : ℕ) (hi : t.start ≤ i) :
    letI := (familyTestProjHom A i).hom.toRingHom.toAlgebra
    letI : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail t.start)) :=
      (tailRingHom A t.start).toAlgebra
    ∃! x : (P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier] (A.member i).test.carrier,
      ∀ e, x e = cast (congrArg (fun k ↦ (A.member k).test.carrier)
        (Nat.sub_add_cancel hi))
        ((familyTestProj (A.tail t.start) (i - t.start)).toRingHom (t.lift e)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + t.start :=
    ⟨i - t.start, (Nat.sub_add_cancel hi).symm⟩
  let : Algebra (familyTestObj A).test.carrier (A.member (j + t.start)).test.carrier :=
    (familyTestProjHom A (j + t.start)).hom.toRingHom.toAlgebra
  let : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail t.start)) :=
    (tailRingHom A t.start).toAlgebra
  let p : FamilyTestRing (A.tail t.start) →ₐ[(familyTestObj A).test.carrier]
      (A.member (j + t.start)).test.carrier :=
    { (familyTestProj (A.tail t.start) j).toRingHom with
      commutes' := fun f ↦ (subfamilyRingHom_spec A (fun k ↦ k + t.start) _).1 f j }
  refine existsUnique_of_exists_of_unique ⟨p.comp t.lift, fun e ↦ eq_of_heq ?_⟩
    (fun x y hx hy ↦ AlgHom.ext fun e ↦ (hx e).trans (hy e).symm)
  exact (congr_arg_heq (fun k ↦ (familyTestProj (A.tail t.start) k).toRingHom (t.lift e))
    (Nat.add_sub_cancel j t.start).symm).trans (cast_heq _ _).symm

/-- Paper: Complete IV.1.5.1, p. 388. View that projection as an isomorphism. -/
def atIndex (i : ℕ) (hi : t.start ≤ i) :=
  (P.J (familyTestObj A)).points (familyTestProjHom A i)
    (t.projection_exists i hi).exists.choose

/-- Paper: Complete IV.1.5.1, p. 388. Recover the original projection by the classifying bijection. -/
theorem atIndex_spec (i : ℕ) (hi : t.start ≤ i) (e : (P.J (familyTestObj A)).alg.obj) :
    letI := (familyTestProjHom A i).hom.toRingHom.toAlgebra
    letI : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail t.start)) :=
      (tailRingHom A t.start).toAlgebra
    ((P.J (familyTestObj A)).points (familyTestProjHom A i)).symm (t.atIndex i hi) e =
      cast (congrArg (fun k ↦ (A.member k).test.carrier) (Nat.sub_add_cancel hi))
        ((familyTestProj (A.tail t.start) (i - t.start)).toRingHom (t.lift e)) := by
  let points := (P.J (familyTestObj A)).points (familyTestProjHom A i)
  have h := points.symm_apply_apply (t.projection_exists i hi).exists.choose
  exact (DFunLike.congr_fun h e).trans ((t.projection_exists i hi).exists.choose_spec e)

section

private theorem atIndex_shift {N : ℕ} (hN : t.start ≤ N) (j : ℕ) (e : (P.J (familyTestObj A)).alg.obj) :
    (((P.J (familyTestObj A)).points (familyTestProjHom A (j + N))).symm
      (t.atIndex (j + N) (by omega))).toFun e =
    cast (congrArg (fun k ↦ (A.member k).test.carrier)
      (by omega : j + (N - t.start) + t.start = j + N))
      ((familyTestProj (A.tail t.start) (j + (N - t.start))).toRingHom (t.lift.toFun e)) := by
  have hidx : j + N - t.start = j + (N - t.start) := by omega
  exact eq_of_heq ((heq_of_eq (t.atIndex_spec (j + N) (by omega) e)).trans
    ((cast_heq _ _).trans ((congr_arg_heq
      (fun k ↦ (familyTestProj (A.tail t.start) k).toRingHom (t.lift.toFun e)) hidx).trans
        (cast_heq _ _).symm)))

end

/-- Paper: Complete IV.1.5.1, p. 388. Independence of both cut and lift by
tail_section_unique, with no change of horizontal identification. -/
theorem independent (t' : P.Tail A) :
    ∀ᶠ i in cofinite, ∃ (hi : t.start ≤ i) (hi' : t'.start ≤ i),
      t.atIndex i hi = t'.atIndex i hi' := by
  let : Algebra (𝓞 H) (horizontalTestObj M).test.carrier :=
    (horizontalTestObj M).test.algebraMapB.toAlgebra
  let : Algebra (familyTestObj A).test.carrier (HorizontalField H) :=
    (familyTestToHorizontal A).toRingHom.toAlgebra
  let points := (P.J (familyTestObj A)).points (familyTestToHorizontalHom A)
  obtain ⟨x, hx, hx'⟩ := t.boundary
  obtain ⟨y, hy, hy'⟩ := t'.boundary
  have hxy : x = y :=
    points.injective (coeffIso_ext fun s ↦ (hx' s).trans (hy' s).symm)
  let E : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A) := (P.J (familyTestObj A)).alg
  have hb (e : (P.J (familyTestObj A)).alg.obj) :
      (familyTestToHorizontal (A.tail t.start)).toRingHom (t.lift.toFun e) =
        (familyTestToHorizontal (A.tail t'.start)).toRingHom (t'.lift.toFun e) :=
    (hx e).symm.trans ((DFunLike.congr_fun hxy e).trans (hy e))
  obtain ⟨N, hN, hN', h⟩ := tail_section_unique A E.obj t.start t'.start t.lift t'.lift hb
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, (Nat.sub_add_cancel hi).symm⟩
  let hi₁ : t.start ≤ j + N := by omega
  let hi₂ : t'.start ≤ j + N := by omega
  let points := (P.J (familyTestObj A)).points (familyTestProjHom A (j + N))
  let : Algebra (familyTestObj A).test.carrier (A.member (j + N)).test.carrier :=
    (familyTestProjHom A (j + N)).hom.toRingHom.toAlgebra
  refine ⟨hi₁, hi₂, points.symm.injective (AlgHom.ext fun e ↦ eq_of_heq ?_)⟩
  have shift (q : P.Tail A) (hq : q.start ≤ N) :
      HEq (points.symm (q.atIndex (j + N) (by omega)) e)
        ((familyTestProj (A.tail q.start) (j + (N - q.start))).toRingHom (q.lift.toFun e)) :=
    (heq_of_eq (q.atIndex_shift hq j e)).trans (cast_heq _ _)
  exact (shift t hN).trans
    ((heq_of_eq (h j e)).trans ((cast_heq _ _).trans (shift t' hN').symm))

/-- Paper: Complete IV.1.5.1, p. 388. Reindexing, including selection of a
row or column, by tail_section_subfamily_compat. -/
theorem subfamily (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite)
    (t' : P.Tail (A.subfamily σ hσ)) :
    ∀ᶠ i in cofinite, ∃ (hi : t.start ≤ σ i) (hi' : t'.start ≤ i),
      t.atIndex (σ i) hi = t'.atIndex i hi' := by
  let D := A.subfamily σ hσ
  obtain ⟨ψ, hψ, hπ, hproj⟩ := subfamilyTest_transition A σ hσ
  obtain ⟨α, hα⟩ := P.isomScheme_transition ψ
  obtain ⟨x, hx, hxspec⟩ := t.boundary
  obtain ⟨y, hy, hyspec⟩ := t'.boundary
  have hxy := (hα (familyTestToHorizontalHom D) (familyTestToHorizontalHom A) hπ y x).mp
    (fun s ↦ (hxspec s).trans (hyspec s).symm)
  let R := FamilyTestRing A
  let S := FamilyTestRing D
  let T := FamilyTestRing (D.tail t'.start)
  let E : CommAlgCat.FiniteEtale.{u} R := (P.J (familyTestObj A)).alg
  let E' : CommAlgCat.FiniteEtale.{u} S := (P.J (familyTestObj D)).alg
  let f := subfamilyRingHom A σ hσ
  let : Algebra (familyTestObj A).test.carrier (P.J (familyTestObj D)).alg.obj :=
    ((algebraMap (familyTestObj D).test.carrier (P.J (familyTestObj D)).alg.obj).comp
      ψ.hom.toRingHom).toAlgebra
  let : Algebra (familyTestObj D).test.carrier T := (tailRingHom D t'.start).toAlgebra
  let : Algebra R T := ((tailRingHom D t'.start).comp f).toAlgebra
  let s₂ : E.obj →ₐ[R] T :=
    { t'.lift.toRingHom.comp α.toRingHom with
      commutes' := fun a ↦
        (congrArg t'.lift.toFun ((α.commutes a).trans
          (congrArg (algebraMap S E'.obj) (RingHom.congr_fun hψ a)))).trans (t'.lift.commutes (f a)) }
  obtain ⟨N, hN, hσN, hp⟩ := tail_section_subfamily_compat A σ hσ E.obj t.start t'.start
    t.lift s₂ (fun e ↦ (hx e).symm.trans ((hxy e).trans (hy (α.toFun e))))
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  let hi₁ := hσN i hi
  let hi₂ := hN.trans hi
  let : Algebra (𝓞 H) (A.member (σ i)).test.carrier := (A.member (σ i)).test.algebraMapB.toAlgebra
  let : Algebra (familyTestObj A).test.carrier (A.member (σ i)).test.carrier :=
    (familyTestProjHom A (σ i)).hom.toRingHom.toAlgebra
  let : Algebra (familyTestObj D).test.carrier (A.member (σ i)).test.carrier :=
    (familyTestProjHom D i).hom.toRingHom.toAlgebra
  let p := (P.J (familyTestObj A)).points (familyTestProjHom A (σ i))
  let q := (P.J (familyTestObj D)).points (familyTestProjHom D i)
  let a := p.symm (t.atIndex (σ i) hi₁)
  let b := q.symm (t'.atIndex i hi₂)
  have hab (e : E.obj) : a e = b (α.toFun e) := eq_of_heq
    ((heq_of_eq (t.atIndex_spec (σ i) hi₁ e)).trans ((cast_heq _ _).trans
      ((heq_of_eq (hp i hi e)).trans
        ((cast_heq _ _).trans
          ((heq_of_eq (t'.atIndex_spec i hi₂ (α.toFun e))).trans (cast_heq _ _)).symm))))
  have heq : p a = q b := coeffIso_ext
    ((hα (familyTestProjHom D i) (familyTestProjHom A (σ i)) (hproj i) b a).mpr hab)
  exact ⟨hi₁, hi₂, (p.apply_symm_apply _).symm.trans (heq.trans (q.apply_symm_apply _))⟩

/-- Paper: Complete IV.1.5.1, p. 388. Evaluation with identity boundary
via tail_section_map_compat. Both the tower and the family ring map matter. -/
theorem evaluate {D : AdmissibleFamily M ρ} (t' : P.Tail D)
    (φ : ∀ i, A.member i ⟶ D.member i)
    (Φ : FamilyHom A D) (hφ : ∀ i, Φ.memberHom i = (φ i).hom)
    (h₀ : Φ.boundaryMap = RingHom.id _) (hc : Continuous Φ.toRingHom) :
    ∀ᶠ i in cofinite, ∃ (hi : t.start ≤ i) (hi' : t'.start ≤ i),
      ∀ s : P.P.V.unop.obj,
        letI := (A.member i).test.algebraMapB.toAlgebra
        letI := (D.member i).test.algebraMapB.toAlgebra
        C.Y.cover.pullbackMap (φ i) (t.atIndex i hi (1 ⊗ₜ[𝓞 H] s)) =
          t'.atIndex i hi' (1 ⊗ₜ[𝓞 H] s) := by
  obtain ⟨ψ, hψ, hπ, hproj⟩ := evaluationTest_transition Φ φ hφ h₀ hc
  obtain ⟨α, hα⟩ := P.isomScheme_transition ψ
  obtain ⟨x, hx, hxspec⟩ := t.boundary
  obtain ⟨y, hy, hyspec⟩ := t'.boundary
  have hxy := (hα (familyTestToHorizontalHom D) (familyTestToHorizontalHom A) hπ y x).mp
    (fun s ↦ (hxspec s).trans (hyspec s).symm)
  let R := FamilyTestRing A
  let S := FamilyTestRing D
  let E : CommAlgCat.FiniteEtale.{u} R := (P.J (familyTestObj A)).alg
  let E' : CommAlgCat.FiniteEtale.{u} S := (P.J (familyTestObj D)).alg
  let : Algebra (familyTestObj A).test.carrier (P.J (familyTestObj D)).alg.obj :=
    ((algebraMap (familyTestObj D).test.carrier (P.J (familyTestObj D)).alg.obj).comp
      ψ.hom.toRingHom).toAlgebra
  have hbase : α.toRingHom.comp (algebraMap R E.obj) =
      (algebraMap S E'.obj).comp Φ.toRingHom := RingHom.ext fun a ↦
    (α.commutes a).trans (congrArg (algebraMap S E'.obj) (RingHom.congr_fun hψ a))
  obtain ⟨N, hN, hN', hp⟩ := tail_section_map_compat Φ E.obj E'.obj α.toRingHom hbase
    t.start t'.start t.lift t'.lift (fun e ↦ (hy (α.toFun e)).symm.trans
      ((hxy e).symm.trans ((hx e).trans (RingHom.congr_fun h₀ _).symm)))
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, (Nat.sub_add_cancel hi).symm⟩
  let i := j + N
  let hi₁ : t.start ≤ i := hN.trans (Nat.le_add_left N j)
  let hi₂ : t'.start ≤ i := hN'.trans (Nat.le_add_left N j)
  let π := familyTestProjHom A i
  let π' := familyTestProjHom D i
  let : Algebra (𝓞 H) (A.member i).test.carrier := (A.member i).test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) (D.member i).test.carrier := (D.member i).test.algebraMapB.toAlgebra
  let : Algebra (familyTestObj A).test.carrier (A.member i).test.carrier := π.hom.toRingHom.toAlgebra
  let : Algebra (familyTestObj A).test.carrier (D.member i).test.carrier :=
    (π ≫ φ i).hom.toRingHom.toAlgebra
  let p := (P.J (familyTestObj A)).points π
  let q := (P.J (familyTestObj D)).points π'
  let a := p.symm (t.atIndex i hi₁)
  let b := q.symm (t'.atIndex i hi₂)
  let d : (P.J (familyTestObj A)).alg.obj →ₐ[(familyTestObj A).test.carrier] (D.member i).test.carrier :=
    { (φ i).hom.toRingHom.comp a.toRingHom with
      commutes' := fun r ↦ congrArg (φ i).hom.toRingHom (a.commutes r) }
  have hdb (e : E.obj) : d e = b.toFun (α.toFun e) :=
    (congrArg (fun m ↦ m.toRingHom (a e)) (hφ i)).symm.trans
      ((congrArg (Φ.memberHom i).toRingHom (t.atIndex_shift hN j e)).trans
        ((hp j e).symm.trans (t'.atIndex_shift hN' j (α.toFun e)).symm))
  have hd := (hα π' (π ≫ φ i) (hproj i) b d).mpr hdb
  have hn := P.isomScheme_pullback π (φ i) a d (fun _ ↦ rfl)
  exact ⟨hi₁, hi₂, fun s ↦
    (congrArg (fun θ ↦ C.Y.cover.pullbackMap (φ i) (θ (1 ⊗ₜ[𝓞 H] s)))
      (p.apply_symm_apply _).symm).trans
      ((hn s).trans ((hd s).trans (congrArg (fun θ ↦ θ (1 ⊗ₜ[𝓞 H] s)) (q.apply_symm_apply _))))⟩

end Tail
end HorizontalComparison.Normalization

end Masullo.PartIV.Chapter1
