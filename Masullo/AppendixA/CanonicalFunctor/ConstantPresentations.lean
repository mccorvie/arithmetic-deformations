module

public import Masullo.AppendixA.Comparisons.GlobalTheorems
public import Masullo.PartI.Chapter3.Relative.FramedComplex
import Masullo.AppendixA.CanonicalFunctor.ConstantPresentations_Imports

/-! Complete, Appendix A.

ADI v1, §7.1 "The functor and its products", pp. 84–85 (TeX lines 5941–6000): the section
introduction, Definition 7.1.1 (`def:i7-constant`) and Definition 7.1.2
(`def:i7-presentation-category`). Lemma 7.1.3 (`lem:i7-graph-arrows`, TeX 6001–6032) is in `Sec7a2`;
Lemma 7.1.4 through Theorem 7.1.6 are in `Sec7b` and Example 7.1.1 in `Sec7b2`. The capstone
`Sec7e2` imports every file of §§7.1–7.4.

Displays: (7.1.1) `eq:i7-constant`, (7.1.2) `eq:i7-presentation-category`; (7.1.3)
`eq:i7-arithmetic-presentation` is formalized in `Sec7a2`.

Conventions (whole of §7, files `Sec7a`–`Sec7e`).
* `S = ℤ[q]`, `h = q − 1`, `S_m = S/(hᵐ)` (`Sm m`) and `A = Ŝ = ℤ⟦h⟧` (`Sh`) are the upstream
  objects of §§2–6. The constant family `R_S = R ⊗_ℤ S` is written `S ⊗[ℤ] R`, with `S` on the left
  as in ADII §9 (the two are canonically isomorphic `S`-algebras); `X_R = Spec(R_S)` (`constMap`).
* `E∞`-algebras over a ring are modelled by ADII's positive fibrant commutative `ℐ`-chain algebras
  (`Masullo.ADII.Higher.ChainAlgebra`, Richter–Sagave), and `E∞`-`A`-algebras by `IAlgebra`. The
  manuscript works in `CAlg(D_∞(S_m))` and `CAlg(D_∞(A))`; see the deviation recorded at
  Theorem 7.1.6 (`Sec7b`). The equivalence of this strict model with the `∞`-categorical one
  (Richter–Sagave, Glasman) is not checked here.
* A system of étale coordinates `ℤ[t₁,…,t_d] → R` is ADII's `ZFrame d R` (an étale `ℤ`-algebra
  map), and `constChart` is its base change, a chart of `R_S` over `S` in the sense of
  Definition 2.2.1.
* The arrows of the presentation category `𝒫` (Definition 7.1.2) are arbitrary injections of
  variables (`Fin n ↪ Fin n'`). Exterior symbols stay indexed by increasing lists, so a
  non-increasing injection acts on them through signed minors ("A permutation of the variables acts
  on exterior symbols with the usual sign", proof of Lemma 7.1.3; see `signedPrimeMap`, `Sec7a2`).
* The zero quotient is treated explicitly (`ZPres.Generated.zero`), as in Lemma 4.2.4; see the
  deviation there and `REPORT`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec7aHelpers

/-- An étale `A`-algebra map `A[t₁,…,t_d] → B` exhibits `B` as smooth over `A`. -/
private theorem sec7a_smooth_of_etale_mvPoly {d : ℕ} {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (f : MvPolynomial (Fin d) A →ₐ[A] B) (hf : f.toRingHom.Etale) :
    Algebra.Smooth A B := by
  let _ : Algebra (MvPolynomial (Fin d) A) B := f.toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) B :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin d) A) B := RingHom.etale_algebraMap.mp hf
  exact Algebra.Smooth.comp A (MvPolynomial (Fin d) A) B

/-- Base change of an étale `ℤ`-algebra map along `ℤ → C` (right tensor factor). -/
private theorem sec7a_etale_map_right {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →ₐ[ℤ] B) (hf : f.toRingHom.Etale) :
    (Algebra.TensorProduct.map f (AlgHom.id ℤ C)).toRingHom.Etale := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let m : A ⊗[ℤ] C →ₐ[ℤ] B ⊗[ℤ] C := Algebra.TensorProduct.map f (AlgHom.id ℤ C)
  let _ : Algebra (A ⊗[ℤ] C) (B ⊗[ℤ] C) := m.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[ℤ] C) (B ⊗[ℤ] C) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
      exact (Algebra.TensorProduct.map_tmul f (AlgHom.id ℤ C) a 1).symm
  have : Algebra.IsPushout A B (A ⊗[ℤ] C) (B ⊗[ℤ] C) :=
    Algebra.IsPushout.tensorProduct_tensorProduct ℤ C A B
      (RingHom.ext fun c => (Algebra.TensorProduct.map_tmul f (AlgHom.id ℤ C) 1 c).trans
        (by rw [map_one, AlgHom.id_apply]; rfl))
  exact RingHom.Etale.isStableUnderBaseChange A B (A ⊗[ℤ] C) (B ⊗[ℤ] C) hf

/-- Tensor product of two étale `ℤ`-algebra maps is étale. -/
private theorem sec7a_etale_tensorMap {A B C D : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (f : A →ₐ[ℤ] B) (hf : f.toRingHom.Etale)
    (g : C →ₐ[ℤ] D) (hg : g.toRingHom.Etale) :
    (Algebra.TensorProduct.map f g).toRingHom.Etale := by
  have h1 : (Algebra.TensorProduct.map f (AlgHom.id ℤ C)).toRingHom.Etale :=
    sec7a_etale_map_right f hf
  have h2 : (Algebra.TensorProduct.map g (AlgHom.id ℤ B)).toRingHom.Etale :=
    sec7a_etale_map_right g hg
  let c1 : B ⊗[ℤ] C ≃ₐ[ℤ] C ⊗[ℤ] B := Algebra.TensorProduct.comm ℤ B C
  let c2 : D ⊗[ℤ] B ≃ₐ[ℤ] B ⊗[ℤ] D := Algebra.TensorProduct.comm ℤ D B
  have h2' : (Algebra.TensorProduct.map (AlgHom.id ℤ B) g).toRingHom.Etale := by
    have heq : Algebra.TensorProduct.map (AlgHom.id ℤ B) g =
        c2.toAlgHom.comp ((Algebra.TensorProduct.map g (AlgHom.id ℤ B)).comp c1.toAlgHom) := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun b => ?_) (AlgHom.ext fun c => ?_)
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
          AlgEquiv.coe_toAlgHom, c1, c2, Algebra.TensorProduct.comm_tmul]
      · simp only [AlgHom.coe_restrictScalars', AlgHom.comp_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
          map_one, AlgEquiv.coe_toAlgHom, c1, c2, Algebra.TensorProduct.comm_tmul]
    rw [heq]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective c1.bijective) h2)
      (RingHom.Etale.of_bijective c2.bijective)
  have hcomp : Algebra.TensorProduct.map f g =
      (Algebra.TensorProduct.map (AlgHom.id ℤ B) g).comp
        (Algebra.TensorProduct.map f (AlgHom.id ℤ C)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [hcomp]
  exact RingHom.Etale.stableUnderComposition _ _ h1 h2'

end Sec7aHelpers

/-! ### Definition 7.1.1: the constant family -/

section Constant

/-- Paper: Complete Definition A.7.1.1, p. 569, display (A.7.1.1). The constant family `X_R = Spec(R_S)` over
`Spec S`, `R_S = R ⊗_ℤ S` (written `S ⊗_ℤ R`), as its structure morphism. -/
@[expose] def constMap (R : CommRingCat.{0}) :
    Spec (CommRingCat.of (S ⊗[ℤ] R)) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[ℤ] R)))

/-- Paper: Complete Definition A.7.1.1, p. 569. For `R` smooth over `ℤ`, the constant family `X_R → Spec S` is
smooth (base change of `Spec R → Spec ℤ`). -/
theorem constMap_smooth (R : CommRingCat.{0}) (_hR : Algebra.Smooth ℤ R) : Smooth (constMap R) := by
  rw [constMap, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact Algebra.Smooth.baseChange ℤ R S

/-- Paper: Complete §A.7.1 ("For any homomorphism `R → R'`, the graph construction gives the pullback
on complexes"). The map `R_S → R'_S` of constant families induced by a ring map `R → R'`. -/
@[expose] def constHom {R R' : CommRingCat.{0}} (f : R ⟶ R') :
    CommRingCat.of (S ⊗[ℤ] R) ⟶ CommRingCat.of (S ⊗[ℤ] R') :=
  CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.toIntAlgHom).toRingHom

/-- Paper: Complete §A.7.1. The induced map `X_{R'} → X_R` is a morphism over `Spec S`. -/
theorem constHom_over {R R' : CommRingCat.{0}} (f : R ⟶ R') :
    Spec.map (constHom f) ≫ constMap R = constMap R' := by
  rw [constHom, constMap, constMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.toIntAlgHom).comp_algebraMap

/-- Paper: Complete §A.7.1 ("With étale coordinates on `R`") and proof of Theorem 7.1.6, p. 86 ("Base
change carries étale coordinates on `R` to étale coordinates on `R_S`"). For étale coordinates
`ℤ[t₁,…,t_d] → R`, the constant family `R_S` is smooth over `S`. -/
theorem constChart_smooth {d : ℕ} {R : Type} [CommRing R] (_F : ZFrame d R) :
    Algebra.Smooth S (S ⊗[ℤ] R) :=
  sec7a_smooth_of_etale_mvPoly _F.liftMap _F.liftMap_etale

/-- Paper: Complete proof of Theorem A.7.1.6, p. 572. The base change `S[t₁,…,t_d] → R_S` of étale coordinates
`ℤ[t₁,…,t_d] → R`, a chart of `R_S` over `S` (Definition 2.2.1) with coordinates `1 ⊗ tᵢ`. Its
completed Aomoto–Jackson complex `(constChart F).complex` has degree-`j` term
`Ω^j_{R/ℤ}⟦h⟧` and differential `(αᵢ − 1)/(h tᵢ)` in the `i`th direction. -/
@[expose] def constChart {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    Chart S (S ⊗[ℤ] R) d where
  tower := IsScalarTower.left S
  flatBase := Module.Flat.self
  smooth := constChart_smooth F
  map := F.liftMap
  etale := F.liftMap_etale

/-- Paper: Complete proof of Theorem A.7.1.6, p. 572. Characterizing lemma: the coordinates of `constChart F`
are the constant lifts `1 ⊗ tᵢ`. -/
theorem constChart_map_X {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    (constChart F).map (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X i) :=
  Masullo.ADII.Scholze.ZFrame.lift_g_X F i

end Constant

/-! ### Definition 7.1.2: the category `𝒞` and the constant families -/

section Category

/-- Paper: Complete Definition A.7.1.2, p. 569. An object of `𝒞`: a smooth `ℤ`-algebra admitting étale
coordinates, i.e. some étale `ℤ`-algebra map `ℤ[t₁,…,t_d] → R` (`ZFrame`), which makes `R` smooth. -/
structure ZAff where
  /-- The underlying ring. -/
  ring : CommRingCat.{0}
  /-- `R` admits a system of étale coordinates. -/
  admits : ∃ d, Nonempty (ZFrame d ring)

/-- Paper: Complete Definition A.7.1.2, p. 569. The category `𝒞`, with all `ℤ`-algebra maps (that is, all ring
maps) as arrows, regardless of their effect on coordinates. -/
instance instCategoryZAffSec7a : Category ZAff where
  Hom X Y := X.ring ⟶ Y.ring
  id X := 𝟙 X.ring
  comp f g := f ≫ g

/-- Paper: Complete Definition A.7.1.2, p. 569. Objects of `𝒞` are smooth over `ℤ`. -/
theorem ZAff.smooth (R : ZAff) : Algebra.Smooth ℤ R.ring :=
  let ⟨_, ⟨F⟩⟩ := R.admits
  sec7a_smooth_of_etale_mvPoly F.x F.etale

/-- Paper: Complete Definition A.7.1.2, p. 569, with Definition 7.1.1. The constant family `R_S` of an object
of `𝒞` admits étale coordinates over `S`, so it is an object of the category of §4.2. -/
theorem constFamily_admits (R : ZAff) : ∃ d, Nonempty (Chart S (S ⊗[ℤ] R.ring) d) :=
  let ⟨d, ⟨F⟩⟩ := R.admits
  ⟨d, ⟨constChart F⟩⟩

/-- Paper: Complete Definition A.7.1.1, p. 569. `id_S ⊗ id_R` is the identity of `R_S`, and
`id_S ⊗ (g ∘ f) = (id_S ⊗ g) ∘ (id_S ⊗ f)`. -/
theorem constTensor_functorial :
    (∀ R : ZAff,
      Algebra.TensorProduct.map (AlgHom.id S S) (𝟙 R.ring : R.ring ⟶ R.ring).hom.toIntAlgHom =
        AlgHom.id S (S ⊗[ℤ] R.ring)) ∧
    ∀ {R R' R'' : ZAff} (f : R.ring ⟶ R'.ring) (g : R'.ring ⟶ R''.ring),
      Algebra.TensorProduct.map (AlgHom.id S S) (f ≫ g).hom.toIntAlgHom =
        (Algebra.TensorProduct.map (AlgHom.id S S) g.hom.toIntAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.toIntAlgHom) := by
  refine ⟨fun R => ?_, fun f g => ?_⟩
  · have h : (𝟙 R.ring : R.ring ⟶ R.ring).hom.toIntAlgHom = AlgHom.id ℤ R.ring :=
      AlgHom.ext fun _ => rfl
    rw [h, Algebra.TensorProduct.map_id]
  · have h : (f ≫ g).hom.toIntAlgHom = g.hom.toIntAlgHom.comp f.hom.toIntAlgHom :=
      AlgHom.ext fun _ => rfl
    rw [h, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- Paper: Complete Definition A.7.1.1 and Lemma A.7.1.5, pp. 569, 571 ("The underlying diagram of `Q_m` is the
diagram of §4.2 on constant families"). The functor `R ↦ R_S` from `𝒞` to the category `𝒞` of
§4.2 (`AffObj`), with `f ↦ id_S ⊗ f`. -/
@[expose] def constFamily : ZAff ⥤ AffObj where
  obj R := ⟨CommAlgCat.of S (S ⊗[ℤ] R.ring), constFamily_admits R⟩
  map f := Algebra.TensorProduct.map (AlgHom.id S S) (show _ ⟶ _ from f).hom.toIntAlgHom
  map_id R := constTensor_functorial.1 R
  map_comp f g := constTensor_functorial.2 f g

/-- Paper: Complete Definition A.7.1.2, p. 569 (the empty polynomial presentation lies over `ℤ`). The integers
with the empty system of étale coordinates. -/
theorem zframe_int : Nonempty (ZFrame 0 ℤ) :=
  ⟨⟨(MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom,
    RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).bijective⟩⟩

end Category

/-! ### Definition 7.1.2: the presentation category `𝒫` -/

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.2). A polynomial presentation of a constant
family, formed over `ℤ` before extension to `S`: an object `R` of `𝒞` and a surjection
`ε : P^{(0)} = ℤ[x₁,…,x_n] ↠ R`; the presentation itself is `P = P^{(0)} ⊗_ℤ S ↠ R_S`. -/
structure ZPres where
  /-- The presented algebra `R = u(P)`. -/
  R : ZAff
  /-- The number of polynomial variables. -/
  n : ℕ
  /-- The augmentation `P^{(0)} → R`. -/
  ε : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R.ring
  /-- The augmentation is onto. -/
  surj : Function.Surjective ε

/-- Paper: Complete Definition A.7.1.2, p. 569, with Lemma 3.4.2 (`lem:framevertex`, pp. 23–24). The
presentations of Lemma 3.4.2 formed for a system of étale coordinates over `ℤ`: some variables
`coord` carry a system of étale coordinates, the remaining `k > 0` variables `aux` are paired with a
regular list of equations generating the kernel (regular in the sense of
`RingTheory.Sequence.IsRegular`, which includes that the quotient is nonzero, as Lemma 3.4.2
requires `R ≠ 0`), and the normal Jacobian `det(ε(∂fᵢ/∂z_j))` is a unit. Lemma 3.4.2 indexes its
list from `0`, so it always has at least one auxiliary equation; the empty presentation is the
separate generator `ZPres.Generated.unit`. -/
@[expose] def ZPres.IsFramed (P : ZPres) : Prop :=
  ∃ (d k : ℕ) (coord : Fin d ↪ Fin P.n) (aux : Fin k ≃ {j : Fin P.n // j ∉ Set.range coord})
    (eqs : Fin k → MvPolynomial (Fin P.n) ℤ),
    (P.ε.comp (MvPolynomial.rename coord)).toRingHom.Etale ∧
    RingHom.ker P.ε.toRingHom = Ideal.span (Set.range eqs) ∧
    0 < k ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin P.n) ℤ) (List.ofFn eqs) ∧
    IsUnit (Matrix.of fun i j : Fin k ↦ P.ε (MvPolynomial.pderiv (aux j).val (eqs i))).det

/-- Paper: Complete Definition A.7.1.2, p. 569. Adjoining variables keeps the augmentation onto. -/
theorem adjoin_surj (P : ZPres) (k : ℕ) (v : Fin k → P.R.ring) :
    Function.Surjective
      (MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i)) v) :
        MvPolynomial (Fin (P.n + k)) ℤ →ₐ[ℤ] P.R.ring) := by
  intro r
  obtain ⟨p, rfl⟩ := P.surj r
  refine ⟨MvPolynomial.rename (Fin.castAdd k) p, ?_⟩
  have hcomp :
      (MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i)) v) :
        MvPolynomial (Fin (P.n + k)) ℤ →ₐ[ℤ] P.R.ring).comp
        (MvPolynomial.rename (Fin.castAdd k)) = P.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.append_left]
  exact AlgHom.congr_fun hcomp p

/-- Paper: Complete Definition A.7.1.2, p. 569 ("adjoining disjoint polynomial variables with specified images
in `R` before extension to `S`"). The presentation `ℤ[x, y] ↠ R` obtained from `P` by adjoining
`k` variables `y` with images `v`. -/
@[expose] def ZPres.adjoin (P : ZPres) (k : ℕ) (v : Fin k → P.R.ring) : ZPres where
  R := P.R
  n := P.n + k
  ε := MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i)) v)
  surj := adjoin_surj P k v

/-- Paper: Complete Definition A.7.1.2, p. 569. Renaming keeps the augmentation onto. -/
theorem rename_surj (P : ZPres) {n' : ℕ} (e : Fin P.n ≃ Fin n') :
    Function.Surjective (P.ε.comp (MvPolynomial.rename e.symm)) :=
  P.surj.comp (MvPolynomial.rename_surjective _ e.symm.surjective)

/-- Paper: Complete Definition A.7.1.2, p. 569 ("renaming variables"). The presentation obtained by renaming
the variables along a bijection `e`. -/
@[expose] def ZPres.rename (P : ZPres) {n' : ℕ} (e : Fin P.n ≃ Fin n') : ZPres where
  R := P.R
  n := n'
  ε := P.ε.comp (MvPolynomial.rename e.symm)
  surj := rename_surj P e

/-- Paper: Complete Definition A.7.1.2, p. 569 ("tensor products ... lie over `R ⊗_ℤ R'`"). The tensor product
of two objects of `𝒞` admits étale coordinates (the concatenated system). -/
theorem tensor_admits (R R' : ZAff) :
    ∃ d, Nonempty (ZFrame d (CommRingCat.of (R.ring ⊗[ℤ] R'.ring))) := by
  obtain ⟨d, ⟨F⟩⟩ := R.admits
  obtain ⟨d', ⟨F'⟩⟩ := R'.admits
  let e : MvPolynomial (Fin (d + d')) ℤ ≃ₐ[ℤ]
      MvPolynomial (Fin d) ℤ ⊗[ℤ] MvPolynomial (Fin d') ℤ :=
    ((MvPolynomial.renameEquiv ℤ finSumFinEquiv.symm).trans
      (MvPolynomial.sumAlgEquiv ℤ (Fin d) (Fin d'))).trans
      (((MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ
        (MvPolynomial (Fin d') ℤ)).symm.restrictScalars ℤ).trans
        (Algebra.TensorProduct.comm ℤ (MvPolynomial (Fin d') ℤ) (MvPolynomial (Fin d) ℤ)))
  refine ⟨d + d', ⟨⟨(Algebra.TensorProduct.map F.x F'.x).comp e.toAlgHom, ?_⟩⟩⟩
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective)
    (sec7a_etale_tensorMap F.x F.etale F'.x F'.etale)

/-- Paper: Complete Definition A.7.1.2, p. 569, and proof of Theorem 7.1.6, p. 86 ("The tensor product over `ℤ`
is the coproduct of the algebras in `𝒞`"). The tensor product `R ⊗_ℤ R'` in `𝒞`. -/
@[expose] def ZAff.tensor (R R' : ZAff) : ZAff := ⟨CommRingCat.of (R.ring ⊗[ℤ] R'.ring), tensor_admits R R'⟩

/-- Paper: Complete Definition A.7.1.2, p. 569. The tensor product of two presentations is onto. -/
theorem tensor_surj (P P' : ZPres) :
    Function.Surjective
      (MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring))
        (fun j ↦ (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j))) :
        MvPolynomial (Fin (P.n + P'.n)) ℤ →ₐ[ℤ] (ZAff.tensor P.R P'.R).ring) := by
  let φ : MvPolynomial (Fin (P.n + P'.n)) ℤ →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring :=
    MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring))
      (fun j ↦ (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j)))
  have hleft : φ.comp (MvPolynomial.rename (Fin.castAdd P'.n)) =
      (Algebra.TensorProduct.includeLeft : P.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring).comp
        P.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, φ, MvPolynomial.aeval_X, Fin.append_left,
      Algebra.TensorProduct.includeLeft_apply]
  have hright : φ.comp (MvPolynomial.rename (Fin.natAdd P.n)) =
      (Algebra.TensorProduct.includeRight : P'.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring).comp
        P'.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, φ, MvPolynomial.aeval_X, Fin.append_right,
      Algebra.TensorProduct.includeRight_apply]
  intro x
  refine TensorProduct.inductionOn (motive := fun z : P.R.ring ⊗[ℤ] P'.R.ring => ∃ p, φ p = z) x
    (fun r r' => ?_) (fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, hp, hq]⟩)
  obtain ⟨p, rfl⟩ := P.surj r
  obtain ⟨p', rfl⟩ := P'.surj r'
  refine ⟨MvPolynomial.rename (Fin.castAdd P'.n) p * MvPolynomial.rename (Fin.natAdd P.n) p', ?_⟩
  have hl : φ (MvPolynomial.rename (Fin.castAdd P'.n) p) = P.ε p ⊗ₜ[ℤ] (1 : P'.R.ring) :=
    AlgHom.congr_fun hleft p
  have hr : φ (MvPolynomial.rename (Fin.natAdd P.n) p') = (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε p' :=
    AlgHom.congr_fun hright p'
  rw [map_mul, hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Paper: Complete Definition A.7.1.2, p. 569 ("We tensor products use disjoint lists of variables and lie over
`R ⊗_ℤ R'`"). The tensor product of two presentations: the variables of `P` followed by those of
`P'`, augmented to `R ⊗_ℤ R'`. -/
@[expose] def ZPres.tensor (P P' : ZPres) : ZPres where
  R := ZAff.tensor P.R P'.R
  n := P.n + P'.n
  ε := MvPolynomial.aeval (Fin.append (fun i ↦ P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring))
    (fun j ↦ (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j)))
  surj := tensor_surj P P'

/-- Paper: Complete Definition A.7.1.2, p. 569. The integers as an object of `𝒞`. -/
@[expose] def ZAff.int : ZAff := ⟨CommRingCat.of ℤ, ⟨0, zframe_int⟩⟩

/-- Paper: Complete Definition A.7.1.2, p. 569 ("We include the empty polynomial presentation of `S`"). The
presentation `ℤ ↠ ℤ` with no variables. -/
@[expose] def ZPres.unit : ZPres where
  R := ZAff.int
  n := 0
  ε := (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom
  surj := (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).surjective

/-- Paper: Complete Definition A.7.1.2, p. 569. The objects of `𝒫`: the class of presentations generated by
the presentations of Lemma 3.4.2 for systems of étale coordinates over `ℤ` (`IsFramed`) under
adjoining variables with specified images, renaming variables and tensor products, together with
the empty presentation.
Deviation: every presentation of the zero ring is also an object (`zero`). Lemma 3.4.2 starts from
`R ≠ 0`, so the printed generators give no presentation over the identity of the zero ring, which
is an object of `𝒞` (`ℤ → 0` is étale); the finality argument of Lemma 7.1.5 needs one. As in
Lemma 4.2.4 (p. 45), which includes the zero quotient, the arithmetic fiber of such a presentation is
zero (`primeEntry_zero`, `presFibre_zero`, `Sec7a2`).
TODO(paper-gap): Definition 7.1.2 and proof of Lemma 7.1.5, pp. 85–86 (TeX 5992, 6091–6102): the
empty affine has no presentation over `1_0` among the printed generators (see `REPORT`). -/
inductive ZPres.Generated : ZPres → Prop
  | framed {P : ZPres} : P.IsFramed → ZPres.Generated P
  | adjoin {P : ZPres} (k : ℕ) (v : Fin k → P.R.ring) : ZPres.Generated P →
      ZPres.Generated (P.adjoin k v)
  | rename {P : ZPres} {n' : ℕ} (e : Fin P.n ≃ Fin n') : ZPres.Generated P →
      ZPres.Generated (P.rename e)
  | tensor {P P' : ZPres} : ZPres.Generated P → ZPres.Generated P' →
      ZPres.Generated (P.tensor P')
  | unit : ZPres.Generated ZPres.unit
  | zero {P : ZPres} : Subsingleton P.R.ring → ZPres.Generated P

/-- Paper: Complete Definition A.7.1.2, p. 569 ("An arrow over `R → R'` is an injection of the variable sets
whose map on polynomial rings commutes with the augmentations"). An arrow of `𝒫` lying over
`f : R → R'`: an arbitrary injection of the variable sets (for instance the transposition of the
two variables of a presentation lying over the identity), whose action on the ordered exterior
symbols carries the sign of the permutation (`signedPrimeMap`, `Sec7a2`). -/
@[ext] structure ZPres.Hom (P P' : ZPres) where
  /-- The map `u(P) → u(P')` of `𝒞`. -/
  base : P.R ⟶ P'.R
  /-- The injection of variables. -/
  vars : Fin P.n ↪ Fin P'.n
  /-- The variable map commutes with the augmentations. -/
  comm : P'.ε.comp (MvPolynomial.rename vars) =
    (show P.R.ring ⟶ P'.R.ring from base).hom.toIntAlgHom.comp P.ε

/-- Paper: Complete Definition A.7.1.2, p. 569. The identity injection and composite injections commute with the
augmentations. -/
theorem ZPres.comm_laws :
    (∀ P : ZPres, P.ε.comp (MvPolynomial.rename (Function.Embedding.refl (Fin P.n))) =
      (𝟙 P.R.ring : P.R.ring ⟶ P.R.ring).hom.toIntAlgHom.comp P.ε) ∧
    ∀ {P P' P'' : ZPres} (f : ZPres.Hom P P') (g : ZPres.Hom P' P''),
      P''.ε.comp (MvPolynomial.rename (f.vars.trans g.vars)) =
        ((show P.R.ring ⟶ P'.R.ring from f.base) ≫
          (show P'.R.ring ⟶ P''.R.ring from g.base)).hom.toIntAlgHom.comp P.ε := by
  refine ⟨fun P => ?_, fun f g => ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Function.Embedding.refl_apply]
    rfl
  · apply MvPolynomial.algHom_ext
    intro i
    have hf := AlgHom.congr_fun f.comm (MvPolynomial.X i)
    have hg := AlgHom.congr_fun g.comm (MvPolynomial.X (f.vars i))
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at hf hg
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Function.Embedding.trans_apply]
    rw [hg, hf]
    rfl

/-- Paper: Complete Definition A.7.1.2, p. 569. Presentations of constant families with their arrows. -/
instance instCategoryZPresSec7a : Category ZPres where
  Hom := ZPres.Hom
  id P := ⟨𝟙 P.R, Function.Embedding.refl _, ZPres.comm_laws.1 P⟩
  comp f g := ⟨f.base ≫ g.base, f.vars.trans g.vars, ZPres.comm_laws.2 f g⟩
  id_comp f := ZPres.Hom.ext (Category.id_comp f.base) rfl
  comp_id f := ZPres.Hom.ext (Category.comp_id f.base) rfl
  assoc f g k := ZPres.Hom.ext (Category.assoc f.base g.base k.base) rfl

/-- The category `𝒫` of polynomial presentations of constant families (Definition 7.1.2). -/
local notation "𝒫" => ObjectProperty.FullSubcategory (C := ZPres) ZPres.Generated

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.2). The projection `u : 𝒫 → 𝒞`,
`(P ↠ R_S) ↦ R`. -/
@[expose] def presProj : 𝒫 ⥤ ZAff where
  obj P := P.obj.R
  map f := f.hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.7.1.2, p. 569. Non-vacuity: the empty presentation of `S` and every presentation
of Lemma 3.4.2 type over `ℤ` are objects of `𝒫`; in particular `𝒫` is nonempty, and the empty
presentation lies over `ℤ`. -/
theorem presCat_witness : ∃ P : 𝒫, (presProj.obj P).ring = CommRingCat.of ℤ ∧ P.obj.n = 0 :=
  ⟨⟨ZPres.unit, ZPres.Generated.unit⟩, rfl, rfl⟩

end Masullo.ADI.Scholze
