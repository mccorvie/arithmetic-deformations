module

public import Masullo.ArithmeticDeformations.II.Sec7f_Classical
public import Masullo.ArithmeticDeformations.II.Sec7f_PDUniversal

import Masullo.ArithmeticDeformations.II.Sec7f_LastDerivation_Imports

/-!
# The distinguished derivation on the ordinary Čech envelope

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, lines 898–916).
The coefficient module can have any size. For the distinguished derivation, the
smooth ring acts on it through the last vertex.

The public vertex API in `Sec7f_Classical` determines PD maps without exposing
the formula for a vertex in terms of a tensor inclusion. We first construct
derivations on the tensor presentation by square-zero graphs. When the smooth
algebra has free differentials, both the presentation and the vertex family
give finite free modules of the same rank. Vertex extensionality makes the
comparison surjective, hence invertible. The general case follows by retraction
from a smooth algebra with free differentials.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.PDVertical

open CategoryTheory Crystalline
open scoped TensorProduct PiTensorProduct

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Power(" A "," n ")" => ⨂[ℤ] (_ : Fin ((n : ℕ) + 1)), A

section Enlargement

/- The enlargement by a symmetric algebra follows the argument in
`StacksFrontier.RingTheory.Etale.LiftSmoothMap`. We only need the noetherian
case. We compute relative differentials directly from the symmetric algebra
universal property, as in `StacksFrontier.RingTheory.Smooth.SymmetricAlgebra`. -/

open TensorProduct

variable (R : Type) [CommRing R] (K : Type) [AddCommGroup K] [Module R K]

/-- Adjoining a finite projective module of variables is smooth over a noetherian ring. -/
private theorem smooth_sym [IsNoetherianRing R] [Module.Finite R K] [Module.Projective R K] :
    Algebra.Smooth R (SymmetricAlgebra R K) := by
  constructor
  · apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I _ f
    let q := (Ideal.Quotient.mkₐ R I).toLinearMap
    obtain ⟨g, hg⟩ := Module.projective_lifting_property q
      (f.toLinearMap.comp (SymmetricAlgebra.ι R K)) Ideal.Quotient.mk_surjective
    exact ⟨SymmetricAlgebra.lift g, SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x ↦ by
      simpa [q] using LinearMap.congr_fun hg x⟩
  · apply Algebra.FinitePresentation.of_finiteType.mp
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R K
    let b := Pi.basisFun R (Fin r)
    let f := MvPolynomial.aeval (R := R) (fun i ↦ SymmetricAlgebra.ι R K (p (b i)))
    let l : (Fin r → R) →ₗ[R] MvPolynomial (Fin r) R := b.constr R MvPolynomial.X
    have h : f.toLinearMap.comp l = (SymmetricAlgebra.ι R K).comp p :=
      b.ext fun i ↦ by simp [l, f]
    apply Algebra.FiniteType.of_surjective f
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap a => exact ⟨algebraMap _ _ a, f.commutes a⟩
    | ι k =>
      obtain ⟨y, rfl⟩ := hp k
      exact ⟨l y, LinearMap.congr_fun h y⟩
    | mul x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a * c, map_mul f a c⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a + c, map_add f a c⟩

/-- The relative differential sends a symmetric generator to the corresponding
element of the scalar extension of the generating module. -/
private theorem sym_derivation :
    let S := SymmetricAlgebra R K
    ∃ d : Derivation R S (S ⊗[R] K), ∀ k, d (SymmetricAlgebra.ι R K k) = 1 ⊗ₜ[R] k := by
  let S := SymmetricAlgebra R K
  let L := S ⊗[R] K
  let f : K →ₗ[R] TrivSqZeroExt S L :=
    (TrivSqZeroExt.inlAlgHom R S L).toLinearMap.comp (SymmetricAlgebra.ι R K) +
    ((TrivSqZeroExt.inrHom (R := S) (M := L)).restrictScalars R).comp (TensorProduct.mk R S K 1)
  let g := SymmetricAlgebra.lift f
  have hg : (TrivSqZeroExt.fstHom R S L).comp g = AlgHom.id R S := by
    apply SymmetricAlgebra.algHom_ext
    ext k
    simp [g, f, S]
  have hfst (x : S) : (g x).fst = x := AlgHom.congr_fun hg x
  let d : Derivation R S L := Derivation.mk'
    (((TrivSqZeroExt.sndHom S L).restrictScalars R).comp g.toLinearMap) (fun x y ↦ by
      change (g (x * y)).snd = x • (g y).snd + y • (g x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul])
  refine ⟨d, fun k ↦ ?_⟩
  change (g (SymmetricAlgebra.ι R K k)).snd = _
  simp [g, f, S]
  rfl

/-- The relative differentials of a symmetric algebra are the scalar extension
of its generating module. -/
private theorem sym_differentials :
    let S := SymmetricAlgebra R K
    Nonempty (KaehlerDifferential R S ≃ₗ[S] S ⊗[R] K) := by
  let S := SymmetricAlgebra R K
  obtain ⟨d, hd⟩ := sym_derivation R K
  let D := KaehlerDifferential.D R S
  let l := D.toLinearMap.comp (SymmetricAlgebra.ι R K)
  let f := l.liftBaseChange S
  let g := d.liftKaehlerDifferential
  have h (k : K) : g (D (SymmetricAlgebra.ι R K k)) = 1 ⊗ₜ[R] k :=
    (d.liftKaehlerDifferential_comp_D _).trans (hd k)
  have hfg : f.comp g = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap a => simp
    | ι k =>
      change f (g (D (SymmetricAlgebra.ι R K k))) = _
      rw [h, LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    | mul x y hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hgf : g.comp f = LinearMap.id := by
    ext k
    simp [f, l, h]
  exact ⟨LinearEquiv.ofLinearMap g f hgf hfg⟩

/-- Adding variables in a complement to Ω makes the absolute differentials free.
The relative cotangent sequence splits since the relative differentials are projective. -/
private theorem sym_basis [Algebra.Smooth ℤ R] [Module.Finite R K] [Module.Projective R K]
    [Algebra.Smooth R (SymmetricAlgebra R K)] {r : ℕ}
    (e : (Fin r → R) ≃ₗ[R] KaehlerDifferential ℤ R × K) :
    let S := SymmetricAlgebra R K
    Nonempty (Module.Basis (Fin r) S (KaehlerDifferential ℤ S)) := by
  let S := SymmetricAlgebra R K
  let W := KaehlerDifferential ℤ R
  obtain ⟨g⟩ := sym_differentials R K
  have hs := KaehlerDifferential.map_surjective ℤ R S
  obtain ⟨l, hl⟩ := (KaehlerDifferential.map ℤ R S S).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hsplit : ∃ u, (KaehlerDifferential.map ℤ R S S).comp u = LinearMap.id := ⟨l, hl⟩
  have hi : Function.Injective (KaehlerDifferential.mapBaseChange ℤ R S) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_δ_mapBaseChange ℤ R S)).mpr (Subsingleton.elim _ _)
  obtain ⟨a, _, _⟩ := (((KaehlerDifferential.exact_mapBaseChange_map ℤ R S).split_tfae
    hi hs).out 1 3).mp hsplit
  let b : KaehlerDifferential ℤ S ≃ₗ[S] (Fin r → S) :=
    a.trans (((LinearEquiv.refl S (S ⊗[R] W)).prodCongr g).trans
      ((TensorProduct.prodRight R S S W K).symm.trans
        ((LinearEquiv.baseChange R S _ _ e).symm.trans (TensorProduct.piScalarRight R S S (Fin r)))))
  exact ⟨(Pi.basisFun S (Fin r)).map b.symm⟩

/-- Take the symmetric algebra on the kernel of a split free presentation of
Ω. Its augmentation retracts the algebra inclusion. -/
private theorem smooth_retract (A : SmoothZ) :
    ∃ (B : SmoothZ) (i : A ⟶ B) (p : B ⟶ A) (r : ℕ),
      (∀ x, p.hom.hom (i.hom.hom x) = x) ∧
      Nonempty (Module.Basis (Fin r) B.obj (KaehlerDifferential ℤ B.obj)) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have := Algebra.FiniteType.isNoetherianRing ℤ A.obj
  obtain ⟨r, f, s, hf, _, hfs⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective A.obj (KaehlerDifferential ℤ A.obj)
  have t := f.exact_subtype_ker_map.split_tfae f.ker.subtype_injective hf
  have hsplit : ∃ u, f.comp u = LinearMap.id := ⟨s, hfs⟩
  obtain ⟨q, hq⟩ := (t.out 1 2).mp hsplit
  obtain ⟨e, _, _⟩ := (t.out 1 3).mp hsplit
  let K := f.ker
  have : Module.Projective A.obj K := Module.Projective.of_split K.subtype q hq
  have : Module.Finite A.obj K := Module.Finite.of_injective K.subtype K.subtype_injective
  let S := SymmetricAlgebra A.obj K
  have : Algebra.Smooth A.obj S := smooth_sym A.obj K
  let B : SmoothZ := ⟨CommRingCat.of S, Algebra.Smooth.comp ℤ A.obj S⟩
  let i : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (algebraMap A.obj S))
  let p := SymmetricAlgebra.lift (0 : K →ₗ[A.obj] A.obj)
  refine ⟨B, i, ObjectProperty.homMk (CommRingCat.ofHom p.toRingHom), r, fun x ↦ p.commutes x, ?_⟩
  exact sym_basis A.obj K (e.trans (LinearEquiv.prodComm _ _ _))

end Enlargement

section Graphs

variable {R S : Type} [CommRing R] [CommRing S] {M : Type*} [AddCommGroup M]
  [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]

private def graphHom (f : R →+* S)
    (d : letI := Module.compHom M f
         Derivation ℤ R M) : R →+* TrivSqZeroExt S M :=
  letI := Module.compHom M f
  { toFun x := (f x, d x)
    map_one' := TrivSqZeroExt.ext (map_one f) d.map_one_eq_zero
    map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (by
      change d (x * y) = f x • d y + MulOpposite.op (f y) • d x
      rw [op_smul_eq_smul]
      exact d.leibniz x y)
    map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero d)
    map_add' x y := TrivSqZeroExt.ext (map_add f x y) (map_add d x y) }

end Graphs

section VertexTest

variable {A : SmoothZ} {n : ℕ}
local notation "E" => DividedPowerEnvelope.object (envelope A n)

private theorem graphHom_pd {B : DividedPowerRing.{0}} {M : Type}
    [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
    (D : DividedPowerDerivation ℤ B (algebraMap ℤ B) M) :
    B.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers B M).choose
      (graphHom (RingHom.id B) D.toDerivation) := by
  let g := graphHom (RingHom.id B) D.toDerivation
  have hmem (x : B) (hx : x ∈ B.ideal) : g x ∈ firstOrderExtensionIdeal B M := hx
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun j hj x hx ↦ ?_⟩
  by_cases h : j = 1
  · rw [h, (firstOrderExtension_dividedPowers B M).choose.dpow_one (hmem x hx),
      B.dividedPowers.dpow_one hx]
  obtain ⟨h₁, h₂⟩ :=
    (firstOrderExtension_dividedPowers B M).choose_spec.1 j (g x) (by omega) (hmem x hx)
  exact TrivSqZeroExt.ext h₁ (h₂.trans (D.map_dpow j (Nat.pos_of_ne_zero hj) x hx).symm)

private theorem vertex_zero_small {M : Type} [AddCommGroup M] [Module E M]
    (D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M)
    (h : ∀ i x, D (vertex A (n := n) i x) = 0) (y : E) : D y = 0 := by
  let _ : Module Eᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite E).symm.toRingHom
  let _ : IsCentralScalar E M := ⟨fun _ _ ↦ rfl⟩
  let T := DividedPowerRing.of (TrivSqZeroExt E M) _
    (firstOrderExtension_dividedPowers E M).choose
  let g : E ⟶ T := DividedPowers.DPMorphism.mk' (graphHom_pd D)
  let z : E ⟶ T := DividedPowers.DPMorphism.mk'
    (firstOrderExtension_dividedPowers E M).choose_spec.2
  have he : g = z := vertex_ext g z (fun i x ↦ TrivSqZeroExt.ext rfl (h i x))
  exact congrArg (fun f : E ⟶ T ↦ TrivSqZeroExt.snd (R := E) (M := M) (f y)) he

/-- Test vanishing in the small submodule generated by the values, so the PD
graph is a permissible target of the vertex extensionality theorem. -/
private theorem vertex_zero {M : Type*} [AddCommGroup M] [Module E M]
    (D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M)
    (h : ∀ i x, D (vertex A (n := n) i x) = 0) (y : E) : D y = 0 := by
  let L := Submodule.span E (Set.range D)
  have : Small.{0} L := Submodule.small_span _
  let e := Shrink.linearEquiv.{0} E L
  let i := L.subtype.comp e.toLinearMap
  have hi : Function.Injective i := L.subtype_injective.comp e.injective
  let l := (e.symm.toLinearMap.restrictScalars ℤ).comp
    (D.toDerivation.toLinearMap.codRestrict (L.restrictScalars ℤ)
      (fun x ↦ Submodule.subset_span (Set.mem_range_self x)))
  have hl (x : E) : i (l x) = D x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨D x, Submodule.subset_span (Set.mem_range_self x)⟩)
  let d : Derivation ℤ E (Shrink.{0} L) := Derivation.mk' l (fun x y ↦ by
    apply hi
    rw [map_add, map_smul, map_smul, hl, hl, hl, D.leibniz])
  let δ : DividedPowerDerivation ℤ E (algebraMap ℤ E) (Shrink.{0} L) :=
    { toDerivation := d
      map_ringHom' := d.map_algebraMap
      map_dpow' := fun j hj x hx ↦ by
        apply hi
        change i (l _) = i (_ • l x)
        rw [map_smul, hl, hl, D.map_dpow j hj x hx] }
  have hz : δ y = 0 := vertex_zero_small δ (fun a x ↦
    hi ((hl _).trans ((h a x).trans (map_zero i).symm))) y
  exact (hl y).symm.trans ((congrArg i hz).trans (map_zero i))

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Two PD derivations of the
ordinary Čech envelope agree if they agree on every copy of the algebra. -/
theorem vertexDerivation_ext {M : Type*} [AddCommGroup M] [Module E M]
    {D D' : DividedPowerDerivation ℤ E (algebraMap ℤ E) M}
    (h : ∀ i x, D (vertex A i x) = D' (vertex A i x)) : D = D' :=
  DividedPowerDerivation.ext fun y ↦
    sub_eq_zero.mp (vertex_zero (D - D') (fun i x ↦ sub_eq_zero.mpr (h i x)) y)

end VertexTest

section Tensor

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

private def inclusion (R : Type) [CommRing R] {n : ℕ} (i : Fin (n+1)) :
    R →+* Power(R,n) :=
  (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) ↦ R) i).toRingHom

/-- Combine maps to a commutative ring by multiplying the images of the factors. -/
private theorem lift_factors (f : Fin (n+1) → R →+* S) :
    ∃ g : Power(R,n) →+* S, ∀ i x, g (inclusion R i x) = f i x := by
  let m := (MultilinearMap.mkPiAlgebra ℤ (Fin (n+1)) S).compLinearMap
    (fun i ↦ (f i).toIntAlgHom.toLinearMap)
  have hm (x : Fin (n+1) → R) : m x = ∏ i, f i (x i) := rfl
  let g := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨g.toRingHom, fun i x ↦ ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle _ i x)) = f i x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- Tensor the square-zero graphs. Their first components recover the given
structure map, so the second component has the right Leibniz rule. -/
private theorem tensor_derivation (p : Power(R,n) →+* S)
    {M : Type} [AddCommGroup M] [Module S M]
    (d : ∀ i : Fin (n+1), letI := Module.compHom M (p.comp (inclusion R i))
                          Derivation ℤ R M) :
    letI := Ring.toIntAlgebra (Power(R,n))
    letI := Module.compHom M p
    ∃ D : Derivation ℤ (Power(R,n)) M, ∀ i x, D (inclusion R i x) = d i x := by
  let _ : Module Sᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite S).symm.toRingHom
  let _ : IsCentralScalar S M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨g, hg⟩ := lift_factors (fun i ↦ graphHom (p.comp (inclusion R i)) (d i))
  -- Use the tensor product algebra instance for `algHom_ext`.
  let alg (a : Power(R,n) →+* S) : Power(R,n) →ₐ[ℤ] S :=
    { a with commutes' := RingHom.congr_fun (RingHom.ext_int
        (a.comp (algebraMap ℤ (Power(R,n)))) (algebraMap ℤ S)) }
  have h : alg ((TrivSqZeroExt.fstHom S S M).toRingHom.comp g) = alg p := by
    apply PiTensorProduct.algHom_ext
    intro i
    exact AlgHom.ext fun x ↦ congrArg TrivSqZeroExt.fst (hg i x)
  have hfst (x : Power(R,n)) : (g x).fst = p x := AlgHom.congr_fun h x
  let _ := Ring.toIntAlgebra (Power(R,n))
  let _ := Module.compHom M p
  let l := ((TrivSqZeroExt.sndHom S M).toAddMonoidHom.comp g.toAddMonoidHom).toIntLinearMap
  refine ⟨Derivation.mk' l ?_, fun i x ↦ congrArg TrivSqZeroExt.snd (hg i x)⟩
  intro x y
  change (g (x * y)).snd = p x • (g y).snd + p y • (g x).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]

end Tensor

section Operations

private def restrictDer {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Type*} [AddCommGroup M] [Module S M] (d : Derivation ℤ S M) :
    letI := Module.compHom M f
    Derivation ℤ R M :=
  letI := Module.compHom M f
  Derivation.mk' (d.toLinearMap.comp f.toIntAlgHom.toLinearMap) (fun x y ↦ by
    change d (f (x * y)) = _
    rw [map_mul]
    exact d.leibniz _ _)

variable {B T : DividedPowerRing.{0}} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

private def pullDer [Module T M] (φ : B ⟶ T)
    (D : DividedPowerDerivation ℤ T (algebraMap ℤ T) M) :
    letI := Module.compHom M φ.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) M :=
  letI := Module.compHom M φ.toRingHom
  let d := restrictDer φ.toRingHom D.toDerivation
  { toDerivation := d
    map_ringHom' := d.map_algebraMap
    map_dpow' := fun j hj x hx ↦ by
      have hx' : φ.toRingHom x ∈ T.ideal := φ.ideal_comp (Ideal.mem_map_of_mem _ hx)
      change D (φ.toRingHom (B.dividedPowers.dpow j x)) =
        φ.toRingHom (B.dividedPowers.dpow (j - 1) x) • D (φ.toRingHom x)
      rw [φ.isDPMorphism.map_dpow hx, D.map_dpow j hj _ hx', φ.isDPMorphism.map_dpow hx] }

private def mapDer [Module B M] [Module B N] (F : M →ₗ[B] N)
    (D : DividedPowerDerivation ℤ B (algebraMap ℤ B) M) :
    DividedPowerDerivation ℤ B (algebraMap ℤ B) N where
  toDerivation := F.compDer D.toDerivation
  map_ringHom' := (F.compDer D.toDerivation).map_algebraMap
  map_dpow' j hj x hx := by
    change F (D _) = _ • F (D x)
    rw [D.map_dpow j hj x hx, map_smul]

end Operations

section Coordinates

variable {R S L : Type} [CommRing R] [CommRing S] [AddCommGroup L] [Module S L]
  {r n : ℕ} (b : Module.Basis (Fin r) R (KaehlerDifferential ℤ R))
  (e : Module.Basis (Fin (n+1) × Fin r) S L)

/-- For one ring map per copy, put the universal differential in the
corresponding summand of a common free module. -/
private def blockDer (f : Fin (n+1) → R →+* S) (i : Fin (n+1)) :
    letI := Module.compHom L (f i)
    Derivation ℤ R L :=
  letI := Module.compHom L (f i)
  (b.constr R fun j ↦ e (i,j)).compDer (KaehlerDifferential.D ℤ R)

variable {M : Type*} [AddCommGroup M] [Module S M]

private theorem blockDer_iff (f : Fin (n+1) → R →+* S)
    (i : Fin (n+1)) (F : L →ₗ[S] M)
    (d : letI := Module.compHom M (f i)
         Derivation ℤ R M) :
    letI := Module.compHom M (f i)
    (∀ x, F (blockDer b e f i x) = d x) ↔
      ∀ j, F (e (i,j)) = d.liftKaehlerDifferential (b j) := by
  let _ := Module.compHom L (f i)
  let _ := Module.compHom M (f i)
  let G : L →ₗ[R] M :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun a x ↦ F.map_smul (f i a) x }
  let H := G.comp (b.constr R fun j ↦ e (i,j))
  have hb (j) : H (b j) = F (e (i,j)) := by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    rfl
  constructor
  · intro h
    have hH : H = d.liftKaehlerDifferential := by
      apply Derivation.liftKaehlerDifferential_unique
      rw [d.liftKaehlerDifferential_comp]
      exact Derivation.ext h
    exact fun j ↦ (hb j).symm.trans (LinearMap.congr_fun hH _)
  · intro h x
    have hH : H = d.liftKaehlerDifferential := b.ext fun j ↦ (hb j).trans (h j)
    exact (LinearMap.congr_fun hH (KaehlerDifferential.D ℤ R x)).trans
      (d.liftKaehlerDifferential_comp_D x)

private theorem blockDer_universal (f : Fin (n+1) → R →+* S)
    (d : ∀ i, letI := Module.compHom M (f i)
              Derivation ℤ R M) :
    ∃! F : L →ₗ[S] M, ∀ i x, F (blockDer b e f i x) = d i x := by
  let v (i : Fin (n+1)) (j : Fin r) :=
    letI := Module.compHom M (f i)
    (d i).liftKaehlerDifferential (b j)
  let F := e.constr S (Function.uncurry v)
  have hF (i j) : F (e (i,j)) = v i j := e.constr_basis _ _ _
  refine ⟨F, fun i ↦ (blockDer_iff b e f i F (d i)).mpr (hF i), fun G hG ↦ ?_⟩
  apply e.ext
  rintro ⟨i, j⟩
  exact ((blockDer_iff b e f i G (d i)).mp (hG i) j).trans (hF i j).symm

end Coordinates

section Free

variable {A : SmoothZ} {n r : ℕ}
local notation "E" => DividedPowerEnvelope.object (envelope A n)

/-- Extend the tensor derivation. Its values already generate on the images of
the single tensor factors, as can be tested in any quotient. -/
private theorem generating_derivation
    (b : Module.Basis (Fin r) A.obj (KaehlerDifferential ℤ A.obj))
    {L : Type} [AddCommGroup L] [Module E L]
    (e : Module.Basis (Fin (n+1) × Fin r) E L) :
    ∃ D : DividedPowerDerivation ℤ E (algebraMap ℤ E) L,
      ∀ U : Submodule E L, (∀ x, D x ∈ U) → U = ⊤ := by
  let p := (envelope A n).algebraMap.toRingHom
  let f := fun i : Fin (n+1) ↦ p.comp (inclusion A.obj i)
  obtain ⟨d, hd⟩ := tensor_derivation p (blockDer b e f)
  let D := extend (M := L) (envelope A n) d
  have hD (i : Fin (n+1)) (x : A.obj) : D (f i x) = blockDer b e f i x :=
    (extend_algebraMap (envelope A n) d (inclusion A.obj i x)).trans (hd i x)
  refine ⟨D, fun U hU ↦ ?_⟩
  have hq : U.mkQ = 0 := by
    apply (blockDer_universal b e f (M := L ⧸ U) (fun i ↦
      letI := Module.compHom (L ⧸ U) (f i)
      0)).unique _ (fun _ _ ↦ rfl)
    intro i x
    rw [← hD]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hU _)
  exact top_unique fun x _ ↦
    (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun hq x)

/-- The comparison from the free module on vertex differentials to that on
presentation differentials is onto by the vertex test. Being a surjective
endomorphism of a finite free module, it has a two-sided inverse. -/
private theorem free_comparison
    (b : Module.Basis (Fin r) A.obj (KaehlerDifferential ℤ A.obj))
    {L : Type} [AddCommGroup L] [Module E L] [Module.Finite E L]
    (e : Module.Basis (Fin (n+1) × Fin r) E L) :
    ∃ D : DividedPowerDerivation ℤ E (algebraMap ℤ E) L,
      ∀ i x, D (vertex A i x) = blockDer b e (vertex A) i x := by
  obtain ⟨D, hD⟩ := generating_derivation b e
  obtain ⟨F, hF⟩ := (blockDer_universal b e (vertex A)
    (fun i ↦ restrictDer (vertex A i) D.toDerivation)).exists
  have hv (i : Fin (n+1)) (x) : F (blockDer b e (vertex A) i x) = D (vertex A i x) := hF i x
  have hs : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    apply hD
    have hz (i : Fin (n+1)) (x) : mapDer F.range.mkQ D (vertex A i x) = 0 :=
      (Submodule.Quotient.mk_eq_zero F.range).mpr ⟨_, hv i x⟩
    exact fun x ↦ (Submodule.Quotient.mk_eq_zero F.range).mp
      (vertex_zero (mapDer F.range.mkQ D) hz x)
  let a := LinearEquiv.ofBijective F
    ⟨OrzechProperty.injective_of_surjective_endomorphism F hs, hs⟩
  refine ⟨mapDer a.symm.toLinearMap D, fun i x ↦ ?_⟩
  change a.symm (D (vertex A i x)) = _
  rw [← hv]
  exact a.symm_apply_apply _

private theorem exists_free
    (b : Module.Basis (Fin r) A.obj (KaehlerDifferential ℤ A.obj))
    {M : Type*} [AddCommGroup M] [Module E M]
    (d : ∀ i : Fin (n+1), letI := Module.compHom M (vertex A i)
                          Derivation ℤ A.obj M) :
    ∃ D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M,
      ∀ i x, D (vertex A i x) = d i x := by
  let e := Pi.basisFun E (Fin (n+1) × Fin r)
  obtain ⟨D, hD⟩ := free_comparison b e
  obtain ⟨F, hF⟩ := (blockDer_universal b e (vertex A) d).exists
  exact ⟨mapDer F D, fun i x ↦ (congrArg F (hD i x)).trans (hF i x)⟩

end Free

section Retraction

variable {A B : SmoothZ} {n : ℕ} {M : Type*} [AddCommGroup M]
  [Module (envelope A n).object M]

/-- Pull a prescribed derivation back to the larger algebra, using the
naturality of each vertex to identify its scalar action. -/
private def pullVertex (p : B ⟶ A) (i : Fin (n+1))
    (d : letI := Module.compHom M (vertex A i)
         Derivation ℤ A.obj M) :
    letI := Module.compHom M (reindex p (id : Fin (n+1) → _)).toRingHom
    letI := Module.compHom M (vertex B i)
    Derivation ℤ B.obj M :=
  letI := Module.compHom M (reindex p (id : Fin (n+1) → _)).toRingHom
  letI := Module.compHom M (vertex B i)
  letI := Module.compHom M (vertex A i)
  Derivation.mk' (d.toLinearMap.comp p.hom.hom.toIntAlgHom.toLinearMap) (fun x y ↦ by
    change d (p.hom.hom (x * y)) =
      reindex p id (vertex B i x) • d (p.hom.hom y) +
      reindex p id (vertex B i y) • d (p.hom.hom x)
    rw [map_mul, reindex_vertex, reindex_vertex]
    exact d.leibniz _ _)

private theorem retraction_comp (j : A ⟶ B) (p : B ⟶ A)
    (h : ∀ x, p.hom.hom (j.hom.hom x) = x) (n : ℕ) :
    (reindex p (id : Fin (n+1) → _)).toRingHom.comp (reindex j id).toRingHom =
      RingHom.id (envelope A n).object := by
  have he : reindex j (id : Fin (n+1) → _) ≫ reindex p id = 𝟙 _ := by
    apply vertex_ext
    intro i x
    change reindex p id (reindex j id (vertex A i x)) = vertex A i x
    rw [reindex_vertex, reindex_vertex, h]
    rfl
  exact congrArg (fun f : (envelope A n).object ⟶ (envelope A n).object ↦ f.toRingHom) he

end Retraction

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Derivations prescribed independently
on the copies of a smooth algebra extend uniquely to a PD derivation.
Each copy acts on the coefficients by its own vertex. -/
theorem existsUnique_vertexDerivation (A : SmoothZ) (n : ℕ)
    {M : Type*} [AddCommGroup M] [Module (envelope A n).object M]
    (d : ∀ i : Fin (n+1), letI := Module.compHom M (vertex A i)
                          Derivation ℤ A.obj M) :
    ∃! D : DividedPowerDerivation ℤ (envelope A n).object
      (algebraMap ℤ (envelope A n).object) M, ∀ i x, D (vertex A i x) = d i x := by
  obtain ⟨B, j, p, r, hp, ⟨b⟩⟩ := smooth_retract A
  let P := reindex p (id : Fin (n+1) → _)
  let J := reindex j (id : Fin (n+1) → _)
  let _ := Module.compHom M P.toRingHom
  obtain ⟨D, hD⟩ := exists_free b (M := M) (fun i ↦ pullVertex p i (d i))
  have hex :
      letI := Module.compHom M (P.toRingHom.comp J.toRingHom)
      ∃ D' : DividedPowerDerivation ℤ (envelope A n).object
        (algebraMap ℤ (envelope A n).object) M, ∀ i x, D' (vertex A i x) = d i x := by
    refine ⟨pullDer J D, fun i x ↦ ?_⟩
    change D (reindex j id (vertex A i x)) = d i x
    rw [reindex_vertex, hD]
    change d i (p.hom.hom (j.hom.hom x)) = d i x
    rw [hp]
  have he : P.toRingHom.comp J.toRingHom = RingHom.id _ := retraction_comp j p hp n
  rw [he] at hex
  obtain ⟨D', hD'⟩ := hex
  exact ⟨D', hD', fun D'' hD'' ↦ vertexDerivation_ext fun i x ↦
    (hD'' i x).trans (hD' i x).symm⟩

section Last

variable (A : SmoothZ) (n : ℕ) {M : Type*} [AddCommGroup M]
  [Module (envelope A n).object M]
  (d : letI := Module.compHom M (vertex A (Fin.last n))
       Derivation ℤ A.obj M)
local notation "E" => DividedPowerEnvelope.object (envelope A n)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A derivation on the last copy
extends uniquely by killing all the earlier copies. This includes degree zero,
where there are no earlier copies. -/
theorem existsUnique_lastDerivation :
    ∃! D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M,
      (∀ x, D (vertex A (Fin.last n) x) = d x) ∧
      ∀ i : Fin (n+1), i ≠ Fin.last n → ∀ x, D (vertex A i x) = 0 := by
  let V (i : Fin (n+1)) :=
    letI := Module.compHom M (vertex A i)
    Derivation ℤ A.obj M
  let _ (i : Fin (n+1)) : Zero (V i) :=
    letI := Module.compHom M (vertex A i)
    inferInstanceAs (Zero (Derivation ℤ A.obj M))
  let δ : ∀ i, V i := Pi.single (Fin.last n) d
  obtain ⟨D, hD, huniq⟩ := existsUnique_vertexDerivation A n (M := M) δ
  have hl : δ (Fin.last n) = d := Pi.single_eq_same _ _
  have ho (i : Fin (n+1)) (hi : i ≠ Fin.last n) : δ i = 0 := Pi.single_eq_of_ne hi _
  refine ⟨D, ⟨fun x ↦ ?_, fun i hi x ↦ ?_⟩, fun D' hD' ↦ huniq D' ?_⟩
  · rw [hD, hl]
  · rw [hD, ho i hi]
    rfl
  · intro i x
    by_cases hi : i = Fin.last n
    · subst i
      rw [hl, hD'.1]
    · rw [ho i hi, hD'.2 i hi]
      rfl

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The partial PD derivation in the
distinguished factor of the ordinary Čech envelope, before completion. -/
def lastDerivation : DividedPowerDerivation ℤ E (algebraMap ℤ E) M :=
  (existsUnique_lastDerivation A n d).exists.choose

/-- On the distinguished copy the partial derivation is the given derivation. -/
@[simp] theorem lastDerivation_vertex_last (x : A.obj) :
    lastDerivation A n d (vertex A (Fin.last n) x) = d x :=
  (existsUnique_lastDerivation A n d).exists.choose_spec.1 x

/-- Every other copy is constant for the partial derivation. -/
@[simp] theorem lastDerivation_vertex_ne_last (i : Fin (n+1)) (hi : i ≠ Fin.last n)
    (x : A.obj) : lastDerivation A n d (vertex A i x) = 0 :=
  (existsUnique_lastDerivation A n d).exists.choose_spec.2 i hi x

/-- The value at an arbitrary vertex, including in degree zero. -/
theorem lastDerivation_vertex (i : Fin (n+1)) (x : A.obj) :
    lastDerivation A n d (vertex A i x) = if i = Fin.last n then d x else 0 := by
  split
  · subst i
    exact lastDerivation_vertex_last A n d x
  · exact lastDerivation_vertex_ne_last A n d i ‹_› x

/-- The two vertex formulas characterize the PD derivation on the entire envelope. -/
theorem lastDerivation_unique (D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M)
    (hlast : ∀ x, D (vertex A (Fin.last n) x) = d x)
    (hold : ∀ i : Fin (n+1), i ≠ Fin.last n → ∀ x, D (vertex A i x) = 0) :
    D = lastDerivation A n d :=
  (existsUnique_lastDerivation A n d).unique ⟨hlast, hold⟩
    (existsUnique_lastDerivation A n d).exists.choose_spec

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The divided power chain rule
for the partial derivation, indexed by the predecessor of the positive order. -/
theorem lastDerivation_dpow (k : ℕ) (x : E) (hx : x ∈ (envelope A n).object.ideal) :
    lastDerivation A n d ((envelope A n).object.dividedPowers.dpow (k + 1) x) =
      (envelope A n).object.dividedPowers.dpow k x • lastDerivation A n d x :=
  (lastDerivation A n d).map_dpow (k + 1) (Nat.succ_pos k) x hx

end Last

section Naturality

variable {A B : SmoothZ} {n m : ℕ} (f : A ⟶ B) (u : Fin (n+1) → Fin (m+1))
  {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module (envelope A n).object M] [Module (envelope B m).object N]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A simultaneous relabelling and
algebra map commutes with the distinguished derivations whenever the last
vertex is preserved, no other vertex lands there, and the semilinear
coefficient map intertwines the prescribed derivations. -/
theorem lastDerivation_natural
    (hlast : u (Fin.last n) = Fin.last m)
    (hold : ∀ i, i ≠ Fin.last n → u i ≠ Fin.last m)
    (F : M →ₛₗ[(reindex f u).toRingHom] N)
    (d : letI := Module.compHom M (vertex A (Fin.last n))
         Derivation ℤ A.obj M)
    (d' : letI := Module.compHom N (vertex B (Fin.last m))
          Derivation ℤ B.obj N)
    (hd : ∀ a, F (d a) = d' (f.hom.hom a)) (x : (envelope A n).object) :
    F (lastDerivation A n d x) = lastDerivation B m d' (reindex f u x) := by
  let _ := Module.compHom N (reindex f u).toRingHom
  let G : M →ₗ[(envelope A n).object] N :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := F.map_smulₛₗ }
  have h : mapDer G (lastDerivation A n d) =
      pullDer (reindex f u) (lastDerivation B m d') := by
    apply vertexDerivation_ext
    intro i a
    change F (lastDerivation A n d (vertex A i a)) =
      lastDerivation B m d' (reindex f u (vertex A i a))
    rw [reindex_vertex]
    by_cases hi : i = Fin.last n
    · subst i
      rw [hlast, lastDerivation_vertex_last, lastDerivation_vertex_last, hd]
    · rw [lastDerivation_vertex_ne_last _ _ _ _ hi,
        lastDerivation_vertex_ne_last _ _ _ _ (hold i hi), map_zero]
  exact congrArg (fun D : DividedPowerDerivation ℤ (envelope A n).object
    (algebraMap ℤ (envelope A n).object) N ↦ D x) h

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. If every source vertex maps to
an old copy, the entire image of the source PD envelope is constant. -/
theorem lastDerivation_zero_on_image (hold : ∀ i, u i ≠ Fin.last m)
    (d : letI := Module.compHom N (vertex B (Fin.last m))
         Derivation ℤ B.obj N)
    (x : (envelope A n).object) :
    lastDerivation B m d (reindex f u x) = 0 := by
  refine envelopeDerivation_zero_on_image (envelope A n) (envelope B m).object
    (reindex f u) (lastDerivation B m d) ?_ x
  let _ := Module.compHom N (reindex f u).toRingHom
  intro p
  refine vertex_zero (pullDer (reindex f u) (lastDerivation B m d)) ?_
    ((envelope A n).algebraMap.toRingHom p)
  intro i a
  change lastDerivation B m d (reindex f u (vertex A i a)) = 0
  rw [reindex_vertex, lastDerivation_vertex_ne_last _ _ _ _ (hold i)]

end Naturality

end Masullo.ADII.Affine.ClassicalCech.PDVertical
