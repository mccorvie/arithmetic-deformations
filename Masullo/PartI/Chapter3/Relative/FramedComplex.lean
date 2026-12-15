module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Masullo.PartI.Chapter3.Relative.FramedComplex_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.3, pp. 26–28 (TeX lines 1735–1925). The relative complex and its
cohomology: étale frames over ℤ and their constant lifts, relative étale systems of
parameters, the relative Aomoto–Jackson complex, Theorem 9.3.1 (Conjectures 7.1 and
7.2) on smooth affine algebras, and the base-direction operators of Corollary 9.3.2.

Model: the coefficient ring `R⟦h⟧` of the manuscript is the completed constant lift
`hat(S ⊗ R) = R[q]^∧_h`, as in §9.1 (`Sec9b`). The global assertions of Theorem 9.3.1
(proper smooth `X/R`) and Corollary 9.3.2, which take derived global sections on the small
étale site of `X`, are stated in `Sec9e2`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Masullo.ADII.Higher
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))
attribute [local instance] HasDerivedCategory.standard

section Sweep365Helpers

/-- Étale coordinates on `B` over `ℤ` base change to étale coordinates on `S ⊗ B` over `S`
(the argument of the private `s9a_etale_baseChange` of `Sec9a`). -/
private theorem s9e_etale_baseChange {d : ℕ} {B : Type} [CommRing B]
    (x : MvPolynomial (Fin d) ℤ →ₐ[ℤ] B) (hx : x.toRingHom.Etale) :
    (MvPolynomial.aeval (fun i => (1 : S) ⊗ₜ[ℤ] x (MvPolynomial.X i)) :
      MvPolynomial (Fin d) S →ₐ[S] S ⊗[ℤ] B).toRingHom.Etale := by
  let P0 := MvPolynomial (Fin d) ℤ
  let _ : Algebra P0 B := x.toRingHom.toAlgebra
  let m : P0 ⊗[ℤ] S →ₐ[ℤ] B ⊗[ℤ] S := Algebra.TensorProduct.map x (AlgHom.id ℤ S)
  let _ : Algebra (P0 ⊗[ℤ] S) (B ⊗[ℤ] S) := m.toRingHom.toAlgebra
  have : IsScalarTower P0 (P0 ⊗[ℤ] S) (B ⊗[ℤ] S) :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
      exact (Algebra.TensorProduct.map_tmul x (AlgHom.id ℤ S) p 1).symm)
  have hpo : Algebra.IsPushout P0 B (P0 ⊗[ℤ] S) (B ⊗[ℤ] S) :=
    Algebra.IsPushout.tensorProduct_tensorProduct ℤ S P0 B
      (RingHom.ext fun s => (Algebra.TensorProduct.map_tmul x (AlgHom.id ℤ S) 1 s).trans
        (by rw [map_one, AlgHom.id_apply]; rfl))
  have hm : m.toRingHom.Etale :=
    RingHom.Etale.isStableUnderBaseChange P0 B (P0 ⊗[ℤ] S) (B ⊗[ℤ] S) hx
  let e1 : MvPolynomial (Fin d) S ≃+* P0 ⊗[ℤ] S :=
    ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ S).symm.toRingEquiv).trans
      (Algebra.TensorProduct.comm ℤ S P0).toRingEquiv
  let e2 : B ⊗[ℤ] S ≃+* S ⊗[ℤ] B := (Algebra.TensorProduct.comm ℤ B S).toRingEquiv
  have h1 : (m.toRingHom.comp e1.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e1.bijective) hm
  have h2 : (e2.toRingHom.comp (m.toRingHom.comp e1.toRingHom)).Etale :=
    RingHom.Etale.stableUnderComposition _ _ h1 (RingHom.Etale.of_bijective e2.bijective)
  have heq : (MvPolynomial.aeval (fun i => (1 : S) ⊗ₜ[ℤ] x (MvPolynomial.X i)) :
      MvPolynomial (Fin d) S →ₐ[S] S ⊗[ℤ] B).toRingHom =
      e2.toRingHom.comp (m.toRingHom.comp e1.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have a1 : (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ S).symm (MvPolynomial.C s) =
          s ⊗ₜ[ℤ] (1 : P0) :=
        (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ S).symm.commutes s
      change _ = (Algebra.TensorProduct.comm ℤ B S) ((Algebra.TensorProduct.map x (AlgHom.id ℤ S))
        ((Algebra.TensorProduct.comm ℤ S P0)
          ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ S).symm (MvPolynomial.C s))))
      rw [a1, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.comm_tmul, map_one, AlgHom.id_apply]
      exact MvPolynomial.aeval_C _ s
    · intro i
      change _ = (Algebra.TensorProduct.comm ℤ B S) ((Algebra.TensorProduct.map x (AlgHom.id ℤ S))
        ((Algebra.TensorProduct.comm ℤ S P0)
          ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) ℤ S).symm (MvPolynomial.X i))))
      rw [MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, AlgHom.id_apply]
      exact MvPolynomial.aeval_X _ i
  rw [heq]
  exact h2

/-- The polynomial augmentation `S ⊗ R → R`, `q ↦ 1`. -/
private def s9e_augPoly (R : Type) [CommRing R] : S ⊗[ℤ] R →+* R :=
  (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ => Commute.all _ _)).toRingHom

private theorem s9e_augPoly_h (R : Type) [CommRing R] :
    s9e_augPoly R (algebraMap S (S ⊗[ℤ] R) h) = 0 := by
  simp only [s9e_augPoly, h, Algebra.TensorProduct.algebraMap_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
    Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one,
    sub_self]

private theorem s9e_augPoly_tmul (R : Type) [CommRing R] (r : R) :
    s9e_augPoly R ((1 : S) ⊗ₜ[ℤ] r) = r := by
  simp only [s9e_augPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.coe_id, id_eq]

/-- The augmentation `hat(S ⊗ R) → R`: reduction modulo `h`, then `q ↦ 1`. -/
private def s9e_aug (R : Type) [CommRing R] : hat(S ⊗[ℤ] R) →+* R :=
  (Ideal.Quotient.lift _ (s9e_augPoly R) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, s9e_augPoly_h, mul_zero])).comp (AdicCompletion.evalOneₐ _).toRingHom

private theorem s9e_aug_of (R : Type) [CommRing R] (a : S ⊗[ℤ] R) :
    s9e_aug R (algebraMap (S ⊗[ℤ] R) hat(S ⊗[ℤ] R) a) = s9e_augPoly R a :=
  rfl

private theorem s9e_aug_h (R : Type) [CommRing R] :
    s9e_aug R (algebraMap S hat(S ⊗[ℤ] R) h) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) hat(S ⊗[ℤ] R), s9e_aug_of, s9e_augPoly_h]

/-- The completed constant lift of a nonzero ring is nonzero. -/
private theorem s9e_one_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    (1 : hat(S ⊗[ℤ] R)) ≠ 0 :=
  fun h1 => one_ne_zero ((map_one (s9e_aug R)).symm.trans
    ((congrArg (s9e_aug R) h1).trans (map_zero _)))

/-- The joint coordinates of an étale base framing and an étale fibre chart are étale. -/
private theorem s9e_total_etale_aux {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (x : MvPolynomial (Fin d) ℤ →ₐ[ℤ] R) (hx : x.toRingHom.Etale)
    (y : MvPolynomial (Fin e) R →ₐ[R] E) (hy : y.toRingHom.Etale) :
    (MvPolynomial.aeval (Fin.append (fun j => algebraMap R E (x (MvPolynomial.X j)))
      (fun j => y (MvPolynomial.X j))) : MvPolynomial (Fin (d + e)) ℤ →ₐ[ℤ] E).toRingHom.Etale := by
  let P0 := MvPolynomial (Fin d) ℤ
  let _ : Algebra P0 R := x.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R) :=
    MvPolynomial.algebraMvPolynomial
  have hm : (algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)).Etale :=
    RingHom.Etale.isStableUnderBaseChange P0 R (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R) hx
  let e0 : MvPolynomial (Fin (d + e)) ℤ ≃+* MvPolynomial (Fin e) P0 :=
    ((MvPolynomial.renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin e)))).trans
      (MvPolynomial.sumAlgEquiv ℤ (Fin e) (Fin d))).toRingEquiv
  have h1 : ((algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)).comp
      e0.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e0.bijective) hm
  have h2 : (y.toRingHom.comp ((algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)).comp
      e0.toRingHom)).Etale :=
    RingHom.Etale.stableUnderComposition _ _ h1 hy
  have heq : (MvPolynomial.aeval (Fin.append (fun j => algebraMap R E (x (MvPolynomial.X j)))
      (fun j => y (MvPolynomial.X j))) : MvPolynomial (Fin (d + e)) ℤ →ₐ[ℤ] E).toRingHom =
      y.toRingHom.comp ((algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)).comp
        e0.toRingHom) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have a1 : e0 (MvPolynomial.X (Fin.castAdd e j)) = MvPolynomial.C (MvPolynomial.X j) := by
        change MvPolynomial.sumAlgEquiv ℤ (Fin e) (Fin d) (MvPolynomial.renameEquiv ℤ
          (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin e)))
          (MvPolynomial.X (Fin.castAdd e j))) = _
        rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply,
          Sum.swap_inl, MvPolynomial.sumAlgEquiv_X_inr]
      change MvPolynomial.aeval _ (MvPolynomial.X (Fin.castAdd e j)) =
        y (algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)
          (e0 (MvPolynomial.X (Fin.castAdd e j))))
      rw [a1, MvPolynomial.aeval_X, Fin.append_left, MvPolynomial.algebraMap_def,
        MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    · have a1 : e0 (MvPolynomial.X (Fin.natAdd d j)) = MvPolynomial.X j := by
        change MvPolynomial.sumAlgEquiv ℤ (Fin e) (Fin d) (MvPolynomial.renameEquiv ℤ
          (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin e)))
          (MvPolynomial.X (Fin.natAdd d j))) = _
        rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply,
          Sum.swap_inr, MvPolynomial.sumAlgEquiv_X_inl]
      change MvPolynomial.aeval _ (MvPolynomial.X (Fin.natAdd d j)) =
        y (algebraMap (MvPolynomial (Fin e) P0) (MvPolynomial (Fin e) R)
          (e0 (MvPolynomial.X (Fin.natAdd d j))))
      rw [a1, MvPolynomial.aeval_X, Fin.append_right, MvPolynomial.algebraMap_def,
        MvPolynomial.map_X]
  rw [heq]
  exact h2

end Sweep365Helpers

section Sweep365DeRham

open KaehlerDifferential

variable {R0 A' : Type} [CommRing R0] [CommRing A'] [Algebra R0 A']

private theorem s9e_drExt {M : Type} [AddCommGroup M] [Module R0 M] {p : ℕ}
    {f g : ⋀[A']^p (Ω[A'⁄R0]) →ₗ[R0] M}
    (h : ∀ b : Fin (p + 1) → A',
      f (b 0 • exteriorPower.ιMulti A' p fun i => D R0 A' (b i.succ)) =
        g (b 0 • exteriorPower.ιMulti A' p fun i => D R0 A' (b i.succ))) : f = g :=
  LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := R0) (D R0 A')
    (span_range_derivation R0 A') p) (by rintro _ ⟨b, rfl⟩; exact h b)

variable {B' : Type} [CommRing B'] [Algebra R0 B'] [Algebra A' B'] [IsScalarTower R0 A' B']

/-- Cross-ring exterior power of the Kähler map `Ω[A'/R0] → Ω[B'/R0]`. -/
private def s9e_drMapExt (n : ℕ) : ⋀[A']^n (Ω[A'⁄R0]) →ₗ[A'] ⋀[B']^n (Ω[B'⁄R0]) :=
  exteriorPower.alternatingMapLinearEquiv
    (({ (exteriorPower.ιMulti B' n (M := Ω[B'⁄R0])).toMultilinearMap.restrictScalars A' with
        map_eq_zero_of_eq' := fun v _ _ h hij =>
          (exteriorPower.ιMulti B' n).map_eq_zero_of_eq v h hij } :
      Ω[B'⁄R0] [⋀^Fin n]→ₗ[A'] ⋀[B']^n (Ω[B'⁄R0])).compLinearMap (map R0 R0 A' B'))

private theorem s9e_drMapExt_ιMulti (n : ℕ) (ω : Fin n → Ω[A'⁄R0]) :
    s9e_drMapExt (B' := B') n (exteriorPower.ιMulti A' n ω) =
      exteriorPower.ιMulti B' n (fun i => map R0 R0 A' B' (ω i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem s9e_drMapExt_smul_ιMulti_D (n : ℕ) (b : A') (x : Fin n → A') :
    s9e_drMapExt (B' := B') n (b • exteriorPower.ιMulti A' n (fun i => D R0 A' (x i))) =
      algebraMap A' B' b •
        exteriorPower.ιMulti B' n (fun i => D R0 B' (algebraMap A' B' (x i))) := by
  rw [map_smul, s9e_drMapExt_ιMulti, algebraMap_smul]
  simp only [map_D]

private theorem s9e_drMapExt_d (p : ℕ) (ω : ⋀[A']^p (Ω[A'⁄R0])) :
    s9e_drMapExt (B' := B') (p + 1) (deRhamDifferential (A := R0) p ω) =
      deRhamDifferential (A := R0) (B := B') p (s9e_drMapExt p ω) := by
  have key : ((s9e_drMapExt (R0 := R0) (A' := A') (B' := B') (p + 1)).restrictScalars R0) ∘ₗ
      deRhamDifferential (A := R0) (B := A') p =
      deRhamDifferential (A := R0) (B := B') p ∘ₗ
        ((s9e_drMapExt (R0 := R0) (A' := A') (B' := B') p).restrictScalars R0) := by
    refine s9e_drExt fun b => ?_
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply]
    rw [deRhamDifferential_smul_ιMulti_D p b, s9e_drMapExt_ιMulti, map_smul, s9e_drMapExt_ιMulti]
    simp only [map_D]
    simpa only [algebraMap_smul] using
      (deRhamDifferential_smul_ιMulti_D (A := R0) (B := B') p fun i => algebraMap A' B' (b i)).symm
  exact LinearMap.congr_fun key ω

variable (R0 A' B') in
/-- The cochain map of relative de Rham complexes induced by `A' → B'` over `R0`. -/
private def s9e_drComplexMap : deRhamComplex R0 A' ⟶ deRhamComplex R0 B' :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom
      ((s9e_drMapExt (R0 := R0) (A' := A') (B' := B') p).restrictScalars R0))
    fun p => by
      ext ω
      simp only [deRhamComplex_d]
      exact s9e_drMapExt_d p ω

end Sweep365DeRham

section Sweep365Etale

private theorem s9e_hIdeal_map {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] (f : A →ₐ[S] T) :
    (hIdeal(A)).map f.toRingHom = hIdeal(T) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : T => Ideal.span {x}) (f.commutes h)

private theorem s9e_hCompletion_complete {A : Type*} [CommRing A] [Algebra S A] :
    IsAdicComplete (hIdeal(hat(A))) (hat(A)) := by
  let i := IsScalarTower.toAlgHom S A (hat(A))
  rw [← s9e_hIdeal_map i]
  change IsAdicComplete ((hIdeal(A)).map (algebraMap A (hat(A)))) (hat(A))
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem s9e_hCompletion_hom_ext {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] [IsHausdorff (hIdeal(T)) T]
    {f g : hat(A) →ₐ[S] T} (hfg : ∀ x : A, f (algebraMap A _ x) = g (algebraMap A _ x)) :
    f = g := by
  apply AdicCompletion.algHom_ext_of_isHausdorff (hIdeal(A)) (Submodule.fg_span_singleton _)
    (hIdeal(T)) f g hfg
  intro x hx
  let p := f.comp (IsScalarTower.toAlgHom S A (hat(A)))
  rw [← s9e_hIdeal_map p]
  exact Ideal.mem_map_of_mem p.toRingHom hx

private theorem s9e_etale_hom_ext_mod {B A T : Type*}
    [CommRing B] [CommRing A] [CommRing T] [Algebra S B] [Algebra S A] [Algebra S T]
    (I : Ideal T) [IsHausdorff I T]
    (g : B →ₐ[S] A) (hg : g.toRingHom.Etale) (u v : A →ₐ[S] T)
    (hcoord : u.comp g = v.comp g)
    (hmod : ∀ x, Ideal.Quotient.mk (I) (u x) = Ideal.Quotient.mk (I) (v x)) :
    u = v := by
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra B T := (v.comp g).toRingHom.toAlgebra
  let : Algebra.Etale B A := hg
  let uB : A →ₐ[B] T := { u.toRingHom with commutes' := AlgHom.congr_fun hcoord }
  let vB : A →ₐ[B] T := { v.toRingHom with commutes' := fun _ => rfl }
  have hsep : (⨅ n : ℕ, (I) ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := I) (M := T) inferInstance)
  have eq := Algebra.FormallyUnramified.ext_of_iInf (I) hsep (g₁ := uB) (g₂ := vB) hmod
  exact AlgHom.ext fun x => AlgHom.congr_fun eq x

private theorem s9e_hCompletion_ker_evalOne {A : Type*} [CommRing A] [Algebra S A] :
    RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(A))).toRingHom = hIdeal(hat(A)) := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _)]
  exact s9e_hIdeal_map (IsScalarTower.toAlgHom S A (hat(A)))

end Sweep365Etale

section Sweep365Shift

variable {d n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]

/-- Formal étaleness: an `S`-algebra map of completed framed algebras intertwines two
endomorphisms which are the identity modulo `h` as soon as it does so on the coordinates. -/
private theorem s9e_intertwine (F : EtaleFrame d A) (Φ : hat(A) →ₐ[S] hat(B))
    (σ : hat(A) →ₐ[S] hat(A)) (τ : hat(B) →ₐ[S] hat(B))
    (hσ : ∀ x, AdicCompletion.evalOneₐ (hIdeal(A)) (σ x) = AdicCompletion.evalOneₐ _ x)
    (hτ : ∀ x, AdicCompletion.evalOneₐ (hIdeal(B)) (τ x) = AdicCompletion.evalOneₐ _ x)
    (hcoord : ∀ i, τ (Φ (F.t i)) = Φ (σ (F.t i))) (r : hat(A)) :
    τ (Φ r) = Φ (σ r) := by
  have : IsAdicComplete (hIdeal(hat(B))) (hat(B)) := s9e_hCompletion_complete
  let inc := IsScalarTower.toAlgHom S A (hat(A))
  have hmemτ (y : hat(B)) : τ y - y ∈ hIdeal(hat(B)) := by
    rw [← s9e_hCompletion_ker_evalOne, RingHom.mem_ker]
    change AdicCompletion.evalOneₐ _ (τ y - y) = 0
    rw [map_sub, hτ, sub_self]
  have hmemσ (x : hat(A)) : Φ (σ x) - Φ x ∈ hIdeal(hat(B)) := by
    have hx : σ x - x ∈ hIdeal(hat(A)) := by
      rw [← s9e_hCompletion_ker_evalOne, RingHom.mem_ker]
      change AdicCompletion.evalOneₐ _ (σ x - x) = 0
      rw [map_sub, hσ, sub_self]
    rw [← map_sub, ← s9e_hIdeal_map Φ]
    exact Ideal.mem_map_of_mem Φ.toRingHom hx
  have eq : τ.comp Φ = Φ.comp σ := by
    apply s9e_hCompletion_hom_ext
    have H : (τ.comp Φ).comp inc = (Φ.comp σ).comp inc := by
      apply s9e_etale_hom_ext_mod (hIdeal(hat(B))) F.g F.etale
      · apply MvPolynomial.algHom_ext
        intro i
        exact hcoord i
      · intro x
        apply Ideal.Quotient.eq.mpr
        have e : τ (Φ (inc x)) - Φ (σ (inc x)) =
            (τ (Φ (inc x)) - Φ (inc x)) - (Φ (σ (inc x)) - Φ (inc x)) := by ring
        change τ (Φ (inc x)) - Φ (σ (inc x)) ∈ _
        rw [e]
        exact Ideal.sub_mem _ (hmemτ _) (hmemσ _)
    exact AlgHom.congr_fun H
  exact AlgHom.congr_fun eq r

/-- A Jackson derivative is linear over elements fixed by its dilation. -/
private theorem s9e_partial_fixed (G : EtaleFrame n B) (k : Fin n) (b v : hat(B))
    (hb : G.shift k b = b) : G.partialOp k (b * v) = b * G.partialOp k v := by
  apply G.ht_regular k
  change algebraMap S _ h * G.t k * G.partialOp k (b * v) =
    algebraMap S _ h * G.t k * (b * G.partialOp k v)
  rw [G.partial_difference, map_mul, hb, mul_left_comm, G.partial_difference, mul_sub]

/-- The twisted Leibniz rule against the image of an equivariant map. -/
private theorem s9e_partial_leibniz (F : EtaleFrame d A) (G : EtaleFrame n B)
    (Φ : hat(A) →ₐ[S] hat(B)) (i : Fin d) (k : Fin n) (ht : Φ (F.t i) = G.t k)
    (r : hat(A)) (v : hat(B)) (hr : G.shift k (Φ r) = Φ (F.shift i r)) :
    G.partialOp k (Φ r * v) =
      Φ (F.partialOp i r) * v + Φ (F.shift i r) * G.partialOp k v := by
  apply G.ht_regular k
  change algebraMap S _ h * G.t k * G.partialOp k (Φ r * v) =
    algebraMap S _ h * G.t k * (Φ (F.partialOp i r) * v + Φ (F.shift i r) * G.partialOp k v)
  have h1 : algebraMap S _ h * G.t k * Φ (F.partialOp i r) = Φ (F.shift i r) - Φ r := by
    rw [← ht, ← Φ.commutes, ← map_mul, ← map_mul, F.partial_difference, map_sub]
  rw [G.partial_difference, map_mul, hr, mul_add, ← mul_assoc, h1, mul_left_comm,
    G.partial_difference]
  ring

/-- A nonzero completed framed algebra has nonzero Jackson derivatives. -/
private theorem s9e_partial_ne_zero (G : EtaleFrame n B) (k : Fin n) (hnt : (1 : hat(B)) ≠ 0) :
    G.partialOp k ≠ 0 := by
  intro h0
  have hd := G.partial_difference k (G.t k)
  rw [h0, LinearMap.zero_apply, mul_zero, G.shift_t, ite_eq_left rfl] at hd
  have hq : h = (Polynomial.X : S) - 1 := rfl
  have hq' : algebraMap S hat(B) h = algebraMap S hat(B) Polynomial.X - 1 :=
    (congrArg (algebraMap S hat(B)) hq).trans (by rw [map_sub, map_one])
  have h1 : algebraMap S hat(B) h * G.t k * 1 = algebraMap S hat(B) h * G.t k * 0 := by
    rw [mul_one, mul_zero, hq', sub_mul, one_mul]
    exact hd.symm
  exact hnt (G.ht_regular k h1)

end Sweep365Shift

/-! ### Étale frames over ℤ -/

/-- Paper: ADII §9.3 and §9.4, pp. 26 and 28. An étale frame `x = (x₁,…,x_d)` of a ring
`R` over the integers: a ℤ-algebra map `ℤ[x₁,…,x_d] → R` which is étale. Its existence
makes `R` smooth over ℤ. -/
structure ZFrame (d : ℕ) (R : Type) [CommRing R] where
  /-- The coordinate map `ℤ[x₁,…,x_d] → R`. -/
  x : MvPolynomial (Fin d) ℤ →ₐ[ℤ] R
  /-- The coordinate map is étale. -/
  etale : x.toRingHom.Etale

namespace ZFrame

variable {d : ℕ} {R : Type} [CommRing R]

/-- Paper: ADII §9.4, p. 28. The coordinate map of the constant lift `S ⊗ R = R[q]`:
`xᵢ ↦ 1 ⊗ xᵢ`, extended `S`-linearly. -/
@[expose] def liftMap (F : ZFrame d R) : P[d] →ₐ[S] S ⊗[ℤ] R :=
  MvPolynomial.aeval fun i => (1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X i)

/-- Paper: ADII §9.4, p. 28. The coordinate map of the constant lift is étale, being the
base change of `F.x` along `ℤ → S`. -/
theorem liftMap_etale (F : ZFrame d R) : F.liftMap.toRingHom.Etale :=
  s9e_etale_baseChange F.x F.etale

/-- Paper: ADII §9.4, p. 28. The constant lift of an étale frame: the étale frame of
`S ⊗ R` over the toric base with the same coordinates. Its completed algebra
`hat(S ⊗ R)` is the manuscript's `A = R⟦h⟧`, its lifted dilations are the `γᵢ` with
`γᵢ(xⱼ) = q^{δᵢⱼ} xⱼ`, and its Jackson derivatives are the `∂_{q,i}`. -/
@[expose] def lift (F : ZFrame d R) : EtaleFrame d (S ⊗[ℤ] R) :=
  ⟨F.liftMap, F.liftMap_etale⟩

/-- Paper: ADII §9.4, p. 28. Characterizing lemma: the lifted coordinates are `1 ⊗ xᵢ`. -/
theorem lift_g_X (F : ZFrame d R) (i : Fin d) :
    F.lift.g (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

/-- Paper: ADII §9.4, p. 28. The identity frame of a polynomial ring over ℤ. -/
@[expose] def polynomial (d : ℕ) : ZFrame d (MvPolynomial (Fin d) ℤ) :=
  ⟨AlgHom.id ℤ _, RingHom.Etale.of_bijective Function.bijective_id⟩

/-- Paper: ADII §9.4, p. 28. Non-vacuity witness: the identity frame of `ℤ[x₁,…,x_d]` is an
étale frame of a nonzero ring, and its lifted coordinates are nonzero in the completed
constant lift. -/
theorem polynomial_witness (d : ℕ) (i : Fin d) :
    Nontrivial (MvPolynomial (Fin d) ℤ) ∧ (polynomial d).lift.t i ≠ 0 := by
  refine ⟨inferInstance, fun h0 => ?_⟩
  have h1 := congrArg (s9e_aug (MvPolynomial (Fin d) ℤ)) h0
  change s9e_aug _ (algebraMap _ _ ((polynomial d).lift.g (MvPolynomial.X i))) = s9e_aug _ 0 at h1
  rw [lift_g_X, s9e_aug_of, s9e_augPoly_tmul, map_zero] at h1
  exact MvPolynomial.X_ne_zero i h1

end ZFrame

/-! ### Smooth algebras over a base and relative frames -/

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Smooth `R`-algebras, as a property of commutative
`R`-algebras. -/
@[expose] def smoothAlgebras (R : Type) [CommRing R] : ObjectProperty (CommAlgCat.{0} R) :=
  fun E => Algebra.Smooth R E

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Non-vacuity witness: the base itself is a smooth
`R`-algebra. -/
theorem smoothAlgebras_self (R : Type) [CommRing R] : smoothAlgebras R (CommAlgCat.of R R) := by
  change Algebra.Smooth R R
  constructor <;> infer_instance

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. An étale system of parameters over the framed base:
an étale framing `A₀ = ℤ[t₁,…,t_d] → R` of the base and an étale `R`-algebra map
`R[y₁,…,y_e] → E`. -/
structure RelFrame (d e : ℕ) (R E : Type) [CommRing R] [CommRing E] [Algebra R E] where
  /-- The étale framing of the base. -/
  base : ZFrame d R
  /-- The fibre parameters. -/
  y : MvPolynomial (Fin e) R →ₐ[R] E
  /-- The fibre parameters are étale over `R`. -/
  etale : y.toRingHom.Etale

namespace RelFrame

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The joint coordinates on `E`: the common
block `t₁,…,t_d` from the base, followed by the fibre variables `y₁,…,y_e`. -/
@[expose] def coords (L : RelFrame d e R E) : Fin (d + e) → E :=
  Fin.append (fun j => algebraMap R E (L.base.x (MvPolynomial.X j))) (fun j => L.y (MvPolynomial.X j))

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The joint coordinate map
`ℤ[t, y] → R[y] → E` is étale, as a composite of a base change of the étale base
framing and the étale fibre chart. -/
theorem total_etale (L : RelFrame d e R E) :
    (MvPolynomial.aeval L.coords : MvPolynomial (Fin (d + e)) ℤ →ₐ[ℤ] E).toRingHom.Etale :=
  s9e_total_etale_aux L.base.x L.base.etale L.y L.etale

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The joint étale frame of `E` over ℤ. -/
@[expose] def total (L : RelFrame d e R E) : ZFrame (d + e) E :=
  ⟨MvPolynomial.aeval L.coords, L.total_etale⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative Jackson derivatives: those of the joint
constant frame in the last block of fibre variables only. -/
@[expose] def relPartial (L : RelFrame d e R E) (j : Fin e) :
    hat(S ⊗[ℤ] E) →ₗ[S] hat(S ⊗[ℤ] E) :=
  L.total.lift.partialOp (Fin.natAdd d j)

end RelFrame

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The map of completed constant lifts
`R⟦h⟧ → E⟦h⟧` induced by the structure map `R → E`. -/
@[expose] def baseMap (R E : Type) [CommRing R] [CommRing E] [Algebra R E] :
    hat(S ⊗[ℤ] R) →ₐ[S] hat(S ⊗[ℤ] E) :=
  AdicCompletion.mapₐ
    (Algebra.TensorProduct.map (AlgHom.id S S) ((IsScalarTower.toAlgHom R R E).restrictScalars ℤ))
    (by
      rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx, SetLike.mem_coe, Ideal.mem_comap, AlgHom.commutes]
      exact Ideal.mem_span_singleton_self _)

section Sweep365BaseMap

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]

/-- The base map sends the base coordinates to the first block of joint coordinates. -/
private theorem s9e_baseMap_t (L : RelFrame d e R E) (i : Fin d) :
    baseMap R E (L.base.lift.t i) = L.total.lift.t (Fin.castAdd e i) := by
  have key : Algebra.TensorProduct.map (AlgHom.id S S)
      ((IsScalarTower.toAlgHom R R E).restrictScalars ℤ) (L.base.lift.g (MvPolynomial.X i)) =
      L.total.lift.g (MvPolynomial.X (Fin.castAdd e i)) := by
    rw [ZFrame.lift_g_X, ZFrame.lift_g_X, Algebra.TensorProduct.map_tmul]
    change (1 : S) ⊗ₜ[ℤ] algebraMap R E (L.base.x (MvPolynomial.X i)) =
      (1 : S) ⊗ₜ[ℤ] MvPolynomial.aeval L.coords (MvPolynomial.X (Fin.castAdd e i))
    rw [MvPolynomial.aeval_X]
    exact congrArg _ (Fin.append_left (fun j => algebraMap R E (L.base.x (MvPolynomial.X j)))
      (fun j => L.y (MvPolynomial.X j)) i).symm
  exact (AdicCompletion.mapₐ_of _ _ _).trans (congrArg (AdicCompletion.of _ _) key)

/-- The base dilation and the joint dilation of a base variable agree on base coordinates. -/
private theorem s9e_shift_coord (L : RelFrame d e R E) (i i' : Fin d) :
    L.total.lift.shift (Fin.castAdd e i) (baseMap R E (L.base.lift.t i')) =
      baseMap R E (L.base.lift.shift i (L.base.lift.t i')) := by
  rw [s9e_baseMap_t, EtaleFrame.shift_t, EtaleFrame.shift_t]
  by_cases hi : i' = i
  · rw [ite_eq_left hi, ite_eq_left (congrArg (Fin.castAdd e) hi), map_mul, AlgHom.commutes,
      s9e_baseMap_t]
  · rw [ite_eq_right hi, ite_eq_right (fun hh => hi (Fin.castAdd_inj.mp hh)), s9e_baseMap_t]

/-- A fibre dilation fixes the base coordinates. -/
private theorem s9e_fibre_coord (L : RelFrame d e R E) (j : Fin e) (i : Fin d) :
    L.total.lift.shift (Fin.natAdd d j) (baseMap R E (L.base.lift.t i)) =
      baseMap R E (AlgHom.id S _ (L.base.lift.t i)) := by
  have hne : ¬ Fin.castAdd e i = Fin.natAdd d j := fun hh => by
    have h1 := congrArg Fin.val hh
    have h2 := i.isLt
    rw [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  rw [AlgHom.id_apply, s9e_baseMap_t, EtaleFrame.shift_t, ite_eq_right hne]

end Sweep365BaseMap

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The scalings in a chart `R[y] → E` fix `R`
by formal étaleness, so the relative Jackson derivatives are `R⟦h⟧`-linear. -/
theorem RelFrame.relPartial_baseLinear {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (j : Fin e) (r : hat(S ⊗[ℤ] R)) (v : hat(S ⊗[ℤ] E)) :
    L.relPartial j (baseMap R E r * v) = baseMap R E r * L.relPartial j v :=
  s9e_partial_fixed L.total.lift (Fin.natAdd d j) (baseMap R E r) v
    (s9e_intertwine L.base.lift (baseMap R E) (AlgHom.id S _)
      (L.total.lift.shift (Fin.natAdd d j)) (fun _ => rfl) (L.total.lift.shift_mod_h _)
      (s9e_fibre_coord L j) r)

/-! ### The relative Aomoto–Jackson complex over `R⟦h⟧` -/

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The completed constant lift `E⟦h⟧ = hat(S ⊗ E)` as an
`R⟦h⟧`-module through `baseMap R E`: the coefficient module of the relative complex. -/
@[expose] def RelFrame.relCoeff (R E : Type) [CommRing R] [CommRing E] [Algebra R E] :
    ModuleCat.{0} hat(S ⊗[ℤ] R) :=
  letI : Module hat(S ⊗[ℤ] R) hat(S ⊗[ℤ] E) := (baseMap R E).toRingHom.toAlgebra.toModule
  ModuleCat.of hat(S ⊗[ℤ] R) hat(S ⊗[ℤ] E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A relative Jackson derivative as an `R⟦h⟧`-linear
endomorphism of `E⟦h⟧` (`relPartial_baseLinear`). -/
@[expose] def RelFrame.relPartialBase {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (j : Fin e) :
    RelFrame.relCoeff R E ⟶ RelFrame.relCoeff R E :=
  letI : Module hat(S ⊗[ℤ] R) hat(S ⊗[ℤ] E) := (baseMap R E).toRingHom.toAlgebra.toModule
  ModuleCat.ofHom
    { toFun := L.relPartial j
      map_add' := map_add (L.relPartial j)
      map_smul' := fun r v => L.relPartial_baseLinear j r v }

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The differential of the relative Aomoto–Jackson
complex on increasing exterior symbols in the fibre variables:
`(dω)_I = ∑ⱼ (-1)ʲ ∂_{q,I(j)} ω_{I ∘ δⱼ}`, as for the absolute Jackson complex
(`jacksonDifferential`, §5). -/
@[expose] def RelFrame.relDifferential {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (b : ℕ) :
    ModuleCat.of hat(S ⊗[ℤ] R) ((Fin b ↪o Fin e) → RelFrame.relCoeff R E) ⟶
      ModuleCat.of hat(S ⊗[ℤ] R) ((Fin (b + 1) ↪o Fin e) → RelFrame.relCoeff R E) :=
  ModuleCat.ofHom (LinearMap.pi fun I => ∑ j : Fin (b + 1), ((-1 : ℤ) ^ j.val) •
    ((L.relPartialBase (I j)).hom.comp (LinearMap.proj (j.succAboveOrderEmb.trans I))))

section Sweep365Differential

/-- The relative differential is the Jackson differential of the relative derivatives. -/
private theorem s9e_relDifferential_apply {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (b : ℕ) (ω : (Fin b ↪o Fin e) → RelFrame.relCoeff R E) :
    (L.relDifferential b).hom ω = jacksonDifferential L.relPartial b ω := by
  funext I
  have h1 : (L.relDifferential b).hom ω I = ∑ j : Fin (b + 1), (((-1 : ℤ) ^ j.val) •
      ((L.relPartialBase (I j)).hom.comp (LinearMap.proj (R := hat(S ⊗[ℤ] R))
        (φ := fun _ => RelFrame.relCoeff R E) (j.succAboveOrderEmb.trans I)))) ω :=
    LinearMap.sum_apply _ _ _
  have h2 : jacksonDifferential L.relPartial b ω I = ∑ j : Fin (b + 1), (((-1 : ℤ) ^ j.val) •
      ((L.relPartial (I j)).comp (LinearMap.proj (R := S)
        (φ := fun _ => hat(S ⊗[ℤ] E)) (j.succAboveOrderEmb.trans I)))) ω :=
    LinearMap.sum_apply _ _ _
  exact h1.trans h2.symm

end Sweep365Differential

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative differential squares to zero, since the
relative Jackson derivatives commute. -/
theorem RelFrame.relDifferential_sq {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (b : ℕ) :
    L.relDifferential b ≫ L.relDifferential (b + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  change (L.relDifferential (b + 1)).hom ((L.relDifferential b).hom ω) = 0
  exact (congrArg (fun x => (L.relDifferential (b + 1)).hom x)
    (s9e_relDifferential_apply L b ω)).trans ((s9e_relDifferential_apply L (b + 1) _).trans
      (LinearMap.congr_fun (jacksonDifferential_sq L.relPartial
        (fun i j => L.total.lift.partial_commute _ _) b) ω))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative Aomoto–Jackson complex: a complex of
`R⟦h⟧`-modules with completed coefficients `E⟦h⟧ = hat(S ⊗ E)` and increasing exterior
symbols in the fibre variables, with the relative Jackson derivatives. -/
@[expose] def RelFrame.relComplex {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) :
    CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ :=
  CochainComplex.of
    (fun b => ModuleCat.of hat(S ⊗[ℤ] R) ((Fin b ↪o Fin e) → RelFrame.relCoeff R E))
    L.relDifferential L.relDifferential_sq

/-! ### The relative de Rham complex as a functor -/

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative de Rham pullback along a map of smooth
`R`-algebras: the unique cochain map applying the map to the coefficient and every
argument of a differential, as in `Masullo.ADII.Affine.exists_deRhamMap` (§7.2). -/
theorem exists_relDeRhamMap {R : Type} [CommRing R] {A B : (smoothAlgebras R).FullSubcategory}
    (f : A ⟶ B) :
    ∃! g : KaehlerDifferential.deRhamComplex R A.obj ⟶ KaehlerDifferential.deRhamComplex R B.obj,
      ∀ n (b : A.obj) (x : Fin n → A.obj),
        g.f n (b • exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D R A.obj (x i))) =
          f.hom.hom b • exteriorPower.ιMulti B.obj n
            (fun i => KaehlerDifferential.D R B.obj (f.hom.hom (x i))) := by
  let _ : Algebra A.obj B.obj := f.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R A.obj B.obj :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.hom.hom.commutes r).symm)
  refine ⟨s9e_drComplexMap R A.obj B.obj, fun n b x => s9e_drMapExt_smul_ιMulti_D n b x, ?_⟩
  intro g hg
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine s9e_drExt fun b => ?_
  exact (hg n (b 0) (fun i => b i.succ)).trans
    (s9e_drMapExt_smul_ιMulti_D n (b 0) (fun i => b i.succ)).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative de Rham pullback as a cochain map. -/
def relDeRhamMap {R : Type} [CommRing R] {A B : (smoothAlgebras R).FullSubcategory}
    (f : A ⟶ B) :
    KaehlerDifferential.deRhamComplex R A.obj ⟶ KaehlerDifferential.deRhamComplex R B.obj :=
  (exists_relDeRhamMap f).exists.choose

/-- The relative de Rham pullback is the distinguished map with the generator formula. -/
theorem relDeRhamMap_choice {R : Type} [CommRing R] {A B : (smoothAlgebras R).FullSubcategory}
    (f : A ⟶ B) : relDeRhamMap f = (exists_relDeRhamMap f).exists.choose := by
  rw [relDeRhamMap]

section Sweep365DeRhamSpec

private theorem s9e_relDeRhamMap_spec {R : Type} [CommRing R]
    {A B : (smoothAlgebras R).FullSubcategory} (f : A ⟶ B) (n : ℕ) (b : A.obj)
    (x : Fin n → A.obj) :
    (relDeRhamMap f).f n
        (b • exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D R A.obj (x i))) =
      f.hom.hom b • exteriorPower.ιMulti B.obj n
        (fun i => KaehlerDifferential.D R B.obj (f.hom.hom (x i))) :=
  (exists_relDeRhamMap f).exists.choose_spec n b x

end Sweep365DeRhamSpec

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative de Rham pullback along the identity. -/
theorem relDeRhamMap_id {R : Type} [CommRing R] (A : (smoothAlgebras R).FullSubcategory) :
    relDeRhamMap (𝟙 A) = 𝟙 _ := by
  refine (exists_relDeRhamMap (𝟙 A)).unique (s9e_relDeRhamMap_spec (𝟙 A)) ?_
  intro n b x
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative de Rham pullback composes. -/
theorem relDeRhamMap_comp {R : Type} [CommRing R] {A B C : (smoothAlgebras R).FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    relDeRhamMap (f ≫ g) = relDeRhamMap f ≫ relDeRhamMap g := by
  refine (exists_relDeRhamMap (f ≫ g)).unique (s9e_relDeRhamMap_spec (f ≫ g)) ?_
  intro n b x
  exact (congrArg (fun y => (relDeRhamMap g).f n y) (s9e_relDeRhamMap_spec f n b x)).trans
    (s9e_relDeRhamMap_spec g n (f.hom.hom b) (fun i => f.hom.hom (x i)))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative de Rham complex `Ω^•_{E/R}` as a functor
on smooth `R`-algebras (the relative analogue of `Masullo.ADII.Affine.deRham`). -/
@[expose] def relDeRham (R : Type) [CommRing R] :
    (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj E := KaehlerDifferential.deRhamComplex R E.obj
  map := relDeRhamMap
  map_id := relDeRhamMap_id
  map_comp := relDeRhamMap_comp

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The augmentation `R⟦h⟧ → R`: reduction modulo `h`
followed by `q ↦ 1`. -/
@[expose] def constAug (R : Type) [CommRing R] : hat(S ⊗[ℤ] R) →+* R :=
  let f : S ⊗[ℤ] R →+* R :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
      (fun _ _ => Commute.all _ _)).toRingHom
  have hf : hIdeal(S ⊗[ℤ] R) ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    simp only [SetLike.mem_coe, RingHom.mem_ker, f, h, Algebra.TensorProduct.algebraMap_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
      Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one,
      sub_self]))
  (Ideal.Quotient.lift _ f (fun a ha => hf ha)).comp (AdicCompletion.evalOneₐ _).toRingHom

/-- Paper: Complete (I.3.5.5.2), p. 108. The constant inclusion `R → R⟦h⟧`, `r ↦ 1 ⊗ r`. -/
@[expose] def constIncl (R : Type) [CommRing R] : R →+* hat(S ⊗[ℤ] R) :=
  (algebraMap (S ⊗[ℤ] R) hat(S ⊗[ℤ] R)).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] S ⊗[ℤ] R).toRingHom

/-- Paper: Complete (I.3.5.5.2), p. 108. Reduction `R⟦h⟧ → (R[h]/h^m) ⊗_ℤ ℚ` to the rational
finite-precision coefficient ring. -/
@[expose] def ratPrecMap (R : Type) [CommRing R] (m : ℕ) :
    hat(S ⊗[ℤ] R) →+* (hat(S ⊗[ℤ] R) ⧸ (hIdeal(hat(S ⊗[ℤ] R))) ^ m) ⊗[ℤ] ℚ :=
  Algebra.TensorProduct.includeLeftRingHom.comp (Ideal.Quotient.mk _)

/-- Paper: Complete (I.3.5.5.2), p. 108 ("These equivalences respect `m`"). The reduction
`(R[h]/h^{m+1}) ⊗_ℤ ℚ → (R[h]/h^m) ⊗_ℤ ℚ` between rational finite-precision coefficient
rings. -/
@[expose] def ratPrecRed (R : Type) [CommRing R] (m : ℕ) :
    (hat(S ⊗[ℤ] R) ⧸ (hIdeal(hat(S ⊗[ℤ] R))) ^ (m + 1)) ⊗[ℤ] ℚ →+*
      (hat(S ⊗[ℤ] R) ⧸ (hIdeal(hat(S ⊗[ℤ] R))) ^ m) ⊗[ℤ] ℚ :=
  (Algebra.TensorProduct.map
    ((Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))).toIntAlgHom)
    (AlgHom.id ℤ ℚ)).toRingHom

/-- Paper: Complete (I.3.5.5.2), p. 108. The reductions are compatible with the maps from `R⟦h⟧`. -/
theorem ratPrecRed_comp_ratPrecMap (R : Type) [CommRing R] (m : ℕ) :
    (ratPrecRed R m).comp (ratPrecMap R (m + 1)) = ratPrecMap R m :=
  RingHom.ext fun _ => rfl

/-- Paper: Complete (I.3.5.5.2), p. 108. The reductions are compatible with the constant maps from `R`. -/
theorem ratPrecRed_comp_const (R : Type) [CommRing R] (m : ℕ) :
    (ratPrecRed R m).comp ((ratPrecMap R (m + 1)).comp (constIncl R)) =
      (ratPrecMap R m).comp (constIncl R) := by
  rw [← RingHom.comp_assoc, ratPrecRed_comp_ratPrecMap]

/-- Paper: Complete (I.3.5.5.2), p. 108. Non-vacuity witness: for `R = ℤ` and `m = 1` the rational
finite-precision coefficient ring `(ℤ[h]/h) ⊗ ℚ = ℚ` is nonzero, and the constant
inclusion `ℤ → ℤ⟦h⟧` is injective. -/
theorem ratPrec_witness :
    Nontrivial ((hat(S ⊗[ℤ] ℤ) ⧸ (hIdeal(hat(S ⊗[ℤ] ℤ))) ^ 1) ⊗[ℤ] ℚ) ∧
      Function.Injective (constIncl ℤ) := by
  constructor
  · let g : hat(S ⊗[ℤ] ℤ) →+* ℚ := (Int.castRingHom ℚ).comp (s9e_aug ℤ)
    have hg : ∀ a ∈ (hIdeal(hat(S ⊗[ℤ] ℤ))) ^ 1, g a = 0 := by
      intro a ha
      rw [pow_one] at ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have hh : g (algebraMap S hat(S ⊗[ℤ] ℤ) h) = 0 :=
        (congrArg (Int.castRingHom ℚ) (s9e_aug_h ℤ)).trans (map_zero _)
      rw [map_mul, hh, mul_zero]
    let φ : (hat(S ⊗[ℤ] ℤ) ⧸ (hIdeal(hat(S ⊗[ℤ] ℤ))) ^ 1) ⊗[ℤ] ℚ →ₐ[ℤ] ℚ :=
      Algebra.TensorProduct.lift (Ideal.Quotient.lift _ g hg).toIntAlgHom (AlgHom.id ℤ ℚ)
        (fun _ _ => Commute.all _ _)
    exact φ.toRingHom.domain_nontrivial
  · refine Function.LeftInverse.injective (g := s9e_aug ℤ) fun r => ?_
    change s9e_aug ℤ (algebraMap (S ⊗[ℤ] ℤ) hat(S ⊗[ℤ] ℤ) ((1 : S) ⊗ₜ[ℤ] r)) = r
    rw [s9e_aug_of, s9e_augPoly_tmul]

/-! ### Theorem 9.3.1 on smooth affine algebras -/

/-- Paper: ADII Theorem 9.3.1 (Conjectures 7.1 and 7.2), p. 26, with (9.3.1), p. 27. The
affine properties of the relative complex: for an étale framing `F` of `R`, a functor `K`
from smooth `R`-algebras to commutative ℐ-chain algebras (the project's model of
E∞-algebras, §7.2) over `R⟦h⟧` such that
1. its derived special fibre `K(E) ⊗^L_{R⟦h⟧} R` is the relative de Rham complex
   `Ω^•_{E/R}`, naturally in `E`;
2. for every étale system of parameters `L` over `R` with base framing `F`, the
   underlying complex of `K(E)` is computed, in the derived category of
   `R⟦h⟧`-modules, by the relative Aomoto–Jackson complex;
3. (9.3.1) for every `m`, rationally at precision `h^m`,
   `(K(E) ⊗^L_{R⟦h⟧} R[h]/h^m) ⊗_ℤ ℚ ≃ (Ω^•_{E/R} ⊗_ℤ ℚ)[h]/h^m`, naturally in `E`; both
   sides are written as derived extensions of scalars to `(R[h]/h^m) ⊗_ℤ ℚ`, the right
   one along the constant map `R → R[h]/h^m ⊗ ℚ`, so both are complexes of
   `(R[h]/h^m) ⊗ ℚ`-modules on which `R` acts through the same map `constIncl`. The
   equivalences respect `m` (p. 27): extending scalars along the reduction `ratPrecRed`,
   the equivalence at precision `h^{m+1}` becomes the one at precision `h^m`, up to the
   composition isomorphisms of derived extension of scalars. -/
@[expose] def IsRelativeComplex {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R))) :
    Prop :=
  Nonempty (K ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
        (constAug R)).functor ≅
    relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R) ⋙
      DerivedCategory.Q) ∧
  (∀ (E : (smoothAlgebras R).FullSubcategory) {e : ℕ} (L : RelFrame d e R E.obj),
    L.base = F →
    Nonempty (DerivedCategory.Q.obj ((ChainAlgebra.evaluation _).obj (K.obj E)) ≅
      DerivedCategory.Q.obj (L.relComplex.extend ComplexShape.embeddingUpNat))) ∧
  ∃ e : ∀ m : ℕ,
      K ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
          (ratPrecMap R m)).functor ≅
      relDeRham R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R) ⋙
        DerivedCategory.Q ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
          ((ratPrecMap R m).comp (constIncl R))).functor,
    ∀ (m : ℕ) (E : (smoothAlgebras R).FullSubcategory),
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
          (ratPrecRed R m)).functor.map ((e (m + 1)).hom.app E) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{0,0}
          ((ratPrecMap R (m + 1)).comp (constIncl R)) (ratPrecRed R m)).hom.app _ ≫
        eqToHom (congrArg (fun f =>
          (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} f).functor.obj
            (DerivedCategory.Q.obj (((relDeRham R).obj E).extend ComplexShape.embeddingUpNat)))
          (ratPrecRed_comp_const R m)) =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{0,0}
          (ratPrecMap R (m + 1)) (ratPrecRed R m)).hom.app _ ≫
        eqToHom (congrArg (fun f =>
          (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} f).functor.obj
            (DerivedCategory.Q.obj ((ChainAlgebra.evaluation _).obj (K.obj E))))
          (ratPrecRed_comp_ratPrecMap R m)) ≫
        (e m).hom.app E

/-- Paper: ADII Theorem 9.3.1 (Conjectures 7.1 and 7.2), p. 26, with (9.3.1), p. 27. With an
étale framing `F` of `R` fixed, there is a functor `K` from smooth `R`-algebras to
commutative ℐ-chain algebras over `R⟦h⟧` with derived special fibre `Ω^•_{E/R}`, computed
by the relative Aomoto–Jackson complex of every étale system of parameters over `F`, and
satisfying (9.3.1) compatibly in `m` (`IsRelativeComplex`). This is also the
non-vacuity witness for `IsRelativeComplex`. The global part of Theorem 9.3.1 is
`exists_relativeComplex_proper` (`Sec9e2`). -/
theorem exists_relativeComplex {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)),
      IsRelativeComplex F K := by
  sorry

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. Rational order at least `m + ℓ` dies in
`(P⁰_ℚ/(J⁰_ℚ)^ℓ)[h]/h^m`, since `(h, J)^{m+ℓ} ⊆ (h^m, J^ℓ)`. -/
theorem order_ideal_le {P : Type} [CommRing P] (J : Ideal P) (t : P) (m ℓ : ℕ) :
    (Ideal.span {t} ⊔ J) ^ (m + ℓ) ≤ Ideal.span {t ^ m} ⊔ J ^ ℓ :=
  Ideal.sup_pow_add_le_pow_sup_pow.trans (by rw [Ideal.span_singleton_pow])

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The relative chart of `R/A₀` has no fibre
variable: for `e = 0` the relative Aomoto–Jackson complex is the completed constant lift
(as an `R⟦h⟧`-module) in degree zero and vanishes in positive degrees. -/
theorem relComplex_zero {d : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (L : RelFrame d 0 R E) :
    Nonempty (L.relComplex.X 0 ≅ RelFrame.relCoeff R E) ∧
      ∀ n, 0 < n → Limits.IsZero (L.relComplex.X n) := by
  refine ⟨?_, fun n hn => ?_⟩
  · let _ : Unique (Fin 0 ↪o Fin 0) :=
      ⟨⟨RelEmbedding.refl _⟩, fun f => RelEmbedding.ext fun x => x.elim0⟩
    exact ⟨(LinearEquiv.funUnique (Fin 0 ↪o Fin 0) hat(S ⊗[ℤ] R)
      (RelFrame.relCoeff R E)).toModuleIso⟩
  · have : IsEmpty (Fin n ↪o Fin 0) := ⟨fun f => (f ⟨0, hn⟩).elim0⟩
    change Limits.IsZero
      (ModuleCat.of hat(S ⊗[ℤ] R) ((Fin n ↪o Fin 0) → RelFrame.relCoeff R E))
    exact ModuleCat.isZero_of_subsingleton _

/-! ### Corollary 9.3.2: the operators in the base directions -/

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Scaling the common variable `tᵢ` and
fixing all fibre variables, the base Jackson derivative commutes with every relative
Jackson derivative, hence with the relative differential. -/
theorem RelFrame.basePartial_commute {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (i : Fin d) (j : Fin e) :
    Function.Commute (L.total.lift.partialOp (Fin.castAdd e i)) (L.relPartial j) :=
  L.total.lift.partial_commute _ _

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The twisted Leibniz rule for the base
operators against base scalars, `Dᵢ(rv) = Dᵢ(r)v + γᵢ(r)Dᵢ(v)`, where on `R⟦h⟧` the
operators `γᵢ` and `Dᵢ` are the individual dilation and Jackson derivative of the base
frame (identified by formal étaleness). -/
theorem RelFrame.basePartial_leibniz {d e : ℕ} {R E : Type} [CommRing R] [CommRing E]
    [Algebra R E] (L : RelFrame d e R E) (i : Fin d) (r : hat(S ⊗[ℤ] R)) (v : hat(S ⊗[ℤ] E)) :
    L.total.lift.partialOp (Fin.castAdd e i) (baseMap R E r * v) =
      baseMap R E (L.base.lift.partialOp i r) * v +
        baseMap R E (L.base.lift.shift i r) * L.total.lift.partialOp (Fin.castAdd e i) v :=
  s9e_partial_leibniz L.base.lift L.total.lift (baseMap R E) i (Fin.castAdd e i)
    (s9e_baseMap_t L i) r v
    (s9e_intertwine L.base.lift (baseMap R E) (L.base.lift.shift i)
      (L.total.lift.shift (Fin.castAdd e i)) (L.base.lift.shift_mod_h i)
      (L.total.lift.shift_mod_h _) (s9e_shift_coord L i) r)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Joint non-vacuity witness for relative frames: the
polynomial base `ℤ[t]` with the polynomial fibre `ℤ[t][y]` carries a relative frame
whose base is the identity frame, and its relative Jackson derivative is nonzero. -/
theorem relFrame_witness :
    ∃ L : RelFrame 1 1 (MvPolynomial (Fin 1) ℤ) (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℤ)),
      L.base = ZFrame.polynomial 1 ∧ L.relPartial 0 ≠ 0 :=
  ⟨⟨ZFrame.polynomial 1, AlgHom.id _ _, RingHom.Etale.of_bijective Function.bijective_id⟩, rfl,
    s9e_partial_ne_zero _ _ (s9e_one_ne_zero _)⟩

end Masullo.ADII.Scholze
