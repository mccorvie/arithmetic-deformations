module

public import Masullo.ArithmeticDeformations.II.Sec8
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.ArithmeticDeformations.II.Sec9a_Imports
import Masullo.ArithmeticDeformations.II.Sec9a_Common
import Masullo.ArithmeticDeformations.II.Sec9a_Comparison
import Masullo.ArithmeticDeformations.II.Sec9a_Derived
import Masullo.ArithmeticDeformations.II.Sec9a_Detector
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! ADII v1, §9.1, pp. 23–24. The absolute complex (Theorem 9.1.1) and the
Frobenius operation at a prime (Proposition 9.1.2, Conjecture 6.1). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra Site
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Sweep303Helpers

/-- A ring carrying an étale frame over the toric base is smooth over `S`. -/
private theorem s9a_frame_smooth {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (E : EtaleFrame d R) : Algebra.Smooth S R := by
  let : Algebra (MvPolynomial (Fin d) S) R := E.g.toRingHom.toAlgebra
  have : IsScalarTower S (MvPolynomial (Fin d) S) R :=
    IsScalarTower.of_algebraMap_eq' E.g.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin d) S) R := E.etale
  exact Algebra.Smooth.comp S (MvPolynomial (Fin d) S) R

/-- A homotopy limit is determined up to isomorphism in the localization. -/
private theorem s9a_isHomotopyLimit_of_iso {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) (D : J ⥤ C) {A A' : C} (i : W.Q.obj A' ≅ W.Q.obj A)
    (hA : IsHomotopyLimit W D A) : IsHomotopyLimit W D A' := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨(derivedConst W J).map i.hom ≫ c, fun T => ?_⟩
  have hb : Function.Bijective (fun f : W.Q.obj T ⟶ W.Q.obj A' => f ≫ i.hom) :=
    ⟨fun f g hfg => (cancel_mono i.hom).mp hfg,
      fun g => ⟨g ≫ i.inv, by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩
  have heq : (fun f : W.Q.obj T ⟶ W.Q.obj A' =>
      (derivedConst W J).map f ≫ (derivedConst W J).map i.hom ≫ c) =
      (fun g : W.Q.obj T ⟶ W.Q.obj A => (derivedConst W J).map g ≫ c) ∘ (fun f => f ≫ i.hom) := by
    funext f
    simp only [Function.comp_apply, Functor.map_comp, Category.assoc]
  rw [heq]
  exact (hc T).comp hb

/-- The Jackson line is nonzero in the derived category: its first cohomology is the
completed cokernel of the Jackson derivative, which is nonzero by `line_nonzero`. -/
private theorem s9a_line_not_isZero : ¬ IsZero ((Qh).obj lineComplex) := by
  intro hz
  let H := DerivedCategory.homologyFunctor (ModuleCat Sh) 1
  have hz' := H.map_isZero hz
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat Sh) 1).app
    (lineComplex.extend ComplexShape.embeddingUpNat) ≪≫
      lineComplex.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl
  obtain ⟨φ, -⟩ := line_homology
  have h0 := hz'.of_iso (φ.symm ≪≫ e.symm)
  have := ModuleCat.isZero_iff_subsingleton.mp h0
  exact line_nonzero.1 (Subsingleton.elim _ _)

/-- The parameter `h` survives in the completed base. -/
private theorem s9a_h_ne_zero : algebraMap S Sh h ≠ 0 := by
  intro hh
  have hx := congrArg (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2) hh
  rw [map_zero, (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2).commutes] at hx
  have hmem : h ∈ Ideal.span {h} ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hh' : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hunit : 1 = h * t := mul_left_cancel₀ hh' (by rw [mul_one, ← mul_assoc, ← pow_two, ← ht])
  have he := congrArg (Polynomial.evalRingHom (1 : ℤ)) hunit
  simp only [map_one, map_mul, h, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, sub_self, zero_mul, one_ne_zero] at he

/-- Étale coordinates on `B` over `ℤ` base change to étale coordinates on `S ⊗ B` over `S`. -/
private theorem s9a_etale_baseChange {d : ℕ} {B : Type} [CommRing B]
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

end Sweep303Helpers

/-! ### Theorem 9.1.1 -/

/-- Paper: Theorem 9.1.1 (Conjectures 1.1 and 3.1), p. 23. Derived sections of the
global q-crystalline structure sheaf on a smooth affine scheme `Spec A` are the
underlying complex of the functorial algebra `K(A)` of Theorem 7.2.1. The algebra
lives in the commutative ℐ-chain model of §7.2 over the completed base Ŝ = ℤ[q]^∧_h,
which is the project's model of E∞-algebras over Ŝ; its functoriality in `A` is
`algebraFunctor T`. -/
theorem absolute_sections {M : DiscreteModel} (T : Totalization M) (A : SmoothZ) (Y : SmSch)
    (_ : Y.obj ≅ Spec A.obj) :
    Nonempty (derivedSections Y ≅ DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) := by
  let := generatingSets_filtered A
  let V : generatingSets A.obj := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  obtain ⟨a⟩ := affine_sections A Y (by assumption) V
  obtain ⟨e⟩ := underlying_comparison T
  let g := normalizeMap (colimit.ι (stages A) V)
  have hg : QuasiIso g := quasiIso_stage A V
  have : IsIso ((Qh).map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff g _).mpr hg)
  let ig := asIso ((Qh).map g)
  exact ⟨a ≪≫ ig ≪≫ (e.app A).symm⟩

/-- Paper: Theorem 9.1.1 (Conjecture 1.1), p. 23. Multiplicative identification:
on a smooth affine scheme `Y ≅ Spec A`, the global q-crystalline structure sheaf
(`finiteDiagram Y ⋙ M.embed`) computes the functorial E∞-algebra `(algebraFunctor T).obj A`
as a homotopy limit in `IAlgebra`. -/
theorem absolute_algebra_sections {M : DiscreteModel} (T : Totalization M)
    (A : SmoothZ) (Y : SmSch) (_ : Y.obj ≅ Spec A.obj) :
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) ((algebraFunctor T).obj A) := by
  have iso : Y.obj ≅ Spec A.obj := by assumption
  obtain ⟨G⟩ := Descent.globalization T
  obtain ⟨spec, si, W', l, r, hl, hr⟩ := G.affineAgreement
  have hY := algebra_sections G Y
  let j : Y ≅ spec.obj (Opposite.op A) :=
    Descent.smoothSchemes.fullyFaithfulι.preimageIso (iso ≪≫ (si.app (Opposite.op A)).symm)
  have := Localization.inverts weakEquivalences.Q weakEquivalences _ (hl A)
  have := Localization.inverts weakEquivalences.Q weakEquivalences _ (hr A)
  let i : weakEquivalences.Q.obj ((algebraFunctor T).obj A) ≅
      weakEquivalences.Q.obj (G.value.obj (Opposite.op Y)) :=
    asIso (weakEquivalences.Q.map (r.app A)) ≪≫ (asIso (weakEquivalences.Q.map (l.app A))).symm ≪≫
      weakEquivalences.Q.mapIso (G.value.mapIso j.op)
  exact s9a_isHomotopyLimit_of_iso _ _ i hY

/-- Paper: Theorem 9.1.1, p. 23. In any étale coordinates on a smooth lift `R`
of `A` over ℤ[q], the Aomoto–Jackson complex of those coordinates computes the
underlying complex of `K(A)`. No presentation beyond the frame is chosen. -/
theorem absolute_jackson {M : DiscreteModel} (T : Totalization M) {d : ℕ} {R : Type}
    [CommRing R] [Algebra S R] (E : EtaleFrame d R) (A : SmoothZ) (_ : red(R) ≃+* A.obj) :
    Nonempty ((Qh).obj ((Hh).obj E.L) ≅
      DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) := by
  obtain ⟨e, he⟩ := framed_transport T
  obtain ⟨k, F₀, rfl⟩ := exists_framedPresentation (s9a_frame_smooth E) E
  obtain ⟨u, -⟩ := he F₀ A (by assumption)
  exact ⟨u⟩

/-- Paper: Theorem 9.1.1, p. 23. Étale coordinates `x : ℤ[x₁,…,x_d] → A` on `A`
itself give a frame on the constant lift `S ⊗ A` with the same coordinates. Its
special fibre is `A`, and its Aomoto–Jackson complex computes `K(A)`. -/
theorem absolute_coordinates {M : DiscreteModel} (T : Totalization M) (A : SmoothZ) {d : ℕ}
    (x : MvPolynomial (Fin d) ℤ →ₐ[ℤ] A.obj) (_ : x.toRingHom.Etale) :
    ∃ E : EtaleFrame d (S ⊗[ℤ] A.obj),
      (∀ i, E.g (MvPolynomial.X i) = 1 ⊗ₜ[ℤ] x (MvPolynomial.X i)) ∧
      ∃ φ : red(S ⊗[ℤ] A.obj) ≃+* A.obj,
        (∀ a : A.obj, φ (Ideal.Quotient.mk _ (1 ⊗ₜ[ℤ] a)) = a) ∧
        Nonempty ((Qh).obj ((Hh).obj E.L) ≅
          DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) := by
  have hx : x.toRingHom.Etale := by assumption
  let E : EtaleFrame d (S ⊗[ℤ] A.obj) :=
    ⟨MvPolynomial.aeval (fun i => (1 : S) ⊗ₜ[ℤ] x (MvPolynomial.X i)), s9a_etale_baseChange x hx⟩
  obtain ⟨φ, hφ⟩ := (exists_fiberEquiv A).exists
  refine ⟨E, fun i => MvPolynomial.aeval_X _ i, φ, fun a => ?_, absolute_jackson T E A φ⟩
  have h1 := hφ 1 a
  rw [Polynomial.eval_one, one_smul] at h1
  exact h1

/-- Paper: Theorem 9.1.1 (Conjecture 3.1), p. 23. Canonical coordinate comparison:
a single natural equivalence between the underlying complex of `K(A)` and common
cochains induces, for every étale frame `E` on a smooth lift `R` of `A`, a comparison
`u` agreeing with `framedEquiv` for every auxiliary presentation extending `E`
(hence independent of auxiliary generators and satisfying the cocycle and pullback
compatibilities of Theorem 7.1.3). -/
theorem absolute_jackson_canonical {M : DiscreteModel} (T : Totalization M) :
    ∃ e : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅ cochains ⋙ Qh,
      ∀ {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (E : EtaleFrame d R)
        (A : SmoothZ) (φ : red(R) ≃+* A.obj),
        ∃ u : (Qh).obj ((Hh).obj E.L) ≅ DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A)),
          ∀ {k : ℕ} (F : FramedPresentation d k R) (hF : F.toEtaleFrame = E),
            eqToHom (congrArg (fun E' : EtaleFrame d R => (Qh).obj ((Hh).obj E'.L)) hF) ≫
              u.hom ≫ (e.app A).hom = (framedEquiv F A φ).hom := by
  obtain ⟨e, he⟩ := framed_transport T
  refine ⟨e, ?_⟩
  intro R _ _ d E A φ
  obtain ⟨k, F₀, rfl⟩ := exists_framedPresentation (s9a_frame_smooth E) E
  obtain ⟨u, hu⟩ := he F₀ A φ
  refine ⟨u, ?_⟩
  intro k' F hF
  have h1 : u.hom ≫ (e.app A).hom = (framedEquiv F₀ A φ).hom := congrArg Iso.hom hu
  rw [h1]
  exact (framedEquiv_independent F F₀ hF A φ).symm

/-- Paper: Theorem 9.1.1, p. 23. The underlying complex specializes to the
algebraic de Rham complex: derived base change along q ↦ 1 is naturally
equivalent to the integral de Rham complex, including on all maps of smooth algebras. -/
theorem absolute_deRham {M : DiscreteModel} (T : Totalization M) :
    let Qz := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q
    let tensorZ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      completedBaseAug).functor
    Nonempty (algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ⋙ tensorZ ≅ deRham ⋙ Qz) := by
  intro Qz tensorZ
  obtain ⟨e⟩ := underlying_comparison T
  obtain ⟨r⟩ := derived_reduction
  obtain ⟨W, i, j, hi, hj⟩ := reduction_as_diagrams
  have key : ∀ {X Y : CochainComplex (ModuleCat.{0} ℤ) ℕ} (f : X ⟶ Y),
      QuasiIso f → IsIso (Qz.map f) := fun f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff f _).mpr hf)
  have : ∀ A, IsIso ((Functor.whiskerRight i Qz).app A) := fun A => key _ (hi A)
  have : ∀ A, IsIso ((Functor.whiskerRight j Qz).app A) := fun A => key _ (hj A)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight i Qz)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight j Qz)
  exact ⟨Functor.isoWhiskerRight e tensorZ ≪≫ r ≪≫ asIso (Functor.whiskerRight i Qz) ≪≫
    (asIso (Functor.whiskerRight j Qz)).symm⟩

/-- Paper: Theorem 9.1.1, p. 23. For `A = ℤ[t]` the underlying complex is the
two-term completed Jackson complex, whose differential is `t^k ↦ [k]_q t^(k-1) dt`
(`lineDerivative_power`). -/
theorem absolute_line {M : DiscreteModel} (T : Totalization M) (A : SmoothZ)
    (_ : A.obj ≃+* Polynomial ℤ) :
    Nonempty ((Qh).obj lineComplex ≅
      DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) := by
  obtain ⟨e⟩ := underlying_comparison T
  obtain ⟨l⟩ := line_comparison A (by assumption)
  exact ⟨l ≪≫ (e.app A).symm⟩

/-- Paper: Theorem 9.1.1, p. 23. Joint witness. A totalization exists, and on the
integral line the absolute complex is nonzero, is computed by the Jackson line,
and has nonzero differential in degree zero. -/
theorem absolute_line_witness :
    ∃ (M : DiscreteModel) (T : Totalization M) (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ),
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      Nonempty ((Qh).obj lineComplex ≅
        DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      lineDerivative ≠ 0 := by
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨A, a, -⟩ := common_line_witness
  obtain ⟨l⟩ := absolute_line T A a
  refine ⟨M, T, A, a, fun hz => s9a_line_not_isZero (hz.of_iso l), ⟨l⟩, ?_⟩
  intro h0
  have h1 := line_classical 0 0
  simp only [h0, LinearMap.zero_apply, map_zero, ite_true] at h1
  omega

/-! ### Proposition 9.1.2, the substitutions q ↦ q^b of the completed base -/

section Sweep303QPow

local notation "Jh" => Ideal.map (algebraMap S Sh) (Ideal.span (Set.singleton h))

/-- The completed base is `h`-adically complete for the extended ideal. -/
private theorem s9a_complete : IsAdicComplete Jh Sh :=
  (IsAdicComplete.map_algebraMap_iff _ _).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton h))

private theorem s9a_h_eq : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 := by
  have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - algebraMap S Sh 1 :=
    map_sub (algebraMap S Sh) Polynomial.X 1
  rw [hh, map_one]

private theorem s9a_h_mem : algebraMap S Sh h ∈ Jh :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

/-- `q = 1 + h` is a unit of the completed base. -/
private theorem s9a_q_isUnit : IsUnit (algebraMap S Sh Polynomial.X) := by
  have := s9a_complete
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (I := Jh)
  rw [← s9a_h_eq]
  exact s9a_h_mem

/-- Integer powers of a unit congruent to one modulo `h` are congruent to one. -/
private theorem s9a_zpow_sub_one_mem (u : Shˣ) (hu : (u : Sh) - 1 ∈ Jh) (b : ℤ) :
    ((u ^ b : Shˣ) : Sh) - 1 ∈ Jh := by
  have h1 : Units.map (Ideal.Quotient.mk Jh : Sh →* Sh ⧸ Jh) u = 1 := by
    apply Units.ext
    rw [Units.coe_map, Units.val_one]
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have h2 : Units.map (Ideal.Quotient.mk Jh : Sh →* Sh ⧸ Jh) (u ^ b) = 1 := by
    rw [map_zpow, h1, one_zpow]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, sub_eq_zero]
  have := congrArg Units.val h2
  rw [Units.coe_map, Units.val_one] at this
  exact this

/-- Existence and uniqueness of the substitution `q ↦ q^b`: the polynomial substitution
sends `h` into `h Ŝ`, so it extends to the completion, and any ring endomorphism with
this value at `q` is `h`-adically continuous, hence determined on `ℤ[q]`. -/
private theorem s9a_exists_qPow (b : ℤ) : ∃! σ : Sh →+* Sh,
    ∃ hq : IsUnit (algebraMap S Sh Polynomial.X),
      σ (algebraMap S Sh Polynomial.X) = ((hq.unit ^ b : Shˣ) : Sh) := by
  have hc := s9a_complete
  have hq := s9a_q_isUnit
  have hu : ((hq.unit ^ b : Shˣ) : Sh) - 1 ∈ Jh :=
    s9a_zpow_sub_one_mem hq.unit (by rw [IsUnit.unit_spec, ← s9a_h_eq]; exact s9a_h_mem) b
  let φ : S →+* Sh := Polynomial.eval₂RingHom (Int.castRingHom Sh) ((hq.unit ^ b : Shˣ) : Sh)
  have hφX : φ Polynomial.X = ((hq.unit ^ b : Shˣ) : Sh) := Polynomial.eval₂_X _ _
  have hφ : (Ideal.span (Set.singleton h)).map φ ≤ Jh := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro x hx
    obtain rfl : x = h := hx
    have hsub : φ h = φ Polynomial.X - φ 1 := map_sub φ Polynomial.X 1
    have : φ h ∈ Jh := by
      rw [hsub, map_one, hφX]
      exact hu
    exact this
  refine ⟨AdicCompletion.liftOfComplete φ hφ,
    ⟨hq, (AdicCompletion.liftOfComplete_algebraMap φ hφ _).trans hφX⟩, ?_⟩
  rintro τ ⟨hq', hτ⟩
  apply AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton h) φ hφ
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro x hx
    obtain rfl : x = h := hx
    have : τ (algebraMap S Sh h) ∈ Jh := by
      rw [s9a_h_eq, map_sub, map_one, hτ]
      exact hu
    exact this
  · apply Polynomial.ringHom_ext
    · intro a
      have hC : (Polynomial.C a : S) = (a : S) := eq_intCast Polynomial.C a
      rw [hC, map_intCast, map_intCast]
    · exact hτ.trans hφX.symm

end Sweep303QPow

/-- Paper: Proposition 9.1.2, p. 23. For every integer `b` there is a unique ring
endomorphism of Ŝ sending `q` to `q^b`. Here `q = 1 + h` is a unit of Ŝ, and negative
powers are taken in the h-adic completion. -/
theorem exists_qPow (b : ℤ) : ∃! σ : Sh →+* Sh,
    ∃ hq : IsUnit (algebraMap S Sh Polynomial.X),
      σ (algebraMap S Sh Polynomial.X) = ((hq.unit ^ b : Shˣ) : Sh) :=
  s9a_exists_qPow b

/-- Paper: Proposition 9.1.2, p. 23. The substitution `q ↦ q^b` on Ŝ. -/
def qPow (b : ℤ) : Sh →+* Sh := (exists_qPow b).exists.choose

/-- Paper: Proposition 9.1.2, p. 23. The substitution sends `q` to `q^b`. -/
theorem qPow_X (b : ℤ) : ∃ hq : IsUnit (algebraMap S Sh Polynomial.X),
    qPow b (algebraMap S Sh Polynomial.X) = ((hq.unit ^ b : Shˣ) : Sh) :=
  (exists_qPow b).exists.choose_spec

/-- Paper: Proposition 9.1.2, p. 23. Sanity witness: the Frobenius `q ↦ q^2`
of Ŝ is not the identity, while `q ↦ q^1` is. -/
theorem qPow_witness : qPow 2 ≠ RingHom.id Sh ∧ qPow 1 = RingHom.id Sh := by
  constructor
  · intro h2
    obtain ⟨hq, hX⟩ := qPow_X 2
    rw [h2, RingHom.id_apply, zpow_two, Units.val_mul, IsUnit.unit_spec] at hX
    have h1 : algebraMap S Sh Polynomial.X = 1 :=
      (hq.mul_left_cancel (by rw [mul_one]; exact hX)).symm
    have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - algebraMap S Sh 1 :=
      map_sub (algebraMap S Sh) Polynomial.X 1
    rw [map_one, h1, sub_self] at hh
    exact s9a_h_ne_zero hh
  · obtain ⟨hq, -⟩ := qPow_X 1
    have hid : ∃ hq : IsUnit (algebraMap S Sh Polynomial.X),
        RingHom.id Sh (algebraMap S Sh Polynomial.X) = ((hq.unit ^ (1 : ℤ) : Shˣ) : Sh) :=
      ⟨hq, by rw [zpow_one, IsUnit.unit_spec, RingHom.id_apply]⟩
    exact (exists_qPow 1).unique (qPow_X 1) hid

/-! ### Proposition 9.1.2, Conjecture 6.1: the Frobenius at a prime -/

section PrimeCompletionFunctor

/-- Paper: Proposition 9.1.2, p. 23. Levelwise (p,h)-adic completion of
Ŝ-algebras (Proposition 4.2.1), as a functor. -/
@[expose] def primeCompletionFunctor (p : Nat.Primes) : CommAlgCat.{0} Sh ⥤ CommAlgCat.{0} Sh where
  obj B := primeCompletion p B
  map f := CommAlgCat.ofHom (primeCompletionMap p f.hom)
  map_id B := by
    apply CommAlgCat.hom_ext
    exact AdicCompletion.mapₐ_id _
  map_comp f g := by
    apply CommAlgCat.hom_ext
    exact (AdicCompletion.mapₐ_comp _ _ _ _).symm

/-- Paper: Proposition 9.1.2, p. 23. The completion map into the levelwise
(p,h)-adic completion. -/
@[expose] def completionUnit (p : Nat.Primes) : 𝟭 (CommAlgCat.{0} Sh) ⟶ primeCompletionFunctor p where
  app B := CommAlgCat.ofHom (IsScalarTower.toAlgHom Sh B (AdicCompletion (primeIdeal p B) B))
  naturality B B' f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact (AdicCompletion.mapₐ_of _ _ x).symm

end PrimeCompletionFunctor

/-- Paper: Proposition 9.1.2, p. 23. The (p,h)-adically completed common
cosimplicial algebra of `A`: in every cosimplicial degree, the completed coefficients
are the single-prime δ_p-envelopes (Proposition 4.2.1). -/
@[expose] def completedCommon (p : Nat.Primes) (A : SmoothZ) : SimplexCategory ⥤ CommAlgCat.{0} Sh :=
  common A ⋙ primeCompletionFunctor p

/-- Paper: Proposition 9.1.2, p. 23. The completion map from the common
cosimplicial algebra to its levelwise (p,h)-adic completion. -/
@[expose] def toCompletedCommon (p : Nat.Primes) (A : SmoothZ) : common A ⟶ completedCommon p A :=
  (Functor.rightUnitor (common A)).inv ≫ Functor.whiskerLeft (common A) (completionUnit p)

/-- Paper: Proposition 9.1.2, p. 23. Reduction modulo `p^k, h^m` followed by the
limit computes the derived p-completion: the normalized cochains of the levelwise
completion are derived p-complete, and the completion map from `K(A)` is initial
among maps to derived p-complete objects of `D(Ŝ)`. -/
theorem completedCommon_derivedCompletion (p : Nat.Primes) (A : SmoothZ) :
    let I : Ideal Sh := Ideal.span {((p : ℕ) : Sh)}
    let u := (Qh).map (normalizeMap (toCompletedCommon p A))
    IsDerivedComplete I ((Qh).obj (normalize (completedCommon p A))) ∧
      ∀ K : DerivedCategory (ModuleCat.{0} Sh), IsDerivedComplete I K →
        Function.Bijective (fun g : (Qh).obj (normalize (completedCommon p A)) ⟶ K => u ≫ g) := by
  let t := algebraMap S Sh h
  have hc := PrimeAction.normalize_complete p (common A) (primeCompletionFunctor p) (fun _ => rfl)
  have hp : Ideal.span {(p.val : Sh)} ≤ Ideal.span {(p.val : Sh), t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have ht : Ideal.span {t} ≤ Ideal.span {(p.val : Sh), t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine ⟨fun r hr => hc r (hp hr), PrimeAction.universal t (p.val : Sh)
    (normalizeMap (toCompletedCommon p A)) ?_ (cochains_complete A) (fun r hr => hc r (ht hr))⟩
  intro n
  apply PrimeAction.normalize_comparison
  exact PrimeAction.coefficient_comparison p _ (PrimeAction.common_regular A ⦋n⦌)
    (PrimeAction.cancel_common A ⦋n⦌ p)

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. The data of a Frobenius on
the derived p-completion of `K(A)`, presented on the strict completed cosimplicial
algebra: a ring endomorphism in every cosimplicial degree, for every smooth `A`. -/
structure FrobeniusData (p : Nat.Primes) where
  phi (A : SmoothZ) (n : SimplexCategory) :
    (completedCommon p A).obj n →+* (completedCommon p A).obj n

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. The Frobenius laws: each
`phi` commutes with every cosimplicial operator (hence is an algebra map on the
totalization), is natural in all maps of smooth algebras, is semilinear for
`q ↦ q^p`, and lifts Frobenius modulo p. -/
structure FrobeniusData.Laws {p : Nat.Primes} (F : FrobeniusData p) : Prop where
  cosimplicial (A : SmoothZ) {n m : SimplexCategory} (g : n ⟶ m) (x : (completedCommon p A).obj n) :
    F.phi A m ((completedCommon p A).map g x) = (completedCommon p A).map g (F.phi A n x)
  natural {A B : SmoothZ} (f : A ⟶ B) (n : SimplexCategory) (x : (completedCommon p A).obj n) :
    F.phi B n ((primeCompletionFunctor p).map ((commonMap f).app n) x) =
      (primeCompletionFunctor p).map ((commonMap f).app n) (F.phi A n x)
  semilinear (A : SmoothZ) (n : SimplexCategory) (s : Sh) :
    F.phi A n (algebraMap Sh _ s) = algebraMap Sh _ (qPow (p : ℕ) s)
  lift (A : SmoothZ) (n : SimplexCategory) (x : (completedCommon p A).obj n) :
    F.phi A n x - x ^ (p : ℕ) ∈ Ideal.span {((p : ℕ) : (completedCommon p A).obj n)}

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. A Frobenius: data
satisfying the Frobenius laws. -/
structure Frobenius (p : Nat.Primes) extends FrobeniusData p where
  laws : toFrobeniusData.Laws

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. The Frobenius of the
single-prime δ_p-envelopes acts on the completed common algebra of every smooth `A`. -/
theorem exists_frobenius (p : Nat.Primes) : Nonempty (Frobenius p) := by
  let D : FrobeniusData p := ⟨fun A a => PrimeAction.operation A a p⟩
  refine ⟨⟨D, ?_⟩⟩
  constructor
  · exact fun A {_ _} f x => PrimeAction.operation_simplex A _ p f x
  · exact fun {_ _} f n x => PrimeAction.operation_natural _ n p f x
  · obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
    exact fun A n => PrimeAction.operation_base A n p _ hu
  · exact fun A n => PrimeAction.operation_lift A n p

section IntegralPoint

open scoped Pointwise

private theorem proper_of_aug {B : Type} [CommRing B] (p : Nat.Primes) (t : B)
    (ε : (B ⧸ Ideal.span {t}) →+* ZMod p.val) (x y : B) :
    (p.val : B) * x ≠ 1 - t * y := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let f := ε.comp (Ideal.Quotient.mk (Ideal.span {t}))
  have hf : f t = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), map_zero]
  intro he
  have hz := congrArg f he
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_sub, map_one, map_mul, hf,
    zero_mul, sub_zero] at hz
  exact zero_ne_one hz

/-- The factorial special fibre maps to the residue field at the integral point
by the first PD quotient followed by the special augmentation. -/
private theorem stage_proper {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (p : Nat.Primes)
    (r : (R ⧸ Ideal.span {algebraMap S R h}) →+* ℤ) (x y : coefficient U) :
    (p.val : coefficient U) * x ≠ 1 - parameter (coefficient U) * y := by
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap (MvPolynomial (Fin e) S) U.C)).toAlgebra
  have ht : (parameter (coefficient U) : Y.HLimit) = parameter Y.HLimit := by
    change Y.completedBaseMap (AdicCompletion.of _ S h) = _
    exact congrArg Y.HSystem.of ((AdicCompletion.mapₐ_of _ _ h).trans
      ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ h)))
  have hk : F.level 1 ≤ RingHom.ker U.specialAug := by
    change ((Nat.factorial 1 : U.specialEnvelope.object) •
      U.specialEnvelope.object.dividedPowers.pdFiltration 1 : Ideal U.specialEnvelope.object) ≤ _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
    exact U.specialAug_spec.2
  let π := (Pi.evalRingHom _ 1).comp F.limit.subtype
  let ev := (Ideal.Quotient.lift _ U.specialAug (fun _ hx => RingHom.mem_ker.mp (hk hx))).comp π
  let a := (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap S R h}))).toRingHom.comp ev
  let ε := (Int.castRingHom (ZMod p.val)).comp (r.comp a)
  rw [ht]
  exact proper_of_aug p (parameter Y.HLimit) (ε.comp Y.specialFiberEquiv.toRingEquiv.toRingHom) x y

/-- A relation expressing one in (p,h) would already hold at a finite stage. -/
private theorem colimit_proper {J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ CommAlgCat.{0} Sh) {c : Cocone D} (hc : IsColimit c) (p : Nat.Primes)
    (hD : ∀ i (x y : D.obj i),
      (p.val : D.obj i) * x ≠ 1 - parameter (D.obj i) * y) :
    ∀ x y : c.pt, (p.val : c.pt) * x ≠ 1 - parameter c.pt * y := by
  intro x y hab
  obtain ⟨i, u, rfl⟩ := Concrete.isColimit_exists_rep D hc x
  obtain ⟨j, v, rfl⟩ := Concrete.isColimit_exists_rep D hc y
  have he : (c.ι.app i).hom ((p.val : D.obj i) * u) =
      (c.ι.app j).hom (1 - parameter (D.obj j) * v) := by
    rw [map_mul, map_natCast, map_sub, map_one, map_mul, parameter, AlgHom.commutes]
    exact hab
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq D hc _ _ he
  apply hD k ((D.map f).hom u) ((D.map g).hom v)
  have he' : (D.map f).hom ((p.val : D.obj i) * u) =
      (D.map g).hom (1 - parameter (D.obj j) * v) := hfg
  rw [map_mul, map_natCast, map_sub, map_one, map_mul, parameter, AlgHom.commutes] at he'
  exact he'

private theorem point_proper (A : SmoothZ) (e : A.obj ≃+* ℤ) (p : Nat.Primes) :
    let B := (common A).obj ⦋0⦌
    ∀ x y : B, (p.val : B) * x ≠ 1 - parameter B * y := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋0⦌
  let c := E.mapCocone (colimit.cocone (stages A))
  have hc : IsColimit c := isColimitOfPreserves E (colimit.isColimit (stages A))
  exact colimit_proper (stages A ⋙ E) hc p fun i =>
    stage_proper ((stage A i).blocks 0) p (e.toRingHom.comp (fiberEquiv A).toRingHom)

end IntegralPoint

/-- Paper: Proposition 9.1.2, p. 23. Non-vacuity witness: on the integral point
the completed common algebra is nonzero in degree zero and every Frobenius moves `q`. -/
theorem frobenius_witness (p : Nat.Primes) (F : Frobenius p) :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* ℤ),
      let q := algebraMap Sh ((completedCommon p A).obj ⦋0⦌) (algebraMap S Sh Polynomial.X)
      Nontrivial ((completedCommon p A).obj ⦋0⦌) ∧ F.phi A ⦋0⦌ q ≠ q := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, inferInstanceAs (Algebra.Smooth ℤ ℤ)⟩
  let e : A.obj ≃+* ℤ := RingEquiv.refl ℤ
  refine ⟨A, e, ?_⟩
  intro q
  have hq : q ^ p.val ≠ q := PrimeAction.detect_q p _ (PrimeAction.common_regular A ⦋0⦌)
    (PrimeAction.cancel_common A ⦋0⦌ p) (point_proper A e p)
  refine ⟨⟨q ^ p.val, q, hq⟩, ?_⟩
  obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
  dsimp only [q]
  rw [F.laws.semilinear, hu, map_pow]
  exact hq

/-! ### Proposition 9.1.2, semilinear operations on the totalization -/

section RestrictScalars

/-- Underlying carrier of a `CommAlgCat.{0} Sh` with scalars restricted along `σ : Ŝ →+* Ŝ`. -/
@[expose] def RestrictedAlg (_σ : Sh →+* Sh) (B : CommAlgCat.{0} Sh) : Type := B.carrier

instance instCommRingRestrictedAlg (σ : Sh →+* Sh) (B : CommAlgCat.{0} Sh) :
    CommRing (RestrictedAlg σ B) := inferInstanceAs (CommRing B.carrier)

instance instAlgebraRestrictedAlg (σ : Sh →+* Sh) (B : CommAlgCat.{0} Sh) :
    Algebra Sh (RestrictedAlg σ B) := Algebra.compHom B.carrier σ

/-- Restriction of scalars on `CommAlgCat.{0} Sh` along a ring endomorphism of `Ŝ`. -/
@[expose] def restrictAlg (σ : Sh →+* Sh) : CommAlgCat.{0} Sh ⥤ CommAlgCat.{0} Sh where
  obj B := CommAlgCat.of Sh (RestrictedAlg σ B)
  map f := CommAlgCat.ofHom
    { toRingHom := f.hom.toRingHom
      commutes' := fun s => f.hom.commutes (σ s) }
  map_id _ := rfl
  map_comp _ _ := rfl

end RestrictScalars

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Semilinear cosimplicial
morphism induced by `F : Frobenius p`: the levelwise `phi` as a map of cosimplicial
Ŝ-algebras into the completed common algebra with scalars restricted along `q ↦ q^p`. -/
@[expose] def Frobenius.toCosimplicialHom {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
    completedCommon p A ⟶ completedCommon p A ⋙ restrictAlg (qPow (p : ℕ)) where
  app n := CommAlgCat.ofHom
    { toRingHom := F.phi A n
      commutes' := fun s => F.laws.semilinear A n s }
  naturality n m g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact F.laws.cosimplicial A g x

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Induced `q ↦ q^p` semilinear
morphism on the totalized E∞-algebra of the completed common cosimplicial algebra. -/
@[expose] def Frobenius.onTotalization {M : DiscreteModel} (T : Totalization M)
    {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ) :
    T.total.obj (completedCommon p A) ⟶
      T.total.obj (completedCommon p A ⋙ restrictAlg (qPow (p : ℕ))) :=
  T.total.map (F.toCosimplicialHom A)

/-! ### Proposition 9.1.2, the framed Frobenius lift in degree zero -/

section Sweep303Line

local notation "P1" => MvPolynomial (Fin 1) S

/-- On the line with its identity frame, the coordinate and its `p`-th power differ in the
`p`-completed lift: they are separated by the reduction `q ↦ 1`, `p ↦ 0` to `𝔽_p[t]`. -/
private theorem s9a_coordinate_pow_ne (p : Nat.Primes) (E : EtaleFrame 1 P1)
    (hg : E.g = AlgHom.id S _) :
    AdicCompletion.of (Ideal.span {((p : ℕ) : hat(P1))}) hat(P1) (E.t 0) ^ (p : ℕ) ≠
      AdicCompletion.of _ _ (E.t 0) := by
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  let T := Polynomial (ZMod (p : ℕ))
  let c : S →+* T := Polynomial.eval₂RingHom (Int.castRingHom T) 1
  let f0 : P1 →+* T := MvPolynomial.eval₂Hom c (fun _ => Polynomial.X)
  have hf0h : f0 (algebraMap S P1 h) = 0 := by
    have h1 : f0 (algebraMap S P1 h) = c h := MvPolynomial.eval₂Hom_C _ _ _
    have h2 : c h = c Polynomial.X - c 1 := map_sub c Polynomial.X 1
    have h3 : c Polynomial.X = 1 := Polynomial.eval₂_X _ _
    rw [h1, h2, h3, map_one, sub_self]
  let f1 : red(P1) →+* T := Ideal.Quotient.lift _ f0 (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hf0h, mul_zero])
  let f2 : hat(P1) →+* T := f1.comp (AdicCompletion.evalOneₐ (hIdeal(P1))).toRingHom
  have hf2p : f2 ((p : ℕ) : hat(P1)) = 0 := by
    rw [map_natCast, ← map_natCast (Polynomial.C : ZMod (p : ℕ) →+* T), ZMod.natCast_self,
      map_zero]
  let f3 : (hat(P1) ⧸ Ideal.span {((p : ℕ) : hat(P1))}) →+* T :=
    Ideal.Quotient.lift _ f2 (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hf2p, mul_zero])
  let ψ := f3.comp (AdicCompletion.evalOneₐ (Ideal.span {((p : ℕ) : hat(P1))})).toRingHom
  have ht : E.t 0 = algebraMap P1 hat(P1) (E.g (MvPolynomial.X 0)) := rfl
  rw [hg, AlgHom.id_apply] at ht
  have hψ : ψ (AdicCompletion.of _ _ (E.t 0)) = Polynomial.X := by
    have h1 : ψ (AdicCompletion.of _ _ (algebraMap P1 hat(P1) (MvPolynomial.X 0))) =
        f0 (MvPolynomial.X 0) := rfl
    rw [ht, h1]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  intro heq
  have h1 := congrArg ψ heq
  rw [map_pow, hψ] at h1
  have hdeg := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
  exact p.property.one_lt.ne' hdeg

end Sweep303Line

section FramedFrobenius

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Proposition 9.1.2, p. 23. The p-adic completion of the h-adically
completed framed lift; this is the degree-zero term of the p-completed
Aomoto–Jackson complex. -/
local notation "pc(" p "," X ")" => AdicCompletion (Ideal.span {((p : ℕ) : X)}) X

/-- Paper: Proposition 9.1.2, p. 23. The coordinate dilation `γᵢ` extended to
the p-adic completion. -/
@[expose] def framedShift (p : Nat.Primes) (E : EtaleFrame d R) (i : Fin d) :
    pc(p, hat(R)) →ₐ[S] pc(p, hat(R)) :=
  AdicCompletion.mapₐ (E.shift i) (by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

/-- Paper: Proposition 9.1.2, p. 23. In étale coordinates there is a unique
Frobenius lift on the p-completed lift: it reduces to Frobenius modulo p, raises
each coordinate to its p-th power, and sends `q` to `q^p`. -/
theorem exists_framedFrobenius (p : Nat.Primes) (E : EtaleFrame d R) :
    ∃! φ : pc(p, hat(R)) →+* pc(p, hat(R)),
      (∀ i, φ (AdicCompletion.of _ _ (E.t i)) = AdicCompletion.of _ _ (E.t i) ^ (p : ℕ)) ∧
      φ (AdicCompletion.of _ _ (algebraMap S hat(R) Polynomial.X)) =
        AdicCompletion.of _ _ (algebraMap S hat(R) Polynomial.X) ^ (p : ℕ) ∧
      ∀ x, φ x - x ^ (p : ℕ) ∈ Ideal.span {((p : ℕ) : pc(p, hat(R)))} := by
  sorry

/-- Paper: Proposition 9.1.2, p. 23. The framed Frobenius lift. -/
def framedFrobenius (p : Nat.Primes) (E : EtaleFrame d R) : pc(p, hat(R)) →+* pc(p, hat(R)) :=
  (exists_framedFrobenius p E).exists.choose

/-- Paper: Proposition 9.1.2, p. 23. The framed Frobenius lift raises each
coordinate and the parameter to their p-th powers and lifts Frobenius modulo p. -/
theorem framedFrobenius_spec (p : Nat.Primes) (E : EtaleFrame d R) :
    (∀ i, framedFrobenius p E (AdicCompletion.of _ _ (E.t i)) = AdicCompletion.of _ _ (E.t i) ^ (p : ℕ)) ∧
    framedFrobenius p E (AdicCompletion.of _ _ (algebraMap S hat(R) Polynomial.X)) =
      AdicCompletion.of _ _ (algebraMap S hat(R) Polynomial.X) ^ (p : ℕ) ∧
    ∀ x, framedFrobenius p E x - x ^ (p : ℕ) ∈ Ideal.span {((p : ℕ) : pc(p, hat(R)))} :=
  (exists_framedFrobenius p E).exists.choose_spec

/-- Paper: proof of Proposition 9.1.2, p. 23. The framed Frobenius commutes with
every coordinate dilation. Dividing `γᵢφ(f) - φ(f) = φ(γᵢf - f)` by `h xᵢ` gives
identity (5.1.1), `∂_{q,i} φ(f) = [p]_q xᵢ^{p-1} φ(∂_{q,i} f)`. -/
theorem framedFrobenius_shift (p : Nat.Primes) (E : EtaleFrame d R) (i : Fin d) (x : pc(p, hat(R))) :
    framedFrobenius p E (framedShift p E i x) = framedShift p E i (framedFrobenius p E x) := by
  sorry

/-- Paper: Proposition 9.1.2, p. 23. Non-vacuity witness on the polynomial line
with its identity frame: the framed Frobenius moves the coordinate `t` (to `t^p`). -/
theorem framedFrobenius_witness (p : Nat.Primes) :
    ∃ E : EtaleFrame 1 (MvPolynomial (Fin 1) S), E.g = AlgHom.id S _ ∧
      framedFrobenius p E (AdicCompletion.of _ _ (E.t 0)) ≠ AdicCompletion.of _ _ (E.t 0) := by
  refine ⟨Translation.frame.toEtaleFrame, Translation.exists_frame.choose_spec.1, ?_⟩
  rw [(framedFrobenius_spec p _).1 0]
  exact s9a_coordinate_pow_ne p _ Translation.exists_frame.choose_spec.1

end FramedFrobenius

/-! ### Proposition 9.1.2, comparison of the two Frobenius actions in degree zero -/

section Sweep303Deg0

/-- Degree zero of the Aomoto–Jackson complex is the single empty wedge, and `hat(R)` is
already `h`-adically complete, so the constant embedding into the completed degree-zero term
is a bijection. -/
private theorem s9a_deg0_bijective {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (E : EtaleFrame d R) :
    Function.Bijective (fun r : hat(R) =>
      AdicCompletion.of (Ideal.span (Set.singleton h)) (E.L.X 0) (fun _ => r)) := by
  let Ih : Ideal S := Ideal.span (Set.singleton h)
  let N := (Fin 0 ↪o Fin d) → hat(R)
  have hI : Ih.map (algebraMap S R) = hIdeal(R) :=
    (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  have h1 : IsAdicComplete (hIdeal(R)) hat(R) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have h2 : IsAdicComplete (Ih.map (algebraMap S R)) hat(R) := by
    rw [hI]
    exact h1
  have h3 : IsAdicComplete Ih hat(R) :=
    (IsAdicComplete.map_algebraMap_iff («S» := R) Ih hat(R)).mp h2
  have : Unique (Fin 0 ↪o Fin d) :=
    ⟨⟨OrderEmbedding.ofIsEmpty⟩, fun a => DFunLike.ext _ _ (fun i => i.elim0)⟩
  let cl : hat(R) →ₗ[S] N := LinearMap.pi (fun _ => LinearMap.id)
  let ev : N →ₗ[S] hat(R) := LinearMap.proj default
  have h_ev_cl : ev ∘ₗ cl = LinearMap.id := rfl
  have h_cl_ev : cl ∘ₗ ev = LinearMap.id := by
    apply LinearMap.ext
    intro g
    funext i
    exact congrArg g (Subsingleton.elim default i)
  have hof := AdicCompletion.of_bijective Ih hat(R)
  have hmap : Function.Bijective (AdicCompletion.map Ih cl) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨AdicCompletion.map Ih ev, fun z => ?_, fun z => ?_⟩
    · rw [AdicCompletion.map_comp_apply, h_ev_cl, AdicCompletion.map_id]
      rfl
    · rw [AdicCompletion.map_comp_apply, h_cl_ev, AdicCompletion.map_id]
      rfl
  exact hmap.comp hof

end Sweep303Deg0

section FramedFrobeniusComparison

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Termwise `p`-adic completion
on `Ŝ`-modules, used to `p`-complete the Aomoto–Jackson complex. -/
@[expose] def modulePrimeCompletion (p : Nat.Primes) : ModuleCat.{0} Sh ⥤ ModuleCat.{0} Sh where
  obj M := ModuleCat.of Sh (AdicCompletion (Ideal.span {((p : ℕ) : Sh)}) M)
  map f := ModuleCat.ofHom ((AdicCompletion.map (Ideal.span {((p : ℕ) : Sh)}) f.hom).restrictScalars Sh)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (AdicCompletion.map_id (Ideal.span {((p : ℕ) : Sh)}) M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x)
      (AdicCompletion.map_comp (Ideal.span {((p : ℕ) : Sh)}) f.hom g.hom).symm

instance instModulePrimeCompletionZeroSec9a (p : Nat.Primes) :
    (modulePrimeCompletion p).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x)
      (map_zero (AdicCompletion.map (Ideal.span {((p : ℕ) : Sh)}) (M := X) (N := Y)))

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Completion map from an `Ŝ`-module
into its `p`-adic completion. -/
@[expose] def modulePrimeCompletionUnit (p : Nat.Primes) :
    𝟭 (ModuleCat.{0} Sh) ⟶ modulePrimeCompletion p where
  app M := ModuleCat.ofHom (AdicCompletion.of (Ideal.span {((p : ℕ) : Sh)}) M)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_of (Ideal.span {((p : ℕ) : Sh)}) f.hom x).symm

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Canonical identification of
`pc(p, hat(R))` with degree zero of the `p`-completed Aomoto–Jackson complex. -/
@[expose] def framedDeg0ToCompleted {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (p : Nat.Primes) (E : EtaleFrame d R) :
    AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R) →+
      (((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj E.L)).X 0 :=
  let Ih : Ideal S := Ideal.span (Set.singleton h)
  let IpR : Ideal hat(R) := Ideal.span {((p : ℕ) : hat(R))}
  let IpS : Ideal Sh := Ideal.span {((p : ℕ) : Sh)}
  let M := (((Hh).obj E.L).X 0)
  let f : hat(R) →ₗ[ℤ] M :=
    { toFun := fun r => AdicCompletion.of Ih (E.L.X 0) (fun _ => r)
      map_add' := fun x y => by
        show AdicCompletion.of Ih (E.L.X 0) ((fun _ => x) + (fun _ => y)) = _
        exact map_add _ _ _
      map_smul' := fun n x => by
        show AdicCompletion.of Ih (E.L.X 0) (n • (fun _ => x)) = n • _
        exact map_zsmul _ _ _ }
  { toFun := fun x =>
      ⟨fun n =>
        Submodule.mapQ ((IpR ^ n • (⊤ : Submodule hat(R) hat(R))).restrictScalars ℤ)
          ((IpS ^ n • (⊤ : Submodule Sh M)).restrictScalars ℤ) f (by
            rintro r hr
            rw [Submodule.restrictScalars_mem, Ideal.span_singleton_pow,
              Submodule.ideal_span_singleton_smul] at hr
            rcases hr with ⟨y, -, rfl⟩
            rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.span_singleton_pow,
              Submodule.ideal_span_singleton_smul]
            refine ⟨f y, Submodule.mem_top, ?_⟩
            change (((p.val : Sh) ^ n) • f y) = f ((((p.val : hat(R)) ^ n) • y))
            rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
              map_nsmul]) (x.val n), by
        intro m n hmn
        have hx := x.property hmn
        dsimp only
        rw [← hx]
        obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        rw [← hr]
        rfl⟩
    map_zero' := by
      apply Subtype.ext; funext n; exact map_zero _
    map_add' := fun x y => by
      apply Subtype.ext; funext n
      exact map_add (Submodule.mapQ ((IpR ^ n • (⊤ : Submodule hat(R) hat(R))).restrictScalars ℤ)
        ((IpS ^ n • (⊤ : Submodule Sh M)).restrictScalars ℤ) f _) (x.val n) (y.val n) }

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Existence of a `Frobenius p`
whose induced action on `normalize (completedCommon p A)` intertwines, via the
`p`-completed framed comparison induced by `framedEquiv`, with a `q ↦ q^p`
semilinear cochain map on the `p`-completed Aomoto–Jackson complex acting in
degree zero as `framedFrobenius p P.toEtaleFrame`. -/
theorem exists_frobenius_framed (p : Nat.Primes) :
    ∃ F : Frobenius p,
      ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
        (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj),
        let Rσ := ModuleCat.restrictScalars.{0} (qPow (p : ℕ))
        let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
        let Cp := normalize (completedCommon p A)
        let extLp := Lp.extend ComplexShape.embeddingUpNat
        let extCp := Cp.extend ComplexShape.embeddingUpNat
        let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
          (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
        let uC : (Qh).obj (cochains.obj A) ⟶ (Qh).obj Cp :=
          (Qh).map (normalizeMap (toCompletedCommon p A))
        ∃ (eP : (Qh).obj Lp ≅ (Qh).obj Cp)
          (frobCoh : extCp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extCp)
          (ψ : extLp ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extLp),
          uL ≫ eP.hom = (framedEquiv P A φ).hom ≫ uC ∧
          (∀ (n : ℕ) (x : Cp.X n),
            ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
              (frobCoh.f (n : ℤ)
                ((Cp.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x))).val =
              F.phi A ⦋n⦌ x.val) ∧
          (∀ x : AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R),
            (Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
              (ψ.f (0 : ℤ)
                ((Lp.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                  (framedDeg0ToCompleted p P.toEtaleFrame x))) =
              framedDeg0ToCompleted p P.toEtaleFrame (framedFrobenius p P.toEtaleFrame x)) ∧
          DerivedCategory.Q.map ψ ≫ Rσ.mapDerivedCategoryFactors.inv.app extLp ≫ Rσ.mapDerivedCategory.map eP.hom =
            eP.hom ≫ DerivedCategory.Q.map frobCoh ≫ Rσ.mapDerivedCategoryFactors.inv.app extCp := by
  sorry

/-- Paper: Proposition 9.1.2 (Conjecture 6.1), p. 23. Non-vacuity witness for
`framedDeg0ToCompleted`: it is a bijection, so `pc(p, hat(R))` is exactly degree zero
of the `p`-completed Aomoto–Jackson complex (degree zero of `E.L` is the single empty
wedge, and `hat(R)` is already `h`-adically complete). -/
theorem framedDeg0ToCompleted_bijective {d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (p : Nat.Primes) (E : EtaleFrame d R) :
    Function.Bijective (framedDeg0ToCompleted p E) := by
  let Ih : Ideal S := Ideal.span (Set.singleton h)
  let IpR : Ideal hat(R) := Ideal.span {((p : ℕ) : hat(R))}
  let IpS : Ideal Sh := Ideal.span {((p : ℕ) : Sh)}
  let M := (((Hh).obj E.L).X 0)
  let f : hat(R) →ₗ[ℤ] M :=
    { toFun := fun r => AdicCompletion.of Ih (E.L.X 0) (fun _ => r)
      map_add' := fun x y => by
        show AdicCompletion.of Ih (E.L.X 0) ((fun _ => x) + (fun _ => y)) = _
        exact map_add _ _ _
      map_smul' := fun n x => by
        show AdicCompletion.of Ih (E.L.X 0) (n • (fun _ => x)) = n • _
        exact map_zsmul _ _ _ }
  have hfb : Function.Bijective f := s9a_deg0_bijective E
  have hsm : ∀ (n : ℕ) (y : hat(R)),
      ((p.val : Sh) ^ n) • f y = f (((p.val : hat(R)) ^ n) • y) := by
    intro n y
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      map_nsmul]
  have hmem : ∀ (n : ℕ) (r : hat(R)), f r ∈ (IpS ^ n • (⊤ : Submodule Sh M)) ↔
      r ∈ (IpR ^ n • (⊤ : Submodule hat(R) hat(R))) := by
    intro n r
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    constructor
    · rintro ⟨m, -, hm⟩
      obtain ⟨y, rfl⟩ := hfb.2 m
      exact ⟨y, Submodule.mem_top, hfb.1 ((hsm n y).symm.trans hm)⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨f y, Submodule.mem_top, hsm n y⟩
  have hval : ∀ (x : AdicCompletion (Ideal.span {((p : ℕ) : hat(R))}) hat(R)) (n : ℕ)
      (r : hat(R)), x.val n = Submodule.Quotient.mk r →
      (framedDeg0ToCompleted p E x).val n = Submodule.Quotient.mk (f r) := by
    intro x n r hr
    change Submodule.mapQ ((IpR ^ n • (⊤ : Submodule hat(R) hat(R))).restrictScalars ℤ)
      ((IpS ^ n • (⊤ : Submodule Sh M)).restrictScalars ℤ) f _ (x.val n) = _
    rw [hr]
    rfl
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
    have h1 : (framedDeg0ToCompleted p E x).val n = (framedDeg0ToCompleted p E y).val n :=
      congrArg (fun z => z.val n) hxy
    have h2 : f a - f b ∈ (IpS ^ n • (⊤ : Submodule Sh M)) :=
      (Submodule.Quotient.eq _).mp
        ((hval x n a ha.symm).symm.trans (h1.trans (hval y n b hb.symm)))
    have h3 : a - b ∈ (IpR ^ n • (⊤ : Submodule hat(R) hat(R))) :=
      (hmem n (a - b)).mp (by rw [map_sub f a b]; exact h2)
    rw [← ha, ← hb]
    exact (Submodule.Quotient.eq _).mpr h3
  · intro y
    choose b hb using fun n => Submodule.Quotient.mk_surjective _ (y.val n)
    choose a ha using fun n => hfb.2 (b n)
    have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
        AdicCompletion.transitionMap IpR hat(R) hmn (Submodule.Quotient.mk (a n)) =
          Submodule.Quotient.mk (a m) := by
      intro m n hmn
      have hy := y.property hmn
      rw [← hb n, ← hb m] at hy
      have hy' : (Submodule.Quotient.mk (b n) : M ⧸ (IpS ^ m • (⊤ : Submodule Sh M))) =
          Submodule.Quotient.mk (b m) := hy
      have h2 : b n - b m ∈ (IpS ^ m • (⊤ : Submodule Sh M)) :=
        (Submodule.Quotient.eq _).mp hy'
      rw [← ha n, ← ha m, ← map_sub f (a n) (a m)] at h2
      exact (Submodule.Quotient.eq (x := a n) (y := a m) _).mpr ((hmem m _).mp h2)
    refine ⟨⟨fun n => Submodule.Quotient.mk (a n), by
      intro m n hmn
      exact hcompat hmn⟩, ?_⟩
    apply Subtype.ext
    funext n
    rw [← hb n, ← ha n]
    exact hval _ n (a n) rfl

end FramedFrobeniusComparison

end Masullo.ADII.Scholze
