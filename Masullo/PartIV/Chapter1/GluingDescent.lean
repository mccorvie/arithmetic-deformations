module

public import Masullo.PartIV.Chapter1.GluingGraph
import Masullo.PartIV.Chapter1.GluingDescent_Imports

/-! Complete IV.1.5.1 (2026-12-13), descent and the scheme of maps (pp. 389–390). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

/-- Paper: Complete IV.1.5.1, p. 389. Division by n makes any chosen
unit coordinate hₙ the first coordinate. Such translates cover the puncture. -/
theorem unit_translate (U : TestOverX M) :
    ∃ (n : ℕ+) (a : Fˣ), (a : F) = (n : F)⁻¹ ∧ IsUnit (U.pt.coord n) ∧
      ((scalarEndo M a).obj U).pt.coord 1 = U.pt.coord n := by
  obtain ⟨n, hn⟩ := U.pt.exists_isUnit
  let a : Fˣ := (Units.mk0 (n : F) (Nat.cast_ne_zero.mpr n.pos.ne'))⁻¹
  refine ⟨n, a, rfl, hn, ?_⟩
  simpa only [scalarEndo, mul_one] using scalarAct_inv_nat M U.test U.pt n a rfl 1

section

private theorem tensor_map_ext {R S A D : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing D] [Algebra R S] [Algebra R A] [Algebra S D]
    {f g : S ⊗[R] A →ₐ[S] D} (h : ∀ a, f (1 ⊗ₜ[R] a) = g (1 ⊗ₜ[R] a)) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b a =>
    have hb : b ⊗ₜ[R] a = b • (1 ⊗ₜ[R] a) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, map_smul f, map_smul g, h]

end

namespace HorizontalComparison.Normalization

variable (P : C.Normalization) (U : TestOverX M)

/-- Paper: Complete IV.1.5.1, p. 389. The section of the actual J on
a unit test, obtained by applying IV.1.1.3(i) to the prescribed graph. -/
def graphSection (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    (P.J U).alg.obj →ₐ[U.test.carrier] U.test.carrier :=
  (RankOneSpectrum.existsUnique_section_of_isClopen_graph (S := U.test)
    (Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩) hρ hρ'
    (fun x ↦ P.prescribedPoint U x hρ hρ') (P.graph_clopen U hu hρ hρ')).exists.choose

/-- Paper: Complete IV.1.5.1, p. 389. Evaluation of the section at each completed residue field. -/
theorem graphSection_spec (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (e : (P.J U).alg.obj) :
    letI := x.residueMap.toAlgebra
    x.residueMap (P.graphSection U hu hρ hρ' e) = P.prescribedPoint U x hρ hρ' e := by
  exact (RankOneSpectrum.existsUnique_section_of_isClopen_graph (S := U.test)
    (Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩) hρ hρ'
    (fun y ↦ P.prescribedPoint U y hρ hρ') (P.graph_clopen U hu hρ hρ')).exists.choose_spec x e

section

private theorem pullback_baseChange_tmul {U V : TestOverX M}
    (Y : FiniteEtaleCover M) (φ : U ⟶ V) (b : V.test.carrier) (e : (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ)
        (b ⊗ₜ[U.test.carrier] e) =
      algebraMap V.test.carrier (Y.alg V).obj b * Y.pullbackMap φ e := by
  let := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private theorem points_natural {V W : TestOverX M} (φ : U ⟶ V) (ψ : V ⟶ W)
    (χ : U ⟶ W) (hχ : φ ≫ ψ = χ)
    (τ : letI := φ.hom.toRingHom.toAlgebra
         letI := χ.hom.toRingHom.toAlgebra
         V.test.carrier →ₐ[U.test.carrier] W.test.carrier)
    (hτ : letI := φ.hom.toRingHom.toAlgebra
          letI := χ.hom.toRingHom.toAlgebra
          τ.toRingHom = ψ.hom.toRingHom)
    (x : letI := φ.hom.toRingHom.toAlgebra
         (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier)
    (s : P.P.V.unop.obj) :
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    letI := φ.hom.toRingHom.toAlgebra
    letI := χ.hom.toRingHom.toAlgebra
    C.Y.cover.pullbackMap ψ ((P.J U).points φ x (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points χ (τ.comp x) (1 ⊗ₜ[𝓞 H] s) := by
  subst χ
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  let := W.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let J := P.J U
  rw [(P.J U).points_spec φ x s, (P.J U).points_spec (φ ≫ ψ) (τ.comp x) s, ← J.natural]
  generalize J.classify V.test.carrier x (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s)) = q
  induction q using TensorProduct.inductionOn with
  | add q r hq hr => rw [map_add, map_add, map_add, map_add, hq, hr]
  | tmul b e =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, pullback_baseChange_tmul C.Y.cover φ,
      pullback_baseChange_tmul C.Y.cover (φ ≫ ψ), map_mul, C.Y.cover.pullbackMap_comp]
    exact congrArg (· * C.Y.cover.pullbackMap ψ (C.Y.cover.pullbackMap φ e))
      ((RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap ψ) b).trans
        (congrArg (algebraMap W.test.carrier (C.Y.cover.alg W).obj)
          (RingHom.congr_fun hτ.symm b)))

end

section

private theorem pullback_injective (Y : FiniteEtaleCover M) {V : TestOverX M}
    (φ : U ⟶ V) (hφ : Function.Injective φ.hom.toRingHom) :
    Function.Injective (Y.pullbackMap φ) := by
  let := φ.hom.toRingHom.toAlgebra
  let E : Type u := (Y.alg U).obj
  let f := Algebra.ofId U.test.carrier V.test.carrier
  have hf : Function.Injective f := hφ
  intro a b h
  have h₁ : (1 : V.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b := by
    apply (Y.isBaseChange φ).1
    rw [pullback_baseChange_tmul Y φ, pullback_baseChange_tmul Y φ, map_one, one_mul, one_mul]
    exact h
  have h₂ : (1 : U.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E) f.toLinearMap hf
      (by simpa only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using h₁)
  simpa only [TensorProduct.lid_tmul, one_smul] using
    congrArg (TensorProduct.lid U.test.carrier E) h₂

private theorem pullback_separates_on_dense (Y : FiniteEtaleCover M)
    {t : U.test.carrier} (ht : Huber.IsPseudoUniformizer t) (hρ : 0 < ρ) (hρ' : ρ < 1)
    {D : Set (RankOneSpectrum U.test t ρ)} (hD : Dense D) {a b : (Y.alg U).obj}
    (h : ∀ x ∈ D, Y.pullbackMap (U.toRankOne x hρ hρ') a =
      Y.pullbackMap (U.toRankOne x hρ hρ') b) : a = b := by
  obtain ⟨frame⟩ := LocalChart.frame_nonempty U.test.carrier (Y.alg U).obj
  have hcoord (i : Fin frame.n) : frame.coord i a = frame.coord i b := by
    have hzero (x : RankOneSpectrum U.test t ρ) (hx : x ∈ D) :
        x.seminorm (frame.coord i a - frame.coord i b) = 0 := by
      let T := U.atRankOne x hρ hρ'
      let φ : U ⟶ T := U.toRankOne x hρ hρ'
      let : Algebra U.test.carrier T.test.carrier := φ.hom.toRingHom.toAlgebra
      have h₁ : (1 : T.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b := by
        apply (Y.isBaseChange φ).1
        rw [pullback_baseChange_tmul Y φ, pullback_baseChange_tmul Y φ, map_one, one_mul, one_mul]
        exact h x hx
      have hc : x.residueMap (frame.coord i a) = x.residueMap (frame.coord i b) := by
        have h₂ := congrArg (fun q ↦ TensorProduct.rid U.test.carrier T.test.carrier
          ((frame.coord i).lTensor T.test.carrier q)) h₁
        have hR : algebraMap U.test.carrier T.test.carrier = x.residueMap :=
          x.residueFieldTestHom_toRingHom hρ hρ'
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_one] at h₂
        exact (RingHom.congr_fun hR _).symm.trans (h₂.trans (RingHom.congr_fun hR _))
      rw [← x.norm_residueMap, map_sub, hc, sub_self, norm_zero]
    let d := frame.coord i a - frame.coord i b
    have hclosed : IsClosed {x : RankOneSpectrum U.test t ρ | x.seminorm d = 0} :=
      isClosed_eq ((continuous_apply d).comp continuous_induced_dom) continuous_const
    have heval (x : RankOneSpectrum U.test t ρ) : x.seminorm d = 0 :=
      closure_minimal (fun y hy ↦ hzero y hy) hclosed (hD x)
    have hs := normalizedSpectralNorm_spec U.test t ht.isUnit ht.isTopologicallyNilpotent ρ hρ hρ'
    exact sub_eq_zero.mp ((hs.2.2.2.2.2.2.1 d).mp
      (le_antisymm (Real.iSup_le (fun x ↦ (heval x).le) le_rfl) (hs.2.1 d)))
  exact (frame.reconstruct a).symm.trans
    ((Finset.sum_congr rfl fun i _ ↦ congrArg (· • frame.vec i) (hcoord i)).trans
      (frame.reconstruct b))

private theorem pullback_separates (Y : FiniteEtaleCover M) {a b : (Y.alg U).obj}
    (h : ∀ (V : TestOverX M), RankOneFieldTest V → ∀ φ : U ⟶ V,
      Y.pullbackMap φ a = Y.pullbackMap φ b) : a = b := by
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  exact pullback_separates_on_dense U Y ht hρ hρ' dense_univ fun x _ ↦
    h _ (U.atRankOne_isFieldTest x hρ hρ') (U.toRankOne x hρ hρ')

end

section

private theorem residueField_lift {B : Type u} [CommRing B] {S : UniformTateTest B}
    {ϖ : S.carrier} (x : RankOneSpectrum S ϖ ρ)
    {K : Type u} [NormedField K] [CompleteSpace K] (f : S.carrier →+* K)
    (hf : ∀ a, ‖f a‖ = x.seminorm a) :
    ∃ j : x.CompletedResidueField →+* K, Isometry j ∧ j.comp x.residueMap = f := by
  classical
  let R := S.carrier ⧸ x.kerIdeal
  let _ : IsDomain R := x.isDomain_quotientKer
  let L := FractionRing R
  let q : S.carrier →+* R := Ideal.Quotient.mk _
  let f₀ : R →+* K := Ideal.Quotient.lift x.kerIdeal f fun a ha ↦
    norm_eq_zero.mp ((hf a).trans ((x.mem_kerIdeal_iff a).mp ha))
  have h₀ : Function.Injective f₀ := by
    refine (injective_iff_map_eq_zero f₀).mpr ?_
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    intro ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((x.mem_kerIdeal_iff a).mpr
      ((hf a).symm.trans (norm_eq_zero.mpr ha)))
  let f₁ : L →+* K := IsFractionRing.lift h₀
  have h₁ (a : S.carrier) : f₁ (algebraMap R L (q a)) = f a :=
    IsLocalization.lift_eq _ _
  have hnorm (l : L) : ‖f₁ l‖ = x.residueAbs l := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R l
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change ‖f₁ (algebraMap R L (q a) / algebraMap R L (q b))‖ =
      x.residueAbs (algebraMap R L (q a) / algebraMap R L (q b))
    have hq (r : S.carrier) : x.residueAbs (algebraMap R L (q r)) = x.seminorm r :=
      x.residueAbs_apply r
    simp only [map_div₀, norm_div, h₁, hf, hq]
  let e := (WithAbs.equiv x.residueAbs).toRingHom
  let i : WithAbs x.residueAbs →+* x.CompletedResidueField := x.residueFracMap.comp e
  let f₂ : WithAbs x.residueAbs →+* K := f₁.comp e
  have hi : Isometry i := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact x.norm_residueFracMap (a - b).ofAbs
  have hf₂ : Isometry f₂ := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hnorm (a - b).ofAbs
  have hd : DenseRange i := by
    refine x.denseRange_residueFracMap.mono ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨WithAbs.toAbs _ l, rfl⟩
  let j := IsDenseInducing.extendRingHom hi.isUniformInducing hd hf₂.uniformContinuous
  have hj' (a : WithAbs x.residueAbs) : j (i a) = f₂ a :=
    IsDenseInducing.extendRingHom_eq hi.isUniformInducing hd hf₂.uniformContinuous a
  have hjc : Continuous j :=
    IsDenseInducing.continuous_extendRingHom hi.isUniformInducing hd hf₂.uniformContinuous
  have hn (a : x.CompletedResidueField) : ‖j a‖ = ‖a‖ :=
    hd.induction_on a (isClosed_eq hjc.norm continuous_norm) fun t ↦
      (congrArg norm (hj' t)).trans ((hnorm t.ofAbs).trans (x.norm_residueFracMap t.ofAbs).symm)
  have hj : Isometry j := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
  refine ⟨j, hj, RingHom.ext fun a ↦ ?_⟩
  rw [RingHom.comp_apply, ← x.residueFracMap_mk]
  exact (hj' (WithAbs.toAbs _ (algebraMap R L (q a)))).trans (h₁ a)

end

section

private theorem fieldTest_factor {V : TestOverX M} (φ : U ⟶ V)
    (hV : RankOneFieldTest V) (hu : IsUnit (U.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (z : RankOneSpectrum V.test (φ.hom.toRingHom (U.pt.coord 1)) ρ)
      (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
      (ψ : U.atRankOne x hρ hρ' ⟶ V.atRankOne z hρ hρ'),
      U.toRankOne x hρ hρ' ≫ ψ = φ ≫ V.toRankOne z hρ hρ' := by
  let _ := hV.1.toField
  let t := φ.hom.toRingHom (U.pt.coord 1)
  have ht : IsUnit t := hu.map φ.hom.toRingHom
  have htn : IsTopologicallyNilpotent t :=
    (U.pt.isTopologicallyNilpotent 1).map φ.hom.continuous_toRingHom
  have hn : Nonempty (RankOneSpectrum V.test t ρ) := by
    by_contra! he
    have hz := (normalizedSpectralNorm_spec V.test t ht htn ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨z⟩ := hn
  let x : RankOneSpectrum U.test (U.pt.coord 1) ρ :=
    { seminorm :=
        { toFun := fun a ↦ z.seminorm (φ.hom.toRingHom a)
          map_zero' := by rw [map_zero, map_zero]
          add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add _ _ _
          neg' := fun a ↦ by rw [map_neg]; exact map_neg_eq_map _ _
          map_one' := by rw [map_one, map_one]
          map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
      continuous_seminorm := z.continuous_seminorm.comp φ.hom.continuous_toRingHom
      le_one_on_plus := fun a ha ↦ z.le_one_on_plus _ (φ.hom.map_mem_plus a ha)
      normalized := z.normalized }
  obtain ⟨j, hj, hcomp⟩ := residueField_lift x (z.residueMap.comp φ.hom.toRingHom)
    (fun a ↦ z.norm_residueMap (φ.hom.toRingHom a))
  have hjnorm (a : x.CompletedResidueField) : ‖j a‖ = ‖a‖ := by
    simpa only [map_zero, dist_zero_right] using hj.dist_eq a 0
  let ψ : (U.atRankOne x hρ hρ').test ⟶ (V.atRankOne z hρ hρ').test :=
    { toRingHom := j
      continuous_toRingHom := hj.continuous
      map_mem_plus := fun a ha ↦ (hjnorm a).trans_le ha
      commutes := RingHom.ext fun b ↦
        (RingHom.congr_fun hcomp (U.test.algebraMapB b)).trans
          (congrArg z.residueMap (RingHom.congr_fun φ.hom.commutes b)) }
  have hψ : (U.toRankOne x hρ hρ').hom ≫ ψ = φ.hom ≫ (V.toRankOne z hρ hρ').hom := by
    apply UniformTateTest.Hom.ext
    show j.comp (x.residueFieldTestHom hρ hρ').toRingHom =
      (z.residueFieldTestHom hρ hρ').toRingHom.comp φ.hom.toRingHom
    rwa [x.residueFieldTestHom_toRingHom, z.residueFieldTestHom_toRingHom]
  refine ⟨z, x, ⟨ψ, ?_⟩, TestOverX.Hom.ext hψ⟩
  calc
    _ = U.pt.map ((U.toRankOne x hρ hρ').hom ≫ ψ) := (PuncturedTowerPoint.map_comp _ _ _).symm
    _ = U.pt.map (φ.hom ≫ (V.toRankOne z hρ hρ').hom) := congrArg (U.pt.map ·) hψ
    _ = _ := by rw [PuncturedTowerPoint.map_comp, φ.map_pt]; rfl

end

section

private def unitGraphIso (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    letI := U.test.algebraMapB.toAlgebra
    (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj :=
  (P.J U).points (𝟙 U) (P.graphSection U hu hρ hρ')

private theorem unitGraph_atRankOne (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := (U.atRankOne x hρ hρ').test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap (U.toRankOne x hρ hρ') (P.unitGraphIso U hu hρ hρ' (1 ⊗ₜ[𝓞 H] s)) =
      P.prescribedAt U x hρ hρ' (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := (U.atRankOne x hρ hρ').test.algebraMapB.toAlgebra
  let φ := U.toRankOne x hρ hρ'
  let := (𝟙 U : U ⟶ U).hom.toRingHom.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let τ : U.test.carrier →ₐ[U.test.carrier] (U.atRankOne x hρ hρ').test.carrier :=
    { φ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  have hp : τ.comp (P.graphSection U hu hρ hρ') =
      ((P.J U).points φ).symm (P.prescribedAt U x hρ hρ') := by
    apply AlgHom.ext
    intro e
    exact (RingHom.congr_fun (x.residueFieldTestHom_toRingHom hρ hρ') _).trans
      ((P.graphSection_spec U hu hρ hρ' x e).trans (P.prescribedPoint_spec U x hρ hρ' e))
  refine (P.points_natural U (𝟙 U) φ φ (Category.id_comp φ) τ rfl
    (P.graphSection U hu hρ hρ') s).trans ?_
  rw [hp, Equiv.apply_symm_apply]

private theorem unitGraph_spec (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (V : TestOverX M) (hV : RankOneFieldTest V) (φ : U ⟶ V) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap φ (P.unitGraphIso U hu hρ hρ' (1 ⊗ₜ[𝓞 H] s)) =
      P.prescribed V hV (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  obtain ⟨z, x, ψ, hψ⟩ := fieldTest_factor U φ hV hu hρ hρ'
  let _ := hV.1.toField
  let ξ := V.toRankOne z hρ hρ'
  have hξ : Function.Injective ξ.hom.toRingHom := by
    rw [show ξ.hom.toRingHom = z.residueMap from z.residueFieldTestHom_toRingHom hρ hρ']
    exact RingHom.injective z.residueMap
  apply pullback_injective V C.Y.cover ξ hξ
  have hcomp := C.Y.cover.pullbackMap_comp φ ξ
  rw [← RingHom.comp_apply, ← hcomp, ← hψ, C.Y.cover.pullbackMap_comp, RingHom.comp_apply,
    P.unitGraph_atRankOne U hu hρ hρ' x s]
  let := (V.atRankOne z hρ hρ').test.algebraMapB.toAlgebra
  exact ((P.prescribed_natural (U.atRankOne_isFieldTest x hρ hρ')
    (V.atRankOne_isFieldTest z hρ hρ') ψ 1 s).trans (by rw [map_one])).trans
    ((P.prescribed_natural hV (V.atRankOne_isFieldTest z hρ hρ') ξ 1 s).trans
      (by rw [map_one])).symm

end

/-- Paper: Complete IV.1.5.1, p. 389. After translation and transport
back, there is exactly one isomorphism inducing the prescriptions on
all valued field tests. In particular different translates agree. -/
theorem existsUnique_testIso :
    letI := U.test.algebraMapB.toAlgebra
    ∃! f : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj,
      ∀ (Z : TestOverX M) (hZ : RankOneFieldTest Z) (φ : U ⟶ Z) (s : P.P.V.unop.obj),
        letI := Z.test.algebraMapB.toAlgebra
        C.Y.cover.pullbackMap φ (f (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  obtain ⟨n, a, _, hn, hcoord⟩ := unit_translate U
  let V : TestOverX M := ⟨U.test, a • U.pt⟩
  have hu : IsUnit (V.pt.coord 1) := hcoord ▸ hn
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let Q := (pullbackToQuotient M).obj P.P
  let k := P.unitGraphIso V hu h₀ h₁
  let f : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj :=
    (Q.act a U).symm.trans (k.trans (C.Y.act a U))
  have hf (Z : TestOverX M) (hZ : RankOneFieldTest Z) (φ : U ⟶ Z) (s : P.P.V.unop.obj) :
      letI := Z.test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap φ (f (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s) := by
    let := Z.test.algebraMapB.toAlgebra
    let α := (P.P.ρAut a).asIso.unop
    let r := α.inv.hom.hom s
    have hr : ((P.P.ρ a).asHom.unop).hom.hom r = s :=
      congrArg (fun j : P.P.V.unop ⟶ P.P.V.unop ↦ j.hom.hom s) α.inv_hom_id
    have hact : Q.act a U (1 ⊗ₜ[𝓞 H] r) = 1 ⊗ₜ[𝓞 H] s :=
      congrArg (fun e ↦ (1 : U.test.carrier) ⊗ₜ[𝓞 H] e) hr
    have hfs : f (1 ⊗ₜ[𝓞 H] s) = C.Y.act a U (k (1 ⊗ₜ[𝓞 H] r)) :=
      (congrArg f hact.symm).trans (congrArg (fun x ↦ C.Y.act a U (k x))
        ((Q.act a U).symm_apply_apply (1 ⊗ₜ[𝓞 H] r)))
    let Z' : TestOverX M := ⟨Z.test, a • Z.pt⟩
    have hspec := P.unitGraph_spec V hu h₀ h₁ Z' (show RankOneFieldTest Z' from hZ)
      (scalarEndoMap M a φ) r
    exact (congrArg (C.Y.cover.pullbackMap φ) hfs).trans
      ((C.Y.act_natural a φ _).symm.trans
        ((congrArg (C.Y.act a Z) hspec).trans ((P.prescribed_equivariant Z hZ a 1 r).trans
          (congrArg (fun e ↦ P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] e)) hr))))
  refine ⟨f, hf, fun k hk ↦ ?_⟩
  have hgen (s : P.P.V.unop.obj) : k (1 ⊗ₜ[𝓞 H] s) = f (1 ⊗ₜ[𝓞 H] s) :=
    pullback_separates U C.Y.cover fun Z hZ φ ↦
      (hk Z hZ φ s).trans (hf Z hZ φ s).symm
  exact AlgEquiv.coe_toAlgHom_injective (tensor_map_ext (f := k.toAlgHom) (g := f.toAlgHom) hgen)

/-- Paper: Complete IV.1.5.1, p. 389. The testwise isomorphism. -/
def testIso := (P.existsUnique_testIso U).exists.choose

/-- Paper: Complete IV.1.5.1, p. 389. On a unit test the isomorphism comes from the graph section. -/
theorem testIso_on_unit (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    letI := (𝟙 U : U ⟶ U).hom.toRingHom.toAlgebra
    ∃ s : (P.J U).alg.obj →ₐ[U.test.carrier] U.test.carrier,
      (∀ e, s e = (P.graphSection U hu hρ hρ').toFun e) ∧
      (P.J U).points (𝟙 U) s = P.testIso U := by
  refine ⟨P.graphSection U hu hρ hρ', fun _ ↦ rfl, ?_⟩
  exact (P.existsUnique_testIso U).unique (P.unitGraph_spec U hu hρ hρ')
    (P.existsUnique_testIso U).exists.choose_spec

section

private theorem testIso_field {V : TestOverX M} (hV : RankOneFieldTest V)
    (φ : U ⟶ V) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap φ (P.testIso U (b ⊗ₜ[𝓞 H] s)) =
      P.prescribed V hV (φ.hom.toRingHom b ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  have h := (P.existsUnique_testIso U).exists.choose_spec V hV φ s
  have hU : b ⊗ₜ[𝓞 H] s = b • ((1 : U.test.carrier) ⊗ₜ[𝓞 H] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hV' : φ.hom.toRingHom b ⊗ₜ[𝓞 H] s =
      φ.hom.toRingHom b • ((1 : V.test.carrier) ⊗ₜ[𝓞 H] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hU, hV', map_smul (P.testIso U), map_smul (P.prescribed V hV),
    Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg₂ (· * ·) (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap φ) b) h

end

/-- Paper: Complete IV.1.5.1, p. 389. Functoriality under restriction. -/
theorem testIso_natural {V : TestOverX M} (φ : U ⟶ V) (b : U.test.carrier)
    (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap φ (P.testIso U (b ⊗ₜ[𝓞 H] s)) =
      P.testIso V (φ.hom.toRingHom b ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  apply pullback_separates V C.Y.cover
  intro Z hZ ψ
  let := Z.test.algebraMapB.toAlgebra
  exact (RingHom.congr_fun (C.Y.cover.pullbackMap_comp φ ψ)
    (P.testIso U (b ⊗ₜ[𝓞 H] s))).symm.trans
      ((P.testIso_field U hZ (φ ≫ ψ) b s).trans
        (P.testIso_field V hZ ψ (φ.hom.toRingHom b) s).symm)

/-- Paper: Complete IV.1.5.1, p. 389. Equivariance under the discrete
action, in the algebra direction of the descent data. -/
theorem testIso_equivariant (a : Fˣ) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := ((scalarEndo M a).obj U).test.algebraMapB.toAlgebra
    C.Y.act a U (P.testIso ((scalarEndo M a).obj U) (b ⊗ₜ[𝓞 H] s)) =
      P.testIso U (b ⊗ₜ[𝓞 H] ((P.P.ρ a).asHom.unop).hom.hom s) := by
  let := U.test.algebraMapB.toAlgebra
  let V : TestOverX M := ⟨U.test, a • U.pt⟩
  let := V.test.algebraMapB.toAlgebra
  apply pullback_separates U C.Y.cover
  intro Z hZ φ
  let Z' : TestOverX M := ⟨Z.test, a • Z.pt⟩
  have hZ' : RankOneFieldTest Z' := hZ
  let r := ((P.P.ρ a).asHom.unop).hom.hom s
  have hx := P.testIso_field V hZ' (scalarEndoMap M a φ) b s
  exact (C.Y.act_natural a φ _).symm.trans
    ((congrArg (C.Y.act a Z) hx).trans
      ((P.prescribed_equivariant Z hZ a (φ.hom.toRingHom b) s).trans
        (P.testIso_field U hZ φ b r).symm))

section

private theorem testIso_horizontal (b : HorizontalField H) (s : P.P.V.unop.obj) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    P.testIso (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s) = C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) := by
  let T := horizontalTestObj M
  let := T.test.algebraMapB.toAlgebra
  let a : T.test.carrier := b
  let e := P.testIso T
  let j : (HorizontalField H ⊗[H] C.P.V.unop.obj) →ₐ[HorizontalField H]
      ((restrictToHorizontal M).obj C.Y).alg.obj := C.e.hom.toAlgHom
  have hgen : e (1 ⊗ₜ[𝓞 H] s) = j (1 ⊗ₜ[H] P.ι s) := by
    apply pullback_separates T C.Y.cover
    intro Z hZ φ
    exact ((P.existsUnique_testIso T).exists.choose_spec Z hZ φ s).trans
      (P.prescribed_spec.horizontal hZ φ s)
  have hb : a ⊗ₜ[𝓞 H] s = a • ((1 : T.test.carrier) ⊗ₜ[𝓞 H] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hb' : b ⊗ₜ[H] P.ι s = b • ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact ((congrArg e hb).trans (map_smul e a _)).trans
    ((congrArg (a • ·) hgen).trans ((congrArg j hb').trans (map_smul j b _)).symm)

end

/-- Paper: Complete IV.1.5.1, p. 389. Descent produces a global
equivariant isomorphism realizing the testwise isomorphisms and the
original horizontal identification. -/
theorem global_iso :
    ∃ e : C.Y ≅ (pullbackToQuotient M).obj P.P,
      (∀ V, e.hom.toCoverHom.app V = (P.testIso V).toAlgHom) ∧
      ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s) =
          C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) := by
  let Q := (pullbackToQuotient M).obj P.P
  let G (V : TestOverX M) :
      letI := V.test.algebraMapB.toAlgebra
      (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] (C.Y.cover.alg V).obj :=
    P.testIso V
  let f : C.Y ⟶ Q :=
    { toCoverHom :=
        { app := fun V ↦ (G V).toAlgHom
          naturality := fun {V W} φ x ↦ by
            let := V.test.algebraMapB.toAlgebra
            let := W.test.algebraMapB.toAlgebra
            let p : (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) →+*
                (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) := Q.cover.pullbackMap φ
            show G W (p x) = C.Y.cover.pullbackMap φ (G V x)
            induction x using TensorProduct.inductionOn with
            | add x y hx hy => simp only [map_add, hx, hy]
            | tmul b s => exact (P.testIso_natural V φ b s).symm }
      comm := fun a V x ↦ by
        let W : TestOverX M := ⟨V.test, a • V.pt⟩
        let := V.test.algebraMapB.toAlgebra
        let := W.test.algebraMapB.toAlgebra
        let q : (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier]
            (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) := Q.act a V
        show C.Y.act a V (G W x) = G V (q x)
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b s => exact P.testIso_equivariant V a b s }
  let k : Q ⟶ C.Y :=
    { toCoverHom :=
        { app := fun V ↦ (P.testIso V).symm.toAlgHom
          naturality := fun {V W} φ x ↦ by
            apply (P.testIso W).injective
            exact ((P.testIso W).apply_symm_apply _).trans
              ((congrArg (C.Y.cover.pullbackMap φ) ((P.testIso V).apply_symm_apply x)).symm.trans
                (f.toCoverHom.naturality φ ((P.testIso V).symm x)).symm) }
      comm := fun a V x ↦ by
        apply (P.testIso V).injective
        exact (f.comm a V _).symm.trans
          ((congrArg (C.Y.act a V) ((P.testIso ⟨V.test, a • V.pt⟩).apply_symm_apply x)).trans
            ((P.testIso V).apply_symm_apply _).symm) }
  have hfk : f ≫ k = 𝟙 C.Y := EquivariantFiniteEtaleCover.Hom.ext
    (FiniteEtaleCover.Hom.ext (funext fun V ↦ AlgHom.ext (P.testIso V).apply_symm_apply))
  have hkf : k ≫ f = 𝟙 Q := EquivariantFiniteEtaleCover.Hom.ext
    (FiniteEtaleCover.Hom.ext (funext fun V ↦ AlgHom.ext (P.testIso V).symm_apply_apply))
  exact ⟨⟨f, k, hfk, hkf⟩, fun _ ↦ rfl, P.testIso_horizontal⟩

end HorizontalComparison.Normalization

/-- Paper: Complete IV.1.5.1, p. 389. Start with an arbitrary
equivariant cover, recover the horizontal coefficients and normalize. -/
theorem gluing_essentiallySurjective (M : IntegralModel c) :
    (pullbackToQuotient M).EssSurj := by
  let _ := horizontalPullback_isEquivalence c
  refine ⟨fun Y ↦ ?_⟩
  let T := (restrictToHorizontal M).obj Y
  let C : HorizontalComparison M :=
    ⟨Y, (horizontalPullback c).objPreimage T, ((horizontalPullback c).objObjPreimageIso T).symm⟩
  obtain ⟨P⟩ := C.normalization_nonempty
  obtain ⟨e, _⟩ := P.global_iso
  exact ⟨P.P, ⟨e.symm⟩⟩

section AffineHom

-- The affine passage follows the private internal Hom construction in FamilyTest.

open AlgebraicGeometry CategoryTheory.Limits

variable {R A B S T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R S] [Algebra R T]

@[reducible] private def overSpec (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Over (Spec (CommRingCat.of R)) := Over.mk (Spec.algebraMap R A)

private def specEquiv : (A →ₐ[R] B) ≃ (overSpec R B ⟶ overSpec R A) :=
  Spec.homEquivAlgHom.symm.trans
    { toFun := fun f ↦ Over.homMk f.val f.property
      invFun := fun f ↦ ⟨f.left, f.w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem specEquiv_left (f : A →ₐ[R] B) :
    (specEquiv f).left = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

private theorem specEquiv_comp (f : A →ₐ[R] B) (g : B →ₐ[R] S) :
    specEquiv (g.comp f) = specEquiv g ≫ specEquiv f := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left, specEquiv_left, specEquiv_left]
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

private def specTensor (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    overSpec R (S ⊗[R] A) ≅ overSpec R S ⨯ overSpec R A :=
  Over.isoMk ((pullbackSpecIso R S A).symm ≪≫
    (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).symm) (by
      let p : overSpec R S ⨯ overSpec R A ⟶ overSpec R S := prod.fst
      rw [← p.w]
      erw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, ← Category.assoc
        (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv, Over.prodLeftIsoPullback_inv_fst,
        ← Category.assoc, pullbackSpecIso_inv_fst]
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))).symm)

private theorem specTensor_fst :
    (specTensor R S A).hom ≫ prod.fst = specEquiv Algebra.TensorProduct.includeLeft := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left]
  change ((pullbackSpecIso R S A).inv ≫ (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv) ≫ _ = _
  erw [Category.assoc, Over.prodLeftIsoPullback_inv_fst, pullbackSpecIso_inv_fst]
  rfl

private theorem specTensor_snd :
    (specTensor R S A).hom ≫ prod.snd = specEquiv Algebra.TensorProduct.includeRight := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left]
  change ((pullbackSpecIso R S A).inv ≫ (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv) ≫ _ = _
  erw [Category.assoc, Over.prodLeftIsoPullback_inv_snd, pullbackSpecIso_inv_snd]
  rfl

private def specProd (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    overSpec R (S ⊗[R] A) ≅ overSpec R A ⨯ overSpec R S :=
  specTensor R S A ≪≫ prod.braiding _ _

private theorem specProd_map (φ : S →ₐ[R] T) :
    specEquiv (Algebra.TensorProduct.map φ (AlgHom.id R A)) ≫ (specProd R S A).hom =
      (specProd R T A).hom ≫ prod.map (𝟙 _) (specEquiv φ) := by
  apply prod.hom_ext
  · simp only [specProd, Iso.trans_hom, Category.assoc, prod.braiding, prod.lift_fst, prod.map_fst,
      Category.comp_id, specTensor_snd, ← specEquiv_comp]
    congr 1
    ext
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  · simp only [specProd, Iso.trans_hom, Category.assoc, prod.braiding, prod.lift_snd, prod.map_snd,
      prod.lift_snd_assoc, specTensor_fst, ← specEquiv_comp]
    rw [← Category.assoc, specTensor_fst, ← specEquiv_comp]
    congr 1

private theorem affine_overSpec (W : Over (Spec (CommRingCat.of R)))
    [IsFinite W.hom] [Etale W.hom] :
    ∃ (I : Type u) (_ : CommRing I) (_ : Algebra R I),
      Module.Finite R I ∧ Algebra.Etale R I ∧ Nonempty (overSpec R I ≅ W) := by
  have := isAffine_of_isAffineHom W.hom
  obtain ⟨f, hf⟩ := Spec.map_surjective (W.left.isoSpec.inv ≫ W.hom)
  let : Algebra R Γ(W.left, ⊤) := f.hom.toAlgebra
  refine ⟨Γ(W.left, ⊤), inferInstance, inferInstance, ?_, ?_, ⟨Over.isoMk W.left.isoSpec.symm hf.symm⟩⟩
  · apply RingHom.finite_algebraMap.mp
    change f.hom.Finite
    rw [← IsFinite.SpecMap_iff, hf]
    infer_instance
  · apply RingHom.etale_algebraMap.mp
    change f.hom.Etale
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hf]
    infer_instance

private theorem overSpec_finite [Module.Finite R A] : IsFinite (overSpec R A).hom :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)

private theorem overSpec_etale [Algebra.Etale R A] : Etale (overSpec R A).hom :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R A))).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

private theorem affine_maps_representable [Module.Finite R A] [Module.Finite R B]
    [Algebra.Etale R A] [Algebra.Etale R B] :
    ∃ (I : CommAlgCat.FiniteEtale.{u} R)
      (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
        (I.obj →ₐ[R] S) ≃ (S ⊗[R] A →ₐ[S] S ⊗[R] B)),
      ∀ {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
        (φ : S →ₐ[R] T) (x : I.obj →ₐ[R] S) (a : A),
        Algebra.TensorProduct.map φ (AlgHom.id R B) (e S x (1 ⊗ₜ[R] a)) =
          e T (φ.comp x) (1 ⊗ₜ[R] a) := by
  have := overSpec_finite (R := R) (A := A)
  have := overSpec_finite (R := R) (A := B)
  have := overSpec_etale (R := R) (A := A)
  have := overSpec_etale (R := R) (A := B)
  obtain ⟨W, _, _, ⟨w⟩⟩ := Stacks.FundamentalGroup.exists_finiteEtale_internalHom _
    (overSpec R B) (overSpec R A)
  obtain ⟨I, _, _, _, _, ⟨i⟩⟩ := affine_overSpec W
  let e (S : Type u) [CommRing S] [Algebra R S] :
      (I →ₐ[R] S) ≃ (A →ₐ[R] S ⊗[R] B) :=
    specEquiv.trans (((Iso.refl _).homCongr i).trans
      ((w.app (op (overSpec R S))).toEquiv.trans
        (((specProd R S B).symm.homCongr (Iso.refl _)).trans specEquiv.symm)))
  refine ⟨CommAlgCat.FiniteEtale.of R I, fun S _ _ ↦ (e S).trans (AlgHom.liftEquiv ..), ?_⟩
  intro S T _ _ _ _ φ x a
  have he {U : Type u} [CommRing U] [Algebra R U] (y : I →ₐ[R] U) :
      specEquiv (e U y) = (specProd R U B).hom ≫
        w.hom.app (op (overSpec R U)) (specEquiv y ≫ i.hom) := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
    rfl
  have h : (Algebra.TensorProduct.map φ (AlgHom.id R B)).comp (e S x) =
      e T (φ.comp x) := by
    have hn := types_congr_hom (w.hom.naturality (specEquiv φ).op)
      (show overSpec R S ⟶ W from specEquiv x ≫ i.hom)
    change w.hom.app (op (overSpec R T)) (specEquiv φ ≫ specEquiv x ≫ i.hom) =
      prod.map (𝟙 _) (specEquiv φ) ≫ w.hom.app (op (overSpec R S)) (specEquiv x ≫ i.hom) at hn
    apply specEquiv.injective
    rw [specEquiv_comp, he, he, specEquiv_comp, Category.assoc, hn,
      ← Category.assoc, specProd_map, Category.assoc]
  simpa only [Equiv.trans_apply, AlgHom.liftEquiv_tmul, one_smul] using
    (show Algebra.TensorProduct.map φ (AlgHom.id R B) (e S x a) = e T (φ.comp x) a from
      AlgHom.congr_fun h a)

end AffineHom

section Maps

variable {Y Z : EquivariantFiniteEtaleCover M}

/-- Paper: Complete IV.1.5.1, p. 390. The scheme of maps from Y to Z
is finite étale. Algebra maps go from Z to Y and need not be invertible. -/
theorem finiteEtale_maps_representable (Y Z : EquivariantFiniteEtaleCover M) (U : TestOverX M) :
    ∃ (E : CommAlgCat.FiniteEtale.{u} U.test.carrier)
      (e : ∀ (S : Type u) [CommRing S] [Algebra U.test.carrier S],
        (E.obj →ₐ[U.test.carrier] S) ≃
          ((S ⊗[U.test.carrier] (Z.cover.alg U).obj) →ₐ[S]
            (S ⊗[U.test.carrier] (Y.cover.alg U).obj))),
      ∀ {S T : Type u} [CommRing S] [CommRing T] [Algebra U.test.carrier S]
        [Algebra U.test.carrier T] (φ : S →ₐ[U.test.carrier] T)
        (x : E.obj →ₐ[U.test.carrier] S) (r : (Z.cover.alg U).obj),
        Algebra.TensorProduct.map φ (AlgHom.id _ (Y.cover.alg U).obj)
            (e S x (1 ⊗ₜ[U.test.carrier] r)) =
          e T (φ.comp x) (1 ⊗ₜ[U.test.carrier] r) :=
  affine_maps_representable (A := (Z.cover.alg U).obj) (B := (Y.cover.alg U).obj)

variable (f g' : Y ⟶ Z)

section

open HorizontalComparison.Normalization

private theorem cover_app_ext {U V : TestOverX M} (φ : U ⟶ V)
    (h : ∀ r : (Z.cover.alg U).obj,
      f.toCoverHom.app V (Z.cover.pullbackMap φ r) = g'.toCoverHom.app V (Z.cover.pullbackMap φ r)) :
    f.toCoverHom.app V = g'.toCoverHom.app V := by
  let := φ.hom.toRingHom.toAlgebra
  let k := baseChangeHom M φ (Z.cover.pullbackMap φ) (Z.cover.pullbackMap_algebraMap φ)
  have he : (f.toCoverHom.app V).comp k = (g'.toCoverHom.app V).comp k := by
    apply tensor_map_ext
    intro r
    have hk : k (1 ⊗ₜ[U.test.carrier] r) = Z.cover.pullbackMap φ r :=
      (pullback_baseChange_tmul Z.cover φ 1 r).trans (by rw [map_one, one_mul])
    exact (congrArg (f.toCoverHom.app V) hk).trans
      ((h r).trans (congrArg (g'.toCoverHom.app V) hk).symm)
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := (Z.cover.isBaseChange φ).2 x
  exact DFunLike.congr_fun he r

private theorem family_points_agree (A : AdmissibleFamily M ρ)
    (E : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A)) (s t : E.obj →ₐ[FamilyTestRing A] FamilyTestRing A)
    (h : ∀ r, (familyTestToHorizontal A).toRingHom (s r) =
      (familyTestToHorizontal A).toRingHom (t r)) :
    ∀ᶠ j in cofinite, ∀ r,
      (familyTestProj A j).toRingHom (s r) = (familyTestProj A j).toRingHom (t r) := by
  let : Algebra (FamilyTestRing A) (FamilyTestRing (A.tail 0)) := (tailRingHom A 0).toAlgebra
  let q := Algebra.ofId (FamilyTestRing A) (FamilyTestRing (A.tail 0))
  have hq (x : FamilyTestRing A) : (familyTestToHorizontal (A.tail 0)).toRingHom (q x) =
      (familyTestToHorizontal A).toRingHom x :=
    RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + 0) _).2 x
  obtain ⟨N, _, _, hN⟩ := tail_section_unique A E.obj 0 0 (q.comp s) (q.comp t)
    (fun i ↦ (hq _).trans ((h i).trans (hq _).symm))
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.mpr ⟨N, fun k hk r ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hi := hN j r
  rw [cast_eq] at hi
  have hproj (x : FamilyTestRing A) :
      (familyTestProj (A.tail 0) (j + N)).toRingHom (q x) =
      (familyTestProj A (j + N)).toRingHom x :=
    (subfamilyRingHom_spec A (fun i ↦ i + 0) _).1 x (j + N)
  exact (hproj _).symm.trans (hi.trans (hproj _))

end

/-- Paper: Complete IV.1.5.1, p. 390. Apply tail uniqueness on the
scheme of maps along successive p-multiples wherever ℓ(h) is a unit. -/
theorem maps_on_multiples (h : (restrictToHorizontal M).map f = (restrictToHorizontal M).map g')
    (v : ChartPlace H) (W : InvertibleLogTest M v.w) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    let A := pIterationFamily M v.w v.p v.prime v.above W ρ hρ hρ'
    ∀ᶠ j in cofinite, f.toCoverHom.app (A.member j) = g'.toCoverHom.app (A.member j) := by
  let A := pIterationFamily M v.w v.p v.prime v.above W ρ hρ hρ'
  let U := familyTestObj A
  obtain ⟨E, rep, nat⟩ := finiteEtale_maps_representable Y Z U
  let point (k : Y ⟶ Z) := (rep U.test.carrier).symm
    ((Algebra.TensorProduct.lid U.test.carrier (Y.cover.alg U).obj).symm.toAlgHom.comp
      ((k.toCoverHom.app U).comp (Algebra.TensorProduct.lid U.test.carrier (Z.cover.alg U).obj).toAlgHom))
  have heval (k : Y ⟶ Z) {V : TestOverX M} (φ : U ⟶ V) (r : (Z.cover.alg U).obj) :
      letI := φ.hom.toRingHom.toAlgebra
      baseChangeHom M φ (Y.cover.pullbackMap φ) (Y.cover.pullbackMap_algebraMap φ)
          (rep V.test.carrier ((Algebra.ofId U.test.carrier V.test.carrier).comp (point k)) (1 ⊗ₜ[U.test.carrier] r)) =
        k.toCoverHom.app V (Z.cover.pullbackMap φ r) := by
    let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    have hrep : rep V.test.carrier ((Algebra.ofId U.test.carrier V.test.carrier).comp (point k))
        (1 ⊗ₜ[U.test.carrier] r) = 1 ⊗ₜ[U.test.carrier] k.toCoverHom.app U r := by
      rw [← nat]
      simp only [point, Equiv.apply_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.lid_tmul, one_smul, Algebra.TensorProduct.lid_symm_apply,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    refine (congrArg (baseChangeHom M φ (Y.cover.pullbackMap φ)
      (Y.cover.pullbackMap_algebraMap φ)) hrep).trans ?_
    rw [HorizontalComparison.Normalization.pullback_baseChange_tmul Y.cover φ, map_one, one_mul]
    exact (k.toCoverHom.naturality φ r).symm
  let π := familyTestToHorizontalHom A
  let : Algebra U.test.carrier (horizontalTestObj M).test.carrier := π.hom.toRingHom.toAlgebra
  let π' := Algebra.ofId U.test.carrier (horizontalTestObj M).test.carrier
  have hp : π'.comp (point f) = π'.comp (point g') := by
    apply (rep (horizontalTestObj M).test.carrier).injective
    apply tensor_map_ext
    intro r
    have hH : f.toCoverHom.app (horizontalTestObj M) = g'.toCoverHom.app (horizontalTestObj M) :=
      congrArg (fun k ↦ k.toAlgHom) h
    exact (Y.cover.isBaseChange π).1 ((heval f π r).trans
      ((DFunLike.congr_fun hH _).trans (heval g' π r).symm))
  filter_upwards [family_points_agree A E (point f) (point g') (DFunLike.congr_fun hp)] with j hj
  let φ := familyTestProjHom A j
  let : Algebra U.test.carrier (A.member j).test.carrier := φ.hom.toRingHom.toAlgebra
  let q := Algebra.ofId U.test.carrier (A.member j).test.carrier
  have hq : q.comp (point f) = q.comp (point g') := AlgHom.ext hj
  apply cover_app_ext f g' φ
  intro r
  rw [← heval f φ r, ← heval g' φ r, hq]

/-- Paper: Complete IV.1.5.1, p. 390. Pull back by equivariance. -/
theorem maps_on_log (h : (restrictToHorizontal M).map f = (restrictToHorizontal M).map g')
    (v : ChartPlace H) (W : InvertibleLogTest M v.w) :
    f.toCoverHom.app W.toTestOverX = g'.toCoverHom.app W.toTestOverX := by
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨j, hj⟩ := (maps_on_multiples f g' h v W h₀ h₁).exists
  let a := pUnit F v.p v.prime ^ j
  refine AlgHom.ext fun e ↦ ?_
  obtain ⟨r, rfl⟩ := (Z.act a W.toTestOverX).surjective e
  exact (f.comm a W.toTestOverX r).symm.trans
    ((congrArg (Y.act a W.toTestOverX) (DFunLike.congr_fun hj r)).trans
      (g'.comm a W.toTestOverX r))

section ChartDensity

/- At a mixed logarithm zero, all division coordinates are algebraic over K.
Their values generate a closed subfield containing the evaluations of every
Laurent series. The nonzero norms in this field are rational powers of the
uniformizer norm. Normalizing at t makes them rational powers of ρ. Together
with the unique special point, this gives a countable image for each evaluation
on the complement of the desired locus. -/

open LocalChart

-- A connected, nontrivial compact Hausdorff spectrum has no nonempty open
-- subset with countably many values for each evaluation.
private theorem dense_of_countable_bad_values {R : Type u} [CommRing R]
    {S : UniformTateTest R} {t : S.carrier} [ConnectedSpace (RankOneSpectrum S t ρ)]
    [CompactSpace (RankOneSpectrum S t ρ)] [Nontrivial (RankOneSpectrum S t ρ)]
    {D : Set (RankOneSpectrum S t ρ)}
    (h : ∀ a : S.carrier, ((fun z : RankOneSpectrum S t ρ ↦ z.seminorm a) '' Dᶜ).Countable) :
    Dense D := by
  let X := RankOneSpectrum S t ρ
  have : T2Space X := RankOneSpectrum.t2Space_rankOneSpectrum
  intro z
  by_contra hz
  obtain ⟨w, hw⟩ := exists_ne z
  let U : Set X := (closure D)ᶜ ∩ {w}ᶜ
  have hu : IsOpen U := isClosed_closure.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have htd : TotallyDisconnectedSpace U := by
    refine ⟨fun s _ hs x hx y hy ↦ Subtype.ext (RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦ ?_))⟩
    let e (x : U) := x.val.seminorm a
    have hc₀ : Continuous (fun z : RankOneSpectrum S t ρ ↦ z.seminorm a) :=
      (continuous_apply a).comp continuous_induced_dom
    have hc : Continuous e := hc₀.comp continuous_subtypeVal
    have he : e '' s ⊆ (fun z : X ↦ z.seminorm a) '' Dᶜ := by
      rintro _ ⟨q, _, rfl⟩
      exact ⟨q.val, fun hq ↦ q.property.1 (subset_closure hq), rfl⟩
    exact (h a).isTotallyDisconnected _ he (hs.image e hc.continuousOn)
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have : LocallyCompactSpace U := hu.locallyCompactSpace
  let q : U := ⟨z, hz, hw.symm⟩
  obtain ⟨K, hK, hq, _⟩ := exists_compact_subset isOpen_univ (Set.mem_univ q)
  obtain ⟨V, hV, hqV, hVK⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hq
  have hc : IsCompact V := hK.of_isClosed_subset hV.1 (hVK.trans interior_subset)
  have hv : IsClopen (Subtype.val '' V : Set X) :=
    ⟨(hc.image continuous_subtypeVal).isClosed, hu.isOpenMap_subtypeVal V hV.2⟩
  rcases isClopen_iff.mp hv with h₀ | h₁
  · exact (Set.ne_empty_iff_nonempty.mpr (Set.image_nonempty.mpr ⟨q, hqV⟩)) h₀
  · obtain ⟨a, _, ha⟩ := h₁.ge (Set.mem_univ w)
    exact a.property.2 ha

section

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier}

-- On the summand cut out by e, the projection identifies the point with its base point.
private theorem clopen_sheet {E : Type u} [CommRing E] [Algebra S.carrier E]
    {V : Set (RankOneSpectrum S ϖ ρ)} (hV : IsClopen V)
    (π : E →ₐ[S.carrier] S.carrier) (e : E) (he : IsIdempotentElem e) (hπ : π e = 1)
    (hm : ∀ a : E, e * a = e * algebraMap S.carrier E (π a)) :
    let point (x : RankOneSpectrum S ϖ ρ) :=
      letI := x.residueMap.toAlgebra
      (Algebra.ofId S.carrier x.CompletedResidueField).comp π
    IsClopen ((fun x ↦ RankOneSpectrum.liftPoint x (point x)) '' V) := by
  intro point
  let X := RankOneSpectrum S ϖ ρ
  let Y := RankOneSpectrumOver S ϖ ρ E
  let base (y : Y) : X := y.basePoint
  have hc : Continuous base := continuous_induced_rng.mpr (continuous_pi fun a ↦
    (continuous_apply (algebraMap S.carrier E a)).comp continuous_induced_dom)
  have hp (x : X) (a : E) : (x.liftPoint (point x)).seminorm a = x.seminorm (π a) :=
    (x.liftPoint_seminorm (point x) a).trans (x.norm_residueMap (π a))
  have hbase (x : X) : base (x.liftPoint (point x)) = x :=
    RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦
      (hp x (algebraMap S.carrier E a)).trans (congrArg x.seminorm (π.commutes a)))
  have hsheet : (fun x ↦ RankOneSpectrum.liftPoint x (point x)) '' V =
      base ⁻¹' V ∩ {y : Y | y.seminorm e = 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage, hbase] using hx,
        (hp x e).trans ((congrArg x.seminorm hπ).trans (map_one x.seminorm))⟩
    · rintro ⟨hy, hy' : y.seminorm e = 1⟩
      refine ⟨base y, hy, RankOneSpectrumOver.ext (DFunLike.ext _ _ fun a ↦ (hp _ _).trans ?_)⟩
      have h := congrArg y.seminorm (hm a)
      rw [map_mul, map_mul, hy', one_mul, one_mul] at h
      exact h.symm
  rw [hsheet]
  refine (hV.preimage hc).inter ?_
  have h : Continuous fun y : Y ↦ y.seminorm e := (continuous_apply e).comp continuous_induced_dom
  refine ⟨isClosed_eq h continuous_const, ?_⟩
  have hcompl : {y : Y | y.seminorm e = 1} = {y : Y | y.seminorm e = 0}ᶜ := by
    ext y
    exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
      fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (he.map y.seminorm)).resolve_left h₀⟩
  rw [hcompl]
  exact (isClosed_eq h continuous_const).isOpen_compl

-- Apply the graph criterion to the two projections of the split cover. A
-- nontrivial clopen would give a nontrivial idempotent in the domain.
private theorem spectrum_domain_connected [IsDomain S.carrier] (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : ConnectedSpace (RankOneSpectrum S ϖ ρ) := by
  classical
  let A := S.carrier
  let E := A × A
  have : Algebra.Etale A E := Algebra.Etale.of_equiv (A := Fin 2 → A)
    (AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun _ ↦ A) fun _ ↦ rfl)
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun V hV ↦ ?_⟩
  · by_contra! h
    have hz := (normalizedSpectralNorm_spec S ϖ hu.isUnit hu.isTopologicallyNilpotent
      ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  let π₀ : E →ₐ[A] A := AlgHom.fst A A A
  let π₁ : E →ₐ[A] A := AlgHom.snd A A A
  let e₀ : E := (1, 0)
  let e₁ : E := (0, 1)
  have he₀ : IsIdempotentElem e₀ := Prod.ext (one_mul _) (zero_mul _)
  have he₁ : IsIdempotentElem e₁ := Prod.ext (zero_mul _) (one_mul _)
  let X := RankOneSpectrum S ϖ ρ
  let point (x : X) (π : E →ₐ[A] A) :
      letI := x.residueMap.toAlgebra
      E →ₐ[A] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId A x.CompletedResidueField).comp π
  have hm₀ (a : E) : e₀ * a = e₀ * algebraMap A E (π₀ a) :=
    Prod.ext rfl ((zero_mul a.2).trans (zero_mul a.1).symm)
  have hm₁ (a : E) : e₁ * a = e₁ * algebraMap A E (π₁ a) :=
    Prod.ext ((zero_mul a.1).trans (zero_mul a.2).symm) rfl
  let σ (x : X) := point x (if x ∈ V then π₀ else π₁)
  let sheet (π : E →ₐ[A] A) (x : X) := x.liftPoint (point x π)
  have hg : IsClopen (RankOneSpectrum.sectionGraph σ) := by
    have he : RankOneSpectrum.sectionGraph σ = Set.range (V.piecewise (sheet π₀) (sheet π₁)) := by
      refine congrArg Set.range (funext fun x ↦ ?_)
      by_cases hx : x ∈ V <;> simp only [σ, Set.piecewise, hx, ↓reduceIte, sheet]
    rw [he, Set.range_piecewise]
    exact (clopen_sheet hV π₀ e₀ he₀ rfl hm₀).union (clopen_sheet hV.compl π₁ e₁ he₁ rfl hm₁)
  obtain ⟨s, hsec, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph hu hρ hρ' σ hg
  rcases IsIdempotentElem.eq_zero_or_one (he₀.map s) with h0 | h1
  · left
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h := hsec x e₀
    rw [h0, map_zero] at h
    have h' : σ x e₀ = 1 := by
      simp only [σ, ite_eq_left hx, point, AlgHom.comp_apply, show π₀ e₀ = 1 from rfl, map_one]
    exact zero_ne_one (h.trans h')
  · right
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_contra hx
    have h := hsec x e₀
    rw [h1, map_one] at h
    have h' : σ x e₀ = 0 := by
      simp only [σ, ite_eq_right hx, point, AlgHom.comp_apply, show π₁ e₀ = 0 from rfl, map_zero]
    exact one_ne_zero (h.trans h')

end

variable {v : ChartPlace H} {T : TowerParameter v M} {B : Band}
variable {D : CoeffField v} {A : LaurentChart D B} {L : LaurentChart (baseField v) B}

-- Clear fractional and negative exponents using the compatible roots of t.
private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem clearIndex (j : exponents v.p) :
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

-- A closed subfield containing the coefficients and the division coordinates
-- contains every value of the completed tower, by polynomial approximation.
private theorem tower_mem_closed {E : Type u} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] (K : Subfield E) (hK : IsClosed (K : Set E))
    (W : IntegralLocalTest M v.w) (q : W.test.carrier →+* E) (hq : Continuous q)
    (hc : ∀ b, q (W.toV b) ∈ K) (hd : ∀ i, q (W.pt.coord i) ∈ K)
    (T : TowerParameter v M) (d : ℕ) : q (T.root W d) ∈ K := by
  let f := divisionStep v M
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  let ψ := q.comp φ
  suffices ∀ a, ψ a ∈ K from this _
  intro a
  apply hK.closure_eq.le
  rw [mem_closure_iff_nhds_zero]
  intro U hU
  have hpre : (fun b ↦ -q b) ⁻¹' U ∈ 𝓝 (0 : W.test.carrier) :=
    hq.neg.continuousAt.preimage_mem_nhds (by rwa [Pi.neg_apply, map_zero, neg_zero])
  obtain ⟨n, hn⟩ := hφ.continuous _ hpre
  obtain ⟨i, P, hp⟩ := chart_stage_approx v.π f a n
  obtain ⟨m, hm⟩ := chart_stage_radical v M i
  let e := towerStage v.π f i
  let p := PowerSeries.trunc (m * n) P
  refine ⟨ψ (e p), ?_, ?_⟩
  · have hC (b) : ψ (e (PowerSeries.C b)) ∈ K := by
      have he : e (PowerSeries.C b) = towerStage v.π f 0 (PowerSeries.C b) := by
        dsimp only [e]
        clear hp hm e
        induction i with
        | zero => rfl
        | succ i ih =>
          have h := towerStage_succ v.π f i (PowerSeries.C b)
          rw [PowerSeries.subst_C] at h
          exact h.trans ih
      rw [he, RingHom.comp_apply, hφ.constants]
      exact hc b
    have hX : ψ (e PowerSeries.X) ∈ K := by
      rw [RingHom.comp_apply, hφ.coord]
      exact hd _
    rw [← RingHom.comp_apply ψ e, PowerSeries.ringHom_coe_eq_eval₂, Polynomial.eval₂_eq_sum_range]
    exact K.sum_mem fun j _ ↦ K.mul_mem (hC _) (K.pow_mem hX _)
  · have ha : a - e p ∈ towerIdeal v.π f ^ n := by
      have h : e P - e p ∈ towerIdeal v.π f ^ n := by
        rw [← map_sub, P.eq_X_pow_mul_shift_add_trunc (m * n), add_sub_cancel_right,
          map_mul, map_pow, pow_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)
      exact (sub_add_sub_cancel a (e P) (e p)) ▸ (towerIdeal v.π f ^ n).add_mem hp h
    have hh : -q (φ (a - e p)) ∈ U := hn _ ha
    rw [map_sub, map_sub, neg_sub] at hh
    exact hh

private theorem monomial_value {E : Type u} [Field E] (x : ChartPoint T L)
    (q : L.test.carrier →+* E) (j : v.w.adicCompletion H →+* E)
    (hc : ∀ b, q (x.toV b) = j b) (i : exponents v.p) (b : v.w.adicCompletion H)
    (y : L.test.carrier) (hy : ∀ k, L.coeff y k = if k = i then b else 0) :
    ∃ d k l : ℕ, q y * q (T.root x.testOverV d) ^ k = j b * q (T.root x.testOverV d) ^ l := by
  obtain ⟨d, k, l, he⟩ := clearIndex i
  let t : L.test.carrier := T.root x.testOverV d
  have ht (a) : L.coeff t a = if a = rootIndex v.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d a
  have hconst (c : v.w.adicCompletionIntegers H) (a) :
      L.coeff (x.toV c) a = if a = 0 then c.val else 0 := by
    have ha : a.val = 0 ↔ a = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [ha] using! x.constants c a
  refine ⟨d, k, l, ?_⟩
  rcases le_or_gt (Valued.v b) 1 with hb | hb
  · let c : v.w.adicCompletionIntegers H := ⟨b, hb⟩
    have h : y * t ^ k = x.toV c * t ^ l := L.ext fun a ↦ by
      rw [monomial_mul hy (monomial_pow ht k), monomial_mul (hconst c) (monomial_pow ht l),
        he, zero_add, one_pow, one_pow]
    have hh := congrArg q h
    rw [map_mul, map_mul, map_pow, map_pow, hc] at hh
    exact hh
  · have hb₀ := Valued.v.ne_zero_iff.mp (zero_lt_one.trans hb).ne'
    let c : v.w.adicCompletionIntegers H :=
      ⟨b⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 H) H v.w).mpr
        (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hb.le)⟩
    have h : x.toV c * (y * t ^ k) = t ^ l := L.ext fun a ↦ by
      rw [monomial_mul (hconst c) (monomial_mul hy (monomial_pow ht k)), monomial_pow ht l,
        he, zero_add, one_pow, one_pow]
      split
      · exact (congrArg (b⁻¹ * ·) (mul_one b)).trans (inv_mul_cancel₀ hb₀)
      · rfl
    have hh := congrArg q h
    rw [map_mul, map_mul, map_pow, map_pow, hc, show c.val = b⁻¹ from rfl, map_inv₀] at hh
    exact (mul_inv_cancel_left₀ ((map_ne_zero_iff j j.injective).mpr hb₀) _).symm.trans
      (congrArg (j b * ·) hh)

private theorem chart_mem_closed {E : Type u} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] (K : Subfield E) (hK : IsClosed (K : Set E))
    (x : ChartPoint T L) (q : L.test.carrier →+* E) (hq : Continuous q)
    (j : v.w.adicCompletion H →+* E) (hj : ∀ b, j b ∈ K)
    (hc : ∀ b, q (x.toV b) = j b) (hd : ∀ i, q (x.pt.coord i) ∈ K)
    (a : L.test.carrier) : q a ∈ K := by
  classical
  refine closure_minimal ?_ (hK.preimage hq) (L.dense a)
  intro y hy
  have hfin : (Function.support (L.coeff y)).Finite := hy
  have hcoeff (i) (N hN) (h : B = .integral N hN) : Valued.v (L.coeff y i) ≤ 1 := by
    subst B
    exact (L.expands y).1 i
  choose z hz using fun i ↦ exists_monomial L i (L.coeff y i) (hcoeff i)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := L.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  rw [Set.mem_preimage, he, map_sum]
  refine K.sum_mem fun i _ ↦ ?_
  obtain ⟨d, k, l, h⟩ := monomial_value x q j hc i (L.coeff y i) (z i) (hz i)
  have ht := tower_mem_closed K hK x.testOverV q hq
    (fun b ↦ (hc b).symm ▸ hj b) hd T d
  have hu : IsUnit (T.root x.testOverV d) := by
    clear h ht
    induction d with
    | zero => exact (T.punctured x.testOverV).isUnit
    | succ d ih =>
      rw [← T.root_pow x.testOverV d] at ih
      exact (isUnit_pow_iff v.prime.ne_zero).mp ih
  have heq := (eq_div_iff (pow_ne_zero k (hu.map q).ne_zero)).mpr h
  exact heq.symm ▸ K.div_mem (K.mul_mem (hj (L.coeff y i)) (K.pow_mem ht l)) (K.pow_mem ht k)

private theorem coeff_norm_power {E : Type u} [NormedField E]
    (j : v.w.adicCompletion H →+* E) (hj : ∀ b : v.w.adicCompletionIntegers H, ‖j b‖ ≤ 1)
    (b : v.w.adicCompletion H) (hb : b ≠ 0) :
    ∃ n : ℤ, ‖j b‖ = ‖j v.π‖ ^ n := by
  let n := -WithZero.log (Valued.v b)
  let a := (v.π : v.w.adicCompletion H) ^ n
  have ha : Valued.v a = Valued.v b := by
    dsimp only [a]
    rw [map_zpow₀, v.uniformizer, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      show -n = WithZero.log (Valued.v b) from neg_neg _,
      WithZero.exp_log (Valued.v.ne_zero_iff.mpr hb)]
  have ha₀ : a ≠ 0 := Valued.v.ne_zero_iff.mp (ha.symm ▸ Valued.v.ne_zero_iff.mpr hb)
  have hv : Valued.v (b / a) = 1 := by
    rw [Valuation.map_div, ha, div_self (Valued.v.ne_zero_iff.mpr hb)]
  have hm : Valued.v (a / b) = 1 := by
    rw [Valuation.map_div, ha, div_self (Valued.v.ne_zero_iff.mpr hb)]
  have h₁ : ‖j (b / a)‖ ≤ 1 := hj ⟨_, hv.le⟩
  have h₂ : ‖j (a / b)‖ ≤ 1 := hj ⟨_, hm.le⟩
  rw [map_div₀, norm_div,
    div_le_one₀ (norm_pos_iff.mpr ((map_ne_zero_iff j j.injective).mpr ha₀))] at h₁
  rw [map_div₀, norm_div,
    div_le_one₀ (norm_pos_iff.mpr ((map_ne_zero_iff j j.injective).mpr hb))] at h₂
  exact ⟨n, (h₁.antisymm h₂).trans (by dsimp only [a]; rw [map_zpow₀, norm_zpow])⟩

-- Approximation in an ultrametric field preserves the norm once the error
-- is smaller than the norm of the element being approximated.
private theorem log_norm_rational {E : Type u} [NormedField E] [IsUltrametricDist E]
    [Algebra (v.w.adicCompletion H) E]
    (hj : ∀ b : v.w.adicCompletionIntegers H, ‖algebraMap (v.w.adicCompletion H) E b‖ ≤ 1)
    {x : E} (hx : x ∈ (algebraicClosure (v.w.adicCompletion H) E).toSubfield.topologicalClosure)
    (hx₀ : x ≠ 0) :
    ∃ q : ℚ, Real.log ‖x‖ = (q : ℝ) * Real.log ‖algebraMap (v.w.adicCompletion H) E v.π‖ := by
  have hc : x ∈ closure (algebraicClosure (v.w.adicCompletion H) E : Set E) := hx
  obtain ⟨y, hy, hxy⟩ :=
    mem_closure_iff_nhds_zero.mp hc _ (Metric.ball_mem_nhds _ (norm_pos_iff.mpr hx₀))
  rw [Metric.mem_ball, dist_zero_right, sub_eq_add_neg] at hxy
  have he : ‖y‖ = ‖x‖ := by
    have h := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hxy.trans_le (le_max_of_le_right (norm_neg x).ge))
    exact h.trans (norm_neg x)
  obtain ⟨n, b, hn, _, hb⟩ :=
    NormedField.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (mem_algebraicClosure_iff.mp hy)
  have heq : ‖y‖ ^ n = ‖algebraMap (v.w.adicCompletion H) E b‖ := by
    simpa only [NormedField.valuation_apply, NNReal.coe_pow, coe_nnNorm] using
      congrArg (fun r : NNReal ↦ (r : ℝ)) hb
  rw [he] at heq
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at heq
    exact (pow_ne_zero n (norm_ne_zero_iff.mpr hx₀)) heq
  obtain ⟨m, hm⟩ := coeff_norm_power (v := v) _ hj b hb₀
  have hh := congrArg Real.log (heq.trans hm)
  rw [Real.log_pow, Real.log_zpow] at hh
  refine ⟨(m : ℚ) / n, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_mul_eq_mul_div,
    eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm]
  exact hh

-- Extend the coefficient map to the local field when the uniformizer survives.
private theorem local_coeff_lift {E : Type u} [NormedField E]
    (i : v.w.adicCompletionIntegers H →+* E) (hi : Continuous i) (hπ : i v.π ≠ 0) :
    ∃ j : v.w.adicCompletion H →+* E, Continuous j ∧
      ∀ b : v.w.adicCompletionIntegers H, j b = i b := by
  let V := (v.w.adicCompletionIntegers H).toSubring
  let : Algebra V (v.w.adicCompletion H) := Algebra.ofSubsemiring V
  have hV : IsOpen (V : Set (v.w.adicCompletion H)) := Valued.isOpen_valuationSubring _
  have hv : (v.π : v.w.adicCompletion H) ≠ 0 := by
    intro h
    have hv := v.uniformizer
    rw [h, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have : IsLocalization.Away (v.π : V) (v.w.adicCompletion H) :=
    V.isLocalizationAway_of_isOpen hV _ (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
      hv.isUnit
  let j : v.w.adicCompletion H →+* E :=
    IsLocalization.Away.lift (S := v.w.adicCompletion H) (v.π : V) hπ.isUnit
  have he (b : V) : j b = i b := IsLocalization.Away.lift_eq v.π hπ.isUnit b
  refine ⟨j, ?_, he⟩
  apply continuous_of_continuousAt_zero j
  have hm : Filter.map (fun b : V ↦ (b : v.w.adicCompletion H)) (𝓝 0) = 𝓝 0 :=
    hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
  rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
  simpa only [Function.comp_def, he, map_zero] using hi.tendsto 0

private theorem chart_log_zero_values (x : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : RankOneSpectrum L.test (T.root x.testOverV 0) ρ) (hπ : z.seminorm (x.toV v.π) ≠ 0)
    (hz : ¬ ∃ W : InvertibleLogTest M v.w,
      W.toTestOverX = x.testOverV.toTestOverX.atRankOne z hρ hρ')
    (a : L.test.carrier) (ha : z.seminorm a ≠ 0) :
    ∃ r : ℚ, Real.exp ((r : ℝ) * Real.log ρ) = z.seminorm a := by
  let U := x.testOverV.toTestOverX.atRankOne z hρ hρ'
  let : NormedField z.CompletedResidueField :=
    RankOneSpectrum.instNormedFieldCompletedResidueField z
  let E := z.CompletedResidueField
  have : IsUltrametricDist E := z.isUltrametricDist_completedResidueField
  obtain ⟨j, hj, he⟩ := local_coeff_lift (v := v) (z.residueMap.comp x.toV)
    (z.continuous_residueMap.comp x.continuous)
    (fun h ↦ hπ ((z.norm_residueMap _).symm.trans (norm_eq_zero.mpr h)))
  have hj' (b : v.w.adicCompletionIntegers H) : ‖j b‖ ≤ 1 := by
    rw [he, RingHom.comp_apply, z.norm_residueMap]
    exact z.le_one_on_plus _ (x.plus b)
  let W : LocalTestOverX M v.w :=
    { toTestOverX := U
      toK := j
      continuous_toK := hj
      toK_map_plus := fun b hb ↦ hj' ⟨b, hb⟩
      toK_comp_algebraMapB := RingHom.ext fun b ↦
        (he (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).trans
          (congrArg z.residueMap (RingHom.congr_fun x.commutes b)) }
  have hf : IsField W.test.carrier := (x.testOverV.toTestOverX.atRankOne_isFieldTest z hρ hρ').1
  have hl : evalIdealLog W (W.pt.coord 1) = 0 := by
    by_contra hn
    let := hf.toField
    exact hz ⟨⟨W, hf.nontrivial, isUnit_iff_ne_zero.mpr hn⟩, rfl⟩
  let : Algebra (v.w.adicCompletion H) E := j.toAlgebra
  let K := (algebraicClosure (v.w.adicCompletion H) E).toSubfield
  have hd (i) : z.residueMap (x.pt.coord i) ∈ K.topologicalClosure := by
    apply K.le_topologicalClosure
    have hi : W.pt.coord i = z.residueMap (x.pt.coord i) :=
      RingHom.congr_fun (z.residueFieldTestHom_toRingHom hρ hρ') _
    exact (congrArg (fun r : E ↦ r ∈ K) hi).mp
      ((mem_algebraicClosure_iff' (F := v.w.adicCompletion H) (E := E)).mpr
        (log_zero_algebraic v W hf hl i))
  have hall := chart_mem_closed K.topologicalClosure K.isClosed_topologicalClosure x
    z.residueMap z.continuous_residueMap j (fun b ↦ K.le_topologicalClosure
      (algebraicClosure (v.w.adicCompletion H) E |>.algebraMap_mem b)) (fun b ↦ (he b).symm) hd
  have hr (b) (hb : z.seminorm b ≠ 0) :
      ∃ r : ℚ, Real.log (z.seminorm b) = (r : ℝ) * Real.log ‖j v.π‖ := by
    rw [← z.norm_residueMap] at hb ⊢
    exact log_norm_rational (v := v) hj' (hall b) (norm_ne_zero_iff.mp hb)
  obtain ⟨r, har⟩ := hr a ha
  obtain ⟨s, hs⟩ := hr (T.root x.testOverV 0) (by rw [z.normalized]; exact hρ.ne')
  rw [z.normalized] at hs
  have hs₀ : (s : ℝ) ≠ 0 := fun h ↦ (Real.log_neg hρ hρ').ne
    (hs.trans (by rw [h, zero_mul]))
  refine ⟨r / s, ?_⟩
  rw [Rat.cast_div, hs, ← mul_assoc, div_mul_cancel₀ _ hs₀, ← har,
    Real.exp_log (lt_of_le_of_ne (apply_nonneg _ _) ha.symm)]

private theorem rescale_rankOne {B : Type u} [CommRing B] {S : UniformTateTest B}
    {u : S.carrier} (x : RankOneSpectrum S u ρ) {σ : ℝ} {t : ℝ} (ht : 0 < t)
    (hu : x.seminorm u ^ t = σ) :
    ∃ y : RankOneSpectrum S u σ, ∀ b, y.seminorm b = x.seminorm b ^ t := by
  have hn (b : S.carrier) := apply_nonneg x.seminorm b
  let f : MulRingSeminorm S.carrier :=
    { toFun b := x.seminorm b ^ t
      map_zero' := by rw [map_zero, Real.zero_rpow ht.ne']
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' b d := by rw [map_mul, Real.mul_rpow (hn b) (hn d)]
      neg' b := by rw [map_neg_eq_map]
      add_le' b d := by
        refine (Real.rpow_le_rpow (hn _) (x.isNonarchimedean b d) ht.le).trans ?_
        rcases le_total (x.seminorm b) (x.seminorm d) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (hn _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (hn _) _) }
  exact ⟨⟨f, x.continuous_seminorm.rpow_const (fun _ ↦ Or.inr ht.le),
    fun b hb ↦ Real.rpow_le_one (hn b) (x.le_one_on_plus b hb) ht.le, hu⟩, fun _ ↦ rfl⟩

private theorem chart_special_subsingleton (x : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    {z : RankOneSpectrum L.test (T.root x.testOverV 0) ρ |
      z.seminorm (x.toV v.π) = 0}.Subsingleton := by
  intro y hy z hz
  cases B with
  | mixed a b ha hab =>
    exact ((x.radii (T.punctured x.testOverV) hρ hρ' y).2.2.1.ne' hy).elim
  | integral n hn =>
    let σ := (v.p : ℝ)⁻¹
    have hp : (1 : ℝ) < v.p := by exact_mod_cast v.prime.one_lt
    have hσ : 0 < σ := inv_pos.mpr (zero_lt_one.trans hp)
    have hσ' : σ < 1 := inv_lt_one_of_one_lt₀ hp
    let t := Real.log σ / Real.log ρ
    have ht : 0 < t := div_pos_of_neg_of_neg (Real.log_neg hσ hσ') (Real.log_neg hρ hρ')
    have he : ρ ^ t = σ := by
      dsimp only [t]
      rw [Real.rpow_def_of_pos hρ, mul_div_cancel₀ _ (Real.log_neg hρ hρ').ne,
        Real.exp_log hσ]
    obtain ⟨y', hy'⟩ := rescale_rankOne y (σ := σ) ht (by rw [y.normalized]; exact he)
    obtain ⟨z', hz'⟩ := rescale_rankOne z (σ := σ) ht (by rw [z.normalized]; exact he)
    have h : y' = z' := (unique_special_point x).unique
      ((hy' _).trans ((congrArg (· ^ t) hy).trans (Real.zero_rpow ht.ne')))
      ((hz' _).trans ((congrArg (· ^ t) hz).trans (Real.zero_rpow ht.ne')))
    refine RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦ ?_)
    exact (Real.rpow_left_inj (apply_nonneg _ _) (apply_nonneg _ _) ht.ne').mp
      ((hy' a).symm.trans ((congrArg (fun w ↦ w.seminorm a) h).trans (hz' a)))

private theorem chart_subband_point (x : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (a b : ℚ) (ha : 0 < a) (hab : a < b)
    (h : ∀ f, Expands (baseField v) f B → Expands (baseField v) f (.mixed a b ha hab)) :
    ∃ z : RankOneSpectrum L.test (T.root x.testOverV 0) ρ,
      z.seminorm (x.toV v.π) ^ a.den ≤ ρ ^ a.num.toNat ∧
      ρ ^ b.num.toNat ≤ z.seminorm (x.toV v.π) ^ b.den := by
  obtain ⟨A⟩ := laurentChart_nonempty (baseField v) (.mixed a b ha hab)
  obtain ⟨y⟩ := chartPoint_nonempty T A
  obtain ⟨f, hf, _⟩ := L.restriction A h
  have ht : f.toRingHom (T.root x.testOverV 0) = T.root y.testOverV 0 :=
    A.ext fun i ↦ (congrFun (hf _) i).trans ((x.roots 0 i).trans (y.roots 0 i).symm)
  have hπ := RingHom.congr_fun (x.restrict y f hf).2 v.π
  have : IsDomain A.test.carrier := A.domain
  have := spectrum_domain_connected (S := A.test) (T.punctured y.testOverV) hρ hρ'
  obtain ⟨w⟩ := (inferInstance : Nonempty (RankOneSpectrum A.test (T.root y.testOverV 0) ρ))
  let p : MulRingSeminorm L.test.carrier :=
    { toFun := fun a ↦ w.seminorm (f.toRingHom a)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add w.seminorm _ _
      neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  let z : RankOneSpectrum L.test (T.root x.testOverV 0) ρ :=
    ⟨p, w.continuous_seminorm.comp f.continuous_toRingHom,
      fun r hr ↦ w.le_one_on_plus _ (f.map_mem_plus r hr),
      (congrArg w.seminorm ht).trans w.normalized⟩
  have he : z.seminorm (x.toV v.π) = w.seminorm (y.toV v.π) := congrArg w.seminorm hπ
  refine ⟨z, ?_⟩
  rw [he]
  have hw := (y.radii (T.punctured y.testOverV) hρ hρ' w).2.2.2
  rw [w.normalized] at hw
  exact hw

-- Two disjoint closed subbands give different values of the uniformizer.
private theorem chart_nontrivial (x : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nontrivial (RankOneSpectrum L.test (T.root x.testOverV 0) ρ) := by
  obtain ⟨a, b, ha, hab, h⟩ : ∃ a b : ℚ, 0 < a ∧ a < b ∧
      ∀ f, Expands (baseField v) f B →
        Converges (baseField v) a f ∧ Converges (baseField v) b f := by
    cases B with
    | mixed a b ha hab => exact ⟨a, b, ha, hab, fun _ hf ↦ hf⟩
    | integral n hn =>
      exact ⟨n, n + 1, by exact_mod_cast (one_pos.trans hn), lt_add_one _,
        fun _ hf ↦ ⟨hf.2, hf.2.of_integral hf.1 (le_add_of_nonneg_right zero_le_one)⟩⟩
  obtain ⟨r, har, hrb⟩ := exists_between hab
  obtain ⟨s, hrs, hsb⟩ := exists_between hrb
  obtain ⟨y, _, hy⟩ := chart_subband_point x hρ hρ' a r ha har fun f hf ↦
    ⟨(h f hf).1, (h f hf).1.between (h f hf).2 har.le hrb.le⟩
  obtain ⟨z, hz, _⟩ := chart_subband_point x hρ hρ' s b (ha.trans (har.trans hrs)) hsb fun f hf ↦
    ⟨(h f hf).1.between (h f hf).2 (har.trans hrs).le hsb.le, (h f hf).2⟩
  refine ⟨y, z, fun he ↦ ?_⟩
  subst z
  have h₁ := pow_le_pow_left₀ (pow_nonneg hρ.le _) hy s.den
  have h₂ := pow_le_pow_left₀ (pow_nonneg (apply_nonneg y.seminorm _) _) hz r.den
  rw [← pow_mul, ← pow_mul, mul_comm r.den] at h₁
  rw [← pow_mul, ← pow_mul] at h₂
  refine (pow_lt_pow_right_of_lt_one₀ hρ hρ' ?_).not_ge (h₁.trans h₂)
  have hd (q : ℚ) (hq : 0 < q) : (q.num.toNat : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    exact q.num_div_den
  have hlt := (hd r (ha.trans har)).trans_lt (hrs.trans_eq (hd s (ha.trans (har.trans hrs))).symm)
  exact_mod_cast (div_lt_div_iff₀ (by exact_mod_cast r.den_pos : (0 : ℚ) < r.den)
    (by exact_mod_cast s.den_pos : (0 : ℚ) < s.den)).mp hlt

end ChartDensity

open LocalChart in
/-- Paper: Complete IV.1.5.1, p. 390. The mixed invertible-log locus
is dense in the local charts, including those meeting π = 0. -/
theorem log_dense_in_chart {v : ChartPlace H} {T : TowerParameter v M}
    {B : Band} {L : LaurentChart (baseField v) B} (x : ChartPoint T L)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Dense {z : RankOneSpectrum x.testOverV.test (T.root x.testOverV 0) ρ |
      ∃ W : InvertibleLogTest M v.w,
        W.toTestOverX = x.testOverV.toTestOverX.atRankOne z hρ hρ'} := by
  have : IsDomain L.test.carrier := L.domain
  have := spectrum_domain_connected (S := L.test) (T.punctured x.testOverV) hρ hρ'
  have := RankOneSpectrum.compactSpace_rankOneSpectrum (S := L.test)
    (T.punctured x.testOverV) hρ hρ'
  have := chart_nontrivial x hρ hρ'
  apply dense_of_countable_bad_values (S := L.test)
  intro a
  let e (z : RankOneSpectrum L.test (T.root x.testOverV 0) ρ) := z.seminorm a
  have hs := (chart_special_subsingleton x hρ hρ').countable.image e
  have hc := (Set.countable_range (fun r : ℚ ↦ Real.exp ((r : ℝ) * Real.log ρ))).insert 0
  refine (hs.union hc).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hπ : z.seminorm (x.toV v.π) = 0
  · exact Or.inl ⟨z, hπ, rfl⟩
  right
  by_cases ha : z.seminorm a = 0
  · exact Or.inl ha
  exact Or.inr (chart_log_zero_values x hρ hρ' z hπ hz a ha)

section

open LocalChart HorizontalComparison.Normalization

private theorem chart_app_eq (h : (restrictToHorizontal M).map f = (restrictToHorizontal M).map g')
    {v : ChartPlace H} {T : TowerParameter v M} {B : Band} {L : LaurentChart (baseField v) B}
    (x : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    f.toCoverHom.app x.testOverV.toTestOverX = g'.toCoverHom.app x.testOverV.toTestOverX := by
  let U := x.testOverV.toTestOverX
  refine AlgHom.ext fun r ↦ pullback_separates_on_dense U Y.cover
    (T.punctured x.testOverV) hρ hρ' (log_dense_in_chart x hρ hρ') ?_
  rintro z ⟨W, hW⟩
  let φ := U.toRankOne z hρ hρ'
  have he : f.toCoverHom.app (U.atRankOne z hρ hρ') = g'.toCoverHom.app (U.atRankOne z hρ hρ') :=
    hW ▸ maps_on_log f g' h v W
  exact (f.toCoverHom.naturality φ r).symm.trans
    ((DFunLike.congr_fun he _).trans (g'.toCoverHom.naturality φ r))

private theorem local_app_eq (h : (restrictToHorizontal M).map f = (restrictToHorizontal M).map g')
    (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    f.toCoverHom.app W.toTestOverX = g'.toCoverHom.app W.toTestOverX := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  let t := T.root W 0
  have ht : Huber.IsPseudoUniformizer t := T.punctured W
  refine AlgHom.ext fun r ↦ pullback_separates_on_dense W.toTestOverX Y.cover ht hρ hρ'
    dense_univ ?_
  intro z _
  obtain ⟨B, A, x, ψ, _, hψ, _⟩ := chart_cover T W ht hρ hρ' z
  let φ : x.testOverV.toTestOverX ⟶ W.toTestOverX.atRankOne z hρ hρ' := ⟨ψ, hψ⟩
  have he := cover_app_ext f g' φ fun s ↦
    (f.toCoverHom.naturality φ s).trans
      ((congrArg (Y.cover.pullbackMap φ) (DFunLike.congr_fun
        (chart_app_eq f g' h x hρ hρ') s)).trans (g'.toCoverHom.naturality φ s).symm)
  let ξ := W.toTestOverX.toRankOne z hρ hρ'
  exact (f.toCoverHom.naturality ξ r).symm.trans
    ((DFunLike.congr_fun he _).trans (g'.toCoverHom.naturality ξ r))

end

/-- Paper: Complete IV.1.5.1, p. 390. Density and the rank-one
criterion for the scheme of maps give uniqueness on the whole quotient. -/
theorem maps_unique (h : (restrictToHorizontal M).map f = (restrictToHorizontal M).map g') :
    f = g' := by
  apply EquivariantFiniteEtaleCover.Hom.ext
  apply FiniteEtaleCover.Hom.ext
  funext U
  apply AlgHom.ext
  intro r
  apply HorizontalComparison.Normalization.pullback_separates U Y.cover
  intro V hV φ
  have he : f.toCoverHom.app V = g'.toCoverHom.app V := by
    rcases hV.cases with hθ | ⟨v, W, rfl⟩
    · obtain ⟨θ⟩ := hθ
      apply cover_app_ext f g' θ
      intro s
      have hH : f.toCoverHom.app (horizontalTestObj M) = g'.toCoverHom.app (horizontalTestObj M) :=
        congrArg (fun k ↦ k.toAlgHom) h
      exact (f.toCoverHom.naturality θ s).trans
        ((congrArg (Y.cover.pullbackMap θ) (DFunLike.congr_fun hH s)).trans
          (g'.toCoverHom.naturality θ s).symm)
    · exact local_app_eq f g' h v W
  exact (f.toCoverHom.naturality φ r).symm.trans
    ((DFunLike.congr_fun he _).trans (g'.toCoverHom.naturality φ r))

end Maps

section

-- An integral series and the inverse of any nonzero integral series are power series.
-- Subtract the constant coefficient to rule out a nonzero term of positive order.
private theorem horizontal_constants {x : HorizontalField H} (hx : IsIntegral H x) :
    ∃ c : H, algebraMap H (HorizontalField H) c = x := by
  let S := HorizontalField.powerSeriesSubring H
  let C : H →+* S := (algebraMap H (HorizontalField H)).codRestrict S fun h ↦
    (HorizontalField.mem_powerSeriesSubring_iff H _).mpr ⟨PowerSeries.C h, rfl⟩
  let _ := C.toAlgebra
  have : IsScalarTower H S (HorizontalField H) := IsScalarTower.of_algebraMap_eq' rfl
  let v := (Valued.v (R := LaurentSeries H)).comap (HorizontalField.toLaurentSeries H).toRingHom
  have hmem {y : HorizontalField H} (hy : IsIntegral H y) : y ∈ S :=
    horizontalField_isIntegrallyClosed H y (hy.tower_top (A := S))
  have hval {y : HorizontalField H} (hy : IsIntegral H y) : v y ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe H _).mpr
      ((HorizontalField.mem_powerSeriesSubring_iff H y).mp (hmem hy))
  obtain ⟨p, rfl⟩ := (HorizontalField.mem_powerSeriesSubring_iff H x).mp (hmem hx)
  let k := PowerSeries.constantCoeff p
  refine ⟨k, ?_⟩
  let a := algebraMap H (HorizontalField H) k
  let d := HorizontalField.ofPowerSeries H p - a
  by_contra! h
  have hd : d ≠ 0 := fun hzero ↦ h (sub_eq_zero.mp hzero).symm
  have hlt : v d < 1 := by
    have he : d = HorizontalField.ofPowerSeries H (p - PowerSeries.C k) := (map_sub _ _ _).symm
    rw [he]
    exact TauCeti.LaurentSeries.valuation_coe_lt_one_iff.mpr
      (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  have hi : v d⁻¹ ≤ 1 := hval ((hx.sub isIntegral_algebraMap).inv)
  have he : v d⁻¹ * v d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  exact (not_lt_of_ge (he ▸ mul_le_of_le_one_left (zero_le : 0 ≤ v d) hi)) hlt

private theorem horizontal_integrallyClosed :
    letI : Algebra (𝓞 H) (HorizontalField H) :=
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H)).toAlgebra
    IsIntegrallyClosedIn (𝓞 H) (HorizontalField H) := by
  let := ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H)).toAlgebra
  have : IsScalarTower (𝓞 H) H (HorizontalField H) := IsScalarTower.of_algebraMap_eq' rfl
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap H (HorizontalField H)).injective.comp
    (IsFractionRing.injective (𝓞 H) H), fun {x} hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := horizontal_constants (hx.tower_top (A := H))
  let i := IsScalarTower.toAlgHom (𝓞 H) H (HorizontalField H)
  have hki : IsIntegral (𝓞 H) (i k) := hk.symm ▸ hx
  have ikh : IsIntegral (𝓞 H) k := (isIntegral_algHom_iff i (RingHom.injective i.toRingHom)).mp hki
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff H).mp (inferInstance : IsIntegrallyClosed (𝓞 H)) ikh
  exact ⟨r, (congrArg (algebraMap H (HorizontalField H)) hr).trans hk⟩

-- After smooth base change, the integral closure still consists of constants.
private theorem integral_tensor_from_coefficients {R L A : Type u}
    [CommRing R] [CommRing L] [CommRing A] [Algebra R L] [Algebra R A]
    [IsIntegrallyClosedIn R L] [Algebra.Smooth R A]
    {x : L ⊗[R] A} (hx : IsIntegral R x) :
    ∃ a : A, (1 : L) ⊗ₜ[R] a = x := by
  let e := Algebra.TensorProduct.comm R L A
  obtain ⟨w, hw⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := A) (B := L)).2
      ⟨e x, (hx.map e).tower_top (A := A)⟩
  have hw' : Algebra.TensorProduct.map (AlgHom.id R A) (integralClosure R L).val w = e x :=
    congrArg Subtype.val hw
  suffices h : ∃ a, algebraMap A (A ⊗[R] L) a = e x by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, e.injective ((Algebra.TensorProduct.comm_tmul R 1 a).trans ha)⟩
  rw [← hw']
  clear hw hw'
  induction w using TensorProduct.inductionOn with
  | tmul b l =>
    obtain ⟨r, hr⟩ :=
      (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R L)).2 l.property
    refine ⟨r • b, ?_⟩
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.algebraMap_apply]
    rw [← show algebraMap R L r = (integralClosure R L).val l from hr,
      Algebra.algebraMap_eq_smul_one r, TensorProduct.tmul_smul, Algebra.algebraMap_self_apply]
    rfl
  | add w z hw hz =>
    obtain ⟨a, ha⟩ := hw
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

private theorem restrict_integral_map {R L A B : Type u}
    [CommRing R] [CommRing L] [CommRing A] [CommRing B]
    [Algebra R L] [Algebra R A] [Algebra R B]
    [IsIntegrallyClosedIn R L] [Algebra.Smooth R A] [Module.Finite R B]
    (δ : L ⊗[R] B →ₐ[L] L ⊗[R] A) :
    ∃ σ : B →ₐ[R] A, ∀ b, (1 : L) ⊗ₜ[R] σ b = δ (1 ⊗ₜ[R] b) := by
  let i : A →ₐ[R] L ⊗[R] A := Algebra.TensorProduct.includeRight
  let j : B →ₐ[R] L ⊗[R] B := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := Algebra.TensorProduct.includeRight_injective
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R L)).1
  let k := (δ.restrictScalars R).comp j
  have hk (b : B) : k b ∈ i.range := by
    have hb := IsIntegral.map_of_comp_eq (RingHom.id R) k.toRingHom
      (RingHom.ext fun r ↦ (k.commutes r).symm) (Algebra.IsIntegral.isIntegral (R := R) b)
    exact integral_tensor_from_coefficients hb
  let e := AlgEquiv.ofInjective i hi
  refine ⟨e.symm.toAlgHom.comp (k.codRestrict i.range hk), fun b ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (k.codRestrict i.range hk b))

private theorem restrict_pullback_act_one (M : IntegralModel c)
    (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ) (a : Fˣ) (r : P.V.unop.obj) :
    let T := horizontalTestObj M
    letI := T.test.algebraMapB.toAlgebra
    ((restrictToHorizontal M).obj ((pullbackToQuotient M).obj P)).act a
        ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] ((P.ρ a).asHom.unop).hom.hom r := by
  let T := horizontalTestObj M
  let := T.test.algebraMapB.toAlgebra
  let D := (pullbackToQuotient M).obj P
  let φ := horizontalActionTestHom M a
  let ψ : T.test.carrier →ₐ[𝓞 H] T.test.carrier :=
    { φ.hom.toRingHom with commutes' := fun b ↦ RingHom.congr_fun φ.hom.commutes b }
  have hp : D.cover.pullbackMap φ ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] r :=
    (Algebra.TensorProduct.map_tmul ψ (AlgHom.id (𝓞 H) P.V.unop.obj) 1 r).trans
      (congrArg₂ (fun b s ↦ b ⊗ₜ[𝓞 H] s) (map_one ψ) (AlgHom.id_apply r))
  exact (restrictToHorizontal_obj_act M D a _).trans ((congrArg (D.act a T) hp).trans rfl)

end

/-- Paper: Complete IV.1.5.1, pp. 389–390. Every equivariant horizontal
map between two coefficient pullbacks extends uniquely by normality. -/
theorem horizontal_map_extends (M : IntegralModel c)
    (P Q : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ)
    (f : (restrictToHorizontal M).obj ((pullbackToQuotient M).obj P) ⟶
      (restrictToHorizontal M).obj ((pullbackToQuotient M).obj Q)) :
    ∃! u : P ⟶ Q, (restrictToHorizontal M).map ((pullbackToQuotient M).map u) = f := by
  let S := HorizontalField H
  let : Algebra (𝓞 H) S := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let hS : IsIntegrallyClosedIn (𝓞 H) S := horizontal_integrallyClosed
  let δ : (S ⊗[𝓞 H] Q.V.unop.obj) →ₐ[S] (S ⊗[𝓞 H] P.V.unop.obj) := f.toAlgHom
  obtain ⟨σ, hσ⟩ := restrict_integral_map δ
  have hi : Function.Injective (fun r : P.V.unop.obj ↦ (1 : S) ⊗ₜ[𝓞 H] r) :=
    Algebra.TensorProduct.includeRight_injective (isIntegrallyClosedIn_iff.mp hS).1
  let u : P ⟶ Q :=
    { hom := (CommAlgCat.FiniteEtale.ofHom σ).op
      comm := fun a ↦ by
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext _
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro r
        apply hi
        have hp := restrict_pullback_act_one M P a (σ r)
        have hq := restrict_pullback_act_one M Q a r
        let α := ((restrictToHorizontal M).obj ((pullbackToQuotient M).obj P)).act a
        let t := (1 : S) ⊗ₜ[𝓞 H] r
        exact hp.symm.trans ((congrArg α (hσ r)).trans ((f.comm a t).trans
          ((congrArg δ hq).trans (hσ (((Q.ρ a).asHom.unop).hom.hom r)).symm))) }
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · apply EquivariantHorizontalCover.Hom.ext
    exact tensor_map_ext (f := Algebra.TensorProduct.map (AlgHom.id S S) σ) (g := δ) hσ
  · apply Action.Hom.ext
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext _
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro r
    apply hi
    have he := congrArg EquivariantHorizontalCover.Hom.toAlgHom hv
    exact (DFunLike.congr_fun he ((1 : S) ⊗ₜ[𝓞 H] r)).trans (hσ r).symm

/-- Paper: Complete IV.1.5.1, p. 390. Full faithfulness, independently
of the construction of the global isomorphism. -/
theorem gluing_fullyFaithful (M : IntegralModel c) :
    Nonempty (pullbackToQuotient M).FullyFaithful := by
  refine ⟨{
    preimage := fun {P Q} f ↦ (horizontal_map_extends M P Q ((restrictToHorizontal M).map f)).exists.choose
    map_preimage := fun {P Q} f ↦ maps_unique _ _ (horizontal_map_extends M P Q
      ((restrictToHorizontal M).map f)).exists.choose_spec
    preimage_map := fun {P Q} u ↦ ?_ }⟩
  let h := horizontal_map_extends M P Q ((restrictToHorizontal M).map ((pullbackToQuotient M).map u))
  exact h.unique h.exists.choose_spec rfl

end Masullo.PartIV.Chapter1
