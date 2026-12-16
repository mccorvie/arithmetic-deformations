module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FiniteQuotients
import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration_Imports

/-! Complete §III.4.2.4.3, pp. 323–324. The h-power filtration and its graded pieces on the formal fibre. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

section HBarGradedPiece

/-- The `V`-submodule `(h^k)` of `D = V⟦h⟧`. -/
@[expose] def hPowSubmod (w : HeightOneSpectrum (𝓞 H)) (k : ℕ) :
    Submodule (w.adicCompletionIntegers H) (PowerSeries (w.adicCompletionIntegers H)) :=
  (Ideal.span {(PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ k}).restrictScalars
    (w.adicCompletionIntegers H)

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.10), p. 324. The free rank-one `V`-module
`V h̄^m = (h^m) / (h^{m+1})` inside the graded ring of `D = V⟦h⟧`. Structured type with
`inferInstanceAs`. -/
def hPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : Type :=
  hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype

instance instAddCommGroupHPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    AddCommGroup (hPowerGradedPiece w m) :=
  inferInstanceAs (AddCommGroup
    (hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype))

instance instModuleVHPowerGradedPiece (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    Module (w.adicCompletionIntegers H) (hPowerGradedPiece w m) :=
  inferInstanceAs (Module (w.adicCompletionIntegers H)
    (hPowSubmod w m ⧸ (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype))

/-- Paper: Complete III.4.2.4.3, p. 324. The canonical basis class `h̄^m ∈ (h^m)/(h^{m+1})`. -/
def hBarPow (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : hPowerGradedPiece w m :=
  Submodule.Quotient.mk (p := (hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)
    ⟨(PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ m, Ideal.subset_span rfl⟩

/-- Non-vanishing of `h̄^m` in `(h^m)/(h^{m+1})`: `h^m ∉ (h^{m+1})` in `D = V⟦h⟧`. -/
theorem hBarPow_ne_zero (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) : hBarPow w m ≠ 0 := by
  intro h0
  dsimp only [hPowerGradedPiece, hBarPow] at h0
  let D := PowerSeries (w.adicCompletionIntegers H)
  have hmem : (PowerSeries.X : D) ^ m ∈ Ideal.span {(PowerSeries.X : D) ^ (m + 1)} :=
    (Submodule.Quotient.mk_eq_zero ((hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)).mp h0
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hcoeff := congrArg (PowerSeries.coeff m) hq
  rw [PowerSeries.coeff_X_pow_self] at hcoeff
  have hzero : PowerSeries.coeff m ((PowerSeries.X : D) ^ (m + 1) * q) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hzero] at hcoeff
  exact one_ne_zero hcoeff

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. The `V`-linear isomorphism
`V h̄^m → V h̄^{m+1}` induced by multiplication by `h` (sending `h̄^m ↦ h̄^{m+1}`). -/
def hBarPowStep (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hPowerGradedPiece w m →ₗ[w.adicCompletionIntegers H] hPowerGradedPiece w (m + 1) :=
  let mulH : hPowSubmod w m →ₗ[w.adicCompletionIntegers H] hPowSubmod w (m + 1) :=
    { toFun := fun x ↦ ⟨PowerSeries.X * x.val, by
        rcases Ideal.mem_span_singleton.mp x.property with ⟨q, hq⟩
        exact Ideal.mem_span_singleton.mpr ⟨q, by rw [hq, pow_succ', mul_assoc]⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (by
        change (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * (a • x.val) =
          a • ((PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * x.val)
        rw [Algebra.smul_def, Algebra.smul_def]
        ring) }
  Submodule.mapQ ((hPowSubmod w (m + 1)).comap (hPowSubmod w m).subtype)
    ((hPowSubmod w (m + 2)).comap (hPowSubmod w (m + 1)).subtype) mulH
    (fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨q, hq⟩
      have hq' : x.val = (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ (m + 1) * q :=
        hq
      exact Ideal.mem_span_singleton.mpr ⟨q, by
        change (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * x.val =
          (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ^ (m + 2) * q
        rw [hq']
        ring⟩)

/-- `hBarPowStep w m` sends `h̄^m` to `h̄^{m+1}`. -/
theorem hBarPowStep_apply (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    hBarPowStep w m (hBarPow w m) = hBarPow w (m + 1) :=
  congrArg (Submodule.Quotient.mk (p := (hPowSubmod w (m + 2)).comap (hPowSubmod w (m + 1)).subtype))
    (Subtype.ext (pow_succ' _ _).symm)

private def tensorHBarPowModFunctor (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) ⥤
      ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) :=
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w m)) (ULift.ringEquiv (R := V)).toRingHom
  { obj := fun N ↦ ModuleCat.of (ULift.{1} V) (N ⊗[ULift.{1} V] ULift.{1} (hPowerGradedPiece w m))
    map := fun f ↦ ModuleCat.ofHom (LinearMap.rTensor (ULift.{1} (hPowerGradedPiece w m)) f.hom)
    map_id := fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
    map_comp := fun _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }

/-- Tensoring a sheaf of `ULift V`-modules on `X_ét` with the rank-one `V`-module `V h̄^m`. -/
def sheafTensorHBarPow {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) :=
  let V := w.adicCompletionIntegers H
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙
    (Functor.whiskeringRight _ _ _).obj (tensorHBarPowModFunctor w m) ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))

private theorem sheafTensorHBarPow_map_add {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    {ℱ 𝒢 : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))}
    (f g : ℱ ⟶ 𝒢) :
    (sheafTensorHBarPow (X := X) w m).map (f + g) =
      (sheafTensorHBarPow (X := X) w m).map f + (sheafTensorHBarPow (X := X) w m).map g := by
  have : (tensorHBarPowModFunctor w m).Additive := ⟨fun {_ _} a b ↦
    ModuleCat.hom_ext (LinearMap.rTensor_add _ a.hom b.hom)⟩
  dsimp only [sheafTensorHBarPow]
  exact Functor.map_add _ (f := f) (g := g)

instance instSheafTensorHBarPowAdditive {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    (sheafTensorHBarPow (X := X) w m).Additive where
  map_add := sheafTensorHBarPow_map_add w m _ _

/-- Natural transformation `id ⊗ (h̄^m ↦ h̄^{m+1})` between `sheafTensorHBarPow w m` and
`sheafTensorHBarPow w (m + 1)`. -/
def sheafTensorHBarPowStep {X : Scheme.{0}} (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    sheafTensorHBarPow (X := X) w m ⟶ sheafTensorHBarPow (X := X) w (m + 1) :=
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w m)) (ULift.ringEquiv (R := V)).toRingHom
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w (m + 1))) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w (m + 1))) (ULift.ringEquiv (R := V)).toRingHom
  let stepL : ULift.{1} (hPowerGradedPiece w m) →ₗ[ULift.{1} V]
      ULift.{1} (hPowerGradedPiece w (m + 1)) :=
    { toFun := fun x ↦ ULift.up (hBarPowStep w m x.down)
      map_add' := fun x y ↦ congrArg ULift.up (map_add _ x.down y.down)
      map_smul' := fun a x ↦ congrArg ULift.up (map_smul _ a.down x.down) }
  let η : tensorHBarPowModFunctor w m ⟶ tensorHBarPowModFunctor w (m + 1) :=
    { app := fun N ↦ ModuleCat.ofHom (LinearMap.lTensor N stepL)
      naturality := fun _ _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  Functor.whiskerLeft (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map η)
      (presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))

end HBarGradedPiece

/-- Paper: Complete Proposition III.4.2.4.4 (equivalence of the `h`-power filtration tower),
(III.4.2.4.12), p. 324. For `m ≥ 0`, multiplication by `h^m` induces an isomorphism
`𝒢_w ≅ ℱ^m 𝒢_w` in `D(Z_ét, ULift D)`, under which the filtration inclusion
`ℱ^{m+1} 𝒢_w ⟶ ℱ^m 𝒢_w` is identified with multiplication by `h` on `𝒢_w`. -/
theorem lubinTateFiltration_hPow_equiv {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    IsIso (DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m)) ∧
    DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X (m + 1)) ≫
        DerivedCategory.Q.map (filteredLubinTateStep M hw ϖ_w X m) =
      DerivedCategory.Q.map
        ((ULift.up (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H))) •
          𝟙 (lubinTateComplex M hw ϖ_w X)) ≫
        DerivedCategory.Q.map (lubinTateFromZeroMap M hw ϖ_w X m) := by sorry

section GradedMulHHelpers

private def filteredLubinTateMulH {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateComplex M hw ϖ_w X m ⟶ filteredLubinTateComplex M hw ϖ_w X (m + 1) :=
  derivedPairCompletionMapF (ULift.up (PowerSeries.C ϖ_w)) (ULift.up PowerSeries.X)
    ((formalDeformationResolution M w X).map (hPowerSubsheafMulH M X m))

/-- The coefficient square of `hPowerSubsheafMulH_sq` transported through
the common resolutions and the pair completion functor. -/
private theorem gradedLubinTateMulH_sq {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    filteredLubinTateStep M hw ϖ_w X m ≫ filteredLubinTateMulH M hw ϖ_w X m =
      filteredLubinTateMulH M hw ϖ_w X (m + 1) ≫ filteredLubinTateStep M hw ϖ_w X (m + 1) := by
  sorry

end GradedMulHHelpers

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h` morphism
`gr^m_ℱ 𝒢_w ⟶ gr^{m+1}_ℱ 𝒢_w` between consecutive graded pieces. -/
def gradedLubinTateMulH {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (ϖ_w : w.adicCompletionIntegers H)
    (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    gradedLubinTatePiece M hw ϖ_w X m ⟶ gradedLubinTatePiece M hw ϖ_w X (m + 1) :=
  CochainComplex.mappingCone.map _ _
    (filteredLubinTateMulH M hw ϖ_w X (m + 1))
    (filteredLubinTateMulH M hw ϖ_w X m)
    (gradedLubinTateMulH_sq M hw ϖ_w X m)

/-- Paper: Complete Proposition III.4.2.4.4 (graded pieces and `h`-multiplication), (III.4.2.4.10),
p. 324. For `m ≥ 0`, `gr^m_ℱ 𝒢_w ≃ 𝒞_{0,w} ⊗_V V h̄^m` in `D(Z_ét, ULift V)`, and multiplication
by `h` from `gr^m_ℱ 𝒢_w` to `gr^{m+1}_ℱ 𝒢_w` corresponds to `id ⊗ (h̄^m ↦ h̄^{m+1})` on the second
factor. -/
theorem lubinTateFiltration_graded_pieces {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w)
    (X : (smoothBSchemes H).FullSubcategory) :
    let resV := sheafRestrictScalars (X := formalSiteFibre w X)
      (PowerSeries.C (R := w.adicCompletionIntegers H))
    ∃ (e : ∀ m : ℕ,
        DerivedCategory.Q.obj
          ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (gradedLubinTatePiece M hw ϖ_w X m)) ≅
        DerivedCategory.Q.obj
          (((sheafTensorHBarPow (X := formalSiteFibre w X) w m).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (completedRamifiedCrisComplex M hw ϖ_w X))),
      ∀ m : ℕ,
        DerivedCategory.Q.map
            ((resV.mapHomologicalComplex (ComplexShape.up ℤ)).map
              (gradedLubinTateMulH M hw ϖ_w X m)) ≫ (e (m + 1)).hom =
          (e m).hom ≫
            DerivedCategory.Q.map
              ((NatTrans.mapHomologicalComplex (sheafTensorHBarPowStep (X := formalSiteFibre w X) w m)
                (ComplexShape.up ℤ)).app (completedRamifiedCrisComplex M hw ϖ_w X)) := by sorry

end HFiltration

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4.3: over `F = H = ℚ` at
any rational prime `p`, we jointly construct the canonical multiplicative model `M`, a place `v`
with `w = v`, uniformizer `ϖ_w ∈ ℤ_p`, smooth affine line `X = Spec (𝓞 ℚ)[x]` with a surjective
presentation `u : Unit → (𝓞 ℚ)[x]`, and non-zero graded generators `h̄^m ∈ V h̄^m` satisfying
`hBarPowStep v m (h̄^m) = h̄^{m+1}`. The structure sheaf satisfies affine deformation descent
on the identity chart of this line. -/
theorem deformedDeRhamFiltration_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (hw : v.asIdeal.LiesOver v.asIdeal)
      (ϖ_w : v.adicCompletionIntegers ℚ) (R : (smoothBAlgebras ℚ).FullSubcategory)
      (X : (smoothBSchemes ℚ).FullSubcategory) (u : Unit → R.obj),
      Irreducible ϖ_w ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      Function.Surjective (presentationMap ℚ u) ∧
      (∀ m : ℕ, hBarPow v m ≠ 0) ∧
      (∀ m : ℕ, hBarPowStep v m (hBarPow v m) = hBarPow v (m + 1)) ∧
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      Nonempty (R.obj ≃ₐ[𝓞 ℚ] MvPolynomial Unit (𝓞 ℚ)) ∧
      HasAffineDeformationDescent M X
        (MorphismProperty.Over.mk ⊤ (𝟙 X.obj.left) inferInstance)
        (deformationStructureSheaf M X) ∧
      Nonempty (formalSiteFibre v X) ∧
      Nonempty (Resolutions (Sheaf (deformationSiteTopology M X)
        (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 ℚ)))))) ∧
      Nonempty (KResolutions (Sheaf (formalSiteFibre v X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (PowerSeries (v.adicCompletionIntegers ℚ)))))) ∧
      𝟙 (DerivedCategory.Q.obj (lubinTateComplex M hw ϖ_w X)) ≠ 0 ∧
      AlgebraicGeometry.Smooth X.obj.hom := by sorry

end NonVacuityWitness

end Masullo.ADIII
