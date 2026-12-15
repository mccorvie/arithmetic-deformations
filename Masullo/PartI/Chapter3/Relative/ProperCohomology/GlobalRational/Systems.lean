module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Tensor

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). The rational system attached
to a complex with an integral tower of coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ
local notation "rat(" A ")" => ModuleCat.restrictScalars (algebraMap ℤ A) ⋙
  ModuleCat.extendScalars (algebraMap ℤ ℚ)
local notation "inc(" B ")" => (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[ℤ] ℚ)
local notation "right(" B ")" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℤ] B ⊗[ℤ] ℚ)
local notation "modulo(" t "," n ")" => Ideal.Quotient.mk (Ideal.span (Set.singleton t) ^ (n+1))
local notation "coef(" t "," ι "," n ")" => coeff (RingHom.comp modulo(t,n) ι)

open MonoidalCategory

variable {R A : Type} [CommRing R] [CommRing A]

/-- Integral maps of coefficient modules, for an arbitrary base map
(in particular either the identity or the inclusion of constants). -/
@[expose] def reduceCoeff (t : A) (ι : R →+* A) (n : ℕ) :
    coef(t,ι,n+1) ⟶ coef(t,ι,n) :=
  let ρ := Ideal.Quotient.factor (S := Ideal.span {t} ^ (n+1+1))
    (T := Ideal.span {t} ^ (n+1)) (Ideal.pow_le_pow_right (Nat.le_succ _))
  ModuleCat.ofHom (X := coef(t,ι,n+1)) (Y := coef(t,ι,n)) {
    toFun := fun x => ρ x
    map_add' := fun _ _ => map_add ρ _ _
    map_smul' := fun r x => map_mul ρ (modulo(t,n+1) (ι r)) x }

/-- Apply the coefficient and rationalization functors to a fixed cochain complex.
This is additive in the coefficient module. -/
@[expose] def tensorComplex (X : CochainComplex (ModuleCat.{0} R) ℤ) :
    ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ where
  obj U := ((tensorQ U).mapHomologicalComplex upZ).obj X
  map r := ((tensorMap r).mapHomologicalComplex upZ).app X
  map_id U := by
    ext n : 1
    change (rat(R)).map (((tensoringLeft _).map (𝟙 U)).app (X.X n)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  map_comp f g := by
    ext n : 1
    change (rat(R)).map (((tensoringLeft _).map (f ≫ g)).app (X.X n)) = _
    rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    rfl

instance tensorComplexAdditive (X : CochainComplex (ModuleCat.{0} R) ℤ) :
    (tensorComplex X).Additive where
  map_add := by
    intro U V f g
    ext n : 1
    change (rat(R)).map (((tensoringLeft _).map (f + g)).app (X.X n)) = _
    rw [Functor.map_add, NatTrans.app_add, Functor.map_add]
    rfl

/-- Termwise precision tower, forgetting to rational vector spaces. -/
@[expose] def tensorTower (t : A) (ι : R →+* A) (X : CochainComplex (ModuleCat.{0} R) ℤ) :
    ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  Functor.ofOpSequence (X := fun n => (tensorComplex X).obj coef(t,ι,n))
    (fun n => (tensorComplex X).map (reduceCoeff t ι n))

section Derived

open CochainComplex.DerivedExtensionScalars

private theorem quasiIso_tensorQ {B : Type} [CommRing B] (p : A →+* B)
    {P X : CochainComplex (ModuleCat.{0} A) ℤ} (f : P ⟶ X) [QuasiIso f] (hp : KFlat P)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} (inc(B).comp p)).comparison.app X)) :
    QuasiIso (((tensorQ (coeff p)).mapHomologicalComplex upZ).map f) := by
  let a := inc(B).comp p
  let T := totalDerivedExtensionScalars.{0,0,0} a
  let E := (ModuleCat.extendScalars.{0,0,0} a).mapHomologicalComplex upZ
  have : IsIso (T.comparison.app P) := T.comparison_isIso_of_kFlat _ hp
  have : IsIso ((extensionOfScalarsComplexGeneral.{0,0,0} a).map f) := by
    have : IsIso (T.comparison.app X) := hc
    rw [← isIso_comp_left_iff (T.comparison.app P), ← T.comparison.naturality]
    simp only [Functor.comp_map]
    infer_instance
  have he : QuasiIso (E.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp this
  let U := (ModuleCat.restrictScalars.{0,0,0} right(B)).mapHomologicalComplex upZ
  let e := NatIso.mapHomologicalComplex (tensorIso p) upZ
  have : QuasiIso (U.map (E.map f)) := by unfold U; infer_instance
  rw [show ((tensorQ (coeff p)).mapHomologicalComplex upZ).map f =
      e.hom.app P ≫
        ((ModuleCat.extendScalars a ⋙ ModuleCat.restrictScalars right(B)).mapHomologicalComplex upZ).map f ≫
          e.inv.app X from
    (by rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app,
      Category.comp_id])]
  have : QuasiIso (((ModuleCat.extendScalars.{0,0,0} a ⋙
      ModuleCat.restrictScalars right(B)).mapHomologicalComplex upZ).map f) := this
  infer_instance

private def toTensor {B : Type} [CommRing B] (p : A →+* B) :
    ModuleCat.extendScalars.{0,0,0} p ⋙ ModuleCat.restrictScalars p ≅ tensorLeft (coeff p) :=
  NatIso.ofComponents (fun M =>
    let N := (ModuleCat.extendScalars p ⋙ ModuleCat.restrictScalars p).obj M
    let e : N ≃+ ((tensorLeft (coeff p)).obj M) := AddEquiv.refl _
    (e.toLinearEquiv (R := A) (by
      intro r x
      induction x using TensorProduct.inductionOn with
      | tmul b m => rfl
      | add x y hx hy =>
        let a : N := x
        let b : N := y
        change e (r • (a + b)) = r • e (a + b)
        rw [smul_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hx hy)).toModuleIso) (by
    intro M N f
    rfl)

local notation "τ(" t "," n ")" => reduceCoeff t (RingHom.id _) n

private theorem unit_toTensor {B D : Type} [CommRing B] [CommRing D]
    (p : A →+* B) (q : A →+* D) (r : coeff p ⟶ coeff q)
    (hr : r (1 : B) = (1 : D)) (P : CochainComplex (ModuleCat.{0} A) ℤ) :
    scalarProjection q P ≫ (NatIso.mapHomologicalComplex (toTensor q) upZ).hom.app P =
      scalarProjection p P ≫ (NatIso.mapHomologicalComplex (toTensor p) upZ).hom.app P ≫
        (NatTrans.mapHomologicalComplex ((tensoringLeft _).map r) upZ).app P := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun z : coeff q => z ⊗ₜ[A] x) hr.symm

private theorem natural_of_epi {B D : Type} [CommRing B] [CommRing D]
    (p : A →+* B) (q : A →+* D) (r : coeff p ⟶ coeff q)
    (hr : r (1 : B) = (1 : D)) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    [Epi (scalarProjection p P)]
    (u : ((ModuleCat.extendScalars p ⋙ ModuleCat.restrictScalars p).mapHomologicalComplex upZ).obj P ⟶
      ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).mapHomologicalComplex upZ).obj P)
    (hu : scalarProjection p P ≫ u = scalarProjection q P) :
    u ≫ (NatIso.mapHomologicalComplex (toTensor q) upZ).hom.app P =
      (NatIso.mapHomologicalComplex (toTensor p) upZ).hom.app P ≫
        (NatTrans.mapHomologicalComplex ((tensoringLeft _).map r) upZ).app P := by
  rw [← cancel_epi (scalarProjection p P), ← Category.assoc, hu]
  exact unit_toTensor p q r hr P

private theorem reduce_one (t : A) (n : ℕ) :
    τ(t,n) (1 : A ⧸ Ideal.span (Set.singleton t) ^ (n+1+1)) =
      (1 : A ⧸ Ideal.span (Set.singleton t) ^ (n+1)) :=
  map_one (Ideal.Quotient.factor (S := Ideal.span (Set.singleton t) ^ (n+1+1))
    (T := Ideal.span (Set.singleton t) ^ (n+1)) (Ideal.pow_le_pow_right (Nat.le_succ _)))

private theorem quotient_natural (t : A) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hP : ∀ i, IsSMulRegular (P.X i) t) (n : ℕ) :
    let e := fun k => (NatIso.mapHomologicalComplex (toTensor modulo(t,k)) upZ).hom.app P
    quotientTransition t P hP n ≫ e n = e (n+1) ≫
      (NatTrans.mapHomologicalComplex ((tensoringLeft _).map τ(t,n)) upZ).app P := by
  obtain ⟨w, hw⟩ := scalarProjection_exact (t ^ (n+1+1)) modulo(t,n+1)
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact Ideal.span_singleton_pow _ _)
    P (fun i => (hP i).pow _)
  have : Epi (scalarProjection modulo(t,n+1) P) := hw.epi_g
  exact natural_of_epi modulo(t,n+1) modulo(t,n) τ(t,n) (reduce_one t n) P
    (quotientTransition t P hP n) (projection_transition t P hP n)

private def quotientIso (t : A) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hP : ∀ i, IsSMulRegular (P.X i) t) :
    quotientTower t P hP ⋙ (rat(A)).mapHomologicalComplex upZ ≅
      tensorTower t (RingHom.id A) P := by
  let F := (rat(A)).mapHomologicalComplex upZ
  let e := fun k => (NatIso.mapHomologicalComplex (toTensor modulo(t,k)) upZ).app P
  let u : quotientTower t P hP ⋙ F ⟶ tensorTower t (RingHom.id A) P :=
    NatTrans.ofOpSequence (fun k => F.map (e k).hom) (by
      intro n
      simp only [quotientTower, tensorTower, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
      exact (F.map_comp _ _).symm.trans ((congrArg F.map (quotient_natural t P hP n)).trans
        (F.map_comp _ _)))
  have hi (n : ℕᵒᵖ) : IsIso (u.app n) := inferInstanceAs (IsIso (F.map (e n.unop).hom))
  have := NatIso.isIso_of_isIso_app u
  exact asIso u

private def resolvedIso (t : A) {P X : CochainComplex (ModuleCat.{0} A) ℤ}
    (f : P ⟶ X) [QuasiIso f] (hp : KFlat P)
    (hc : ∀ n, IsIso ((totalDerivedExtensionScalars.{0,0,0}
      (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := ℚ) |>.comp modulo(t,n))).comparison.app X)) :
    tensorTower t (RingHom.id A) P ⋙ Q ≅ tensorTower t (RingHom.id A) X ⋙ Q := by
  let F := fun n => (tensorQ (coeff modulo(t,n))).mapHomologicalComplex upZ
  let u : tensorTower t (RingHom.id A) P ⟶ tensorTower t (RingHom.id A) X :=
    NatTrans.ofOpSequence (fun n => (F n).map f) (by
      intro n
      simp only [tensorTower, Functor.ofOpSequence_map_homOfLE_succ]
      exact (NatTrans.mapHomologicalComplex_naturality (tensorMap τ(t,n)) f).symm)
  have hi (n : ℕᵒᵖ) : IsIso ((Functor.whiskerRight u Q).app n) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_tensorQ modulo(t,n.unop) f hp (hc n.unop))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight u Q)
  exact asIso (Functor.whiskerRight u Q)

open PrincipalTorsionTower
attribute [local instance] rat_exact

/-- The whole rationalized Koszul system agrees with ordinary rational tensors
on a complex computing derived extension at each precision. A single K-flat
replacement and the scalar projections give the compatibility in precision. -/
theorem derivedTower (t : A) (ht : IsRegular t)
    (X : CochainComplex (ModuleCat.{0} A) ℤ) (K : DerivedCategory (ModuleCat.{0} A))
    (e : Q.obj X ≅ K)
    (hc : ∀ n, IsIso ((totalDerivedExtensionScalars.{0,0,0}
      (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := ℚ) |>.comp modulo(t,n))).comparison.app X)) :
    Nonempty (principalDerivedTensorSystem A t K ⋙ rationalize A ≅
      tensorTower t (RingHom.id A) X ⋙ Q) := by
  obtain ⟨P, f, hp, hflat, hf, _⟩ := KFlat.exists_kFlat_resolution X
  have hP (i : ℤ) : IsSMulRegular (P.X i) t := by
    have := hflat i
    exact Module.Flat.isSMulRegular_of_isRegular ht
  obtain ⟨a⟩ := quotientTower_iso t P hP K (asIso (Q.map f) ≪≫ e)
  let F : ModuleCat.{0} A ⥤ ModuleCat.{0} ℚ := rat(A)
  exact ⟨Functor.isoWhiskerRight a (rationalize A) ≪≫
    Functor.isoWhiskerLeft (quotientTower t P hP) F.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (quotientIso t P hP) Q ≪≫ resolvedIso t f hp hc⟩

end Derived
end Masullo.ADII.Scholze.Projectivity.GlobalRational
