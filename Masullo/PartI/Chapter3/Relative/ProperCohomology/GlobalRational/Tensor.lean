module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity

/-! Complete, Part I, Chapter 3.

ADII v1, (9.3.1), p. 27. Rational scalar extension along a composite
and the change of precision on generators. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "rat(" A ")" => ModuleCat.restrictScalars (algebraMap ℤ A) ⋙
  ModuleCat.extendScalars (algebraMap ℤ ℚ)
local notation "inc(" B ")" => (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[ℤ] ℚ)
local notation "right(" B ")" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight : ℚ →ₐ[ℤ] B ⊗[ℤ] ℚ)
open MonoidalCategory

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

/-- The integral coefficient module of a scalar extension. -/
@[expose] def coeff (p : A →+* B) : ModuleCat.{0} A :=
  (ModuleCat.restrictScalars p).obj (ModuleCat.of B B)

/-- First tensor by the coefficient module, then invert integers. -/
@[expose] def tensorQ (U : ModuleCat.{0} A) : ModuleCat.{0} A ⥤ ModuleCat.{0} ℚ :=
  tensorLeft U ⋙ rat(A)

instance tensorQAdditive (U : ModuleCat.{0} A) : (tensorQ U).Additive :=
  inferInstanceAs (tensorLeft U ⋙ rat(A)).Additive

/-- Change of coefficient module before rationalization. -/
@[expose] def tensorMap {U V : ModuleCat.{0} A} (r : U ⟶ V) : tensorQ U ⟶ tensorQ V :=
  Functor.whiskerRight ((tensoringLeft _).map r) (rat(A))

section Cancel

private def relabel (B : Type) [CommRing B] : coeff inc(B) ≃ₗ[B] (B ⊗[ℤ] ℚ) :=
  AddEquiv.toLinearEquiv (AddEquiv.refl _) fun b x => by
    let y : B ⊗[ℤ] ℚ := x
    change inc(B) b * y = b • y
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_def]
    rfl

local notation "inL(" Z "," B "," T ")" => (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[Z] T)

private def cancel {Z T : Type} [CommRing Z] [CommRing T] [Algebra Z B] [Algebra Z T]
    (M : ModuleCat.{0} B) (e : coeff inL(Z,B,T) ≃ₗ[B] (B ⊗[Z] T)) :
    TensorProduct B (coeff inL(Z,B,T)) M ≃+
      TensorProduct Z ((ModuleCat.restrictScalars (algebraMap Z B)).obj M)
        (ModuleCat.of Z T) :=
  letI : IsScalarTower Z B ((ModuleCat.restrictScalars (algebraMap Z B)).obj M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ((TensorProduct.congr e
      (LinearEquiv.refl B ((ModuleCat.restrictScalars (algebraMap Z B)).obj M))).trans
    ((TensorProduct.comm B (B ⊗[Z] T)
        ((ModuleCat.restrictScalars (algebraMap Z B)).obj M)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange Z B B
        ((ModuleCat.restrictScalars (algebraMap Z B)).obj M) T))).toAddEquiv

private def flip {Z : Type} [CommRing Z] (U V : ModuleCat.{0} Z) :
    (U ⊗[Z] V) ≃+ (V ⊗[Z] U) := (TensorProduct.comm Z U V).toAddEquiv

private def swapQ (M : ModuleCat.{0} B) :
    (rat(B)).obj M ≃+ (ModuleCat.extendScalars inc(B)).obj M :=
  let e : coeff (algebraMap ℤ ℚ) ≃ₗ[ℤ] ℚ := (AddEquiv.refl ℚ).toIntLinearEquiv
  (TensorProduct.congr e (LinearEquiv.refl ℤ
      ((ModuleCat.restrictScalars (algebraMap ℤ B)).obj M))).toAddEquiv.trans
    ((flip (ModuleCat.of ℤ ℚ) ((ModuleCat.restrictScalars (algebraMap ℤ B)).obj M)).trans
      (cancel (Z := ℤ) (T := ℚ) M (relabel B)).symm)

private def intChange (p : A →+* B) (M : ModuleCat.{0} A) :
    (tensorQ (coeff p)).obj M ≃+ (rat(B)).obj ((ModuleCat.extendScalars p).obj M) :=
  let u : (ModuleCat.restrictScalars (algebraMap ℤ A)).obj ((tensorLeft (coeff p)).obj M)
      ≃ₗ[ℤ] (ModuleCat.restrictScalars (algebraMap ℤ B)).obj ((ModuleCat.extendScalars p).obj M) :=
    (AddEquiv.refl _).toIntLinearEquiv
  (TensorProduct.congr (LinearEquiv.refl ℤ (coeff (algebraMap ℤ ℚ))) u).toAddEquiv

private def baseIso (p : A →+* B) (M : ModuleCat.{0} A) :
    (tensorQ (coeff p)).obj M ≅ (ModuleCat.restrictScalars right(B)).obj
      ((ModuleCat.extendScalars (inc(B).comp p)).obj M) :=
  let e : (tensorQ (coeff p)).obj M ≃+ (ModuleCat.restrictScalars right(B)).obj
      ((ModuleCat.extendScalars (inc(B).comp p)).obj M) :=
    ((intChange p M).trans (swapQ _)).trans
      ((ModuleCat.extendScalarsComp p inc(B)).app M).symm.toLinearEquiv.toAddEquiv
  (e.toLinearEquiv (map_rat_smul e)).toModuleIso

/-- Integral generators of the rationalized tensor product. -/
@[expose] def gen (U M : ModuleCat.{0} A) (b : U) (x : M) : (tensorQ U).obj M :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ ℚ)).unit.app
    ((ModuleCat.restrictScalars (algebraMap ℤ A)).obj ((tensorLeft U).obj M)) (b ⊗ₜ[A] x)

/-- Two rational linear maps agree if they agree on integral pure tensors. -/
theorem gen_ext {U M : ModuleCat.{0} A} {Y : ModuleCat.{0} ℚ}
    {f g : (tensorQ U).obj M ⟶ Y}
    (hfg : ∀ b : U, ∀ x : M, f (gen U M b x) = g (gen U M b x)) : f = g := by
  let N := (ModuleCat.restrictScalars (algebraMap ℤ A)).obj ((tensorLeft U).obj M)
  let adj := ModuleCat.extendRestrictScalarsAdj.{0,0,0} (algebraMap ℤ ℚ)
  apply (adj.homEquiv N Y).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b x => exact hfg b x
  | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add _ _ _).symm)

private def unit (p : A →+* B) (M : ModuleCat.{0} A) (x : M) :
    (ModuleCat.extendScalars p).obj M :=
  (ModuleCat.extendRestrictScalarsAdj p).unit.app M x

private theorem smul_unit (p : A →+* B) (M : ModuleCat.{0} A) (x : M) (b : B) :
    b • unit p M x = b ⊗ₜ[A,p] x := by
  exact (ModuleCat.ExtendScalars.smul_tmul p b 1 x).trans
    (congrArg (fun z : B => z ⊗ₜ[A,p] x) (mul_one b))

private theorem baseIso_gen (p : A →+* B) (M : ModuleCat.{0} A) (b : B) (x : M) :
    (baseIso p M).hom (gen (coeff p) M b x) = inc(B) b • unit (inc(B).comp p) M x := by
  let e := (ModuleCat.extendScalarsComp p inc(B)).app M
  let N := (ModuleCat.extendScalars p).obj M
  have h : e.toLinearEquiv (unit (inc(B).comp p) M x) = unit inc(B) N (unit p M x) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul p inc(B) M x
  apply e.toLinearEquiv.injective
  rw [map_smul, h]
  let y : N := b ⊗ₜ[A,p] x
  refine (e.toLinearEquiv.apply_symm_apply (unit inc(B) N y)).trans ?_
  change (ModuleCat.extendRestrictScalarsAdj inc(B)).unit.app N y =
    b • (ModuleCat.extendRestrictScalarsAdj inc(B)).unit.app N (unit p M x)
  rw [← map_smul, smul_unit]
  rfl

/-- The rational tensor functor is extension along the composite followed by
restriction along the right inclusion of the rationals. -/
def tensorIso (p : A →+* B) :
    tensorQ (coeff p) ≅ ModuleCat.extendScalars (inc(B).comp p) ⋙
      ModuleCat.restrictScalars right(B) :=
  NatIso.ofComponents (baseIso p) (by
    intro M N f
    apply gen_ext
    intro b x
    let y : B := b
    let h := (ModuleCat.extendScalars (inc(B).comp p)).map f
    change (baseIso p N).hom (gen (coeff p) N y (f x)) =
      h ((baseIso p M).hom (gen (coeff p) M y x))
    rw [baseIso_gen, baseIso_gen, map_smul]
    rfl)

/-- The square of two scalar extensions commutes on all rationalized tensors.
Only the equations on the images of the adjunction units are required. -/
theorem tensorIso_transition {p : A →+* B} {q : A →+* D}
    (r : coeff p ⟶ coeff q) (s : B ⊗[ℤ] ℚ →+* D ⊗[ℤ] ℚ)
    (hr : ∀ b : B, s (inc(B) b) = inc(D) (r b))
    {M : ModuleCat.{0} A} {W : ModuleCat.{0} (B ⊗[ℤ] ℚ)} {V : ModuleCat.{0} (D ⊗[ℤ] ℚ)}
    (u : (ModuleCat.extendScalars (inc(B).comp p)).obj M ⟶ W)
    (v : (ModuleCat.extendScalars (inc(D).comp q)).obj M ⟶ V)
    (a : W ⟶ (ModuleCat.restrictScalars s).obj V)
    (b : (ModuleCat.restrictScalars right(B)).obj W ⟶ (ModuleCat.restrictScalars right(D)).obj V)
    (hb : ∀ x : W, b x = a x)
    (h : ∀ x : M, a (u ((ModuleCat.extendRestrictScalarsAdj (inc(B).comp p)).unit.app M x)) =
      v ((ModuleCat.extendRestrictScalarsAdj (inc(D).comp q)).unit.app M x)) :
    (tensorIso p).hom.app M ≫ (ModuleCat.restrictScalars right(B)).map u ≫ b =
    (tensorMap r).app M ≫ (tensorIso q).hom.app M ≫ (ModuleCat.restrictScalars right(D)).map v := by
  apply gen_ext
  intro z x
  let z' : B := z
  let y : D := r z
  change b (u ((baseIso p M).hom (gen (coeff p) M z' x))) =
    v ((baseIso q M).hom (gen (coeff q) M y x))
  rw [hb, baseIso_gen, baseIso_gen, map_smul, map_smul, map_smul,
    ModuleCat.restrictScalars.smul_def, hr]
  exact congrArg (fun w : V => inc(D) y • w) (h x)

end Cancel
end Masullo.ADII.Scholze.Projectivity.GlobalRational
