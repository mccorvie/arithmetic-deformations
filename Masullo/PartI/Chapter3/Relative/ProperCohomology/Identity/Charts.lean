module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Identity.Functions

/-!
# The relative de Rham complex on charts of the identity

ADII v1, Theorem 9.3.1, p. 26. The identity has no fibre parameters.
The positive terms already vanish in the presheaf category. To identify
the degree-zero restrictions we use the pullbacks specified by
`exists_relDeRhamMap` in Sec9e.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry KaehlerDifferential

local notation "Mod₀" R:arg => (ModuleCat R : Type 1)
variable (R : Type) [CommRing R]
local notation "X" => Spec (CommRingCat.of R)
local notation "C" => Scheme.AffineEtale X

section Terms

private theorem zeroPositive (B : Type) [CommRing B] [Algebra R B] [Algebra.Etale R B]
    (n : ℕ) : IsZero ((deRhamComplex R B).X (n + 1)) := by
  have : Subsingleton Ω[B⁄R] := inferInstance
  rw [ModuleCat.isZero_iff_subsingleton]
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := B)
    (Fin.elim0 : Fin 0 → Ω[B⁄R]) (Subsingleton.elim _ _) (n + 1)
    (by rw [Nat.card_fin]; exact Nat.succ_pos n)

/-- The actual chart complex from Sec9e2 has zero positive terms on the identity. -/
theorem relChartComplex_identity_isZero (n : ℕ) :
    IsZero ((relChartComplex (𝟙 X) (relDeRham R)).X (n + 1)) := by
  apply (Functor.isZero_iff _).mpr
  intro V
  let : Algebra R V.unop.left.unop := (relStructure (𝟙 X) V.unop).hom.toAlgebra
  have : Algebra.Etale R V.unop.left.unop :=
    RingHom.etale_algebraMap.mp (identity_relStructure_etale R V.unop)
  exact zeroPositive R V.unop.left.unop n

private def singleOfZeroPositive {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]
    (K : CochainComplex D ℕ) (h : ∀ n, IsZero (K.X (n + 1))) :
    K ≅ (CochainComplex.single₀ D).obj (K.X 0) :=
  HomologicalComplex.Hom.isoOfComponents (fun
    | 0 => (HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).symm
    | n + 1 => (h n).iso (HomologicalComplex.isZero_single_obj_X
        (.up ℕ) 0 _ _ (Nat.succ_ne_zero n))) (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      exact (HomologicalComplex.isZero_single_obj_X
        (.up ℕ) 0 _ _ (Nat.succ_ne_zero i)).eq_of_tgt _ _)

/-- Concentration of the Sec9e2 chart complex, as an isomorphism of complexes
of presheaves with its own degree-zero row placed in degree zero. -/
def relChartComplex_identity_single :
    relChartComplex (𝟙 X) (relDeRham R) ≅
      (CochainComplex.single₀ _).obj ((relChartComplex (𝟙 X) (relDeRham R)).X 0) :=
  singleOfZeroPositive _ (relChartComplex_identity_isZero R)

/-- On each chart, degree zero of the Sec9e2 complex identifies with its coordinate module. -/
def relChartComplex_identity_zero (U : Cᵒᵖ) :
    (identityChartFunctions R).obj U ≅ ((relChartComplex (𝟙 X) (relDeRham R)).X 0).obj U :=
  let B := relChartRing (𝟙 X) U.unop
  ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm.restrictScalars R).toModuleIso

end Terms

section Pullbacks

variable {R} {B E : (smoothAlgebras R).FullSubcategory}

/-- The choice in Sec9e written explicitly, so that the formula for pullback
on generators is available across the module boundary. The object part is
literally that of `relDeRham`. -/
@[expose] def specifiedRelDeRham (R : Type) [CommRing R] :
    (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (Mod₀ R) ℕ where
  obj := (relDeRham R).obj
  map f := (exists_relDeRhamMap f).exists.choose
  map_id B := (exists_relDeRhamMap (𝟙 B)).unique
    (exists_relDeRhamMap (𝟙 B)).exists.choose_spec (fun _ _ _ => rfl)
  map_comp f g := by
    refine (exists_relDeRhamMap (f ≫ g)).unique (exists_relDeRhamMap (f ≫ g)).exists.choose_spec ?_
    intro n b x
    exact (congrArg (fun y => (exists_relDeRhamMap g).exists.choose.f n y)
      ((exists_relDeRhamMap f).exists.choose_spec n b x)).trans
      ((exists_relDeRhamMap g).exists.choose_spec n (f.hom.hom b) (fun i => f.hom.hom (x i)))

private theorem zero_inverse (B : Type) [CommRing B] [Algebra R B] (b : B) (x : Fin 0 → B) :
    (exteriorPower.zeroEquiv B Ω[B⁄R]).symm b =
      b • exteriorPower.ιMulti B 0 (fun i => D R B (x i)) := by
  apply (exteriorPower.zeroEquiv B Ω[B⁄R]).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

private theorem pullback_zero (f : B ⟶ E) (b : B.obj) :
    ((specifiedRelDeRham R).map f).f 0 ((exteriorPower.zeroEquiv B.obj Ω[B.obj⁄R]).symm b) =
      (exteriorPower.zeroEquiv E.obj Ω[E.obj⁄R]).symm (f.hom.hom b) := by
  let x : Fin 0 → B.obj := Fin.elim0
  rw [zero_inverse B.obj b x, zero_inverse E.obj _ (fun i => f.hom.hom (x i))]
  exact (exists_relDeRhamMap f).exists.choose_spec 0 b x

end Pullbacks

/-- Naturally in the affine chart, zero-forms with the specified pullbacks
are functions with the `relChartMap` restrictions. -/
def specifiedRelDeRhamZeroIso :
    identityChartFunctions R ≅ (relChartComplex (𝟙 X) (specifiedRelDeRham R)).X 0 :=
  NatIso.ofComponents (relChartComplex_identity_zero R) fun {U V} g => by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun b => (pullback_zero ((relChartRings (𝟙 X)).map g) b).symm

section Sheafification

local notation "res" => relRestrictCharts X R
local notation "upN" => ComplexShape.up ℕ

/-- Identification on the affine basis with the restriction of the sheaf of
functions in degree zero, as complexes and with all chart maps. -/
def specifiedRelChartComplexIso :
    relChartComplex (𝟙 X) (specifiedRelDeRham R) ≅
      ((res).mapHomologicalComplex upN).obj
        ((CochainComplex.single₀ _).obj (identityFunctionsSheaf R)) :=
  singleOfZeroPositive _ (fun n => by
    apply (Functor.isZero_iff _).mpr
    intro V
    have h := (Functor.isZero_iff _).mp (relChartComplex_identity_isZero R n) V
    exact h) ≪≫
  (CochainComplex.single₀ _).mapIso
    ((specifiedRelDeRhamZeroIso R).symm ≪≫ (identityFunctionsRestriction R).symm) ≪≫
  (HomologicalComplex.singleMapHomologicalComplex res upN 0).symm.app (identityFunctionsSheaf R)

end Sheafification

end Masullo.ADII.Scholze
