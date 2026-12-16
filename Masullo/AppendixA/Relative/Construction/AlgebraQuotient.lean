module

public import Masullo.AppendixA.Relative.ProjectivityCore
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Coefficients

/-! Strict extension of the chain algebra along a quotient. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII.Scholze.RelFrame.Precision (gen gen_smul map_gen gen_induction)
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

variable {A B : CommRingCat.{0}} (π : A →+* B)
local notation "E" => ModuleCat.extendScalars π
local notation "U" => ModuleCat.restrictScalars π
local notation "L" => CategoryTheory.Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "D" => totalDerivedExtensionScalars π
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)

theorem gen_surj (hs : Function.Surjective π) (M : ModuleCat.{0} A) :
    Function.Surjective (gen π M) := by
  intro v
  induction v using gen_induction π M with
  | ht r x =>
    obtain ⟨s, rfl⟩ := hs r
    exact ⟨s • x, gen_smul π M s x⟩
  | ha x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

section Product
variable {M N P : ModuleCat.{0} A}

private theorem extend (K : ModuleCat.{0} A) (T : ModuleCat.{0} B)
    (g : K → T) (h : ∀ x y, g (x+y) = g x + g y) (hs : ∀ a : A, ∀ x, g (a • x) = π a • g x) :
    ∃ u : (E).obj K →ₗ[B] T, ∀ x, u (gen π K x) = g x := by
  let l : K ⟶ (U).obj T := ModuleCat.ofHom (X := K) (Y := (U).obj T)
    { toFun := g, map_add' := h, map_smul' := hs }
  let e := (ModuleCat.extendRestrictScalarsAdj π).homEquiv K T
  exact ⟨(e.symm l).hom, fun x => ConcreteCategory.congr_hom (e.apply_symm_apply l) x⟩

theorem extend_product (hs : Function.Surjective π) (b : M →ₗ[A] N →ₗ[A] P) :
    ∃ u : (E).obj M →ₗ[B] (E).obj N →ₗ[B] (E).obj P,
      ∀ x y, u (gen π M x) (gen π N y) = gen π P (b x y) := by
  have h (x : M) := extend π N ((E).obj P) (fun y => gen π P (b x y))
    (by intro y z; rw [map_add, map_add]) (by intro a y; rw [map_smul, gen_smul])
  choose v hv using h
  have hv' (x y : M) : v (x+y) = v x + v y := by
    ext z
    obtain ⟨z,rfl⟩ := gen_surj π hs N z
    rw [LinearMap.add_apply, hv, hv, hv, map_add, LinearMap.add_apply, map_add]
  have hv'' (a : A) (x : M) : v (a • x) = π a • v x := by
    ext z
    obtain ⟨z,rfl⟩ := gen_surj π hs N z
    rw [LinearMap.smul_apply, hv, hv, map_smul, LinearMap.smul_apply, gen_smul]
  obtain ⟨u, hu⟩ := extend π M (ModuleCat.of B ((E).obj N →ₗ[B] (E).obj P)) v hv' hv''
  exact ⟨u, fun x y => (congrArg (fun w : (E).obj N →ₗ[B] (E).obj P => w (gen π N y))
    (hu x)).trans (hv x y)⟩

end Product

/-- Comparison of the derived and degreewise reductions in positive levels. -/
@[expose] def ComputesLevels (X : ChainAlgebra A) : Prop :=
  ∀ I : FintypeCat.{0}, Nonempty I → IsIso ((D).comparison.app (X.level I))

variable (X : ChainAlgebra A)

theorem reduce_quasi {K T : CochainComplex (ModuleCat.{0} A) ℤ} (u : K ⟶ T)
    (hu : QuasiIso u) (hk : IsIso ((D).comparison.app K)) (ht : IsIso ((D).comparison.app T)) :
    QuasiIso ((L).map u) := by
  let F := totalDerivedExtensionScalars.{0,0,0} π
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  change IsIso (((L) ⋙ DerivedCategory.Q).map u)
  erw [← isIso_comp_left_iff (F.comparison.app K), ← F.comparison.naturality]
  rw [CategoryTheory.Functor.comp_map]
  have : IsIso (DerivedCategory.Q.map u) := inferInstance
  have : IsIso (F.comparison.app T) := ht
  have hu₁ : IsIso (F.functor.map (DerivedCategory.Q.map u)) := F.functor.map_isIso _
  exact (isIso_comp_left_iff (F.functor.map (DerivedCategory.Q.map u)) (F.comparison.app T)).mpr ht

/-- The quotient diagram. Products are obtained by extending the given
bilinear maps in the two variables. -/
@[expose] def external (hs : Function.Surjective π) (hx : ComputesLevels π X) :
    ExternalProduct B where
  level I := (L).obj (X.level I)
  rename u := (L).map (X.rename u)
  rename_id I := by rw [X.rename_id, CategoryTheory.Functor.map_id]
  rename_comp u v := by rw [X.rename_comp, Functor.map_comp]
  positive u h := reduce_quasi π (X.rename u) (X.positive u h)
    (hx _ h) (hx _ (h.map u))
  unit := gen π _ X.unit
  mul I J p q := (extend_product π hs (X.mul I J p q)).choose

theorem external_mul (hs : Function.Surjective π) (hx : ComputesLevels π X)
    (I J : FintypeCat.{0}) (p q : ℤ)
    (x : (X.level I).X p) (y : (X.level J).X q) :
    (external π X hs hx).mul I J p q (gen π _ x) (gen π _ y) =
      gen π _ (X.mul I J p q x y) :=
  (extend_product π hs (X.mul I J p q)).choose_spec x y

end Masullo.ADI.Scholze.Construction
