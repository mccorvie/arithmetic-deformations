module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.Exact

/-! Complete II.3.8.4.1. Exact localization away from p of abelian groups. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary

open CategoryTheory Limits LocalizedModule
universe v
variable (p : ℕ)

local notation "S" => Submonoid.powers (p : ℤ)
attribute [local instance high] OreLocalization.instModuleOfIsScalarTower

/-- The additive localization functor A ↦ A[1/p]. -/
public def invert : AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} where
  obj M := AddCommGrpCat.of (LocalizedModule (S) M)
  map {M N} f := AddCommGrpCat.ofHom (IsLocalizedModule.map (S)
    (mkLinearMap (S) M) (mkLinearMap (S) N) f.hom.toIntLinearMap).toAddMonoidHom
  map_id M := by
    ext x
    induction x using LocalizedModule.induction_on with
    | _ m s => exact IsLocalizedModule.map_LocalizedModules (S) (LinearMap.id) m s
  map_comp {M N K} f g := by
    exact congrArg (fun a : LocalizedModule (S) M →ₗ[ℤ] LocalizedModule (S) K =>
      AddCommGrpCat.ofHom a.toAddMonoidHom)
      (IsLocalizedModule.map_comp' (S) (mkLinearMap (S) M) (mkLinearMap (S) N)
        (mkLinearMap (S) K) f.hom.toIntLinearMap g.hom.toIntLinearMap)

public instance invertAdditive : (invert.{v} p).Additive where
  map_add {M N} f g :=
    congrArg (fun a : LocalizedModule (S) M →ₗ[ℤ] LocalizedModule (S) N =>
      AddCommGrpCat.ofHom a.toAddMonoidHom)
      (map_add (IsLocalizedModule.map (S) (mkLinearMap (S) M) (mkLinearMap (S) N))
        f.hom.toIntLinearMap g.hom.toIntLinearMap)

public instance invertExact : (invert.{v} p).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro A hA
  rw [ShortComplex.ab_exact_iff_function_exact] at hA ⊢
  exact LocalizedModule.map_exact (S) A.f.hom.toIntLinearMap A.g.hom.toIntLinearMap hA

/-- The localization unit on abelian groups. -/
public def unit : 𝟭 AddCommGrpCat.{v} ⟶ invert p where
  app M := AddCommGrpCat.ofHom (mkLinearMap (S) M).toAddMonoidHom
  naturality {M N} f := by
    ext x
    exact (IsLocalizedModule.map_apply (S) (mkLinearMap (S) M) (mkLinearMap (S) N)
      f.hom.toIntLinearMap x).symm

private theorem twice {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℤ C] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) [IsLocalizedModule (S) f] [IsLocalizedModule (S) g] :
    Function.Bijective (IsLocalizedModule.map (S) f g f) := by
  have eq : IsLocalizedModule.map (S) f g f = g := by
    apply IsLocalizedModule.ext (S) f (IsLocalizedModule.map_units g)
    exact IsLocalizedModule.map_comp (S) f g f
  rw [eq]
  refine ⟨(IsLocalizedModule.injective_iff_isRegular (S) g).mpr
    (fun c => IsLocalizedModule.smul_injective f c), ?_⟩
  intro z
  obtain ⟨⟨x,s⟩, hx⟩ := IsLocalizedModule.surj (S) g z
  obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)).surjective x
  refine ⟨y, IsLocalizedModule.smul_injective g s ?_⟩
  rw [Module.algebraMap_end_apply] at hy
  simp only [Submonoid.smul_def] at hx ⊢
  exact (g.map_smul (s : ℤ) y).symm.trans ((congrArg g hy).trans hx.symm)

private theorem canonical {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℤ C] (g : B →ₗ[ℤ] C) [hg : IsLocalizedModule (S) g]
    [m : Module ℤ B] (f : A →ₗ[ℤ] B) [hf : IsLocalizedModule (S) f] :
    Function.Bijective (@IsLocalizedModule.map ℤ _ (S) A B _ _ _ m f hf
      B C _ _ (AddCommGroup.toIntModule B) _ g hg f.toAddMonoidHom.toIntLinearMap) := by
  have e := Subsingleton.elim m (AddCommGroup.toIntModule B)
  subst m
  exact twice p f g

/-- The localization unit becomes invertible after localization. -/
public theorem invert_unit (A : AddCommGrpCat.{v}) :
    IsIso ((invert p).map ((unit p).app A)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (@canonical p A (LocalizedModule (S) A) _ _ _ _ _
      (mkLinearMap (S) ((invert p).obj A))
      (inferInstanceAs (IsLocalizedModule (S) (mkLinearMap (S) ((invert p).obj A))))
      _ (mkLinearMap (S) A) _)

/-- Multiplication by p on a localized group is invertible. -/
public theorem invert_scalar (A : AddCommGrpCat.{v}) :
    IsIso (p • 𝟙 ((invert p).obj A)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
    (mkLinearMap (S) A) (⟨p, Submonoid.mem_powers _⟩ : S))
  change Function.Bijective (fun x : LocalizedModule (S) A => p • x)
  convert h using 1
  funext x
  rw [Module.algebraMap_end_apply]
  exact (Nat.cast_smul_eq_nsmul ℤ p x).symm

/-- Vanishing after localization implies elementwise p-primary torsion. -/
public theorem primary_of_zero (A : AddCommGrpCat.{v}) (h : IsZero ((invert p).obj A)) (a : A) :
    ∃ n : ℕ, (p ^ n) • a = 0 := by
  have eq : mkLinearMap (S) A a = mkLinearMap (S) A 0 :=
    (AddCommGrpCat.subsingleton_of_isZero h).elim ((unit p).app A a) ((unit p).app A 0)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (S) (mkLinearMap (S) A)).mp eq
  exact ⟨n, by simpa only [Submonoid.smul_def, smul_zero, ← Nat.cast_pow, natCast_zsmul] using hn⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
