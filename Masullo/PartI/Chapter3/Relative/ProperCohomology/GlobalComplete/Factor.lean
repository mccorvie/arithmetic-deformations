module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Fibre
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.MV
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Total
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. The affine comparison with derived
extension of scalars implies that multiplication by the parameter is a
quasi-isomorphism onto the kernel of the ordinary reduction. The chosen
nonnegative model need not have regular terms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory Pretriangulated
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard extensionLinear

variable {A R : Type} [CommRing A] [CommRing R] (t : A) (π : A →+* R)
local notation "ModA" => (ModuleCat A : Type 1)
local notation "red" => ModuleCat.extendScalars π ⋙ ModuleCat.restrictScalars π
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat

section Resolution

private theorem comparison_quasiIso {K P : CochainComplex ModA ℤ}
    (p : P ⟶ K) (hP : P.KFlat) (hp : QuasiIso p)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app K)) :
    QuasiIso (((red).mapHomologicalComplex upZ).map p) := by
  let L := totalDerivedExtensionScalars.{0,0,0} π
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((Q ⋙ L.functor).map p) := L.functor.map_isIso _
  have h : QuasiIso (((ModuleCat.extendScalars π).mapHomologicalComplex upZ).map p) := by
    rw [← isIso_Q_map_iff_quasiIso]
    change IsIso ((extensionOfScalarsComplexGeneral.{0,0,0} π).map p)
    rw [← isIso_comp_left_iff (L.comparison.app P), ← L.comparison.naturality]
    rw [isIso_comp_left_iff]
    exact hc
  exact quasiIso_map_of_preservesHomology
    (((ModuleCat.extendScalars π).mapHomologicalComplex upZ).map p) (ModuleCat.restrictScalars π)

private theorem derived_factor {D : ShortComplex (CochainComplex ModA ℤ)}
    (hd : D.ShortExact) (s : D.X₂ ⟶ D.X₁) (hs : s ≫ D.f = t • 𝟙 _)
    (e : D.X₃ ≅ ((red).mapHomologicalComplex upZ).obj D.X₂)
    (he : D.g ≫ e.hom = scalarProjection π D.X₂)
    (hsur : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t}) (hr : IsRegular t)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app D.X₂)) :
    QuasiIso s := by
  obtain ⟨P, p, hP, hflat, hp, _⟩ := KFlat.exists_kFlat_resolution D.X₂
  have hreg (n : ℤ) : IsSMulRegular (P.X n) t := by
    have := hflat n
    exact Module.Flat.isSMulRegular_of_isRegular hr
  obtain ⟨w, hw⟩ := scalarProjection_exact t π hsur hk P hreg
  let C := ShortComplex.mk _ _ w
  let q := ((red).mapHomologicalComplex upZ).map p
  have hq : QuasiIso q := comparison_quasiIso π p hP hp hc
  have hn : p ≫ scalarProjection π D.X₂ = scalarProjection π P ≫ q := by
    ext i : 1
    exact (ModuleCat.extendRestrictScalarsAdj π).unit.naturality (p.f i)
  let φ : C ⟶ D :=
    { τ₁ := p ≫ s
      τ₂ := p
      τ₃ := q ≫ e.inv
      comm₁₂ := by
        change (p ≫ s) ≫ D.f = (t • 𝟙 _) ≫ p
        rw [Category.assoc, hs, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      comm₂₃ := by
        change p ≫ D.g = scalarProjection π P ≫ q ≫ e.inv
        rw [← Category.assoc, ← hn, ← he, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id] }
  have h₁ := isIso₁_of_isIso₂₃ (triangleOfSES.map hw hd φ) (triangleOfSES_distinguished hw)
    (triangleOfSES_distinguished hd) (inferInstanceAs (IsIso (Q.map p)))
    (inferInstanceAs (IsIso (Q.map (q ≫ e.inv))))
  rw [← quasiIso_iff_comp_left p, ← isIso_Q_map_iff_quasiIso]
  exact h₁

end Resolution

/-- The ordinary projection in each degree, with scalars restricted back
along the quotient. -/
@[expose] def reductionMap (K : CochainComplex ModA ℕ) :
    K ⟶ ((red).mapHomologicalComplex upN).obj K where
  f n := (ModuleCat.extendRestrictScalarsAdj π).unit.app (K.X n)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj π).unit.naturality (K.d i j)).symm

private theorem extend_projection (K : CochainComplex ModA ℕ) :
    extendMap (reductionMap π K) emb ≫ (mapHomologicalComplexExtendIso (red) K emb).hom =
      scalarProjection π (K.extend emb) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    rw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ hn]
    let η := (ModuleCat.extendRestrictScalarsAdj π).unit
    let a := K.extendXIso emb hn
    change a.hom ≫ η.app _ ≫ (red).map a.inv = η.app _
    rw [← η.naturality]
    exact a.hom_inv_id_assoc _
  · exact (K.isZero_extend_X emb i (fun n h => hi ⟨n,h⟩)).eq_of_src _ _

/-- If ordinary reduction computes derived reduction for a complex,
multiplication by the regular generator, factored through the kernel
of reduction, is a quasi-isomorphism. The kernel may be represented
by any short exact sequence with this projection. -/
theorem quasiIso_reduction_factor (hsur : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {t}) (hr : IsRegular t)
    {K L : CochainComplex ModA ℕ} (i : L ⟶ K) (s : K ⟶ L) (hs : s ≫ i = t • 𝟙 _)
    {w : i ≫ reductionMap π K = 0}
    (hd : (ShortComplex.mk i (reductionMap π K) w).ShortExact)
    (hc : IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app (K.extend emb))) :
    QuasiIso s := by
  let F := (emb).extendFunctor ModA
  have h : F.map s ≫ F.map i = t • 𝟙 _ := by
    rw [← F.map_comp, hs, F.map_smul, F.map_id]
  exact (quasiIso_extendMap_iff s emb).mp
    (derived_factor t π (extend_shortExact hd) (F.map s) h
      (mapHomologicalComplexExtendIso (red) K emb) (extend_projection π K) hsur hk hr hc)

end Masullo.ADII.Scholze.Projectivity
