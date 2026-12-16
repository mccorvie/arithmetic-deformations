module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFiniteIsoRegular

/-! Complete II.3.8.4.1. Finite-coefficient arc recovery in degree zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite

local notation "N" => ComplexShape.up ℕ
variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}
local notation "J" => topology p

open CochainComplex DerivedCategory HomologySequence
open PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => DerivedCategory.homologyFunctor AddCommGrpCat i
local notation "emb" => ComplexShape.embeddingUpNat

private theorem modulo {A B : CochainComplex AddCommGrpCat.{u} ℤ} (f : A ⟶ B)
    (h : IsIso ((H 0).map (Q.map f))) (m : ℕ)
    (hr : Mono (m • 𝟙 ((H 1).obj (Q.obj B)))) :
    Epi ((H 0).map (Q.map ((reduction m).map f))) := by
  have ht := mappingCone_triangle_distinguished (m • 𝟙 B)
  have hm : Mono ((H 1).map (Q.map (m • 𝟙 B))) := by
    rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  have he : Epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 B)))) :=
    (epi_homologyMap_mor₂_iff _ ht 0 1).mpr ((mono_homologyMap_mor₁_iff _ ht 0 1).mp hm)
  have e : mappingCone.inr (m • 𝟙 A) ≫ (reduction m).map f =
      f ≫ mappingCone.inr (m • 𝟙 B) :=
    (mappingCone.triangleMap (m • 𝟙 A) (m • 𝟙 B) f f (by simp)).comm₂
  have : Epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 A))) ≫
      (H 0).map (Q.map ((reduction m).map f))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, e, Q.map_comp, Functor.map_comp]
    infer_instance
  exact epi_of_epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 A)))) _

private theorem transport_iso {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (i : A ≅ C) (j : B ≅ D) (w : f ≫ j.hom = i.hom ≫ g) (h : IsIso g) : IsIso f :=
  IsIso.of_isIso_fac_right w

private theorem transport_epi {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (i : A ≅ C) (j : B ≅ D) (w : f ≫ j.hom = i.hom ≫ g) (h : Epi f) : Epi g :=
  epi_of_epi_fac w.symm

private theorem modulo_nat {A B : CochainComplex AddCommGrpCat.{u} ℕ} (f : A ⟶ B)
    (h : IsIso (homologyMap f 0)) (m : ℕ) (hr : Mono (m • 𝟙 (B.homology 1))) :
    Epi (homologyMap ((reduction m).map (extendMap f emb)) 0) := by
  have h' : IsIso (homologyMap (extendMap f emb) 0) :=
    IsIso.of_isIso_fac_right (extendHomologyIso_hom_naturality f emb (ComplexShape.embeddingUpNat_f 0))
  have h'' : IsIso ((H 0).map (Q.map (extendMap f emb))) :=
    transport_iso ((homologyFunctorFactors _ 0).app _) ((homologyFunctorFactors _ 0).app _)
      ((homologyFunctorFactors _ 0).hom.naturality (extendMap f emb)) h'
  have he := modulo (extendMap f emb) h'' m (regular_of_iso
    (((homologyFunctorFactors _ 1).app (B.extend emb)) ≪≫
      B.extendHomologyIso emb (ComplexShape.embeddingUpNat_f 1)) m hr)
  let g := (reduction m).map (extendMap f emb)
  exact transport_epi ((homologyFunctorFactors _ 0).app _) ((homologyFunctorFactors _ 0).app _)
    ((homologyFunctorFactors _ 0).hom.naturality g) he

/-- Degree-zero step towards Complete II.3.8.4.1, p. 211. The affine recovery map after derived reduction
is an isomorphism in degree zero when locally constant functions on the punctured
completions satisfy arc descent. -/
public theorem recovery_zero_iso (h : ∀ (L : Type (u+1)) [AddCommGroup L], Presheaf.IsSheaf J
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L))
    (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ) [NeZero m]
    (R : CommRingCat.{u}) :
    IsIso (homologyMap ((ArcResolution.modCoefficients m).map
      ((ArcResolution.recovery t).app R)) 0) := by
  have := recovery_zero t ht m R
  have : Epi (homologyMap ((ArcResolution.modCoefficients m).map
      ((ArcResolution.recovery t).app R)) 0) :=
    modulo_nat ((ArcResolution.recovery t).app R) (integral_iso h t ht R) m
      (regular_sections h t ht m R)
  exact isIso_of_mono_of_epi _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
