module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import StacksFrontier.Algebra.Homology.KFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.DeRham
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Flat
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Derived scalar extension of ordinary de Rham cochains

ADIV v1, §5.4, pp. 31–32 (`subsec:p-ht`, lines 1762 and 1786–1795).
Complete, (II.3.8.3.5), p. 210 (`2:eq:p-dR-other`, lines 17427–17439).

The affine calculation before completion uses the ordinary smooth lift over
S and the Adams pullback over C. The de Rham differential is linear over
the base, so we extend its scalars over S. Smoothness makes this operation
compute the derived extension for every coefficient map S → C.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "ι" => ComplexShape.embeddingUpNat

section Flatness

variable {S : Type u} [CommRing S]

private theorem flat_extend (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (h : ∀ n, Module.Flat S (K.X n)) (i : ℤ) :
    Module.Flat S ((K.extend ι).X i) := by
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have := h n
    exact Module.Flat.of_linearEquiv (K.extendXIso ι hn).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι i (fun n hn => hi ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (K.extend ι).X i →ₗ[S] S) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

variable (S) (L : Type u) [CommRing L] [Algebra S L] [Algebra.Smooth S L]

local notation "ΩL" => KaehlerDifferential.deRhamComplex S L

private theorem flat_forms (n : ℕ) : Module.Flat S ((ΩL).X n) := by
  have : Module.Projective L (⋀[L]^n (KaehlerDifferential S L)) :=
    exteriorPower.instProjective n
  have : Module.Flat L (⋀[L]^n (KaehlerDifferential S L)) := Module.Flat.of_projective
  exact Module.Flat.trans S L (⋀[L]^n (KaehlerDifferential S L))

/-- The ordinary de Rham cochains of a smooth algebra, extended by zero in
negative degrees, are K-flat. A finite spanning family of one-forms gives
an upper bound, including when the family is empty. -/
public theorem deRhamComplex_kFlat : CochainComplex.KFlat.{u,u} ((ΩL).extend ι) := by
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := L) (M := KaehlerDifferential S L)
  have : CochainComplex.IsStrictlyLE ((ΩL).extend ι) (d : ℤ) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (ι).f n = i := ⟨i.toNat, by change (i.toNat : ℤ) = i; omega⟩
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change (n : ℤ) = i at hn
    have : Subsingleton ((ΩL).X n) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt v hv n (by rw [Nat.card_fin]; omega)
    exact ((ΩL).extendXIso ι hn).toLinearEquiv.toEquiv.subsingleton
  have : ∀ i, Module.Flat S (((ΩL).extend ι).X i) := flat_extend _ (flat_forms S L)
  exact CochainComplex.KFlat.kFlat_of_flat _ d

end Flatness

section BaseChange

variable {S C : Type u} [CommRing S] [CommRing C] (g : S →+* C)
    {L T : Type u} [CommRing L] [CommRing T] [Algebra S L] [Algebra C T]

local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "ΩT" => KaehlerDifferential.deRhamComplex C T

/-- Ordinary scalar extension of the de Rham complex for any pushout,
presented by a C-algebra equivalence. In each degree the comparison is
induced by the exterior power of the map of Kähler differentials. -/
public def deRhamCochainBaseChangeIsoOfEquiv
    (e : letI := g.toAlgebra; (C ⊗[S] L) ≃ₐ[C] T) :
    (CochainComplex.extendScalars g).obj ((ΩL).extend ι) ≅ (ΩT).extend ι := by
  letI := g.toAlgebra
  letI := ((algebraMap C T).comp g).toAlgebra
  have : IsScalarTower S C T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : L →ₐ[S] T := (e.toAlgHom.restrictScalars S).comp Algebra.TensorProduct.includeRight
  letI := j.toAlgebra
  have : IsScalarTower S L T := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Algebra.IsPushout S C L T := ⟨IsBaseChange.of_equiv e.toLinearEquiv fun _ => rfl⟩
  let ψ := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map S C L T)
  have h := KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := S) (A' := C) (B := L) (B' := T) ψ
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map S C L T))
  let E := ModuleCat.extendScalars.{u,u,u} g
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj g).left_adjoint_additive
  let w : ∀ n, E.obj ((ΩL).X n) ≅ (ΩT).X n := fun n => (h.1 n).equiv.toModuleIso
  refine (mapHomologicalComplexExtendIso E ΩL ι).symm ≪≫
    ((ι).extendFunctor _).mapIso (Hom.isoOfComponents w ?_)
  rintro n _ rfl
  change (w n).hom ≫ (ΩT).d n (n+1) = E.map ((ΩL).d n (n+1)) ≫ (w (n+1)).hom
  rw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.deRhamComplex_d]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let ω : ⋀[L]^n (KaehlerDifferential S L) := x
  change KaehlerDifferential.deRhamDifferential (A := C) (B := T) n
      ((h.1 n).equiv (1 ⊗ₜ[S] ω)) =
    (h.1 (n+1)).equiv (1 ⊗ₜ[S] KaehlerDifferential.deRhamDifferential (A := S) (B := L) n ω)
  rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul]
  exact (h.2 n ω).symm

variable [Algebra.Smooth S L]

/-- Derived scalar extension of smooth de Rham cochains along an arbitrary
ring homomorphism, with the pushout identified with a supplied C-algebra. -/
public def deRhamBaseChangeIsoOfEquiv
    (e : letI := g.toAlgebra; (C ⊗[S] L) ≃ₐ[C] T) :
    (scalarExtension g).obj (DerivedCategory.Q.obj ((ΩL).extend ι)) ≅
      DerivedCategory.Q.obj ((ΩT).extend ι) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} g
  have : IsIso (D.comparison.app ((ΩL).extend ι)) :=
    D.comparison_isIso_of_kFlat _ (deRhamComplex_kFlat S L)
  let i := asIso (D.comparison.app ((ΩL).extend ι))
  exact i ≪≫ DerivedCategory.Q.mapIso (deRhamCochainBaseChangeIsoOfEquiv g e)

variable (L) in
/-- Formation of the ordinary smooth de Rham complex commutes with derived
scalar extension along g, with the S-action on C induced by g. -/
public def deRhamBaseChangeIso :
    letI := g.toAlgebra
    (scalarExtension g).obj (DerivedCategory.Q.obj ((ΩL).extend ι)) ≅
      DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex C (C ⊗[S] L)).extend ι) := by
  letI := g.toAlgebra
  exact deRhamBaseChangeIsoOfEquiv g (L := L) AlgEquiv.refl

end BaseChange

section Chart

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (p : Nat.Primes) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "S" => B ⧸ IB
local notation "C" => B ⧸ J
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "T" => TensorProduct A₀ C R

include V in
/-- Paper: Complete §II.3.8.3. Ordinary de Rham input to the completed affine
comparison. Along any map carrying the ordinary residue map to σₚ, the
smooth lift over B/IB gives the de Rham complex of the Adams pullback
over B/J by derived scalar extension. -/
public def crystallineLift_deRhamBaseChangeIso (g : S →+* C)
    (hg : g.comp ρ = completedResidue G p) :
    letI := (ρ).toAlgebra
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (scalarExtension g).obj (DerivedCategory.Q.obj
      ((KaehlerDifferential.deRhamComplex S L).extend ι)) ≅
    DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex C T).extend ι) := by
  letI := (ρ).toAlgebra
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  letI := g.toAlgebra
  have : IsScalarTower A₀ S C :=
    IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun hg.symm a
  have : Algebra.Smooth S L := crystallineLift_smooth p V
  exact deRhamBaseChangeIsoOfEquiv g («L» := L)
    (Algebra.TensorProduct.cancelBaseChange A₀ S C C R)

end Chart

end Masullo.ADIV.PrimeComparison
