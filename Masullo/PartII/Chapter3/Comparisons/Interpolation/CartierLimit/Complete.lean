module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Sections
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Completeness of the integral Adams complex

Each completed diagonal is complete for the extended joint ideal.
Its derived sections are therefore complete at p.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeComparison DerivedCategory
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes) [Smooth f]

local notation "B" => CompletedBase G p
local notation "P" => Ideal.span {(p.val : A)}
local notation "J" => Ideal.map (toCompletedBase G p) (P ⊔ G.I)

private theorem adams_joint (i : DiagonalChart f × SimplexCategory) :
    IsAdicComplete J ((adamsModules f N p).obj i) := by
  let V := envelopeChart f N i.1
  let Q := MvPolynomial (Fin (i.2.len + 1) × V.generators) A
  let E := N.envelope (V.toric i.2.len) (RingHom.ker (V.augmentation i.2.len))
  let c := (algebraMap Q E).comp (algebraMap A Q)
  let H := Ideal.map (algebraMap Q E) (Ideal.map (algebraMap A Q) (P ⊔ G.I))
  let C := AdicCompletion H E
  let a := (algebraMap E C).comp c
  let T := (adamsChart f N p i.1).algebras.obj i.2
  let g := (algebraMap B T).comp (toCompletedBase G p)
  let := a.toAlgebra
  let := g.toAlgebra
  let b := (adamsChart_spec f N p i.1).choose i.2
  have eg : b.toRingHom.comp a = g :=
    RingHom.ext ((adamsChart_spec f N p i.1).choose_spec.1 i.2)
  let eA : C ≃ₐ[A] T := AlgEquiv.ofCommutes b (RingHom.congr_fun eg)
  have hI : H.map (algebraMap E C) = (P ⊔ G.I).map a := by
    simp only [H, Ideal.map_map, c, a]
  have hfg : H.FG := Ideal.FG.map (Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _) _
  have : IsAdicComplete ((P ⊔ G.I).map a) C :=
    hI ▸ (IsAdicComplete.map_algebraMap_iff _ C).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete (P ⊔ G.I) C :=
    (IsAdicComplete.map_algebraMap_iff (S := C) (P ⊔ G.I) C).mp inferInstance
  have : IsAdicComplete (P ⊔ G.I) T := IsAdicComplete.of_linearEquiv (I := P ⊔ G.I) eA.toLinearEquiv
  change IsAdicComplete J T
  apply (IsAdicComplete.map_algebraMap_iff (S := T) J T).mp
  rw [Ideal.map_map]
  exact (IsAdicComplete.map_algebraMap_iff (S := T) (P ⊔ G.I) T).mpr inferInstance

/-- The derived limit of the Adams diagram is p-complete before reduction
along the Cartier ideal. -/
public theorem adams_sections_complete :
    IsDerivedComplete (Ideal.span {(p.val : B)}) (derivedRow (adamsModules f N p)) := by
  have h := derivedRow_complete (adamsModules f N p) J (adams_joint f N p)
  have hp : Ideal.span {(p.val : B)} ≤ J := by
    apply (J).span_singleton_le_iff_mem.mpr
    rw [← map_natCast (toCompletedBase G p)]
    exact Ideal.mem_map_of_mem _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact fun r hr => h r (hp hr)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
