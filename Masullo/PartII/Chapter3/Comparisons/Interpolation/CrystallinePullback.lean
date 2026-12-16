module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Bounds
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Smooth.Basic

/-! The two relative Čech objects and the Frobenius square in
Complete II.3.8.2.1, p. 208, equation (II.3.8.2.4). -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Residue

variable {C L M R : Type u} [CommRing C] [CommRing L] [CommRing M] [CommRing R]
    [Algebra C R]

private theorem smooth_fibre (f : C →+* L) (h : Algebra.Smooth C R) :
    Algebra.Smooth L (fibre f R) := by
  let := f.toAlgebra
  exact (inferInstance : Algebra.Smooth L (L ⊗[C] R))

private def associate (f : C →+* L) (g : L →+* M) (R : Type u) [CommRing R] [Algebra C R] :
    letI := g.toAlgebra
    (fibre (g.comp f) R) ≃ₐ[M] M ⊗[L] (fibre f R) := by
  let := g.toAlgebra
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let : IsScalarTower C L M := IsScalarTower.of_algebraMap_eq' rfl
  exact (Algebra.TensorProduct.cancelBaseChange C L M M R).symm

end Residue

section Prism

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T]
    [DeltaRing p.val T]

private theorem family_at [IsNoetherianRing T] {H : Ideal T} (P : Prism p.val T) (hb : P.IsBounded)
    (hP : P.ideal = H) (hp : H = Ideal.span {(p.val : T)})
    (R : CommAlgCat.{u} (T ⧸ H)) (hR : Algebra.Smooth (T ⧸ H) R) :
    ∃ (s : Finset R) (D : Family p (fun i : s => i.val)),
      Algebra.adjoin (T ⧸ H) (s : Set R) = ⊤ ∧ ∀ a, Module.Flat T (D.atDeg a).ring := by
  subst H
  exact smooth_family p ⟨_, hp⟩ hb R

local notation "H" => Ideal.span {(p.val : T)}
local notation "φ" => DeltaRing.frobenius p.val T

private theorem twist_change {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    (f : C →+* T ⧸ H) (g : T ⧸ H →+* T ⧸ H)
    (hg : (Ideal.Quotient.mk H).comp φ = g.comp (Ideal.Quotient.mk H)) :
    Nonempty (Change p φ (fibre f R) (fibre (g.comp f) R)) := by
  have hi : (H).map φ = H := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact Change.of_tensor (p := p) DeltaRing.isDeltaMap_frobenius hi g
    (RingHom.congr_fun hg.symm) (fibre f R) (fibre (g.comp f) R) (associate f g R)

end Prism
end Masullo.ADIV.Interpolation.CrystallinePullback

namespace Masullo.ADIV.Interpolation

open CategoryTheory PrimeComparison TauCeti CrystallinePullback
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "pComp" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. In equation (II.3.8.2.4)
the derived p-completed coefficient Frobenius pullback on the ordinary
affine fibre agrees with the relative prismatic complex of its geometric
twist. This complex computes the derived specialization of the Adams
diagonal, as in ADIV (5.3.2). -/
theorem crystalline_frobenius_pullback_affine {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) (D : MarkedDiagram N V p) (_hD : D.IsAdamsDiagonal) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let q := Ideal.Quotient.mk IB
    let k := S ⧸ Ideal.span {(p.val : S)}
    let ρ := (Ideal.Quotient.mk (Ideal.span {(p.val : S)})).comp
      (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
    let ordinary : CommAlgCat.{u} k := letI := ρ.toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ Fk : k →+* k, (∀ x, Fk x = x ^ p.val) ∧
    let twisted : CommAlgCat.{u} k := letI := (Fk.comp ρ).toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ δ : DeltaRing p.val S, letI := δ
    let φ := DeltaRing.frobenius p.val S
    (∀ b, φ (q b) = q (completedFrobenius p N b)) ∧
      ∃ (E : RelativeCech p ordinary) (F : RelativeCech p twisted),
        Nonempty ((pComp S).obj ((scalarExtension φ).obj (affineComplex E.rings)) ≅
          affineComplex F.rings) ∧
        Nonempty (affineComplex F.rings ≅ (scalarExtension q).obj (affineComplex D.algebras)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  intro q k ρ ordinary
  let γ := crystallineBasePowers p N
  let ψ := (dividedPowerResidue_existsUnique p (Ideal.span {(p.val : S)}) γ
    (Ideal.mem_span_singleton_self _)).exists.choose
  refine ⟨ψ, crystallineBase_residue_apply p γ, ?_⟩
  intro twisted
  obtain ⟨δ, P, hb, hP, _, hq, hr⟩ := crystallineBase_prism p N γ
  refine ⟨δ, ?_⟩
  let := δ
  intro φ
  refine ⟨fun x => (hq x).symm, ?_⟩
  let := N.noetherian
  let : IsNoetherianRing B :=
    isNoetherianRing_of_ringEquiv _ (completedBaseEquiv G p).symm.toRingEquiv
  obtain ⟨F⟩ := twist_change (R := R) ρ ψ hr
  obtain ⟨s, L, hs, hL⟩ := family_at P hb hP rfl _ (smooth_fibre ρ V.smooth)
  obtain ⟨t, M, ht, _⟩ := family_at P hb hP rfl _ (smooth_fibre (ψ.comp ρ) V.smooth)
  refine ⟨L.toCech hs, M.toCech ht, ?_, adams_comparison D _hD P hb hP hq M⟩
  obtain ⟨j⟩ := F.comparison L P hb hP rfl hL M
  let Y := ((affineCochains S).obj L.rings).extend ComplexShape.embeddingUpNat
  let c := (pComp S).map ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app Y)
  have hc : IsIso c := frobenius_comparison V P hb hP hq hr L hL F
  exact ⟨(@asIso _ _ _ _ c hc) ≪≫ j⟩

end Masullo.ADIV.Interpolation
