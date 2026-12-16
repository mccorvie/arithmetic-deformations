module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.ArtinSchreier
public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Cone

/-! Complete II.3.8.4.1. Compatibility with changes of finite coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory CochainComplex PrimeComparison ArtinSchreier FiniteFixed TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

variable {m n a b : ℕ}
    {K K' : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K) (ψ : K' ⟶ K')

/-- On both terms of the Frobenius fibre take the same map of scalar
cones. This includes projections (b = 1) and inclusions (a = 1). -/
@[expose] public def fixedCoefficient (h : m * b = a * n) :
    finiteFixedPoints K φ m ⟶ finiteFixedPoints K φ n :=
  fibreMap _ _ _ ((coefficientMap h).naturality φ)

/-- The fixed-point map of a comparison commutes strictly with changes
of coefficients before passage to the derived category. -/
public theorem finiteMap_comm (h : m * b = a * n) (f : K ⟶ K') (hf : φ ≫ f = f ≫ ψ) :
    fixedCoefficient φ h ≫ finiteMap φ ψ f hf n =
      finiteMap φ ψ f hf m ≫ fixedCoefficient ψ h :=
  fibre_square ((coefficientMap h).naturality φ)
    (show (reduction n).map φ ≫ (reduction n).map f =
      (reduction n).map f ≫ (reduction n).map ψ from by rw [← Functor.map_comp, hf, Functor.map_comp])
    (show (reduction m).map φ ≫ (reduction m).map f =
      (reduction m).map f ≫ (reduction m).map ψ from by rw [← Functor.map_comp, hf, Functor.map_comp])
    ((coefficientMap h).naturality ψ) ((coefficientMap h).naturality f).symm

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "F" => CommRingCat.ofHom (frobenius p e E)

/-- The finite comparisons for any chosen Čech presentation constitute
a morphism of the actual finite systems, including all coefficient maps. -/
public theorem finiteIso_natural (hb : P.IsBounded) (h : m * b = a * n) :
    FiniteFixed.lift.{u}.map (fixedCoefficient (singleGroup.map (F)) h) ≫
      (finiteIso P E L hb n).hom =
    (finiteIso P E L hb m).hom ≫
      FiniteFixed.lift.{u}.map (fixedCoefficient (cochains.map L.frob) h) := by
  have hsq := finiteMap_comm _ _ h _ (equivariant P E L hb).choose_spec.1
  have hs := congrArg FiniteFixed.lift.{u}.map hsq
  rw [Functor.map_comp, Functor.map_comp] at hs
  rw [finiteIso_hom, finiteIso_hom]
  exact hs

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
