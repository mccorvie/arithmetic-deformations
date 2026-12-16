module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Reduction
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Regular

/-!
# From the Laurent fixed points to the Artin–Schreier fibre

ADIV v1, Theorem 5.5.1, p. 32 (`eq:p-et`, lines 1816–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

We use the map of cones itself so that the comparison commutes with maps
between diagrams, including before localization at quasi-isomorphisms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CochainComplex FiniteFixed DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ArtinSchreier

section

variable {J : Type*} [Category* J] {C : Type*} [Category* C] [Abelian C]
    (P : J ⥤ CochainComplex C ℤ) (φ : P ⟶ P)

/-- Strict fibres of one minus an endomorphism of a diagram of complexes. -/
@[expose] def fibres : J ⥤ CochainComplex C ℤ where
  obj j := mappingCocone (𝟙 _ - φ.app j)
  map {i j} f := fibreMap (φ.app i) (φ.app j) (P.map f) (φ.naturality f).symm
  map_id i := by
    rw [← fibreMap_id (φ.app i)]
    congr 1
    exact P.map_id i
  map_comp {i j k} f g := by
    rw [← fibreMap_comp]
    congr 1
    exact P.map_comp f g

end

section

variable {C : Type*} [Category* C] [Abelian C]
    {K L M N : CochainComplex C ℤ} {φ : K ⟶ K} {ψ : L ⟶ L} {χ : M ⟶ M} {ω : N ⟶ N}
    {a : K ⟶ L} {b : L ⟶ N} {c : K ⟶ M} {d : M ⟶ N}

/-- A strictly commutative square of equivariant cochain maps induces
a strictly commutative square of the shifted cones. -/
theorem fibre_square (ha : φ ≫ a = a ≫ ψ) (hb : ψ ≫ b = b ≫ ω)
    (hc : φ ≫ c = c ≫ χ) (hd : χ ≫ d = d ≫ ω) (h : a ≫ b = c ≫ d) :
    fibreMap φ ψ a ha ≫ fibreMap ψ ω b hb = fibreMap φ χ c hc ≫ fibreMap χ ω d hd := by
  rw [← fibreMap_comp, ← fibreMap_comp]
  congr 1

private theorem fibre_quasiIso (ha : φ ≫ a = a ≫ ψ) (h : QuasiIso a) :
    QuasiIso (fibreMap φ ψ a ha) := by
  open CategoryTheory.Pretriangulated in
    have e := (isIso_Q_map_iff_quasiIso _ _).mpr h
    apply (isIso_Q_map_iff_quasiIso _ _).mp
    exact isIso₁_of_isIso₂₃ (Q.mapTriangle.map (fibreTriangleMap φ ψ a ha))
      (mappingCocone_triangle_distinguished _) (mappingCocone_triangle_distinguished _) e e

end

variable (p : Nat.Primes)

/-- The strict Artin–Schreier total complex of a diagram reduced modulo p.
Its differential between the two alternating coface complexes is 1 − F. -/
@[expose] def alternatingFibre :
    CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  fibres (reduced p ⋙ cochains)
    { app := powerMap p
      naturality := fun _ _ f => (powerMap_naturality p f).symm }

section

variable {X Y : CosimplicialObject CommRingCat.{u}} (φ : X ⟶ X)

/-- Frobenius equivariance of the scalar cone projection. -/
theorem project_comm (hφ : (reduced p).map φ = power p X) :
    (reduction p.val).map (cochains.map φ) ≫ (project p).app X =
      (project p).app X ≫ powerMap p X := by
  rw [powerMap, ← hφ]
  exact (project p).naturality φ

/-- The chain comparison for any cosimplicial Frobenius lift. -/
@[expose] def fixedToFibre (hφ : (reduced p).map φ = power p X) :
    finiteFixedPoints (cochains.obj X) (cochains.map φ) p.val ⟶ (alternatingFibre p).obj X :=
  fibreMap _ _ _ (project_comm p φ hφ)

/-- Quasi-isomorphism of the double cone with the characteristic-p fibre. -/
theorem quasiIso_fixedToFibre (hφ : (reduced p).map φ = power p X)
    (h : ∀ a, IsLeftRegular (p.val : X.obj a)) :
    QuasiIso (fixedToFibre p φ hφ) :=
  fibre_quasiIso (project_comm p φ hφ) (quasiIso_project p X h)

/-- Naturality with respect to any Frobenius-equivariant map of diagrams. -/
theorem fixedToFibre_naturality (hφ : (reduced p).map φ = power p X)
    (ψ : Y ⟶ Y) (hψ : (reduced p).map ψ = power p Y)
    (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ) :
    finiteMap (cochains.map φ) (cochains.map ψ) (cochains.map f)
        (by rw [← Functor.map_comp, hf, Functor.map_comp]) p.val ≫ fixedToFibre p ψ hψ =
      fixedToFibre p φ hφ ≫ (alternatingFibre p).map f := by
  have h : (reduction p.val).map (cochains.map φ) ≫ (reduction p.val).map (cochains.map f) =
      (reduction p.val).map (cochains.map f) ≫ (reduction p.val).map (cochains.map ψ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hf]
  exact fibre_square h (project_comm p ψ hψ) (project_comm p φ hφ)
    (powerMap_naturality p f) ((project p).naturality f)

end

end ArtinSchreier

namespace LaurentChart

open ArtinSchreier

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

/-- Paper: ADIV Theorem 5.5.1, p. 32. The chosen Frobenius on the entire
localization induces absolute Frobenius on the quotient diagram. -/
theorem reduced_frob : (reduced p).map L.frob = power p L.laurent := by
  refine NatTrans.ext (funext fun a => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {(p.val : L.laurent.obj a)}) x
  exact L.frob_mod a z

/-- The natural projection from the actual derived reduction, with
the Laurent Frobenius on the source and absolute Frobenius on the target. -/
theorem project_laurentFrobenius :
    (reduction p.val).map L.laurentFrobenius ≫ (project p).app L.laurent =
      (project p).app L.laurent ≫ powerMap p L.laurent :=
  project_comm p L.frob L.reduced_frob

/-- Derived and ordinary reduction agree on these alternating cochains. -/
theorem quasiIso_project_laurent (hD : D.IsCechAlexander) :
    QuasiIso ((project p).app L.laurent) :=
  quasiIso_project p L.laurent (L.laurent_prime_regular hD)

/-- Paper: ADIV Equation (5.5.1), p. 32. The map at modulus p on exactly the
two cones used by `affine_etale`. -/
@[expose] def modPComparison :
    finiteFixedPoints L.laurentCochains L.laurentFrobenius p.val ⟶
      (alternatingFibre p).obj L.laurent :=
  fixedToFibre p L.frob L.reduced_frob

/-- The Laurent fixed points at modulus p compute the shifted cone of
1 − F on the alternating complex of the degreewise reductions. -/
theorem quasiIso_modPComparison (hD : D.IsCechAlexander) : QuasiIso L.modPComparison :=
  quasiIso_fixedToFibre p L.frob L.reduced_frob (L.laurent_prime_regular hD)

/-- Equivariant maps of Laurent diagrams give commuting squares of
the actual mod-p comparisons. The general diagram version also allows
different bases for the source and target. -/
theorem modPComparison_naturality (L' : LaurentChart T D)
    (f : L.laurent ⟶ L'.laurent) (hf : L.frob ≫ f = f ≫ L'.frob) :
    finiteMap L.laurentFrobenius L'.laurentFrobenius (cochains.map f)
        (show cochains.map L.frob ≫ _ = _ ≫ cochains.map L'.frob by
          rw [← Functor.map_comp, hf, Functor.map_comp]) p.val ≫ L'.modPComparison =
      L.modPComparison ≫ (alternatingFibre p).map f :=
  fixedToFibre_naturality p L.frob L.reduced_frob L'.frob L'.reduced_frob f hf

end LaurentChart

end Masullo.ADIV.PrimeComparison
