module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Constants
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Choice
import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Empty
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Regular

/-!
# Mod-p Laurent fixed points and Artin–Schreier sections

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`,
`2:eq:p-etale-affine`, lines 17460–17521).

The comparison here starts on the right of (II.3.8.4.4). The strict
two-row complex uses the small étale Artin–Schreier resolution on
Spec(Lᵃ/p) in every degree, with the actual maps on global functions.
For a nonempty generic fibre, a comparison of its étale cohomology with
this total complex remains. See `affine_etale_one_iff_nonempty`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory Limits DerivedCategory Opposite ArtinSchreier FiniteFixed

attribute [local instance] HasDerivedCategory.standard
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

/-- The single-affine calculation with the actual projection, the actual
localized endomorphism, and the torsion-freeness supplied by the chart.
This identifies the two-term fixed-point model in one simplex. -/
def degreeFixedIso (hD : D.IsCechAlexander) (a : SimplexCategory) :
    let K := singleGroup.obj (L.laurent.obj a)
    let F := singleGroup.map (L.frob.app a)
    EtaleCoefficients.value ((reducedAffine p L.laurent).obj (op a)) p.val ≅
      FiniteFixed.lift.{u}.obj (finiteFixedPoints K F p.val) := by
  let S := L.laurent.obj a
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : S)})
  let Z := (reducedAffine p L.laurent).obj (op a)
  let I := EtaleCoefficients.coefficientResolution Z p.val
  let t := EtaleCoefficients.identityTerminal Z
  exact (EtaleCoefficients.modelIso I t).symm ≪≫
    affineIsoOfFrobeniusLift ((modPrime p).obj S) p.property (prime_zero p S)
      q (L.frob.app a).hom (L.laurent_prime_regular hD a)
      Ideal.Quotient.mk_surjective Ideal.mk_ker (L.frob_mod a) I _ t

/-- Paper: ADIV Equation (5.5.1), p. 32. First project the derived reduction
on the Laurent diagram to its ordinary quotient, then use the affine
identifications with sections in both rows of the shifted cone. -/
def modPEtaleMap :
    finiteFixedPoints L.laurentCochains L.laurentFrobenius p.val ⟶
      (sectionTotal p).obj L.laurent :=
  L.modPComparison ≫ (alternatingFibreIso p).hom.app L.laurent

/-- This comparison is already a quasi-isomorphism of complexes of
abelian groups before the termwise universe lift. -/
theorem quasiIso_modPEtaleMap (hD : D.IsCechAlexander) : QuasiIso L.modPEtaleMap := by
  have := L.quasiIso_modPComparison hD
  unfold modPEtaleMap
  infer_instance

/-- Strict naturality for all morphisms of the localized diagrams
intertwining the given Frobenius lifts. -/
theorem modPEtaleMap_naturality (L' : LaurentChart T D)
    (f : L.laurent ⟶ L'.laurent) (hf : L.frob ≫ f = f ≫ L'.frob) :
    finiteMap L.laurentFrobenius L'.laurentFrobenius (cochains.map f)
        (show cochains.map L.frob ≫ _ = _ ≫ cochains.map L'.frob by
          rw [← Functor.map_comp, hf, Functor.map_comp]) p.val ≫ L'.modPEtaleMap =
      L.modPEtaleMap ≫ (sectionTotal p).map f := by
  rw [modPEtaleMap, modPEtaleMap, ← Category.assoc, L.modPComparison_naturality L' f hf,
    Category.assoc, NatTrans.naturality, Category.assoc]

section Lift

/-- The chain map to the total complex formed directly from the two
rows of étale section groups, using the larger coefficient universe. -/
def etaleSectionsMap :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).obj
      (finiteFixedPoints L.laurentCochains L.laurentFrobenius p.val) ⟶
      (etaleTotal p).obj L.laurent :=
  (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).map L.modPEtaleMap ≫
    (liftedTotalIso p).hom.app L.laurent

/-- The map into the actual section groups is a quasi-isomorphism. -/
theorem quasiIso_etaleSectionsMap (hD : D.IsCechAlexander) :
    QuasiIso L.etaleSectionsMap := by
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)
  have h : QuasiIso (U.map L.modPEtaleMap) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).mpr
      (L.quasiIso_modPEtaleMap hD)
  unfold etaleSectionsMap
  infer_instance

/-- Naturality of the lifted comparison on cochains. On the right, both
rows pull back sections of the additive étale sheaf. -/
theorem etaleSectionsMap_naturality (L' : LaurentChart T D)
    (f : L.laurent ⟶ L'.laurent) (hf : L.frob ≫ f = f ≫ L'.frob) :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).map
      (finiteMap L.laurentFrobenius L'.laurentFrobenius (cochains.map f)
        (show cochains.map L.frob ≫ _ = _ ≫ cochains.map L'.frob by
          rw [← Functor.map_comp, hf, Functor.map_comp]) p.val) ≫ L'.etaleSectionsMap =
      L.etaleSectionsMap ≫ (etaleTotal p).map f := by
  have h := (liftedTotalIso p).hom.naturality f
  dsimp only [Functor.comp_map] at h
  rw [etaleSectionsMap, etaleSectionsMap, ← Category.assoc, ← Functor.map_comp,
    L.modPEtaleMap_naturality L' f hf, Functor.map_comp, Category.assoc, h, Category.assoc]

end Lift

/-- Paper: ADIV Theorem 5.5.1, p. 32. The comparison with the two-row complex
of étale sections in exactly the universe of `affine_etale`. -/
def modPEtaleIso (hD : D.IsCechAlexander) :
    FiniteFixed.lift.{u}.obj (finiteFixedPoints L.laurentCochains L.laurentFrobenius p.val) ≅
      Q.obj ((etaleTotal p).obj L.laurent) := by
  have := L.quasiIso_etaleSectionsMap hD
  exact asIso (Q.map L.etaleSectionsMap)

/-- Exponent one in the notation for the existing tower. -/
def fixedPointsOneIso (hD : D.IsCechAlexander) :
    FiniteFixed.lift.{u}.obj (L.fixedPoints 1) ≅
      Q.obj ((etaleTotal p).obj L.laurent) := by
  change FiniteFixed.lift.{u}.obj
    (finiteFixedPoints L.laurentCochains L.laurentFrobenius (p.val ^ 1)) ≅ _
  rw [pow_one]
  exact L.modPEtaleIso hD

/-- The augmentation from ordinary cochains of sections of the constant
sheaves into the derived fixed points. The isomorphism above uses both
rows, allowing nonzero first étale cohomology on the individual affines. -/
def constantSectionsToFixed (hD : D.IsCechAlexander) :
    Q.obj ((constantCochains p).obj L.laurent) ⟶ FiniteFixed.lift.{u}.obj (L.fixedPoints 1) :=
  Q.map ((constantCochainsToTotal p).app L.laurent) ≫ (L.fixedPointsOneIso hD).inv

/-- Paper: ADIV Theorem 5.5.1, p. 32. The remaining assertion at exponent
one is precisely a comparison from the small étale sections on
Spec(T[1/p]) to the Artin–Schreier total complex on the simplicial
characteristic-p affines. The two schemes have different constructions. -/
theorem affine_etale_one_iff (hD : D.IsCechAlexander) :
    let η := EtaleCoefficients.genericFibre T R
    (∃ (I : InjectiveResolution (EtaleCoefficients.coefficients η (p.val ^ 1))) (O : η.Etale),
      Nonempty (IsTerminal O) ∧
        Nonempty (EtaleCoefficients.model I O ≅ FiniteFixed.lift.{u}.obj (L.fixedPoints 1))) ↔
    Nonempty (EtaleCoefficients.value η p.val ≅
      Q.obj ((etaleTotal p).obj L.laurent)) := by
  intro η
  rw [EtaleCoefficients.model_iff, pow_one]
  exact ⟨fun ⟨e⟩ => ⟨e ≪≫ L.fixedPointsOneIso hD⟩,
    fun ⟨e⟩ => ⟨e ≪≫ (L.fixedPointsOneIso hD).symm⟩⟩

/-- One explicit target suffices for the remaining comparison, namely
the diagram built from the joint completions of ordinary tensor products.
The isomorphism uses the canonical change of chart, which intertwines
the integral Frobenius lifts by `localizedIso_frob`. -/
def completedEtaleIso (hD : D.IsCechAlexander) :
    FiniteFixed.lift.{u}.obj (L.fixedPoints 1) ≅
      Q.obj ((etaleTotal p).obj (T.laurentChart D hD).laurent) :=
  L.fixedPointsOneIso hD ≪≫
    Q.mapIso ((etaleTotal p).mapIso (L.localizedIso (T.laurentChart D hD) hD))

section Generic

open AlgebraicGeometry

private theorem away_unit (W : Type u) [CommRing W] (p : ℕ) :
    IsUnit (p : Γ(Spec (CommRingCat.of (Localization.Away (p : W))), ⊤)) := by
  let Z := Localization.Away (p : W)
  let f := (Scheme.ΓSpecIso (CommRingCat.of Z)).inv.hom
  have h : IsUnit (algebraMap W Z (p : W)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_natCast] at h
  exact (map_natCast f p) ▸ h.map f

/-- The global functions on the generic fibre invert p. -/
theorem genericFibre_prime_unit (T : PerfectTarget p N B') (R : Type u)
    [CommRing R] [Algebra (A ⧸ G.I) R] :
    IsUnit (p.val : Γ(EtaleCoefficients.genericFibre T R, ⊤)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := T.delta
  let C₁ := B' ⧸ T.prism.ideal
  let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
  let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R _ _ p
  let : Algebra C₀ C₁ := T.residue.toAlgebra
  let base := TensorProduct C₀ C₁ Y
  exact away_unit (AdicCompletion (Ideal.span {(p.val : base)}) base) p.val

/-- No nonempty scheme can map to both the generic fibre and a
characteristic-p simplex. A comparison between their étale sections
therefore needs more than an identification of schemes. -/
theorem genericFibre_disjoint (a : SimplexCategory) {Z : Scheme.{u}}
    (f : Z ⟶ EtaleCoefficients.genericFibre T R)
    (g : Z ⟶ (reducedAffine p L.laurent).obj (op a)) : IsEmpty Z := by
  have hu : IsUnit (p.val : Γ(Z, ⊤)) := by
    rw [← map_natCast f.appTop.hom]
    exact (genericFibre_prime_unit T R).map _
  have hz : (p.val : Γ((reducedAffine p L.laurent).obj (op a), ⊤)) = 0 :=
    prime_zero_functions p (L.laurent.obj a)
  have he : (p.val : Γ(Z, ⊤)) = 0 := by
    rw [← map_natCast g.appTop.hom, hz, map_zero]
  obtain ⟨z, h⟩ := isUnit_iff_exists_inv.mp hu
  rw [he, zero_mul] at h
  exact Stacks.ArtinSchreier.isEmpty_of_zero_eq_one Z h

/-- Paper: ADIV Theorem 5.5.1, p. 32. At exponent one the formula for all
choices of pushout and localization reduces to a single comparison
for the explicit completed tensor diagram in the nonempty case. -/
theorem affine_etale_one_iff_nonempty (T : PerfectTarget p N B') (D : MarkedDiagram N V p)
    (hD : D.IsCechAlexander) :
    let η := EtaleCoefficients.genericFibre T R
    (∀ M : LaurentChart T D,
      ∃ (I : InjectiveResolution (EtaleCoefficients.coefficients η (p.val ^ 1))) (O : η.Etale),
        Nonempty (IsTerminal O) ∧
          Nonempty (EtaleCoefficients.model I O ≅ FiniteFixed.lift.{u}.obj (M.fixedPoints 1))) ↔
    (Nonempty η → Nonempty (EtaleCoefficients.value η p.val ≅
      Q.obj ((etaleTotal p).obj (T.laurentChart D hD).laurent))) := by
  intro η
  constructor
  · exact fun h _ => ((T.laurentChart D hD).affine_etale_one_iff hD).mp (h _)
  · intro h M
    rcases isEmpty_or_nonempty η with he | he
    · exact M.affine_etale_of_empty hD he 1
    · obtain ⟨i⟩ := h he
      rw [EtaleCoefficients.model_iff, pow_one]
      exact ⟨i ≪≫ (M.completedEtaleIso hD).symm⟩

end Generic

end Masullo.ADIV.PrimeComparison.LaurentChart
