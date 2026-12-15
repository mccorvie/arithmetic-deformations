module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Localization

/-!
# Prime-power dévissage for the Laurent comparison

ADIV v1, Theorem 5.5.1 and (5.5.1), p. 32 (`thm:p-etale`, `eq:p-et`,
lines 1816–1838). Complete, Theorem II.3.8.4.1 and (II.3.8.4.4),
pp. 210–211 (`2:thm:p-etale`, `2:eq:p-etale-affine`, lines 17484–17523).

The paper cites the étale comparison for all exponents. Here we separate
out the coefficient argument on its right hand side. The shifted cone
of one minus Frobenius on the scalar cone is naturally isomorphic to
the scalar cone on the integral fibre. In particular the maps between
levels act on both terms of a resolution, including the torsion term.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace FiniteFixed

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The shifted outer cone of the affine
formula is the homotopy fibre on the derived reduction. -/
theorem finiteFixedPoints_eq (m : ℕ) :
    finiteFixedPoints K φ m = mappingCocone (𝟙 _ - (reduction m).map φ) := rfl

/-- A chain isomorphism to the other order of the two operations.
This is the scalar cone on the integral fibre used for the transition
squares in the affine-basis formula. -/
def finiteFixedPointsIso (m : ℕ) :
    finiteFixedPoints K φ m ≅ mappingCone (m • 𝟙 ((mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧)) :=
  fibreIso φ m

/-- The finite-level maps on the complexes of the affine formula. -/
@[expose] def finiteMap (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) (m : ℕ) :
    finiteFixedPoints K φ m ⟶ finiteFixedPoints L ψ m :=
  fixedMap φ ψ m f hf

/-- A morphism of fibre triangles whose first component is the finite
comparison and whose last two components are the same reduction of f. -/
@[expose] def finiteFibreTriangleMap (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) (m : ℕ) :
    mappingCocone.triangle (𝟙 _ - (reduction m).map φ) ⟶
      mappingCocone.triangle (𝟙 _ - (reduction m).map ψ) :=
  fibreTriangleMap _ _ ((reduction m).map f) (by rw [← Functor.map_comp, hf, Functor.map_comp])

/-- An equivariant quasi-isomorphism after derived reduction induces
a quasi-isomorphism on the actual finite fixed points. -/
theorem quasiIso_finiteMap_of_reduction (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ)
    (m : ℕ) (h : QuasiIso ((reduction m).map f)) : QuasiIso (finiteMap φ ψ f hf m) := by
  have e := (isIso_Q_map_iff_quasiIso _ _).mpr h
  apply (isIso_Q_map_iff_quasiIso _ _).mp
  exact isIso₁_of_isIso₂₃ (Q.mapTriangle.map (finiteFibreTriangleMap φ ψ f hf m))
    (mappingCocone_triangle_distinguished _) (mappingCocone_triangle_distinguished _) e e

/-- In cohomological terms, isomorphisms in all degrees at p for the
map on finite fixed points imply isomorphisms in all degrees at pʳ. -/
theorem isIso_homologyMap_finiteMap_pow (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ)
    (p : ℕ) (hp : ∀ i : ℤ, IsIso (HomologicalComplex.homologyMap (finiteMap φ ψ f hf p) i))
    (r : ℕ) (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap (finiteMap φ ψ f hf (p ^ r)) i) := by
  have h : QuasiIso (finiteMap φ ψ f hf p) :=
    ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hp j)⟩
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((quasiIso_fixedMap_pow φ ψ f hf p h r).quasiIsoAt i)

/-- A comparison of fixed-point cohomology at p for one equivariant
chain map suffices for all powers, after the actual termwise lift. -/
theorem isIso_finiteMap_pow (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ)
    (p : ℕ) (hp : IsIso (lift.{u}.map (finiteMap φ ψ f hf p))) (r : ℕ) :
    IsIso (lift.{u}.map (finiteMap φ ψ f hf (p ^ r))) :=
  isIso_liftedFixedMap_pow φ ψ f hf p hp r

/-- The two coefficient maps and Bockstein on the existing complexes. -/
@[expose] def system (p : ℕ) : PowerSystem (fun r => finiteFixedPoints K φ (p ^ r)) :=
  powers φ p

/-- The triangle between exponents 1, r + 1 and r in the small derived category. -/
theorem system_distinguished (p r : ℕ) :
    ((system φ p).map Q).triangle r ∈ distTriang _ :=
  fixedTriangle_distinguished φ (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])

/-- The same triangle in the universe of étale cohomology. -/
theorem liftedSystem_distinguished (p r : ℕ) :
    ((system φ p).map lift.{u}).triangle r ∈ distTriang _ :=
  powerTriangle_distinguished φ p r

/-- Naturality on the actual complexes of the affine formula. -/
theorem finiteMap_naturality (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) (m : ℕ) :
    finiteMap φ ψ f hf m ≫ (finiteFixedPointsIso ψ m).hom =
      (finiteFixedPointsIso φ m).hom ≫ (reduction m).map (fibreMap φ ψ f hf) :=
  fixedMap_naturality φ ψ m f hf

/-- The transition on the integral-fibre model in the affine-basis
comparison corresponds to the actual projection of fixed points.
The square on the resolutions is multiplication by p and the identity. -/
theorem system_projection (p r : ℕ) :
    let X := (mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧
    let a := p ^ (r + 1) • 𝟙 X
    let b := p ^ r • 𝟙 X
    ∀ e : a ≫ 𝟙 X = (p • 𝟙 X) ≫ b,
      (system φ p).projection r ≫ (finiteFixedPointsIso φ (p ^ r)).hom =
        (finiteFixedPointsIso φ (p ^ (r + 1))).hom ≫ mappingCone.map a b (p • 𝟙 X) (𝟙 X) e := by
  intro X a b e
  have e' : a ≫ 𝟙 X = (p ^ 1 • 𝟙 X) ≫ b := by rw [pow_one]; exact e
  have h : (system φ p).projection r ≫ (finiteFixedPointsIso φ (p ^ r)).hom =
      (finiteFixedPointsIso φ (p ^ (r + 1))).hom ≫ mappingCone.map a b (p ^ 1 • 𝟙 X) (𝟙 X) e' :=
    fixedTriangle_projection φ (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])
  simpa only [pow_one] using h

/-- The alternate scalar cone in the affine-basis comparison computes
the existing fixed points, after applying the precise lift of that formula. -/
def liftedConeIso (m : ℕ) :
    lift.{u}.obj (mappingCone (m • 𝟙 ((mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧))) ≅
      lift.{u}.obj (finiteFixedPoints K φ m) :=
  lift.{u}.mapIso (finiteFixedPointsIso φ m).symm

/-- In the universe of étale sections, the two models are isomorphic
compatibly with the transition squares of the affine-basis formula. -/
theorem liftedConeIso_projection (p r : ℕ) :
    let X := (mappingCone (𝟙 K - φ))⟦(-1 : ℤ)⟧
    let a := p ^ (r + 1) • 𝟙 X
    let b := p ^ r • 𝟙 X
    ∀ e : a ≫ 𝟙 X = (p • 𝟙 X) ≫ b,
      lift.{u}.map (mappingCone.map a b (p • 𝟙 X) (𝟙 X) e) ≫ (liftedConeIso φ (p ^ r)).hom =
        (liftedConeIso φ (p ^ (r + 1))).hom ≫ lift.{u}.map ((system φ p).projection r) := by
  intro X a b e
  have h : mappingCone.map a b (p • 𝟙 X) (𝟙 X) e ≫ (finiteFixedPointsIso φ (p ^ r)).inv =
      (finiteFixedPointsIso φ (p ^ (r + 1))).inv ≫ (system φ p).projection r := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (system_projection φ p r e).symm
  exact (lift.{u}.map_comp _ _).symm.trans
    ((congrArg lift.{u}.map h).trans (lift.{u}.map_comp _ _))

/-- The actual fibre triangle of (5.5.1) in the larger derived category. -/
theorem finiteFixedPoints_isFibre (m : ℕ) :
    let X := lift.{u}.obj ((reduction m).obj K)
    let F := lift.{u}.map ((reduction m).map φ)
    let Y := lift.{u}.obj (finiteFixedPoints K φ m)
    ∃ (i : Y ⟶ X) (j : X ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 X - F) j ∈ distTriang _ := by
  let T := lift.{u}.mapTriangle.obj (mappingCocone.triangle (𝟙 _ - (reduction m).map φ))
  refine ⟨T.mor₁, T.mor₃, ?_⟩
  rw [← liftedFibre_mor₂]
  exact liftedFibre_distinguished φ m

end FiniteFixed

namespace LaurentChart

open TauCeti FiniteFixed

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

/-- The fixed-point tower in precisely the universe of `affine_etale`. -/
@[expose] def fixedPointsSystem :
    PowerSystem (fun r => FiniteFixed.lift.{u}.obj (L.fixedPoints r)) :=
  (system L.laurentFrobenius p.val).map FiniteFixed.lift.{u}

/-- The successive Laurent fixed points form a distinguished triangle
in the derived category used for étale cohomology. -/
theorem fixedPointsSystem_distinguished (r : ℕ) :
    L.fixedPointsSystem.triangle r ∈ distTriang _ :=
  liftedSystem_distinguished L.laurentFrobenius p.val r

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. After the termwise universe lift the
actual target of the affine comparison is the fibre of one minus the
Laurent Frobenius on the derived reduction. -/
theorem liftedFixedPoints_isFibre (r : ℕ) :
    let S := reduction (C := AddCommGrpCat.{u}) (p.val ^ r)
    let X := FiniteFixed.lift.{u}.obj (S.obj L.laurentCochains)
    let F := FiniteFixed.lift.{u}.map (S.map L.laurentFrobenius)
    let Y := FiniteFixed.lift.{u}.obj (L.fixedPoints r)
    ∃ (i : Y ⟶ X) (j : X ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 X - F) j ∈ distTriang _ :=
  finiteFixedPoints_isFibre L.laurentFrobenius (p.val ^ r)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. With only e inverted, the action
on the lifted coefficient triangle has the same finite fixed points as
the Laurent Frobenius. This uses the localization comparison at p. -/
theorem liftedAway_isFibre (r : ℕ) :
    let X := FiniteFixed.lift.{u}.obj ((reduction (p.val ^ r)).obj L.awayCochains)
    let Y := FiniteFixed.lift.{u}.obj (L.fixedPoints r)
    ∃ (i : Y ⟶ X) (j : X ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 X - L.awayFrobenius r) j ∈ distTriang _ :=
  fibre_of_intertwines (@asIso _ _ _ _ _ (L.isIso_liftedLocalization r))
    (L.awayFrobenius r) _ (L.awayFrobenius_comm r) (L.liftedFixedPoints_isFibre r)

section

open AlgebraicGeometry

/-- Derived sections as computed in the statement of `affine_etale` when
O is terminal. The chosen resolution is a complex in nonnegative degrees. -/
@[expose] def resolvedSections {η : Scheme.{u}} (O : η.Etale)
    {F : Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}} (I : InjectiveResolution F) :
    DerivedCategory AddCommGrpCat.{u+1} :=
  let sections := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
    (evaluation _ _).obj (Opposite.op O)
  Q.obj (((sections.mapHomologicalComplex _).obj I.cocomplex).extend ComplexShape.embeddingUpNat)

/-- The lifted constant étale sheaf at a finite coefficient level. -/
@[expose] def etaleLevel (η : Scheme.{u}) (p r : ℕ) :
    Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} :=
  (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r))))

/-- Dévissage for the actual affine target of ADIV v1, Theorem 5.5.1,
p. 32. Given comparison morphisms from the resolved étale sections,
the three compatibility equations with the coefficient triangles and
invertibility at exponent one suffice. No invertibility is required of
the higher comparisons. Take η to be the spectrum obtained by inverting
p after the completed base change in `affine_etale`. -/
theorem affine_etale_of_coefficient_triangles (η : Scheme.{u})
    (I : ∀ r : ℕ, InjectiveResolution (etaleLevel η p.val r))
    (O : η.Etale) (hO : Nonempty (Limits.IsTerminal O)) :
      let X := fun r : ℕ => resolvedSections O (I r)
      ∀ c : ∀ r, X r ⟶ FiniteFixed.lift.{u}.obj (L.fixedPoints r), IsIso (c 1) →
        (∀ r : ℕ, 0 < r →
          ∃ (i : X 1 ⟶ X (r + 1)) (j : X (r + 1) ⟶ X r) (δ : X r ⟶ (X 1)⟦(1 : ℤ)⟧),
            Triangle.mk i j δ ∈ distTriang _ ∧
            i ≫ c (r + 1) = c 1 ≫ L.fixedPointsSystem.inclusion r ∧
            j ≫ c r = c (r + 1) ≫ L.fixedPointsSystem.projection r ∧
            δ ≫ (c 1)⟦(1 : ℤ)⟧' = c r ≫ L.fixedPointsSystem.boundary r) →
        ∀ r : ℕ+, ∃ (J : InjectiveResolution (etaleLevel η p.val r.val)) (P : η.Etale),
          Nonempty (Limits.IsTerminal P) ∧
          Nonempty (resolvedSections P J ≅ FiniteFixed.lift.{u}.obj (L.fixedPoints r.val)) := by
  intro X c one steps r
  have h := L.fixedPointsSystem.isIso_of_one (X := X) (fun j _ => L.fixedPointsSystem_distinguished j)
    c one steps r.val r.property
  exact ⟨I r.val, O, hO, ⟨@asIso _ _ _ _ (c r.val) h⟩⟩

end

/-- For a source in the larger universe an integral derived morphism
into the Laurent fibre induces the finite comparisons. Only the one at
p needs to be an isomorphism. -/
def fixedPointsIsoOfModP {X : DerivedCategory AddCommGrpCat.{u+1}}
    (c : X ⟶ FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - L.laurentFrobenius)))
    (one : IsIso (FiniteFixed.compare L.laurentFrobenius c p.val)) (r : ℕ) :
    (FiniteFixed.derivedReduction (p.val ^ r)).obj X ≅ FiniteFixed.lift.{u}.obj (L.fixedPoints r) :=
  @asIso _ _ _ _ (FiniteFixed.compare L.laurentFrobenius c (p.val ^ r))
    (isIso_compare_pow L.laurentFrobenius c p.val one r)

end LaurentChart

end Masullo.ADIV.PrimeComparison
