module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Exchange

/-!
# The coefficient triangle for derived reductions

For ADIV v1, Theorem 5.5.1, p. 32. We work with the cone of multiplication,
even for unbounded complexes and even in the presence of torsion. The
maps of the two-term resolutions for the inclusion and the projection
induce a distinguished triangle, natural also for endomorphisms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section

/-- The cone model of derived reduction modulo a positive integer. For
zero this still denotes the cone of zero. -/
@[expose, implicit_reducible] def reduction (m : ℕ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj K := mappingCone (m • 𝟙 K)
  map {K L} f := mappingCone.map (m • 𝟙 K) (m • 𝟙 L) f f (by simp)
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ (by simp) _ _ (by simp)

instance reductionAdditive (m : ℕ) : (reduction (C := C) m).Additive where
  map_add := by
    intro K L f g
    ext n
    simp [reduction, mappingCone.map, mappingCone.ext_from_iff _ (n + 1) n rfl]

end

variable (K : CochainComplex C ℤ) (m n k : ℕ)

/-- The inclusion and projection of the coefficient triangle are the
squares (1,n) and (m,1) on the free resolutions for m, k = mn and n.
The connecting map is the cone projection followed by the shifted inclusion. -/
@[expose] def coefficientTriangle (hk : m * n = k) : Triangle (CochainComplex C ℤ) :=
  Triangle.mk
    (mappingCone.map (m • 𝟙 K) (k • 𝟙 K) (𝟙 K) (n • 𝟙 K)
      (by rw [Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, hk, Category.id_comp]))
    (mappingCone.map (k • 𝟙 K) (n • 𝟙 K) (m • 𝟙 K) (𝟙 K)
      (by rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, hk]))
    ((mappingCone.triangle (n • 𝟙 K)).mor₃ ≫ (mappingCone.inr (m • 𝟙 K))⟦(1 : ℤ)⟧')

section

private theorem comp_distinguished [HasDerivedCategory.{w} C]
    (f g t : K ⟶ K) (h : f ≫ g = t) :
    Q.mapTriangle.obj (Triangle.mk
      (mappingCone.map f t (𝟙 K) g (by rw [h, Category.id_comp]))
      (mappingCone.map t g f (𝟙 K) (by rw [h, Category.comp_id]))
      ((mappingCone.triangle g).mor₃ ≫ (mappingCone.inr f)⟦(1 : ℤ)⟧')) ∈ distTriang _ := by
  subst t
  exact isomorphic_distinguished _
    (Qh.map_distinguished _ (HomotopyCategory.mappingConeCompTriangleh_distinguished f g)) _
    ((Functor.mapTriangleIso (quotientCompQhIso C)).symm.app (mappingConeCompTriangle f g) ≪≫
      (Functor.mapTriangleCompIso (HomotopyCategory.quotient C _) Qh).app _)

end

/-- The octahedron for multiplication by m followed by n gives a
distinguished triangle on the three derived reductions. -/
theorem coefficientTriangle_distinguished [HasDerivedCategory.{w} C] (hk : m * n = k) :
    Q.mapTriangle.obj (coefficientTriangle K m n k hk) ∈ distTriang _ := by
  exact comp_distinguished K (m • 𝟙 K) (n • 𝟙 K) (k • 𝟙 K)
    (by rw [Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, hk])

variable {K} {L : CochainComplex C ℤ}

/-- Naturality of the whole coefficient triangle, including its connecting
map. For an endomorphism this supplies the three compatible Frobenius actions. -/
@[expose] def coefficientTriangleMap (hk : m * n = k) (f : K ⟶ L) :
    coefficientTriangle K m n k hk ⟶ coefficientTriangle L m n k hk where
  hom₁ := (reduction m).map f
  hom₂ := (reduction k).map f
  hom₃ := (reduction n).map f
  comm₁ := by
    dsimp only [coefficientTriangle, Triangle.mk_mor₁, reduction]
    apply map_square <;> simp
  comm₂ := by
    dsimp only [coefficientTriangle, Triangle.mk_mor₂, reduction]
    apply map_square <;> simp
  comm₃ := by
    let h (i : ℕ) := mappingCone.triangleMap (i • 𝟙 K) (i • 𝟙 L) f f (by simp)
    have e : (mappingCone.triangle (n • 𝟙 K)).mor₃ ≫ f⟦(1 : ℤ)⟧' =
        (reduction n).map f ≫ (mappingCone.triangle (n • 𝟙 L)).mor₃ := (h n).comm₃
    have e' : mappingCone.inr (m • 𝟙 K) ≫ (reduction m).map f =
        f ≫ mappingCone.inr (m • 𝟙 L) := (h m).comm₂
    dsimp only [coefficientTriangle, Triangle.mk_mor₃, Triangle.mk_obj₁, Triangle.mk_obj₃, reduction]
    dsimp only [reduction] at e e'
    rw [Category.assoc, ← Functor.map_comp, e', Functor.map_comp, ← Category.assoc, e,
      Category.assoc]

end Masullo.ADIV.PrimeComparison.FiniteFixed
