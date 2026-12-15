module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Fibre

/-!
# The coefficient triangle on Frobenius fixed points

For ADIV v1, Theorem 5.5.1, p. 32, the first two arrows are maps of
fibres induced by the coefficient maps. Interchanging the cones identifies
this triangle with the coefficient triangle of the integral fibre, and
in particular fixes the connecting morphism.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory

attribute [local implicit_reducible] mappingCocone coefficientTriangle coefficientTriangleMap

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ} (φ : K ⟶ K) (ψ : L ⟶ L)

/-- The map on finite fixed points of an equivariant comparison. -/
@[expose, implicit_reducible] def fixedMap (m : ℕ) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    mappingCocone (𝟙 _ - (reduction m).map φ) ⟶ mappingCocone (𝟙 _ - (reduction m).map ψ) :=
  fibreMap _ _ ((reduction m).map f) (by rw [← Functor.map_comp, hf, Functor.map_comp])

/-- Fixed points of a comparison are identified with the reduction of
the comparison of integral fibres. -/
theorem fixedMap_naturality (m : ℕ) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    fixedMap φ ψ m f hf ≫ (fibreIso ψ m).hom =
      (fibreIso φ m).hom ≫ (reduction m).map (fibreMap φ ψ f hf) :=
  fibreIso_naturality φ ψ m m f f (by simp) hf hf

/-- The comparison induced by the identity map. -/
theorem fixedMap_id (m : ℕ) : fixedMap φ φ m (𝟙 K) (by simp) = 𝟙 _ := by
  rw [← cancel_mono (fibreIso φ m).hom, fixedMap_naturality, fibreMap_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Functoriality of finite fixed points under equivariant composition. -/
theorem fixedMap_comp {P : CochainComplex C ℤ} (χ : P ⟶ P) (m : ℕ) (f : K ⟶ L) (g : L ⟶ P)
    (hf : φ ≫ f = f ≫ ψ) (hg : ψ ≫ g = g ≫ χ) :
    fixedMap φ χ m (f ≫ g) (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) =
      fixedMap φ ψ m f hf ≫ fixedMap ψ χ m g hg := by
  rw [← cancel_mono (fibreIso χ m).hom, fixedMap_naturality, Category.assoc,
    fixedMap_naturality, ← Category.assoc, fixedMap_naturality, Category.assoc,
    fibreMap_comp φ ψ f χ g hf hg, Functor.map_comp]

variable (m n k : ℕ)

/-- The triangle of finite fixed points for m, k = mn, n. The first
two arrows are induced by the inclusion and quotient on coefficients. -/
@[expose, implicit_reducible] def fixedTriangle (hk : m * n = k) :
    Triangle (CochainComplex C ℤ) :=
  let S := coefficientTriangle K m n k hk
  let F := coefficientTriangleMap m n k hk φ
  let T := coefficientTriangle (mappingCocone (𝟙 K - φ)) m n k hk
  Triangle.mk
    (X := mappingCocone (𝟙 _ - (reduction m).map φ))
    (Y := mappingCocone (𝟙 _ - (reduction k).map φ))
    (Z := mappingCocone (𝟙 _ - (reduction n).map φ))
    (fibreMap ((reduction m).map φ) ((reduction k).map φ) S.mor₁ F.comm₁.symm)
    (fibreMap ((reduction k).map φ) ((reduction n).map φ) S.mor₂ F.comm₂.symm)
    ((fibreIso φ n).hom ≫ T.mor₃ ≫ (fibreIso φ m).inv⟦(1 : ℤ)⟧')

section

private theorem cone_map_congr {X : CochainComplex C ℤ} (s t a b a' b' : X ⟶ X)
    (e : s ≫ b = a ≫ t) (e' : s ≫ b' = a' ≫ t) (ha : a = a') (hb : b = b') :
    mappingCone.map s t a b e = mappingCone.map s t a' b' e' := by
  subst a b
  rfl

private theorem fixedTriangle_comm₁ (hk : m * n = k) :
    (fixedTriangle φ m n k hk).mor₁ ≫ (fibreIso φ k).hom =
      (fibreIso φ m).hom ≫ (coefficientTriangle (mappingCocone (𝟙 K - φ)) m n k hk).mor₁ := by
  have e : (m • 𝟙 K) ≫ (n • 𝟙 K) = 𝟙 K ≫ (k • 𝟙 K) := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, hk, Category.id_comp]
  refine (fibreIso_naturality φ φ m k (𝟙 K) (n • 𝟙 K) e (by simp) (by simp)).trans ?_
  apply congrArg ((fibreIso φ m).hom ≫ ·)
  dsimp only [coefficientTriangle, Triangle.mk_mor₁, Triangle.mk_mor₂]
  exact cone_map_congr _ _ _ _ _ _ _ _ (fibreMap_id φ) (fibreMap_nsmul φ n)

/-- The projection on finite fibres is the map of scalar cones
induced by the square (m,1) on the integral fibre. -/
theorem fixedTriangle_projection (hk : m * n = k) :
    (fixedTriangle φ m n k hk).mor₂ ≫ (fibreIso φ n).hom =
      (fibreIso φ k).hom ≫ (coefficientTriangle (mappingCocone (𝟙 K - φ)) m n k hk).mor₂ := by
  have e : (k • 𝟙 K) ≫ 𝟙 K = (m • 𝟙 K) ≫ (n • 𝟙 K) := by
    rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, hk]
  refine (fibreIso_naturality φ φ k n (m • 𝟙 K) (𝟙 K) e (by simp) (by simp)).trans ?_
  apply congrArg ((fibreIso φ k).hom ≫ ·)
  dsimp only [coefficientTriangle, Triangle.mk_mor₁, Triangle.mk_mor₂]
  exact cone_map_congr _ _ _ _ _ _ _ _ (fibreMap_nsmul φ m) (fibreMap_id φ)

end

/-- The whole triangle is isomorphic to the coefficient triangle of
the integral fibre. -/
def fixedTriangleIso (hk : m * n = k) :
    fixedTriangle φ m n k hk ≅ coefficientTriangle (mappingCocone (𝟙 K - φ)) m n k hk :=
  Triangle.isoMk _ _ (fibreIso φ m) (fibreIso φ k) (fibreIso φ n)
    (fixedTriangle_comm₁ φ m n k hk) (fixedTriangle_projection φ m n k hk) (by
      dsimp only [fixedTriangle, Triangle.mk_mor₃]
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id])

/-- The coefficient triangle on finite Frobenius fixed points is
distinguished without any regularity hypothesis on multiplication. -/
theorem fixedTriangle_distinguished [HasDerivedCategory.{w} C] (hk : m * n = k) :
    Q.mapTriangle.obj (fixedTriangle φ m n k hk) ∈ distTriang _ :=
  isomorphic_distinguished _ (coefficientTriangle_distinguished _ m n k hk) _
    (Q.mapTriangle.mapIso (fixedTriangleIso φ m n k hk))

section

private theorem transport {T U S V : Triangle (CochainComplex C ℤ)}
    (e : T ≅ S) (e' : U ≅ V) (g : S ⟶ V)
    (a : T.obj₁ ⟶ U.obj₁) (b : T.obj₂ ⟶ U.obj₂) (c : T.obj₃ ⟶ U.obj₃)
    (ha : a ≫ e'.hom.hom₁ = e.hom.hom₁ ≫ g.hom₁)
    (hb : b ≫ e'.hom.hom₂ = e.hom.hom₂ ≫ g.hom₂)
    (hc : c ≫ e'.hom.hom₃ = e.hom.hom₃ ≫ g.hom₃) :
    T.mor₁ ≫ b = a ≫ U.mor₁ ∧ T.mor₂ ≫ c = b ≫ U.mor₂ ∧
      T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ U.mor₃ := by
  let q := e.hom ≫ g ≫ e'.inv
  have h₁ : q.hom₁ = a := by
    dsimp only [q]
    rw [comp_hom₁, comp_hom₁, ← Category.assoc, ← ha,
      Category.assoc, Iso.hom_inv_id_triangle_hom₁, Category.comp_id]
  have h₂ : q.hom₂ = b := by
    dsimp only [q]
    rw [comp_hom₂, comp_hom₂, ← Category.assoc, ← hb,
      Category.assoc, Iso.hom_inv_id_triangle_hom₂, Category.comp_id]
  have h₃ : q.hom₃ = c := by
    dsimp only [q]
    rw [comp_hom₃, comp_hom₃, ← Category.assoc, ← hc,
      Category.assoc, Iso.hom_inv_id_triangle_hom₃, Category.comp_id]
  rw [← h₁, ← h₂, ← h₃]
  exact ⟨q.comm₁, q.comm₂, q.comm₃⟩

private theorem fixedTriangle_comm (hk : m * n = k) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    let T := fixedTriangle φ m n k hk
    let U := fixedTriangle ψ m n k hk
    T.mor₁ ≫ fixedMap φ ψ k f hf = fixedMap φ ψ m f hf ≫ U.mor₁ ∧
    T.mor₂ ≫ fixedMap φ ψ n f hf = fixedMap φ ψ k f hf ≫ U.mor₂ ∧
    T.mor₃ ≫ (fixedMap φ ψ m f hf)⟦(1 : ℤ)⟧' = fixedMap φ ψ n f hf ≫ U.mor₃ :=
  transport (fixedTriangleIso φ m n k hk) (fixedTriangleIso ψ m n k hk)
    (coefficientTriangleMap m n k hk (fibreMap φ ψ f hf))
    (fixedMap φ ψ m f hf) (fixedMap φ ψ k f hf) (fixedMap φ ψ n f hf)
    (fixedMap_naturality φ ψ m f hf) (fixedMap_naturality φ ψ k f hf)
    (fixedMap_naturality φ ψ n f hf)

end

/-- An equivariant map gives a morphism of the fixed-point coefficient
triangles with the actual finite-level comparisons as its three components. -/
@[expose] def fixedTriangleMap (hk : m * n = k) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    fixedTriangle φ m n k hk ⟶ fixedTriangle ψ m n k hk where
  hom₁ := fixedMap φ ψ m f hf
  hom₂ := fixedMap φ ψ k f hf
  hom₃ := fixedMap φ ψ n f hf
  comm₁ := by exact (fixedTriangle_comm φ ψ m n k hk f hf).1
  comm₂ := by exact (fixedTriangle_comm φ ψ m n k hk f hf).2.1
  comm₃ := by exact (fixedTriangle_comm φ ψ m n k hk f hf).2.2

end Masullo.ADIV.PrimeComparison.FiniteFixed
