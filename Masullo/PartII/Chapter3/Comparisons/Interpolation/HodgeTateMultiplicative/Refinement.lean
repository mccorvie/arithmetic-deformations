module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Presentation

/-! Comparing two independently chosen presentations via a common enlargement. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I

namespace Presentation

variable {N : Normalization G} {p : Nat.Primes} {R T U : CommAlgCat.{u} (A ⧸ G.I)}
    (M : Presentation N p R) (M' : Presentation N p T)
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "W" R:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))

/-- On cohomology, the map determined by ordinary pullback of twisted
forms. It is realized by actual maps of diagonal algebras below. -/
public def map (ρ : R →ₐ[A₀] T) (n : ℕ) : M.classes n ⟶ M'.classes n :=
  letI := (completedResidue G p).toAlgebra
  (M.iso n).inv ≫ ModuleCat.ofHom ((restrict ρ n P).rTensor (L n)) ≫ (M'.iso n).hom

/-- Naturality of the Hodge–Tate morphism. -/
public theorem iso_map (ρ : R →ₐ[A₀] T) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (M.iso n).hom ≫ M.map M' ρ n =
      ModuleCat.ofHom ((restrict ρ n P).rTensor (L n)) ≫ (M'.iso n).hom := by
  let := (completedResidue G p).toAlgebra
  rw [map, Iso.hom_inv_id_assoc]

/-- Changing the presentation of a fixed ring acts via the two comparison maps. -/
public theorem map_change (M₂ : Presentation N p R) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    M.map M₂ (AlgHom.id A₀ R) n = (M.iso n).inv ≫ (M₂.iso n).hom := by
  let := (completedResidue G p).toAlgebra
  rw [map, restrict_id, LinearMap.rTensor_id]
  exact congrArg (fun a => (M.iso n).inv ≫ a) (Category.id_comp _)

/-- An identity within one presentation acts trivially. -/
public theorem map_id (n : ℕ) : M.map M (AlgHom.id A₀ R) n = 𝟙 _ := by
  let := (completedResidue G p).toAlgebra
  rw [map_change, Iso.inv_hom_id]

/-- Classes restrict transitively even when the presentations are unrelated. -/
public theorem map_comp (M'' : Presentation N p U)
    (ρ : R →ₐ[A₀] T) (σ : T →ₐ[A₀] U) (n : ℕ) :
    M.map M'' (σ.comp ρ) n = M.map M' ρ n ≫ M'.map M'' σ n := by
  let := (completedResidue G p).toAlgebra
  rw [map, map, map, restrict_comp, LinearMap.rTensor_comp,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Whenever the generators are compatible, any diagonal restriction
induces exactly this map on cohomology. -/
public theorem map_eq (ρ : R →ₐ[A₀] T)
    (hρ : ∀ v ∈ M.V.generators, ρ v ∈ M'.V.generators)
    (r : adamsPullback G R p →ₐ[C] adamsPullback G T p)
    (d : M.D.algebras ⟶ M'.D.algebras) (hd : Restricts ρ hρ r M.D M'.D d) (n : ℕ) :
    M.map M' ρ n = M.onDiagonal M' d n := by
  let := (completedResidue G p).toAlgebra
  rw [← cancel_epi (M.iso n).hom, iso_map, onDiagonal_iso M M' ρ hρ r d hd]

private theorem exists_diagonal (ρ : R →ₐ[A₀] T)
    (hρ : ∀ v ∈ M.V.generators, ρ v ∈ M'.V.generators) :
    ∃ (r : adamsPullback G R p →ₐ[C] adamsPullback G T p)
      (d : M.D.algebras ⟶ M'.D.algebras), Restricts ρ hρ r M.D M'.D d := by
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N M.V p
  obtain ⟨F', _, hF', _⟩ := resolutions_exist N M'.V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F M.D hF).exists
  obtain ⟨β, hβ⟩ := (evaluation_existsUnique F' M'.D hF').exists
  obtain ⟨r, _, d, _, _, hd, _, _⟩ :=
    evaluation_restriction ρ hρ F M.D F' M'.D hF M.hD hF' M'.hD α hα β hβ
  exact ⟨r, d, hd⟩

private theorem enlarge (ρ : R →ₐ[A₀] T) :
    ∃ Q : Presentation N p T, (∀ v ∈ M.V.generators, ρ v ∈ Q.V.generators) ∧
      ∀ v ∈ M'.V.generators, v ∈ Q.V.generators := by
  classical
  let gens := M'.V.generators ∪ M.V.generators.image ρ
  have hW : Algebra.adjoin A₀ (gens : Set T) = ⊤ := by
    apply top_unique
    rw [← M'.V.generate]
    exact Algebra.adjoin_mono fun _ hv => Finset.mem_union.mpr (Or.inl hv)
  obtain ⟨V, hv⟩ := chart_exists N M'.V.smooth gens hW
  obtain ⟨_, D, _, hD⟩ := resolutions_exist N V p
  refine ⟨⟨V, D, hD⟩, ?_, ?_⟩
  · intro v h
    change ρ v ∈ V.generators
    rw [hv]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem ρ h))
  · intro v h
    change v ∈ V.generators
    rw [hv]
    exact Finset.mem_union.mpr (Or.inl h)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. For an arbitrary map of
smooth affine algebras, a single enlargement of the target realizes restriction
in all degrees. Both arrows on the right and left of the resulting span
are induced by genuine maps of the two cosimplicial algebras, compatible
with the prescribed coordinates and markings. -/
public theorem realized (ρ : R →ₐ[A₀] T) :
    ∃ (Q : Presentation N p T)
      (h : ∀ v ∈ M.V.generators, ρ v ∈ Q.V.generators)
      (h' : ∀ v ∈ M'.V.generators, AlgHom.id A₀ T v ∈ Q.V.generators)
      (r : adamsPullback G R p →ₐ[C] adamsPullback G T p)
      (r' : adamsPullback G T p →ₐ[C] adamsPullback G T p)
      (d : M.D.algebras ⟶ Q.D.algebras) (e : M'.D.algebras ⟶ Q.D.algebras),
      Restricts ρ h r M.D Q.D d ∧ Restricts (AlgHom.id A₀ T) h' r' M'.D Q.D e ∧
      ∀ n, IsIso (M'.onDiagonal Q e n) ∧
        M.map M' ρ n ≫ M'.onDiagonal Q e n = M.onDiagonal Q d n := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨Q, h, h'⟩ := M.enlarge M' ρ
  obtain ⟨r, d, hd⟩ := M.exists_diagonal Q ρ h
  obtain ⟨r', e, he⟩ := M'.exists_diagonal Q (AlgHom.id A₀ T) h'
  refine ⟨Q, h, h', r, r', d, e, hd, he, fun n => ?_⟩
  rw [← M'.map_eq Q _ _ _ _ he, ← M.map_eq Q _ _ _ _ hd, ← map_comp]
  refine ⟨?_, rfl⟩
  rw [map_change]
  infer_instance

private theorem onDiagonal_product (d : M.D.algebras ⟶ M'.D.algebras)
    (i j : ℕ) (x : M.classes i) (y : M.classes j) :
    M.onDiagonal M' d (i+j) (M.product i j x y) =
      M'.product i j (M.onDiagonal M' d i x) (M.onDiagonal M' d j y) :=
  cup_natural (M.D.algebras ⋙ cartierFibre J) (Functor.whiskerRight d (cartierFibre J))
    (rfl : i+j = i+j) x y

/-- Arbitrary pullbacks preserve the actual Alexander–Whitney cup product.
The verification uses the two diagonal maps before passing to cohomology. -/
public theorem map_product (ρ : R →ₐ[A₀] T)
    (i j : ℕ) (x : M.classes i) (y : M.classes j) :
    M.map M' ρ (i+j) (M.product i j x y) =
      M'.product i j (M.map M' ρ i x) (M.map M' ρ j y) := by
  obtain ⟨Q, _, _, _, _, d, e, _, _, he⟩ := M.realized M' ρ
  have hi : IsIso (M'.onDiagonal Q e (i+j)) := (he _).1
  apply (ModuleCat.mono_iff_injective (M'.onDiagonal Q e (i+j))).mp inferInstance
  have h (n : ℕ) (z : M.classes n) :
      M'.onDiagonal Q e n (M.map M' ρ n z) = M.onDiagonal Q d n z :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (he n).2) z
  rw [h, onDiagonal_product, onDiagonal_product, h, h]

end Presentation
end Masullo.ADIV.PrimeComparison.HodgeTateCup
