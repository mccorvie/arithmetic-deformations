module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.ULift

/-!
# Transport of Frobenius on a coefficient system

A map inverted at the coefficient levels suffices to transport Frobenius
as an endomorphism of each coefficient triangle. In particular the
connecting map commutes with the transported actions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex

section

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ) (p : ℕ)

/-- The successive-power coefficient system before passing to fixed points. -/
@[expose] def coefficientSystem :
    PowerSystem (fun r : ℕ => (reduction (p ^ r)).obj K) where
  inclusion r := (coefficientTriangle K (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₁
  projection r := (coefficientTriangle K (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₂
  boundary r := (coefficientTriangle K (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₃

variable {K} {L : CochainComplex C ℤ}
  {D : Type*} [Category* D] [HasShift D ℤ]
  (F : CochainComplex C ℤ ⥤ D) [F.CommShift ℤ]

/-- Naturality on all three arrows, also after change of universe. -/
theorem coefficientSystem_naturality (f : K ⟶ L) (r : ℕ) :
    let S := (coefficientSystem K p).map F
    let T := (coefficientSystem L p).map F
    let g := fun i : ℕ => F.map ((reduction (p ^ i)).map f)
    S.inclusion r ≫ g (r + 1) = g 1 ≫ T.inclusion r ∧
    S.projection r ≫ g r = g (r + 1) ≫ T.projection r ∧
    S.boundary r ≫ (g 1)⟦(1 : ℤ)⟧' = g r ≫ T.boundary r := by
  let u := F.mapTriangle.map
    (coefficientTriangleMap (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ']) f)
  exact ⟨u.comm₁, u.comm₂, u.comm₃⟩

private theorem transport_square {A B X Y : D} (s : A ⟶ B) (t : X ⟶ Y)
    (a : A ⟶ X) (b : B ⟶ Y) (f : A ⟶ A) (g : B ⟶ B)
    (u : X ⟶ X) (v : Y ⟶ Y) (hb : IsIso b)
    (e : s ≫ b = a ≫ t) (ha : f ≫ a = a ≫ u) (hc : g ≫ b = b ≫ v)
    (ht : t ≫ v = u ≫ t) : s ≫ g = f ≫ s := by
  rw [← cancel_mono b, Category.assoc, hc, ← Category.assoc, e, Category.assoc,
    ht, Category.assoc, e, ← Category.assoc f, ha, Category.assoc]

/-- Transporting along a comparison which is invertible at every level
gives compatible actions on the inclusion, quotient and boundary. -/
theorem compatible_of_intertwines (f : K ⟶ L) (φ : L ⟶ L)
    (ψ : ∀ r : ℕ, F.obj ((reduction (p ^ r)).obj K) ⟶ F.obj ((reduction (p ^ r)).obj K))
    (hf : ∀ r : ℕ, IsIso (F.map ((reduction (p ^ r)).map f)))
    (hψ : ∀ r : ℕ, ψ r ≫ F.map ((reduction (p ^ r)).map f) =
      F.map ((reduction (p ^ r)).map f) ≫ F.map ((reduction (p ^ r)).map φ))
    (r : ℕ) :
    let S := (coefficientSystem K p).map F
    S.inclusion r ≫ ψ (r + 1) = ψ 1 ≫ S.inclusion r ∧
    S.projection r ≫ ψ r = ψ (r + 1) ≫ S.projection r ∧
    S.boundary r ≫ (ψ 1)⟦(1 : ℤ)⟧' = ψ r ≫ S.boundary r := by
  obtain ⟨e₁, e₂, e₃⟩ := coefficientSystem_naturality p F f r
  obtain ⟨h₁, h₂, h₃⟩ := coefficientSystem_naturality p F φ r
  have hs := congrArg (CategoryTheory.shiftFunctor D (1 : ℤ)).map (hψ 1)
  rw [Functor.map_comp, Functor.map_comp] at hs
  exact ⟨transport_square _ _ _ _ _ _ _ _ (hf _) e₁ (hψ _) (hψ _) h₁,
    transport_square _ _ _ _ _ _ _ _ (hf _) e₂ (hψ _) (hψ _) h₂,
    transport_square _ _ _ _ _ _ _ _ (by infer_instance) e₃ (hψ _) hs h₃⟩

end

section

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Limits.HasZeroObject D]
    [Pretriangulated D] {A B Z : D}

/-- Transport a fibre description while keeping the very same fibre object. -/
theorem fibre_of_intertwines (e : A ≅ B) (ψ : A ⟶ A) (φ : B ⟶ B)
    (he : ψ ≫ e.hom = e.hom ≫ φ)
    (h : ∃ (i : Z ⟶ B) (j : B ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 _ - φ) j ∈ distTriang _) :
    ∃ (i : Z ⟶ A) (j : A ⟶ Z⟦(1 : ℤ)⟧), Triangle.mk i (𝟙 _ - ψ) j ∈ distTriang _ := by
  obtain ⟨i, j, ht⟩ := h
  refine ⟨i ≫ e.inv, e.hom ≫ j, isomorphic_distinguished _ ht _
    (Triangle.isoMk _ _ (Iso.refl _) e e ?_ ?_ ?_)⟩
  · simp
  · dsimp
    rw [Preadditive.sub_comp, Category.id_comp, he, Preadditive.comp_sub, Category.comp_id]
  · simp

end

end Masullo.ADIV.PrimeComparison.FiniteFixed
