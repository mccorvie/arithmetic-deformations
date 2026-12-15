module

public import Masullo.PartI.Chapter1.DoubleComplex.NormalizedComplex
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Finite diagonal sums in the first quadrant. A map on the images of
the bidegrees under additive functors totalizes on the images of the
original total complex, with the tensor signs of (I.1.7.1.3). -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Limits HomologicalComplex₂ Preadditive
attribute [local instance] ToricPresentation.affineTensorSigns

variable {A B : Type} [CommRing A] [CommRing B]
  (F G : ModuleCat.{0} A ⥤ ModuleCat.{0} B) [F.Additive] [G.Additive]

section Sums

private theorem finite_sum {ι : Type} [Finite ι] (X : ι → ModuleCat.{0} A)
    {Y : ModuleCat.{0} B} (u : ∀ i, F.obj (X i) ⟶ Y) :
    ∃! f : F.obj (∐ X) ⟶ Y, ∀ i, F.map (Sigma.ι X i) ≫ f = u i := by
  let s : Cocone (Discrete.functor X ⋙ F) :=
    { pt := Y
      ι := Discrete.natTrans (fun i => u i.as) }
  let h := isColimitOfPreserves F (colimit.isColimit (Discrete.functor X))
  refine ⟨h.desc s, fun i => h.fac s ⟨i⟩, fun g hg => ?_⟩
  exact h.uniq s g (fun i => hg i.as)

local notation "π₊" => ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)

private theorem finite_diagonal (n : ℕ) : Finite (π₊ ⁻¹' ({n} : Set ℕ)) := by
  let I := π₊ ⁻¹' ({n} : Set ℕ)
  have hsum (i : I) : i.val.1 + i.val.2 = n := i.property
  let f : I → Fin (n+1) := fun i => ⟨i.val.1, by have := hsum i; omega⟩
  apply Finite.of_injective f
  intro i j hij
  have h₁ : i.val.1 = j.val.1 := congrArg Fin.val hij
  exact Subtype.ext (Prod.ext h₁ (by have := hsum i; have := hsum j; omega))

variable (K : HomologicalComplex₂ (ModuleCat.{0} A) (.up ℕ) (.up ℕ))

private theorem diagonal_desc (n : ℕ) {Y : ModuleCat.{0} B}
    (u : ∀ a b, a + b = n → (F.obj ((K.X a).X b) ⟶ Y)) :
    ∃! f : F.obj ((K.total (.up ℕ)).X n) ⟶ Y,
      ∀ a b (h : a+b = n), F.map (K.ιTotal (.up ℕ) a b n h) ≫ f = u a b h := by
  have := finite_diagonal n
  obtain ⟨f, hf, unique⟩ := finite_sum F (K.toGradedObject.mapObjFun π₊ n)
    (Y := Y) (fun i => u i.val.1 i.val.2 i.property)
  exact ⟨f, fun a b h => hf ⟨(a,b), h⟩, fun g hg => unique g (fun i => hg _ _ i.property)⟩

private theorem diagonal_ext {n : ℕ} {Y : ModuleCat.{0} B}
    {f g : F.obj ((K.total (.up ℕ)).X n) ⟶ Y}
    (he : ∀ a b (h : a+b = n),
      F.map (K.ιTotal (.up ℕ) a b n h) ≫ f = F.map (K.ιTotal (.up ℕ) a b n h) ≫ g) :
    f = g :=
  (diagonal_desc F K n (Y := Y)
    (fun a b h => F.map (K.ιTotal (.up ℕ) a b n h) ≫ g)).unique he (fun _ _ _ => rfl)

end Sums

variable (K : HomologicalComplex₂ (ModuleCat.{0} A) (.up ℕ) (.up ℕ))
  (w : ∀ a b, F.obj ((K.X a).X b) ⟶ G.obj ((K.X a).X b))

/-- The diagonal action on a finite total degree. -/
public def diagonal (n : ℕ) :
    F.obj ((K.total (.up ℕ)).X n) ⟶ G.obj ((K.total (.up ℕ)).X n) :=
  (diagonal_desc F K n (Y := G.obj ((K.total (.up ℕ)).X n))
    (fun a b h => w a b ≫ G.map (K.ιTotal (.up ℕ) a b n h))).exists.choose

/-- Each original summand is acted on by its prescribed component. -/
public theorem ι_diagonal (a b n : ℕ) (h : a+b = n) :
    F.map (K.ιTotal (.up ℕ) a b n h) ≫ diagonal F G K w n =
      w a b ≫ G.map (K.ιTotal (.up ℕ) a b n h) :=
  (diagonal_desc F K n (Y := G.obj ((K.total (.up ℕ)).X n))
    (fun a b h => w a b ≫ G.map (K.ιTotal (.up ℕ) a b n h))).exists.choose_spec a b h

/-- Commuting with both steps suffices to commute with the signed total
differential after applying additive functors. -/
public theorem diagonal_comm
    (hh : ∀ a b, F.map ((K.d a (a+1)).f b) ≫ w (a+1) b =
      w a b ≫ G.map ((K.d a (a+1)).f b))
    (hv : ∀ a b, F.map ((K.X a).d b (b+1)) ≫ w a (b+1) =
      w a b ≫ G.map ((K.X a).d b (b+1))) (n : ℕ) :
    F.map ((K.total (.up ℕ)).d n (n+1)) ≫ diagonal F G K w (n+1) =
      diagonal F G K w n ≫ G.map ((K.total (.up ℕ)).d n (n+1)) := by
  apply diagonal_ext F K
  intro a b h
  have h₁ : (a+1)+b = n+1 := by omega
  have h₂ : a+(b+1) = n+1 := by omega
  rw [← Category.assoc, ← F.map_comp, ← Category.assoc _ (diagonal _ _ _ _ _),
    ι_diagonal, Category.assoc, ← G.map_comp, total_d, comp_add, ι_D₁, ι_D₂,
    d₁_eq _ _ (i₁' := a+1) rfl _ _ h₁, d₂_eq _ _ _ (i₂' := b+1) rfl _ h₂]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp, add_comp,
    comp_add, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, ι_diagonal]
  rw [← Category.assoc, ← Category.assoc (F.map _), hh, hv, Category.assoc, Category.assoc]

end Masullo.ADII.Scholze.FrobeniusTotal
