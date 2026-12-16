module

public import Masullo.AppendixA.Relative.Construction.AlgebraClass

/-! Cohomological multiplicativity from a binary comparison on representatives. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)
local notation "il" => (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 1)

open KaehlerDifferential Masullo.ADII.Scholze
variable (E : (Masullo.ADII.Scholze.smoothAlgebras R).FullSubcategory)
variable (A : ChainAlgebra (CommRingCat.of R))
local notation "B" => (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
local notation "DR" => deRhamComplex R B
local notation "emb" => ComplexShape.embeddingUpNat
local notation "K" => HomologicalComplex.extend (DR) emb
local notation "eval[" i "]" => Iso.hom (HomologicalComplex.extendXIso (DR) emb
  (ComplexShape.embeddingUpNat_f i))


private theorem form_class (n : ℕ) (x : (K).X n) {z : (K).homology n}
    (hx : IsClassOf z x) :
    IsClassOf z (Form.put R B n (eval[n] x)) := by
  change IsClassOf z ((Form.put R B n) ((Form.put R B n).symm x))
  rw [LinearEquiv.apply_symm_apply]
  exact hx

theorem respects_products (f : A.level oneI ⟶ K)
    (c : DerivedCategory.Q.obj (A.level oneI) ≅ DerivedCategory.Q.obj K)
    (hc : c.hom = DerivedCategory.Q.map f)
    (hu : eval[0] (f.f 0 (((A.rename e₀).f 0) A.unit)) = ⟨1, SetLike.GradedOne.one_mem⟩)
    (hm : ∃ g : A.level twoI ⟶ K, A.rename il ≫ g = f ∧
      ∀ (p q : ℕ) (x : (A.level oneI).X p) (y : (A.level oneI).X q),
        deRhamDifferential (A := R) q (eval[q] (f.f q y)) = 0 →
        eval[p+q] (g.f (p+q : ℕ)
          (((A.level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom
            (A.mul oneI oneI p q x y))) =
          exteriorPower.wedgeMul p q (eval[p] (f.f p x)) (eval[q] (f.f q y))) :
    RespectsProducts E A c := by
  unfold RespectsProducts
  dsimp only
  rw [hc]
  simp only [derived_class_map]
  constructor
  · obtain ⟨z,hz⟩ := class_unit A
    have hw := form_class E 0 _ (class_map f hz)
    erw [hu] at hw
    exact ⟨z,_,hz,hw,rfl⟩
  · intro p q x y ω η cx cy hx hy hω hη
    obtain ⟨_,hω,rfl⟩ := hω
    obtain ⟨_,hη,rfl⟩ := hη
    obtain ⟨g,hg,hm⟩ := hm
    obtain ⟨z,hz⟩ := class_product A hx hy
    have hx' := form_class E p _ (class_map f hx)
    have hy' := form_class E q _ (class_map f hy)
    have hw := form_class E (p+q) _ (class_map g hz)
    have e : homologyMap g (↑(p+q : ℕ))
        (homologyMap (A.rename (I := oneI) (J := twoI) il) (↑(p+q : ℕ)) z) =
        homologyMap f (↑(p+q : ℕ)) z := by
      rw [← ModuleCat.comp_apply, ← homologyMap_comp, hg]
    erw [e, hm p q x y (Form.closed hy')] at hw
    exact ⟨z,_,hz,rfl,_,Form.wedge_congr hx' hω hy' hη hw,rfl⟩

end Masullo.ADI.Scholze.Construction
