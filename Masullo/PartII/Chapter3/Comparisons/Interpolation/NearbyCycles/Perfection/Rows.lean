module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Fibre

/-! Complete II.3.8.4.1. Row exactness for the comparison of two Artin–Schreier fibres. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory CochainComplex
universe u

/-- Exactness of the three-term complex associated to an equivariant map
between two additive groups with operators `u` and `v`. -/
structure Row {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (u : A → A) (v : B → B) (f : A → B) : Prop where
  last : ∀ y, ∃ x z, y = f x + v z
  middle : ∀ x y, f x = v y → ∃ z, x = u z ∧ y = f z
  first : ∀ x, u x = 0 → f x = 0 → x = 0

namespace Cone
open mappingCone
variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}
  (u : K ⟶ K) (v : L ⟶ L) (f : K ⟶ L)

@[expose] def pair (i : ℤ) (x : K.X (i+1)) (y : K.X i) : (mappingCone u).X i :=
  (inl u).v (i+1) i (by lia) x + (inr u).f i y

theorem pair_surj (i : ℤ) (z : (mappingCone u).X i) : ∃ x y, pair u i x y = z := by
  exact ⟨_,_,ConcreteCategory.congr_hom (id_X u i (i+1) rfl) z⟩

theorem pair_inj (i : ℤ) {x x' : K.X (i+1)} {y y' : K.X i}
    (e : pair u i x y = pair u i x' y') : x = x' ∧ y = y' := by
  constructor
  · have t := congrArg ((fst u).val.v i (i+1) rfl) e
    simpa only [pair,map_add,← AddCommGrpCat.comp_apply,inl_v_fst_v,inr_f_fst_v,
      AddCommGrpCat.id_apply,AddCommGrpCat.zero_apply,add_zero] using t
  · have t := congrArg ((snd u).v i i (add_zero _)) e
    simpa only [pair,map_add,← AddCommGrpCat.comp_apply,inl_v_snd_v,inr_f_snd_v,
      AddCommGrpCat.id_apply,AddCommGrpCat.zero_apply,zero_add] using t

theorem pair_add (i : ℤ) (x x' : K.X (i+1)) (y y' : K.X i) :
    pair u i x y + pair u i x' y' = pair u i (x+x') (y+y') := by
  simp only [pair,map_add]
  abel

theorem pair_zero (i : ℤ) : pair u i 0 0 = 0 := by simp [pair]

theorem differential (i : ℤ) (x : K.X (i+1)) (y : K.X i) :
    (mappingCone u).d i (i+1) (pair u i x y) =
      pair u (i+1) (-K.d (i+1) (i+1+1) x) (u.f (i+1) x + K.d i (i+1) y) := by
  have e : (mappingCone u).d i (i+1) ((inl u).v (i+1) i (by lia) x) =
      (inr u).f (i+1) (u.f (i+1) x) -
        (inl u).v (i+1+1) (i+1) (by lia) (K.d (i+1) (i+1+1) x) :=
    ConcreteCategory.congr_hom (inl_v_d u (i+1) i (i+1+1) (by lia) (by lia)) x
  have e' : (mappingCone u).d i (i+1) ((inr u).f i y) =
      (inr u).f (i+1) (K.d i (i+1) y) := ConcreteCategory.congr_hom (inr_f_d u i (i+1)) y
  simp only [pair,map_add,e,e',map_neg]
  abel

theorem cycle (i : ℤ) (x : K.X (i+1)) (y : K.X i) :
    (mappingCone u).d i (i+1) (pair u i x y) = 0 ↔
      K.d (i+1) (i+1+1) x = 0 ∧ u.f (i+1) x + K.d i (i+1) y = 0 := by
  rw [differential,← pair_zero u (i+1)]
  exact ⟨fun hz => (pair_inj u _ hz).imp_left neg_eq_zero.mp,fun ⟨a,b⟩ => by rw [a,b,neg_zero]⟩

theorem map_pair (h : u ≫ f = f ≫ v) (i : ℤ) (x : K.X (i+1)) (y : K.X i) :
    (mappingCone.map u v f f h).f i (pair u i x y) = pair v i (f.f (i+1) x) (f.f i y) := by
  have e : (inl u).v (i+1) i (by lia) ≫ (mappingCone.map u v f f h).f i =
      f.f (i+1) ≫ (inl v).v (i+1) i (by lia) := by simp [mappingCone.map]
  have e' : (inr u).f i ≫ (mappingCone.map u v f f h).f i =
      f.f i ≫ (inr v).f i := by simp [mappingCone.map]
  unfold pair
  rw [map_add]
  exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom e x) (ConcreteCategory.congr_hom e' y)

end Cone
end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
