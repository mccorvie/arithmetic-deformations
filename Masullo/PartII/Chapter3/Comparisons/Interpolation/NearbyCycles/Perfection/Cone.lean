module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Rows
import StacksFrontier.Algebra.Homology.AbelianGroupComplexResolutions

/-! Complete II.3.8.4.1. A degreewise row test for quasi-isomorphism on the strict fibres.
Only the two adjacent columns enter each cycle and boundary calculation. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory CochainComplex PrimeComparison.FiniteFixed
universe u

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

namespace Cone

private theorem comm (g : K ⟶ L) (i j : ℤ) (x : K.X i) :
    L.d i j (g.f i x) = g.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (g.comm i j) x

private theorem dd (K : CochainComplex AddCommGrpCat.{u} ℤ) (i : ℤ) (x : K.X i) :
    K.d (i+1) (i+1+1) (K.d i (i+1) x) = 0 :=
  ConcreteCategory.congr_hom (K.d_comp_d i (i+1) (i+1+1)) x

variable (u : K ⟶ K) (v : L ⟶ L) (f : K ⟶ L)

private theorem surj (h : u ≫ f = f ≫ v) (hr : ∀ i, Row (u.f i) (v.f i) (f.f i))
    (n : ℤ) (y : (mappingCone v).X (n+1)) (hy : (mappingCone v).d (n+1) (n+1+1) y = 0) :
    ∃ x : (mappingCone u).X (n+1), (mappingCone u).d (n+1) (n+1+1) x = 0 ∧
      ∃ z, y = (mappingCone.map u v f f h).f (n+1) x + (mappingCone v).d n (n+1) z := by
  obtain ⟨a,b,rfl⟩ := pair_surj v _ y
  obtain ⟨ha,hb⟩ := (cycle v _ a b).mp hy
  obtain ⟨x,z,rfl⟩ := (hr (n+1)).last b
  rw [map_add,comm f,comm v] at hb
  have he : f.f (n+1+1) (-K.d (n+1) (n+1+1) x) = v.f (n+1+1) (a + L.d (n+1) (n+1+1) z) := by
    rw [map_neg,map_add]
    exact neg_eq_of_add_eq_zero_left (by rw [← hb]; abel)
  obtain ⟨t,ht,ht'⟩ := (hr (n+1+1)).middle _ _ he
  refine ⟨pair u (n+1) t x, (cycle u _ t x).mpr ⟨?_, by rw [← ht,neg_add_cancel]⟩,
    pair v n z 0,?_⟩
  · apply (hr (n+1+1+1)).first
    · rw [← comm u,← ht,map_neg,dd,neg_zero]
    · rw [← comm f,← ht',map_add,ha,dd,add_zero]
  · rw [map_pair,differential,pair_add,← ht',map_zero,add_zero,add_neg_cancel_right]

private theorem inj (h : u ≫ f = f ≫ v) (hr : ∀ i, Row (u.f i) (v.f i) (f.f i))
    (n : ℤ) (x : (mappingCone u).X (n+1)) (hx : (mappingCone u).d (n+1) (n+1+1) x = 0)
    (y : (mappingCone v).X n)
    (hy : (mappingCone.map u v f f h).f (n+1) x = (mappingCone v).d n (n+1) y) :
    ∃ z, (mappingCone u).d n (n+1) z = x := by
  obtain ⟨a,b,rfl⟩ := pair_surj u _ x
  obtain ⟨z,w,rfl⟩ := pair_surj v _ y
  have hb := ((cycle u _ a b).mp hx).2
  rw [map_pair,differential] at hy
  obtain ⟨ha,hb'⟩ := pair_inj v _ hy
  obtain ⟨s,t,rfl⟩ := (hr n).last w
  have he : f.f (n+1) (b - K.d n (n+1) s) = v.f (n+1) (z + L.d n (n+1) t) := by
    rw [map_sub,hb',map_add,map_add,comm f,comm v]
    abel
  obtain ⟨c,hc,hc'⟩ := (hr (n+1)).middle _ _ he
  have hz : a + K.d (n+1) (n+1+1) c = 0 := by
    apply (hr (n+1+1)).first
    · rw [map_add,← comm u,← hc,map_sub,dd,sub_zero,hb]
    · rw [map_add,ha,← comm f,← hc',map_add,dd,add_zero,neg_add_cancel]
  exact ⟨pair u n c s,by rw [differential,← hc,sub_add_cancel,← eq_neg_of_add_eq_zero_left hz]⟩

/-- Degreewise exact rows give a quasi-isomorphism of cones, even for unbounded complexes. -/
theorem quasiIso (h : u ≫ f = f ≫ v) (hr : ∀ i, Row (u.f i) (v.f i) (f.f i)) :
    QuasiIso (mappingCone.map u v f f h) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1,by lia⟩
  exact HomologicalComplex₂.quasiIsoAt_of_elements _ n (surj u v f h hr n) (inj u v f h hr n)

end Cone

/-- The same comparison for the shifted cone of one minus an endomorphism. -/
theorem quasiIso_fibreMap (φ : K ⟶ K) (ψ : L ⟶ L) (f : K ⟶ L) (h : φ ≫ f = f ≫ ψ)
    (hr : ∀ i, Row (fun x => x - φ.f i x) (fun y => y - ψ.f i y) (f.f i)) :
    QuasiIso (fibreMap φ ψ f h) := by
  apply (quasiIso_shift_iff _ (-1 : ℤ)).mpr
  exact Cone.quasiIso _ _ _ (sub_comm φ ψ f h) hr

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
