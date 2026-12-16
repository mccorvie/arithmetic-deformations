module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Vertex

/-! Compatibility of two vertices of the ordinary PD nerve over the
common polynomial block, Complete I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

open Crystalline DividedPowers Affine.ClassicalCech MvPolynomial
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory} (V : generators F E)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "T[" n "]" => MvPolynomial (Fin (n+1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" n "]" => RelativeNerve.ordinary F V ⦋n⦌
local notation "D[" n "]" => DividedPowerEnvelope.object (O[n])
local notation "c[" n "]" => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (O[n]))
local notation "ε[" n "]" => evaluation₀ F V ⦋n⦌
local notation "δ[" i "]" => ordinaryMap F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ (i : Fin 2))

variable {L : DividedPowerRing.{0}}
local notation "r[" i "]" => rename₀ F (𝟙 E) V V (fun _ h => h) (SimplexCategory.δ (i : Fin 2))

private theorem pair_polynomial (u v : D[0] ⟶ L)
    (hc : ∀ a : A₀, u (c[0] (C a)) = v (c[0] (C a)))
    (hv : ∀ p : T[0], u (c[0] p) - v (c[0] p) ∈ L.ideal) :
    ∃ t : T[1] →+* L, (RingHom.ker (ε[1])).map t ≤ L.ideal ∧
      (∀ p : T[0], t (r[0] p) = u (c[0] p)) ∧ ∀ p : T[0], t (r[1] p) = v (c[0] p) := by
  let u' := u.toRingHom.comp (c[0])
  let v' := v.toRingHom.comp (c[0])
  let y (j : Fin 2 × V.val) : L :=
    if j.1 = 0 then v' (X (0, j.2)) else u' (X (0, j.2))
  let t : T[1] →+* L := eval₂Hom ((u').comp C) y
  let q := Ideal.Quotient.mk L.ideal
  let s := rename₀ F (𝟙 E) V V (fun _ h => h) (SimplexCategory.σ (0 : Fin 1))
  have hm : q.comp t = (q.comp (u')).comp s.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (t (C a)) = q (u' (s (C a)))
      rw [show s (C a) = C a from rename_C _ _, show t (C a) = u' (C a) from eval₂Hom_C _ _ _]
    · rintro ⟨i,w⟩
      change q (t (X (i,w))) = q (u' (s (X (i,w))))
      rw [show t (X (i,w)) = y (i,w) from eval₂Hom_X' _ _ _]
      have hs : s (X (i,w)) = X (0,w) := by
        dsimp only [s, rename₀]
        rw [rename_X]
        exact congrArg (fun k : Fin 1 => (X (k,w) : T[0])) (Subsingleton.elim _ _)
      rw [hs]
      dsimp only [y]
      split
      · exact (Ideal.Quotient.eq.mpr (hv (X (0,w)))).symm
      · rfl
  refine ⟨t, Ideal.map_le_iff_le_comap.mpr ?_, ?_, ?_⟩
  · intro p hp
    have hs : s p ∈ RingHom.ker (ε[0]) := by
      apply RingHom.mem_ker.mpr
      exact (RingHom.congr_fun (evaluation₀_rename₀ F (𝟙 E) V V (fun _ h => h)
        (SimplexCategory.σ (0 : Fin 1))) p).trans (RingHom.mem_ker.mp hp)
    change t p ∈ L.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun hm p).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (u.ideal_comp (Ideal.mem_map_of_mem _
        ((O[0]).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hs))))))
  · suffices t.comp (r[0]).toRingHom = u' from RingHom.congr_fun this
    apply MvPolynomial.ringHom_ext
    · intro a
      change t (r[0] (C a)) = u' (C a)
      erw [rename₀, rename_C]
      exact eval₂Hom_C _ _ _
    · rintro ⟨i,w⟩
      rw [show i = 0 from @Subsingleton.elim (Fin 1) _ i 0]
      change t (r[0] (X (0,w))) = u' (X (0,w))
      erw [rename₀, rename_X]
      dsimp only [t]
      erw [eval₂Hom_X']
      rfl
  · suffices t.comp (r[1]).toRingHom = v' from RingHom.congr_fun this
    apply MvPolynomial.ringHom_ext
    · intro a
      change t (r[1] (C a)) = v' (C a)
      erw [rename₀, rename_C]
      exact (eval₂Hom_C _ _ _).trans (hc a)
    · rintro ⟨i,w⟩
      rw [show i = 0 from @Subsingleton.elim (Fin 1) _ i 0]
      change t (r[1] (X (0,w))) = v' (X (0,w))
      erw [rename₀, rename_X]
      dsimp only [t]
      erw [eval₂Hom_X']
      rfl

private theorem vertex_ext (t z : D[0] ⟶ L)
    (he : ∀ p : T[0], t (c[0] p) = z (c[0] p)) : t = z := by
  have h : (RingHom.ker (ε[0])).map (z.toRingHom.comp (c[0])) ≤ L.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (O[0]).algebraMap.ideal_comp).trans z.ideal_comp
  exact (ordinary_lift_unique F V ⦋0⦌ L _ h).unique he (fun _ => rfl)

/-- A pair of congruent points agreeing exactly over the base comes
from the two faces of a single point of the degree-one PD envelope. -/
theorem join_vertices (u v : D[0] ⟶ L)
    (hc : ∀ a : A₀, u (c[0] (C a)) = v (c[0] (C a)))
    (hv : ∀ p : T[0], u (c[0] p) - v (c[0] p) ∈ L.ideal) :
    ∃ w : D[1] ⟶ L, δ[0] ≫ w = u ∧ δ[1] ≫ w = v := by
  obtain ⟨t, ht, hu, hv⟩ := pair_polynomial F V u v hc hv
  obtain ⟨w, hw, _⟩ := ordinary_lift_unique F V ⦋1⦌ L t ht
  refine ⟨w, vertex_ext F V _ _ (fun p => ?_), vertex_ext F V _ _ (fun p => ?_)⟩
  · change w (δ[0] (c[0] p)) = u (c[0] p)
    exact (congrArg w (ordinaryMap_apply F (𝟙 E) V V (fun _ h => h)
      (SimplexCategory.δ (0 : Fin 2)) p)).trans ((hw _).trans (hu p))
  · change w (δ[1] (c[0] p)) = v (c[0] p)
    exact (congrArg w (ordinaryMap_apply F (𝟙 E) V V (fun _ h => h)
      (SimplexCategory.δ (1 : Fin 2)) p)).trans ((hw _).trans (hv p))


end Masullo.ADII.Scholze.RelativeTotal.Precision
