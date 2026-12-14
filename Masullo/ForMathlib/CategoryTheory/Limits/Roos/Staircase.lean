module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Lim
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! Limits of bounded below acyclic complexes of Roos-acyclic diagrams. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits

universe u
variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

/-- A diagram is Roos-acyclic when its Roos complex is exact in positive degrees. -/
@[expose] def RoAcyclic (G : J ⥤ ModuleCat.{u} B) : Prop :=
  ∀ (p : ℕ) (y : Cochains G (p + 1)),
    dₗ G (p + 1) y = 0 →
      ∃ c : Cochains G p, dₗ G p c = y

theorem d_natₗ {G G' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (p : ℕ) (x : Cochains G p) :
    dₗ G' p (natₗ f p x) =
      natₗ f (p + 1) (dₗ G p x) := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom ((complexFunctor.map f).comm p (p + 1))) x
  exact h

theorem d_d_apply (G : J ⥤ ModuleCat.{u} B) (p : ℕ) (x : Cochains G p) :
    dₗ G (p + 1)
      (dₗ G p x) = 0 := by
  have := (complexFunctor.obj G).d_comp_d p (p + 1) (p + 1 + 1)
  exact congrArg (fun g => g.hom x) this

theorem natₗ_comp_apply {G G' G'' : J ⥤ ModuleCat.{u} B} (f : G ⟶ G') (g : G' ⟶ G'')
    (p : ℕ) (x : Cochains G p) : natₗ g p (natₗ f p x) = natₗ (f ≫ g) p x := rfl

theorem natₗ_zero (G G' : J ⥤ ModuleCat.{u} B) (p : ℕ) (x : Cochains G p) :
    natₗ (0 : G ⟶ G') p x = 0 := rfl

theorem cochains_eq_zero_of_isZero {G : J ⥤ ModuleCat.{u} B} (hG : IsZero G) {p : ℕ}
    (x : Cochains G p) : x = 0 := by
  funext σ
  have := (ModuleCat.isZero_iff_subsingleton.mp (hG.obj (σ.obj (Fin.last p))))
  exact Subsingleton.elim _ _

section Staircase

variable (M : CochainComplex (J ⥤ ModuleCat.{u} B) ℤ)

/-- Pointwise exactness of a complex of diagrams, applied to Roos cochains. -/
theorem column_exact {qm q q' : ℤ} (h₁ : qm + 1 = q) (h₂ : q + 1 = q') (hM : M.ExactAt q)
    (p : ℕ) (y : Cochains (M.X q) p) (hy : natₗ (M.d q q') p y = 0) :
    ∃ b : Cochains (M.X qm) p, natₗ (M.d qm q) p b = y := by
  rw [HomologicalComplex.exactAt_iff' M qm q q' (by simp [← h₁]) (by simp [← h₂])] at hM
  have hj : ∀ j, ∀ z : (M.X q).obj j, (M.d q q').app j z = 0 →
      ∃ w : (M.X qm).obj j, (M.d qm q).app j w = z := by
    intro j z hz
    have := hM.map ((evaluation J (ModuleCat.{u} B)).obj j)
    rw [ShortComplex.moduleCat_exact_iff] at this
    exact this z hz
  choose b hb using fun σ : Fin (p + 1) ⥤ J => hj _ (y σ) (congrFun hy σ)
  exact ⟨b, funext hb⟩

/-- The staircase invariant at degree `q`: Roos cochains that are cycles in both directions
bound horizontally through a vertical cycle. -/
def Stair (q : ℤ) : Prop :=
  ∀ q', q + 1 = q' → ∀ (p : ℕ) (y : Cochains (M.X q) (p + 1)),
    natₗ (M.d q q') (p + 1) y = 0 →
      dₗ (M.X q) (p + 1) y = 0 →
        ∃ c : Cochains (M.X q) p, natₗ (M.d q q') p c = 0 ∧
          dₗ (M.X q) p c = y

theorem stair_of_isZero (q : ℤ) (h : IsZero (M.X q)) : Stair M q := by
  intro q' _ p y _ _
  exact ⟨0, map_zero _, by rw [map_zero, cochains_eq_zero_of_isZero h y]⟩

theorem stair_succ {qm q : ℤ} (h₁ : qm + 1 = q) (hM : M.ExactAt q) (hA : RoAcyclic (M.X qm))
    (hprev : Stair M qm) : Stair M q := by
  intro q' h₂ p y hv hh
  obtain ⟨b, hb⟩ := column_exact M h₁ h₂ hM (p + 1) y hv
  have hz1 : natₗ (M.d qm q) (p + 1 + 1)
      (dₗ (M.X qm) (p + 1) b) = 0 := by
    rw [← d_natₗ, hb, hh]
  obtain ⟨c', hc'1, hc'2⟩ := hprev q h₁ (p + 1) _ hz1 (d_d_apply _ _ _)
  have hbc : dₗ (M.X qm) (p + 1) (b - c') = 0 := by
    rw [map_sub, hc'2, sub_self]
  obtain ⟨e, he⟩ := hA p (b - c') hbc
  refine ⟨natₗ (M.d qm q) p e, ?_, ?_⟩
  · rw [natₗ_comp_apply, M.d_comp_d, natₗ_zero]
  · rw [d_natₗ, he, map_sub, hb, hc'1, sub_zero]

theorem lim_exactAt {qm q q' : ℤ} (h₁ : qm + 1 = q) (h₂ : q + 1 = q') (hM : M.ExactAt q)
    (hprev : Stair M qm) : ((lim.mapHomologicalComplex _).obj M).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff' _ qm q q' (by simp [← h₁]) (by simp [← h₂]),
    ShortComplex.moduleCat_exact_iff]
  intro a ha
  have ha' : (lim.map (M.d q q')).hom a = 0 := ha
  have hy : natₗ (M.d q q') 0 (εₗ (M.X q) a) = 0 := by rw [εₗ_natural, ha', map_zero]
  obtain ⟨b, hb⟩ := column_exact M h₁ h₂ hM 0 _ hy
  have hz1 : natₗ (M.d qm q) 1
      (dₗ (M.X qm) 0 b) = 0 := by
    rw [← d_natₗ, hb]
    exact d_εₗ _ a
  obtain ⟨c, hc1, hc2⟩ := hprev q h₁ 0 _ hz1 (d_d_apply _ _ _)
  have hbc : dₗ (M.X qm) 0 (b - c) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hc2.symm
  obtain ⟨a', ha'⟩ := exists_εₗ _ (b - c) hbc
  refine ⟨a', εₗ_injective _ ?_⟩
  change εₗ _ ((lim.map (M.d qm q)).hom a') = εₗ _ a
  rw [← εₗ_natural, ha', map_sub, hb, hc1, sub_zero]

/-- The limit of a bounded below acyclic complex of Roos-acyclic diagrams is acyclic. -/
theorem lim_acyclic (q₀ : ℤ) (hzero : ∀ q < q₀, IsZero (M.X q)) (hM : ∀ q, M.ExactAt q)
    (hA : ∀ q, RoAcyclic (M.X q)) (q : ℤ) :
    ((lim.mapHomologicalComplex _).obj M).ExactAt q := by
  have key : ∀ k : ℕ, Stair M (q₀ - 1 + k) := by
    intro k
    induction k with
    | zero => exact stair_of_isZero M _ (hzero _ (by omega))
    | succ k ih => exact stair_succ M (by push_cast; ring) (hM _) (hA _) ih
  have hS : ∀ q, Stair M q := by
    intro q
    by_cases hq : q < q₀
    · exact stair_of_isZero M q (hzero q hq)
    · have := key (q - q₀ + 1).toNat
      rwa [Int.toNat_of_nonneg (by omega), show q₀ - 1 + (q - q₀ + 1) = q by ring] at this
  exact lim_exactAt M (sub_add_cancel q 1) rfl (hM q) (hS (q - 1))

end Staircase

end Masullo.Roos
