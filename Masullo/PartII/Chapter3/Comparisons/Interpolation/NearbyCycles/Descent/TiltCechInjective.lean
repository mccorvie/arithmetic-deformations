module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechEvaluation

/-! Complete II.3.8.4.1. Exact positive rows for injective additive
presheaves on any single-arrow Čech diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

variable (A : C ⥤ AddCommGrpCat.{u+1})

/-- The extra slot gives a primitive for every positive cocycle
in the presheaf of arbitrary families. -/
public theorem PowersOf.families_positive : D.Positive (families A) := by
  intro n z
  constructor
  · intro hz
    let w : (families A).obj (D.obj n) := fun T t ↦ z T (D.prepend t)
    refine ⟨w, ?_⟩
    funext T t
    have h := D.families_apply A (n+1) z T (D.prepend t)
    rw [hz, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, D.face_prepend_zero] at h
    have e : (∑ i : Fin (n+2), (-1 : ℤ) ^ i.succ.val •
        z T (D.face (n+1) i.succ ≫ D.prepend t)) = - (D.diff (families A) n w T t) := by
      rw [D.families_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [D.face_prepend_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [e, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h.symm).symm
  · rintro ⟨w, rfl⟩
    exact D.diff_diff _ _ _

/-- Any injective presheaf is a retract of the family construction,
hence has exact Čech cochains in all strictly positive degrees. -/
public theorem PowersOf.injective_positive [Injective A] : D.Positive A := by
  have := intoFamilies_mono A
  obtain ⟨v, hv⟩ := Injective.factors (𝟙 A) (intoFamilies A)
  intro n z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (D.families_positive A n ((intoFamilies A).app _ z)).mp (by
      rw [← D.diff_map, hz]
      exact map_zero ((intoFamilies A).app _).hom)
    refine ⟨v.app _ w, ?_⟩
    rw [← D.diff_map, hw]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hv _) z
  · rintro ⟨w, rfl⟩
    exact D.diff_diff _ _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
