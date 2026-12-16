module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartSeparation

/-! Complete I.3.5.7. Passing from separate representatives to a section of the complete module. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti
variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (h : A) {W : ℕ → Type} [∀ n, AddCommGroup (W n)]
    (s : ∀ n, V →+ W n)

theorem quotient_congruent (m : ℕ)
    (hk : ∀ x, s m x = 0 → ∃ y, x = h ^ m • y) (hz : ∀ y, s m (h ^ m • y) = 0)
    (x y : V) :
    s m x = s m y ↔ x - y ∈ (Ideal.span {h}) ^ m • (⊤ : Submodule A V) := by
  rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,← sub_eq_zero,← map_sub]
  constructor
  · intro he
    obtain ⟨z,hz⟩ := hk _ he
    exact ⟨z,Submodule.mem_top,hz.symm⟩
  · rintro ⟨z,_,he⟩
    change h ^ m • z = x - y at he
    rw [← he,hz]

theorem joint_lift [IsAdicComplete (Ideal.span {h}) V]
    (hk : ∀ m x y, s m x = s m y ↔ x - y ∈
      (Ideal.span {h}) ^ m • (⊤ : Submodule A V))
    (x : ∀ m, W m) (hi : ∀ m, ∃ y, s m y = x m)
    (hc : ∀ m y, s (m+1) y = x (m+1) → s m y = x m) :
    ∃! y : V, ∀ m, s m y = x m := by
  choose u hu using hi
  have had : AdicCompletion.IsAdicCauchy (Ideal.span {h}) V u := by
    apply (AdicCompletion.isAdicCauchy_iff _ _ _).mpr
    intro m
    rw [SModEq.sub_mem,← hk]
    exact (hu m).trans (hc m _ (hu (m+1))).symm
  obtain ⟨v,hv⟩ := IsPrecomplete.prec (I := Ideal.span {h}) (M := V)
    inferInstance (f := u) had
  have he (m) : s m v = x m :=
    ((hk m _ _).mpr (SModEq.sub_mem.mp (hv m))).symm.trans (hu m)
  refine ⟨v,he,fun w hw => ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {h})).mpr
  intro m
  rw [SModEq.sub_mem,← hk,hw,he]

end Masullo.ADII.Scholze.TaylorCrystal
