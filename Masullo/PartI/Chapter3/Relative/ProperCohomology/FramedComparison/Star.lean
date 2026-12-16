module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Rename

/-! Complete I.3.5.5.1. Exactness on a full starred block, modulo h,
from the completed column theorem of ADII §6.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory ToricPresentation
local notation "S" => Polynomial ℤ
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

open HomologicalComplex Limits
local notation "I[" p "]" => Fin p ↪o Fin e
local notation "single" => CochainComplex.single₀

section
variable {T : Type} [CommRing T] (t : T)
  {M : ModuleCat.{0} T} {K : CochainComplex (ModuleCat.{0} T) ℕ}
  (f : (single _).obj M ⟶ K)

private theorem mod_exact (hr : ∀ p, IsSMulRegular (K.X p) t) (hf : QuasiIso f) :
    (∀ x : M, (∃ y, f.f 0 x = t • y) → ∃ z : M, t • z = x) ∧
    (∀ x, (∃ y, K.d 0 1 x = t • y) → ∃ z : M, ∃ w, f.f 0 z - x = t • w) ∧
    (∀ n x, (∃ y, K.d (n+1) (n+2) x = t • y) → ∃ z w, K.d n (n+1) z - x = t • w) := by
  obtain ⟨⟨h0,hinj⟩,hs⟩ := (augmented_iff f).mp hf
  have free (p : ℕ) (w : K.X p) (hw : t • w = 0) : w = 0 :=
    hr p (hw.trans (smul_zero t).symm)
  have aux (p : ℕ) (x : K.X p) (y : K.X (p+1)) (hy : K.d p (p+1) x = t • y) :
      ∃ z : K.X p, K.d p (p+1) (x + t • z) = 0 := by
    have hcy : K.d (p+1) (p+2) y = 0 := by
      apply free
      exact ((K.d (p+1) (p+2)).hom.map_smul t y).symm.trans ((congrArg (K.d (p+1) (p+2))
        hy.symm).trans (ConcreteCategory.congr_hom (K.d_comp_d p (p+1) (p+2)) x))
    obtain ⟨z,hz⟩ := hs p y hcy
    refine ⟨-z, ?_⟩
    change (K.d p (p+1)).hom (x + t • -z) = 0
    rw [map_add, map_smul, map_neg, show (K.d p (p+1)).hom z = y from hz,
      show (K.d p (p+1)).hom x = t • y from hy, smul_neg, add_neg_cancel]
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨y,hy⟩
    have h : f.f 0 ≫ K.d 0 1 = 0 := (f.comm 0 1).trans (by
      rw [show ((single _).obj M).d 0 1 = 0 from rfl, zero_comp])
    obtain ⟨z,hz⟩ := h0 y (free _ _ (((K.d 0 1).hom.map_smul t y).symm.trans
      ((congrArg (K.d 0 1) hy.symm).trans (ConcreteCategory.congr_hom h x))))
    exact ⟨z,hinj (((f.f 0).hom.map_smul t z).trans ((congrArg (t • ·) hz).trans hy.symm))⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz⟩ := aux 0 x y hy
    obtain ⟨w,hw⟩ := h0 _ hz
    exact ⟨w,z,sub_eq_iff_eq_add'.mpr hw⟩
  · rintro n x ⟨y,hy⟩
    obtain ⟨z,hz⟩ := aux (n+1) x y hy
    obtain ⟨w,hw⟩ := hs n _ hz
    exact ⟨w,z,sub_eq_iff_eq_add'.mpr hw⟩
end

private theorem coeff_regular : IsSMulRegular U.coeff h := by
  let Y := OrderRing.localD U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  intro z w hw
  apply Y.H_limit_regular
  exact (Algebra.smul_def h z).symm.trans (hw.trans (Algebra.smul_def h w))

section
variable {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  (D : Fin e → N →ₗ[S] N) (hD : ∀ i j, Function.Commute (D i) (D j))

private theorem raw_d (p : ℕ) (x : I[p] → N) (i : I[p+1]) :
    (jacksonComplex D hD).d p (p+1) x i = diff (fun j => D j) p x i := by
  have he : (jacksonComplex D hD).d p (p+1) =
      ModuleCat.ofHom (jacksonDifferential (D) p) :=
    CochainComplex.of_d _ (fun j => ModuleCat.ofHom (jacksonDifferential (D) j)) p
  rw [he]
  change jacksonDifferential (D) p x i = _
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, diff]

private theorem jackson_exact (g : M → N) (ht : IsSMulRegular N h)
    (f : (single _).obj (ModuleCat.of S M) ⟶ jacksonComplex D hD)
    (hf : ∀ (x : M) (i : I[0]), f.f 0 x i = g x) (hq : QuasiIso f) :
    FibreExact g (fun i => D i) (h • ·) (h • ·) := by
  have hr (p : ℕ) : IsSMulRegular ((jacksonComplex D hD).X p) h :=
    fun _ _ h => funext fun i => ht (congrFun h i)
  obtain ⟨hi,hz,hs⟩ := mod_exact h f hr hq
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨y,hy⟩
    exact hi x ⟨fun _ => y,funext fun i => (hf x i).trans hy⟩
  · intro x hx
    choose y hy using hx
    obtain ⟨z,w,hw⟩ := hz x ⟨y,funext fun i => (raw_d D hD 0 x i).trans (hy i)⟩
    exact ⟨z,fun i => ⟨w i,(congrArg (· - x i) (hf z i).symm).trans (congrFun hw i)⟩⟩
  · intro n x hx
    choose y hy using hx
    obtain ⟨z,w,hw⟩ := hs n x ⟨y,funext fun i => (raw_d D hD _ x i).trans (hy i)⟩
    exact ⟨z,fun i => ⟨w i,(congrArg (· - x i) (raw_d D hD n z i).symm).trans (congrFun hw i)⟩⟩

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The full starred block
of a finite presentation satisfies the special fibre test. -/
theorem full_star (a : ℕ) :
    FibreExact (e := e) (X := (U.blocks a).coeff) (Y := (U.blocks (a+1)).coeff)
      (U.blockMap (a := a) (b := (a+1)) Fin.castSucc) (fun j x => U.starPartial a j x)
      (h • ·) (h • ·) := by
  refine (U.column_comparison a).elim fun f hq => ?_
  exact jackson_exact (M := (U.blocks a).coeff) (N := (U.blocks (a+1)).coeff)
    (U.starPartial a) (U.starPartial_commute a) (U.blockMap (a := a) (b := (a+1)) Fin.castSucc)
    (coeff_regular (U.blocks (a+1))) f hq.1 hq.2

end Masullo.ADII.Scholze.RelativeTotal.Framed
