module

public import Masullo.AppendixA.Relative.Construction.IntegralDerived

/-! Complete A.7.3.6. Comparison after inverting m!, including the
canonical derived square at any common target. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open Masullo.ADII.Higher HomologicalComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am[" n "]" => (A) ⧸ (Ideal.span {hA} ^ n)
local notation "B[" n "," N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am[n])
local notation "f[" n "," N "]" => coefficient R n N
local notation "extN(" Z ")" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Z)

/-- Both coefficient maps to T factor through the single universal
overlap Bₘ[1/(m+1)!]. No torsion-freeness of T is used. -/
theorem common (m : ℕ) (T : Type) [CommRing T]
    (u : B[m+1,m+1] →+* T) (v : B[m,m] →+* T)
    (e : u.comp (f[m+1,m+1]) = v.comp (f[m,m])) :
    ∃ (p : B[m+1,m+1] →+* B[m,m+1]) (q : B[m,m] →+* B[m,m+1])
      (w : B[m,m+1] →+* T), p.comp (f[m+1,m+1]) = f[m,m+1] ∧
        q.comp (f[m,m]) = f[m,m+1] ∧ w.comp (f[m,m+1]) = v.comp (f[m,m]) ∧
        w.comp p = u ∧ w.comp q = v := by
  obtain ⟨p,hp⟩ := coefficient_lift R (Nat.le_succ m) (le_refl (m+1))
  obtain ⟨q,hq⟩ := coefficient_lift R (le_refl m) (Nat.le_succ m)
  have hh : v.comp (f[m,m]) hA ^ m = 0 := by
    rw [RingHom.comp_apply, ← map_pow, coefficient_nil, map_zero]
  have hu : IsUnit ((m+1).factorial : T) := by
    rw [← map_natCast u]
    exact (coefficient_unit R (le_refl (m+1))).map u
  obtain ⟨w,hw⟩ := lift hA m (m+1).factorial _ hh hu
  change w.comp (f[m,m+1]) = _ at hw
  refine ⟨p,q,w,hp,hq,hw,?_,?_⟩
  · apply IntegralOrbit.ext hA (m+1) (m+1).factorial
    change (w.comp p).comp (f[m+1,m+1]) = u.comp (f[m+1,m+1])
    rw [RingHom.comp_assoc,hp,hw,e]
  · apply IntegralOrbit.ext hA m m.factorial
    change (w.comp q).comp (f[m,m]) = v.comp (f[m,m])
    rw [RingHom.comp_assoc,hq,hw]

/-- Paper: Complete Theorem A.7.3.6, p. 578. The actual relative
complex supplies a compatible system of natural derived comparisons
at the integral factorial precisions. -/
theorem compatible_of_realization
    (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of (A)))
    (κ : K ⋙ ChainAlgebra.evaluation _ ⟶ relativeComplex F ⋙ extN(A))
    (hκ : ∀ E, QuasiIso (κ.app E)) : CompatiblePrec K := by
  let X := K ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q
  let Y := relDeRham R ⋙ extN(R) ⋙ DerivedCategory.Q
  refine ⟨fun m => derived F κ hκ (le_refl m), ?_⟩
  intro m T _ u v e E
  obtain ⟨p,q,w,hp,hq,hw,hwp,hwq⟩ := common m T u v e
  have hu := derived_transition F κ hκ (le_refl (m+1)) (Nat.le_succ m) (Nat.le_succ m) p hp E
  have hv := derived_transition F κ hκ (le_refl m) (Nat.le_succ m) (le_refl m) q hq E
  have h₁ := pull_trans (constIncl R) _ p _ hp (X.obj E) (Y.obj E)
    ((derived F κ hκ (le_refl (m+1))).hom.app E) w u hwp _ hw e
  have h₂ := pull_trans (constIncl R) _ q _ hq (X.obj E) (Y.obj E)
    ((derived F κ hκ (le_refl m)).hom.app E) w v hwq _ hw rfl
  erw [hu] at h₁
  erw [hv] at h₂
  exact h₁.symm.trans h₂

end Masullo.ADI.Scholze.Construction.IntegralOrbit
