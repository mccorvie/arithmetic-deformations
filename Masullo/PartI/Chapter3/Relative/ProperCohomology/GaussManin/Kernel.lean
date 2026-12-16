module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Shift
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Algebra.Exact.Basic

/-! Complete I.3.5.5.2, p. 109. The first step of the base filtration
is exactly the kernel of projection to relative forms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open scoped TensorProduct
open exteriorPower (ιMulti)
variable (E) (n : ℕ)

private theorem base_basis :
    ∃ b : Module.Basis (Fin d) R (Ω[R⁄ℤ]), ∀ i, b i = D ℤ R (F.x (X i)) := by
  let : Algebra A₀ R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale A₀ R := F.etale
  let e := isBaseChange_of_formallyEtale ℤ A₀ R
  refine ⟨e.basis (mvPolynomialBasis ℤ (Fin d)), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D]
  rfl

/-- The base part of the transitivity sequence, in the chosen frame. -/
theorem frame_split :
    ∃ (s : Ω[E.obj⁄R] →ₗ[E.obj] Ω[E.obj⁄ℤ])
      (u : Fin d → Ω[E.obj⁄ℤ] →ₗ[E.obj] E.obj),
      (KaehlerDifferential.map ℤ R E.obj E.obj).comp s = LinearMap.id ∧
      (∀ i j, u i (D ℤ E.obj (scalar F E (X j))) = if j = i then 1 else 0) ∧
      ∀ x, KaehlerDifferential.map ℤ R E.obj E.obj x = 0 →
        x = ∑ i, u i x • D ℤ E.obj (scalar F E (X i)) := by
  have : Algebra.Smooth R E.obj := E.property
  let p := KaehlerDifferential.map ℤ R E.obj E.obj
  let j := mapBaseChange ℤ R E.obj
  have hp := map_surjective ℤ R E.obj
  have hj : Function.Injective j := (LinearMap.injective_iff_eq_zero_of_exact
    (Algebra.H1Cotangent.exact_δ_mapBaseChange ℤ R E.obj)).mpr (Subsingleton.elim _ _)
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hex := exact_mapBaseChange_map ℤ R E.obj
  have hsplit : ∃ l, p.comp l = LinearMap.id := ⟨s,hs⟩
  obtain ⟨r,hr⟩ := ((hex.split_tfae hj hp).out 1 2).mp hsplit
  obtain ⟨b,hb⟩ := base_basis F
  let c := b.baseChange E.obj
  have h (i : Fin d) : j (c i) = D ℤ E.obj (scalar F E (X i)) := by
    rw [show c = b.baseChange E.obj from rfl, Module.Basis.baseChange_apply, hb]
    rw [show j = mapBaseChange ℤ R E.obj from rfl, mapBaseChange_tmul, map_D, one_smul]
    rfl
  have hr' (y : E.obj ⊗[R] Ω[R⁄ℤ]) : r (j y) = y := LinearMap.congr_fun hr y
  refine ⟨s,fun i => (c.coord i).comp r, hs, fun i k => ?_, fun x hx => ?_⟩
  · rw [← h, LinearMap.comp_apply, hr', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  · obtain ⟨y,rfl⟩ := (hex x).mp hx
    have he := congrArg j (c.sum_repr y)
    rw [map_sum] at he
    refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, h, LinearMap.comp_apply, hr', Module.Basis.coord_apply]

private theorem map_wedge {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (p : M →ₗ[A] N) (x : M) (w : ⋀[A]^n M) :
    exteriorPower.map (n+1) p (leftWedge n x w) =
      leftWedge n (p x) (exteriorPower.map n p w) := by
  suffices h : (exteriorPower.map (n+1) p).comp (leftWedge n x) =
      (leftWedge n (p x)).comp (exteriorPower.map n p) from LinearMap.congr_fun h w
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A n M) ?_
  rintro _ ⟨a,rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, leftWedge_ιMulti,
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, leftWedge_ιMulti]
  apply congrArg (ιMulti A (n+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]

theorem project_dt (i : Fin d) (x : Ω[E,n]) :
    project (n+1) E (dt F n E i x) = 0 := by
  rw [project, dt, map_wedge, map_D, Algebra.algebraMap_self, RingHom.id_apply,
    scalar, RingHom.comp_apply, Derivation.map_algebraMap, map_zero, LinearMap.zero_apply]

theorem project_baseWedge (z : Fin d → Ω[E,n]) :
    project (n+1) E (baseWedge F E n z) = 0 := by
  rw [baseWedge_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => project_dt F E n i _

private theorem zeroth (p : Ω[E.obj⁄ℤ] →ₗ[E.obj] Ω[E.obj⁄ℤ]) :
    exteriorPower.map 0 p = LinearMap.id := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span E.obj 0 (Ω[E.obj⁄ℤ]))
  rintro _ ⟨a,rfl⟩
  rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply]
  exact congrArg _ (funext fun i => Fin.elim0 i)


private theorem remainder_gen (p : Ω[E.obj⁄ℤ] →ₗ[E.obj] Ω[E.obj⁄ℤ])
    (hp : ∀ x, ∃ c : Fin d → E.obj, x - p x =
      ∑ i, c i • D ℤ E.obj (scalar F E (X i))) (v : Fin (n+1) → Ω[E.obj⁄ℤ]) :
    ιMulti E.obj (n+1) v - exteriorPower.map (n+1) p (ιMulti E.obj (n+1) v) ∈
      LinearMap.range (baseWedge F E n) := by
  induction n with
  | zero | succ n =>
    rw [show ιMulti E.obj _ v =
        leftWedge _ (v 0) (ιMulti E.obj _ (fun i => v i.succ)) from
      Subtype.ext ((coe_ιMulti_succ _ _).trans (leftWedge_coe _ _ _).symm), map_wedge]
    rw [← sub_add_sub_cancel _ (leftWedge _ (p (v 0)) (ιMulti E.obj _ (fun i => v i.succ))) _,
      ← LinearMap.sub_apply, ← map_sub, ← map_sub]
    apply Submodule.add_mem
    · obtain ⟨c,hc⟩ := hp (v 0)
      rw [hc, map_sum, LinearMap.sum_apply]
      refine ⟨fun i => c i • ιMulti E.obj _ (fun j => v j.succ), ?_⟩
      rw [baseWedge_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, LinearMap.smul_apply]; rfl
    · first
      | rw [zeroth, LinearMap.id_apply, sub_self, map_zero]; exact Submodule.zero_mem _
      | rename_i ih
        obtain ⟨w,hw⟩ := ih (fun i => v i.succ)
        rw [← hw, baseWedge_apply, map_sum]
        refine ⟨fun i => -leftWedge _ (p (v 0)) (w i), ?_⟩
        rw [baseWedge_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [map_neg]; exact (anticommute _ _ _ _).symm

/-- Paper: Complete I.3.5.5.2, p. 109. Precisely the sums of forms
with a leading base differential project to zero. -/
theorem project_kernel (z : Ω[E,n+1]) :
    project (n+1) E z = 0 ↔ ∃ w, baseWedge F E n w = z := by
  constructor
  · intro hz
    obtain ⟨s,u,hs,-,hu⟩ := frame_split F E
    let q := KaehlerDifferential.map ℤ R E.obj E.obj
    let p := s.comp q
    have hp (x : Ω[E.obj⁄ℤ]) : ∃ c : Fin d → E.obj, x - p x =
        ∑ i, c i • D ℤ E.obj (scalar F E (X i)) := by
      refine ⟨fun i => u i (x - p x), hu _ ?_⟩
      rw [map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs (q x)).symm
    have h : z - exteriorPower.map (n+1) p z ∈ LinearMap.range (baseWedge F E n) := by
      have hm : z ∈ Submodule.span E.obj (Set.range (ιMulti E.obj (n+1))) := by
        rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
      clear hz
      induction hm using Submodule.span_induction with
      | zero => rw [map_zero, sub_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
      | smul a x _ h => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h
      | mem x hx =>
        obtain ⟨v,rfl⟩ := hx
        exact remainder_gen F E n p hp v
    have he : exteriorPower.map (n+1) q z = 0 := hz
    rw [show p = s.comp q from rfl, exteriorPower.map_comp, LinearMap.comp_apply,
      he, map_zero, sub_zero] at h
    exact h
  · rintro ⟨w,rfl⟩
    exact project_baseWedge F E n w

theorem project_surjective : Function.Surjective (project n E) :=
  exteriorPower.map_surjective (map_surjective ℤ R E.obj)

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
