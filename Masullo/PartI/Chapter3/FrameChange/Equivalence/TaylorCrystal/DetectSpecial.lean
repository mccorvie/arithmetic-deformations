module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
public import Mathlib.RingTheory.Ideal.Maps
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-! Complete I.3.5.6.1. Detect ideal divisibility on a finite
projective module in a specialization with a torsion-free lattice. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
variable {A B L C : Type} [CommRing A] [CommRing B] [CommRing L] [CommRing C]
  (M : ModuleCat.{0} A)

private theorem dual_detect [Module.Finite A M] [Module.Projective A M] (I : Ideal A) (x : M)
    (h : ∀ φ : M →ₗ[A] A, φ x ∈ I) : x ∈ I • (⊤ : Submodule A M) := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  have hr : LinearMap.range (Fintype.linearCombination A v) = ⊤ := by
    rw [Fintype.range_linearCombination,hv]
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  have he : ∑ i, s x i • v i = x := DFunLike.congr_fun hs x
  rw [← he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (h ((LinearMap.proj i).comp s)) Submodule.mem_top

private theorem extend_dual (r : A →+* C) (φ : M →ₗ[A] A) :
    ∃ ψ : (extendScalars r).obj M →ₗ[C] C, ∀ x : M, ψ (gen r M x) = r (φ x) := by
  let Q := ModuleCat.of C C
  let u : M ⟶ (restrictScalars r).obj Q := ModuleCat.ofHom
    (X := M) (Y := (restrictScalars r).obj Q)
    { toFun := fun x => r (φ x)
      map_add' := fun x y => by rw [map_add,map_add]; rfl
      map_smul' := fun a x => by rw [map_smul,smul_eq_mul,map_mul]; rfl }
  let e := (extendRestrictScalarsAdj r).homEquiv M Q
  exact ⟨(e.symm u).hom,fun x => congrArg (fun v => v x) (e.apply_symm_apply u)⟩

variable {a : A →+* B} {l : A →+* L} {r : A →+* C}

private theorem dual_in_lattice (i : L →+* C) (hi : i.comp l = r)
    (φ : M →ₗ[A] A) (ψ : (extendScalars r).obj M →ₗ[C] C)
    (hψ : ∀ x : M, ψ (gen r M x) = r (φ x)) (x : (extendScalars l).obj M) :
    ∃ z : L, ψ (moved l i hi M x) = i z := by
  refine gen_induct l M (fun x => ∃ z : L, ψ (moved l i hi M x) = i z) ?_ ?_ x
  · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,map_add,hu,hv,map_add]⟩
  · intro b v
    refine ⟨b * l (φ v),?_⟩
    rw [moved_scalar,moved_gen,map_smul,smul_eq_mul,hψ,map_mul,← RingHom.comp_apply,hi]

theorem detect_special [Module.Finite A M] [Module.Projective A M]
    (t : B →+* L) (ht : t.comp a = l) (i : L →+* C) (hi : i.comp l = r)
    (hj : Function.Injective i) (I : Ideal A)
    (hd : ∀ z, l z ∈ Ideal.map l I → z ∈ I)
    (x : M) (y : (extendScalars a).obj M)
    (he : moved l i hi M (moved a t ht M y) = gen r M x)
    (hy : y ∈ Ideal.map a I • (⊤ : Submodule B ((extendScalars a).obj M))) :
    x ∈ I • (⊤ : Submodule A M) := by
  apply dual_detect M I x
  intro φ
  obtain ⟨ψ,hψ⟩ := extend_dual M r φ
  have hh : ∃ z ∈ Ideal.map l I, ψ (moved l i hi M (moved a t ht M y)) = i z := by
    refine Submodule.smul_induction_on hy (fun b hb w _ => ?_) (fun x y hx hy => ?_)
    · obtain ⟨z,hz⟩ := dual_in_lattice M i hi φ ψ hψ (moved a t ht M w)
      have hb' := Ideal.mem_map_of_mem t hb
      rw [Ideal.map_map,ht] at hb'
      refine ⟨t b * z,Ideal.mul_mem_right _ _ hb',?_⟩
      rw [moved_scalar,moved_scalar,map_smul,smul_eq_mul,hz,map_mul]
    · obtain ⟨u,hu,hu'⟩ := hx
      obtain ⟨v,hv,hv'⟩ := hy
      exact ⟨u+v,add_mem hu hv,by rw [map_add,map_add,map_add,hu',hv',map_add]⟩
  obtain ⟨z,hz,hz'⟩ := hh
  rw [he,hψ] at hz'
  apply hd
  rwa [hj ((RingHom.congr_fun hi _).trans hz')]

end Masullo.ADII.Scholze.TaylorCrystal
