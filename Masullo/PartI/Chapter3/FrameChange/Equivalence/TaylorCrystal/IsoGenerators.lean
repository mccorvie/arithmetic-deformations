module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IntegralHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Nakayama

/-! Complete I.3.5.7. When the map of complete charts is invertible modulo the parameter, it is an isomorphism. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest
variable {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing B]
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} [Module.Finite B N]
    (a : A →+* B) (I : Ideal B)

private theorem onto_generators (k : (extendScalars a).obj M ⟶ N)
    (f : N ≅ (extendScalars a).obj M)
    (h : ∀ v, k (gen a M v) - f.inv (gen a M v) ∈ I • (⊤ : Submodule B N))
    (x : (extendScalars a).obj M) :
    k x - f.inv x ∈ I • (⊤ : Submodule B N) := by
  refine gen_induct a M (fun z => k z - f.inv z ∈ I • (⊤ : Submodule B N)) ?_ ?_ x
  · intro x y hx hy
    rw [map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  · intro b v
    rw [map_smul,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ (h v)

theorem iso_on_generators (hI : I ≤ Ring.jacobson B)
    (k : (extendScalars a).obj M ⟶ N)
    (f : N ≅ (extendScalars a).obj M)
    (h : ∀ v, k (gen a M v) - f.inv (gen a M v) ∈ I • (⊤ : Submodule B N)) :
    IsIso k := by
  have hs : Function.Surjective k.hom := by
    apply LinearMap.surjective_of_surjective_comp_mkQ k.hom I hI
    intro x
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule B N)) x
    refine ⟨f.hom y,(Submodule.Quotient.eq _).mpr ?_⟩
    have he := onto_generators a I k f h (f.hom y)
    rwa [Iso.hom_inv_id_apply] at he
  have hu := ConcreteCategory.bijective_of_isIso f.hom
  have hi := OrzechProperty.injective_of_surjective_endomorphism (f.hom ≫ k).hom (hs.comp hu.2)
  apply (ConcreteCategory.isIso_iff_bijective k).mpr
  refine ⟨?_,hs⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := hu.2 x
  obtain ⟨y,rfl⟩ := hu.2 y
  exact congrArg f.hom (hi hxy)

end Masullo.ADII.Scholze.TaylorCrystal
