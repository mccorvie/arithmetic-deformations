module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Projective

/-! Complete I.3.5.7, pp. 114–115. Lift the open comparison one
precision at a time. On the highest power of h, only the reduction
of the local comparison modulo h acts. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching

variable {R B I : Type} [CommRing R] [AddCommGroup B] [Module R B]
    {C L : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    {k : ∀ i, B →ₗ[R] C i} {j : ∀ i, L i →ₗ[R] C i}
    (g : ∀ i, B →ₗ[R] C i) (h : R) (m : ℕ)

/-- Simultaneously correct a lift so that each local comparison is integral.
The correction has exactly the prescribed factor of h. -/
theorem correct_element (approx : Approximation k j)
    (top : ∀ i x, h ^ m • g i x = h ^ m • k i x)
    (a : B) (ha : ∀ i, ∃ y : L i, ∃ z : C i, g i a - j i y = h ^ m • z) :
    ∃ x : B, ∀ i, g i (a - h ^ m • x) ∈ LinearMap.range (j i) := by
  choose y z hz using ha
  obtain ⟨x,hx⟩ := approx z
  refine ⟨x, fun i => ?_⟩
  obtain ⟨w,hw⟩ := hx i
  refine ⟨y i + h ^ m • w,?_⟩
  rw [map_add,map_smul,hw,smul_sub,← hz,map_sub,map_smul,top,
    ← add_sub_assoc,add_sub_cancel]

/-- Projectivity makes the correction linear on the original module, without
requiring a basis or a coherent choice of the initial local representatives. -/
theorem correct_map (approx : Approximation k j)
    (top : ∀ i x, h ^ m • g i x = h ^ m • k i x)
    {N : Type} [AddCommGroup N] [Module R N] [Module.Projective R N] (a : N →ₗ[R] B)
    (ha : ∀ v i, ∃ y : L i, ∃ z : C i, g i (a v) - j i y = h ^ m • z) :
    ∃ x : N →ₗ[R] B, ∀ v i, g i (a v - h ^ m • x v) ∈ LinearMap.range (j i) := by
  let u := a.comp (LinearMap.fst R N B) - h ^ m • LinearMap.snd R N B
  let D : Submodule R (N × B) :=
    ⨅ i, (LinearMap.range (j i)).comap ((g i).comp u)
  let f := (LinearMap.fst R N B).comp D.subtype
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨x,hx⟩ := correct_element g h m approx top (a v) (ha v)
    exact ⟨⟨(v,x),(Submodule.mem_iInf _).mpr hx⟩,rfl⟩
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨(LinearMap.snd R N B).comp (D.subtype.comp s),fun v i => ?_⟩
  have hi : g i (a (s v).val.1 - h ^ m • (s v).val.2) ∈ LinearMap.range (j i) :=
    (Submodule.mem_iInf _).mp (s v).property i
  rw [show (s v).val.1 = v from DFunLike.congr_fun hs v] at hi
  exact hi

end Masullo.ADII.Scholze.Patching
