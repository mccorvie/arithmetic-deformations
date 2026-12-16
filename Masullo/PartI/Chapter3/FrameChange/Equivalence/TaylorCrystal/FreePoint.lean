module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Tested
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FinitePresentation
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7, p. 112. Freely adjoin one toric point with
fixed reductions of its coordinates in the full diagram of tests. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {p d : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- Presentation and mapping property of the test used on repeated overlaps. -/
structure FreePoint (T : PDTest p) (c : Fin d → T.B) where
  W : PDTest p
  bound : DivisionBound (I(W)) (QCrys.qInteger W.q p)
  i : T.B →+* W.B
  idelta : IsDeltaMap p i
  iq : i T.q = W.q
  ideal : T.J ≤ W.J.comap i
  t : Fin d → W.B
  td : ∀ j, delta p (t j) = 0
  ti : ∀ j, t j - i (c j) ∈ W.J
  g : P(T) →+* W.B
  gd : letI := structureMap (Fin d) T.preg; IsDeltaMap p g
  gc : ∀ a, g (C a) = i a
  gt : ∀ j, g (X (j,0)) = t j
  zero : ∀ j, g (relation _ T.preg T.q c j 0) = 0
  dense : ∀ n : ℕ, ∀ y : W.B, ∃ z, y - g z ∈ I(W) ^ n
  ker : ∀ n : ℕ, ∀ z, g z ∈ I(W) ^ n →
    z ∈ (I(T) ^ n).map C ⊔ integral T.preg T.q c
  lift : ∀ (U : PDTest p) (f : T.B →+* U.B) (x : Fin d → U.B),
    IsDeltaMap p f → f T.q = U.q → T.J ≤ U.J.comap f →
    (∀ j, delta p (x j) = 0) → (∀ j, x j - f (c j) ∈ U.J) →
    ∃ v : W.B →+* U.B, IsDeltaMap p v ∧ W.J ≤ U.J.comap v ∧
      v.comp i = f ∧ ∀ j, v (t j) = x j

private theorem poly_ker (n : ℕ) (z : P(T))
    (hz : poly T c z ∈ Ideal.span {↑p,base T c T.q - 1} ^ n) :
    z ∈ (I(T) ^ n).map C ⊔ integral T.preg T.q c := by
  rw [← map_joint,← Ideal.map_pow,poly,RingHom.comp_apply,
    AdicCompletion.algebraMap_mem_map_pow_iff,joint,← Ideal.map_pow,← Ideal.map_pow,
    ← Ideal.mem_comap,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hz
  let L := integral T.preg T.q c
  rw [show Ideal.comap (Ideal.Quotient.mk L) ⊥ = L from Ideal.mk_ker] at hz
  exact hz

theorem free_point (h : DivisionBound (I(T)) (QCrys.qInteger T.q p)) :
    Nonempty (FreePoint T c) := by
  let := completedDelta T c
  let W := test T c h
  let t := fun j => poly T c (X (j,0))
  let S : Set W.B := base T c '' (T.J : Set T.B) ∪ Set.range fun j => t j - base T c (c j)
  let V := tighten W S
  have hi : T.J ≤ V.J.comap (base T c) := fun x hx =>
    tested_mem W S (preimage_map (U := W) (base T c) (base_delta T c) rfl hx)
      (Or.inl ⟨x,hx,rfl⟩)
  have ht (j) : t j - base T c (c j) ∈ V.J := by
    have he : t j - base T c (c j) ∈ QCrys.frobeniusPreimageIdeal p (base T c T.q) :=
      QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_,(new_relation T c j).symm⟩
    exact tested_mem W S he (Or.inr (Set.mem_range_self j))
  refine ⟨V,divisionBound_qInteger T c h,base T c,base_delta T c,rfl,hi,t,new_toric T c,ht,
    poly T c,poly_delta T c,fun _ => rfl,fun _ => rfl,fun j => poly_zero T c j 0,
    dense_poly T c,poly_ker T c,?_⟩
  intro U f x hf hq hfi hx hc
  obtain ⟨v,hv,he⟩ := extension c f x hf hq hx hc
  have vi : v.comp (base T c) = f := RingHom.ext fun a =>
    (RingHom.congr_fun he (C a)).trans (evaluate_coeff f c x a)
  have vt (j) : v (t j) = x j :=
    (RingHom.congr_fun he (X (j,0))).trans (evaluate_zero f c x j)
  have vq : v W.q = U.q := (RingHom.congr_fun vi T.q).trans hq
  refine ⟨v,hv,?_,vi,vt⟩
  intro z hz
  apply hz.2 U v hv vq
  rintro _ (⟨a,ha,rfl⟩ | ⟨j,rfl⟩)
  · change (v.comp (base T c)) a ∈ U.J
    rw [vi]
    exact hfi ha
  · change v (t j - base T c (c j)) ∈ U.J
    rw [map_sub,vt,← RingHom.comp_apply,vi]
    exact hc j

end Masullo.ADII.Scholze.TaylorCrystal.Relative
