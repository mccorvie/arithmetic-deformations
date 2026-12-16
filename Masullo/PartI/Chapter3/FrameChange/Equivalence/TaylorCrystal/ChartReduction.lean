module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Projection
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7. Integral specialization of a single chart. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

local notation "D(" R ")" => S ⊗[ℤ] R
variable {p e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : ZFrame e R} (H : Chart G p)

private theorem lift_chart (m : ℕ) :
    ∃ t : H.T.B →+* L(R,m,p), t.comp H.a = π(R,m,p) := by
  let u := π(R,m,p)
  let i := algebraMap D(R) Ah(R)
  let v := u.comp i
  let I := pI(p,L(R,m,p)) ⊔ Ideal.span {u (algebraMap S Ah(R) h)}
  have := complete_p p Am(R,m)
  have : IsAdicComplete I L(R,m,p) := by
    apply IsAdicComplete.sup_span_singleton_of_pow_mem (k := m)
    have he : Ideal.Quotient.mk (hIdeal(Ah(R)) ^ m) ((algebraMap S Ah(R) h) ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
    rw [← map_pow,show u _ = _ from RingHom.comp_apply _ _ _,he,map_zero]
    exact Ideal.zero_mem _
  have hm : (Ideal.span {(p : D(R)),algebraMap S D(R) h}).map v ≤ I := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,
      RingHom.comp_apply,← IsScalarTower.algebraMap_apply,Ideal.span_insert]
  let a := AdicCompletion.liftOfComplete v hm
  let t := a.comp H.ring.symm.toRingHom
  have ht : (t.comp H.a).comp i = v := by
    apply RingHom.ext
    intro x
    change a (H.ring.symm (H.a (i x))) = v x
    rw [H.coeff,H.ring.symm_apply_apply]
    exact AdicCompletion.liftOfComplete_algebraMap _ _ _
  have aux (b : Ah(R) →+* L(R,m,p)) (hb : b.comp i = v) :
      (hIdeal(D(R))).map i ≤ I.comap b := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,hb,Ideal.map_span,Set.image_singleton,
      RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
    exact le_sup_right
  exact ⟨t,AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (aux _ ht) (aux u rfl) ht⟩

private theorem surj_chart (m : ℕ) (t : H.T.B →+* L(R,m,p)) (ht : t.comp H.a = π(R,m,p)) :
    Function.Surjective t := by
  have := test_complete_p H.T
  have := complete_p p Am(R,m)
  have he : (pI(p,H.T.B)).map t = pI(p,L(R,m,p)) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  have : IsHausdorff ((pI(p,H.T.B)).map t) L(R,m,p) := by rw [he]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := pI(p,H.T.B))
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton _) 1 x
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨H.a w,?_⟩
  rw [RingHom.comp_apply,← RingHom.comp_apply t,ht]
  symm
  apply Ideal.Quotient.eq.mpr
  rw [he]
  rw [Ideal.map_pow,pow_one,Ideal.map_span,Set.image_singleton,map_natCast] at hy
  exact hy

theorem chart_reduction {d : ℕ} {F : ZFrame d R} (B : MixedTest F G p)
    (A : MixedTest G G p) (m : ℕ) :
    ∃ t : H.T.B →+* L(R,m,p), t.comp H.a = π(R,m,p) ∧ Function.Surjective t ∧
      (ι(R,m,p)).comp t = (B.diagonal m).comp (H.right B) := by
  obtain ⟨t,ht⟩ := lift_chart H m
  refine ⟨t,ht,surj_chart H m t ht,?_⟩
  have aux (f : H.T.B →+* C(R,m,p)) (hf : f.comp H.a = r(R,m,p))
      {n : ℕ} (hb : ∀ z, ∃ y, (p : C(R,m,p)) ^ n * f z = ι(R,m,p) y) :
      f = (A.diagonal m).comp (H.right A) := by
    have h : f.comp (H.project A) = A.diagonal m := by
      apply A.diagonal_unique m _ _ _ (fun z => hb (H.project A z))
      · rw [RingHom.comp_assoc,H.project_left,hf]
      · rw [RingHom.comp_assoc,H.project_right,hf]
    rw [← h,RingHom.comp_assoc,H.split,RingHom.comp_id]
  refine (aux _ ?_ (n := 0) ?_).trans (aux _ ?_ (fun z => (B.diagonal_spec m).2.2.2
    (H.right B z))).symm
  · rw [RingHom.comp_assoc,ht]
  · intro z
    exact ⟨t z,by rw [pow_zero,one_mul]; rfl⟩
  · rw [RingHom.comp_assoc,(H.right_spec B).2,(B.diagonal_spec m).2.1]

end Masullo.ADII.Scholze.TaylorCrystal
