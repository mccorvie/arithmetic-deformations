module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Overlap

/-! Complete I.3.5.7, p. 112. The two projections of the overlap
carry all the source variables to their prescribed values. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative MvPolynomial
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
theorem polynomial_change {T : PDTest p} (a : A.test.B →+* T.B) (ad : IsDeltaMap p a)
    (aq : a A.test.q = T.q) (M : FreePoint T (fun i => a (A.left (F.lift.t i))))
    (j : E.test.B →+* M.W.B) (jd : IsDeltaMap p j)
    (hj : M.i.comp a = j.comp (A.toTest E.bc))
    (ht : ∀ i, j (E.left (F.lift.t i)) = M.t i) :
    ∀ z, M.g (MvPolynomial.map a z) = j (tripleEval A E z) := by
  let := structureMap (Fin d) A.test.preg
  let := structureMap (Fin d) T.preg
  let c := fun i => A.left (F.lift.t i)
  let x := fun i => E.left (F.lift.t i)
  let f := A.toTest E.bc
  have hf : IsDeltaMap p f := (A.toTest_spec E.bc).1
  have hq : f A.test.q = E.test.q := (includePair A E).toric
  have hc (i) : x i - f (c i) ∈ E.test.J := by
    unfold f c x
    rw [← RingHom.comp_apply,(A.toTest_spec E.bc).2.2.1]
    exact E.ab.agree _
  apply RingHom.congr_fun (f := M.g.comp (MvPolynomial.map a)) (g := j.comp (tripleEval A E))
  apply polynomial_unique (T := A.test) (U := M.W) c _ _ (M.gd.comp (Relative.map_delta a d ad))
    (jd.comp (evaluate_delta f c x hf E.ab.x))
  · rw [RingHom.comp_apply,map_C,M.gc]
    exact (congrArg M.i aq).trans M.iq
  · intro b
    rw [RingHom.comp_apply,map_C,M.gc,RingHom.comp_apply,evaluate_coeff]
    exact RingHom.congr_fun hj b
  · intro i
    rw [RingHom.comp_apply,map_X,M.gt,RingHom.comp_apply,evaluate_zero,ht]
  · intro i
    rw [RingHom.comp_apply,relation_map a c ad aq]
    exact M.zero i
  · intro i
    exact (congrArg j (evaluate_relation f c x hf hq E.ab.x hc i 0)).trans (map_zero j)

variable
  {Z : (framed F p).FullSubcategory} (a : pair A ⟶ Z.obj)
  (M : FreePoint Z.obj.test (fun i => a.map (A.left (F.lift.t i))))

theorem overlap_lift {T : (framed F p).FullSubcategory}
    (f : Z ⟶ T) (g : triple E ⟶ T)
    (h : a ≫ f.hom = includePair A E ≫ g.hom) :
    ∃ v : M.W.B →+* T.obj.test.B, IsDeltaMap p v ∧
      M.W.J ≤ T.obj.test.J.comap v ∧ v.comp M.i = f.hom.map ∧
      ∀ j, v (M.t j) = g.hom.map (E.left (F.lift.t j)) := by
  apply M.lift _ _ _ f.hom.delta f.hom.toric f.hom.ideal
  · intro i
    erw [← g.hom.delta.map_delta,E.ab.x,map_zero]
  · intro i
    have he : f.hom.map.comp a.map = g.hom.map.comp (A.toTest E.bc) := congrArg PDChart.Hom.map h
    have h' := RingHom.congr_fun he (A.left (F.lift.t i))
    change f.hom.map (a.map (A.left (F.lift.t i))) = g.hom.map _ at h'
    erw [← RingHom.comp_apply (A.toTest E.bc) A.left,(A.toTest_spec E.bc).2.2.1] at h'
    erw [h',← map_sub]
    exact g.hom.ideal (E.ab.agree _)

end Masullo.ADII.Scholze.TaylorCrystal
