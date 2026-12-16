module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SquareMap
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.EtalePoint

/-! Complete I.3.5.7, p. 112. Existence of the actual mixed overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
  {Z : (framed F p).FullSubcategory} (a : pair A ⟶ Z.obj)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem square_exists
    (hZ : DivisionBound (I(Z.obj.test)) (QCrys.qInteger Z.obj.test.q p)) :
    Nonempty (Square A E a) := by
  let c := fun i => A.left (F.lift.t i)
  obtain ⟨M⟩ := free_point Z.obj.test (a.map ∘ c) hZ
  let b := M.i.comp (a.map.comp A.left)
  have hb : b (algebraMap S Ah(R) Polynomial.X) = M.W.q :=
    (congrArg M.i ((congrArg a.map A.endpoints.first).trans a.toric)).trans M.iq
  obtain ⟨l,hl,ht,ha⟩ := point_lift F M.W b hb M.t M.ti
  let W : (framed F p).FullSubcategory :=
    ⟨⟨M.W,l,hl⟩,fun i => by change delta p (l (F.lift.t i)) = 0; rw [ht,M.td]⟩
  have hlabel (x) : M.i (Z.obj.lift x) - l x ∈ M.W.J := by
    have h : M.i (a.map (A.left x) - Z.obj.lift x) ∈ M.W.J := M.ideal (a.label x)
    rw [map_sub] at h
    rw [← neg_sub]
    exact (show l x - M.i (Z.obj.lift x) ∈ M.W.J from by
      rw [← sub_add_sub_cancel _ (b x)]
      exact M.W.J.add_mem (ha x) h) |> neg_mem
  let i : Z ⟶ W := ObjectProperty.homMk ⟨M.i,M.idelta,M.ideal,M.iq,hlabel⟩
  obtain ⟨j,⟨hj,hjl⟩,_⟩ := factor A E (X := W) (a ≫ i.hom)
  have hjt (r) : j.hom.map (E.left (F.lift.t r)) = M.t r :=
    (RingHom.congr_fun hjl _).trans (ht r)
  have hjm : M.i.comp a.map = j.hom.map.comp (A.toTest E.bc) := congrArg PDChart.Hom.map hj.symm
  refine ⟨W,i,j,hj.symm,?_,M.bound,M.g,M.gc,
    polynomial_change A E a.map a.delta a.toric M j.hom.map j.hom.delta hjm hjt, M.dense,?_⟩
  · intro T f g he
    obtain ⟨v,vd,vi,vf,vt⟩ := overlap_lift A E a M f g he
    have vq : v M.W.q = T.obj.test.q :=
      (congrArg v M.iq.symm).trans ((RingHom.congr_fun vf _).trans f.hom.toric)
    have vl (x) : v (l x) - T.obj.lift x ∈ T.obj.test.J := by
      have h : v (M.i (Z.obj.lift x) - l x) ∈ T.obj.test.J := vi (hlabel x)
      rw [map_sub,← RingHom.comp_apply,vf] at h
      simpa only [sub_sub_sub_cancel_left] using T.obj.test.J.sub_mem (f.hom.label x) h
    let w : W ⟶ T := ObjectProperty.homMk ⟨v,vd,vi,vq,vl⟩
    have hw : i ≫ w = f := by
      apply ObjectProperty.hom_ext
      exact PDChart.Hom.ext vf
    refine ⟨w,hw,triple_ext A E _ _ ?_ ?_⟩
    · change includePair A E ≫ (j.hom ≫ w.hom) = _
      rw [← Category.assoc,hj,Category.assoc]
      exact (congrArg (fun z : Z ⟶ T => a ≫ z.hom) hw).trans he
    · intro r
      exact (congrArg v (hjt r)).trans (vt r)
  · intro n x hx
    erw [integral_map a.map c a.delta a.toric]
    exact M.ker n x hx

end Masullo.ADII.Scholze.TaylorCrystal
