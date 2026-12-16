module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Cech
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-! Complete II.3.8.4.1. The same relative marked affine tests can use
coordinates from the smooth algebra before completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles
open CategoryTheory TauCeti PrimeComparison CrystallinePullback AlgebraicTopology
universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R Z : CommAlgCat.{u} (T ⧸ H)}
    {A B : CommAlgCat.{u} T} {e : T} (u : R ⟶ Z)

private theorem complete_residue (he : H = Ideal.span {e}) (X : RelativeMark p R A) :
    let W := A ⧸ H.map (algebraMap T A)
    IsAdicComplete (Ideal.span {(p.val : W)}) W := by
  let := X.delta
  have hi : X.prism.ideal = Ideal.span {algebraMap T A e} := by
    rw [X.ideal_eq, he, Ideal.map_span, Set.image_singleton]
  have hc := boundedPrism_residue_complete X.prism X.bounded ⟨_, hi⟩
  rw [X.ideal_eq] at hc
  exact hc

private def preMark (X : RelativeMark p Z A) : RelativeMark p R A :=
  { X with
    mark := X.mark.comp u.hom.toRingHom
    over_base := fun t => (congrArg X.mark (u.hom.commutes _)).trans (X.over_base t) }

private theorem extendMark (he : H = Ideal.span {e}) (hu : CompleteTests p.val u.hom.toRingHom)
    (X : RelativeMark p R A) :
    ∃ Y : RelativeMark p Z A, Y.delta = X.delta ∧ ∀ r, Y.mark (u.hom r) = X.mark r := by
  have := complete_residue he X
  obtain ⟨a, ha, _⟩ := hu _ X.mark
  refine ⟨{ X with mark := a, over_base := ?_ }, rfl, RingHom.congr_fun ha⟩
  intro t
  rw [← u.hom.commutes]
  exact (RingHom.congr_fun ha _).trans (X.over_base t)

private theorem respects_extension (he : H = Ideal.span {e})
    (hu : CompleteTests p.val u.hom.toRingHom)
    {X : RelativeMark p R A} {Y : RelativeMark p Z A}
    (hd : Y.delta = X.delta) (h : ∀ r, Y.mark (u.hom r) = X.mark r)
    (W : RelativeMark p Z B) (f : A ⟶ B) (hf : Respects X (preMark u W) f) :
    Respects Y W f := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [hd]
    exact hf.1 x
  let i := Ideal.quotientMap (H.map (algebraMap T B)) f.hom.toRingHom
    (show H.map (algebraMap T A) ≤ _ from by
      rw [← Ideal.map_le_iff_le_comap]
      exact le_of_eq ((Ideal.map_map _ _).trans (congrArg (fun m => H.map m) f.hom.comp_algebraMap)))
  have := complete_residue he W
  have hi : W.mark = i.comp Y.mark := by
    apply hu.ext
    refine RingHom.ext fun r => ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.mark r)
    change W.mark (u.hom r) = i (Y.mark (u.hom r))
    rw [h, ← hx]
    exact hf.2 r _ hx.symm
  intro z x hx
  rw [hi, RingHom.comp_apply, hx]
  rfl


/-- Comparison to an indexed presentation after changing the affine model
by a map which is invisible on complete tests. -/
public theorem completed_comparison (D : RelativeCech p R)
    (he : H = Ideal.span {e}) (hu : CompleteTests p.val u.hom.toRingHom)
    {I : Type u} {v : I → Z} (P : Family p v)
    {C : Type*} [Category* C] [Abelian C] (W : CommAlgCat.{u} T ⥤ C) :
    ∃ f : D.rings ⟶ P.rings,
      (∀ a x, (f.app a).hom ((D.point a).delta.delta x) =
        (P.atDeg a).point.delta.delta ((f.app a).hom x)) ∧
      QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f W)) := by
  choose X hδ hX using fun a => extendMark u he hu (D.point a)
  let M : Family p (fun j : D.generators => u.hom j.val) :=
    ⟨fun a =>
      { ring := D.rings.obj a
        point := X a
        x := D.lifts a
        residue := fun j => (D.residue a j).trans (hX a _).symm
        universal := fun Q Y w hw => by
          obtain ⟨f, ⟨hd,hv,hr⟩, uniq⟩ := D.universal a Q (preMark u Y) w hw
          refine ⟨f, ⟨respects_extension u he hu (hδ a) (hX a) Y f ⟨hd,hr⟩, hv⟩, ?_⟩
          intro g hg
          refine uniq g ⟨?_, hg.2, fun r x hx => ?_⟩
          · rw [← hδ a]
            exact hg.1.1
          · exact hg.1.2 (u.hom r) x ((hX a r).trans hx) }⟩
  have hm {a b : SimplexCategory} (θ : a ⟶ b) :
      M.rings.map θ = D.rings.map θ := by
    have hf : Respects (D.point a) (preMark u (X b)) (D.rings.map θ) := by
      refine ⟨?_, fun r x hx => (hX b r).trans ((simplex_respects D θ).2 _ _ hx)⟩
      change ∀ x, _ = (X b).delta.delta _
      rw [hδ b]
      exact D.natural_delta θ
    apply (M.atDeg a).ext (M.step_spec θ).1
      (respects_extension u he hu (hδ a) (hX a) _ _ hf)
    intro i
    exact ((M.step_spec θ).2 i).trans (D.substitution θ i).symm
  let j : D.rings ≅ M.rings :=
    NatIso.ofComponents (fun a => Iso.refl (D.rings.obj a)) fun θ =>
      (Category.comp_id _).trans ((hm θ).symm.trans (Category.id_comp _).symm)
  obtain ⟨f, hf, h⟩ := M.comparison_map P W
  refine ⟨j.hom ≫ f, ?_, ?_⟩
  · intro a x
    rw [← hδ a]
    exact (hf a).1 x
  · rw [Functor.whiskerRight_comp, Functor.map_comp]
    infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles
