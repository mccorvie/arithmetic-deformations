module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Pushout
public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange

/-! The perfect-prism pushout in II.3.8.4.1 represents indexed lifts of
the scalar extensions of the original affine coordinates. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory TauCeti PrimeComparison CrystallinePullback
open scoped Simplicial TensorProduct

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local instance primeForPushout (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "H" => @Prism.ideal p.val _ B' _ T.delta T.prism
local notation "C₁" => B' ⧸ H
local notation "Y" => adamsPullback G R p

section Base

variable [δ : DeltaRing p.val (CompletedBase G p)]

private theorem push_family (hD : D.IsCechAlexander)
    (hδ : ∀ b : B, δ.delta b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
    (Z : CommAlgCat.{u} C₁) (F : letI := T.delta; Change p (algebraMap B B') Y Z) :
    letI := T.delta
    ∃ (v : V.generators → Z) (P : Family p v) (e : P.rings ≅ L.charts),
      ∀ a x, (e.hom.app a).hom ((P.atDeg a).point.delta.delta x) =
        (L.stage a).delta.delta ((e.hom.app a).hom x) := by
  let := T.delta
  let v := fun i : V.generators => pullbackCoordinate G R p i.val
  let X (a : SimplexCategory) : RelativeMark p Y (D.algebras.obj a) :=
    { delta := (D.point a).delta
      prism := (D.point a).prism
      bounded := (D.point a).bounded
      ideal_eq := (D.point a).ideal_eq
      delta_base := fun b => ((D.point a).base_delta b).trans
        (congrArg (algebraMap B _) (hδ b).symm)
      mark := (D.point a).mark
      over_base := (D.point a).over }
  let M (a : SimplexCategory) : Model (R := Y) p (copies v a) :=
    { ring := D.algebras.obj a
      point := X a
      x := D.lift a
      residue := D.residue a
      universal := fun Q W t ht => by
        let W' : Marking (R := R) N p Q :=
          { delta := W.delta
            prism := W.prism
            bounded := W.bounded
            ideal_eq := W.ideal_eq
            base_delta := fun b => (W.delta_base b).trans (congrArg (algebraMap B Q) (hδ b))
            mark := W.mark
            over := W.over_base }
        exact hD a Q W' t ht }
  have lift (a : SimplexCategory) : ∃ W : RelativeMark p Z (L.charts.obj a),
      W.delta = (L.stage a).delta ∧ F.Over (X a) W (L.fromChart a) := by
    let := (L.stage a).delta
    apply F.point (X a) _ (L.stage a).prism (L.stage a).bounded _ _ _
      (L.base a) (L.delta a)
    · rw [T.generated, Ideal.map_span, Set.image_singleton]
      exact (L.stage a).ideal_eq
    · exact ⟨fun b => ((L.stage a).over b).symm⟩
  choose W hW hi using lift
  let V' (Q : CommAlgCat.{u} B') (U : RelativeMark p Z Q) : T.Stage Q :=
    { delta := U.delta
      prism := U.prism
      bounded := U.bounded
      ideal_eq := by rw [U.ideal_eq, T.generated, Ideal.map_span, Set.image_singleton]
      over := U.delta_base }
  let P : Family p (fun j => F.u (v j)) :=
    ⟨fun a => pushModel (M a) (W a) (L.fromChart a) (hi a) (by
      intro Q U g hg
      rw [hW a]
      exact L.universal a Q (V' Q U) g hg.1 hg.2.1)⟩
  have hn {a b : SimplexCategory} (θ : a ⟶ b) :
      P.rings.map θ = L.charts.map θ := by
    have h : Respects (X a) (X b) (D.algebras.map θ) := D.compatible θ
    let w := fun j : Fin (a.len+1) × V.generators => L.fromChart b (D.lift b (θ.toOrderHom j.1, j.2))
    have hw : ∀ i, Ideal.Quotient.mk _ (w i) = (W b).mark (F.u (copies v a i)) := by
      intro i
      exact ((hi b).2.2 _ _ (D.residue b (θ.toOrderHom i.1, i.2)).symm).symm
    have e := (F.transfer (M a) (W b) w hw).unique
      ⟨(hi a).post (P.step_spec θ).1, (P.step_spec θ).2⟩
      ⟨(hi b).pre h, fun j => congrArg (L.fromChart b) (D.substitution θ j)⟩
    apply (L.pushout a).hom_ext hD (L.stage b)
    intro x
    exact (RingHom.congr_fun e x).trans (L.substitutes θ x).symm
  refine ⟨_, P, NatIso.ofComponents (fun a => Iso.refl (L.charts.obj a)) ?_, ?_⟩
  · intro a b θ
    exact (Category.comp_id _).trans ((hn θ).trans (Category.id_comp _).symm)
  · intro a x
    exact congrArg (fun d : DeltaRing p.val (L.charts.obj a) => d.delta x) (hW a)

end Base


/-- The actual completed bounded-prism pushout is a relative Čech
presentation on the scalar extension of the Adams pullback. The index set
is preserved even if some coordinates become equal. -/
public theorem laurent_family [Fact p.val.Prime] (hD : D.IsCechAlexander) :
    letI := T.delta
    letI : Algebra C C₁ := T.residue.toAlgebra
    let Z := CommAlgCat.of C₁ (C₁ ⊗[C] Y)
    ∃ (v : V.generators → Z) (P : Family p v) (e : P.rings ≅ L.charts),
      ∀ a x, (e.hom.app a).hom ((P.atDeg a).point.delta.delta x) =
        (L.stage a).delta.delta ((e.hom.app a).hom x) := by
  let := T.delta
  let : Algebra C C₁ := T.residue.toAlgebra
  let Z := CommAlgCat.of C₁ (C₁ ⊗[C] Y)
  obtain ⟨δ, hδ, hb⟩ := T.compatible_delta
  let := δ
  obtain ⟨F⟩ := Change.of_tensor (p := p) (b := algebraMap B B') ⟨fun b => (hb b).symm⟩
    T.extended T.residue (fun _ => rfl) Y Z AlgEquiv.refl
  exact push_family L hD hδ Z F

end Masullo.ADIV.Interpolation.NearbyCycles
