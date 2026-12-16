module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Families

/-! Complete II.3.8.4.1. Independence of the chosen relative Čech coordinates. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory PrimeComparison AlgebraicTopology TauCeti CrystallinePullback
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D E : RelativeCech p R)

private def presentation : Family p (fun i : D.generators => i.val) where
  atDeg a :=
    { ring := D.rings.obj a
      point := D.point a
      x := D.lifts a
      residue := D.residue a
      universal := by
        intro Q Z w hw
        obtain ⟨f, ⟨hδ,hv,hr⟩, hu⟩ := D.universal a Q Z w hw
        exact ⟨f, ⟨⟨hδ,hr⟩, hv⟩, fun g hg => hu g ⟨hg.1.1,hg.2,hg.1.2⟩⟩ }

/-- The prescribed simplex maps respect the whole residue map. On
generators this follows from substitution, and on scalars from the marking. -/
public theorem simplex_respects {a b : SimplexCategory} (θ : a ⟶ b) :
    Respects (D.point a) (D.point b) (D.rings.map θ) := by
  let g := (D.rings.map θ).hom
  let A := H.map (algebraMap T (D.rings.obj a))
  let B := H.map (algebraMap T (D.rings.obj b))
  have hab : A ≤ B.comap g.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    exact le_of_eq ((Ideal.map_map _ _).trans (congrArg (fun m => H.map m) g.comp_algebraMap))
  let f := Ideal.quotientMap B g.toRingHom hab
  have he : f.comp (D.point a).mark = (D.point b).mark := by
    refine RingHom.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin (T ⧸ H) (D.generators : Set R) := by
      rw [D.generates]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem r hr =>
      let j : Fin (a.len+1) × D.generators := (0, ⟨r, hr⟩)
      rw [RingHom.comp_apply, show (D.point a).mark r = _ from (D.residue a j).symm]
      change Ideal.Quotient.mk B ((D.rings.map θ).hom (D.lifts a j)) = _
      rw [D.substitution]
      exact D.residue b _
    | algebraMap r =>
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [RingHom.comp_apply, (D.point a).over_base, (D.point b).over_base]
      exact congrArg (Ideal.Quotient.mk B) (g.commutes t)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨D.natural_delta θ, fun r y hy => ?_⟩
  rw [← he, RingHom.comp_apply, hy]
  rfl

private theorem step_eq {a b : SimplexCategory} (θ : a ⟶ b) :
    (presentation D).rings.map θ = D.rings.map θ := by
  apply ((presentation D).atDeg a).ext ((Family.step_spec _ θ).1) (simplex_respects D θ)
  intro i
  exact ((Family.step_spec _ θ).2 i).trans (D.substitution θ i).symm


private def reindex : D.rings ≅ (presentation D).rings :=
  NatIso.ofComponents (fun a => Iso.refl (D.rings.obj a)) fun θ => by
    exact (Category.comp_id _).trans ((step_eq D θ).symm.trans (Category.id_comp _).symm)

/-- A comparison preserving δ and the markings which is a cochain
equivalence after an arbitrary functor on affine test algebras. -/
public theorem marked_comparison {C : Type*} [Category* C] [Abelian C]
    (W : CommAlgCat.{u} T ⥤ C) :
    ∃ f : D.rings ⟶ E.rings, (∀ a, Respects (D.point a) (E.point a) (f.app a)) ∧
      QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight f W)) := by
  obtain ⟨f, hf, h⟩ := (presentation D).comparison_map (presentation E) W
  refine ⟨(reindex D).hom ≫ f ≫ (reindex E).inv, ?_, ?_⟩
  · exact hf
  · rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp,
      Functor.map_comp, Functor.map_comp]
    infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles
