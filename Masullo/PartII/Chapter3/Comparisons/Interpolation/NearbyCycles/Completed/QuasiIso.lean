module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Diagram

/-! Complete II.3.8.4.1. The canonical map to the punctured completed
perfection induces a quasi-isomorphism on Artin–Schreier fibres, for
an arbitrary relative Čech–Alexander diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory TauCeti PrimeComparison ArtinSchreier

universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R}
    {e : T} (E : RelativeLaurent D e)

local notation "U" => forget₂ (CommAlgCat T) CommRingCat

private theorem term_row (e : T) (A : CommAlgCat.{u} T) (B : CommRingCat.{u})
    (l : A →+* B) (hl : letI := l.toAlgebra; IsLocalization (orbit p e A) B)
    [DeltaRing p.val A] (Q : Prism p.val A) (he : Q.ideal = Ideal.span {algebraMap T A e})
    (f : B ⟶ (perfectOpen p e).obj A) (hf : ∀ x : A, f.hom (l x) = toOpen p e A x) :
    Perfection.Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val)
      (((modPrime p).map f).hom) := by
  let C := (U).obj A
  let π := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
  let t : (modPrime p).obj C := π (algebraMap T A e)
  let : Algebra ((modPrime p).obj C) ((modPrime p).obj B) :=
    (Ideal.quotientMap (Ideal.span {(p.val : B)}) l
      (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
  have : IsLocalization.Away t ((modPrime p).obj B) := reduced_localizes p e A B l hl
  refine row_puncture p C t (reduction_complete p e A Q he) ((modPrime p).map f).hom ?_
  intro a
  obtain ⟨x, rfl⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) a
  exact congrArg (Ideal.Quotient.mk (Ideal.span {(p.val : (perfectOpen p e).obj A)})) (hf x)

/-- The comparison is a quasi-isomorphism without any hypothesis on
the smoothness of R or the flatness of the terms of its presentation. -/
public theorem quasiIso_toCompleted (he : H = Ideal.span {e}) :
    QuasiIso ((alternatingFibre p).map (toCompleted E)) := by
  apply Perfection.quasiIso_alternatingFibre
  intro a
  let := (D.point a).delta
  have h : (D.point a).prism.ideal = Ideal.span {algebraMap T (D.rings.obj a) e} := by
    refine (D.point a).ideal_eq.trans ((congrArg (Ideal.map (algebraMap T (D.rings.obj a))) he).trans ?_)
    rw [Ideal.map_span, Set.image_singleton]
  exact term_row e (D.rings.obj a) (E.rings.obj a) (E.loc a) (E.localizes a)
    (D.point a).prism h ((toCompleted E).app a) (toCompleted_loc E a)

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
