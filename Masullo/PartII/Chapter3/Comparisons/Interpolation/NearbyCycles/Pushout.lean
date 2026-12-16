module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Residues

/-! Complete II.3.8.4.1. Transport of a marked family along a pushout of prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles
open CategoryTheory TauCeti PrimeComparison CrystallinePullback

universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}
    {R : CommAlgCat.{u} (T ⧸ H)} {Y : CommAlgCat.{u} (S ⧸ K)}
    {b : T →+* S} {I : Type u} {v : I → R}
    {F : Change p b R Y} {A : CommAlgCat.{u} S}

/-- A pushout of the underlying δ-rings of a presentation represents
the same indexed coordinates after scalar extension. -/
@[expose] public def pushModel (M : Model p v) (Z : RelativeMark p Y A)
    (i : M.ring →+* A) (hi : F.Over M.point Z i)
    (hu : ∀ (Q : CommAlgCat.{u} S) (W : RelativeMark p Y Q)
      (g : M.ring →+* Q), F.Over M.point W g →
      ∃! k : A ⟶ Q, k.hom.toRingHom.comp i = g ∧
        ∀ x, k.hom (Z.delta.delta x) = W.delta.delta (k.hom x)) :
    Model p (fun j => F.u (v j)) where
  ring := A
  point := Z
  x j := i (M.x j)
  residue j := (hi.2.2 _ _ (M.residue j).symm).symm
  universal Q W w hw := by
    obtain ⟨g, ⟨hg, he⟩, uniq⟩ := F.transfer M W w hw
    obtain ⟨k, ⟨hk, hd⟩, unique⟩ := hu Q W g hg
    have hr := F.descend hi k hd (hk.symm ▸ hg)
    refine ⟨k, ⟨hr, fun j => (RingHom.congr_fun hk _).trans (he j)⟩, ?_⟩
    intro f hf
    exact unique f ⟨uniq _ ⟨hi.post hf.1, hf.2⟩, hf.1.1⟩

end Masullo.ADIV.Interpolation.NearbyCycles
