module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation

/-! Complete II.3.8.4.1. The relative presentation of the coefficient ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory PrimeComparison TauCeti
universe u

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For the base algebra the
empty generator family gives the constant Čech–Alexander presentation. -/
@[expose] public def cech (p : Nat.Primes) [Fact p.val.Prime]
    {T : Type u} [CommRing T] [δ : DeltaRing p.val T] (P : Prism p.val T) (hP : P.IsBounded) :
    RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal)) := by
  let k := T ⧸ P.ideal
  let U := CommAlgCat.of T T
  have hmap : P.ideal.map (algebraMap T U) = P.ideal := by rw [Algebra.algebraMap_self, Ideal.map_id]
  let em := Ideal.quotEquivOfEq hmap.symm
  have hem (x : T) : em (Ideal.Quotient.mk P.ideal x) = Ideal.Quotient.mk _ x :=
    Ideal.quotEquivOfEq_mk hmap.symm x
  let Z : RelativeMark p (CommAlgCat.of k k) U :=
    { delta := δ
      prism := P
      bounded := hP
      ideal_eq := hmap.symm
      delta_base := fun x => by rw [Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
      mark := em.toRingHom
      over_base := hem }
  refine
    { generators := ∅
      generates := ?_
      rings := (Functor.const _).obj U
      point := fun _ => Z
      lifts := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      residue := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      substitution := fun _ i => (Finset.notMem_empty i.2.val i.2.property).elim
      natural_delta := fun _ _ => rfl
      universal := ?_ }
  · rw [Finset.coe_empty, Algebra.adjoin_empty]
    exact top_unique fun x _ => (⊥ : Subalgebra k k).algebraMap_mem x
  · intro a Q W v _
    let g : U ⟶ Q := CommAlgCat.ofHom (Algebra.ofId T Q)
    refine ⟨g, ⟨fun x => (W.delta_base x).symm,
      fun i => (Finset.notMem_empty i.2.val i.2.property).elim, ?_⟩, ?_⟩
    · intro x y hxy
      have hx : x = Ideal.Quotient.mk P.ideal y := em.injective (hxy.trans (hem y).symm)
      rw [hx]
      exact W.over_base y
    · intro q _
      apply CommAlgCat.hom_ext
      exact AlgHom.ext fun x => q.hom.commutes x

variable (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
local notation "φ" => DeltaRing.frobenius p.val T

/-- The full multiplicative set of denominators on the integral Laurent open. -/
@[expose] public def orbit (e : T) : Submonoid T :=
  Submonoid.closure (Set.range (fun n : ℕ => φ^[n] e))

private theorem stable (e : T) : orbit p e ≤ (orbit p e).comap (φ) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  exact Submonoid.subset_closure ⟨n+1, Function.iterate_succ_apply' _ _ _⟩

/-- The induced Frobenius on the localized coefficient ring. -/
public def frobenius (e : T) (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E] : E →+* E :=
  IsLocalization.map E (φ) (stable p e)

/-- On integral functions the localized Frobenius is the given δ-ring lift. -/
public theorem frobenius_apply (e : T) (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E] (x : T) :
    frobenius p e E (algebraMap T E x) = algebraMap T E (φ x) :=
  IsLocalization.map_eq _ _

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The constant presentation
localizes to the constant orbit localization, with its induced Frobenius. -/
@[expose] public def laurent (P : Prism p.val T) (hb : P.IsBounded) (e : T)
    (E : Type u) [CommRing E] [Algebra T E] [IsLocalization (orbit p e) E] :
    RelativeLaurent (cech p P hb) e where
  rings := (Functor.const _).obj (CommRingCat.of E)
  loc _ := algebraMap T E
  localizes _ := by
    change @IsLocalization T _ (orbit p e) E _ (algebraMap T E).toAlgebra
    rw [toAlgebra_algebraMap]
    infer_instance
  natural _ _ := rfl
  frob := (Functor.const _).map (CommRingCat.ofHom (frobenius p e E))
  frob_loc _ := frobenius_apply p e E

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
