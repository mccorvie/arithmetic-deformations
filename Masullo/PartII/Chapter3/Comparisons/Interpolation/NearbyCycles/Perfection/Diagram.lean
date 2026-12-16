module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Limit

/-! Complete II.3.8.4.1. The actual pointwise perfection functor modulo p,
with all simplex maps and the canonical comparison. -/
public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Perfection
open CategoryTheory PrimeComparison.ArtinSchreier
universe u

variable (p : Nat.Primes)

@[expose] def frob (A : CommRingCat.{u}) : (modPrime p).obj A →+* (modPrime p).obj A :=
  ((absoluteFrobenius p).app A).hom

theorem frob_apply (A : CommRingCat.{u}) (x : (modPrime p).obj A) :
    frob p A x = x ^ p.val := rfl

theorem frob_map {A B : CommRingCat.{u}} (f : A ⟶ B) (x : (modPrime p).obj A) :
    ((modPrime p).map f).hom (frob p A x) = frob p B (((modPrime p).map f).hom x) :=
  map_pow _ _ _

/-- Perfection of the quotient by p. -/
@[expose] def ring : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := Sequence.limit (frob p A)
  map {A B} f := CommRingCat.ofHom (Sequence.map (frob p A) (frob p B)
    ((modPrime p).map f).hom (frob_map p f))
  map_id A := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨i,x,rfl⟩ := Sequence.exists_insert (frob p A) x
    exact (Sequence.map_insert _ _ _ (frob_map p (𝟙 A)) i x).trans (congrArg (Sequence.insert (frob p A) i)
      (ConcreteCategory.congr_hom ((modPrime p).map_id A) x))
  map_comp {A B C} f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨i,x,rfl⟩ := Sequence.exists_insert (frob p A) x
    change Sequence.map _ _ _ (frob_map p (f ≫ g)) _ =
      Sequence.map _ _ _ (frob_map p g) (Sequence.map _ _ _ (frob_map p f) _)
    rw [Sequence.map_insert,Sequence.map_insert,Sequence.map_insert]
    exact congrArg (Sequence.insert (frob p C) i)
      (ConcreteCategory.congr_hom ((modPrime p).map_comp f g) x)

/-- The nth stage in the colimit, natural even for maps of nonreduced rings. -/
@[expose] def stage (n : ℕ) : modPrime.{u} p ⟶ ring p where
  app A := CommRingCat.ofHom (Sequence.insert (frob p A) n)
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x =>
    (Sequence.map_insert _ _ _ (frob_map p f) n x).symm)

theorem stage_surjective (A : CommRingCat.{u}) (x : (ring p).obj A) :
    ∃ i y, ((stage p i).app A).hom y = x :=
  Sequence.exists_insert (frob p A) x

theorem stage_step (A : CommRingCat.{u}) (i : ℕ) (x : (modPrime p).obj A) :
    ((stage p (i+1)).app A).hom (x ^ p.val) = ((stage p i).app A).hom x := by
  have h := Sequence.insert_step (frob p A) (Nat.le_succ i) x
  rw [Sequence.step_apply,show i.succ - i = 1 by lia,Function.iterate_one] at h
  exact h

theorem prime_zero_ring (A : CommRingCat.{u}) : (p.val : (ring p).obj A) = 0 := by
  rw [← map_natCast ((stage p 0).app A).hom,prime_zero,map_zero]

/-- Perfection applied pointwise to a cosimplicial ring after reduction modulo p. -/
@[expose] def diagram : CosimplicialObject CommRingCat.{u} ⥤ CosimplicialObject CommRingCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj (ring p)

/-- The canonical map from the reduced diagram. -/
@[expose] def fromReduced (X : CosimplicialObject CommRingCat.{u}) :
    (reduced p).obj X ⟶ (diagram p).obj X :=
  Functor.whiskerLeft X (stage p 0)

/-- The comparison from the original diagram. -/
@[expose] def comparison :
    𝟭 (CosimplicialObject CommRingCat.{u}) ⟶ diagram p where
  app X := quotientMap p X ≫ fromReduced p X
  naturality X Y f := by
    refine NatTrans.ext (funext fun a => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    exact ConcreteCategory.congr_hom ((stage p 0).naturality (f.app a))
      ((quotientMap p X).app a x)

end Masullo.ADIV.Interpolation.NearbyCycles.Perfection
