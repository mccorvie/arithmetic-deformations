module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Term
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! Complete II.3.8.4.1. The punctured completed perfection of a T-algebra,
functorially in the T-algebra. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory PrimeComparison.ArtinSchreier Perfection
universe u

variable (p : Nat.Primes) {T : Type u} [CommRing T] (e : T)
local notation "U" => forget₂ (CommAlgCat T) CommRingCat
local notation "F" => (U) ⋙ Perfection.ring p

/-- Zeroth stage of the perfection of a T-algebra mod p. -/
@[expose] public def start (A : CommAlgCat.{u} T) :
    A →+* (F).obj A :=
  (((stage p 0).app ((U).obj A)).hom).comp (Ideal.Quotient.mk _)

/-- Image of the base parameter in the perfection. -/
@[expose] public def parameter (A : CommAlgCat.{u} T) : (F).obj A :=
  start p A (algebraMap T A e)

variable {A B C : CommAlgCat.{u} T}

private theorem staged {X Y : CommRingCat.{u}} (f : X ⟶ Y) (a : (modPrime p).obj X) :
    ((Perfection.ring p).map f).hom (((stage p 0).app X).hom a) =
      ((stage p 0).app Y).hom (((modPrime p).map f).hom a) :=
  (ConcreteCategory.congr_hom ((stage p 0).naturality f) a).symm

/-- Sending a variable to its zeroth stage is natural. -/
public theorem start_map (f : A ⟶ B) (x : A) :
    ((F).map f).hom (start p A x) = start p B (f.hom x) :=
  by
  let a : (modPrime p).obj ((U).obj A) := Ideal.Quotient.mk _ x
  exact staged p ((U).map f) a

/-- Base morphisms preserve the parameter exactly. -/
public theorem parameter_map (f : A ⟶ B) :
    ((F).map f).hom (parameter p e A) = parameter p e B := by
  rw [parameter, start_map, AlgHom.commutes]
  rfl

public theorem puncture_ident (f : (F).obj A ⟶ (F).obj A) (hf : f = 𝟙 _)
    (h : f.hom (parameter p e A) = parameter p e A) :
    CommRingCat.ofHom (punctureMap f.hom h) = 𝟙 (puncture (parameter p e A)) := by
  subst f
  exact CommRingCat.hom_ext (punctureMap_id (parameter p e A) h)

public theorem puncture_compose (f : A ⟶ B) (g : B ⟶ C) (l : (F).obj A ⟶ (F).obj C)
    (hl : l = (F).map f ≫ (F).map g)
    (h : l.hom (parameter p e A) = parameter p e C) :
    CommRingCat.ofHom (punctureMap l.hom h) =
      CommRingCat.ofHom (punctureMap _ (parameter_map p e f)) ≫
        CommRingCat.ofHom (punctureMap _ (parameter_map p e g)) := by
  subst l
  exact CommRingCat.hom_ext (punctureMap_comp (parameter_map p e f) (parameter_map p e g) h)

/-- Reduce mod p, take the direct limit along Frobenius, complete at the
image of e, and invert e. This retains all simplex operators strictly. -/
@[expose] public def perfectOpen : CommAlgCat.{u} T ⥤ CommRingCat.{u} where
  obj A := puncture (parameter p e A)
  map f := CommRingCat.ofHom (punctureMap _ (parameter_map p e f))
  map_id A := puncture_ident p e _ ((F).map_id A) _
  map_comp f g := puncture_compose p e f g _ ((F).map_comp f g) _

/-- The structural morphism into the generic open. -/
@[expose] public def toOpen (A : CommAlgCat.{u} T) : A →+* (perfectOpen p e).obj A :=
  (into (parameter p e A)).comp (start p A)

/-- The structural morphism commutes with substitution. -/
public theorem toOpen_map (f : A ⟶ B) (x : A) :
    ((perfectOpen p e).map f).hom (toOpen p e A x) = toOpen p e B (f.hom x) := by
  exact (punctureMap_into _ (parameter_map p e f) (start p A x)).trans
    (congrArg (into (parameter p e B)) (start_map p f x))

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
