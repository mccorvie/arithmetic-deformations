module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLiftSite.Geometry
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.SituationRestrict07MW

/-!
ADIV 5.3.1, pp. 30–31 and Complete II.3.8.2.1, pp. 207–208.
The cartesian map of liftings as a morphism on the higher crystalline site.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

universe u

section

variable {U : GlobalCrystallineSituation.{u}} (B : CrystallineThickening U)
  (L : Situation07MW U)

private def target (b : B.obj.thickening.target.scheme ⟶ L.Y)
    (hb : b ≫ L.toBase = B.obj.toBase.hom) :
    B.obj.thickening.target ⟶ L.crystallineThickening.obj.thickening.target where
  hom := b
  compatible := by
    have := L.isAffine
    have := L.isSmooth
    exact DividedPowerScheme.isDPMorphism_app_of_ideal_map
      L.crystallineThickening.obj.toBase B.obj.toBase b hb
      (ideal_map_appTop_restrict U L.prime_nilpotent L.Y L.toBase L.toY L.cartesian)

/-- A map of ambient schemes over the base, extending the given map on the
closed subscheme, is a crystalline morphism into a smooth lifting.
The PD ideal on the target is generated locally by the base ideal. -/
def toLift (b : B.obj.thickening.target.scheme ⟶ L.Y)
    (hb : b ≫ L.toBase = B.obj.toBase.hom)
    (hc : B.obj.thickening.immersion ≫ b = B.obj.toX ≫ L.toY) :
    B ⟶ L.crystallineThickening :=
  ObjectProperty.homMk
    { sourceHom := B.obj.toX
      targetHom := target B L b hb
      immersion_naturality := hc
      base_naturality := DividedPowerScheme.Hom.ext hb
      toX_naturality := Category.comp_id _ }

/-- The map on ambient schemes is the specified morphism. -/
theorem toLift_target (b : B.obj.thickening.target.scheme ⟶ L.Y)
    (hb : b ≫ L.toBase = B.obj.toBase.hom)
    (hc : B.obj.thickening.immersion ≫ b = B.obj.toX ≫ L.toY) :
    (toLift B L b hb hc).hom.targetHom.hom = b := by rfl

private theorem topological {X Y Z : Scheme.{u}} (i : X ⟶ Y) (j : X ⟶ Z)
    (b : Y ⟶ Z) (hi : IsHomeomorph i.base) (hj : IsHomeomorph j.base)
    (h : i ≫ b = j) : IsHomeomorph b.base := by
  let e := hi.homeomorph i.base
  let e' := hj.homeomorph j.base
  have eq : ⇑b.base = ⇑(e.symm.trans e') := by
    funext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact congrArg (fun g : X ⟶ Z => g.base y) h
  rw [eq]
  exact (e.symm.trans e').isHomeomorph

private theorem target_homeomorph {A C : CrystallineThickening U} (g : A ⟶ C)
    (hs : IsHomeomorph g.hom.sourceHom.base) :
    IsHomeomorph g.hom.targetHom.hom.base :=
  topological A.obj.thickening.immersion
    (g.hom.sourceHom ≫ C.obj.thickening.immersion) g.hom.targetHom.hom
    (isHomeomorph_thickeningImmersion A.obj.thickening)
    ((isHomeomorph_thickeningImmersion C.obj.thickening).comp hs)
    g.hom.immersion_naturality

end

section Finite

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance transitionFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "B" n:arg => Situation07MW.crystallineThickening (L n)
local notation "ι" => stepInclusion p γ fibre n
local notation "E" => Functor.obj ι (B n)
local notation "a" => liftMap ρ f (Ideal.pow_le_pow_right (I := P) (Nat.le_succ (n+1)))

private theorem over_base : a ≫ (L (n+1)).toBase = (E).obj.toBase.hom :=
  (smoothLifting_transition p γ ρ f (Nat.le_succ n)).1.w

private theorem over_fibre :
    (E).obj.thickening.immersion ≫ a = (E).obj.toX ≫ (L (n+1)).toY := by
  change (L n).toY ≫ a = (𝟙 _ ≫ 𝟙 _) ≫ (L (n+1)).toY
  rw [Category.id_comp, Category.id_comp]
  exact (smoothLifting_transition p γ ρ f (Nat.le_succ n)).2

/-- Reduction from precision n+2 to n+1 in the small site at precision n+2.
Its source is the image of the actual lower lifting under the site inclusion. -/
def liftReduction : E ⟶ B (n+1) :=
  toLift E (L (n+1)) a (over_base p γ ρ f n) (over_fibre p γ ρ f n)

/-- The scheme map is the base change of the quotient. -/
theorem liftReduction_target : (liftReduction p γ ρ f n).hom.targetHom.hom = a :=
  toLift_target E (L (n+1)) a _ _

/-- The underlying map is a homeomorphism since both immersions from the
ordinary fibre are thickenings and the triangle commutes. -/
theorem liftReduction_homeomorph :
    IsHomeomorph (liftReduction p γ ρ f n).hom.targetHom.hom.base := by
  apply target_homeomorph
  change IsHomeomorph (id : (T n).X → (T n).X)
  exact (Homeomorph.refl (T n).X).isHomeomorph

end Finite

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
