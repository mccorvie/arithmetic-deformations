module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation
import Mathlib.RingTheory.Localization.Saturation

/-! Complete II.3.8.4.1. Localize an arbitrary relative Čech diagram at the Frobenius orbit. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.RelativeLaurent

open CategoryTheory PrimeComparison TauCeti

universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D : RelativeCech p R) (e : T)

local notation:max "φ" => DeltaRing.frobenius p.val T
local notation:max "F" a:arg => @DeltaRing.frobenius p.val (D.rings.obj a) _ _ (RelativeMark.delta (D.point a))
local notation:max "M" a:arg => Submonoid.closure (Set.range (fun n : ℕ =>
  algebraMap T (D.rings.obj a) (φ^[n] e)))
local notation:max "L" a:arg => Localization (M a)
local notation:max "ι" a:arg => algebraMap (D.rings.obj a) (L a)

variable {a b : SimplexCategory}

private theorem map_denominators (θ : a ⟶ b) :
    M a ≤ (M b).comap (D.rings.map θ).hom.toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  exact Submonoid.subset_closure ⟨n, ((D.rings.map θ).hom.commutes _).symm⟩

private theorem frob_denominators (a : SimplexCategory) :
    M a ≤ (M a).comap (F a) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  refine Submonoid.subset_closure ⟨n+1, ?_⟩
  simp only [Function.iterate_succ_apply']
  let := (D.point a).delta
  exact DeltaRing.map_frobenius (algebraMap T (D.rings.obj a))
    (fun t => ((D.point a).delta_base t).symm) _

private def locMap (θ : a ⟶ b) : L a →+* L b :=
  IsLocalization.map (L b) (D.rings.map θ).hom.toRingHom (map_denominators D e θ)

private theorem locMap_apply (θ : a ⟶ b) (x : D.rings.obj a) :
    locMap D e θ (ι a x) = ι b ((D.rings.map θ).hom x) :=
  IsLocalization.map_eq _ _

private def localized : CosimplicialObject CommRingCat.{u} where
  obj a := CommRingCat.of (L a)
  map θ := CommRingCat.ofHom (locMap D e θ)
  map_id a := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    have hi : D.rings.map (𝟙 a) = 𝟙 (D.rings.obj a) := D.rings.map_id a
    exact (locMap_apply D e (𝟙 a) x).trans (by rw [hi]; rfl)
  map_comp {a b c} θ τ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    have hc : D.rings.map (θ ≫ τ) = D.rings.map θ ≫ D.rings.map τ := D.rings.map_comp θ τ
    change locMap D e (θ ≫ τ) (ι a x) = locMap D e τ (locMap D e θ (ι a x))
    rw [locMap_apply, locMap_apply, locMap_apply, hc]
    rfl

private def locFrob (a : SimplexCategory) : L a →+* L a :=
  IsLocalization.map (L a) (F a) (frob_denominators D e a)

private theorem locFrob_apply (a : SimplexCategory) (x : D.rings.obj a) :
    locFrob D e a (ι a x) = ι a (F a x) :=
  IsLocalization.map_eq _ _

private def locFrobenius : localized D e ⟶ localized D e where
  app a := CommRingCat.ofHom (locFrob D e a)
  naturality a b θ := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L a) (M a) (RingHom.ext fun x => ?_)
    change locFrob D e b (locMap D e θ (ι a x)) = locMap D e θ (locFrob D e a (ι a x))
    rw [locMap_apply, locFrob_apply, locFrob_apply, locMap_apply]
    let := (D.point a).delta
    let := (D.point b).delta
    exact congrArg (ι b) (DeltaRing.map_frobenius (D.rings.map θ).hom (D.natural_delta θ) x).symm

private theorem localizes_orbit {S : Type u} [CommRing S] (s : Submonoid S) :
    letI := (algebraMap S (Localization s)).toAlgebra
    IsLocalization s (Localization s) := by
  rw [toAlgebra_algebraMap]
  infer_instance

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. Localization and Frobenius
for any choice of relative Čech–Alexander presentation. -/
public def ofCech : RelativeLaurent D e where
  rings := localized D e
  loc a := ι a
  localizes a := localizes_orbit (M a)
  natural θ := locMap_apply D e θ
  frob := locFrobenius D e
  frob_loc := locFrob_apply D e

end Masullo.ADIV.Interpolation.RelativeLaurent
