module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PullbackStep

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothChartFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "Tk" n:arg => Situation07MW.crystallineThickening (L n)
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "e" k:arg => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation "a" => Linear.Transition.liftReduction p γ ρ f n
local notation "σ" => Linear.Transition.step p γ ρ f n
local notation "φ" => liftMap ρ f (Ideal.pow_le_pow_right (I := P) (Nat.le_succ (n+1)))

variable {J : Type u} [Category.{u} J]
local notation:max "π" k:arg => pullback.snd f
  (Spec.map (CommRingCat.ofHom (RingHom.comp (Ideal.Quotient.mk (P ^ (k+1))) ρ)))
local notation:max "Dr" k:arg r:arg => Functor.comp r (ringsOn (π k))

/-- The comparison on a collection of affine opens of any finite smooth lifting. -/
@[expose] def smoothIso (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop) :
    ((Dr n r) ⋙ formsFunctor (Q n)) ≅ r ⋙ openPDForms (Tk n) (e n) :=
  openComparison (e n) (L n) r hr (Dr n r)
    (fun c => RingEquiv.refl ((Dr n r).obj c)) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Ordered wedges on the opens of the lifting correspond to PD generators. -/
theorem smoothIso_wedge (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (c : J) {d : ℕ} (x : Fin (d+1) → (Dr n r).obj c) :
    ((smoothIso p γ ρ f n r hr).hom.app c).f d (wedge (Q n) x) =
      openGenerator (Tk n) (e n) (r.obj c).unop d x :=
  openComparison_generator (e n) (L n) r hr (Dr n r)
    (fun c => RingEquiv.refl ((Dr n r).obj c)) (fun _ _ => rfl) (fun _ _ => rfl) c d x

/-- Base change of the actual PD forms in adjacent levels is geometric
pullback of ordinary forms under the affine comparison. -/
theorem smoothIso_step (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (s : J ⥤ (L (n+1)).Y.Opensᵒᵖ) (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (c : J) (i : (r.obj c).unop ≤ (φ) ⁻¹ᵁ (s.obj c).unop)
    {d : ℕ} (x : Fin (d+1) → (Dr (n+1) s).obj c) :
    pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d
      (((smoothIso p γ ρ f (n+1) s hs).hom.app c).f d (wedge (Q (n+1)) x)) =
    ((smoothIso p γ ρ f n r hr).hom.app c).f d (wedge (Q n)
      (T := (Dr n r).obj c) (fun j => (φ).appLE _ _ i (x j))) := by
  refine (congrArg (pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d)
    (smoothIso_wedge p γ ρ f (n+1) s hs c x)).trans ?_
  exact (pullbackAction_gen p γ ρ f n (r.obj c).unop (s.obj c).unop i x).trans
    (smoothIso_wedge p γ ρ f n r hr c _).symm


/-- The actual crystalline action, expressed in ordinary de Rham coordinates. -/
def smoothAction (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (s : J ⥤ (L (n+1)).Y.Opensᵒᵖ) (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (c : J) (i : (r.obj c).unop ≤ (φ) ⁻¹ᵁ (s.obj c).unop) (d : ℕ) :
    (((Dr (n+1) s) ⋙ formsFunctor (Q (n+1))).obj c).X d →+ (((Dr n r) ⋙ formsFunctor (Q n)).obj c).X d :=
  (((smoothIso p γ ρ f n r hr).inv.app c).f d).hom.toAddMonoidHom.comp
    ((pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d).comp
      (((smoothIso p γ ρ f (n+1) s hs).hom.app c).f d).hom.toAddMonoidHom)

/-- In ordinary coordinates, the crystalline action is geometric pullback on wedges. -/
theorem smoothAction_wedge (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (s : J ⥤ (L (n+1)).Y.Opensᵒᵖ) (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (c : J) (i : (r.obj c).unop ≤ (φ) ⁻¹ᵁ (s.obj c).unop)
    {d : ℕ} (x : Fin (d+1) → (Dr (n+1) s).obj c) :
    smoothAction p γ ρ f n r hr s hs c i d (wedge (Q (n+1)) x) =
      wedge (Q n) (T := (Dr n r).obj c) (fun j => (φ).appLE _ _ i (x j)) := by
  let t := (smoothIso p γ ρ f n r hr).app c
  refine (congrArg (t.inv.f d) (smoothIso_step p γ ρ f n r hr s hs c i x)).trans ?_
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom t.hom_inv_id d) _

/-- The comparison intertwines the action with pullback on every form. -/
theorem smoothAction_hom (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (s : J ⥤ (L (n+1)).Y.Opensᵒᵖ) (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (c : J) (i : (r.obj c).unop ≤ (φ) ⁻¹ᵁ (s.obj c).unop)
    {d : ℕ} (x : (((Dr (n+1) s) ⋙ formsFunctor (Q (n+1))).obj c).X d) :
    ((smoothIso p γ ρ f n r hr).hom.app c).f d (smoothAction p γ ρ f n r hr s hs c i d x) =
    pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d
      (((smoothIso p γ ρ f (n+1) s hs).hom.app c).f d x) := by
  let t := (smoothIso p γ ρ f n r hr).app c
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom t.inv_hom_id d)
    (pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d
      (((smoothIso p γ ρ f (n+1) s hs).hom.app c).f d x))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
