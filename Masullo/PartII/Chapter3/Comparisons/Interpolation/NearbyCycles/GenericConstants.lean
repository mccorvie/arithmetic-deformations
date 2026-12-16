module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericClopens
public import Mathlib.Topology.LocallyConstant.Algebra

/-! Complete II.3.8.4.1. Locally constant functions on the two generic opens. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti TopologicalSpace

section Compact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]

/-- Lift a point across an order isomorphism of the clopens. Compactness
ensures existence. Uniqueness on points is unnecessary. -/
private theorem lift_point (e : Clopens X ≃o Clopens Y) (y : Y) :
    ∃ x : X, ∀ s : Clopens X, x ∈ s ↔ y ∈ e s := by
  let I := {s : Clopens X // y ∈ e s}
  have : Nonempty I := ⟨⊤, by rw [e.map_top]; trivial⟩
  let F : I → Set X := fun s => s.val
  have hd : Directed (· ⊇ ·) F := by
    intro a b
    refine ⟨⟨a.val ⊓ b.val, ?_⟩, Set.inter_subset_left, Set.inter_subset_right⟩
    rw [e.map_inf]
    exact ⟨a.property, b.property⟩
  have hn (i : I) : (F i).Nonempty := by
    by_contra h
    have hi : i.val = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp h)
    have := i.property
    rw [hi, e.map_bot] at this
    exact this
  have hc (i : I) : IsClosed (F i) := i.val.isClopen'.isClosed
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd hn (fun i => (hc i).isCompact) hc
  have h (s : Clopens X) (hs : y ∈ e s) : x ∈ s := Set.mem_iInter.mp hx ⟨s, hs⟩
  refine ⟨x, fun s => ⟨fun hs => ?_, h s⟩⟩
  by_contra hy
  have hc : x ∈ e.symm (e s)ᶜ := h _ (by rw [e.apply_symm_apply]; exact hy)
  have he : s ⊓ e.symm (e s)ᶜ = ⊥ := by
    apply e.injective
    rw [e.map_inf, e.apply_symm_apply, inf_compl_eq_bot, e.map_bot]
  have hx' : x ∈ s ⊓ e.symm (e s)ᶜ := ⟨hs, hc⟩
  rw [he] at hx'
  exact hx'

private def pull (e : Clopens X ≃o Clopens Y) {R : Type*} (f : LocallyConstant X R) :
    LocallyConstant Y R where
  toFun y := f (lift_point e y).choose
  isLocallyConstant s := by
    let U : Clopens X := ⟨f ⁻¹' s, ⟨⟨f.isLocallyConstant sᶜ⟩, f.isLocallyConstant s⟩⟩
    have h : (fun y => f (lift_point e y).choose) ⁻¹' s = (e U : Set Y) :=
      Set.ext fun y => (lift_point e y).choose_spec U
    rw [h]
    exact (e U).isClopen'.isOpen

variable [CompactSpace Y]

private theorem pull_symm (e : Clopens X ≃o Clopens Y) {R : Type*} (f : LocallyConstant X R) :
    pull e.symm (pull e f) = f := by
  ext x
  let U : Clopens X := ⟨_, f.isLocallyConstant.isClopen_fiber (f x)⟩
  have h : (lift_point e.symm x).choose ∈ e U :=
    ((lift_point e.symm x).choose_spec (e U)).mpr (by rw [e.symm_apply_apply]; exact rfl)
  exact ((lift_point e _).choose_spec U).mpr h

/-- Clopen correspondences on compact spaces transport all locally
constant functions, compatibly with arithmetic in the values. -/
public def constantsEquiv (e : Clopens X ≃o Clopens Y) (R : Type*) [CommRing R] :
    LocallyConstant X R ≃+* LocallyConstant Y R where
  toFun := pull e
  invFun := pull e.symm
  left_inv := pull_symm e
  right_inv := pull_symm e.symm
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The comparison of locally constant functions commutes with change of coefficients. -/
public theorem constantsEquiv_map (e : Clopens X ≃o Clopens Y)
    {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (f : LocallyConstant X R) :
    constantsEquiv e S (f.map g) = (constantsEquiv e R f).map g := by rfl

end Compact

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation) [Fact (¬IsUnit (p : T ⧸ P.ideal))]

/-- In the empty presentation with transversal prism, locally constant
functions agree on the two affine spectra. The coefficient ring can in
particular be any ZMod (p ^ r). -/
public def genericConstants (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : T ⧸ P.ideal))
    (E : Type*) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E] (R : Type*) [CommRing R] :
    LocallyConstant (PrimeSpectrum (ModP E p)) R ≃+*
      LocallyConstant (PrimeSpectrum (Localization.Away (p : T ⧸ P.ideal))) R :=
  constantsEquiv (genericClopens P D hb perf hr E) R

/-- The comparison commutes with every coefficient map. -/
public theorem genericConstants_map (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : T ⧸ P.ideal))
    (E : Type*) [CommRing E] [Algebra T E]
    [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p T)^[n] D.gen))) E] {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (f : LocallyConstant (PrimeSpectrum (ModP E p)) R) :
    genericConstants P D hb perf hr E S (f.map g) =
      (genericConstants P D hb perf hr E R f).map g := by
  rfl

/-- The fibre of each value is the corresponding clopen. In particular
this description is independent of the points chosen to define the map. -/
public theorem constantsEquiv_apply_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (e : Clopens X ≃o Clopens Y)
    {R : Type*} [CommRing R] (f : LocallyConstant X R) (y : Y) (r : R) :
    constantsEquiv e R f y = r ↔ y ∈ e ⟨_, f.isLocallyConstant.isClopen_fiber r⟩ :=
  (lift_point e y).choose_spec ⟨_, f.isLocallyConstant.isClopen_fiber r⟩

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
