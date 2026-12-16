module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! Complete II.3.8.4.1, p. 211. An auxiliary criterion for descent of a
comparison of nonnegative cochain complexes of abelian groups. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRelative

open CategoryTheory HomologicalComplex

universe u

variable {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)

/-- A primitive for a cycle whose image has a specified primitive, compatible
with the latter modulo boundaries. At degree zero the compatibility is strict. -/
@[expose] def Lift (n : ℕ) : Prop :=
  ∀ (x : K.X (n+1)) (y : L.X n), K.d (n+1) (n+2) x = 0 →
    f.f (n+1) x = L.d n (n+1) y →
    ∃ u : K.X n, K.d n (n+1) u = x ∧ ∃ v : L.X (n-1), f.f n u = y + L.d (n-1) n v

/-- Injectivity on degree-zero cycles. -/
@[expose] def Zero : Prop :=
  ∀ x : K.X 0, K.d 0 1 x = 0 → f.f 0 x = 0 → x = 0

section Representatives

/-- A closed element comes from the categorical object of cycles. -/
theorem cycle (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (n : ℕ) (x : K.X n) (hx : K.d n (n+1) x = 0) :
    ∃ z : K.cycles n, K.iCycles n z = x := by
  let S := ShortComplex.mk _ _ (K.iCycles_d n (n+1))
  exact S.ab_exact_iff.mp (S.exact_of_f_is_kernel
    (K.cyclesIsKernel _ _ (CochainComplex.next ℕ n))) x hx

/-- The image of every categorical cycle is closed. -/
theorem closed (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (n : ℕ) (z : K.cycles n) : K.d n (n+1) (K.iCycles n z) = 0 := by
  rw [← AddCommGrpCat.comp_apply, iCycles_d, AddCommGrpCat.zero_apply]

/-- A cycle represents zero precisely when it is a boundary. -/
theorem boundary (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ u : K.X (n-1), K.d (n-1) n u = K.iCycles n z := by
  have hp : (ComplexShape.up ℕ).prev n = n-1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ n => exact CochainComplex.prev_nat_succ n
  let S := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (n-1) n)
  have he := S.ab_exact_iff_function_exact.mp
    (S.exact_of_g_is_cokernel (K.homologyIsCokernel _ _ hp)) z
  change K.homologyπ n z = 0 ↔ ∃ u, K.toCycles (n-1) n u = z at he
  rw [he]
  apply exists_congr
  intro u
  rw [← (AddCommGrpCat.mono_iff_injective (K.iCycles n)).mp inferInstance |>.eq_iff,
    ← AddCommGrpCat.comp_apply, toCycles_i]

/-- A cycle maps to zero in cohomology precisely when its image is a boundary. -/
theorem image_zero (n : ℕ) (z : K.cycles n) :
    homologyMap f n (K.homologyπ n z) = 0 ↔
      ∃ y : L.X (n-1), L.d (n-1) n y = f.f n (K.iCycles n z) := by
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply,
    boundary, ← AddCommGrpCat.comp_apply, cyclesMap_i, AddCommGrpCat.comp_apply]

/-- Equality of the image class and a second class means equality modulo boundaries. -/
theorem image_eq (n : ℕ) (z : K.cycles n) (w : L.cycles n) :
    homologyMap f n (K.homologyπ n z) = L.homologyπ n w ↔
      ∃ v : L.X (n-1), f.f n (K.iCycles n z) = L.iCycles n w + L.d (n-1) n v := by
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply,
    ← sub_eq_zero, ← map_sub, boundary, map_sub, ← AddCommGrpCat.comp_apply,
    cyclesMap_i, AddCommGrpCat.comp_apply]
  exact exists_congr fun _ ↦ eq_comm.trans sub_eq_iff_eq_add'

end Representatives

/-- Injectivity on cohomology means that boundaries can be detected after applying the map. -/
theorem mono_iff (n : ℕ) :
    Mono (homologyMap f n) ↔ ∀ (x : K.X n) (y : L.X (n-1)),
      K.d n (n+1) x = 0 → f.f n x = L.d (n-1) n y →
      ∃ u : K.X (n-1), K.d (n-1) n u = x := by
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  constructor
  · intro h x y hx hy
    obtain ⟨z, rfl⟩ := cycle K n x hx
    exact (boundary K n z).mp (h _ ((image_zero f n z).mpr ⟨y, hy.symm⟩))
  · intro h t ht
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance t
    obtain ⟨y, hy⟩ := (image_zero f n z).mp ht
    exact (boundary K n z).mpr (h _ y (closed K n z) hy.symm)

/-- Surjectivity on cohomology lifts any cycle up to a specified boundary. -/
theorem epi_iff (n : ℕ) :
    Epi (homologyMap f n) ↔ ∀ y : L.X n, L.d n (n+1) y = 0 →
      ∃ u : K.X n, K.d n (n+1) u = 0 ∧ ∃ v : L.X (n-1), f.f n u = y + L.d (n-1) n v := by
  rw [AddCommGrpCat.epi_iff_surjective]
  constructor
  · intro h y hy
    obtain ⟨w, rfl⟩ := cycle L n y hy
    obtain ⟨t, ht⟩ := h (L.homologyπ n w)
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance t
    exact ⟨_, closed K n z, (image_eq f n z w).mp ht⟩
  · intro h t
    obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance t
    obtain ⟨x, hx, hv⟩ := h _ (closed L n w)
    obtain ⟨z, rfl⟩ := cycle K n x hx
    exact ⟨_, (image_eq f n z w).mpr hv⟩

private theorem d_zero (K : CochainComplex AddCommGrpCat.{u} ℕ) (x : K.X 0) :
    K.d 0 0 x = 0 := by
  rw [K.shape 0 0 (by decide), AddCommGrpCat.zero_apply]

/-- Degree-zero cohomology detects a zero cycle without any correction term. -/
theorem zero_of_isIso (h : IsIso (homologyMap f 0)) : Zero f := by
  intro x hx hfx
  obtain ⟨u, hu⟩ := (mono_iff f 0).mp inferInstance x 0 hx (hfx.trans (map_zero _).symm)
  exact hu.symm.trans (d_zero K u)

/-- Cochain maps commute with differentials on elements. -/
theorem map_d (i j : ℕ) (x : K.X i) :
    f.f j (K.d i j x) = L.d i j (f.f i x) := by
  rw [← AddCommGrpCat.comp_apply, ← f.comm, AddCommGrpCat.comp_apply]

/-- The adjacent injectivity and surjectivity assertions suffice to lift primitives. -/
theorem lift_of_mono_epi (n : ℕ) (hm : Mono (homologyMap f (n+1)))
    (he : Epi (homologyMap f n)) : Lift f n := by
  intro x y hx hy
  have hbound : ∃ u : K.X n, K.d n (n+1) u = x := (mono_iff f (n+1)).mp hm x y hx hy
  obtain ⟨u, hu⟩ := hbound
  have hd : L.d n (n+1) (y - f.f n u) = 0 := by
    rw [map_sub, ← map_d, hu, hy, sub_self]
  obtain ⟨w, hw, v, hv⟩ := (epi_iff f n).mp he _ hd
  refine ⟨u + w, by rw [map_add, hu, hw, add_zero], v, ?_⟩
  rw [map_add, hv, ← add_assoc, add_sub_cancel]

/-- A map of nonnegative complexes is a quasi-isomorphism precisely when all
compatible primitives lift and degree-zero cycles are detected. -/
theorem quasiIso_iff_lift : QuasiIso f ↔ Zero f ∧ ∀ n, Lift f n := by
  constructor
  · intro h
    exact ⟨zero_of_isIso f inferInstance, fun n ↦ lift_of_mono_epi f n inferInstance inferInstance⟩
  rintro ⟨hz, hl⟩
  apply (quasiIso_iff f).mpr
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have epi : Epi (homologyMap f n) := by
    apply (epi_iff f n).mpr
    intro y hy
    exact hl n 0 y (map_zero _) ((map_zero _).trans hy.symm)
  have mono : Mono (homologyMap f n) := by
    apply (mono_iff f n).mpr
    cases n with
    | zero =>
      intro x y hx hy
      exact ⟨0, (map_zero _).trans (hz x hx (hy.trans (d_zero L y))).symm⟩
    | succ n =>
      intro x y hx hy
      obtain ⟨u, hu, _⟩ := hl n x y hx hy
      exact ⟨u, hu⟩
  exact isIso_of_mono_of_epi _

/-- A primitive for a particular pair descends through a commutative square
of quasi-isomorphisms on the source and target. -/
theorem pullback (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (comm : f ≫ b = a ≫ g) (ha : QuasiIso a) (hb : QuasiIso b)
    (n : ℕ) (x : K.X (n+1)) (y : L.X n)
    (hx : K.d (n+1) (n+2) x = 0) (hy : f.f (n+1) x = L.d n (n+1) y)
    (h : ∃ u : K'.X n, K'.d n (n+1) u = a.f (n+1) x ∧
      ∃ v : L'.X (n-1), g.f n u = b.f n y + L'.d (n-1) n v) :
    ∃ u : K.X n, K.d n (n+1) u = x ∧ ∃ v : L.X (n-1), f.f n u = y + L.d (n-1) n v := by
  obtain ⟨w, hw, v, hv⟩ := h
  obtain ⟨u, hu, t, ht⟩ := ((quasiIso_iff_lift a).mp ha).2 n x w hx hw.symm
  have hd : L.d n (n+1) (f.f n u - y) = 0 := by
    rw [map_sub, ← map_d, hu, hy, sub_self]
  have hc : b.f n (f.f n u) = g.f n (a.f n u) :=
    DFunLike.congr_fun (congrArg (fun k : K ⟶ L' ↦ (k.f n).hom) comm) u
  have he : b.f n (f.f n u - y) = L'.d (n-1) n (v + g.f (n-1) t) := by
    rw [map_sub, hc, ht, map_add, hv, map_d, add_assoc, add_sub_cancel_left, map_add]
  obtain ⟨s, hs⟩ := (mono_iff b n).mp inferInstance _ _ hd he
  exact ⟨u, hu, s, sub_eq_iff_eq_add'.mp hs.symm⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRelative
