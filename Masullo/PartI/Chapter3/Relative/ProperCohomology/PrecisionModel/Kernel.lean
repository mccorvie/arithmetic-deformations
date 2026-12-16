module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Transition
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Criterion for the Taylor map. The surjection onto forms reduces its
quasi-isomorphism to solving boundary equations in its kernel. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Limits HomologicalComplex
local notation "pr(" n ")" => ComplexShape.prev (ComplexShape.up ℕ) n
local notation "nx(" n ")" => ComplexShape.next (ComplexShape.up ℕ) n

variable {B : Type} [CommRing B] {X Y : CochainComplex (ModuleCat.{0} B) ℕ}
    (u : X ⟶ Y)

/-- Exactness of the kernel tested at just one degree. -/
@[expose] def KernelExactAt (n : ℕ) : Prop :=
  ∀ x : X.X n, u.f n x = 0 → X.d n nx(n) x = 0 →
    ∃ y : X.X pr(n), u.f _ y = 0 ∧ X.d pr(n) n y = x

/-- Primitives can be taken in the kernel, with degree zero included. -/
@[expose] def KernelExact : Prop :=
  ∀ n, KernelExactAt u n

private theorem ker_exact_iff {T : ShortComplex (CochainComplex (ModuleCat.{0} B) ℕ)}
    (ht : T.ShortExact) : T.X₁.Acyclic ↔ KernelExact T.g := by
  have he := (shortExact_iff_degreewise_shortExact T).mp ht
  have hinj (i : ℕ) : Function.Injective (T.f.f i) :=
    (ModuleCat.mono_iff_injective _).mp (he i).mono_f
  have hlift (i : ℕ) (x : T.X₂.X i) (hx : T.g.f i x = 0) : ∃ y, T.f.f i y = x :=
    (ShortComplex.moduleCat_exact_iff _).mp (he i).exact x hx
  have hz (i : ℕ) (x : T.X₁.X i) : T.g.f i (T.f.f i x) = 0 :=
    ConcreteCategory.congr_hom (congr_hom T.zero i) x
  constructor
  · intro h n x hx hd
    obtain ⟨a, rfl⟩ := hlift n x hx
    have ha : T.X₁.d n nx(n) a = 0 := by
      apply hinj
      exact (ConcreteCategory.congr_hom (T.f.comm n nx(n)).symm a).trans
        (hd.trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff (T.X₁.sc n)).mp (h n) a ha
    exact ⟨T.f.f _ b, hz _ b, (ConcreteCategory.congr_hom (T.f.comm pr(n) n) b).trans
      (congrArg (T.f.f n) hb)⟩
  · intro h n
    apply (ShortComplex.moduleCat_exact_iff (T.X₁.sc n)).mpr
    intro a ha
    have hd : T.X₂.d n nx(n) (T.f.f n a) = 0 :=
      (ConcreteCategory.congr_hom (T.f.comm n nx(n)) a).trans
        ((congrArg (T.f.f nx(n)) ha).trans (map_zero _))
    obtain ⟨y, hy, hb⟩ := h n _ (hz n a) hd
    obtain ⟨b, rfl⟩ := hlift _ y hy
    exact ⟨b, hinj n ((ConcreteCategory.congr_hom (T.f.comm pr(n) n).symm b).trans hb)⟩

private theorem quasi_of_acyclic {T : ShortComplex (CochainComplex (ModuleCat.{0} B) ℕ)}
    (ht : T.ShortExact) (h : T.X₁.Acyclic) : QuasiIso T.g := by
  refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  have : Mono (homologyMap T.g n) :=
    (ht.homology_exact₂ n).mono_g ((h n).isZero_homology.eq_of_src _ _)
  have : Epi (homologyMap T.g n) :=
    (ht.homology_exact₃ n (n + 1) rfl).epi_f ((h (n + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem quasi_iff_kernel (hs : ∀ n, Function.Surjective (u.f n)) :
    QuasiIso u ↔ KernelExact u := by
  have : Epi u := epi_of_epi_f _ (fun n => (ModuleCat.epi_iff_surjective _).mpr (hs n))
  have ht : (ShortComplex.mk _ _ (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_kernel u }
  exact ⟨fun h => (ker_exact_iff ht).mp (ht.acyclic_X₁ h),
    fun h => quasi_of_acyclic ht ((ker_exact_iff ht).mpr h)⟩

section

variable {C D : Type} [CommRing C] [CommRing D]
    {X' Y' : CochainComplex (ModuleCat.{0} C) ℕ} {X'' Y'' : CochainComplex (ModuleCat.{0} D) ℕ}
    (v : X' ⟶ Y') (w : X'' ⟶ Y'')

/-- A reduction square for a cochain map. Only the differential on the left
and the kernels of the two vertical reductions are used in lifting cycles. -/
structure Reduction (t : B) where
  left (n : ℕ) : X.X n →+ X'.X n
  right (n : ℕ) : Y.X n →+ Y'.X n
  square (n : ℕ) (x : X.X n) : right n (u.f n x) = v.f n (left n x)
  diff (i j : ℕ) (x : X.X i) : left j (X.d i j x) = X'.d i j (left i x)
  surj (n : ℕ) : Function.Surjective (left n)
  kerL (n : ℕ) (x : X.X n) : left n x = 0 ↔ ∃ z, t • z = x
  kerR (n : ℕ) (y : Y.X n) : right n y = 0 ↔ ∃ z, t • z = y

variable {u v w} {t s : B}

theorem Reduction.lift (p : Reduction u v t) (hs : ∀ n, Function.Surjective (u.f n))
    (n : ℕ) (x : X'.X n) (hx : v.f n x = 0) :
    ∃ y : X.X n, u.f n y = 0 ∧ p.left n y = x := by
  obtain ⟨a, ha⟩ := p.surj n x
  obtain ⟨b, hb⟩ := (p.kerR n _).mp ((p.square n a).trans (by rw [ha, hx]))
  obtain ⟨c, rfl⟩ := hs n b
  refine ⟨a - t • c, ?_, ?_⟩
  · rw [map_sub, map_smul, hb, sub_self]
  · rw [map_sub, (p.kerL n _).mpr ⟨c, rfl⟩, sub_zero, ha]

/-- Lift a primitive from the lower precision, divide the remaining cycle by
the last power, then solve one more boundary equation in the first layer. -/
theorem kernel_step_at (hs : ∀ n, Function.Surjective (u.f n))
    (p : Reduction u v t) (q : Reduction u w s)
    (hL : ∀ n (x : X.X n), t • x = 0 ↔ q.left n x = 0)
    (hR : ∀ n (y : Y.X n), t • y = 0 ↔ q.right n y = 0)
    (n : ℕ) (hv : KernelExactAt v n) (hw : KernelExactAt w n) : KernelExactAt u n := by
  intro x hx hd
  obtain ⟨a, ha, hda⟩ := hv (p.left n x)
    (by rw [← p.square, hx, map_zero]) (by rw [← p.diff, hd, map_zero])
  obtain ⟨y, hy, hay⟩ := p.lift hs _ a ha
  obtain ⟨z, hz⟩ := (p.kerL n (x - X.d pr(n) n y)).mp
    (by rw [map_sub, p.diff, hay, hda, sub_self])
  have hu : w.f n (q.left n z) = 0 := by
    rw [← q.square, ← hR, ← map_smul, hz, map_sub, hx]
    have he : u.f n (X.d pr(n) n y) = Y.d pr(n) n (u.f _ y) :=
      ConcreteCategory.congr_hom (u.comm pr(n) n).symm y
    rw [he, hy, map_zero, sub_zero]
  have hc : X''.d n nx(n) (q.left n z) = 0 := by
    rw [← q.diff, ← hL, ← map_smul, hz, map_sub, hd]
    have he : X.d n nx(n) (X.d pr(n) n y) = 0 :=
      ConcreteCategory.congr_hom (X.d_comp_d pr(n) n nx(n)) y
    rw [he, sub_zero]
  obtain ⟨b, hb, hdb⟩ := hw _ hu hc
  obtain ⟨r, hr, hbr⟩ := q.lift hs _ b hb
  have hlast : t • (z - X.d pr(n) n r) = 0 :=
    (hL _ _).mpr (by rw [map_sub, q.diff, hbr, hdb, sub_self])
  rw [smul_sub, sub_eq_zero] at hlast
  exact ⟨t • r + y, by rw [map_add, map_smul, hr, hy, smul_zero, zero_add],
    by rw [map_add, map_smul, ← hlast, hz, sub_add_cancel]⟩

theorem kernel_step (hs : ∀ n, Function.Surjective (u.f n))
    (p : Reduction u v t) (q : Reduction u w s)
    (hL : ∀ n (x : X.X n), t • x = 0 ↔ q.left n x = 0)
    (hR : ∀ n (y : Y.X n), t • y = 0 ↔ q.right n y = 0)
    (hv : KernelExact v) (hw : KernelExact w) : KernelExact u :=
  fun n => kernel_step_at hs p q hL hR n (hv n) (hw n)

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
