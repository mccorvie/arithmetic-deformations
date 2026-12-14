module

public import Masullo.GeneralBases.Completion
public import Mathlib.RingTheory.Smooth.Basic
public import StacksFrontier.RingTheory.DividedPowers.Ring.Basic
import Masullo.ArithmeticDeformations.II.Sec7b_RelativeLift_Imports

/-! ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).

For the distinguished smooth factor we use the factorial nilpotence calculation
of line 916. To keep a prescribed map to the quotient completion, at each step
we lift into the preimage of a pair consisting of the old lift and the new
target value. Smoothness gives existence without a uniqueness assertion. -/

public section
namespace Masullo.ADII.Affine.ClassicalCech.Relative
open CategoryTheory
open scoped Pointwise

section Lifting

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra.Smooth ℤ A]

/-- Apply smooth lifting to the quotient onto the image. This also works for
the map into a product whose image consists of compatible pairs. -/
private theorem lift_of_mem_range (f : B →+* C) (hn : ∀ b, f b = 0 → IsNilpotent b)
    (g : A →+* C) (hg : ∀ a, g a ∈ f.range) :
    ∃ s : A →+* B, ∀ a, f (s a) = g a := by
  let e := f.quotientKerEquivRange
  let t := g.codRestrict f.range hg
  obtain ⟨s, hs⟩ := main_theorem07K4 ℤ A B (RingHom.ker f)
    (fun x hx ↦ hn x (RingHom.mem_ker.mp hx)) (e.symm.toRingHom.comp t).toIntAlgHom
  refine ⟨s.toRingHom, fun a ↦ ?_⟩
  have he : e (Ideal.Quotient.mk _ (s a)) = t a :=
    (congrArg e (DFunLike.congr_fun hs a)).trans (e.apply_symm_apply (t a))
  exact congrArg Subtype.val he

end Lifting

section Quotients

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}

/-- A class in the kernel has a representative in the original kernel, so
elementwise nilpotence there suffices. -/
private theorem isNilpotent_of_quotientMap_eq_zero {I : Ideal R} {J : Ideal S}
    (hp : Function.Surjective p) (hmap : I.map p = J) (h : I ≤ J.comap p)
    (hn : ∀ x ∈ RingHom.ker p, IsNilpotent (Ideal.Quotient.mk I x))
    (x : R ⧸ I) (hx : Ideal.quotientMap J p h x = 0) : IsNilpotent x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, ← hmap,
    Ideal.mem_map_iff_of_surjective p hp] at hx
  obtain ⟨b, hb, he⟩ := hx
  have hk : a - b ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, he, sub_self]
  simpa only [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero] using hn (a - b) hk

/-- Correct a representative of the old value without changing its old class. -/
private theorem lift_pair (F : System R) (G : System S) (hp : Function.Surjective p)
    (h : ∀ n, F.level n ≤ (G.level n).comap p) (n : ℕ)
    (hmap : (F.level n).map p = G.level n) (x : R ⧸ F.level n) (y : S ⧸ G.level (n + 1))
    (hxy : Ideal.quotientMap (G.level n) p (h n) x = G.step n y) :
    ∃ z, F.step n z = x ∧ Ideal.quotientMap (G.level (n + 1)) p (h (n + 1)) z = y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
    ← hmap, Ideal.mem_map_iff_of_surjective p hp] at hxy
  obtain ⟨c, hc, he⟩ := hxy
  refine ⟨Ideal.Quotient.mk _ (a - c), ?_, ?_⟩
  · rw [System.step, Ideal.Quotient.factor_mk, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hc,
      sub_zero]
  · rw [Ideal.quotientMap_mk, map_sub, he, sub_sub_cancel]

/-- Lift successively, prescribing both the previous value and the new image.
The kernel of the pair map lies in the kernel of its second component. -/
private theorem lift_system {A : Type} [CommRing A] [Algebra.Smooth ℤ A]
    (F : System R) (G : System S) (hp : Function.Surjective p)
    (h : ∀ n, F.level n ≤ (G.level n).comap p) (hmap : ∀ n, (F.level n).map p = G.level n)
    (hn : ∀ n, ∀ x ∈ RingHom.ker p, IsNilpotent (Ideal.Quotient.mk (F.level n) x))
    (g : A →+* G.limit) :
    ∃ s : A →+* F.limit, (F.map G p id monotone_id h).comp s = g := by
  let q (n : ℕ) := Ideal.quotientMap (G.level n) p (h n)
  let t (n : ℕ) := (Pi.evalRingHom (fun k ↦ S ⧸ G.level k) n).comp (G.limit.subtype.comp g)
  have nil_kernel (n : ℕ) (x : R ⧸ F.level n) (hx : q n x = 0) : IsNilpotent x :=
    isNilpotent_of_quotientMap_eq_zero hp (hmap n) (h n) (hn n) x hx
  let Lifts (n : ℕ) := {s : A →+* R ⧸ F.level n // ∀ a, q n (s a) = t n a}
  obtain ⟨s₀, hs₀⟩ := lift_of_mem_range (q 0) (nil_kernel 0) (t 0)
    (fun a ↦ Ideal.quotientMap_surjective hp (t 0 a))
  have next (n : ℕ) (s : Lifts n) : ∃ u : Lifts (n + 1), (F.step n).comp u.val = s.val := by
    let f := (F.step n).prod (q (n + 1))
    have hnil (b) (hb : f b = 0) : IsNilpotent b := nil_kernel (n + 1) b (congrArg Prod.snd hb)
    have hpair (a : A) : (s.val.prod (t (n + 1))) a ∈ f.range := by
      have he : q n (s.val a) = G.step n (t (n + 1) a) :=
        (s.property a).trans (G.compat (g a) (Nat.le_succ n)).symm
      obtain ⟨z, hx, hy⟩ := lift_pair F G hp h n (hmap n) _ _ he
      exact ⟨z, Prod.ext hx hy⟩
    obtain ⟨u, hu⟩ := lift_of_mem_range f hnil _ hpair
    exact ⟨⟨u, fun a ↦ congrArg Prod.snd (hu a)⟩, RingHom.ext fun a ↦ congrArg Prod.fst (hu a)⟩
  let s : ∀ n, Lifts n :=
    Nat.rec (motive := Lifts) ⟨s₀, hs₀⟩ (fun n v ↦ (next n v).choose)
  let u := RingHom.pi (fun n ↦ (s n).val)
  have hu (a : A) : u a ∈ F.limit :=
    TauCeti.mem_ringTowerLimit.mpr (fun n ↦ RingHom.congr_fun (next n (s n)).choose_spec a)
  exact ⟨u.codRestrict F.limit hu, RingHom.ext fun a ↦
    Subtype.ext (funext fun n ↦ (s n).property a)⟩

end Quotients

/-- Paper: ADII v1, Proposition 7.2.2, p. 15.
Supporting lemma for the distinguished copy in `prop:classfun` (TeX line 916).
If a surjective PD morphism induces an isomorphism modulo the PD ideals,
any map from a smooth ℤ-algebra into the target factorial completion lifts
with the prescribed image at every level. -/
theorem exists_lift_pdMap {D E : DividedPowerRing.{0}} (p : D ⟶ E)
    (hp : Function.Surjective p.toRingHom) (hI : D.ideal.map p.toRingHom = E.ideal)
    (hk : RingHom.ker p.toRingHom ≤ D.ideal)
    {A : Type} [CommRing A] [Algebra.Smooth ℤ A]
    (g : A →+* (pdSystem E.dividedPowers).limit) :
    ∃ s : A →+* (pdSystem D.dividedPowers).limit, (pdMap p.isDPMorphism).comp s = g := by
  refine lift_system _ _ hp (pd_le p.isDPMorphism) ?_ ?_ g
  · intro n
    change ((n.factorial : D) • D.dividedPowers.pdFiltration n : Ideal D).map p.toRingHom =
      (n.factorial : E) • E.dividedPowers.pdFiltration n
    rw [Ideal.map_pointwise_smul, map_natCast, p.isDPMorphism.map_pdFiltration_eq hI]
  · intro n x hx
    -- This includes level zero, where the quotient is the zero ring.
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, D.dividedPowers.dpow_mem_pdFiltration (hk hx),
        D.dividedPowers.factorial_mul_dpow_eq_pow (hk hx)⟩

end Masullo.ADII.Affine.ClassicalCech.Relative
