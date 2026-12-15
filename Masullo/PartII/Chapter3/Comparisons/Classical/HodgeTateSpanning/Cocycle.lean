module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Tangent
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Integrate a natural cocycle
on nearby points of a finite root algebra. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline TrivSqZeroExt MvPolynomial

universe u

section Roots

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "b" => algebraMap Z U
local notation "q" => Ideal.Quotient.mk (rootIdeal p y)
local notation "x" i:arg => (q (X i))

private theorem near_roots (M : DividedPowerRing.{u}) (f g : U →+* M)
    (hc : ∀ a, f (b a) = g (b a)) (hx : ∀ i, g (x i) - f (x i) ∈ M.ideal) :
    Near (b) M f g := by
  let l := Ideal.Quotient.mk M.ideal
  have he : l.comp g = l.comp f := root_ext p y _ _ (fun a => congrArg l (hc a).symm)
    (fun i => Ideal.Quotient.eq.mpr (hx i))
  exact ⟨hc,fun a => Ideal.Quotient.eq.mp (RingHom.congr_fun he a)⟩

variable [DecidableEq W]

private theorem translate (hz : (p : Z) = 0) (i : W)
    (M : DividedPowerRing.{u}) (f : U →+* M) (e : M) (he : e ∈ M.ideal) :
    ∃ g : U →+* M, Near (b) M f g ∧ ∀ j, g (x j) = f (x j) + if j = i then e else 0 := by
  have hm : (p : M) = 0 := (map_natCast (f.comp (b)) _).symm.trans (by rw [hz,map_zero])
  have hep := Ideal.mem_span_singleton.mp (dp_pow_mem_prime (p := p) M.dividedPowers he)
  rw [hm,zero_dvd_iff] at hep
  let t (j : W) := f (x j) + if j = i then e else 0
  have ht (j) : t j ^ p = (f.comp (b)) (y j) := by
    have h : f (x j) ^ p = (f.comp (b)) (y j) := by
      rw [← map_pow, ← map_pow, rootBasis_mk_X_pow]; rfl
    unfold t
    split
    · obtain ⟨a,ha⟩ := exists_add_pow_prime_eq hp.out (f (x j)) e
      rw [ha,hm,zero_mul,zero_mul,zero_mul,add_zero,hep,add_zero,h]
    rw [add_zero,h]
  obtain ⟨g,hg,hx⟩ := substitute p y _ t ht
  refine ⟨g,near_roots p y M f g (fun a => (hg a).symm) ?_,hx⟩
  intro j
  rw [hx,show t j = _ from rfl,add_sub_cancel_left]
  split
  · exact he
  exact M.ideal.zero_mem

local notation "L" => PDPoly U 1
local notation "c" => algebraMap U L
local notation "T" => PDPoly.X U 1 0

-- Translating the universal displacement by ε leaves the cocycle
-- unchanged when its infinitesimal value vanishes in direction i.
private theorem translate_zero (F : (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M)
    (hF : IsPDPath (b) F)
    (d : Derivation Z U U) (i : W) (hd : ∀ j, d (x j) = if j = i then 1 else 0)
    (h0 : velocity F d = 0) (g : U →+* L) (hg : Near (b) (disc U 1) (c) g)
    (gx : ∀ j, g (x j) = c (x j) + if j = i then T else 0) :
    F (disc U 1) (c) g = 0 := by
  let P := disc U 1
  let M := infinitesimal P
  let l := inlHom L L
  let e : DualNumber L := inr (1 : L)
  obtain ⟨t,ht,tc,tx⟩ := disc_eval U 1 M (l.comp (c)) (fun _ => (⟨T,1⟩ : DualNumber L))
    (fun _ => PDPoly.X_mem_augIdeal U 1 0)
  have he : ∀ a, (t.comp g) a = (l.comp g) a + (l.comp g) (d a) * e := by
    obtain ⟨v,hv,ve⟩ := step_exists d M (l.comp g) e (outer_step P)
    suffices t.comp g = v by rw [this]; exact ve
    apply root_ext p y
    · intro a
      erw [RingHom.comp_apply, ← hg.1, tc, ← hv.1, RingHom.comp_apply l g, ← hg.1]; rfl
    intro j
    erw [RingHom.comp_apply, ve, RingHom.comp_apply l g, RingHom.comp_apply l g, gx, hd,
      map_add, tc, RingHom.comp_apply, map_add]
    split
    · erw [tx, map_one, one_mul, add_assoc]
      exact congrArg (fun z : DualNumber L => l (c (x j)) + z)
        (inl_fst_add_inr_snd_eq (⟨T,1⟩ : DualNumber L)).symm
    erw [map_zero, map_zero, map_zero, zero_mul, add_zero,add_zero]
  let w : L := F P (c) g
  have hw : (t w : DualNumber L).snd = 0 := by
    have h := hF.2 P M t ht _ _ hg
    have hl := hF.2 P M l (infinitesimal_inl P) _ _ hg
    have hne : Near (b) M (l.comp (c)) (l.comp g) :=
      ⟨fun a => congrArg l (hg.1 a),fun a => hg.2 a⟩
    have hn : Near (b) M (l.comp g) (t.comp g) := by
      refine ⟨fun a => ?_,fun a => ?_⟩
      · erw [he,Derivation.map_algebraMap,map_zero,zero_mul,add_zero]
        rfl
      erw [he,add_sub_cancel_left]
      exact M.ideal.mul_mem_left _ (outer_step P).1
    have hh := hF.1 M _ _ _ hne hn
    erw [velocity_apply hF d M _ _ e (outer_step P) he, h0, map_zero, zero_mul, add_zero,
      ← hl, ← show t.comp (c) = l.comp (c) from RingHom.ext tc, ← h] at hh
    exact congrArg TrivSqZeroExt.snd hh.symm
  obtain ⟨a,ha⟩ := disc_constant t ht tc (tx 0) w hw
  obtain ⟨r,hr,rc,rx⟩ := disc_eval U 1 (botDPRing U) (RingHom.id _) (fun _ => 0)
    (fun _ => Ideal.zero_mem _)
  have rg : r.comp g = r.comp (c) := by
    apply root_ext p y
    · exact fun a => congrArg r (hg.1 a).symm
    intro j
    rw [RingHom.comp_apply,gx,map_add]
    split <;> simp only [rx,map_zero,add_zero,RingHom.comp_apply]
  have hh := hF.2 P (botDPRing U) r hr _ _ hg
  erw [rg, path_self _ hF, show F P (c) g = c a from ha,rc] at hh
  exact ha.trans ((congrArg (c) hh).trans (map_zero _))


variable [Fintype W]

private theorem path_zero (hz : (p : Z) = 0)
    (D : W → Derivation Z U U) (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (F : (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M) (hF : IsPDPath (b) F)
    (h0 : ∀ i, velocity F (D i) = 0)
    (M : DividedPowerRing.{u}) (f g : U →+* M) (hn : Near (b) M f g) :
    F M f g = 0 := by
  suffices ∀ s : Finset W, (∀ j, j ∉ s → f (x j) = g (x j)) → F M f g = 0 from
    this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro hs
    rw [root_ext p y f g hn.1 (fun j => hs j (Finset.notMem_empty _)),path_self _ hF]
  | @insert i s _hi ih =>
    intro hs
    obtain ⟨v,hv,vx⟩ := translate p y hz i (disc U 1) (c) T (PDPoly.X_mem_augIdeal U 1 0)
    have h := translate_zero p y F hF (D i) i (hx i) (h0 i) v hv vx
    obtain ⟨l,hl,lc,lx⟩ := disc_eval U 1 M f (fun _ => g (x i) - f (x i))
      (fun _ => hn.2 _)
    have lf : l.comp (c) = f := RingHom.ext lc
    let w := l.comp v
    have hw : F M f w = 0 := by
      have eq := hF.2 (disc U 1) M l hl _ _ hv
      erw [lf,h,map_zero] at eq
      exact eq.symm
    have hw' : Near (b) M f w := by
      rw [← lf]
      refine ⟨fun z => congrArg l (hv.1 z),fun z => ?_⟩
      change l (v z) - l (c z) ∈ M.ideal
      erw [← map_sub]
      exact hl.ideal_comp (Ideal.mem_map_of_mem _ (hv.2 z))
    have hnear : Near (b) M w g :=
      ⟨fun z => (hw'.1 z).symm.trans (hn.1 z),fun z => by
        simpa only [sub_sub_sub_cancel_right] using M.ideal.sub_mem (hn.2 z) (hw'.2 z)⟩
    rw [← hF.1 M _ _ _ hw' hnear,hw,zero_add]
    apply ih w hnear
    intro j hj
    change l (v (x j)) = _
    erw [vx,map_add,lc]
    by_cases hji : j = i
    · subst j
      erw [ite_eq_left rfl,lx,add_sub_cancel]
    · erw [ite_eq_right hji,map_zero,add_zero]
      exact hs j (by simp [hji,hj])

private def model (a : U) (z : W → Z) (M : DividedPowerRing.{u}) (f g : U →+* M) : M :=
  g a - f a + ∑ i, f (b (z i)) * increment p M (f (x i)) (g (x i))

private theorem model_path (a : U) (z : W → Z) : IsPDPath (b) (model p y a z) := by
  constructor
  · intro M f g l h k
    unfold model
    rw [add_add_add_comm,← Finset.sum_add_distrib,add_comm (g a - f a),sub_add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← h.1,← mul_add,increment_add p M (h.2 _) (k.2 _)]
  intro M N t ht f g h
  unfold model
  simp only [map_add, map_sub, map_sum, map_mul, RingHom.comp_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by
    rw [increment_natural p t ht (h.2 _)])

private theorem model_velocity (a : U) (z : W → Z)
    (i : W) (d : Derivation Z U U) (hd : ∀ j, d (x j) = if j = i then 1 else 0) :
    velocity (model p y a z) d = d a + b (z i) * (x i)^(p-1) := by
  classical
  let l := inlHom U U
  let g := graph d
  let m (j : W) : DualNumber U := increment p (dualPD U) (l (x j)) (g (x j))
  have hm (j : W) : (m j).snd = (x j)^(p-1) * (if j = i then 1 else 0) := by
    have e := increment_snd p (dualPD U).dividedPowers (l (x j)) (g (x j)) rfl
      (DividedPowers.OfSquareZero.dpow_of_two_le (kerIdeal_sq U U) hp.out.two_le _)
    exact e.trans (congrArg (_ * ·) ((sub_zero _).trans (hd j)))
  change (g a - l a + ∑ j, l (b (z j)) * m j).snd = _
  rw [snd_add,snd_sub,snd_sum]
  simp only [l, inlHom_apply, snd_inl, sub_zero, DualNumber.snd_mul, fst_inl, hm,
    zero_mul, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rfl

/-- Every PD cocycle on a finite root chart is a boundary plus a sum of
divided differences with scalar coefficients. The assertion allows an
arbitrary coefficient ring killed by p. -/
theorem integrate_path (hz : (p : Z) = 0)
    (F : (M : DividedPowerRing.{u}) → (U →+* M) → (U →+* M) → M) (hF : IsPDPath (b) F) :
    ∃ (a : U) (z : W → Z), ∀ (M : DividedPowerRing.{u}) (f g : U →+* M), Near (b) M f g →
      F M f g = g a - f a + ∑ i, f (b (z i)) * increment p M (f (x i)) (g (x i)) := by
  obtain ⟨D,hx⟩ := root_partials p y hz
  obtain ⟨a,z,ha⟩ := root_integrate p y D hz hx (fun i => velocity F (D i))
    (fun i j => velocity_closed hF _ _ (root_commute p y D hx i j))
  let G := model p y a z
  let H := fun (M : DividedPowerRing.{u}) (f g : U →+* M) => F M f g - G M f g
  have hG : IsPDPath (b) G := model_path p y a z
  have hH : IsPDPath (b) H := by
    constructor
    · intro M f g l h k
      unfold H
      rw [sub_add_sub_comm,hF.1 _ _ _ _ h k,hG.1 _ _ _ _ h k]
    intro M N t ht f g h
    unfold H
    rw [map_sub,hF.2 _ _ _ ht _ _ h,hG.2 _ _ _ ht _ _ h]
  have h0 (i) : velocity H (D i) = 0 := by
    change velocity F (D i) - velocity G (D i) = 0
    exact sub_eq_zero.mpr ((ha i).trans (model_velocity p y a z i _ (hx i)).symm)
  exact ⟨a,z,fun M f g hn => sub_eq_zero.mp (path_zero p y hz D hx H hH h0 M f g hn)⟩

end Roots

end Masullo.ADIV.PrimeComparison.HodgeTateForms
