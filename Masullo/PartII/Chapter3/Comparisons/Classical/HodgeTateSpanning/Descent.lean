module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Nerve
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Cocycle
import StacksFrontier.RingTheory.Smooth.Lifting

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1. Descend the root calculation to a
smooth quotient. The change from the identity to the smooth lift is
itself a pair of nearby points, giving the correction to the primitive. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline MvPolynomial

universe u

section Lifting

variable {k R Z T U : Type u} [CommRing k] [CommRing R] [CommRing Z] [CommRing T]
    [CommRing U] [Algebra k R] [Algebra.Smooth k R] (p : ℕ) [hp : Fact p.Prime]

private theorem smooth_section (r : R →+* T) (hr : Function.Surjective r)
    (hk : RingHom.ker r = Ideal.span {(p : R)}) (u : U →+* T)
    (hu : Function.Surjective u) (hn : Ideal.IsLocallyNilpotent (RingHom.ker u))
    (hpU : (p : U) = 0) (a : k →+* U) (ha : ∀ z, u (a z) = r (algebraMap k R z)) :
    ∃ l : T →+* U, (∀ t, u (l t) = t) ∧ ∀ z, l (r (algebraMap k R z)) = a z := by
  let e := u.quotientKerEquivOfSurjective hu
  let := a.toAlgebra
  let f : R →ₐ[k] U ⧸ RingHom.ker u :=
    { e.symm.toRingHom.comp r with
      commutes' := fun z => e.injective ((e.apply_symm_apply _).trans (ha z).symm) }
  obtain ⟨g,hg⟩ := main_theorem07K4 k R U (RingHom.ker u) hn f
  have h : RingHom.ker r ≤ RingHom.ker g.toRingHom := by
    rw [hk,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,hpU]
  let l := RingHom.liftOfSurjective r hr ⟨g.toRingHom,h⟩
  have hl (x) : l (r x) = g x := RingHom.liftOfSurjective_comp_apply r hr ⟨_,h⟩ x
  refine ⟨l,fun t => ?_,fun z => (hl _).trans (g.commutes z)⟩
  obtain ⟨x,rfl⟩ := hr t
  rw [hl]
  exact (congrArg e (DFunLike.congr_fun hg x)).trans (e.apply_symm_apply _)

variable {W : Type u} (y : W → Z)
local notation "A" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "b" => algebraMap Z A
local notation "q" => Ideal.Quotient.mk (rootIdeal p y)
local notation "x" i:arg => (q (X i))

private theorem root_lift (r : R →+* T) (hr : Function.Surjective r)
    (hk : RingHom.ker r = Ideal.span {(p : R)})
    (a : k →+* Z) (hz : (p : Z) = 0)
    (u : A →+* T) (hu : Function.Surjective u)
    (hi : Function.Injective (u.comp (b))) (ha : ∀ z, u (b (a z)) = r (algebraMap k R z)) :
    ∃ l : T →+* A, (∀ t, u (l t) = t) ∧ ∀ z, l (r (algebraMap k R z)) = b (a z) := by
  have hpA : (p : A) = 0 := (map_natCast (b) p).symm.trans (by rw [hz,map_zero])
  have pow (w : A) : ∃ z, w^p = b z := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective w
    induction f using MvPolynomial.induction_on with
    | C z => exact ⟨z^p,(map_pow (b) z p).symm⟩
    | add f g hf hg =>
      obtain ⟨z,hz'⟩ := hf
      obtain ⟨t,ht⟩ := hg
      obtain ⟨w,hw⟩ := exists_add_pow_prime_eq hp.out (q f) (q g)
      exact ⟨z+t,by rw [map_add,hw,hpA,zero_mul,zero_mul,zero_mul,add_zero,hz',ht,map_add]⟩
    | mul_X f i hf =>
      obtain ⟨z,hz'⟩ := hf
      exact ⟨z*y i,by rw [map_mul,mul_pow,hz',← map_pow,rootBasis_mk_X_pow,map_mul]⟩
  apply smooth_section p r hr hk u hu _ hpA ((b).comp a) ha
  intro w hw
  obtain ⟨z,hz'⟩ := pow w
  have he : z = 0 := hi (by rw [RingHom.comp_apply,← hz',map_pow,RingHom.mem_ker.mp hw,
    zero_pow hp.out.ne_zero,map_zero])
  exact ⟨p,hz'.trans (by rw [he,map_zero])⟩

end Lifting

section Descent

variable {S Z V : Type u} [CommRing S] [CommRing Z]
    (p : ℕ) [hp : Fact p.Prime] (y : V → Z)
local notation "A" => MvPolynomial V Z ⧸ rootIdeal p y
local notation "b" => algebraMap Z A
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation:max "pI" R:arg => Ideal.span {(p : R)}

variable (P Q : DividedPowerRing.{u}) (c : S →+* P)
    (L : (M : DividedPowerRing.{u}) → (P →+* M) → (P →+* M) → M)

private theorem pull_path (hz : (p : Z) = 0) (hL : OnEnvelope p P c L)
    (z : S →+* Z) (l : P →+* A) (hl : P.ideal ≤ RingHom.ker l)
    (hc : ∀ a, l (c a) = b (z a)) :
    IsPDPath (b) (fun M f g => L M (f.comp l) (g.comp l)) := by
  have dp (M : DividedPowerRing.{u}) (f : A →+* M) :
      P.dividedPowers.IsDPMorphism M.dividedPowers (f.comp l) :=
    HodgeTateZero.pd_vanish P M _ (fun a ha =>
      (congrArg f (RingHom.mem_ker.mp (hl ha))).trans (map_zero _))
  have near (M : DividedPowerRing.{u}) {f g : A →+* M} (h : Near (b) M f g) :
      Near c M (f.comp l) (g.comp l) :=
    ⟨fun a => by rw [RingHom.comp_apply,RingHom.comp_apply,hc,h.1],fun a => h.2 (l a)⟩
  constructor
  · intro M f g t h k
    have hm : (p : M) = 0 := (map_natCast (f.comp (b)) p).symm.trans (by rw [hz,map_zero])
    exact hL.1 M hm _ _ _ (dp M f) (dp M g) (dp M t) (near M h) (near M k)
  intro M N t ht f g h
  exact hL.2 M N t ht _ _ (dp M f) (dp M g) (near M h)

-- The correction at the two endpoints is the boundary of the change of lift.
private theorem move_point (hL : OnEnvelope p P c L)
    (M N : DividedPowerRing.{u}) (hn : (p : N) = 0)
    (q r : P →+* M) (hq : P.dividedPowers.IsDPMorphism M.dividedPowers q)
    (hr : P.dividedPowers.IsDPMorphism M.dividedPowers r) (h : Near c M q r)
    (f g : M →+* N) (hf : M.dividedPowers.IsDPMorphism N.dividedPowers f)
    (hg : M.dividedPowers.IsDPMorphism N.dividedPowers g)
    (k : Near c N (f.comp q) (g.comp q)) :
    L N (f.comp q) (g.comp q) =
      L N (f.comp r) (g.comp r) - (g (L M q r) - f (L M q r)) := by
  have near (t : M →+* N) (ht : M.dividedPowers.IsDPMorphism N.dividedPowers t) :
      Near c N (t.comp q) (t.comp r) := by
    refine ⟨fun a => congrArg t (h.1 a), fun a => ?_⟩
    rw [RingHom.comp_apply,RingHom.comp_apply,← map_sub]
    exact ht.ideal_comp (Ideal.mem_map_of_mem _ (h.2 a))
  have n : Near c N (f.comp r) (g.comp r) := near_trans c
    (show Near c N (f.comp r) (f.comp q) from
      ⟨fun a => ((near f hf).1 a).symm,fun a => by
        rw [← neg_sub]; exact N.ideal.neg_mem ((near f hf).2 a)⟩)
    (near_trans c k (near g hg))
  have eq := (hL.1 N hn _ _ _ (hf.comp _ hq) (hg.comp _ hq) (hg.comp _ hr) k (near g hg)).trans
    (hL.1 N hn _ _ _ (hf.comp _ hq) (hf.comp _ hr) (hg.comp _ hr) (near f hf) n).symm
  rw [hL.2 M N g hg _ _ hq hr h,hL.2 M N f hf _ _ hq hr h]
  linear_combination eq


variable [Fintype V] [DecidableEq V]

private theorem descend_path (hz : (p : Z) = 0) (hL : OnEnvelope p P c L)
    (M N : DividedPowerRing.{u}) (hn : (p : N) = 0)
    (q : P →+* M) (hq : P.dividedPowers.IsDPMorphism M.dividedPowers q)
    (qs : Function.Surjective q)
    (z : S →+* Z) (l : P →+* A) (hl : P.ideal ≤ RingHom.ker l)
    (hc : ∀ a, l (c a) = b (z a))
    (j : A →+* M) (hj : Near c M q (j.comp l))
    (f g : M →+* N) (hf : M.dividedPowers.IsDPMorphism N.dividedPowers f)
    (hg : M.dividedPowers.IsDPMorphism N.dividedPowers g)
    (k : Near c N (f.comp q) (g.comp q))
    (h : Near (b) N (f.comp j) (g.comp j)) :
    ∃ (t : P) (a : V → Z), L N (f.comp q) (g.comp q) =
      g (q t) - f (q t) + ∑ i, f (j (b (a i))) * increment p N (f (j (x i))) (g (j (x i))) := by
  have hr := HodgeTateZero.pd_vanish P M (j.comp l) (fun w hw =>
    (congrArg j (RingHom.mem_ker.mp (hl hw))).trans (map_zero _))
  obtain ⟨w,a,ha⟩ := integrate_path p y hz _ (pull_path p y P c L hz hL z l hl hc)
  obtain ⟨t,ht⟩ := qs (j w - L M q (j.comp l))
  refine ⟨t,a,?_⟩
  rw [move_point p P c L hL M N hn q (j.comp l) hq hr hj f g hf hg k,ht,map_sub,map_sub]
  have hval : L N (f.comp (j.comp l)) (g.comp (j.comp l)) =
      g (j w) - f (j w) + ∑ i, f (j (b (a i))) * increment p N (f (j (x i))) (g (j (x i))) :=
    ha N _ _ h
  rw [hval]
  abel

local notation "q" => Ideal.Quotient.mk (pI P)
local notation "π" => Ideal.Quotient.mk (pI Q)
local notation "M₀" => P ⧸ pI P
local notation "M₁" => Q ⧸ pI Q

private theorem quotient_faces (M N : DividedPowerRing.{u})
    (q' : P →+* M) (u' : Q →+* N)
    (hq : P.dividedPowers.IsDPMorphism M.dividedPowers q')
    (hu : Q.dividedPowers.IsDPMorphism N.dividedPowers u')
    (he : M.ideal = P.ideal.map q')
    (d : P →+* Q) (hd : P.dividedPowers.IsDPMorphism Q.dividedPowers d)
    (f : M →+* N) (hf : ∀ a, f (q' a) = u' (d a)) :
    M.dividedPowers.IsDPMorphism N.dividedPowers f := by
  apply DividedPowers.IsDPMorphism.of_comp _ _ _ q' f he hq
  rw [show f.comp q' = u'.comp d from RingHom.ext hf]
  exact hu.comp _ hd

private theorem reduce_path (hz : (p : Z) = 0) (hL : OnEnvelope p P c L)
    (hP : P.dividedPowers.IsSubDPIdeal (pI P))
    (hQ : Q.dividedPowers.IsSubDPIdeal (pI Q))
    (z : S →+* Z) (l : P →+* A) (hl : P.ideal ≤ RingHom.ker l)
    (hc : ∀ a, l (c a) = b (z a))
    (j : A →+* M₀) (xP : V → P) (jx : ∀ i, j (x i) = q (xP i))
    (jc : ∀ a, j (l (c a)) = q (c a))
    (hj : ∀ a, j (l a) - q a ∈ P.ideal.map (q))
    (d : Fin 2 → P →+* Q)
    (hd : ∀ i, P.dividedPowers.IsDPMorphism Q.dividedPowers (d i))
    (h : Near c Q (d 0) (d 1))
    (f : Fin 2 → M₀ →+* M₁) (hf : ∀ i a, f i (q a) = π (d i a))
    (he : ∀ a, f 0 (j (b a)) = f 1 (j (b a)))
    (w : Q) (hw : ∀ (N : DividedPowerRing.{u}) (r : Q →+* N),
      Q.dividedPowers.IsDPMorphism N.dividedPowers r →
      L N (r.comp (d 0)) (r.comp (d 1)) = r w) :
    ∃ (t : P) (a : V → Z), π w = π (d 1 t - d 0 t) +
      ∑ i, f 0 (j (b (a i))) * π (increment p Q (d 0 (xP i)) (d 1 (xP i))) := by
  have hp' : P.dividedPowers.IsSubDPIdeal (pI P ⊓ P.ideal) :=
    (inf_eq_left.mpr hP.isSubideal).symm ▸ hP
  have hq' : Q.dividedPowers.IsSubDPIdeal (pI Q ⊓ Q.ideal) :=
    (inf_eq_left.mpr hQ.isSubideal).symm ▸ hQ
  let M := DividedPowerRing.of _ _ (DividedPowers.Quotient.dividedPowers P.dividedPowers hp')
  let N := DividedPowerRing.of _ _ (DividedPowers.Quotient.dividedPowers Q.dividedPowers hq')
  have dq : P.dividedPowers.IsDPMorphism M.dividedPowers (q) :=
    DividedPowers.Quotient.isDPMorphism _ hp'
  have du : Q.dividedPowers.IsDPMorphism N.dividedPowers (π) :=
    DividedPowers.Quotient.isDPMorphism _ hq'
  have hn : (p : N) = 0 := (map_natCast (π) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have df (i) := quotient_faces P Q M N (q) (π) dq du rfl (d i) (hd i) (f i) (hf i)
  have eq (i) : (f i).comp (q) = (π).comp (d i) := RingHom.ext (hf i)
  have pair (a) : f 1 a - f 0 a ∈ N.ideal := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hf,hf,← map_sub]
    exact du.ideal_comp (Ideal.mem_map_of_mem _ (h.2 t))
  have k : Near c N ((f 0).comp (q)) ((f 1).comp (q)) :=
    ⟨fun a => (hf 0 _).trans ((congrArg (π) (h.1 a)).trans (hf 1 _).symm),fun a => pair _⟩
  obtain ⟨t,a,ha⟩ := descend_path p y P c L hz hL M N hn (q) dq Ideal.Quotient.mk_surjective
    z l hl hc j ⟨fun a => (jc a).symm,hj⟩ (f 0) (f 1) (df 0) (df 1) k
    ⟨he,fun a => pair _⟩
  refine ⟨t,a,?_⟩
  erw [eq,eq,hw N _ du,hf,hf] at ha
  refine ha.trans ?_
  rw [map_sub]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  erw [jx,hf,hf,increment_natural p (M := Q) (N := N) (π) du (h.2 (xP i))]


/-- Closed-fibre spanning on smooth polynomial envelopes. The ring Z
embeds into the augmentation target and acts through equal coefficients
on both vertices. The root equations and the ability to lift through a
locally nilpotent kernel suffice. -/
theorem smooth_envelope_span {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
    [Algebra k R] [Algebra.Smooth k R] (r : R →+* T)
    (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : R)})
    (ρ : k →+* S)
    (hext : ∀ (f g : S →+* A), f.comp ρ = g.comp ρ → f = g)
    (hz : (p : Z) = 0) (hL : OnEnvelope p P c L)
    (hP : P.dividedPowers.IsSubDPIdeal (pI P))
    (hQ : Q.dividedPowers.IsSubDPIdeal (pI Q))
    (ε : P →+* T) (hkε : RingHom.ker ε = P.ideal)
    (hc : ∀ a, ε (c (ρ a)) = r (algebraMap k R a))
    (z : S →+* Z) (m : Z →+* M₀) (hm : ∀ a, m (z a) = q (c a))
    (hi : ∀ a t, m a = q t → ε t = 0 → a = 0)
    (xP : V → P) (hx : ∀ i, q (xP i) ^ p = m (y i))
    (hs : Function.Surjective (eval₂Hom (ε.comp c)
      (fun i : Fin 1 × V => ε (xP i.2))))
    (d : Fin 2 → P →+* Q)
    (hd : ∀ i, P.dividedPowers.IsDPMorphism Q.dividedPowers (d i))
    (h : Near c Q (d 0) (d 1))
    (f : Fin 2 → M₀ →+* M₁) (hf : ∀ i a, f i (q a) = π (d i a))
    (he : ∀ a, f 0 (m a) = f 1 (m a))
    (w : Q) (hw : ∀ (N : DividedPowerRing.{u}) (t : Q →+* N),
      Q.dividedPowers.IsDPMorphism N.dividedPowers t →
      L N (t.comp (d 0)) (t.comp (d 1)) = t w) :
    ∃ (t : P) (a : V → Z), π w = π (d 1 t - d 0 t) +
      ∑ i, f 0 (m (a i)) * π (increment p Q (d 0 (xP i)) (d 1 (xP i))) := by
  let e := Ideal.Quotient.lift (pI P) ε (show pI P ≤ RingHom.ker ε by
    rw [hkε]; exact hP.isSubideal)
  obtain ⟨j,jb,jx⟩ := substitute p y m (fun i => q (xP i)) hx
  let a := e.comp j
  have ac (s) : a (b (z s)) = ε (c s) := by rw [RingHom.comp_apply,jb,hm]; rfl
  have ax (i) : a (x i) = ε (xP i) := by rw [RingHom.comp_apply,jx]; rfl
  have ai : Function.Injective (a.comp (b)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (m v)
    apply hi v t ht.symm
    change e (j (b v)) = 0 at hv
    rw [jb,← ht] at hv
    exact hv
  have asur : Function.Surjective a := by
    let g := eval₂Hom ((b).comp z) (fun i : Fin 1 × V => x (i.2))
    have eq : a.comp g = eval₂Hom (ε.comp c) (fun i : Fin 1 × V => ε (xP i.2)) := by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply,g,eval₂Hom_C,ac]
      intro i
      simp only [RingHom.comp_apply,g,eval₂Hom_X',ax]
    rw [← eq] at hs
    exact Function.Surjective.of_comp hs
  obtain ⟨l,hl,lc⟩ := root_lift p y r hr hk (z.comp ρ) hz a asur ai
    (fun t => (ac _).trans (hc t))
  have hcl : ∀ s, l (ε (c s)) = b (z s) := RingHom.congr_fun
    (hext (l.comp (ε.comp c)) ((b).comp z)
      (RingHom.ext fun t => (congrArg l (hc t)).trans (lc t)))
  have hk' : P.ideal ≤ RingHom.ker (l.comp ε) := by
    rw [← hkε]
    exact fun t ht => RingHom.mem_ker.mpr
      ((congrArg l (RingHom.mem_ker.mp ht)).trans (map_zero _))
  have ne (t : P) : j (l (ε t)) - q t ∈ P.ideal.map (q) := by
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (j (l (ε t)))
    have hε : ε v = ε t := (congrArg e hv).trans (hl _)
    rw [← hv,← map_sub]
    apply Ideal.mem_map_of_mem
    rw [← hkε,RingHom.mem_ker,map_sub,hε,sub_self]
  obtain ⟨t,w',h'⟩ := reduce_path p y P Q c L hz hL hP hQ z (l.comp ε) hk' hcl j xP jx
    (fun s => by rw [RingHom.comp_apply,hcl,jb,hm]) ne d hd h f hf (by
      intro v
      rw [jb,he]) w hw
  exact ⟨t,w',by simpa only [jb] using h'⟩

end Descent

end Masullo.ADIV.PrimeComparison.HodgeTateForms
