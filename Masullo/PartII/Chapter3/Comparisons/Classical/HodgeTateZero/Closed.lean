module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The marked equalizer on the closed fibre. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateZero

open Crystalline CategoryTheory MvPolynomial
open scoped Simplicial

universe u

/-- A divided-power map takes the base p-ideal to a sub-PD-ideal. -/
theorem pd_prime {P Q : DividedPowerRing.{u}} (p : ℕ) (hp : P.ideal = Ideal.span {(p : P)})
    (f : P →+* Q) (hf : P.dividedPowers.IsDPMorphism Q.dividedPowers f) :
    Q.dividedPowers.IsSubDPIdeal (Ideal.span {(p : Q)}) := by
  have h := DividedPowers.isSubDPIdeal_map hf
  rwa [hp, Ideal.map_span, Set.image_singleton, map_natCast] at h

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap (B ⧸ J) Y)
  (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation:max "ev" T:arg => AlgHom.toRingHom (AdicCompletion.evalOneₐ (pI T))
local notation:max "j" T:arg => algebraMap T (hat T)
local notation "qr" => Ideal.Quotient.mk (pI R)
variable (W : CrystallineFibre G R p) (D : MarkedDiagram N V p)
local notation "U" a:arg => D.algebras.obj a
local notation "I" a:arg => Ideal.map (algebraMap B (U a)) IB
local notation "L" a:arg => Ideal.map (algebraMap B (U a)) J
local notation:max "red" a:arg => Ideal.Quotient.mk (L a)
local notation:max "π" a:arg => Ideal.Quotient.mk (I a)
local notation:max "c" a:arg => algebraMap B (U a)
local notation "v" => fun i : V.generators => qr (Subtype.val i)
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "T" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "varD" proof:arg a:arg => fun i => MarkedDiagram.polynomialMap D proof a (MvPolynomial.X i)

local notation:max "face" i:arg => CommAlgCat.Hom.hom (D.algebras.map (SimplexCategory.δ i))

local notation "m" a:arg => Marking.mark (MarkedDiagram.point D a)
local notation "c₀" => RingHom.comp (DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (E 0))) (ρ)
local notation "q₀" => Ideal.Quotient.mk (pI (T 0))

/-- Vanishing of the reduced alternating sum becomes congruence of the two PD images. -/
theorem closed_difference (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (e : ((U ⦋0⦌) ⧸ I ⦋0⦌) ≃+* hat (T 0))
    (eb : ∀ b, e (π ⦋0⦌ (c ⦋0⦌ b)) = j (T 0) ((E 0).structureMap (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (π ⦋0⦌ (varD hD ⦋0⦌ t)) = j (T 0) ((E 0).algebraMap.toRingHom (X t)))
    (w : U ⦋0⦌) (z : T 0) (hw : ev (T 0) (e (π ⦋0⦌ w)) = q₀ z)
    (hd : (m ⦋1⦌) (ι h) ∣ red ⦋1⦌ ((face 0) w) - red ⦋1⦌ ((face 1) w))
    (d : Fin 2 → (T 0) →+* (T 1))
    (hc : ∀ i, (d i).comp (E 0).structureMap.toRingHom = (E 1).structureMap.toRingHom)
    (hx : ∀ i t, d i ((E 0).algebraMap.toRingHom (X (0,t))) =
      (E 1).algebraMap.toRingHom (X (i,t))) :
    (p.val : T 1) ∣ d 1 z - d 0 z := by
  obtain ⟨e', ⟨eb', ex'⟩, _⟩ := (crystalline_toric_equiv W D hD ⦋1⦌).2
  obtain ⟨k, hk, hk'⟩ := closed_map W D ⦋1⦌ h hI e'
  have ht : k (red ⦋1⦌ ((face 0) w)) = k (red ⦋1⦌ ((face 1) w)) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hk', Ideal.mem_span_singleton]
    exact hd
  rw [hk, hk] at ht
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact (closed_face W D hD 0 (d 1) (hc 1) (hx 1) e e' eb ex eb' ex' w z hw).symm.trans
    (ht.trans (closed_face W D hD 1 (d 0) (hc 0) (hx 0) e e' eb ex eb' ex' w z hw))

/-- Transfer a closed class to the PD tests. Only the equations on the
given unraised polynomial variables are needed to identify the two arrows. -/
theorem closed_test (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (e : ((U ⦋0⦌) ⧸ I ⦋0⦌) ≃+* hat (T 0))
    (eb : ∀ b, e (π ⦋0⦌ (c ⦋0⦌ b)) = j (T 0) ((E 0).structureMap (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (π ⦋0⦌ (varD hD ⦋0⦌ t)) = j (T 0) ((E 0).algebraMap.toRingHom (X t)))
    (w : U ⦋0⦌) (z : T 0) (hw : ev (T 0) (e (π ⦋0⦌ w)) = q₀ z)
    (hd : (m ⦋1⦌) (ι h) ∣ red ⦋1⦌ ((face 0) w) - red ⦋1⦌ ((face 1) w))
    (M : DividedPowerRing.{u}) (hm : (p.val : M) = 0) (f g : (T 0) →+* M)
    (hf : (E 0).object.dividedPowers.IsDPMorphism M.dividedPowers f)
    (hg : (E 0).object.dividedPowers.IsDPMorphism M.dividedPowers g)
    (hb : f.comp (c₀) = g.comp (c₀)) (he : ∀ x, f x - g x ∈ M.ideal) : f z = g z := by
  have ha := toric_ideal V W 0
  have ha' := toric_ideal V W 1
  choose d hdp hc hx using pd_face («S» := DividedPowerRing.of S (pI S) W.powers)
    W.residue (v) (E 0) (E 1) ha ha'
  have hz := closed_difference W D hD h hI e eb ex w z hw hd d hc hx
  have hbc := coefficient_ext p hm (f.comp (E 0).structureMap.toRingHom)
    (g.comp (E 0).structureMap.toRingHom) hb
  exact pd_test («S» := DividedPowerRing.of S (pI S) W.powers)
    W.residue (v) (E 0) (E 1) ha ha' d hdp hc hx p.val z hz M hm f g hf hg hbc he

/-- Extend the p-th power formula from a generating set to all of R. -/
theorem power_on_functions {k R₁ P Q : Type u} [CommRing k] [CommRing R₁] [Algebra k R₁]
    [CommRing P] [CommRing Q] (p : Nat.Primes) (ε : P →+* Q) (s : R₁ →+* Q)
    (y : R₁ →+* P ⧸ Ideal.span {(p.val : P)}) (V : Finset R₁)
    (hv : Algebra.adjoin k (V : Set R₁) = ⊤)
    (hb : ∀ a : k, ∃ x, ε x = s (algebraMap k R₁ a) ∧
      y (algebraMap k R₁ a) = Ideal.Quotient.mk _ x ^ p.val)
    (hx : ∀ a ∈ V, ∃ x, ε x = s a ∧ y a = Ideal.Quotient.mk _ x ^ p.val)
    (a : R₁) : ∃ x, ε x = s a ∧ y a = Ideal.Quotient.mk _ x ^ p.val := by
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : P)})
  have hp : (p.val : P ⧸ Ideal.span {(p.val : P)}) = 0 :=
    (map_natCast q p.val).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _))
  have ha : a ∈ Algebra.adjoin k (V : Set R₁) := hv.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact hx _ h
  | algebraMap a => exact hb a
  | add a b _ _ h₁ h₂ =>
    obtain ⟨x, hx', hx''⟩ := h₁
    obtain ⟨z, hz', hz''⟩ := h₂
    refine ⟨x + z, by rw [map_add, hx', hz', map_add], ?_⟩
    obtain ⟨u, hu⟩ := exists_add_pow_prime_eq p.property (q x) (q z)
    rw [hp, zero_mul, zero_mul, zero_mul, add_zero] at hu
    rw [map_add, hx'', hz'', map_add]
    exact hu.symm
  | mul a b _ _ h₁ h₂ =>
    obtain ⟨x, hx', hx''⟩ := h₁
    obtain ⟨z, hz', hz''⟩ := h₂
    exact ⟨x * z, by rw [map_mul, hx', hz', map_mul], by rw [map_mul, hx'', hz'', map_mul, mul_pow]⟩

include W in
/-- On V(p,I) the given Adams marking is faithful and its image is
the entire equalizer of the two ordinary cofaces. -/
theorem closed_equalizer (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    (∀ y, (m ⦋0⦌) (ι h) ∣ (m ⦋0⦌) y → ι h ∣ y) ∧
    ∀ w : U ⦋0⦌, (m ⦋1⦌) (ι h) ∣ red ⦋1⦌ ((face 0) w) - red ⦋1⦌ ((face 1) w) →
      ∃ y, (m ⦋0⦌) (ι h) ∣ red ⦋0⦌ w - (m ⦋0⦌) y := by
  obtain ⟨e, ⟨eb, ex⟩, _⟩ := (crystalline_toric_equiv W D hD ⦋0⦌).2
  obtain ⟨k, hk, hk'⟩ := closed_map W D ⦋0⦌ h hI e
  obtain ⟨ε, hε, hker, hpoly, hbase⟩ := pd_augmentation («S» := DividedPowerRing.of S (pI S) W.powers)
    W.residue (v) (E 0) (toric_ideal V W 0) (toric_surjective V W)
  have hc (a : A₀) : ε (c₀ a) = qr (algebraMap A₀ R a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (RingHom.congr_fun hbase _).trans (W.residue_coeff a)
  have hP : (E 0).object.dividedPowers.IsSubDPIdeal (pI (T 0)) :=
    pd_prime p.val rfl (E 0).structureMap.toRingHom (E 0).structureMap.isDPMorphism
  obtain ⟨hz, b, hb, hy, hext⟩ := closed_coefficients N R p h hI
  let Q := Ideal.span {ι h}
  let q := Ideal.Quotient.mk Q
  let y := q.comp (pullbackCoordinate G R p)
  have hq : Q ≤ RingHom.ker (k.comp (m ⦋0⦌)) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      ← RingHom.mem_ker, hk']
    exact Ideal.mem_span_singleton_self _
  let u := Ideal.Quotient.lift Q _ hq
  have uq (z : Y) : u (q z) = k ((m ⦋0⦌) z) := rfl
  have ub (a : A₀) : u (b a) = q₀ (c₀ a) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hu : (m ⦋0⦌) (ι a) = red ⦋0⦌ (c ⦋0⦌ (algebraMap A B a)) := (D.point ⦋0⦌).over _
    rw [hb, uq, hu, hk, eb]
    rfl
  have uy (a : R) : ∃ x, ε x = qr a ∧ u (y a) = q₀ x ^ p.val := by
    refine power_on_functions p ε (qr) (u.comp y) V.generators V.generate ?_ ?_ a
    · intro z
      exact ⟨c₀ z, hc z, (congrArg u (hy z)).trans
        ((map_pow u _ _).trans (congrArg (· ^ p.val) (ub z)))⟩
    intro z hz'
    let i : Fin 1 × V.generators := (0, ⟨z,hz'⟩)
    refine ⟨(E 0).algebraMap.toRingHom (X i),
      (RingHom.congr_fun hpoly _).trans (eval₂Hom_X' _ _ _), ?_⟩
    have hl : D.lift ⦋0⦌ i = varD hD ⦋0⦌ i ^ p.val :=
      (hD.choose_spec.2.2.2.1 ⦋0⦌ i).trans (map_pow (D.polynomialMap hD ⦋0⦌) _ _)
    change k ((m ⦋0⦌) (pullbackCoordinate G R p i.2.val)) = _
    rw [← D.residue ⦋0⦌ i, hl, hk, map_pow, map_pow, ex, map_pow]
    rfl
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  obtain ⟨hi, hd⟩ := pd_equalizer p.val (qr) (E 0).object ε
    Ideal.Quotient.mk_surjective Ideal.mk_ker hε hker hP (c₀) hc b y u hz hy hext ub uy
  constructor
  · intro z hz'
    rw [← Ideal.mem_span_singleton, ← hk', RingHom.mem_ker] at hz'
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact hi (hz'.trans (map_zero u).symm)
  · intro w hw
    obtain ⟨z, hz'⟩ := Ideal.Quotient.mk_surjective (k (red ⦋0⦌ w))
    have hw' := closed_test W D hD h hI e eb ex w z ((hk w).symm.trans hz'.symm) hw
    obtain ⟨z', hu⟩ := hd z hw'
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective z'
    refine ⟨l, ?_⟩
    rw [← Ideal.mem_span_singleton, ← hk', RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hz'.symm.trans hu.symm

end Diagram

end Masullo.ADIV.PrimeComparison.HodgeTateZero
