module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTestPair
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltLocalization

/-! Complete II.3.8.4.1. Translating a matching Laurent section to a
matching numerator over perfect characteristic-p rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}
local notation "L" => Sharp.tilt p B e

/-- Matching on complete perfect characteristic-p algebras after inversion
of the parameter, written without localizations or chosen presentations. -/
@[expose] public def Matches (p : ℕ) [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) (y : S) : Prop :=
  ∀ (W : Type u) [CommRing W] [CharP W p] [PerfectRing W p] [Nontrivial W]
    (a b : S →+* W), a.comp f = b.comp f → IsAdicComplete (Ideal.span {a (f d)}) W →
      ∃ n : ℕ, a (f d) ^ n * a y = a (f d) ^ n * b y

private theorem restrict_mk {X Y : 𝒯} (f : X ⟶ Y) (x : X.obj.ring) :
    restrict P f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f.hom.val.hom x) :=
  ModP.map_mk p.val f.hom.val.hom.toRingHom x

private theorem restrict_comm {X Y : 𝒯} (f : X ⟶ Y) {W : Type u} [CommRing W]
    (a b : ModP Y.obj.ring p.val →+* W)
    (h : a.comp (restrict P f) = b.comp (restrict P f)) :
    (a.comp (Ideal.Quotient.mk (Ideal.span {(p.val : Y.obj.ring)}))).comp
      f.hom.val.hom.toRingHom =
    (b.comp (Ideal.Quotient.mk (Ideal.span {(p.val : Y.obj.ring)}))).comp
      f.hom.val.hom.toRingHom := by
  refine RingHom.ext fun x ↦ ?_
  have k := RingHom.congr_fun h (Ideal.Quotient.mk _ x)
  rw [RingHom.comp_apply, RingHom.comp_apply, restrict_mk] at k
  exact k

private theorem recover_mod {Y Z : 𝒯} (s : Y ⟶ Z) {W : Type u} [CommRing W] [CharP W p.val]
    (π : Z.obj.ring →+* W) (a : ModP Y.obj.ring p.val →+* W)
    (ha : π.comp s.hom.val.hom.toRingHom = a.comp (Ideal.Quotient.mk _))
    (c : ModP Z.obj.ring p.val →+* W)
    (hc : ∀ x, c (Ideal.Quotient.mk _ x) = π x) (x : ModP Y.obj.ring p.val) :
    c (restrict P s x) = a x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [restrict_mk, hc]
  exact RingHom.congr_fun ha x

/-- Matching of a numerator on the marked site implies matching for all
pairs of specializations to a perfect algebra complete at the equation. -/
public theorem numerator (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y : 𝒯} (f : X ⟶ Y) (y : ModP Y.obj.ring p.val)
    (h : ∀ {Z : 𝒯} (s t : Y ⟶ Z), f ≫ s = f ≫ t →
      loc P e Z (restrict P s y) = loc P e Z (restrict P t y)) :
    Matches p.val (parameter P e X) (restrict P f) y := by
  intro W _ _ _ _ a b hab hc
  rw [restrict_parameter] at hc ⊢
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : Y.obj.ring)})
  have hca : IsAdicComplete (Ideal.span {(a.comp q) (algebraMap T Y.obj.ring e)}) W := hc
  obtain ⟨Z, s, t, π, heq, hs, ht⟩ := pair P he hp f (a.comp q) (b.comp q)
    (restrict_comm P f a b hab)
  obtain ⟨n, hn⟩ := clear P e Z _ _ (h s t heq)
  let I := Ideal.span {(p.val : Z.obj.ring)}
  have hi : I ≤ RingHom.ker π := by
    rw [show I = Ideal.span {(p.val : Z.obj.ring)} from rfl, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
      CharP.cast_eq_zero]
  let c := Ideal.Quotient.lift I π (fun _ hx ↦ RingHom.mem_ker.mp (hi hx))
  have hπ (x : Z.obj.ring) : c (Ideal.Quotient.mk _ x) = π x := rfl
  have h1 := recover_mod P s π a hs c hπ
  have h2 := recover_mod P t π b ht c hπ
  have hd : c (parameter P e Z) = a (parameter P e Y) := by
    rw [← restrict_parameter P e s, h1]
  have hl := congrArg c hn
  rw [map_mul, map_mul, map_pow, hd, h1, h2] at hl
  exact ⟨n, hl⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
