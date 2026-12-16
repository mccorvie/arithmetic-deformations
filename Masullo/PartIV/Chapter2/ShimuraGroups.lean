module

public import Masullo.PartIV.Chapter2.LocalSpaces
public import Mathlib.Algebra.DualNumber
import Masullo.PartIV.Chapter2.ShimuraGroups_Imports

/-! Complete IV.2.9.1 and IV.2.9.3–4. Finite flat levels, reduction and Tate coordinates. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]

variable {A B k : Type} [CommRing A] [CommRing B] [Field k]

/-- Paper: Complete IV.2.9.1, p. 438. The torsion functor of a p-divisible
group. The base is local in the applications. Surjectivity of p is for
the flat topology, not surjectivity on points over the original ring. -/
structure DivisiblePoints (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] where
  pts {B : Type} [CommRing B] : (A →+* B) → Type
  [group {B : Type} [CommRing B] (f : A →+* B) : AddCommGroup (pts f)]
  push {B C : Type} [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    pts f →+ pts (g.comp f)
  id_push {B : Type} [CommRing B] (f : A →+* B) (x : pts f) :
    push f (RingHom.id B) x = x
  comp_push {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
      (f : A →+* B) (g : B →+* C) (h : C →+* D) (x : pts f) :
    push f (h.comp g) x = push (g.comp f) h (push f g x)
  torsion {B : Type} [CommRing B] (f : A →+* B) (x : pts f) :
    ∃ r : ℕ, p ^ r • x = 0
  divisible {B : Type} [CommRing B] (f : A →+* B) (x : pts f) :
    ∃ (C : Type) (_ : CommRing C) (g : B →+* C),
      letI := g.toAlgebra
      Module.FaithfullyFlat B C ∧ Module.Finite B C ∧
        ∃ y : pts (g.comp f), p • y = push f g x

attribute [instance] DivisiblePoints.group

/-- Paper: Complete IV.2.9.1, p. 438. A finite flat level, representing
the kernel of multiplication by p^r on every test algebra. -/
structure TorsionLevel (X : DivisiblePoints p A) (n r : ℕ) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra A R]
  basis : Module.Basis (Fin (p ^ (r * n))) A R
  points {B : Type} [CommRing B] (f : A →+* B) :
    {g : R →+* B // g.comp (algebraMap A R) = f} ≃ {x : X.pts f // p ^ r • x = 0}
  natural {B C : Type} [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
      (t : R →+* B) (h : t.comp (algebraMap A R) = f) :
    (points (g.comp f) ⟨g.comp t, congrArg (g.comp ·) h⟩).val =
      X.push f g (points f ⟨t,h⟩).val

attribute [instance] TorsionLevel.ring TorsionLevel.alg

/-- Paper: Complete IV.2.9.1, p. 438. A Barsotti–Tate group of height n,
including the coordinate algebras of all its finite levels. -/
structure BTGroup (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (n : ℕ)
    extends DivisiblePoints p A where
  level (r : ℕ) : TorsionLevel toDivisiblePoints n r

/-- Paper: Complete IV.2.9.3, p. 440. Dimension of the special fibre.
At the identity, tangent vectors are lifts to the dual numbers. In
characteristic p the first level already contains the entire tangent space. -/
def BTGroup.HasDimension (X : BTGroup p A n) (s : A →+* k) (d : ℕ) : Prop :=
  let L := X.level 1
  let S := {v : L.R → k | ∃ (t : L.R →+* DualNumber k)
      (_ : t.comp (algebraMap A L.R) = (algebraMap k (DualNumber k)).comp s)
      (e : L.R →+* k) (he : e.comp (algebraMap A L.R) = s),
    (L.points s ⟨e, he⟩).val = 0 ∧ ∀ x, (t x).fst = e x ∧ (t x).snd = v x}
  CharP k p ∧ ∃ b : Fin d → (L.R → k), LinearIndependent k b ∧
    S = (Submodule.span k (Set.range b) : Set (L.R → k))

/-- Paper: Complete IV.2.9.3, p. 440. Test dimension by a basis of the
space of first-order lifts of the identity. -/
theorem BTGroup.hasDimension_iff (X : BTGroup p A n) (s : A →+* k) :
    X.HasDimension s d ↔
    let L := X.level 1
    let S := {v : L.R → k | ∃ (t : L.R →+* DualNumber k)
        (_ : t.comp (algebraMap A L.R) = (algebraMap k (DualNumber k)).comp s)
        (e : L.R →+* k) (he : e.comp (algebraMap A L.R) = s),
      (L.points s ⟨e, he⟩).val = 0 ∧ ∀ x, (t x).fst = e x ∧ (t x).snd = v x}
    CharP k p ∧ ∃ b : Fin d → (L.R → k), LinearIndependent k b ∧
      S = (Submodule.span k (Set.range b) : Set (L.R → k)) := by rfl

/-- Paper: Complete IV.2.9.4, p. 440. Identification on the residue
field or along any map of bases, natural on all test algebras. -/
structure BTIdentification (s : A →+* B) (X : BTGroup p A n) (Y : BTGroup p B n) where
  iso {C : Type} [CommRing C] (f : B →+* C) : X.pts (f.comp s) ≃+ Y.pts f
  natural {C D : Type} [CommRing C] [CommRing D] (f : B →+* C) (g : C →+* D)
      (x : X.pts (f.comp s)) :
    iso (g.comp f) (X.push (f.comp s) g x) = Y.push f g (iso f x)

/-- Paper: Complete IV.2.9.3, p. 440. A basis of the integral Tate
module in terms of compatible points on every generic fibre level. -/
structure TateCoordinates (X : BTGroup p A n) (j : A →+* k) where
  atLevel (r : ℕ) : (Fin n → ℤ_[p]) →+ X.pts j
  kernel (r : ℕ) (x) : atLevel r x = 0 ↔ ∀ i, (p : ℤ_[p]) ^ r ∣ x i
  image (r : ℕ) (y) : y ∈ Set.range (atLevel r) ↔ p ^ r • y = 0
  compatible (r : ℕ) (x) : p • atLevel (r+1) x = atLevel r x

section MultiplicativeGroup

open Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {A B : Type} [CommRing A] [CommRing B]

-- The test-algebra points are the p-primary torsion of its unit group.
private def multiplicativePoint (p : ℕ) (B : Type) [CommRing B] :=
  Additive (CommGroup.primaryComponent Bˣ p)
deriving AddCommGroup

private def multiplicativeValue : multiplicativePoint p B →+ Additive Bˣ :=
  (CommGroup.primaryComponent Bˣ p).subtype.toAdditive

private theorem multiplicativeValue_injective :
    Function.Injective (multiplicativeValue (p := p) (B := B)) :=
  Subtype.val_injective

private theorem multiplicative_smul_iff (m : ℕ) (x : multiplicativePoint p B) :
    m • x = 0 ↔ ((multiplicativeValue x).toMul : B) ^ m = 1 := by
  rw [← multiplicativeValue_injective.eq_iff, map_nsmul, map_zero]
  exact Units.ext_iff

private def multiplicativePush {C : Type} [CommRing C] (g : B →+* C) :
    multiplicativePoint p B →+ multiplicativePoint p C :=
  (((Units.map g).comp (CommGroup.primaryComponent Bˣ p).subtype).codRestrict
    (CommGroup.primaryComponent Cˣ p) (fun x => by
      obtain ⟨r, hr⟩ := x.property
      exact ⟨r, by rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_pow, hr, map_one]⟩)).toAdditive

private theorem adjoinRoot_pow {m : ℕ} (a : B) :
    AdjoinRoot.root (X ^ m - C a) ^ m = AdjoinRoot.of (X ^ m - C a) a := by
  have h := AdjoinRoot.eval₂_root (X ^ m - C a)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
  exact h

private def multiplicativePoints (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    DivisiblePoints p A where
  pts {B} _ _ := multiplicativePoint p B
  push _ g := multiplicativePush g
  id_push _ _ := multiplicativeValue_injective (Units.ext rfl)
  comp_push _ _ _ _ := multiplicativeValue_injective (Units.ext rfl)
  torsion _ x := by
    obtain ⟨r, hr⟩ := (Additive.toMul x).property
    exact ⟨r, (multiplicative_smul_iff _ _).mpr (congrArg Units.val hr)⟩
  divisible {B} _ _ x := by
    rcases subsingleton_or_nontrivial B with hB | hB
    · refine ⟨B, inferInstance, RingHom.id B, ?_, ?_, 0, ?_⟩
      · rw [show (RingHom.id B).toAlgebra = Algebra.id B from toAlgebra_algebraMap]
        infer_instance
      · rw [show (RingHom.id B).toAlgebra = Algebra.id B from toAlgebra_algebraMap]
        infer_instance
      · exact multiplicativeValue_injective (Units.ext (Subsingleton.elim _ _))
    let a : B := (multiplicativeValue x).toMul
    let P : B[X] := X ^ p - C a
    let R := AdjoinRoot P
    let g : B →+* R := algebraMap B R
    have hmon : P.Monic := monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
    have hdeg : P.natDegree = p := natDegree_X_pow_sub_C a
    let b := AdjoinRoot.powerBasisAux' hmon
    let : Nonempty (Fin P.natDegree) := ⟨⟨0, hdeg.symm ▸ (Fact.out : p.Prime).pos⟩⟩
    have hflat : Module.FaithfullyFlat B R :=
      Module.FaithfullyFlat.of_linearEquiv _ _ b.repr
    have hu : IsUnit (AdjoinRoot.root P) := by
      apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
      rw [adjoinRoot_pow]
      exact g.isUnit_map (Units.isUnit ((multiplicativeValue x).toMul))
    obtain ⟨r, hr⟩ := (Additive.toMul x).property
    have hy : hu.unit ^ p = Units.map g (multiplicativeValue x).toMul :=
      Units.ext (by
        rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.coe_map]
        exact (adjoinRoot_pow (m := p) a).trans (RingHom.congr_fun (AdjoinRoot.algebraMap_eq P).symm a))
    refine ⟨R, inferInstance, algebraMap B R, ?_, ?_,
      Additive.ofMul ⟨hu.unit, ⟨r + 1, ?_⟩⟩, ?_⟩
    · rw [toAlgebra_algebraMap]
      exact hflat
    · rw [toAlgebra_algebraMap]
      exact Module.Finite.of_basis b
    · rw [pow_succ', pow_mul, hy, ← map_pow]
      exact (congrArg (Units.map g.toMonoidHom) hr).trans (map_one _)
    · exact multiplicativeValue_injective hy

-- The coordinate algebra of the p^r-torsion is A[X]/(X^(p^r) - 1).
private def multiplicativeLevel (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] (r : ℕ) :
    TorsionLevel (multiplicativePoints p A) 1 r := by
  let P : A[X] := X ^ (p ^ r) - C 1
  have hmon : P.Monic := monic_X_pow_sub_C 1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hdeg : P.natDegree = p ^ (r * 1) := by rw [Nat.mul_one]; exact natDegree_X_pow_sub_C 1
  letI : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hroot : AdjoinRoot.root P ^ (p ^ r) = 1 := (adjoinRoot_pow 1).trans (map_one _)
  refine {
    R := AdjoinRoot P
    basis := (AdjoinRoot.powerBasisAux' hmon).reindex (finCongr hdeg)
    points := fun f => {
      toFun := fun g => ?_
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
    natural := ?_ }
  · have hg := (map_pow g.val (AdjoinRoot.root P) (p ^ r)).symm.trans
      ((congrArg g.val hroot).trans (map_one _))
    let u := rootsOfUnity.mkOfPowEq (g.val (AdjoinRoot.root P)) hg
    exact ⟨Additive.ofMul (⟨u.val, ⟨r, (mem_rootsOfUnity _ _).mp u.property⟩⟩ : CommGroup.primaryComponent _ p),
      (multiplicative_smul_iff _ _).mpr hg⟩
  · let y : multiplicativePoint p _ := x.val
    let a := ((multiplicativeValue y).toMul : _)
    have h : P.eval₂ f a = 0 := by
      simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.C_1,
        Polynomial.eval₂_one, sub_eq_zero]
      exact (multiplicative_smul_iff (p ^ r) y).mp x.property
    exact ⟨AdjoinRoot.lift f a h, AdjoinRoot.lift_comp_of h⟩
  · intro g
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · rw [AdjoinRoot.lift_comp_of]
      exact g.property.symm
    · rw [AdjoinRoot.lift_root]
      rfl
  · intro x
    apply Subtype.ext
    apply multiplicativeValue_injective
    apply Units.ext
    have hx : P.eval₂ f (↑(multiplicativeValue x.val).toMul) = 0 := by
      simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.C_1,
        Polynomial.eval₂_one, sub_eq_zero]
      exact (multiplicative_smul_iff _ _).mp x.property
    exact AdjoinRoot.lift_root hx
  · intro B C _ _ f g t ht
    exact multiplicativeValue_injective (Units.ext rfl)

private def multiplicativeGroup (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] :
    BTGroup p A 1 where
  toDivisiblePoints := multiplicativePoints p A
  level := multiplicativeLevel p A

-- Choose compatible primitive roots for the Tate coordinates.
private theorem multiplicative_roots {K : Type} [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ z : ℕ → K, (∀ r, IsPrimitiveRoot (z r) (p ^ r)) ∧
      ∀ r, z (r + 1) ^ p = z r := by
  have hp : p.Prime := Fact.out
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  let z : ℕ → K := fun r =>
    Nat.rec 1 (fun n x => if n = 0 then ζ else (IsAlgClosed.exists_pow_nat_eq x hp.pos).choose) r
  have hz1 : z 1 = ζ := ite_eq_left rfl
  have hz : ∀ r, z (r + 1) ^ p = z r := by
    intro r
    cases r with
    | zero => exact (congrArg (· ^ p) hz1).trans hζ.pow_eq_one
    | succ r =>
      have h : z (r + 1 + 1) = (IsAlgClosed.exists_pow_nat_eq (z (r + 1)) hp.pos).choose :=
        ite_eq_right (Nat.succ_ne_zero r)
      rw [h]
      exact (IsAlgClosed.exists_pow_nat_eq (z (r + 1)) hp.pos).choose_spec
  refine ⟨z, ?_, hz⟩
  intro r
  induction r with
  | zero => exact IsPrimitiveRoot.one
  | succ r ih =>
    rcases r with _ | r
    · simpa only [Nat.zero_add, hz1, pow_one] using hζ
    have hpow : z (r + 1 + 1) ^ (p ^ (r + 1 + 1)) = 1 := by
      rw [pow_succ', pow_mul, hz, ih.pow_eq_one]
    have hnot : ¬ orderOf (z (r + 1 + 1)) ∣ p ^ (r + 1) := by
      intro hd
      have h := (orderOf_dvd_iff_pow_eq_one).mp hd
      rw [pow_succ', pow_mul, hz] at h
      exact ih.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)) h
    have he := Nat.eq_prime_pow_of_dvd_least_prime_pow (p := p) hp hnot
      (orderOf_dvd_of_pow_eq_one hpow)
    exact he ▸ IsPrimitiveRoot.orderOf _

private def multiplicativeLevelHom {K : Type} [Field K] (r : ℕ) (z : K)
    (hz : IsPrimitiveRoot z (p ^ r)) [NeZero (p ^ r)] :
    ZMod (p ^ r) →+ multiplicativePoint p K :=
  let u := hz.toRootsOfUnity
  let hu : IsPrimitiveRoot (u.val : Kˣ) (p ^ r) := IsPrimitiveRoot.coe_units_iff.mp hz
  let f : rootsOfUnity (p ^ r) K →* CommGroup.primaryComponent Kˣ p :=
    (rootsOfUnity (p ^ r) K).subtype.codRestrict _ (fun x => ⟨r, x.property⟩)
  f.toAdditive.comp hu.zmodEquivRootsOfUnity.toAddMonoidHom

private theorem multiplicativeLevelHom_val {K : Type} [Field K] (r : ℕ) (z : K)
    (hz : IsPrimitiveRoot z (p ^ r)) [NeZero (p ^ r)] (m : ℕ) :
    ((multiplicativeValue (multiplicativeLevelHom r z hz m)).toMul : K) = z ^ m := by
  let hu : IsPrimitiveRoot (hz.toRootsOfUnity.val : Kˣ) (p ^ r) :=
    IsPrimitiveRoot.coe_units_iff.mp hz
  exact congrArg Units.val (hu.coe_zmodEquivRootsOfUnity_apply_natCast m)

private theorem multiplicativeTate {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Nontrivial A] (j : A →+* K) :
    Nonempty (TateCoordinates (multiplicativeGroup p A) j) := by
  have hp : p.Prime := Fact.out
  let (r : ℕ) : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨z, hprim, hz⟩ := multiplicative_roots (p := p) (K := K)
  let h (r : ℕ) := multiplicativeLevelHom r (z r) (hprim r)
  let red (r : ℕ) := PadicInt.toZModPow (p := p) r
  let eval : (Fin 1 → ℤ_[p]) →+ ℤ_[p] := Pi.evalAddMonoidHom _ 0
  have hval (r : ℕ) (x : ZMod (p ^ r)) :
      ((multiplicativeValue (h r x)).toMul : K) = z r ^ x.val := by
    rw [← multiplicativeLevelHom_val r (z r) (hprim r) x.val, ZMod.natCast_zmod_val]
  have hsur (r : ℕ) : Function.Surjective (red r) := fun x =>
    ⟨x.val, (map_natCast (red r) _).trans x.natCast_zmod_val⟩
  have hinj (r : ℕ) : Function.Injective (h r) := by
    intro x y he
    have e := congrArg (fun v => ((multiplicativeValue v).toMul : K)) he
    rw [hval, hval] at e
    have e' := (hprim r).pow_inj x.val_lt y.val_lt e
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod (p ^ r)) e'
  refine ⟨{
    atLevel := fun r => (h r).comp ((red r).toAddMonoidHom.comp eval)
    kernel := ?_
    image := ?_
    compatible := ?_ }⟩
  · intro r x
    have he (i : Fin 1) : i = 0 := Subsingleton.elim _ _
    change h r (red r (x 0)) = (0 : multiplicativePoint p K) ↔ _
    rw [← (h r).map_zero, (hinj r).eq_iff]
    rw [show red r (x 0) = 0 ↔ (p : ℤ_[p]) ^ r ∣ x 0 by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]]
    exact ⟨fun hx i => (he i).symm ▸ hx, fun hx => hx 0⟩
  · intro r y
    constructor
    · rintro ⟨x, rfl⟩
      apply (multiplicative_smul_iff _ _).mpr
      change ((multiplicativeValue (h r (red r (x 0)))).toMul : K) ^ (p ^ r) = 1
      rw [hval, pow_right_comm,
        (hprim r).pow_eq_one, one_pow]
    · intro hy
      obtain ⟨m, -, hm⟩ := (hprim r).eq_pow_of_pow_eq_one ((multiplicative_smul_iff _ _).mp hy)
      obtain ⟨a, ha⟩ := hsur r (m : ZMod (p ^ r))
      refine ⟨fun _ => a, multiplicativeValue_injective (Units.ext ?_)⟩
      change ((multiplicativeValue (h r (red r a))).toMul : K) = _
      rw [ha]
      exact (multiplicativeLevelHom_val r (z r) (hprim r) m).trans hm
  · intro r x
    apply multiplicativeValue_injective
    apply Units.ext
    change ((multiplicativeValue (h (r + 1) (red (r + 1) (x 0)))).toMul : K) ^ p =
      ((multiplicativeValue (h r (red r (x 0)))).toMul : K)
    let m := (red (r + 1) (x 0)).val
    have hm₁ : (m : ZMod (p ^ (r + 1))) = red (r + 1) (x 0) := ZMod.natCast_zmod_val _
    have hm₀ : (m : ZMod (p ^ r)) = red r (x 0) := by
      have he := PadicInt.cast_toZModPow r (r + 1) (Nat.le_succ r) (x 0)
      rw [← hm₁, ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ r))] at he
      exact he
    change ((multiplicativeValue (multiplicativeLevelHom _ _ (hprim (r + 1)) (red (r + 1) (x 0)))).toMul : K) ^ p =
      ((multiplicativeValue (multiplicativeLevelHom _ _ (hprim r) (red r (x 0)))).toMul : K)
    rw [← hm₀, ← hm₁, multiplicativeLevelHom_val, multiplicativeLevelHom_val, pow_right_comm, hz]

-- Identity lifts send the first-level generator to 1 + aε.
private def dualLift {K : Type} [Field K] (a : K) : DualNumber K :=
  TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a

private theorem dualLift_fst {K : Type} [Field K] (a : K) : (dualLift a).fst = 1 := by
  simp only [dualLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    add_zero]

private theorem dualLift_snd {K : Type} [Field K] (a : K) : (dualLift a).snd = a := by
  simp only [dualLift, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    zero_add]

private theorem dual_snd_eval {K : Type} [Field K] (s : A →+* K) (q : A[X]) (a : K) :
    (q.eval₂ ((algebraMap K (DualNumber K)).comp s) (dualLift a)).snd =
      a * (q.eval₂ ((algebraMap K (DualNumber K)).comp s) (dualLift 1)).snd := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, TrivSqZeroExt.snd_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [DualNumber.snd_mul, RingHom.comp_apply, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, zero_mul, add_zero, TrivSqZeroExt.snd_pow,
    dualLift_fst, dualLift_snd, one_pow, one_smul, nsmul_eq_mul, mul_one]
  ring

private theorem multiplicative_dimension {K : Type} [Field K] [CharP K p] [Nontrivial A]
    (s : A →+* K) : (multiplicativeGroup p A).HasDimension s 1 := by
  rw [BTGroup.hasDimension_iff]
  let P : A[X] := X ^ (p ^ 1) - C 1
  let f := (algebraMap K (DualNumber K)).comp s
  have hroot (a : K) : P.eval₂ f (dualLift a) = 0 := by
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.C_1,
      Polynomial.eval₂_one, sub_eq_zero, pow_one]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_pow, dualLift_fst, one_pow, TrivSqZeroExt.fst_one]
    · simp only [TrivSqZeroExt.snd_pow, dualLift_fst, one_pow, one_smul,
        dualLift_snd, TrivSqZeroExt.snd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let t (a : K) := AdjoinRoot.lift f (dualLift a) (hroot a)
  let e := (TrivSqZeroExt.fstHom K K K).toRingHom.comp (t 1)
  have he : e.comp (algebraMap A (AdjoinRoot P)) = s := by
    ext x
    change (t 1 (AdjoinRoot.of P x)).fst = s x
    have hh : t 1 (AdjoinRoot.of P x) = f x := AdjoinRoot.lift_of (hroot 1)
    rw [hh]
    exact TrivSqZeroExt.fst_inl K (s x)
  have hat (a : K) : t a (AdjoinRoot.root P) = (dualLift a) := AdjoinRoot.lift_root _
  have he₁ : e (AdjoinRoot.root P) = 1 := (congrArg TrivSqZeroExt.fst (hat 1)).trans (dualLift_fst 1)
  let b : AdjoinRoot P → K := fun q => (t 1 q).snd
  have hb : b ≠ 0 := fun h => by
    have hz := congrFun h (AdjoinRoot.root P)
    exact one_ne_zero (((congrArg TrivSqZeroExt.snd (hat 1)).trans (dualLift_snd 1)).symm.trans hz)
  have hscale (a : K) (q : AdjoinRoot P) : (t a q).snd = a * b q := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective q
    simp only [t, b, AdjoinRoot.lift_mk]
    exact dual_snd_eval s q a
  have hfst (a : K) : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (t a) = e :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun x => by
      simp only [e, t, RingHom.comp_apply, AdjoinRoot.lift_of])
      (by exact (congrArg TrivSqZeroExt.fst (hat a)).trans ((dualLift_fst a).trans he₁.symm))
  refine ⟨inferInstance, fun _ => b, .of_subsingleton 0 hb, ?_⟩
  have hrange : Set.range (fun _ : Fin 1 => b) = {b} := Set.range_const
  apply Set.ext
  intro v
  change (∃ (u : AdjoinRoot P →+* DualNumber K) (_ : u.comp (AdjoinRoot.of P) = f)
      (e' : AdjoinRoot P →+* K) (he' : e'.comp (AdjoinRoot.of P) = s),
    ((multiplicativeLevel p A 1).points s ⟨e', he'⟩).val = 0 ∧
      ∀ x, (u x).fst = e' x ∧ (u x).snd = v x) ↔
    v ∈ ((Submodule.span K (Set.range (fun _ : Fin 1 => b))) : Set (AdjoinRoot P → K))
  with_unfolding_all rw [hrange]
  let v' : AdjoinRoot P → K := v
  have hspan : v' ∈ K ∙ b ↔ ∃ a : K, a • b = v' := Submodule.mem_span_singleton
  refine Iff.trans ?_ hspan.symm
  constructor
  · rintro ⟨u, hu, e', he', hzero, hv⟩
    have heroot : e' (AdjoinRoot.root P) = 1 := by
      have h := congrArg (fun x : multiplicativePoint p K => ((multiplicativeValue x).toMul : K))
        hzero
      exact h
    let a := (u (AdjoinRoot.root P)).snd
    have htu : t a = u := AdjoinRoot.ringHom_ext
      ((AdjoinRoot.lift_comp_of _).trans hu.symm) (by
        rw [hat]
        exact TrivSqZeroExt.ext ((dualLift_fst a).trans ((hv _).1.trans heroot).symm)
          (dualLift_snd a))
    refine ⟨a, funext fun q => ?_⟩
    exact (hscale a q).symm.trans (htu ▸ (hv q).2)
  · rintro ⟨a, rfl⟩
    refine ⟨t a, AdjoinRoot.lift_comp_of _, e, he, ?_, fun x => ⟨?_, hscale a x⟩⟩
    · exact multiplicativeValue_injective (Units.ext he₁)
    · exact RingHom.congr_fun (hfst a) x

open IsLocalRing in
private theorem multiplicative_residue (p : ℕ) [Fact p.Prime] :
    ∃ s : 𝓞_ℂ_[p] →+* AlgebraicClosure (ZMod p), Function.Surjective s := by
  let O := 𝓞_ℂ_[p]
  let k := ResidueField O
  let red := residue O
  have hp : (p : k) = 0 := by
    rw [← map_natCast red, residue_eq_zero_iff]
    exact period_prime_nonunit p
  let : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have hn (x : ℂ_[p]) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
      Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
      ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
    exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm
  have hnorm : (NormedField.valuation (K := ℂ_[p])).Integers O := by
    have h (x : ℂ_[p]) : x ∈ O ↔ NormedField.valuation x ≤ 1 := by
      rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm]
      exact hn x
    exact ⟨Subtype.val_injective, fun x => (h x).mp x.property,
      fun {x} hx => ⟨⟨x, (h x).mpr hx⟩, rfl⟩⟩
  have hclosed : IsAlgClosed k := by
    refine IsAlgClosed.of_exists_root _ fun Q hm hirr => ?_
    have hl : Q ∈ Polynomial.lifts red :=
      (Polynomial.lifts_iff_coeff_lifts _).mpr fun _ => residue_surjective _
    obtain ⟨P, hP, hd, hmP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
    have hpos : 0 < P.natDegree := hd.symm ▸ hirr.natDegree_pos
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ_[p] P
      (Polynomial.degree_ne_of_natDegree_ne hpos.ne')
    have hmemb := hnorm.mem_of_integral ⟨P, hmP, hx⟩
    obtain ⟨z, hzval⟩ := hnorm.exists_of_le_one hmemb
    have hz : P.eval z = 0 := hnorm.hom_inj (by
      rw [map_zero, ← Polynomial.eval₂_at_apply]
      rw [hzval]
      exact hx)
    exact ⟨red z, by rw [← hP, Polynomial.eval_map, Polynomial.eval₂_hom, hz, map_zero]⟩
  -- Approximating within distance less than one preserves the residue.
  have halg : Algebra.IsAlgebraic (ZMod p) k := by
    refine ⟨fun y => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective (R := O) y
    let j : PadicAlgCl p →+* ℂ_[p] := algebraMap _ _
    have hj : DenseRange j := UniformSpace.Completion.denseRange_coe
    obtain ⟨x, hx⟩ := hj.exists_dist_lt (z : ℂ_[p]) zero_lt_one
    have hdist : ‖j x - (z : ℂ_[p])‖ < 1 := by
      simpa only [dist_comm (z : ℂ_[p]), dist_eq_norm] using hx
    have hxnorm : ‖j x‖ ≤ 1 := by
      calc
        ‖j x‖ = ‖j x - (z : ℂ_[p]) + z‖ := congrArg norm (sub_add_cancel _ _).symm
        _ ≤ max ‖j x - (z : ℂ_[p])‖ ‖(z : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le hdist.le (hnorm.norm_algebraMap_le_one z)
    let w : O := ⟨j x, (hn (j x)).mpr hxnorm⟩
    have hw : red w = red z := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (hnorm.norm_algebraMap_lt_one_iff.mp
        (by rw [map_sub]; exact hdist))
    rw [← hw]
    let Q := minpoly ℚ_[p] x
    have hQ : Q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hl : Q ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) :=
      (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, by
        apply (spectralValue_le_one_iff hQ).mp
        rw [← show spectralNorm ℚ_[p] (PadicAlgCl p) x = spectralValue Q from rfl, PadicAlgCl.spectralNorm_eq,
          ← PadicComplex.norm_extends p x]
        exact hxnorm⟩, rfl⟩
    obtain ⟨P, hP, -, hmP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
    let b : ℤ_[p] →+* O :=
      ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ (fun a =>
        (hn _).mpr (by
          rw [RingHom.comp_apply]
          exact (PadicComplex.norm_extends' p (a : ℚ_[p])).le.trans a.norm_le_one))
    have hcomp : red.comp b = (algebraMap (ZMod p) k).comp PadicInt.toZMod := by
      ext a
      have ha := PadicInt.toZMod_spec a
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      rw [ZMod.cast_eq_val, sub_eq_iff_eq_add] at hc
      have hc' := congrArg (red.comp b) hc
      rw [map_add, map_mul, map_natCast, map_natCast, hp, zero_mul, zero_add] at hc'
      exact hc'.trans ((map_natCast (algebraMap (ZMod p) k) _).symm.trans
        (congrArg (algebraMap (ZMod p) k) (ZMod.natCast_zmod_val _)))
    have hz : P.eval₂ b w = 0 := hnorm.hom_inj (by
      rw [map_zero, hom_eval₂]
      change P.eval₂ ((j.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp
        PadicInt.Coe.ringHom) (j x) = 0
      rw [← eval₂_map, hP, ← hom_eval₂]
      exact (congrArg j (minpoly.aeval ℚ_[p] x)).trans (map_zero j))
    refine ⟨P.map PadicInt.toZMod, (hmP.map _).ne_zero, ?_⟩
    rw [aeval_def, eval₂_map, ← hcomp, ← hom_eval₂, hz, map_zero]
  let : IsAlgClosure (ZMod p) k := ⟨hclosed, halg⟩
  let e := IsAlgClosure.equiv (ZMod p) k (AlgebraicClosure (ZMod p))
  exact ⟨e.toRingHom.comp red, e.surjective.comp residue_surjective⟩

end MultiplicativeGroup

/-- Paper: Complete IV.2.9.3, p. 440. A joint test of the finite flat,
tangent and Tate data on the multiplicative line, including a nonzero
generic point which disappears on reduction. -/
theorem multiplicative_BT_witness (p : ℕ) [Fact p.Prime] :
    ∃ (X : BTGroup p 𝓞_ℂ_[p] 1) (j : 𝓞_ℂ_[p] →+* ℂ_[p])
      (s : 𝓞_ℂ_[p] →+* AlgebraicClosure (ZMod p)) (T : TateCoordinates X j),
      Function.Injective j ∧ Function.Surjective s ∧ X.HasDimension s 1 ∧
      (∀ x : X.pts s, p • x = 0 → x = 0) ∧ T.atLevel 1 (fun _ => 1) ≠ 0 ∧
      ∃ Y : BTGroup p (AlgebraicClosure (ZMod p)) 1, Nonempty (BTIdentification s X Y) := by
  let X := multiplicativeGroup p 𝓞_ℂ_[p]
  let j : 𝓞_ℂ_[p] →+* ℂ_[p] := algebraMap _ _
  obtain ⟨s, hs⟩ := multiplicative_residue p
  obtain ⟨T⟩ := multiplicativeTate (p := p) j
  refine ⟨X, j, s, T, (PadicComplexInt.integers p).hom_inj, hs,
    multiplicative_dimension s, ?_, ?_, multiplicativeGroup p _, ?_⟩
  · intro x hx
    apply multiplicativeValue_injective
    apply Units.ext
    have h := (multiplicative_smul_iff p x).mp hx
    change ((multiplicativeValue x).toMul : AlgebraicClosure (ZMod p)) = 1
    simpa only [pow_one] using (ExpChar.pow_prime_pow_mul_eq_one_iff p 1 1 _).mp
      (by simpa only [pow_one, mul_one] using h)
  · intro hz
    have h := (T.kernel 1 (fun _ => 1)).mp hz 0
    rw [pow_one] at h
    have hu := (PadicInt.toZMod (p := p)).isUnit_map (isUnit_iff_dvd_one.mpr h)
    rw [map_natCast, ZMod.natCast_self] at hu
    exact not_isUnit_zero hu
  · exact ⟨{ iso := fun _ => AddEquiv.refl _, natural := fun _ _ _ => rfl }⟩


end Masullo.PartIV.Shtukas
