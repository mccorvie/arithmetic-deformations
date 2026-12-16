module

public import Masullo.PartIV.Chapter2.StrataGrassmannian
public import Masullo.PartIV.Chapter2.FamilyCoefficients
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartIV.Chapter2.BoundedFormalStack_Imports

/-! Complete IV.2.4.4. A quotient presentation is specified on the free charts
before stackification. The map on objects is onto and induces bijections on arrows
over every nilpotent test. Descent allows projectives without a chosen basis. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

open scoped Polynomial
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R
local notation "GLr" R:max r:max => GL (Fin r) R

section Contraction
variable {D U : Type u} [CommRing D] [CommRing U] [Algebra D U] {r : ℕ}

/-- Paper: Complete (IV.2.4.4.1), p. 420. Both integral maps after clearing
poles. The two inclusions are equivalent to integrality of t^N C and t^N C⁻¹. -/
@[expose] def adicBound (t : D) (N : ℕ) (C : GLr U r) : Prop :=
  ∃ A B : Mat D r, A.map (algebraMap D U) = (algebraMap D U t)^N • C.val ∧
    B.map (algebraMap D U) = (algebraMap D U t)^N • (C⁻¹).val

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Kernel K_n. -/
@[expose] def inJetKernel (h : D) (n : ℕ) (g : GLr D r) : Prop :=
  ∀ i j, h^n ∣ (g.val - 1) i j

private theorem adic_conjugation_integral (h t : D) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (A B M : Mat D r)
    (hA : A.map (algebraMap D U) = (algebraMap D U t)^N • C.val)
    (hB : B.map (algebraMap D U) = (algebraMap D U t)^N • (C⁻¹).val) :
    let f := algebraMap D U
    f (h^n * t^(n-2*N)) • (A * M * B).map f =
      C.val * (f ((h*t)^n) • M.map f) * (C⁻¹).val := by
  intro f
  rw [Matrix.map_mul, Matrix.map_mul, hA, hB, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  dsimp only [f]
  rw [map_mul, map_pow, map_pow, mul_assoc _ (_ ^ N) _, ← pow_add, ← two_mul,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le, mul_pow, map_mul, map_pow, map_pow]

/-- Paper: Complete (IV.2.4.4.2), p. 421. Frobenius followed by conjugation. -/
@[expose] def conjugateFrob (φ : D →+* D) (C : GLr U r) (g : GLr D r) : GLr U r :=
  C * Matrix.GeneralLinearGroup.map ((algebraMap D U).comp φ) g * C⁻¹

/-- Paper: Complete (IV.2.4.4.2), p. 421. The two matrix inclusions. The smaller
ideal is retained so that the loss of exactly two pole bounds is visible. -/
theorem adic_contraction (φ : D →+* D) (h t : D) (I : Ideal D)
    (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I) (N n a : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (g : GLr D r)
    (hg : ∀ i j, (g.val - 1) i j ∈ Ideal.span {h^n} * I^a) :
    let J := Ideal.span {h^n * t^(n-2*N)} * I^a
    (∀ i j, ((conjugateFrob φ C g).val - 1) i j ∈ (algebraMap D U) '' (J : Set D)) ∧
      J ≤ Ideal.span {h^n} * I^(a+1) := by
  constructor
  · obtain ⟨A, B, hA, hB⟩ := hc
    let f := algebraMap D U
    have he : ∀ i j, ∃ z ∈ I^a, (h*t)^n * z = φ ((g.val - 1) i j) := by
      intro i j
      obtain ⟨z, hz, hz'⟩ := Ideal.mem_span_singleton_mul.mp (hg i j)
      refine ⟨φ z, ?_, ?_⟩
      · have hm := Ideal.mem_map_of_mem φ hz
        rw [Ideal.map_pow] at hm
        exact (Ideal.pow_right_mono hi a) hm
      · rw [← hz', map_mul, map_pow, hf]
    choose z hz hz' using he
    let M : Mat D r := Matrix.of z
    have hM : f ((h*t)^n) • M.map f = (Matrix.GeneralLinearGroup.map (f.comp φ) g).val - 1 := by
      have hmap : f ((h*t)^n) • M.map f = (g.val - 1).map (f.comp φ) := by
        ext i j
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply,
          ← map_mul, RingHom.comp_apply]
        exact congrArg f (hz' i j)
      rw [hmap, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    have hm := adic_conjugation_integral h t N n hn C A B M hA hB
    dsimp only at hm
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv] at hm
    intro i j
    refine ⟨h^n * t^(n-2*N) * (A*M*B) i j, Ideal.mem_span_singleton_mul.mpr
      ⟨(A*M*B) i j, ?_, rfl⟩, ?_⟩
    · rw [Matrix.mul_apply]
      apply Ideal.sum_mem
      intro k _
      apply Ideal.mul_mem_right
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (hz l k))
    · rw [map_mul]
      exact congrArg (fun X : Mat U r => X i j) hm
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    rw [mul_assoc, pow_succ']
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_, Ideal.mul_mem_mul (I.pow_mem_of_mem ht _ (Nat.sub_pos_of_lt hn)) hz, rfl⟩

section AdicMatrixLifts
private theorem adic_eq_of_mem_powers (I : Ideal D) [IsAdicComplete I D] {x y : D}
    (hxy : ∀ m, x - y ∈ I ^ m) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact hxy m

private theorem adic_matrix_limit (I : Ideal D) [IsAdicComplete I D] (p : ℕ → Mat D r)
    (hp : ∀ m i j, (p (m+1) - p m) i j ∈ I ^ m) :
    ∃ L : Mat D r, ∀ m i j, (L - p m) i j ∈ I ^ m := by
  have hc (i j) : ∀ {m n}, m ≤ n → p m i j ≡ p n i j
      [SMOD I ^ m • (⊤ : Submodule D D)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel (p m i j) (p n i j) (p (n+1) i j)]
      exact Ideal.add_mem _ ih ((Ideal.pow_le_pow_right hmn)
        (by rw [← neg_sub]; exact (I^n).neg_mem (hp n i j)))
  choose L hL using fun i j => IsPrecomplete.prec
    (inferInstance : IsPrecomplete I D) (hc i j)
  refine ⟨Matrix.of L, fun m i j => ?_⟩
  have h := hL i j m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rw [Matrix.sub_apply, Matrix.of_apply, ← neg_sub]
  exact (I^m).neg_mem h

private theorem adic_matrix_map_powers (I : Ideal D) (φ : D →+* D) (hi : I.map φ ≤ I)
    {a : ℕ} {x : D} (hx : x ∈ I ^ a) : φ x ∈ I ^ a := by
  have h := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hi a h

private theorem adic_matrix_mul_mem (J : Ideal D) {A : Mat D r}
    (hA : ∀ i j, A i j ∈ J) (B : Mat D r) :
    (∀ i j, (A * B) i j ∈ J) ∧ ∀ i j, (B * A) i j ∈ J := by
  constructor <;> intro i j <;> rw [Matrix.mul_apply] <;> apply Ideal.sum_mem <;> intro k _
  · exact Ideal.mul_mem_right _ _ (hA i k)
  · exact Ideal.mul_mem_left _ _ (hA k j)

private theorem adic_matrix_unit (I : Ideal D) [IsAdicComplete I D] (h : D) (hh : h ∈ I)
    (n : ℕ) (hn : 0 < n) (Z : Mat D r) : IsUnit (1 + h^n • Z) := by
  let q := Ideal.Quotient.mk I
  let M : Mat D r := 1 + h^n • Z
  have hq : q (h^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (I.pow_mem_of_mem hh _ hn)
  have hM : M.map q = 1 := by
    dsimp only [M]
    rw [Matrix.map_add _ (map_add q), Matrix.map_one _ (map_zero q) (map_one q),
      Matrix.map_smulₛₗ q q _ (fun _ => map_mul q _ _), hq, zero_smul, add_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (M.det - 1) = 0
  rw [map_sub, map_one, RingHom.map_det]
  change (M.map q).det - 1 = 0
  rw [hM, Matrix.det_one, sub_self]

private theorem adic_smul_difference {J : Ideal D} {X Y : Mat D r} (s : D)
    (hXY : ∀ i j, (X-Y) i j ∈ J) :
    ∀ i j, ((1 + s • X) - (1 + s • Y)) i j ∈ Ideal.span {s} * J := by
  rw [add_sub_add_left_eq_sub, ← smul_sub]
  intro i j
  exact Ideal.mem_span_singleton_mul.mpr ⟨_, hXY i j, rfl⟩

private theorem adic_affine_contraction (φ : D →+* D) (t : D) (I : Ideal D)
    (ht : t ∈ I) (hi : I.map φ ≤ I) (N n : ℕ) (hn : 2*N < n)
    (u A B V : Mat D r) :
    let F := fun Z : Mat D r => V + t^(n-2*N) • (u * (A * Z.map φ * B))
    ∀ a X Y, (∀ i j, (X-Y) i j ∈ I^a) → ∀ i j, (F X - F Y) i j ∈ I^(a+1) := by
  intro F a X Y hXY
  dsimp only [F]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mul_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ← Matrix.map_sub _ (map_sub φ)]
  have hm : ∀ i j, ((X-Y).map φ) i j ∈ I^a :=
    fun i j => adic_matrix_map_powers I φ hi (hXY i j)
  have hA := (adic_matrix_mul_mem _ hm A).2
  have hB := (adic_matrix_mul_mem _ hA B).1
  have hu := (adic_matrix_mul_mem _ hB u).2
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, pow_succ']
  exact Ideal.mul_mem_mul (I.pow_mem_of_mem ht _ (Nat.sub_pos_of_lt hn)) (hu i j)

private theorem adic_affine_iterate (I : Ideal D) [IsAdicComplete I D] (F : Mat D r → Mat D r)
    (hF : ∀ a X Y, (∀ i j, (X-Y) i j ∈ I^a) → ∀ i j, (F X - F Y) i j ∈ I^(a+1)) :
    ∃ (p : ℕ → Mat D r) (L : Mat D r), p 0 = 0 ∧ (∀ m, p (m+1) = F (p m)) ∧
      F L = L ∧ ∀ m i j, (L - p m) i j ∈ I^m := by
  let p : ℕ → Mat D r := fun m => F^[m] 0
  have hstep (m : ℕ) : p (m+1) = F (p m) := Function.iterate_succ_apply' F m 0
  have hp (m : ℕ) : ∀ i j, (p (m+1) - p m) i j ∈ I^m := by
    induction m with
    | zero => intro i j; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m hm =>
      rw [hstep (m+1)]
      simpa only [← hstep] using hF m _ _ hm
  obtain ⟨L, hL⟩ := adic_matrix_limit I p hp
  refine ⟨p, L, rfl, hstep, ?_, hL⟩
  ext i j
  apply adic_eq_of_mem_powers I
  intro m
  have h := hF m L (p m) (hL m) i j
  rw [← hstep] at h
  exact Ideal.pow_le_pow_right (Nat.le_succ m)
    (by rw [← Matrix.sub_apply, ← sub_sub_sub_cancel_right (F L) L (p (m+1)),
      Matrix.sub_apply]; exact Ideal.sub_mem _ h (hL (m+1) i j))

private theorem adic_integral_iteration (φ : D →+* D) (h t : D) (I : Ideal D)
    [IsAdicComplete I D] (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    (N n : ℕ) (hn : 2*N < n) (C : GLr U r) (hc : adicBound t N C)
    (u : GLr D r) (hu : inJetKernel h n u) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    ∃ (p : ℕ → GLr D r) (g : GLr D r), p 0 = 1 ∧ inJetKernel h n g ∧
      i g = i u * conjugateFrob φ C g ∧
      (∀ m, inJetKernel h n (p m) ∧ i (p (m+1)) = i u * conjugateFrob φ C (p m)) ∧
      ∀ m a b, (g.val - (p m).val) a b ∈ Ideal.span {h^n} * I^m := by
  classical
  intro i
  obtain ⟨A, B, hA, hB⟩ := hc
  choose v hv using hu
  let V : Mat D r := Matrix.of v
  have huv : u.val = 1 + h^n • V := by
    ext a b
    have e := hv a b
    rw [Matrix.sub_apply, sub_eq_iff_eq_add, add_comm] at e
    exact e
  let F := fun Z : Mat D r => V + t^(n-2*N) • (u.val * (A * Z.map φ * B))
  obtain ⟨p, L, hp0, hp, hL, hlim⟩ :=
    adic_affine_iterate I F (adic_affine_contraction φ t I ht hi N n hn u.val A B V)
  let G (Z : Mat D r) : GLr D r := (adic_matrix_unit I h hh n (Nat.zero_lt_of_lt hn) Z).unit
  have hG (Z : Mat D r) : (G Z).val = 1 + h^n • Z := IsUnit.unit_spec _
  have hker (Z : Mat D r) : inJetKernel h n (G Z) := by
    intro a b
    rw [hG, add_sub_cancel_left]
    exact ⟨Z a b, rfl⟩
  have heq (Z : Mat D r) : i (G (F Z)) = i u * conjugateFrob φ C (G Z) := by
    apply Units.ext
    let f := algebraMap D U
    change (G (F Z)).val.map f = u.val.map f *
      (C.val * (G Z).val.map (f.comp φ) * (C⁻¹).val)
    have hφ : (G Z).val.map (f.comp φ) = 1 + f ((h*t)^n) • (Z.map φ).map f := by
      rw [hG, Matrix.map_add _ (map_add (f.comp φ)),
        Matrix.map_one _ (map_zero (f.comp φ)) (map_one (f.comp φ)),
        Matrix.map_smulₛₗ (f.comp φ) (f.comp φ) _ (fun _ => map_mul _ _ _),
        RingHom.comp_apply, map_pow φ, hf, Matrix.map_map]
      rfl
    rw [hG, hφ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv,
      Matrix.mul_add, Matrix.mul_one,
      ← adic_conjugation_integral h t N n hn C A B (Z.map φ) hA hB]
    dsimp only [F]
    rw [smul_add, ← add_assoc, ← huv, smul_smul, ← Matrix.mul_smul,
      ← Matrix.map_smulₛₗ f f _ (fun _ => map_mul f _ _), ← Matrix.map_mul,
      Matrix.map_add _ (map_add f)]
  refine ⟨G ∘ p, G L, ?_, hker L, by simpa only [hL] using heq L, ?_, ?_⟩
  · apply Units.ext
    rw [Function.comp_apply, hp0, hG, smul_zero, add_zero]
    rfl
  · intro m
    exact ⟨hker _, by rw [Function.comp_apply, Function.comp_apply, hp]; exact heq _⟩
  · intro m
    simp only [Function.comp_apply, hG]
    exact adic_smul_difference _ (hlim m)
end AdicMatrixLifts

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The successive partial
products, recursively u times the conjugate Frobenius of the previous product,
converge I-adically to the solution. -/
theorem adic_infinite_product (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (u : GLr D r) (hu : inJetKernel h n u) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    ∃ (p : ℕ → GLr D r) (g : GLr D r), p 0 = 1 ∧ inJetKernel h n g ∧
      i g = i u * conjugateFrob φ C g ∧
      (∀ m, inJetKernel h n (p m) ∧ i (p (m+1)) = i u * conjugateFrob φ C (p m)) ∧
      ∀ m a b, (g.val - (p m).val) a b ∈ Ideal.span {h^n} * I^m := by
  exact adic_integral_iteration φ h t I hh ht hf hi N n hn C hc u hu

section AdicKernel
private theorem adic_kernel_iff (h : D) (n : ℕ) (g : GLr D r) :
    inJetKernel h n g ↔
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {h^n})) g = 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {h^n})
  change (∀ i j, h^n ∣ (g.val - 1) i j) ↔ Matrix.GeneralLinearGroup.map q g = 1
  rw [Matrix.GeneralLinearGroup.ext_iff]
  have he : (g.val - 1).map q = g.val.map q - 1 := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_one _ (map_zero q) (map_one q)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change ((g.val - 1).map q) i j = 0 ↔ (g.val.map q) i j = (1 : Mat (D ⧸ Ideal.span {h^n}) r) i j
  rw [he, Matrix.sub_apply, sub_eq_zero]

private theorem adic_conjugate_lift (φ : D →+* D) (h t : D) (I : Ideal D)
    [IsAdicComplete I D] (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    (N n : ℕ) (hn : 2*N < n) (C : GLr U r) (hc : adicBound t N C)
    (g : GLr D r) (hg : inJetKernel h n g) :
    ∃ v : GLr D r, inJetKernel h n v ∧
      Matrix.GeneralLinearGroup.map (algebraMap D U) v = conjugateFrob φ C g := by
  have hm (i j) : (g.val - 1) i j ∈ Ideal.span {h^n} * I^0 := by
    rw [pow_zero, mul_one, Ideal.mem_span_singleton]
    exact hg i j
  obtain ⟨ha, hb⟩ := adic_contraction φ h t I ht hf hi N n 0 hn C hc g hm
  have hl (i j) : ∃ z, algebraMap D U (h^n * z) = ((conjugateFrob φ C g).val - 1) i j := by
    obtain ⟨x, hx, he⟩ := ha i j
    have hx' : x ∈ Ideal.span {h^n} := Ideal.mul_le_left (hb hx)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    exact ⟨z, he⟩
  choose z hz using hl
  let Z : Mat D r := Matrix.of z
  let hu := adic_matrix_unit I h hh n (Nat.zero_lt_of_lt hn) Z
  refine ⟨hu.unit, ?_, ?_⟩
  · intro i j
    rw [hu.unit_spec, add_sub_cancel_left]
    exact ⟨z i j, rfl⟩
  · apply Units.ext
    change (↑hu.unit : Mat D r).map (algebraMap D U) = (conjugateFrob φ C g).val
    rw [hu.unit_spec, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    ext i j
    rw [Matrix.add_apply, Matrix.map_apply]
    rw [add_comm]
    exact eq_sub_iff_add_eq.mp (hz i j)

private theorem adic_kernel_rigid (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (g : GLr D r) (hg : inJetKernel h n g)
    (he : Matrix.GeneralLinearGroup.map (algebraMap D U) g = conjugateFrob φ C g) : g = 1 := by
  let f := algebraMap D U
  have hinj : Function.Injective f := IsLocalization.injectiveₛ (M := Submonoid.powers t) U
    (fun s hs => by obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs; exact reg.pow k)
  have hpow (m : ℕ) : ∀ i j, (g.val - 1) i j ∈ Ideal.span {h^n} * I^m := by
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, mul_one, Ideal.mem_span_singleton]
      exact hg i j
    | succ m hm =>
      obtain ⟨ha, hb⟩ := adic_contraction φ h t I ht hf hi N n m hn C hc g hm
      intro i j
      obtain ⟨z, hz, hze⟩ := ha i j
      have hentry : f ((g.val - 1) i j) = ((conjugateFrob φ C g).val - 1) i j := by
        change ((g.val - 1).map f) i j = ((conjugateFrob φ C g).val - 1) i j
        rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
        change ((Matrix.GeneralLinearGroup.map f g).val - 1) i j = _
        rw [he]
      exact hinj (hze.trans hentry.symm) ▸ hb hz
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply adic_eq_of_mem_powers I
  intro m
  exact Ideal.mul_le_right (hpow m i j)
end AdicKernel

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The fixed point equation on
the kernel has exactly one solution by I-adic contraction. -/
theorem adic_fixed_point (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (u : GLr D r) (hu : inJetKernel h n u) :
    ∃! g : GLr D r, inJetKernel h n g ∧ Matrix.GeneralLinearGroup.map (algebraMap D U) g =
      Matrix.GeneralLinearGroup.map (algebraMap D U) u * conjugateFrob φ C g := by
  obtain ⟨_, g, _, hg, he, _, _⟩ :=
    adic_infinite_product φ h t I hh ht hf hi reg N n hn C hc u hu
  refine ⟨g, ⟨hg, he⟩, ?_⟩
  rintro g' ⟨hg', he'⟩
  have hk : inJetKernel h n (g⁻¹ * g') := by
    rw [adic_kernel_iff] at hg hg' ⊢
    simp only [map_mul, map_inv, hg, hg', inv_one, mul_one]
  apply Eq.symm
  apply inv_mul_eq_one.mp
  apply adic_kernel_rigid φ h t I ht hf hi reg N n hn C hc _ hk
  rw [map_mul, map_inv, he, he']
  simp only [conjugateFrob, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc,
    inv_mul_cancel_left]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Twisted K_n acts freely with
the ordinary left orbits. The identity target gives freeness. -/
theorem adic_kernel_orbits (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C C' : GLr U r) (hc : adicBound t N C) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    let act := fun g : GLr D r => i g * C * (i (Matrix.GeneralLinearGroup.map φ g))⁻¹
    (∀ g g', inJetKernel h n g → inJetKernel h n g' → act g = act g' → g = g') ∧
    ((∃ g, inJetKernel h n g ∧ act g = C') ↔ ∃ u, inJetKernel h n u ∧ i u * C = C') := by
  intro i act
  let F := conjugateFrob φ C
  have hact (g : GLr D r) : act g = i g * (F g)⁻¹ * C := by
    change i g * C * (i (Matrix.GeneralLinearGroup.map φ g))⁻¹ =
      i g * (C * i (Matrix.GeneralLinearGroup.map φ g) * C⁻¹)⁻¹ * C
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hfixed (g u : GLr D r) : act g = i u * C ↔ i g = i u * F g := by
    rw [hact, mul_left_inj, ← mul_inv_eq_iff_eq_mul]
  have horbit (g : GLr D r) (hg : inJetKernel h n g) :
      ∃ u, inJetKernel h n u ∧ act g = i u * C := by
    obtain ⟨v, hv, he⟩ := adic_conjugate_lift φ h t I hh ht hf hi N n hn C hc g hg
    refine ⟨g * v⁻¹, ?_, ?_⟩
    · rw [adic_kernel_iff] at hg hv ⊢
      simp only [map_mul, map_inv, hg, hv, inv_one, mul_one]
    · rw [hact, map_mul, map_inv, he]
  constructor
  · intro g g' hg hg' he
    let j := i.comp (Matrix.GeneralLinearGroup.map φ)
    have hcancel (x : GLr D r) : i x = act x * j x * C⁻¹ := by
      change i x = i x * C * (j x)⁻¹ * j x * C⁻¹
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    have hratio : i (g'⁻¹ * g) = F (g'⁻¹ * g) := by
      rw [map_mul, map_inv, hcancel g, he]
      change (i g')⁻¹ * (i g' * C * (j g')⁻¹ * j g * C⁻¹) =
        C * j (g'⁻¹ * g) * C⁻¹
      simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    have hk : inJetKernel h n (g'⁻¹ * g) := by
      rw [adic_kernel_iff] at hg hg' ⊢
      simp only [map_mul, map_inv, hg, hg', inv_one, mul_one]
    exact (inv_mul_eq_one.mp (adic_kernel_rigid φ h t I ht hf hi reg N n hn C hc _ hk hratio)).symm
  · constructor
    · rintro ⟨g, hg, he⟩
      obtain ⟨u, hu, heq⟩ := horbit g hg
      exact ⟨u, hu, heq.symm.trans he⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨_, g, _, hg, hfix, _, _⟩ := adic_infinite_product φ h t I hh ht hf hi reg N n hn C hc u hu
      exact ⟨g, hg, ((hfixed g u).mpr hfix).trans he⟩

section AdicMatrixFactorization
private theorem adic_periodic_one_side (T : D) (hT : IsRegular T) (A B : Mat D r)
    (hAB : A * B = T • (1 : Mat D r)) (hBA : B * A = T • (1 : Mat D r)) :
    let q := Ideal.Quotient.mk (Ideal.span {T})
    LinearMap.ker (A.map q).mulVecLin = LinearMap.range (B.map q).mulVecLin := by
  intro q
  have hq : q T = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  have hmap (M : Mat D r) (x : Fin r → D) :
      q ∘ M.mulVec x = (M.map q).mulVec (q ∘ x) :=
    funext (RingHom.map_mulVec q M x)
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    choose w hw using fun i : Fin r => Ideal.Quotient.mk_surjective (I := Ideal.span {T}) (x i)
    have hqx : q ∘ w = x := funext hw
    have hy (i : Fin r) : T ∣ A.mulVec w i := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      exact congrFun ((hmap A w).trans (hqx ▸ hx)) i
    choose y hy' using hy
    have hAy : A.mulVec w = T • y := funext hy'
    have hcancel : T • w = T • B.mulVec y := by
      rw [← Matrix.one_mulVec w, ← Matrix.smul_mulVec, ← hBA,
        ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_smul]
    have hwB : w = B.mulVec y := funext fun i => hT.1 (congrFun hcancel i)
    exact ⟨q ∘ y, by rw [Matrix.mulVecLin_apply, ← hmap, ← hwB, hqx]⟩
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB,
      Matrix.map_smulₛₗ q q _ (fun _ => map_mul q _ _), hq, zero_smul, Matrix.zero_mulVec]
end AdicMatrixFactorization

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Integral products and exact
alternating resolution modulo T, valid after any base change preserving regularity. -/
theorem adic_periodic_exact (T : D) (hT : IsRegular T) (A B : Mat D r)
    (hAB : A * B = T • (1 : Mat D r)) (hBA : B * A = T • (1 : Mat D r)) :
    let q := Ideal.Quotient.mk (Ideal.span {T})
    LinearMap.ker (A.map q).mulVecLin = LinearMap.range (B.map q).mulVecLin ∧
    LinearMap.ker (B.map q).mulVecLin = LinearMap.range (A.map q).mulVecLin := by
  exact ⟨adic_periodic_one_side T hT A B hAB hBA, adic_periodic_one_side T hT B A hBA hAB⟩
end Contraction

section Jets
variable {B : Type u} [CommRing B] {r : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Polynomial model for a frame
modulo h^n on the preimage U. The set consists of all polynomial lifts. -/
@[expose] def frameModulo (n : ℕ) (U : Submodule B[X] (Fin r → B[X]))
    (β : Set (Mat B[X] r)) : Prop :=
  ∃ M : Mat B[X] r,
    (∀ x, M.mulVec x ∈ U) ∧
    (∀ y ∈ U, ∃ x, ∃ z ∈ U, y = M.mulVec x + (Polynomial.X : B[X])^n • z) ∧
    (∀ x, (∃ z ∈ U, M.mulVec x = (Polynomial.X : B[X])^n • z) →
      ∀ i, Polynomial.X^n ∣ x i) ∧
    β = {M' | ∀ x, ∃ z ∈ U, (M' - M).mulVec x = (Polynomial.X : B[X])^n • z}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Y_{N,n} in one factor.
Polynomial submodules encode h-stability and the quotient being projective
encodes the summand condition in the finite free module modulo T = P^(2N). -/
structure BoundedFrame (P : B[X]) (N n r : ℕ) where
  U : Submodule B[X] (Fin r → B[X])
  lower (x : Fin r → B[X]) : P^(2*N) • x ∈ U
  finite : Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B)
  flat : Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B)
  β : Set (Mat B[X] r)
  basis : frameModulo n U β

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Jet matrices in the unique
polynomial representatives of degree less than n. -/
structure BasisJet (B : Type u) [CommRing B] (n r : ℕ) where
  M : Mat B[X] r
  trunc (i j : Fin r) (k : ℕ) (hk : n ≤ k) : (M i j).coeff k = 0
  unit : IsUnit (M.map Polynomial.constantCoeff)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Action graph on polynomial
models. The frame equation is written β' g = φ(g) β modulo h^n U'. -/
@[expose] def jetActionGraph {P : B[X]} {N n : ℕ} (σ : B →+* B) (Ψ : B[X])
    (g : BasisJet B n r) (x y : BoundedFrame P N n r) : Prop :=
  let Φ := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
  let A := g.M.map Φ
  (∀ v, v ∈ y.U ↔ ∃ u ∈ x.U, ∃ z, v = A.mulVec u + P^(2*N) • z) ∧
  ∀ M ∈ x.β, ∀ M' ∈ y.β, ∀ u,
    ∃ z ∈ y.U, (M' * g.M - A * M).mulVec u = (Polynomial.X : B[X])^n • z

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Recover the polynomial pair
from the integral matrix A = P^N C⁻¹ on a nilpotent test ring. -/
@[expose] def presentsFrame {P : B[X]} {N n : ℕ} (A : Mat (PowerSeries B) r)
    (x : BoundedFrame P N n r) : Prop :=
  let i := Polynomial.coeToPowerSeries.ringHom (R := B)
  (∀ u, u ∈ x.U ↔ ∃ v, i ∘ u = A.mulVec v) ∧
  ∀ M, M ∈ x.β ↔ ∃ Z : Mat (PowerSeries B) r,
    M.map i = A * (1 + (PowerSeries.X : PowerSeries B)^n • Z)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The object map in the
quotient presentation, specifying the lattice and frame simultaneously. -/
@[expose] def presentsComparison {P : B[X]} {N n : ℕ} {t : PowerSeries B}
    (C : GLr (Localization.Away t) r) (x : BoundedFrame P N n r) : Prop :=
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  ∃ A : Mat (PowerSeries B) r, A.map i = i (P : PowerSeries B)^N • (C⁻¹).val ∧
    presentsFrame A x

section NilpotentEvaluation
private theorem adic_evaluation_shift (Q : Type u) [AddCommGroup Q] [Module B Q]
    (H : Module.End B Q) (m : ℕ) (hm : H^m = 0) (a : ℕ → Q) (j : ℕ) :
    (∑ i ∈ Finset.range m, (H^i) (a (j+i))) =
      a j + H (∑ i ∈ Finset.range m, (H^i) (a (j+1+i))) := by
  calc
    _ = ∑ i ∈ Finset.range (m+1), (H^i) (a (j+i)) := by
      rw [Finset.sum_range_succ, hm, LinearMap.zero_apply, add_zero]
    _ = _ := by
      rw [Finset.sum_range_succ', map_sum, add_comm (a j)]
      simp only [pow_zero, one_apply_eq_self, Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', mul_apply_eq_comp, Nat.add_assoc, Nat.add_comm i 1]
end NilpotentEvaluation

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Exact sequence for a nilpotent
operator on a finite projective module, using coefficient sequences for Q⟦h⟧. -/
theorem adic_evaluation_exact (Q : Type u) [AddCommGroup Q] [Module B Q]
    (H : Module.End B Q) (m : ℕ) (hm : H^m = 0) :
    let d := fun a : ℕ → Q => fun i : ℕ => (if i = 0 then 0 else a (i-1)) - H (a i)
    let ev := fun a : ℕ → Q => ∑ i ∈ Finset.range m, (H^i) (a i)
    Function.Injective d ∧ Function.Surjective ev ∧
      ∀ a, ev a = 0 ↔ a ∈ Set.range d := by
  intro d ev
  let E (a : ℕ → Q) (j : ℕ) := ∑ i ∈ Finset.range m, (H^i) (a (j+i))
  have hshift (a : ℕ → Q) (j : ℕ) : E a j = a j + H (E a (j+1)) :=
    adic_evaluation_shift Q H m hm a j
  have heval (a : ℕ → Q) : ev a = E a 0 := by
    simp only [ev, E, Nat.zero_add]
  have htail (a : ℕ → Q) (j : ℕ) : E (d a) (j+1) = a j := by
    dsimp only [E, d]
    simp only [Nat.add_right_comm j 1, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, map_sub, Finset.sum_sub_distrib]
    have hcomm : (∑ i ∈ Finset.range m, (H^i) (H (a (j+i+1)))) =
        H (E a (j+1)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_apply_eq_comp, ((Commute.refl H).pow_left i).eq,
        mul_apply_eq_comp, Nat.add_right_comm j i]
    rw [hcomm]
    exact sub_eq_of_eq_add (hshift a j)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    funext j
    rw [← htail a j, ← htail b j, hab]
  · intro x
    let a : ℕ → Q := fun i => if i = 0 then x else 0
    refine ⟨a, ?_⟩
    have hzero : E a 1 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [a, Nat.one_add, Nat.add_one_ne_zero, ite_false, map_zero]
    rw [heval, hshift, hzero, map_zero, add_zero]
    exact ite_eq_left rfl
  · intro a
    constructor
    · intro ha
      refine ⟨fun j => E a (j+1), ?_⟩
      funext j
      cases j with
      | zero =>
        rw [heval, hshift] at ha
        simpa only [d, ite_true, zero_sub, Nat.zero_add] using (eq_neg_of_add_eq_zero_left ha).symm
      | succ j =>
        simp only [d, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
        exact sub_eq_of_eq_add (hshift a (j+1))
    · rintro ⟨b, rfl⟩
      rw [heval, hshift, htail]
      simp only [d, ite_true, zero_sub, neg_add_cancel]
end Jets

section Quotient
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
variable {B : Type u} [CommRing B]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Substitution of the
Frobenius remainder factors through jets. This is the divisibility
h^n t^n ∈ (h^n T) used to define the action. -/
theorem bounded_jet_substitution (P Ψ : B[X]) (v : B[X])
    (hΨ : Ψ = Polynomial.X * P * v) (N n : ℕ) (hn : 2*N < n) :
    Polynomial.X^n * P^(2*N) ∣ Ψ^n := by
  rw [hΨ, mul_pow, mul_pow]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (pow_dvd_pow _ hn.le)) _

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Equivalence on the free charts
before descent. Lattice and frame determine the object modulo K_n. Every arrow
in the finite quotient lifts uniquely to a twisted change of basis between the
chosen matrices. This is the presentation criterion on nilpotent tests. -/
@[expose] def boundedChart (P Ψ : B[X]) (t : PowerSeries B) (σ : B →+* B)
    (N n r : ℕ) : Prop :=
  let φ := fun a : PowerSeries B => PowerSeries.subst (PowerSeries.X*t) (PowerSeries.map σ a)
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  (∀ C : GLr (Localization.Away t) r, adicBound t N C →
    ∃! x : BoundedFrame P N n r, presentsComparison C x) ∧
  (∀ x : BoundedFrame P N n r, ∃ C : GLr (Localization.Away t) r,
    adicBound t N C ∧ presentsComparison C x) ∧
  ∀ (C D : GLr (Localization.Away t) r) (x y : BoundedFrame P N n r),
    adicBound t N C → adicBound t N D → presentsComparison C x → presentsComparison D y →
    ∀ g : BasisJet B n r,
      let lifts := fun u : GLr (PowerSeries B) r => u.val.map (PowerSeries.trunc n) = g.M ∧
        u.val.map i * C.val = D.val * (u.val.map φ).map i
      (jetActionGraph σ Ψ g x y ↔ ∃ u, lifts u) ∧ ∀ u v, lifts u → lifts v → u = v

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. A smooth finite type jet
group and separated finite type atlas over O by restriction of scalars.
Naturality and the action are specified even away from the closed fibre. -/
structure JetPresentation (π : O) (P Ψ : V[X]) (t : PowerSeries V)
    (σ : V ≃ₐ[O] V) (N n r : ℕ) where
  Y : FiniteModel O (fun R _ _ =>
    BoundedFrame (P.map (algebraMap V (V ⊗[O] R))) N n r)
  J : FiniteModel O (fun R _ _ => BasisJet (V ⊗[O] R) n r)
  smooth : Smooth J.π
  separated : IsSeparated Y.π
  affine : IsAffineHom J.π
  jets {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) g h :
    (J.pt S h).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (J.pt R g).val ↔
      h.M = g.M.map (Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom)
  pairs {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) x y :
    let p := Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom
    (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
      y.U = Submodule.span _ ((fun z => p ∘ z) '' (x.U : Set (Fin r → (V ⊗[O] R)[X]))) ∧
      ∀ M ∈ x.β, M.map p ∈ y.β
  action (R : Type u) [CommRing R] [Algebra O R]
      (g : BasisJet (V ⊗[O] R) n r) (x : BoundedFrame (P.map (algebraMap V (V ⊗[O] R))) N n r) :
    ∃! y, jetActionGraph (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom
      (Ψ.map (algebraMap V (V ⊗[O] R))) g x y
  action_laws (R : Type u) [CommRing R] [Algebra O R] :
    let act := jetActionGraph (N := N) (n := n) (r := r)
      (P := P.map (algebraMap V (V ⊗[O] R)))
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom
      (Ψ.map (algebraMap V (V ⊗[O] R)))
    (∀ (g : BasisJet (V ⊗[O] R) n r) x, g.M = 1 → act g x x) ∧
    ∀ g h (k : BasisJet (V ⊗[O] R) n r) x y z, act g x y → act h y z →
      (∀ i j, Polynomial.X^n ∣ (k.M - h.M * g.M) i j) → act k x z
  completion (R : Type u) [CommRing R] [Algebra O R] (nil : IsNilpotent (algebraMap O R π)) :
    let i := algebraMap V (V ⊗[O] R)
    boundedChart (P.map i) (Ψ.map i) (PowerSeries.map i t)
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom N n r

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Finite type quotient for
one place over v. Ψ is the polynomial remainder of Φ(h) over V.
The product over w is finite. -/
theorem bounded_presentation (π : O) [IsAdicComplete (Ideal.span {π}) O]
    [Module.Finite O V] [Algebra.Etale O V] (σ : V ≃ₐ[O] V)
    (P : V[X]) (hp : P.Monic) (hd : 0 < P.natDegree)
    (he : ∀ i < P.natDegree, algebraMap O V π ∣ P.coeff i)
    (t : PowerSeries V) (ht : Associated t (P : PowerSeries V))
    (N n r : ℕ) (hn : 2*N < n) :
    ∃ Ψ : V[X], Polynomial.X * P ∣ Ψ ∧ ((PowerSeries.X : PowerSeries V)^n * (P : PowerSeries V)^(2*N)) ∣
      PowerSeries.X*t - (Ψ : PowerSeries V) ∧
      Nonempty (JetPresentation π P Ψ t σ N n r) := by sorry
end Quotient

section Local
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

section NilpotentTensor
open Algebra.TensorProduct

private theorem bounded_tensor_left_zero {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (a : A) (ha : algebraMap A R a = 0) :
    (algebraMap A S a) ⊗ₜ[A] (1 : R) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
    ha, TensorProduct.tmul_zero]

private def bounded_tensor_quotient {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (J : Ideal S)
    (hJ : J ≤ RingHom.ker (algebraMap S (S ⊗[A] R))) :
    S ⊗[A] R ≃ₐ[A] (S ⧸ J) ⊗[A] R :=
  (AlgEquiv.quotientBot A _).symm.trans
    ((Ideal.quotientEquivAlgOfEq A ((Ideal.map_eq_bot_iff_le_ker _).mpr hJ).symm).trans
      (quotientTensorEquiv (R := A) A R S J).symm)

private theorem bounded_tensor_quotient_tmul {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (J : Ideal S)
    (hJ : J ≤ RingHom.ker (algebraMap S (S ⊗[A] R))) (s : S) (r : R) :
    bounded_tensor_quotient J hJ (s ⊗ₜ[A] r) = (Ideal.Quotient.mk J s) ⊗ₜ[A] r := by
  rw [bounded_tensor_quotient, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.quotientBot_symm_mk, Ideal.quotientEquivAlgOfEq_mk, quotientTensorEquiv_symm_apply_tmul]

/- Density modulo a power of the uniformizer makes every tensor a scalar from R. -/
private theorem bounded_nilpotent_base_tensor (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    ∃ e : v.adicCompletionIntegers F ⊗[𝓞 F] R ≃ₐ[𝓞 F] R,
      ∀ b : R, e.symm b = 1 ⊗ₜ[𝓞 F] b := by
  let O : Type u := v.adicCompletionIntegers F
  let a := canonicalGlobalUniformizer v
  obtain ⟨l, hl⟩ := nil
  have hkill : algebraMap (𝓞 F) R (a^l) = 0 := by
    rw [map_pow, IsScalarTower.algebraMap_apply (𝓞 F) O R]
    exact hl
  let J := IsLocalRing.maximalIdeal O ^ l
  have hJ : J ≤ RingHom.ker (algebraMap O (O ⊗[𝓞 F] R)) := by
    dsimp only [J]
    rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem]
    exact (map_pow (algebraMap (𝓞 F) O) a l) ▸ bounded_tensor_left_zero (S := O) (a^l) hkill
  let q := bounded_tensor_quotient J hJ
  let j : R →ₐ[𝓞 F] O ⊗[𝓞 F] R := includeRight
  let p : O ⊗[𝓞 F] R →ₐ[𝓞 F] R :=
    lift (IsScalarTower.toAlgHom (𝓞 F) O R) (AlgHom.id (𝓞 F) R) (fun _ _ => .all _ _)
  have hp : p.comp j = AlgHom.id _ _ := by
    ext b
    change p (1 ⊗ₜ[𝓞 F] b) = b
    rw [lift_tmul, map_one, AlgHom.id_apply, one_mul]
  have hj : Function.Surjective j := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨b+b', map_add j b b'⟩
    | tmul x b =>
      obtain ⟨c, hc⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) x l
      have hq : (Ideal.Quotient.mk J) (algebraMap (𝓞 F) O c) = (Ideal.Quotient.mk J) x :=
        Ideal.Quotient.eq.mpr hc
      have he : (algebraMap (𝓞 F) O c) ⊗ₜ[𝓞 F] b = x ⊗ₜ[𝓞 F] b := by
        apply q.injective
        simp only [q, bounded_tensor_quotient_tmul, hq]
      refine ⟨algebraMap (𝓞 F) R c * b, ?_⟩
      change (1 : O) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R c * b) = _
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
      simpa only [Algebra.algebraMap_eq_smul_one] using he
  have hleft : Function.LeftInverse p j := fun b => AlgHom.congr_fun hp b
  let e := AlgEquiv.ofBijective j ⟨hleft.injective, hj⟩
  exact ⟨e.symm, fun _ => rfl⟩

/- A map to a tower limit is bijective if all sufficiently late projections are bijective. -/
private theorem bounded_tower_bijective {S L : Type*} [Ring S] [Ring L]
    {T : ℕ → Type*} [∀ k, Ring (T k)] {τ : ∀ k, T (k+1) →+* T k}
    {π : ∀ k, L →+* T k} (hL : TauCeti.IsRingTowerLimit τ π)
    (f : S →+* L) (l : ℕ) (hb : ∀ k, l ≤ k → Function.Bijective ((π k).comp f)) :
    Function.Bijective f := by
  constructor
  · exact fun _ _ h => (hb l le_rfl).1 (congrArg (π l) h)
  intro x
  obtain ⟨z, hz⟩ := (hb l le_rfl).2 (π l x)
  refine ⟨z, hL.ext fun k => ?_⟩
  have descend (j m : ℕ) (hm : j ≤ m) (y : L) :
      π m y = π m x → π j y = π j x := by
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ m hm ih =>
      intro he
      apply ih
      rw [← hL.τ_π m y, ← hL.τ_π m x, he]
  obtain ⟨y, hy⟩ := (hb (max k l) (le_max_right ..)).2 (π (max k l) x)
  have e : z = y := (hb l le_rfl).1
    (hz.trans (descend l (max k l) (le_max_right ..) (f y) hy).symm)
  rw [e]
  exact descend k (max k l) (le_max_left ..) (f y) hy

/- A nonzero global element killing R generates a power of the maximal ideal in V.
   From that level onwards quotienting V has no effect after tensoring with R. -/
private theorem bounded_local_tensor (w : HeightOneSpectrum (𝓞 H)) (R : Type u)
    [CommRing R] [Algebra (𝓞 F) R] (a : 𝓞 F) (ha : algebraMap (𝓞 F) R a = 0)
    (hw : algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a) ≠ 0) :
    letI := ((algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
    ∃ e : w.adicCompletionIntegers H ⊗[𝓞 F] R ≃+* LocalCoeffRing F H w R,
      ∀ b c, e (b ⊗ₜ[𝓞 F] c) = LocalCoeffRing.fromInt F H w R b *
        LocalCoeffRing.fromParam F H w R c := by
  let V : Type u := w.adicCompletionIntegers H
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  let J := IsLocalRing.maximalIdeal V
  let hL := LocalCoeffRing.isRingTowerLimit F H w R
  let q (k : ℕ) : V →ₐ[𝓞 F] LocalCoeffQuot H w k :=
    { toRingHom := algebraMap V (LocalCoeffQuot H w k), commutes' := fun _ => rfl }
  let p (k : ℕ) := (Algebra.TensorProduct.map (q k) (AlgHom.id (𝓞 F) R)).toRingHom
  have hp : ∀ k, (localCoeffTowerStep F H w R k).comp (p (k+1)) = p k := by
    intro k
    apply Algebra.TensorProduct.ringHom_ext <;> ext x <;> rfl
  let f := hL.liftRingHom p hp
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨l, hl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr hw) hu
  have hJl : J^l = Ideal.span {algebraMap (𝓞 F) V a} := by
    dsimp only [J]
    rw [hu.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact hl.symm
  have hb : Function.Bijective f := by
    apply bounded_tower_bijective hL f l
    intro k hk
    rw [hL.comp_liftRingHom]
    have hJ : J^k ≤ RingHom.ker (algebraMap V (V ⊗[𝓞 F] R)) := by
      apply (Ideal.pow_le_pow_right hk).trans
      rw [hJl, Ideal.span_singleton_le_iff_mem]
      exact bounded_tensor_left_zero a ha
    have he : p k = (bounded_tensor_quotient (J^k) hJ).toRingEquiv.toRingHom := by
      apply RingHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b c => exact (bounded_tensor_quotient_tmul (J^k) hJ b c).symm
      | add x y hx hy =>
        rw [map_add, hx, hy]
        exact (map_add (bounded_tensor_quotient (J^k) hJ) x y).symm
    rw [he]
    exact (bounded_tensor_quotient (J^k) hJ).bijective
  refine ⟨RingEquiv.ofBijective f hb, fun b c => hL.ext fun k => ?_⟩
  rw [map_mul, LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromParam,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact hL.π_liftRingHom p hp k (b ⊗ₜ[𝓞 F] c)
end NilpotentTensor

section TensorProductComparison
open Algebra.TensorProduct

/- Insert the completed base O next to R, apply the semilocal decomposition to O ⊗ B,
   and distribute the tensor product over the finite set of places. -/
private theorem bounded_tensor_product {A B O R : Type u} [CommRing A] [CommRing B]
    [CommRing O] [CommRing R] [Algebra A B] [Algebra A O] [Algebra A R]
    {W : Type u} [Fintype W] [DecidableEq W] {V : W → Type u}
    [∀ w, CommRing (V w)] [∀ w, Algebra A (V w)]
    (eO : O ⊗[A] R ≃ₐ[A] R) (heO : ∀ c, eO.symm c = 1 ⊗ₜ[A] c)
    (eP : O ⊗[A] B ≃ₐ[A] (∀ w, V w)) :
    ∃ e : B ⊗[A] R ≃+* (∀ w, V w ⊗[A] R),
      ∀ b c w, e (b ⊗ₜ[A] c) w = eP (1 ⊗ₜ[A] b) w ⊗ₜ[A] c := by
  let e₁ : B ⊗[A] R ≃ₐ[A] B ⊗[A] (O ⊗[A] R) := Algebra.TensorProduct.congr AlgEquiv.refl eO.symm
  let e₂ : B ⊗[A] (O ⊗[A] R) ≃ₐ[A] (∀ w, R ⊗[A] V w) :=
    (Algebra.TensorProduct.assoc A A A B O R).symm.trans
      ((Algebra.TensorProduct.congr ((Algebra.TensorProduct.comm A B O).trans eP)
        (AlgEquiv.refl (R := A) (A₁ := R))).trans
        ((Algebra.TensorProduct.comm A (∀ w, V w) R).trans (piRight A A R V)))
  refine ⟨(e₁.trans e₂).toRingEquiv.trans
    (RingEquiv.piCongrRight fun w => (Algebra.TensorProduct.comm A R (V w)).toRingEquiv), ?_⟩
  intro b c w
  have h : e₁ (b ⊗ₜ[A] c) = b ⊗ₜ[A] ((1 : O) ⊗ₜ[A] c) :=
    congrArg (fun z => b ⊗ₜ[A] z) (heO c)
  rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, h]
  rfl
private theorem bounded_nilpotent_tensor (w : HeightOneSpectrum (𝓞 H))
    (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    letI := ((algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
    ∃ e : w.adicCompletionIntegers H ⊗[𝓞 F] R ≃+* LocalCoeffRing F H w R,
      ∀ b c, e (b ⊗ₜ[𝓞 F] c) = LocalCoeffRing.fromInt F H w R b *
        LocalCoeffRing.fromParam F H w R c := by
  let A := 𝓞 F
  let B := 𝓞 H
  let O : Type u := v.adicCompletionIntegers F
  obtain ⟨l, hl⟩ := nil
  let a := canonicalGlobalUniformizer v ^ l
  have ha : algebraMap A R a = 0 := by
    dsimp only [a]
    rw [map_pow, IsScalarTower.algebraMap_apply A O R]
    exact hl
  have hne : a ≠ 0 := pow_ne_zero _ (fun h => (canonicalLocalUniformizer_irreducible v).ne_zero
    (by rw [canonicalLocalUniformizer_eq, h, map_zero]))
  exact bounded_local_tensor w R a ha
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B (w.adicCompletionIntegers H))).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).2 hne))

open scoped AdicCompletionExtension in
private theorem bounded_coeff_product (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let W := {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
    Finite W ∧ ∃ e : (𝓞 H) ⊗[𝓞 F] R ≃+* (∀ w : W, LocalCoeffRing F H w.val R),
      ∀ z w, e z w = LocalCoeffRing.fromBaseTensor F H w.val R z := by
  classical
  intro W
  let A := 𝓞 F
  let B := 𝓞 H
  let O : Type u := v.adicCompletionIntegers F
  let V (w : W) : Type u := w.val.adicCompletionIntegers H
  let (w : W) : Algebra A (V w) := ((algebraMap B (V w)).comp (algebraMap A B)).toAlgebra
  let hOver (w : W) : w.val.asIdeal.LiesOver v.asIdeal := w.property
  have hfin : Finite W := Finite.of_injective
    (fun w : W => (⟨w.val.asIdeal, w.val.isPrime, w.property⟩ : v.asIdeal.primesOver B))
    (fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h)))
  let := Fintype.ofFinite W
  obtain ⟨eO, heO⟩ := bounded_nilpotent_base_tensor v R nil
  choose eV heV using (fun w : W => bounded_nilpotent_tensor w.val v R nil)
  let tower (w : W) : IsScalarTower A O (V w) := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra]
    exact (HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap F H v w.val x).symm)
  let eP : O ⊗[A] B ≃ₐ[A] (∀ w : W, V w) :=
    (v.adicCompletionIntegersSemilocalEquiv F B H).restrictScalars A
  obtain ⟨eB, heB⟩ := bounded_tensor_product eO heO eP
  let e := eB.trans (RingEquiv.piCongrRight eV)
  have he (z : B ⊗[A] R) (w : W) : e z w = LocalCoeffRing.fromBaseTensor F H w.val R z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
    | tmul b c =>
      have hP : eP (1 ⊗ₜ[A] b) w = algebraMap B (V w) b := by
        exact (v.adicCompletionIntegersSemilocalEquiv_tmul (K := F) (L := H) 1 b w).trans
          (by rw [map_one, one_mul])
      rw [RingEquiv.trans_apply, RingEquiv.piCongrRight_apply, heB, hP, heV]
      exact (LocalCoeffRing.fromBaseTensor_tmul F H w.val R b c).symm
  exact ⟨hfin, e, he⟩
end TensorProductComparison

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. On a nilpotent test the
global ring is the finite product of the surviving discs, by the restriction maps.
All completions over other places vanish. -/
theorem bounded_disc_product (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let W := {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
    Finite W ∧ Function.Bijective (fun a : GlobalDisc F H R => fun w : W =>
      localFamilyDiscMap F H w.val R a) ∧
    ∀ w : HeightOneSpectrum (𝓞 H), ¬ w.asIdeal.LiesOver v.asIdeal →
      Subsingleton (LocalCoeffRing F H w R) := by
  intro W
  let A := 𝓞 F
  let O : Type u := v.adicCompletionIntegers F
  obtain ⟨hfin, e, he⟩ := bounded_coeff_product (H := H) v R nil
  refine ⟨hfin, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply PowerSeries.ext
    intro k
    apply e.injective
    funext w
    rw [he, he]
    exact congrArg (PowerSeries.coeff k) (congrFun hxy w)
  · intro x
    refine ⟨PowerSeries.mk (fun k => e.symm (fun w => PowerSeries.coeff k (x w))), ?_⟩
    funext w
    apply PowerSeries.ext
    intro k
    change PowerSeries.coeff k (PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w.val R) _) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← he, e.apply_symm_apply]
  · intro w hw
    let v' := w.under A
    have hv' : w.asIdeal.LiesOver v'.asIdeal := inferInstance
    have hne : v' ≠ v := fun h => hw (h ▸ hv')
    obtain ⟨d, hd, hd'⟩ : ∃ d ∈ v'.asIdeal, d ∉ v.asIdeal := by
      by_contra! h
      exact hne (HeightOneSpectrum.ext (v'.isMaximal.eq_of_le v.isPrime.ne_top h))
    have hd_unit : IsUnit (algebraMap A R d) := by
      rw [IsScalarTower.algebraMap_apply A O R]
      exact ((v.isUnit_algebraMap_adicCompletionIntegers_iff d).mpr hd').map (algebraMap O R)
    exact LocalCoeffRing.subsingleton_of_ideal_map_top hv' R
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hd) hd_unit)

section FinitePlace
open IsLocalRing

private theorem bounded_etale_of_residue {O V : Type u} [CommRing O] [CommRing V]
    [Algebra O V] [IsLocalRing O] [IsLocalRing V] [IsNoetherianRing O]
    [IsLocalHom (algebraMap O V)] [Module.Finite O V] [Module.Free O V]
    [Finite (ResidueField O)] [Finite (ResidueField V)]
    (hm : (maximalIdeal O).map (algebraMap O V) = maximalIdeal V) :
    Algebra.Etale O V := by
  have : Module.Finite (ResidueField O) (ResidueField V) := Module.Finite.of_finite
  have : Algebra.IsSeparable (ResidueField O) (ResidueField V) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified O V := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  have : Algebra.FinitePresentation O V := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

open scoped AdicCompletionExtension in
private theorem bounded_local_etale {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) :
    letI := s.intMap.toAlgebra
    Module.Finite (v.adicCompletionIntegers F) (w.adicCompletionIntegers H) ∧
      Algebra.Etale (v.adicCompletionIntegers F) (w.adicCompletionIntegers H) := by
  let := s.liesOver
  let O : Type u := v.adicCompletionIntegers F
  let V : Type u := w.adicCompletionIntegers H
  have he : s.intMap = algebraMap O V := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra]
    have hc : Continuous (HeightOneSpectrum.adicCompletionIntegersExtension F H v w) := by
      refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
      have hc' : Continuous ((HeightOneSpectrum.adicCompletionExtension F H v w) ∘
          (Subtype.val : O → v.adicCompletion F)) :=
        (HeightOneSpectrum.continuous_adicCompletionExtension F H v w).comp continuous_subtypeVal
      exact hc'.congr fun x =>
        (HeightOneSpectrum.coe_adicCompletionIntegersExtension F H v w x).symm
    apply RingHom.ext
    intro x
    refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
      s.intMap_continuous hc ?_) x
    funext a
    exact (s.intMap_extends a).trans
      (HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap F H v w a).symm
  have hAlg : s.intMap.toAlgebra = (inferInstance : Algebra O V) :=
    Algebra.algebra_ext _ _ (fun x => RingHom.congr_fun he x)
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [hAlg]
  refine ⟨inferInstance, bounded_etale_of_residue ?_⟩
  rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton]
  have h := localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)
  rw [he] at h
  exact h

/- Upgrade the inverse of the scalar inclusion to an O-algebra map to change tensor bases. -/
private theorem bounded_tensor_change {A O V R : Type u} [CommRing A] [CommRing O]
    [CommRing V] [CommRing R] [Algebra A O] [Algebra A V] [Algebra A R]
    [Algebra O V] [Algebra O R] [IsScalarTower A O V] [IsScalarTower A O R]
    (e : O ⊗[A] R ≃ₐ[A] R) (he : ∀ b, e.symm b = 1 ⊗ₜ[A] b) :
    ∃ f : V ⊗[O] R ≃+* V ⊗[A] R, ∀ a b, f (a ⊗ₜ[O] b) = a ⊗ₜ[A] b := by
  let p : O ⊗[A] R →ₐ[O] R :=
    Algebra.TensorProduct.lift (Algebra.ofId O R) (AlgHom.id A R) (fun _ _ => .all _ _)
  have hp (z) : e z = p z := by
    obtain ⟨b, rfl⟩ := e.symm.surjective z
    rw [e.apply_symm_apply, he, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.id_apply]
  let e' : O ⊗[A] R ≃ₐ[O] R := AlgEquiv.ofCommutes e.toRingEquiv
    (fun x => (hp _).trans (p.commutes x))
  let i : V ⊗[O] R ≃ₐ[O] V ⊗[O] (O ⊗[A] R) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e'.symm
  let j := Algebra.TensorProduct.cancelBaseChange A O O V R
  refine ⟨(i.trans j).toRingEquiv, fun a b => ?_⟩
  have hi : i (a ⊗ₜ[O] b) = a ⊗ₜ[O] ((1 : O) ⊗ₜ[A] b) :=
    congrArg (fun z => a ⊗ₜ[O] z) (he b)
  rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, hi,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

private theorem bounded_family_tensor {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let O := v.adicCompletionIntegers F
    let V := w.adicCompletionIntegers H
    letI := s.intMap.toAlgebra
    ∃ e : V ⊗[O] R ≃+* LocalCoeffRing F H w R,
      ∀ a b, e (a ⊗ₜ[O] b) = LocalCoeffRing.fromInt F H w R a *
        LocalCoeffRing.fromParam F H w R b := by
  intro O V
  let := s.intMap.toAlgebra
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  have : IsScalarTower (𝓞 F) O V := IsScalarTower.of_algebraMap_eq
    (fun x => (s.intMap_extends x).symm)
  obtain ⟨e, he⟩ := bounded_nilpotent_base_tensor v R nil
  obtain ⟨f, hf⟩ := bounded_tensor_change (V := V) e he
  obtain ⟨j, hj⟩ := bounded_nilpotent_tensor w v R nil
  refine ⟨f.trans j, fun a b => ?_⟩
  rw [RingEquiv.trans_apply, hf]
  exact hj a b
end FinitePlace

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. The formal quotient at w,
including restriction of scalars. Its completion uses the actual family coefficients
and the prescribed Frobenius. The smooth atlas is quasi-compact and the diagonal
quasi-compact by separatedness of Y and affineness of J. -/
theorem bounded_finite_place {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (N n r : ℕ) (hn : 2*N < n) :
    let O := v.adicCompletionIntegers F
    let V := w.adicCompletionIntegers H
    letI := s.intMap.toAlgebra
    let π := canonicalLocalUniformizer v
    let t := G.localDivisionFactor v w 1
    Module.Finite O V ∧ Algebra.Etale O V ∧
    ∃ (σ : V ≃ₐ[O] V) (P Ψ : V[X]), σ.toRingEquiv = s.tauInt ∧ P.Monic ∧
      P.IsEisensteinAt (IsLocalRing.maximalIdeal V) ∧ P.natDegree = v.asIdeal.absNorm - 1 ∧
      Associated t (P : PowerSeries V) ∧ Polynomial.X * P ∣ Ψ ∧
      (PowerSeries.X^n * (P : PowerSeries V)^(2*N)) ∣ PowerSeries.X*t - (Ψ : PowerSeries V) ∧
      Nonempty (JetPresentation π P Ψ t σ N n r) ∧
      ∀ (R : Type u) [CommRing R] [Algebra O R] [Algebra (𝓞 F) R]
        [IsScalarTower (𝓞 F) O R], IsNilpotent (algebraMap O R π) →
        ∃ e : V ⊗[O] R ≃+* LocalCoeffRing F H w R,
          (∀ a b, e (a ⊗ₜ[O] b) = LocalCoeffRing.fromInt F H w R a *
            LocalCoeffRing.fromParam F H w R b) ∧
          ∀ z, e (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R) z) =
            LocalCoeffRing.frob s R (e z) := by
  intro O V π t
  let := s.intMap.toAlgebra
  obtain ⟨hfin, het⟩ := bounded_local_etale s
  let σ : V ≃ₐ[O] V := AlgEquiv.ofCommutes s.tauInt s.tauInt_intMap
  obtain ⟨P, u, hp, he, hd, ht⟩ := G.localDivisionFactor_exists_eisenstein s.liesOver 0
  rw [pow_zero, one_mul] at hd
  have hq : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  have hpos : 0 < P.natDegree := hd.symm ▸ Nat.sub_pos_of_lt hq
  have hass : Associated t (P : PowerSeries V) :=
    Associated.symm ⟨u, (mul_comm _ _).trans ht.symm⟩
  have hirr : Irreducible π := canonicalLocalUniformizer_irreducible v
  have : IsAdicComplete (Ideal.span {π}) O := by
    rw [← hirr.maximalIdeal_eq]
    infer_instance
  have hc (i : ℕ) (hi : i < P.natDegree) : algebraMap O V π ∣ P.coeff i := by
    have h := he.mem hi
    rw [← localUniformizer_span_eq_maximalIdeal s π hirr, Ideal.mem_span_singleton] at h
    exact h
  obtain ⟨Ψ, hΨ, hdvd, hpres⟩ := bounded_presentation π σ P hp hpos hc t hass N n r hn
  refine ⟨hfin, het, σ, P, Ψ, rfl, hp, he, hd, hass, hΨ, hdvd, hpres, ?_⟩
  intro R _ _ _ _ nil
  obtain ⟨e, he⟩ := bounded_family_tensor s R nil
  refine ⟨e, he, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he, he, map_mul,
      LocalCoeffRing.frob_fromInt, LocalCoeffRing.frob_fromParam]
    rfl
end Local

section Complete
variable {D : Type u} [CommRing D] {d : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Integral maps on a projective
given by an idempotent e. A = t^N C and B = t^N C⁻¹ are supported on the indicated
summands, with both inverse identities after clearing poles. -/
@[expose] def boundedIdempotent (φ : D →+* D) (t : D) (N : ℕ) (e A B : Mat D d) : Prop :=
  e*e = e ∧ e*A*e.map φ = A ∧ e.map φ*B*e = B ∧
    A*B = t^(2*N) • e ∧ B*A = t^(2*N) • e.map φ

section AdicCompatibleMatrices
private theorem adic_compatible_matrix (I : Ideal D) [IsAdicComplete I D] (p : ℕ → Mat D d)
    (hp : ∀ m, let q := Ideal.Quotient.mk (I^(m+1)); (p (m+1)).map q = (p m).map q) :
    ∃ X : Mat D d, ∀ m, X.map (Ideal.Quotient.mk (I^(m+1))) =
      (p m).map (Ideal.Quotient.mk (I^(m+1))) := by
  have hs (m i j) : (p (m+1) - p m) i j ∈ I^(m+1) :=
    Ideal.Quotient.eq.mp (congrArg (fun M : Mat (D ⧸ I^(m+1)) d => M i j) (hp m))
  obtain ⟨X, hX⟩ := adic_matrix_limit I p
    (fun m i j => Ideal.pow_le_pow_right (Nat.le_succ m) (hs m i j))
  refine ⟨X, fun m => Matrix.ext fun i j => Ideal.Quotient.eq.mpr ?_⟩
  have h := (I^(m+1)).add_mem (hX (m+1) i j) (hs m i j)
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using h

private theorem adic_matrix_eq_of_quotient (I : Ideal D) [IsAdicComplete I D] {X Y : Mat D d}
    (h : ∀ m, X.map (Ideal.Quotient.mk (I^(m+1))) = Y.map (Ideal.Quotient.mk (I^(m+1)))) :
    X = Y := by
  ext i j
  apply adic_eq_of_mem_powers I
  intro m
  exact Ideal.pow_le_pow_right (Nat.le_succ m)
    (Ideal.Quotient.eq.mp (congrArg (fun M : Mat (D ⧸ I^(m+1)) d => M i j) (h m)))

private theorem adic_idempotent_of_quotient (I : Ideal D) [IsAdicComplete I D] (φ : D →+* D)
    (t : D) (N : ℕ) (E C K : Mat D d)
    (h : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
      ∃ f : (D ⧸ I^(m+1)) →+* (D ⧸ I^(m+1)), f.comp q = q.comp φ ∧
        boundedIdempotent f (q t) N (E.map q) (C.map q) (K.map q)) :
    boundedIdempotent φ t N E C K := by
  refine ⟨adic_matrix_eq_of_quotient I ?_, adic_matrix_eq_of_quotient I ?_,
    adic_matrix_eq_of_quotient I ?_, adic_matrix_eq_of_quotient I ?_,
    adic_matrix_eq_of_quotient I ?_⟩
  all_goals
    intro m
    obtain ⟨f, hf, h1, h2, h3, h4, h5⟩ := h m
    let q := Ideal.Quotient.mk (I^(m+1))
    have hcomm : (E.map φ).map (Ideal.Quotient.mk (I^(m+1))) =
        (E.map (Ideal.Quotient.mk (I^(m+1)))).map f := by
      rw [Matrix.map_map, Matrix.map_map]
      exact congrArg (fun g : D →+* (D ⧸ I^(m+1)) => E.map g) hf.symm
    have hs (s : D) (M : Mat D d) : (s • M).map (Ideal.Quotient.mk (I^(m+1))) =
        (Ideal.Quotient.mk (I^(m+1))) s • M.map (Ideal.Quotient.mk (I^(m+1))) :=
      Matrix.map_smulₛₗ q q s (fun _ => map_mul q _ _) M
    first
    | simpa only [Matrix.map_mul] using h1
    | simpa only [Matrix.map_mul, hcomm] using h2
    | simpa only [Matrix.map_mul, hcomm] using h3
    | simpa only [Matrix.map_mul, hs, map_pow] using h4
    | simpa only [Matrix.map_mul, hs, map_pow, hcomm] using h5
end AdicCompatibleMatrices

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Passage to the limit with
one fixed bound, using compatible representatives for the idempotents and maps.
The ideal in the formal application is generated by the uniformizer. -/
theorem bounded_complete (I : Ideal D) [IsAdicComplete I D] (φ : D →+* D)
    (hi : I.map φ ≤ I) (t : D) (N : ℕ) (e A B : ℕ → Mat D d)
    (compat : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
                   (e (m+1)).map q = (e m).map q ∧ (A (m+1)).map q = (A m).map q ∧
                     (B (m+1)).map q = (B m).map q)
    (level : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
                  ∃ f : (D ⧸ I^(m+1)) →+* (D ⧸ I^(m+1)), f.comp q = q.comp φ ∧
                    boundedIdempotent f (q t) N ((e m).map q) ((A m).map q) ((B m).map q)) :
    ∃! x : Mat D d × Mat D d × Mat D d,
      boundedIdempotent φ t N x.1 x.2.1 x.2.2 ∧
      ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
           x.1.map q = (e m).map q ∧ x.2.1.map q = (A m).map q ∧ x.2.2.map q = (B m).map q :=
  by
  obtain ⟨E, hE⟩ := adic_compatible_matrix I e (fun m => (compat m).1)
  obtain ⟨C, hC⟩ := adic_compatible_matrix I A (fun m => (compat m).2.1)
  obtain ⟨K, hK⟩ := adic_compatible_matrix I B (fun m => (compat m).2.2)
  have he : boundedIdempotent φ t N E C K := by
    apply adic_idempotent_of_quotient I
    intro m
    simpa only [hE m, hC m, hK m] using level m
  refine ⟨⟨E, C, K⟩, ⟨he, fun m => ⟨hE m, hC m, hK m⟩⟩, ?_⟩
  rintro ⟨E', C', K'⟩ ⟨_, hm⟩
  exact Prod.ext
    (adic_matrix_eq_of_quotient I (fun m => (hm m).1.trans (hE m).symm))
    (Prod.ext
      (adic_matrix_eq_of_quotient I (fun m => (hm m).2.1.trans (hC m).symm))
      (adic_matrix_eq_of_quotient I (fun m => (hm m).2.2.trans (hK m).symm)))

section WitnessTransport
variable {K L : Type u} [Field K] [Field L] {N n r : ℕ}

private def witnessVec {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (Fin r → A) ≃ (Fin r → B) := (Equiv.refl _).arrowCongr e.toEquiv

private theorem witness_mulVec {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (M : Mat A r) (v : Fin r → A) :
    witnessVec e (M.mulVec v) = (e.mapMatrix M).mulVec (witnessVec e v) :=
  funext (RingHom.map_mulVec e.toRingHom M v)

private theorem witness_smul {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (a : A) (v : Fin r → A) :
    witnessVec e (a • v) = e a • witnessVec e v :=
  funext fun i => map_mul e a (v i)

private theorem witness_add {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (v w : Fin r → A) : witnessVec e (v+w) = witnessVec e v + witnessVec e w :=
  funext fun i => map_add e (v i) (w i)

private theorem witness_X (e : K ≃+* L) :
    Polynomial.mapEquiv e Polynomial.X = Polynomial.X :=
  Polynomial.map_X e.toRingHom

private theorem witness_frameModulo (e : K ≃+* L)
    {U : Submodule K[X] (Fin r → K[X])} {V : Submodule L[X] (Fin r → L[X])}
    {β : Set (Mat K[X] r)} {γ : Set (Mat L[X] r)}
    (hu : ∀ v, v ∈ U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ V)
    (hb : ∀ M, M ∈ β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ γ)
    (h : frameModulo n U β) : frameModulo n V γ := by
  let p := Polynomial.mapEquiv e
  have hp : p Polynomial.X = Polynomial.X := witness_X e
  obtain ⟨M, hM, hs, hi, he⟩ := h
  refine ⟨p.mapMatrix M, ?_, ?_, ?_, ?_⟩
  · refine (witnessVec p).forall_congr_right.mp fun v => ?_
    rw [← witness_mulVec]
    exact (hu _).mp (hM v)
  · refine (witnessVec p).forall_congr_right.mp fun v hv => ?_
    obtain ⟨x, z, hz, rfl⟩ := hs v ((hu _).mpr hv)
    refine ⟨witnessVec p x, witnessVec p z, (hu _).mp hz, ?_⟩
    rw [witness_add, witness_mulVec, witness_smul, map_pow, hp]
  · refine (witnessVec p).forall_congr_right.mp fun v hmem i => ?_
    obtain ⟨z, hz, heq⟩ := hmem
    obtain ⟨z, rfl⟩ := (witnessVec p).surjective z
    have hd := hi v ⟨z, (hu _).mpr hz, (witnessVec p).injective (by
      rw [witness_mulVec, witness_smul, map_pow, hp, heq])⟩ i
    obtain ⟨b, hb⟩ := hd
    refine ⟨p b, ?_⟩
    exact (congrArg p hb).trans (by rw [map_mul, map_pow, hp])
  · apply Set.ext
    refine p.mapMatrix.toEquiv.forall_congr_right.mp fun T => ?_
    refine (hb T).symm.trans ?_
    rw [he]
    refine (witnessVec p).forall_congr fun v =>
      (witnessVec p).exists_congr fun z => and_congr (hu z) ?_
    rw [← (witnessVec p).injective.eq_iff, witness_mulVec, map_sub, witness_smul, map_pow, hp]
    rfl

/- Pull back the submodule and the set of lifts along the inverse coefficient map.
   The induced semilinear surjection on quotients transfers finiteness. -/
private theorem witness_frame_map (e : K ≃+* L)
    (x : BoundedFrame Polynomial.X N n r (B := K)) :
    ∃ y : BoundedFrame Polynomial.X N n r (B := L),
      (∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y.U) ∧
      ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y.β := by
  let p := Polynomial.mapEquiv e
  let f : (Fin r → L[X]) →ₛₗ[p.symm.toRingHom] (Fin r → K[X]) :=
    { toFun := witnessVec p.symm
      map_add' := witness_add p.symm
      map_smul' := witness_smul p.symm }
  let V := x.U.comap f
  let γ := p.mapMatrix.symm ⁻¹' x.β
  have hu (v) : v ∈ x.U ↔ witnessVec p v ∈ V := by
    change v ∈ x.U ↔ (witnessVec p).symm (witnessVec p v) ∈ x.U
    rw [Equiv.symm_apply_apply]
  have hb (M) : M ∈ x.β ↔ p.mapMatrix M ∈ γ := by
    rw [Set.mem_preimage, RingEquiv.symm_apply_apply]
  have hlow (v) : (Polynomial.X : L[X])^(2*N) • v ∈ V := by
    obtain ⟨v, rfl⟩ := (witnessVec p).surjective v
    have hh := (hu _).mp (x.lower v)
    rw [witness_smul, map_pow, witness_X] at hh
    exact hh
  have hfin : Module.Finite L ((Fin r → L[X]) ⧸ V.restrictScalars L) := by
    let g : (Fin r → K[X]) →ₛₗ[e.toRingHom] (Fin r → L[X]) :=
      { toFun := witnessVec p
        map_add' := witness_add p
        map_smul' := fun c v => by
          funext i
          exact (Polynomial.map_smul (p := v i) e.toRingHom c) }
    have := x.finite
    apply Module.Finite.of_surjective ((x.U.restrictScalars K).mapQ (V.restrictScalars L) g
      (fun v hv => (hu v).mp hv))
    intro z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨v, rfl⟩ := (witnessVec p).surjective v
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact ⟨⟨V, hlow, hfin, Module.Projective.of_free, γ, witness_frameModulo e hu hb x.basis⟩, hu, hb⟩

private theorem witness_frame_ext {x y : BoundedFrame (Polynomial.X : K[X]) N n r}
    (hu : ∀ v, v ∈ x.U ↔ v ∈ y.U) (hb : ∀ M, M ∈ x.β ↔ M ∈ y.β) : x = y := by
  have h₁ : x.U = y.U := Submodule.ext hu
  have h₂ : x.β = y.β := Set.ext hb
  cases x
  cases y
  congr

private theorem witness_frames (e : K ≃+* L) (N n r : ℕ) :
    ∃ E : BoundedFrame (Polynomial.X : K[X]) N n r ≃ BoundedFrame (Polynomial.X : L[X]) N n r,
      (∀ x v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ (E x).U) ∧
      ∀ x M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ (E x).β := by
  choose f hf using (witness_frame_map (N := N) (n := n) (r := r) e)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      apply witness_frame_ext
      · intro v
        rw [(hf x).1, (hf y).1, h]
      · intro M
        rw [(hf x).2, (hf y).2, h]
    · intro y
      obtain ⟨x, hu, hb⟩ := witness_frame_map e.symm y
      refine ⟨x, witness_frame_ext (fun v => ?_) (fun M => ?_)⟩
      · let E := witnessVec (r := r) (Polynomial.mapEquiv e)
        have h : v ∈ y.U ↔ E (E.symm v) ∈ (f x).U := (hu v).trans ((hf x).1 _)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      · let E := (Polynomial.mapEquiv e).mapMatrix (m := Fin r)
        have h : M ∈ y.β ↔ E (E.symm M) ∈ (f x).β := (hb M).trans ((hf x).2 _)
        rw [RingEquiv.apply_symm_apply] at h
        exact h.symm
  exact ⟨Equiv.ofBijective f hbij, fun x => (hf x).1, fun x => (hf x).2⟩

/- Changing the substitution by a multiple of X^(n+2N) changes the lattice equation
   by a vector in X^(2N)L and the frame equation by a vector in X^n U′. -/
private theorem witness_graph_change {K : Type u} [CommRing K] {Ψ Θ : K[X]}
    (hd : Polynomial.X^n * Polynomial.X^(2*N) ∣ Θ - Ψ)
    (g : BasisJet K n r) (x y : BoundedFrame (Polynomial.X : K[X]) N n r)
    (h : jetActionGraph (RingHom.id K) Ψ g x y) :
    jetActionGraph (RingHom.id K) Θ g x y := by
  let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Ψ)
  let B := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Θ)
  have hdiff (i j) : Polynomial.X^n * Polynomial.X^(2*N) ∣ (B - A) i j := by
    have he (p q : K[X]) : p.comp q = (p.map Polynomial.C).eval q :=
      Polynomial.eval₂_eq_eval_map _
    change _ ∣ (g.M i j).comp Θ - (g.M i j).comp Ψ
    rw [he, he]
    exact hd.trans (Polynomial.sub_dvd_eval_sub _ _ _)
  choose Z hZ using hdiff
  let T : Mat K[X] r := Matrix.of Z
  let X : K[X] := Polynomial.X
  have hBA : B = A + X^n • (X^(2*N) • T) := by
    rw [add_comm, ← sub_eq_iff_eq_add, smul_smul]
    exact Matrix.ext hZ
  have hdv (v) : B.mulVec v = A.mulVec v + X^(2*N) • (X^n • T.mulVec v) := by
    rw [hBA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_comm]
  obtain ⟨hu, hb⟩ := h
  constructor
  · intro v
    rw [hu]
    constructor
    · rintro ⟨u, h, z, rfl⟩
      refine ⟨u, h, z - X^n • T.mulVec u, ?_⟩
      rw [hdv, smul_sub, add_assoc, add_sub_cancel]
    · rintro ⟨u, h, z, rfl⟩
      refine ⟨u, h, X^n • T.mulVec u + z, ?_⟩
      rw [hdv, smul_add, add_assoc]
  · intro M hM M' hM' v
    obtain ⟨z, hz, he⟩ := hb M hM M' hM' v
    let u := T.mulVec (M.mulVec v)
    refine ⟨z - X^(2*N) • u, y.U.sub_mem hz (y.lower u), ?_⟩
    change (M' * g.M - B * M).mulVec v = X^n • (z - X^(2*N) • u)
    rw [hBA, Matrix.add_mul, ← sub_sub, Matrix.sub_mulVec, smul_sub, ← he,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]

private theorem witness_graph_map (e : K ≃+* L) (Ψ : K[X])
    (g : BasisJet K n r) (g' : BasisJet L n r)
    (x y : BoundedFrame (Polynomial.X : K[X]) N n r)
    (x' y' : BoundedFrame (Polynomial.X : L[X]) N n r)
    (hg : g'.M = (Polynomial.mapEquiv e).mapMatrix g.M)
    (hx : ∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ x'.U)
    (hy : ∀ v, v ∈ y.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y'.U)
    (hβ : ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ x'.β)
    (hγ : ∀ M, M ∈ y.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y'.β) :
    jetActionGraph (RingHom.id K) Ψ g x y ↔
      jetActionGraph (RingHom.id L) (Polynomial.mapEquiv e Ψ) g' x' y' := by
  let p := Polynomial.mapEquiv e
  let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Ψ)
  have hA : g'.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id L)) (p Ψ)) =
      p.mapMatrix A := by
    rw [hg]
    apply Matrix.ext
    intro i j
    exact (Polynomial.map_comp e.toRingHom (g.M i j) Ψ).symm
  dsimp only [jetActionGraph]
  rw [hA, hg]
  apply and_congr
  · refine (witnessVec p).forall_congr fun v => iff_congr (hy v) ?_
    refine (witnessVec p).exists_congr fun u => and_congr (hx u)
      ((witnessVec p).exists_congr fun z => ?_)
    rw [← (witnessVec p).injective.eq_iff, witness_add, witness_mulVec,
      witness_smul, map_pow, witness_X]
  · refine p.mapMatrix.toEquiv.forall_congr fun M => imp_congr (hβ M) ?_
    refine p.mapMatrix.toEquiv.forall_congr fun M' => imp_congr (hγ M') ?_
    refine (witnessVec p).forall_congr fun v =>
      (witnessVec p).exists_congr fun z => and_congr (hy z) ?_
    rw [← (witnessVec p).injective.eq_iff, witness_mulVec, map_sub, map_mul, map_mul,
      witness_smul, map_pow, witness_X]
    rfl

private theorem witness_jet (e : K ≃+* L) (g : BasisJet K n r) :
    ∃ g' : BasisJet L n r, g'.M = (Polynomial.mapEquiv e).mapMatrix g.M := by
  let p := Polynomial.mapEquiv e
  refine ⟨⟨p.mapMatrix g.M, ?_, ?_⟩, rfl⟩
  · intro i j k hk
    change ((g.M i j).map e.toRingHom).coeff k = 0
    rw [Polynomial.coeff_map, g.trunc i j k hk, map_zero]
  · have he : (p.mapMatrix g.M).map Polynomial.constantCoeff =
        e.mapMatrix (g.M.map Polynomial.constantCoeff) := by
      ext i j
      exact Polynomial.coeff_map e.toRingHom 0
    rw [he]
    exact g.unit.map e.mapMatrix

private theorem witness_matrix_smul {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) (M : Mat A r) :
    e.mapMatrix (a • M) = e a • e.mapMatrix M :=
  Matrix.ext fun i j => map_mul e a (M i j)

private theorem witness_series (e : K ≃+* L) :
    ∃ d : PowerSeries K ≃+* PowerSeries L,
      d PowerSeries.X = PowerSeries.X ∧
      (∀ b : K[X], d (b : PowerSeries K) = (Polynomial.mapEquiv e b : PowerSeries L)) ∧
      (∀ m a, Polynomial.mapEquiv e (PowerSeries.trunc m a) = PowerSeries.trunc m (d a)) ∧
      ∀ a, d (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2) a) =
        PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2) (d a) := by
  let f := PowerSeries.map e.toRingHom
  let d : PowerSeries K ≃+* PowerSeries L := RingEquiv.ofBijective f
    ⟨PowerSeries.map_injective _ e.injective, PowerSeries.map_surjective _ e.surjective⟩
  have hcoeff (i : ℕ) (a : PowerSeries K) :
      PowerSeries.coeff i (d a) = e.toRingHom (PowerSeries.coeff i a) :=
    PowerSeries.coeff_map e.toRingHom i a
  refine ⟨d, PowerSeries.map_X e.toRingHom, ?_, ?_, ?_⟩
  · intro b
    apply PowerSeries.ext
    intro i
    rw [Polynomial.mapEquiv_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
      hcoeff, Polynomial.coeff_coe]
    rfl
  · intro m a
    ext i
    rw [Polynomial.mapEquiv_apply, Polynomial.coeff_map, PowerSeries.coeff_trunc,
      PowerSeries.coeff_trunc, hcoeff]
    split
    · rfl
    · exact map_zero _
  · intro a
    apply PowerSeries.ext
    intro i
    rw [hcoeff,
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0), hcoeff,
      Algebra.algebraMap_self, Algebra.algebraMap_self]
    split
    · rfl
    · exact map_zero _

local notation "LocX" k:max => Localization.Away (PowerSeries.X : PowerSeries k)

private theorem witness_localization (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) :
    ∃ l : LocX K ≃+* LocX L, ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a) := by
  have h : (Submonoid.powers (PowerSeries.X : PowerSeries K)).map d.toMonoidHom =
      Submonoid.powers (PowerSeries.X : PowerSeries L) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hd
  exact ⟨IsLocalization.ringEquivOfRingEquiv _ _ d h, IsLocalization.ringEquivOfRingEquiv_eq h⟩

private theorem witness_clear (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (N : ℕ) (A : Mat (PowerSeries K) r) (C : GLr (LocX K) r) :
    A.map (algebraMap _ (LocX K)) =
      (algebraMap (PowerSeries K) (LocX K) PowerSeries.X)^N • C.val ↔
    (d.mapMatrix A).map (algebraMap _ (LocX L)) =
      (algebraMap (PowerSeries L) (LocX L) PowerSeries.X)^N •
        (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C).val := by
  have h : l.mapMatrix (A.map (algebraMap _ (LocX K))) =
      (d.mapMatrix A).map (algebraMap _ (LocX L)) := Matrix.ext fun i j => hl (A i j)
  rw [← l.mapMatrix.injective.eq_iff, h, witness_matrix_smul, map_pow, hl, hd,
    Matrix.GeneralLinearGroup.coe_mapEquiv_apply]

private theorem witness_bound (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (N : ℕ) (C : GLr (LocX K) r) :
    adicBound (PowerSeries.X : PowerSeries K) N C ↔
    adicBound (PowerSeries.X : PowerSeries L) N (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C) := by
  refine d.mapMatrix.toEquiv.exists_congr fun A => d.mapMatrix.toEquiv.exists_congr fun B =>
    and_congr (witness_clear d hd l hl N A C) ?_
  rw [← map_inv]
  exact witness_clear d hd l hl N B C⁻¹

private theorem witness_presents (e : K ≃+* L) (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X)
    (hc : ∀ b : K[X], d (b : PowerSeries K) = (Polynomial.mapEquiv e b : PowerSeries L))
    (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (C : GLr (LocX K) r) (x : BoundedFrame (Polynomial.X : K[X]) N n r)
    (y : BoundedFrame (Polynomial.X : L[X]) N n r)
    (hu : ∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y.U)
    (hb : ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y.β) :
    presentsComparison C x ↔
      presentsComparison (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C) y := by
  let p := Polynomial.mapEquiv e
  let i := Polynomial.coeToPowerSeries.ringHom (R := K)
  let j := Polynomial.coeToPowerSeries.ringHom (R := L)
  dsimp only [presentsComparison]
  refine d.mapMatrix.toEquiv.exists_congr fun A => and_congr ?_ ?_
  · rw [Polynomial.coe_X, Polynomial.coe_X, ← map_inv]
    exact witness_clear d hd l hl N A C⁻¹
  · apply and_congr
    · refine (witnessVec p).forall_congr fun u => iff_congr (hu u)
        ((witnessVec d).exists_congr fun v => ?_)
      have he : witnessVec d (i ∘ u) = j ∘ witnessVec p u := funext fun a => hc (u a)
      rw [← (witnessVec d).injective.eq_iff, he, witness_mulVec]
      rfl
    · refine p.mapMatrix.toEquiv.forall_congr fun M => iff_congr (hb M)
        (d.mapMatrix.toEquiv.exists_congr fun Z => ?_)
      have he : d.mapMatrix (M.map i) = (p.mapMatrix M).map j :=
        Matrix.ext fun a b => hc (M a b)
      rw [← d.mapMatrix.injective.eq_iff, he, map_mul, map_add, map_one,
        witness_matrix_smul, map_pow, hd]
      rfl

private theorem witness_lifts (e : K ≃+* L) (d : PowerSeries K ≃+* PowerSeries L)
    (ht : ∀ m a, Polynomial.mapEquiv e (PowerSeries.trunc m a) = PowerSeries.trunc m (d a))
    (hs : ∀ a, d (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2) a) =
      PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2) (d a))
    (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (C D : GLr (LocX K) r) (g : BasisJet K n r) (g' : BasisJet L n r)
    (hg : g'.M = (Polynomial.mapEquiv e).mapMatrix g.M) (u : GLr (PowerSeries K) r) :
    let i := algebraMap (PowerSeries K) (LocX K)
    let j := algebraMap (PowerSeries L) (LocX L)
    let F := Matrix.GeneralLinearGroup.mapEquiv (Fin r) l
    let v := Matrix.GeneralLinearGroup.mapEquiv (Fin r) d u
    (u.val.map (PowerSeries.trunc n) = g.M ∧ u.val.map i * C.val =
      D.val * (u.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2))).map i) ↔
    (v.val.map (PowerSeries.trunc n) = g'.M ∧ v.val.map j * (F C).val =
      (F D).val * (v.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2))).map j) := by
  intro i j F v
  let p := Polynomial.mapEquiv e
  have h₁ : p.mapMatrix (u.val.map (PowerSeries.trunc n)) = v.val.map (PowerSeries.trunc n) :=
    Matrix.ext fun a b => ht n (u.val a b)
  have h₂ : l.mapMatrix (u.val.map i) = v.val.map j := Matrix.ext fun a b => hl (u.val a b)
  have h₃ : l.mapMatrix ((u.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2))).map i) =
      (v.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2))).map j :=
    Matrix.ext fun a b => (hl _).trans (congrArg j (hs (u.val a b)))
  apply and_congr
  · rw [← p.mapMatrix.injective.eq_iff, h₁, hg]
  · rw [← l.mapMatrix.injective.eq_iff, map_mul, map_mul, h₂, h₃]
    rfl

/- Transport the three chart conditions along a field isomorphism. -/
private theorem witness_chart_transport (e : K ≃+* L)
    (h : boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id L) N n r) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id K) N n r := by
  obtain ⟨d, hd, hc, ht, hs⟩ := witness_series e
  obtain ⟨l, hl⟩ := witness_localization d hd
  obtain ⟨E, hu, hb⟩ := witness_frames e N n r
  let F := Matrix.GeneralLinearGroup.mapEquiv (Fin r) l
  let G := Matrix.GeneralLinearGroup.mapEquiv (Fin r) d
  have hB := witness_bound (r := r) d hd l hl N
  have hP (C : GLr (LocX K) r) (x) : presentsComparison C x ↔ presentsComparison (F C) (E x) :=
    witness_presents e d hd hc l hl C x (E x) (hu x) (hb x)
  simp only [boundedChart, PowerSeries.map_id, id_eq, ← pow_two] at h ⊢
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun C hC => ?_, fun x => ?_, ?_⟩
  · exact (E.existsUnique_congr (hP C)).mpr (h₁ (F C) ((hB C).mp hC))
  · refine (F.toEquiv.exists_congr fun C => and_congr (hB C) (hP C x)).mpr (h₂ (E x))
  · intro C D x y hC hD hx hy g
    obtain ⟨g', hg⟩ := witness_jet e g
    obtain ⟨ha, huniq⟩ := h₃ (F C) (F D) (E x) (E y) ((hB C).mp hC) ((hB D).mp hD)
      ((hP C x).mp hx) ((hP D y).mp hy) g'
    have hG := witness_graph_map e (Polynomial.X^2) g g' x y (E x) (E y) hg
      (hu x) (hu y) (hb x) (hb y)
    rw [map_pow, witness_X] at hG
    have hL := witness_lifts e d ht hs l hl C D g g' hg
    refine ⟨hG.trans (ha.trans (G.toEquiv.exists_congr hL).symm), ?_⟩
    intro a b ha hb
    exact G.injective (huniq (G a) (G b) ((hL a).mp ha) ((hL b).mp hb))

private theorem witness_chart_remainder {B : Type u} [CommRing B] (Ψ : B[X])
    (hd : (PowerSeries.X : PowerSeries B)^n * PowerSeries.X^(2*N) ∣
      PowerSeries.X * PowerSeries.X - (Ψ : PowerSeries B))
    (h : boundedChart Polynomial.X Ψ PowerSeries.X (RingHom.id B) N n r) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id B) N n r := by
  have hdiv : Polynomial.X^n * Polynomial.X^(2*N) ∣ Polynomial.X^2 - Ψ := by
    rw [← pow_add, Polynomial.X_pow_dvd_iff]
    have hs : (PowerSeries.X : PowerSeries B)^(n+2*N) ∣
        ((Polynomial.X^2 - Ψ : B[X]) : PowerSeries B) := by
      rw [pow_add, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, pow_two]
      exact hd
    rw [PowerSeries.X_pow_dvd_iff] at hs
    simpa only [Polynomial.coeff_coe] using hs
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  intro C D x y hC hD hx hy g
  obtain ⟨ha, hu⟩ := h₃ C D x y hC hD hx hy g
  have rev : Polynomial.X^n * Polynomial.X^(2*N) ∣ Ψ - Polynomial.X^2 := by
    rw [← neg_sub]
    exact dvd_neg.mpr hdiv
  exact ⟨Iff.trans ⟨witness_graph_change rev g x y, witness_graph_change hdiv g x y⟩ ha, hu⟩

/- Specialize the presentation at π = 0, then identify k ⊗[k] k with k.
   The remainder only agrees with X² modulo X^(n+2N), which suffices for the graph. -/
private theorem witness_chart (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id k) N n 1 := by
  have : IsAdicComplete (Ideal.span {(0 : k)}) k := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  have hc : ∀ i < (Polynomial.X : k[X]).natDegree,
      algebraMap k k 0 ∣ (Polynomial.X : k[X]).coeff i := by
    intro i hi
    rw [Polynomial.natDegree_X] at hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), Polynomial.coeff_X_zero]
    exact dvd_zero _
  obtain ⟨Ψ, _, hd, ⟨J⟩⟩ := bounded_presentation (0 : k) (AlgEquiv.refl (R := k) (A₁ := k))
    Polynomial.X Polynomial.monic_X (by rw [Polynomial.natDegree_X]; exact Nat.zero_lt_one)
    hc PowerSeries.X (by rw [Polynomial.coe_X]) N n 1 hn
  have hj := J.completion k (by rw [map_zero]; exact ⟨1, pow_one _⟩)
  let i := algebraMap k (k ⊗[k] k)
  have hσ : (Algebra.TensorProduct.map (AlgHom.id k k) (AlgHom.id k k)).toRingHom =
      RingHom.id (k ⊗[k] k) := by rw [Algebra.TensorProduct.map_id]; rfl
  dsimp only at hj
  rw [Polynomial.map_X, PowerSeries.map_X] at hj
  have hchart : boundedChart Polynomial.X (Ψ.map i) PowerSeries.X
      (RingHom.id (k ⊗[k] k)) N n 1 := by
    rw [← hσ]
    exact hj
  have he : (PowerSeries.X : PowerSeries k)^n * PowerSeries.X^(2*N) ∣
      PowerSeries.X * PowerSeries.X - (Ψ : PowerSeries k) := by
    rw [Polynomial.coe_X] at hd
    exact hd
  have hd' := map_dvd (PowerSeries.map i) he
  have hm : PowerSeries.map i (Ψ : PowerSeries k) = (Ψ.map i : PowerSeries (k ⊗[k] k)) := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  rw [map_mul, map_pow, map_pow, map_sub, map_mul, PowerSeries.map_X, hm] at hd'
  let e := (Algebra.TensorProduct.lid k k).symm.toRingEquiv
  let hL : Field (k ⊗[k] k) := (MulEquiv.isField (Field.toIsField k) e.symm.toMulEquiv).toField
  exact witness_chart_transport e (witness_chart_remainder _ hd' hchart)

private theorem witness_substitution (k : Type u) [Field k] :
    let h := (PowerSeries.X : PowerSeries k)
    ∃ φ : PowerSeries k →+* PowerSeries k,
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h := by
  intro h
  let I := Ideal.span {h}
  have hI : I = (⊥ : Ideal k).comap PowerSeries.constantCoeff := by
    ext y
    simp only [I, Ideal.mem_span_singleton, Ideal.mem_comap, Ideal.mem_bot, h,
      PowerSeries.X_dvd_iff]
  have hcomplete : IsAdicComplete I (PowerSeries k) := by
    rw [hI]
    exact PowerSeries.isAdicComplete_comap_constantCoeff (⊥ : Ideal k)
  have hs : PowerSeries.HasSubst (h^2) := PowerSeries.HasSubst.X_pow (by decide)
  let φ := (PowerSeries.substAlgHom hs (R := k)).toRingHom
  have hφ : φ h = h*h := by
    change PowerSeries.substAlgHom hs h = h*h
    rw [PowerSeries.substAlgHom_X, pow_two]
  have hmap : I.map φ ≤ I := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, hφ,
      Ideal.mem_span_singleton]
    exact dvd_mul_right h h
  exact ⟨φ, hcomplete, hmap, hφ⟩

private theorem witness_algebra (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    let h := (PowerSeries.X : PowerSeries k)
    let U := Localization.Away h
    ∃ (φ : PowerSeries k →+* PowerSeries k) (u : GL (Fin 1) (PowerSeries k)),
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧ IsRegular h ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h ∧ u.val 0 0 = 1+h^n ∧ u ≠ 1 ∧
      inJetKernel h n u ∧ adicBound h N (1 : GL (Fin 1) U) ∧
      boundedIdempotent φ h N (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k)) (h^N • 1) (h^N • 1) := by
  intro h U
  obtain ⟨φ, hcomplete, hmap, hφ⟩ := witness_substitution k
  have hne : h ≠ 0 := PowerSeries.X_ne_zero
  have hreg : IsRegular h := IsRegular.of_ne_zero hne
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hz : PowerSeries.constantCoeff (h^n) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn0.ne']
  have hu : IsUnit (1+h^n) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add, map_one, hz, add_zero]
    exact isUnit_one)
  let u : GL (Fin 1) (PowerSeries k) := Units.map (Matrix.scalar (Fin 1)).toMonoidHom hu.unit
  have huv : u.val = Matrix.scalar (Fin 1) (1+h^n) :=
    congrArg (Matrix.scalar (Fin 1)) hu.unit_spec
  have hu0 : u.val 0 0 = 1+h^n := by rw [huv, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  refine ⟨φ, u, hcomplete, hreg, hmap, hφ, hu0, ?_, ?_, ?_, ?_⟩
  · intro he
    apply pow_ne_zero n hne
    apply add_left_cancel (a := (1 : PowerSeries k))
    rw [add_zero, ← hu0, he]
    exact Matrix.one_apply_eq (0 : Fin 1)
  · intro i j
    have hi : i = 0 := Fin.fin_one_eq_zero i
    have hj : j = 0 := Fin.fin_one_eq_zero j
    rw [hi, hj, Matrix.sub_apply, hu0, Matrix.one_apply_eq, add_sub_cancel_left]
  · let f := algebraMap (PowerSeries k) U
    refine ⟨h^N • 1, h^N • 1, ?_, ?_⟩
    all_goals
      change ((h^N • (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k))).map f) =
        (f h)^N • (1 : Matrix (Fin 1) (Fin 1) U)
      rw [Matrix.map_smulₛₗ f f _ (fun _ => map_mul f _ _), map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  · have h1 : (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k)).map φ = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    refine ⟨Matrix.one_mul _, ?_, ?_, ?_, ?_⟩
    · rw [h1, Matrix.one_mul, Matrix.mul_one]
    · rw [h1, Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_add, two_mul]
    · rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_add, two_mul]

end WitnessTransport

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Joint witness with t = h,
φ(h) = h², and nonidentity kernel element 1+h^n on the closed fibre. -/
theorem bounded_witness (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    let h := (PowerSeries.X : PowerSeries k)
    let U := Localization.Away h
    ∃ (φ : PowerSeries k →+* PowerSeries k) (u : GLr (PowerSeries k) 1)
      (x : BoundedFrame Polynomial.X N n 1),
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧ IsRegular h ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h ∧ u.val 0 0 = 1+h^n ∧ u ≠ 1 ∧ inJetKernel h n u ∧
      adicBound h N (1 : GLr U 1) ∧ presentsComparison (1 : GLr U 1) x ∧
      boundedIdempotent φ h N (1 : Mat (PowerSeries k) 1) (h^N • 1) (h^N • 1) ∧
      boundedChart Polynomial.X (Polynomial.X^2) h (RingHom.id k) N n 1 := by
  intro h U
  obtain ⟨φ, u, hI, hr, hi, hφ, hu, hne, hk, hb, he⟩ := witness_algebra k N n hn
  have hc := witness_chart k N n hn
  obtain ⟨x, hx, _⟩ := hc.1 1 hb
  exact ⟨φ, u, x, hI, hr, hi, hφ, hu, hne, hk, hb, hx, he, hc⟩
end Complete

end Masullo.PartIV.Shtukas
