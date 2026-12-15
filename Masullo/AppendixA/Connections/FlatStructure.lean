module

public import Masullo.AppendixA.Relative.GaussManin
import Masullo.AppendixA.Connections.FlatStructure_Imports

/-! Complete, Appendix A.

ADI v1, §7.4 "Change of étale coordinates for modules with connection", Definition 7.4.1
(`def:i7-flat-q-connection`, displays (7.4.1) `eq:i7-twisted-leibniz` and (7.4.2)
`eq:i7-rational-base`), p. 94 (TeX lines 6863–6888). Lemmas 7.4.2–7.4.4 are in `Sec7e1`; Lemma 7.4.5,
Proposition 7.4.6 and Example 7.4.1 (TeX lines 6955–7092) in `Sec7e2`.

Conventions (whole file).
* A flat `q`-connection is formulated over an abstract *twist datum* `(B, γᵢ, ∇_{q,i}, cᵢ = hTᵢ)`
  (`TwistData`) recording the scalings, the Jackson derivatives `∇_{q,i} = (γᵢ − 1)/(hTᵢ)` and the
  identities among them used by Definition 7.4.1; the integral datum on `B = R⟦h⟧` (`intDatum`) and the
  rational datum on `B_ℚ = R_ℚ⟦h⟧` (`Sec7e2`) are its two instances. The operators `Dᵢ` are additive;
  `ℤ⟦h⟧`-linearity follows from the twisted Leibniz rule (the scalings fix and the Jackson derivatives
  kill the image of `ℤ⟦h⟧`).
* "Symmetric monoidal equivalence" is stated as: an equivalence of categories which is the identity on
  underlying modules and linear maps and preserves tensor products and the unit object on the nose.
  Associators, unitors and the symmetry are then those of the underlying modules. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory
open Masullo.ADII (h)
open Masullo.ADII.Scholze (ZFrame)
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)

/-! ### Definition 7.4.1: flat `q`-connections -/

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.1). The coefficient data of flat `q`-connections in
`d` étale coordinates: a commutative ring `B` with the scalings `γᵢ`, the Jackson derivatives
`∇_{q,i}` and the elements `cᵢ = hTᵢ`, subject to `γᵢ = 1 + cᵢ∇_{q,i}` (i.e.
`∇_{q,i} = (γᵢ − 1)/(hTᵢ)`), the twisted Leibniz rule for `∇_{q,i}` on `B`, commutation of the
`∇_{q,i}`, `γᵢ(cⱼ) = cⱼ` for `i ≠ j`, and regularity of `cᵢ`. -/
structure TwistData (B : Type) [CommRing B] (d : ℕ) where
  /-- The scalings `γᵢ`. -/
  γ : Fin d → B →+* B
  /-- The Jackson derivatives `∇_{q,i}`. -/
  δ : Fin d → B →+ B
  /-- The elements `cᵢ = hTᵢ`. -/
  c : Fin d → B
  /-- `γᵢ(b) = b + hTᵢ ∇_{q,i}(b)`. -/
  diff : ∀ i b, γ i b = b + c i * δ i b
  /-- The twisted Leibniz rule on `B`. -/
  mul : ∀ i a b, δ i (a * b) = γ i a * δ i b + δ i a * b
  /-- The Jackson derivatives commute. -/
  comm : ∀ i j b, δ i (δ j b) = δ j (δ i b)
  /-- `γᵢ(Tⱼ) = Tⱼ` for `i ≠ j`. -/
  γ_c : ∀ i j, i ≠ j → γ i (c j) = c j
  /-- `hTᵢ` is a nonzerodivisor. -/
  regular : ∀ i, IsSMulRegular B (c i)

variable {B : Type} [CommRing B] {d : ℕ}

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.1). A flat `q`-connection on a `B`-module `M`:
commuting additive operators `Dᵢ` with `Dᵢ(bv) = γᵢ(b)Dᵢ(v) + ∇_{q,i}(b)v`. -/
structure TwConn (T : TwistData B d) (M : Type) [AddCommGroup M] [Module B M] where
  /-- The operators `Dᵢ`. -/
  D : Fin d → M →+ M
  /-- Flatness: the operators commute. -/
  comm : ∀ i j v, D i (D j v) = D j (D i v)
  /-- The twisted Leibniz rule (7.4.1). -/
  leibniz : ∀ i (b : B) v, D i (b • v) = T.γ i b • D i v + T.δ i b • v

/-- Paper: Complete Definition A.7.4.1, p. 582. The unit connection: `B` with `Dᵢ = ∇_{q,i}`. -/
@[expose] def TwConn.unit (T : TwistData B d) : TwConn T B where
  D := T.δ
  comm := T.comm
  leibniz i a b := T.mul i a b

section Sec7eTwTensorHelpers

private structure sec7e_TwPair (P : Type) where
  fst : P
  snd : P

private theorem sec7e_TwPair.ext {P : Type} {p q : sec7e_TwPair P}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; congr

private theorem sec7e_δ_one {B : Type} [CommRing B] {d : ℕ} (T : TwistData B d) (i : Fin d) :
    T.δ i 1 = 0 := by
  have h := T.mul i 1 1
  rw [mul_one, map_one (T.γ i), one_mul, mul_one] at h
  exact add_eq_left.mp h.symm

end Sec7eTwTensorHelpers

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582 ("On a tensor product the semilinear operation sends
`m ⊗ n` to `Gᵢm ⊗ Gᵢn`"). The tensor operator `Dᵢ(m ⊗ n) = Dᵢm ⊗ n + m ⊗ Dᵢn + hTᵢ Dᵢm ⊗ Dᵢn`,
well defined since `γᵢ = 1 + hTᵢ∇_{q,i}`. -/
theorem exists_twTensorD (T : TwistData B d) {M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (CM : TwConn T M) (CN : TwConn T N) (i : Fin d) :
    ∃! U : M ⊗[B] N →+ M ⊗[B] N, ∀ m n,
      U (m ⊗ₜ n) = CM.D i m ⊗ₜ n + m ⊗ₜ CN.D i n + T.c i • (CM.D i m ⊗ₜ CN.D i n) := by
  let : AddCommGroup (sec7e_TwPair (M ⊗[B] N)) :=
    { zero := ⟨0, 0⟩
      add := fun p q => ⟨p.fst + q.fst, p.snd + q.snd⟩
      neg := fun p => ⟨-p.fst, -p.snd⟩
      sub := fun p q => ⟨p.fst - q.fst, p.snd - q.snd⟩
      nsmul := fun n p => ⟨n • p.fst, n • p.snd⟩
      zsmul := fun n p => ⟨n • p.fst, n • p.snd⟩
      add_assoc := fun _ _ _ => sec7e_TwPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => sec7e_TwPair.ext (zero_add _) (zero_add _)
      add_zero := fun _ => sec7e_TwPair.ext (add_zero _) (add_zero _)
      nsmul_zero := fun _ => sec7e_TwPair.ext (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ => sec7e_TwPair.ext (succ_nsmul _ _) (succ_nsmul _ _)
      sub_eq_add_neg := fun _ _ => sec7e_TwPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      zsmul_zero' := fun _ => sec7e_TwPair.ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun _ _ =>
        sec7e_TwPair.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ =>
        sec7e_TwPair.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel := fun _ => sec7e_TwPair.ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => sec7e_TwPair.ext (add_comm _ _) (add_comm _ _) }
  let : Module B (sec7e_TwPair (M ⊗[B] N)) :=
    { smul := fun b p => ⟨T.γ i b • p.fst + T.δ i b • p.snd, b • p.snd⟩
      one_smul := fun p => sec7e_TwPair.ext
        (by
          change T.γ i 1 • p.fst + T.δ i 1 • p.snd = p.fst
          rw [map_one (T.γ i), one_smul, sec7e_δ_one, zero_smul, add_zero])
        (one_smul B p.snd)
      mul_smul := fun a b p => sec7e_TwPair.ext
        (by
          change T.γ i (a * b) • p.fst + T.δ i (a * b) • p.snd =
            T.γ i a • (T.γ i b • p.fst + T.δ i b • p.snd) + T.δ i a • (b • p.snd)
          simp only [map_mul, T.mul, smul_add, add_smul, mul_smul]
          abel)
        (mul_smul a b p.snd)
      smul_zero := fun a => sec7e_TwPair.ext
        (by
          change T.γ i a • (0 : M ⊗[B] N) + T.δ i a • (0 : M ⊗[B] N) = 0
          simp only [smul_zero, add_zero])
        (by
          change a • (0 : M ⊗[B] N) = 0
          exact smul_zero a)
      smul_add := fun a p q => sec7e_TwPair.ext
        (by
          change T.γ i a • (p.fst + q.fst) + T.δ i a • (p.snd + q.snd) =
            (T.γ i a • p.fst + T.δ i a • p.snd) + (T.γ i a • q.fst + T.δ i a • q.snd)
          simp only [smul_add]
          abel)
        (smul_add a p.snd q.snd)
      add_smul := fun a b p => sec7e_TwPair.ext
        (by
          change T.γ i (a + b) • p.fst + T.δ i (a + b) • p.snd =
            (T.γ i a • p.fst + T.δ i a • p.snd) + (T.γ i b • p.fst + T.δ i b • p.snd)
          simp only [map_add, add_smul]
          abel)
        (add_smul a b p.snd)
      zero_smul := fun p => sec7e_TwPair.ext
        (by
          change T.γ i 0 • p.fst + T.δ i 0 • p.snd = 0
          simp only [map_zero, zero_smul, add_zero])
        (zero_smul B p.snd) }
  let Φ : M →ₗ[B] N →ₗ[B] sec7e_TwPair (M ⊗[B] N) :=
    { toFun := fun m =>
        { toFun := fun n =>
            ⟨CM.D i m ⊗ₜ[B] n + m ⊗ₜ[B] CN.D i n + T.c i • (CM.D i m ⊗ₜ[B] CN.D i n), m ⊗ₜ[B] n⟩
          map_add' := fun n₁ n₂ => sec7e_TwPair.ext
            (by
              change CM.D i m ⊗ₜ[B] (n₁ + n₂) + m ⊗ₜ[B] CN.D i (n₁ + n₂) +
                  T.c i • (CM.D i m ⊗ₜ[B] CN.D i (n₁ + n₂)) =
                (CM.D i m ⊗ₜ[B] n₁ + m ⊗ₜ[B] CN.D i n₁ + T.c i • (CM.D i m ⊗ₜ[B] CN.D i n₁)) +
                (CM.D i m ⊗ₜ[B] n₂ + m ⊗ₜ[B] CN.D i n₂ + T.c i • (CM.D i m ⊗ₜ[B] CN.D i n₂))
              simp only [map_add, TensorProduct.tmul_add, smul_add]
              abel)
            (TensorProduct.tmul_add m n₁ n₂)
          map_smul' := fun b n => sec7e_TwPair.ext
            (by
              change CM.D i m ⊗ₜ[B] (b • n) + m ⊗ₜ[B] CN.D i (b • n) +
                  T.c i • (CM.D i m ⊗ₜ[B] CN.D i (b • n)) =
                T.γ i b • (CM.D i m ⊗ₜ[B] n + m ⊗ₜ[B] CN.D i n +
                  T.c i • (CM.D i m ⊗ₜ[B] CN.D i n)) + T.δ i b • (m ⊗ₜ[B] n)
              simp only [CN.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_add,
                smul_smul]
              rw [mul_comm (T.c i) (T.γ i b)]
              have hγ : T.γ i b • (CM.D i m ⊗ₜ[B] n) =
                  b • (CM.D i m ⊗ₜ[B] n) + (T.c i * T.δ i b) • (CM.D i m ⊗ₜ[B] n) := by
                rw [T.diff i b, add_smul]
              rw [hγ]
              abel)
            (TensorProduct.tmul_smul b m n) }
      map_add' := fun m₁ m₂ => by
        ext n : 1
        refine sec7e_TwPair.ext ?_ (TensorProduct.add_tmul m₁ m₂ n)
        change CM.D i (m₁ + m₂) ⊗ₜ[B] n + (m₁ + m₂) ⊗ₜ[B] CN.D i n +
            T.c i • (CM.D i (m₁ + m₂) ⊗ₜ[B] CN.D i n) =
          (CM.D i m₁ ⊗ₜ[B] n + m₁ ⊗ₜ[B] CN.D i n + T.c i • (CM.D i m₁ ⊗ₜ[B] CN.D i n)) +
          (CM.D i m₂ ⊗ₜ[B] n + m₂ ⊗ₜ[B] CN.D i n + T.c i • (CM.D i m₂ ⊗ₜ[B] CN.D i n))
        simp only [map_add, TensorProduct.add_tmul, smul_add]
        abel
      map_smul' := fun b m => by
        ext n : 1
        refine sec7e_TwPair.ext ?_ (TensorProduct.smul_tmul' b m n).symm
        change CM.D i (b • m) ⊗ₜ[B] n + (b • m) ⊗ₜ[B] CN.D i n +
            T.c i • (CM.D i (b • m) ⊗ₜ[B] CN.D i n) =
          T.γ i b • (CM.D i m ⊗ₜ[B] n + m ⊗ₜ[B] CN.D i n +
            T.c i • (CM.D i m ⊗ₜ[B] CN.D i n)) + T.δ i b • (m ⊗ₜ[B] n)
        simp only [CM.leibniz, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_add,
          smul_smul]
        rw [mul_comm (T.c i) (T.γ i b)]
        have hγ : T.γ i b • (m ⊗ₜ[B] CN.D i n) =
            b • (m ⊗ₜ[B] CN.D i n) + (T.c i * T.δ i b) • (m ⊗ₜ[B] CN.D i n) := by
          rw [T.diff i b, add_smul]
        rw [hγ]
        abel }
  let L : M ⊗[B] N →ₗ[B] sec7e_TwPair (M ⊗[B] N) := TensorProduct.lift Φ
  let U : M ⊗[B] N →+ M ⊗[B] N :=
    { toFun := fun x => (L x).fst
      map_zero' := by simp only [map_zero]; rfl
      map_add' := fun x y => by simp only [map_add]; rfl }
  refine ⟨U, fun m n => ?_, fun U' hU' => ?_⟩
  · change (TensorProduct.lift Φ (m ⊗ₜ[B] n)).fst = _
    rw [TensorProduct.lift.tmul]
    rfl
  · refine AddMonoidHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      rw [hU']
      change _ = (TensorProduct.lift Φ (m ⊗ₜ[B] n)).fst
      rw [TensorProduct.lift.tmul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. The tensor operator `Dᵢ` on `M ⊗_B N`. -/
def twTensorD (T : TwistData B d) {M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (CM : TwConn T M) (CN : TwConn T N) (i : Fin d) :
    M ⊗[B] N →+ M ⊗[B] N :=
  (exists_twTensorD T CM CN i).exists.choose

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. Characterizing lemma of the tensor operator. -/
theorem twTensorD_tmul (T : TwistData B d) {M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (CM : TwConn T M) (CN : TwConn T N) (i : Fin d) (m : M) (n : N) :
    twTensorD T CM CN i (m ⊗ₜ n) =
      CM.D i m ⊗ₜ n + m ⊗ₜ CN.D i n + T.c i • (CM.D i m ⊗ₜ CN.D i n) :=
  (exists_twTensorD T CM CN i).exists.choose_spec m n

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. The tensor operators satisfy the twisted Leibniz
rule. -/
theorem twTensorD_leibniz (T : TwistData B d) {M N : Type} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (CM : TwConn T M) (CN : TwConn T N) (i : Fin d) (b : B)
    (x : M ⊗[B] N) :
    twTensorD T CM CN i (b • x) = T.γ i b • twTensorD T CM CN i x + T.δ i b • x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    rw [TensorProduct.smul_tmul', twTensorD_tmul, twTensorD_tmul]
    simp only [CM.leibniz, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', smul_add, smul_smul]
    rw [mul_comm (T.c i) (T.γ i b)]
    have hγ : T.γ i b • (m ⊗ₜ[B] CN.D i n) =
        b • (m ⊗ₜ[B] CN.D i n) + (T.c i * T.δ i b) • (m ⊗ₜ[B] CN.D i n) := by
      rw [T.diff i b, add_smul]
    rw [hγ]
    abel
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel

/-- Paper: Complete Definition A.7.4.1, p. 582. An object: a finite projective `B`-module with a flat
`q`-connection. -/
structure TwObj (T : TwistData B d) where
  /-- The underlying module. -/
  M : ModuleCat.{0} B
  /-- It is finite. -/
  finite : Module.Finite B M
  /-- It is projective. -/
  projective : Module.Projective B M
  /-- The flat `q`-connection. -/
  conn : TwConn T M

section Sec7eTwTensorCommHelpers

private theorem sec7e_δ_c_eq_zero {B : Type} [CommRing B] {d : ℕ} (T : TwistData B d)
    {i j : Fin d} (hij : i ≠ j) : T.δ i (T.c j) = 0 := by
  have h := T.diff i (T.c j)
  rw [T.γ_c i j hij] at h
  have hmul : T.c i * T.δ i (T.c j) = T.c i * 0 := by
    rw [mul_zero]
    exact add_left_cancel (h.symm.trans (add_zero (T.c j)).symm)
  exact T.regular i hmul

end Sec7eTwTensorCommHelpers

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. On finite projective modules the tensor operators in
distinct directions commute (the dilations `Gᵢ ⊗ Gᵢ` commute and `hTᵢ hTⱼ` is a nonzerodivisor on a
projective module). -/
theorem twTensorD_comm {T : TwistData B d} (X Y : TwObj T) (i j : Fin d) (x : X.M ⊗[B] Y.M) :
    twTensorD T X.conn Y.conn i (twTensorD T X.conn Y.conn j x) =
      twTensorD T X.conn Y.conn j (twTensorD T X.conn Y.conn i x) := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hδij : T.δ i (T.c j) = 0 := sec7e_δ_c_eq_zero T hij
    have hδji : T.δ j (T.c i) = 0 := sec7e_δ_c_eq_zero T (Ne.symm hij)
    have hγij : T.γ i (T.c j) = T.c j := T.γ_c i j hij
    have hγji : T.γ j (T.c i) = T.c i := T.γ_c j i (Ne.symm hij)
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [twTensorD_tmul, map_add, twTensorD_leibniz, hγij, hγji, hδij, hδji,
        zero_smul, add_zero, smul_add, smul_smul, X.conn.comm j i m, Y.conn.comm j i n,
        mul_comm (T.c i) (T.c j)]
      abel
    | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- Paper: Complete Definition A.7.4.1, p. 582. Morphisms: `B`-linear maps commuting with the operators. -/
@[ext] structure TwObj.Hom {T : TwistData B d} (X Y : TwObj T) where
  /-- The underlying `B`-linear map. -/
  f : X.M →ₗ[B] Y.M
  /-- It commutes with every `Dᵢ`. -/
  horizontal : ∀ i v, f (X.conn.D i v) = Y.conn.D i (f v)

instance instCategoryTwObjSec7e {T : TwistData B d} : Category (TwObj T) where
  Hom := TwObj.Hom
  id X := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp u w := ⟨w.f ∘ₗ u.f, fun i v ↦ by
    rw [LinearMap.comp_apply, u.horizontal, w.horizontal, LinearMap.comp_apply]⟩

/-- Paper: Complete Proposition A.7.4.3, p. 582. The tensor product of finite projective modules is finite
projective. -/
theorem twObj_tensor_finite_projective {T : TwistData B d} (X Y : TwObj T) :
    Module.Finite B (X.M ⊗[B] Y.M) ∧ Module.Projective B (X.M ⊗[B] Y.M) := by
  have : Module.Finite B X.M := X.finite
  have : Module.Finite B Y.M := Y.finite
  have : Module.Projective B X.M := X.projective
  have : Module.Projective B Y.M := Y.projective
  exact ⟨Module.Finite.tensorProduct B X.M Y.M, Module.Projective.tensorProduct⟩

/-- Paper: Complete Proposition A.7.4.3, p. 582 ("symmetric monoidal"). The tensor product of objects. -/
@[expose] def TwObj.tensor {T : TwistData B d} (X Y : TwObj T) : TwObj T where
  M := ModuleCat.of B (X.M ⊗[B] Y.M)
  finite := (twObj_tensor_finite_projective X Y).1
  projective := (twObj_tensor_finite_projective X Y).2
  conn := ⟨twTensorD T X.conn Y.conn, twTensorD_comm X Y, twTensorD_leibniz T X.conn Y.conn⟩

/-- Paper: Complete Proposition A.7.4.3, p. 582 ("the unit module"). The unit object `B` with `Dᵢ = ∇_{q,i}`. -/
@[expose] def TwObj.unit (T : TwistData B d) : TwObj T where
  M := ModuleCat.of B B
  finite := Module.Finite.self B
  projective := @Module.Projective.of_free _ _ _ _ _ (Module.Free.self B)
  conn := TwConn.unit T

/-- Paper: Complete Lemma A.7.4.2, p. 582, display (A.7.4.3). The dilation `Gᵢ = 1 + hTᵢDᵢ` of an object. -/
@[expose] def TwObj.dilation {T : TwistData B d} (X : TwObj T) (i : Fin d) : X.M →+ X.M :=
  AddMonoidHom.id X.M + (DistribSMul.toAddMonoidHom X.M (T.c i)).comp (X.conn.D i)

/-- Paper: Complete proofs of Proposition A.7.4.3 and Lemma A.7.4.4, pp. 582, 583. The same finite projective module with
a connection for another datum on the same ring. -/
@[expose] def TwObj.withConn {T : TwistData B d} (X : TwObj T) {T' : TwistData B d}
    (C : TwConn T' X.M) : TwObj T' where
  M := X.M
  finite := X.finite
  projective := X.projective
  conn := C

/-- Paper: Complete proofs of Proposition A.7.4.3 and Lemma A.7.4.4, pp. 582, 583 ("On morphisms use the same `B`-linear
map"). The functor replacing the connection of every object by a new one for another datum, for which
every horizontal map stays horizontal: the identity on modules and linear maps. -/
@[expose] def TwObj.relabel {T T' : TwistData B d} (C : ∀ X : TwObj T, TwConn T' X.M)
    (hC : ∀ {X Y : TwObj T} (u : X ⟶ Y) j v, u.f ((C X).D j v) = (C Y).D j (u.f v)) :
    TwObj T ⥤ TwObj T' where
  obj X := X.withConn (C X)
  map u := ⟨u.f, hC u⟩
  map_id _ := TwObj.Hom.ext rfl
  map_comp _ _ := TwObj.Hom.ext rfl

/-! ### The integral datum -/

variable {R : Type} [CommRing R]

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.1). The identities of the integral datum on
`B = R⟦h⟧` in étale coordinates `F`: the lifted dilations `γᵢ` (`F.lift.shift`), the Jackson
derivatives (`F.lift.partialOp`) and `cᵢ = hTᵢ` (ADII §6.2: `partial_difference`, `partial_commute`,
`shift_t`, `ht_regular`). -/
theorem intDatum_laws (F : ZFrame d R) :
    (∀ i b, F.lift.shift i b = b + algebraMap S Ah(R) h * F.lift.t i * F.lift.partialOp i b) ∧
    (∀ i a b, F.lift.partialOp i (a * b) =
      F.lift.shift i a * F.lift.partialOp i b + F.lift.partialOp i a * b) ∧
    (∀ i j b, F.lift.partialOp i (F.lift.partialOp j b) = F.lift.partialOp j (F.lift.partialOp i b)) ∧
    (∀ i j, i ≠ j → F.lift.shift i (algebraMap S Ah(R) h * F.lift.t j) =
      algebraMap S Ah(R) h * F.lift.t j) ∧
    ∀ i, IsSMulRegular Ah(R) (algebraMap S Ah(R) h * F.lift.t i) := by
  refine ⟨fun i b => ?_, fun i a b => ?_, fun i j b => F.lift.partial_commute i j b,
    fun i j hij => ?_, fun i => F.lift.ht_regular i⟩
  · exact eq_add_of_sub_eq' (F.lift.partial_difference i b).symm
  · apply F.lift.ht_regular i
    have h1 := F.lift.partial_difference i (a * b)
    have h2 := F.lift.partial_difference i a
    have h3 := F.lift.partial_difference i b
    have hm : F.lift.shift i (a * b) = F.lift.shift i a * F.lift.shift i b := map_mul _ a b
    linear_combination h1 - F.lift.shift i a * h3 - h2 * b + hm
  · rw [map_mul, (F.lift.shift i).commutes, F.lift.shift_t i j, ite_eq_right (Ne.symm hij)]

/-- Paper: Complete Definition A.7.4.1, p. 582. The integral datum on `B = R⟦h⟧` for étale coordinates `F`. -/
@[expose] def intDatum (F : ZFrame d R) : TwistData Ah(R) d where
  γ i := (F.lift.shift i).toRingHom
  δ i := (F.lift.partialOp i).toAddMonoidHom
  c i := algebraMap S Ah(R) h * F.lift.t i
  diff := (intDatum_laws F).1
  mul := (intDatum_laws F).2.1
  comm := (intDatum_laws F).2.2.1
  γ_c := (intDatum_laws F).2.2.2.1
  regular := (intDatum_laws F).2.2.2.2

/-! ### Definition 7.4.1, display (7.4.2): the rational base -/

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.2). `R_ℚ = R ⊗_ℤ ℚ`. -/
@[expose] def RQ (R : Type) [CommRing R] : Type := R ⊗[ℤ] ℚ

instance instCommRingRQSec7e (R : Type) [CommRing R] : CommRing (RQ R) :=
  inferInstanceAs (CommRing (R ⊗[ℤ] ℚ))

instance instAlgebraRQSec7e (R : Type) [CommRing R] : Algebra R (RQ R) :=
  inferInstanceAs (Algebra R (R ⊗[ℤ] ℚ))

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.2). Characterizing lemma of `RQ`: `R → R_ℚ` is
`r ↦ r ⊗ 1`. -/
theorem rq_algebraMap (R : Type) [CommRing R] (r : R) :
    algebraMap R (RQ R) r = ((r ⊗ₜ[ℤ] (1 : ℚ) : R ⊗[ℤ] ℚ) : RQ R) :=
  rfl



local notation "BQ(" R ")" => hat(S ⊗[ℤ] RQ R)

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.2). The map `B = R⟦h⟧ → B_ℚ = R_ℚ⟦h⟧`. -/
@[expose] def ratMap (R : Type) [CommRing R] : Ah(R) →ₐ[S] BQ(R) :=
  Masullo.ADII.Scholze.baseMap R (RQ R)

/-- Paper: Complete Definition A.7.4.1, p. 582. The image of the coordinate `Tᵢ` in `B_ℚ`. -/
@[expose] def ratT (F : ZFrame d R) (i : Fin d) : BQ(R) := ratMap R (F.lift.t i)

section Sec7eRatHelpers

private theorem sec7e_hIdeal_map {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] (f : A →ₐ[S] T) :
    (hIdeal(A)).map f.toRingHom = hIdeal(T) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : T => Ideal.span {x}) (f.commutes h)

private theorem sec7e_hCompletion_complete {A : Type*} [CommRing A] [Algebra S A] :
    IsAdicComplete (hIdeal(hat(A))) (hat(A)) := by
  let i := IsScalarTower.toAlgHom S A (hat(A))
  rw [← sec7e_hIdeal_map i]
  change IsAdicComplete ((hIdeal(A)).map (algebraMap A (hat(A)))) (hat(A))
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem sec7e_hCompletion_hom_ext {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] [IsHausdorff (hIdeal(T)) T]
    {f g : hat(A) →ₐ[S] T} (hfg : ∀ x : A, f (algebraMap A _ x) = g (algebraMap A _ x)) :
    f = g := by
  apply AdicCompletion.algHom_ext_of_isHausdorff (hIdeal(A)) (Submodule.fg_span_singleton _)
    (hIdeal(T)) f g hfg
  intro x hx
  let p := f.comp (IsScalarTower.toAlgHom S A (hat(A)))
  rw [← sec7e_hIdeal_map p]
  exact Ideal.mem_map_of_mem p.toRingHom hx

private def sec7e_rqEquiv (R : Type) [CommRing R] : RQ R ≃ₐ[ℤ] R ⊗[ℤ] ℚ :=
  AlgEquiv.refl

private def sec7e_ratToBQ (R : Type) [CommRing R] : ℚ →ₐ[ℤ] BQ(R) :=
  ((IsScalarTower.toAlgHom S (S ⊗[ℤ] RQ R) BQ(R)).restrictScalars ℤ).comp
    ((Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := RQ R)).comp
      ((sec7e_rqEquiv R).symm.toAlgHom.comp
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := ℚ))))

private theorem sec7e_natCast_mul_cancel_BQ {R : Type} [CommRing R]
    {n : ℕ} (hn : n ≠ 0) {x y : BQ(R)} (hxy : (n : BQ(R)) * x = (n : BQ(R)) * y) : x = y := by
  have hq : (n : ℚ) * (n : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)
  have h1 : sec7e_ratToBQ R (n : ℚ)⁻¹ * ((n : BQ(R)) * x) =
      sec7e_ratToBQ R (n : ℚ)⁻¹ * ((n : BQ(R)) * y) := congrArg _ hxy
  have hinv : sec7e_ratToBQ R (n : ℚ)⁻¹ * (n : BQ(R)) = 1 := by
    rw [← map_natCast (sec7e_ratToBQ R) n, ← map_mul, mul_comm, hq, map_one]
  rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at h1

private theorem sec7e_ratMap_of_tmul (R : Type) [CommRing R] (s : S) (r : R) :
    ratMap R (algebraMap (S ⊗[ℤ] R) Ah(R) (s ⊗ₜ[ℤ] r)) =
      algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] algebraMap R (RQ R) r) := by
  change AdicCompletion.mapₐ _ _ (AdicCompletion.of _ _ (s ⊗ₜ[ℤ] r)) =
    AdicCompletion.of _ _ (s ⊗ₜ[ℤ] algebraMap R (RQ R) r)
  rw [AdicCompletion.mapₐ_of]
  rfl

private theorem sec7e_ratAlgHom_ext {R : Type} [CommRing R] {σ τ : BQ(R) →ₐ[S] BQ(R)}
    (h : ∀ a : Ah(R), σ (ratMap R a) = τ (ratMap R a)) : σ = τ := by
  have : IsAdicComplete (hIdeal(BQ(R))) BQ(R) := sec7e_hCompletion_complete
  have : IsHausdorff (hIdeal(BQ(R))) BQ(R) := IsAdicComplete.toIsHausdorff
  refine sec7e_hCompletion_hom_ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    have hy : y = (sec7e_rqEquiv R).symm (sec7e_rqEquiv R y) :=
      ((sec7e_rqEquiv R).symm_apply_apply y).symm
    rw [hy]
    generalize sec7e_rqEquiv R y = z
    induction z using TensorProduct.inductionOn with
    | tmul r q =>
      apply sec7e_natCast_mul_cancel_BQ q.den_ne_zero
      have hqd : (q.den : ℚ) * q = (q.num : ℚ) := by
        calc (q.den : ℚ) * q
            = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := congrArg _ q.num_div_den.symm
          _ = (q.num : ℚ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)
      have hq : q.den • (r ⊗ₜ[ℤ] q) = (q.num • r) ⊗ₜ[ℤ] (1 : ℚ) := by
        rw [← TensorProduct.tmul_smul, nsmul_eq_mul, hqd, ← mul_one (q.num : ℚ),
          ← zsmul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hmul (φ : BQ(R) →ₐ[S] BQ(R)) :
          (q.den : BQ(R)) *
              φ (algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))) =
            φ (ratMap R (algebraMap (S ⊗[ℤ] R) Ah(R) (s ⊗ₜ[ℤ] (q.num • r)))) := by
        rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← TensorProduct.tmul_smul,
          ← map_nsmul, hq, sec7e_ratMap_of_tmul, rq_algebraMap]
        rfl
      rw [hmul σ, hmul τ]
      exact h _
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.tmul_add, hz₁, hz₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

end Sec7eRatHelpers

/-- Paper: Complete Definition A.7.4.1, p. 582, displays (A.7.4.1)–(A.7.4.2) ("For passage to rational completed
coefficients"). The scaling `γᵢ` extends uniquely to an `S`-algebra endomorphism of `B_ℚ`. -/
theorem exists_ratShift (F : ZFrame d R) (i : Fin d) :
    ∃! σ : BQ(R) →ₐ[S] BQ(R), ∀ a, σ (ratMap R a) = ratMap R (F.lift.shift i a) := by
  let φR : R →ₐ[ℤ] BQ(R) :=
    (((ratMap R).comp (F.lift.shift i)).restrictScalars ℤ).comp
      (((IsScalarTower.toAlgHom S (S ⊗[ℤ] R) Ah(R)).restrictScalars ℤ).comp
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := R)))
  let φRQ : RQ R →ₐ[ℤ] BQ(R) :=
    (Algebra.TensorProduct.lift φR (sec7e_ratToBQ R) fun _ _ => Commute.all _ _).comp
      (sec7e_rqEquiv R).toAlgHom
  let φZ : S ⊗[ℤ] RQ R →ₐ[ℤ] BQ(R) :=
    Algebra.TensorProduct.lift ((Algebra.ofId S BQ(R)).restrictScalars ℤ) φRQ
      fun _ _ => Commute.all _ _
  let φ : S ⊗[ℤ] RQ R →ₐ[S] BQ(R) :=
    { toRingHom := φZ.toRingHom
      commutes' := fun s => by
        change φZ (s ⊗ₜ[ℤ] 1) = algebraMap S BQ(R) s
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  have : IsAdicComplete (hIdeal(BQ(R))) BQ(R) := sec7e_hCompletion_complete
  have : IsHausdorff (hIdeal(BQ(R))) BQ(R) := IsAdicComplete.toIsHausdorff
  obtain ⟨σ, hσ⟩ := AdicCompletion.exists_algHom_of_isAdicComplete (hIdeal(S ⊗[ℤ] RQ R))
    (hIdeal(BQ(R))) φ (sec7e_hIdeal_map φ).le
  have hσ_rat : ∀ a : Ah(R), σ (ratMap R a) = ratMap R (F.lift.shift i a) := by
    have heq : σ.comp (ratMap R) = (ratMap R).comp (F.lift.shift i) := by
      refine sec7e_hCompletion_hom_ext fun x => ?_
      induction x using TensorProduct.inductionOn with
      | tmul s r =>
        change σ (ratMap R (algebraMap (S ⊗[ℤ] R) Ah(R) (s ⊗ₜ[ℤ] r))) =
          ratMap R (F.lift.shift i (algebraMap (S ⊗[ℤ] R) Ah(R) (s ⊗ₜ[ℤ] r)))
        rw [sec7e_ratMap_of_tmul]
        have h1 : σ (algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] algebraMap R (RQ R) r)) =
            φ (s ⊗ₜ[ℤ] algebraMap R (RQ R) r) := hσ _
        rw [h1]
        have h2 : φ (s ⊗ₜ[ℤ] algebraMap R (RQ R) r) =
            algebraMap S BQ(R) s * ratMap R (F.lift.shift i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r))) := by
          change φZ (s ⊗ₜ[ℤ] algebraMap R (RQ R) r) = _
          rw [Algebra.TensorProduct.lift_tmul]
          have hrq : φRQ (algebraMap R (RQ R) r) = φR r := by
            rw [rq_algebraMap]
            change Algebra.TensorProduct.lift φR (sec7e_ratToBQ R)
              (fun _ _ => Commute.all _ _) (r ⊗ₜ[ℤ] (1 : ℚ)) = φR r
            rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          rw [hrq]
          rfl
        rw [h2]
        have hsr : (s ⊗ₜ[ℤ] r : S ⊗[ℤ] R) = algebraMap S (S ⊗[ℤ] R) s * ((1 : S) ⊗ₜ[ℤ] r) := by
          change s ⊗ₜ[ℤ] r = (s ⊗ₜ[ℤ] (1 : R)) * ((1 : S) ⊗ₜ[ℤ] r)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsr, map_mul, ← IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R),
          map_mul, (F.lift.shift i).commutes, map_mul, (ratMap R).commutes]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, hx₁, hx₂]
    exact AlgHom.congr_fun heq
  exact ⟨σ, hσ_rat, fun τ hτ => sec7e_ratAlgHom_ext fun a => (hτ a).trans (hσ_rat a).symm⟩

/-- Paper: Complete Definition A.7.4.1, p. 582. The scaling `γᵢ` on `B_ℚ`. -/
def ratShift (F : ZFrame d R) (i : Fin d) : BQ(R) →ₐ[S] BQ(R) := (exists_ratShift F i).exists.choose

/-- Paper: Complete Definition A.7.4.1, p. 582. Characterizing lemma: `ratShift` extends `γᵢ`. -/
theorem ratShift_spec (F : ZFrame d R) (i : Fin d) (a : Ah(R)) :
    ratShift F i (ratMap R a) = ratMap R (F.lift.shift i a) :=
  (exists_ratShift F i).exists.choose_spec a

section Sec7eRatJacksonHelpers

private theorem sec7e_rat_noetherian (F : ZFrame d R) :
    IsNoetherianRing (S ⊗[ℤ] RQ R) := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : IsScalarTower ℤ (MvPolynomial (Fin d) ℤ) R :=
    IsScalarTower.of_algebraMap_eq fun n => by
      change algebraMap ℤ R n = F.x (algebraMap ℤ _ n)
      exact (F.x.commutes n).symm
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  have hftP : Algebra.FiniteType ℤ (MvPolynomial (Fin d) ℤ) := inferInstance
  have hftPR : Algebra.FiniteType (MvPolynomial (Fin d) ℤ) R := inferInstance
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.trans hftP hftPR
  have : Algebra.FiniteType ℚ (ℚ ⊗[ℤ] R) := Algebra.FiniteType.baseChange ℚ
  have : IsNoetherianRing (ℚ ⊗[ℤ] R) := Algebra.FiniteType.isNoetherianRing ℚ (ℚ ⊗[ℤ] R)
  have eRQ : ℚ ⊗[ℤ] R ≃+* RQ R :=
    ((Algebra.TensorProduct.comm ℤ ℚ R).trans (sec7e_rqEquiv R).symm).toRingEquiv
  have : IsNoetherianRing (RQ R) := isNoetherianRing_of_ringEquiv (ℚ ⊗[ℤ] R) eRQ
  have : Algebra.FiniteType (RQ R) (RQ R ⊗[ℤ] S) := Algebra.FiniteType.baseChange (RQ R)
  have : IsNoetherianRing (RQ R ⊗[ℤ] S) :=
    Algebra.FiniteType.isNoetherianRing (RQ R) (RQ R ⊗[ℤ] S)
  exact isNoetherianRing_of_ringEquiv (RQ R ⊗[ℤ] S)
    (Algebra.TensorProduct.comm ℤ (RQ R) S).toRingEquiv

private theorem sec7e_adic_mul_injective {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (a : A) (ha : Function.Injective (a * ·)) :
    Function.Injective (algebraMap A (AdicCompletion I A) a * ·) := by
  let f : A →ₗ[A] A := a • LinearMap.id
  have hmap := AdicCompletion.map_injective I (f := f) ha
  have he (x : AdicCompletion I A) : AdicCompletion.map I f x = a • x := by
    apply AdicCompletion.ext
    intro n
    rw [AdicCompletion.map_val_apply]
    change f.reduceModIdeal (I ^ n) (x.val n) = a • x.val n
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [← hy, LinearMap.reduceModIdeal_apply, ← Submodule.Quotient.mk_smul]
    rfl
  intro x y hxy
  apply hmap
  rw [he, he]
  exact hxy

private theorem sec7e_rat_ht_regular (F : ZFrame d R) (i : Fin d) :
    IsSMulRegular BQ(R) (algebraMap S BQ(R) h * ratT F i) := by
  have : IsNoetherianRing (S ⊗[ℤ] RQ R) := sec7e_rat_noetherian F
  let : Algebra (MvPolynomial (Fin d) S) (S ⊗[ℤ] R) := F.lift.g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) S) (S ⊗[ℤ] R) := F.lift.etale
  have hh_ne : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hhP : algebraMap S (MvPolynomial (Fin d) S) h ≠ 0 :=
    fun hz => hh_ne ((MvPolynomial.C_injective (Fin d) S) (hz.trans (map_zero _).symm))
  have hr : IsRegular (algebraMap S (MvPolynomial (Fin d) S) h * MvPolynomial.X i) :=
    IsRegular.of_ne_zero (mul_ne_zero hhP (MvPolynomial.X_ne_zero i))
  have hmul0 := Module.Flat.isSMulRegular_of_isRegular (M := S ⊗[ℤ] R) hr
  let a₀ : S ⊗[ℤ] R := algebraMap S (S ⊗[ℤ] R) h * F.lift.g (MvPolynomial.X i)
  have hinj0 : Function.Injective (a₀ * ·) := by
    change Function.Injective
      (F.lift.g (algebraMap S (MvPolynomial (Fin d) S) h * MvPolynomial.X i) * ·) at hmul0
    rwa [map_mul, F.lift.g.commutes] at hmul0
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let mul0 : S ⊗[ℤ] R →ₗ[ℤ] S ⊗[ℤ] R := LinearMap.mulLeft ℤ a₀
  have hmulQ : Function.Injective (mul0.rTensor ℚ) :=
    Module.Flat.rTensor_preserves_injective_linearMap mul0 hinj0
  let e : (S ⊗[ℤ] R) ⊗[ℤ] ℚ ≃ₗ[ℤ] S ⊗[ℤ] RQ R :=
    (TensorProduct.assoc ℤ S R ℚ).trans
      (LinearEquiv.lTensor S (sec7e_rqEquiv R).symm.toLinearEquiv)
  let a : S ⊗[ℤ] RQ R :=
    algebraMap S (S ⊗[ℤ] RQ R) h * ((1 : S) ⊗ₜ[ℤ] algebraMap R (RQ R) (F.x (MvPolynomial.X i)))
  have hcomm : ∀ x : (S ⊗[ℤ] R) ⊗[ℤ] ℚ, e (mul0.rTensor ℚ x) = a * e x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul sr q =>
      induction sr using TensorProduct.inductionOn with
      | tmul s r =>
        change e ((a₀ * (s ⊗ₜ[ℤ] r)) ⊗ₜ[ℤ] q) =
          a * (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))
        have ha0 : a₀ = h ⊗ₜ[ℤ] F.x (MvPolynomial.X i) := by
          change (h ⊗ₜ[ℤ] (1 : R)) * F.lift.g (MvPolynomial.X i) = _
          rw [ZFrame.lift_g_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have ha : a = h ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (F.x (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : ℚ)) := by
          change (h ⊗ₜ[ℤ] (1 : RQ R)) *
            ((1 : S) ⊗ₜ[ℤ] algebraMap R (RQ R) (F.x (MvPolynomial.X i))) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, rq_algebraMap]
          rfl
        rw [ha0, ha, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        change (h * s) ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm ((F.x (MvPolynomial.X i) * r) ⊗ₜ[ℤ] q) =
          (h * s) ⊗ₜ[ℤ] ((sec7e_rqEquiv R).symm (F.x (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : ℚ)) *
            (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add sr₁ sr₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, mul_add, h₁, h₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, map_add, mul_add, hx₁, hx₂]
  have hinj : Function.Injective (a * ·) := by
    intro x y hxy
    apply e.symm.injective
    apply hmulQ
    apply e.injective
    rw [hcomm, hcomm, e.apply_symm_apply, e.apply_symm_apply]
    exact hxy
  have ha_map : algebraMap (S ⊗[ℤ] RQ R) BQ(R) a = algebraMap S BQ(R) h * ratT F i := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply S (S ⊗[ℤ] RQ R) BQ(R)]
    congr 1
    rw [ratT, Masullo.ADII.EtaleFrame.t, ZFrame.lift_g_X, sec7e_ratMap_of_tmul]
  rw [← ha_map]
  exact sec7e_adic_mul_injective (hIdeal(S ⊗[ℤ] RQ R)) a hinj

private theorem sec7e_hCompletion_linear_ext {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] [IsHausdorff (hIdeal(T)) T]
    {f g : hat(A) →ₗ[S] T}
    (hfg : ∀ x : A, f (algebraMap A hat(A) x) = g (algebraMap A hat(A) x)) :
    f = g := by
  refine LinearMap.ext fun z =>
    sub_eq_zero.mp (IsHausdorff.haus ‹IsHausdorff (hIdeal(T)) T› _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨p, hp⟩ :=
    AdicCompletion.exists_sub_mem_map_pow (hIdeal(A)) (Submodule.fg_span_singleton _) n z
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hp
  obtain ⟨w, hw⟩ := hp
  have h1 : f z - g z = f (z - algebraMap A hat(A) p) - g (z - algebraMap A hat(A) p) := by
    rw [map_sub, map_sub, hfg p, sub_sub_sub_cancel_right]
  rw [h1, hw, ← map_pow (algebraMap S A), ← IsScalarTower.algebraMap_apply S A hat(A),
    ← Algebra.smul_def, map_smul, map_smul, ← smul_sub, Algebra.smul_def,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨f w - g w, by rw [map_pow]⟩

private theorem sec7e_hCompletion_liftLinear {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] [IsAdicComplete (hIdeal(T)) T]
    (ψ : A →ₗ[S] T) :
    ∃ δ : hat(A) →ₗ[S] T, ∀ x : A, δ (algebraMap A hat(A) x) = ψ x := by
  let I_S : Ideal S := Ideal.span {h}
  have hmapT : I_S.map (algebraMap S T) = hIdeal(T) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcompMap : IsAdicComplete (I_S.map (algebraMap S T)) T := by
    rw [hmapT]
    infer_instance
  have hcompS : IsAdicComplete I_S T :=
    (IsAdicComplete.map_algebraMap_iff (I := I_S) (M := T)).mp hcompMap
  have hker (n : ℕ) (a : A) (ha : a ∈ hIdeal(A) ^ n) :
      Submodule.mkQ (I_S ^ n • (⊤ : Submodule S T)) (ψ a) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [← map_pow (algebraMap S A), ← Algebra.smul_def, map_smul]
    have hmem : h ^ n ∈ I_S ^ n := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  let q (n : ℕ) : (A ⧸ hIdeal(A) ^ n) →ₗ[S] (T ⧸ (I_S ^ n • (⊤ : Submodule S T))) :=
    { toFun := QuotientAddGroup.lift (hIdeal(A) ^ n).toAddSubgroup
        ((Submodule.mkQ (I_S ^ n • (⊤ : Submodule S T))).comp ψ).toAddMonoidHom (hker n)
      map_add' := map_add _
      map_smul' := fun s w => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        have hsmul : s • Ideal.Quotient.mk (hIdeal(A) ^ n) a =
            Ideal.Quotient.mk (hIdeal(A) ^ n) (s • a) := by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_apply S A (A ⧸ hIdeal(A) ^ n),
            Ideal.Quotient.algebraMap_eq, ← map_mul]
        rw [hsmul]
        exact map_smul ((Submodule.mkQ _).comp ψ) s a }
  let fam (n : ℕ) : hat(A) →ₗ[S] (T ⧸ (I_S ^ n • (⊤ : Submodule S T))) :=
    (q n).comp ((AdicCompletion.evalₐ (hIdeal(A)) n).toLinearMap.restrictScalars S)
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      Submodule.factorPow I_S T hmn ∘ₗ fam n = fam m := by
    intro m n hmn
    refine LinearMap.ext fun z => ?_
    change Submodule.factorPow I_S T hmn (q n (AdicCompletion.evalₐ (hIdeal(A)) n z)) =
      q m (AdicCompletion.evalₐ (hIdeal(A)) m z)
    rw [← AdicCompletion.factorₐ_evalₐ (A := A) (hIdeal(A)) hmn z]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal(A)) n z)
    rw [← ha]
    rfl
  refine ⟨IsAdicComplete.lift I_S fam hcompat, fun x => ?_⟩
  have hhaus : IsHausdorff I_S T := hcompS.toIsHausdorff
  refine sub_eq_zero.mp (IsHausdorff.haus hhaus _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, ← Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_sub, sub_eq_zero, IsAdicComplete.mk_lift]
  change q n (AdicCompletion.evalₐ (hIdeal(A)) n (AdicCompletion.of (hIdeal(A)) A x)) =
    Submodule.Quotient.mk (ψ x)
  rw [AdicCompletion.evalₐ_of]
  rfl

private theorem sec7e_ratShift_ratToBQ (F : ZFrame d R) (i : Fin d) (q : ℚ) :
    ratShift F i (sec7e_ratToBQ R q) = sec7e_ratToBQ R q := by
  apply sec7e_natCast_mul_cancel_BQ q.den_ne_zero
  have hqd : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc (q.den : ℚ) * q
        = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := congrArg _ q.num_div_den.symm
      _ = (q.num : ℚ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)
  have h1 : (q.den : BQ(R)) * sec7e_ratToBQ R q = (q.num : BQ(R)) := by
    rw [← map_natCast (sec7e_ratToBQ R) q.den, ← map_mul, hqd, map_intCast]
  rw [h1, ← map_natCast (ratShift F i) q.den, ← map_mul, h1, map_intCast]

end Sec7eRatJacksonHelpers

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.1). The Jackson derivative
`∇_{q,i} = (γᵢ − 1)/(hTᵢ)` on `B_ℚ` (`Tᵢ` is a nonzerodivisor on `R_ℚ` by flatness). -/
theorem exists_ratJackson (F : ZFrame d R) (i : Fin d) :
    ∃! δ : BQ(R) →ₗ[S] BQ(R), ∀ b, algebraMap S BQ(R) h * ratT F i * δ b = ratShift F i b - b := by
  let ψRQ_bil : R →ₗ[ℤ] ℚ →ₗ[ℤ] BQ(R) :=
    { toFun := fun r =>
        { toFun := fun q =>
            sec7e_ratToBQ R q *
              ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)))
          map_add' := fun q₁ q₂ => by rw [map_add, add_mul]
          map_smul' := fun n q => by
            change sec7e_ratToBQ R (n • q) * _ = n • (sec7e_ratToBQ R q * _)
            rw [map_zsmul, smul_mul_assoc] }
      map_add' := fun r₁ r₂ => by
        ext q : 1
        change sec7e_ratToBQ R q *
            ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] (r₁ + r₂)))) =
          sec7e_ratToBQ R q *
            ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r₁))) +
          sec7e_ratToBQ R q *
            ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r₂)))
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, mul_add]
      map_smul' := fun n r => by
        ext q : 1
        change sec7e_ratToBQ R q *
            ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] (n • r)))) =
          n • (sec7e_ratToBQ R q *
            ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r))))
        rw [TensorProduct.tmul_smul, map_zsmul, map_zsmul, map_zsmul, mul_smul_comm] }
  let ψRQ : RQ R →ₗ[ℤ] BQ(R) :=
    (TensorProduct.lift ψRQ_bil).comp (sec7e_rqEquiv R).toLinearMap
  let ψZ_bil : S →ₗ[ℤ] RQ R →ₗ[ℤ] BQ(R) :=
    { toFun := fun s =>
        { toFun := fun y => algebraMap S BQ(R) s * ψRQ y
          map_add' := fun y₁ y₂ => by rw [map_add, mul_add]
          map_smul' := fun n y => by
            change algebraMap S BQ(R) s * ψRQ (n • y) = n • (algebraMap S BQ(R) s * ψRQ y)
            rw [map_zsmul, mul_smul_comm] }
      map_add' := fun s₁ s₂ => by
        ext y : 1
        change algebraMap S BQ(R) (s₁ + s₂) * ψRQ y =
          algebraMap S BQ(R) s₁ * ψRQ y + algebraMap S BQ(R) s₂ * ψRQ y
        rw [map_add, add_mul]
      map_smul' := fun n s => by
        ext y : 1
        change algebraMap S BQ(R) (n • s) * ψRQ y = n • (algebraMap S BQ(R) s * ψRQ y)
        rw [map_zsmul, smul_mul_assoc] }
  let ψZ : S ⊗[ℤ] RQ R →ₗ[ℤ] BQ(R) := TensorProduct.lift ψZ_bil
  let ψ : S ⊗[ℤ] RQ R →ₗ[S] BQ(R) :=
    { toFun := ψZ
      map_add' := map_add ψZ
      map_smul' := fun s x => by
        induction x using TensorProduct.inductionOn with
        | tmul s' y =>
          have hs : s • (s' ⊗ₜ[ℤ] y : S ⊗[ℤ] RQ R) = (s * s') ⊗ₜ[ℤ] y := by
            rw [TensorProduct.smul_tmul', smul_eq_mul]
          rw [hs, RingHom.id_apply, Algebra.smul_def]
          change TensorProduct.lift ψZ_bil ((s * s') ⊗ₜ[ℤ] y) =
            algebraMap S BQ(R) s * TensorProduct.lift ψZ_bil (s' ⊗ₜ[ℤ] y)
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change algebraMap S BQ(R) (s * s') * ψRQ y =
            algebraMap S BQ(R) s * (algebraMap S BQ(R) s' * ψRQ y)
          rw [map_mul, mul_assoc]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂] }
  have : IsAdicComplete (hIdeal(BQ(R))) BQ(R) := sec7e_hCompletion_complete
  have : IsHausdorff (hIdeal(BQ(R))) BQ(R) := IsAdicComplete.toIsHausdorff
  obtain ⟨δ, hδ_of⟩ := sec7e_hCompletion_liftLinear ψ
  have hδ : ∀ b : BQ(R), algebraMap S BQ(R) h * ratT F i * δ b = ratShift F i b - b := by
    let lhs : BQ(R) →ₗ[S] BQ(R) :=
      (LinearMap.mulLeft S (algebraMap S BQ(R) h * ratT F i)).comp δ
    let rhs : BQ(R) →ₗ[S] BQ(R) := (ratShift F i).toLinearMap - LinearMap.id
    have heq : lhs = rhs := by
      refine sec7e_hCompletion_linear_ext fun x => ?_
      induction x using TensorProduct.inductionOn with
      | tmul s y =>
        have hy : y = (sec7e_rqEquiv R).symm (sec7e_rqEquiv R y) :=
          ((sec7e_rqEquiv R).symm_apply_apply y).symm
        rw [hy]
        generalize sec7e_rqEquiv R y = z
        induction z using TensorProduct.inductionOn with
        | tmul r q =>
          change algebraMap S BQ(R) h * ratT F i *
              δ (algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))) =
            ratShift F i (algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))) -
              algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))
          rw [hδ_of]
          have hψ : ψ (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q)) =
              algebraMap S BQ(R) s * (sec7e_ratToBQ R q *
                ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)))) := by
            change TensorProduct.lift ψZ_bil (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q)) = _
            rw [TensorProduct.lift.tmul]
            change algebraMap S BQ(R) s *
              TensorProduct.lift ψRQ_bil (sec7e_rqEquiv R ((sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q))) = _
            rw [(sec7e_rqEquiv R).apply_symm_apply, TensorProduct.lift.tmul]
            rfl
          have hsplit : algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q)) =
              algebraMap S BQ(R) s * (sec7e_ratToBQ R q *
                ratMap R (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r))) := by
            rw [sec7e_ratMap_of_tmul, IsScalarTower.algebraMap_apply S (S ⊗[ℤ] RQ R) BQ(R)]
            change algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q)) =
              algebraMap (S ⊗[ℤ] RQ R) BQ(R) (s ⊗ₜ[ℤ] (1 : RQ R)) *
                (algebraMap (S ⊗[ℤ] RQ R) BQ(R) ((1 : S) ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm ((1 : R) ⊗ₜ[ℤ] q)) *
                  algebraMap (S ⊗[ℤ] RQ R) BQ(R) ((1 : S) ⊗ₜ[ℤ] algebraMap R (RQ R) r))
            rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul, rq_algebraMap]
            congr 1
            change s ⊗ₜ[ℤ] (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] q) =
              s ⊗ₜ[ℤ] ((sec7e_rqEquiv R).symm ((1 : R) ⊗ₜ[ℤ] q) *
                (sec7e_rqEquiv R).symm (r ⊗ₜ[ℤ] (1 : ℚ)))
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          have hdiff : algebraMap S BQ(R) h * ratT F i *
              ratMap R (F.lift.partialOp i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r))) =
              ratMap R (F.lift.shift i (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r))) -
                ratMap R (algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] r)) := by
            rw [ratT, ← (ratMap R).commutes h, ← map_mul, ← map_mul, F.lift.partial_difference,
              map_sub]
          rw [hψ, hsplit, map_mul, map_mul, (ratShift F i).commutes, sec7e_ratShift_ratToBQ,
            ratShift_spec]
          linear_combination (algebraMap S BQ(R) s * sec7e_ratToBQ R q) * hdiff
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, TensorProduct.tmul_add, hz₁, hz₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, hx₁, hx₂]
    exact LinearMap.congr_fun heq
  refine ⟨δ, hδ, fun δ' hδ' => LinearMap.ext fun b => ?_⟩
  exact sec7e_rat_ht_regular F i ((hδ' b).trans (hδ b).symm)

/-- Paper: Complete Definition A.7.4.1, p. 582. The Jackson derivative on `B_ℚ`. -/
def ratJackson (F : ZFrame d R) (i : Fin d) : BQ(R) →ₗ[S] BQ(R) :=
  (exists_ratJackson F i).exists.choose

/-- Paper: Complete Definition A.7.4.1, p. 582. Characterizing lemma: `hTᵢ ∇_{q,i}(b) = γᵢ(b) − b` on `B_ℚ`. -/
theorem ratJackson_spec (F : ZFrame d R) (i : Fin d) (b : BQ(R)) :
    algebraMap S BQ(R) h * ratT F i * ratJackson F i b = ratShift F i b - b :=
  (exists_ratJackson F i).exists.choose_spec b

/-- Paper: Complete Definition A.7.4.1, p. 582. The identities of the rational datum, as for `intDatum_laws`. -/
theorem ratDatum_laws (F : ZFrame d R) :
    (∀ i b, ratShift F i b = b + algebraMap S BQ(R) h * ratT F i * ratJackson F i b) ∧
    (∀ i a b, ratJackson F i (a * b) = ratShift F i a * ratJackson F i b + ratJackson F i a * b) ∧
    (∀ i j b, ratJackson F i (ratJackson F j b) = ratJackson F j (ratJackson F i b)) ∧
    (∀ i j, i ≠ j → ratShift F i (algebraMap S BQ(R) h * ratT F j) =
      algebraMap S BQ(R) h * ratT F j) ∧
    ∀ i, IsSMulRegular BQ(R) (algebraMap S BQ(R) h * ratT F i) := by
  have hshift_c : ∀ i j, i ≠ j →
      ratShift F i (algebraMap S BQ(R) h * ratT F j) = algebraMap S BQ(R) h * ratT F j := by
    intro i j hij
    rw [map_mul, (ratShift F i).commutes, ratT, ratShift_spec, F.lift.shift_t i j,
      ite_eq_right (Ne.symm hij)]
  have hshift_comm : ∀ i j b, ratShift F i (ratShift F j b) = ratShift F j (ratShift F i b) := by
    intro i j b
    have heq : (ratShift F i).comp (ratShift F j) = (ratShift F j).comp (ratShift F i) :=
      sec7e_ratAlgHom_ext fun a => by
        change ratShift F i (ratShift F j (ratMap R a)) = ratShift F j (ratShift F i (ratMap R a))
        rw [ratShift_spec, ratShift_spec, ratShift_spec, ratShift_spec, F.lift.shift_commute i j a]
    exact AlgHom.congr_fun heq b
  refine ⟨fun i b => eq_add_of_sub_eq' (ratJackson_spec F i b).symm,
    fun i a b => ?_, fun i j b => ?_, hshift_c, sec7e_rat_ht_regular F⟩
  · apply sec7e_rat_ht_regular F i
    have h1 := ratJackson_spec F i (a * b)
    have h2 := ratJackson_spec F i a
    have h3 := ratJackson_spec F i b
    have hm : ratShift F i (a * b) = ratShift F i a * ratShift F i b := map_mul _ a b
    linear_combination h1 - ratShift F i a * h3 - h2 * b + hm
  · by_cases hij : i = j
    · subst hij; rfl
    · apply (sec7e_rat_ht_regular F i).mul (sec7e_rat_ht_regular F j)
      have hci : algebraMap S BQ(R) h * ratT F i * ratJackson F i (ratJackson F j b) =
          ratShift F i (ratJackson F j b) - ratJackson F j b := ratJackson_spec F i _
      have hcj : algebraMap S BQ(R) h * ratT F j * ratJackson F j (ratJackson F i b) =
          ratShift F j (ratJackson F i b) - ratJackson F i b := ratJackson_spec F j _
      have hbi := ratJackson_spec F i b
      have hbj := ratJackson_spec F j b
      have hsj : ratShift F i (algebraMap S BQ(R) h * ratT F j * ratJackson F j b) =
          (algebraMap S BQ(R) h * ratT F j) * ratShift F i (ratJackson F j b) := by
        rw [map_mul, hshift_c i j hij]
      have hsi : ratShift F j (algebraMap S BQ(R) h * ratT F i * ratJackson F i b) =
          (algebraMap S BQ(R) h * ratT F i) * ratShift F j (ratJackson F i b) := by
        rw [map_mul, hshift_c j i (Ne.symm hij)]
      have h1 : (algebraMap S BQ(R) h * ratT F j) * ratShift F i (ratJackson F j b) =
          ratShift F i (ratShift F j b) - ratShift F i b := by
        rw [← hsj, hbj, map_sub]
      have h2 : (algebraMap S BQ(R) h * ratT F i) * ratShift F j (ratJackson F i b) =
          ratShift F j (ratShift F i b) - ratShift F j b := by
        rw [← hsi, hbi, map_sub]
      have hcomm := hshift_comm i j b
      linear_combination (algebraMap S BQ(R) h * ratT F j) * hci -
        (algebraMap S BQ(R) h * ratT F i) * hcj + h1 - h2 - hbj + hbi + hcomm

/-- Paper: Complete Definition A.7.4.1, p. 582, display (A.7.4.2). The rational datum on `B_ℚ = R_ℚ⟦h⟧`; its
objects `TwObj (ratDatum F)` are the finite projective `B_ℚ`-modules with flat `q`-connection. -/
@[expose] def ratDatum (F : ZFrame d R) : TwistData BQ(R) d where
  γ i := (ratShift F i).toRingHom
  δ i := (ratJackson F i).toAddMonoidHom
  c i := algebraMap S BQ(R) h * ratT F i
  diff := (ratDatum_laws F).1
  mul := (ratDatum_laws F).2.1
  comm := (ratDatum_laws F).2.2.1
  γ_c := (ratDatum_laws F).2.2.2.1
  regular := (ratDatum_laws F).2.2.2.2

end Masullo.ADI.Scholze
