module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Basic

/-! Generic diamond-free extension of scalars `f^* M = S ⊗_{R, f} M` along an explicit ring
homomorphism `f : R →+* S`, used in Complete Part IV, Chapter 2 (`Masullo.PartIV.Chapter2.Shtukas`)
to keep both Frobenius legs `i_w` and `φ_w ∘ i_w` (eq. (IV.2.1.1.3), `sht:legs`, p. 411) distinct
without typeclass diamonds.

All definitions carry complete, sorry-free characterizing lemmas for downstream modules. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open scoped TensorProduct

section PullbackModule

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The target ring `S` of a ring homomorphism `f : R →+* S`, viewed as an `R`-algebra via `f`.
Using a separate `def` avoids typeclass diamonds when multiple ring homomorphisms map into the
same target ring (such as `i_w` and `φ_w ∘ i_w` in (IV.2.1.1.3)). -/
@[expose] def ScalarTarget (_f : R →+* S) : Type _ := S

instance instCommRingScalarTarget (f : R →+* S) : CommRing (ScalarTarget f) :=
  inferInstanceAs (CommRing S)

instance instAlgebraScalarTarget (f : R →+* S) : Algebra R (ScalarTarget f) :=
  f.toAlgebra

/-- The canonical ring isomorphism identifying `ScalarTarget f` with `S`. -/
@[expose] def ScalarTarget.ringEquiv (f : R →+* S) : ScalarTarget f ≃+* S :=
  RingEquiv.refl S

/-- Extension of scalars `f^* M = S ⊗_{R, f} M` along an explicit ring homomorphism `f : R →+* S`.
Only the target `S`-module structure is registered as a global instance, preventing diamonds when
`R = S` or when comparing two distinct ring homomorphisms `R →+* S`. -/
@[expose] def PullbackModule (f : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] : Type _ :=
  ScalarTarget f ⊗[R] M

instance instAddCommGroupPullbackModule (f : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] :
    AddCommGroup (PullbackModule f M) :=
  inferInstanceAs (AddCommGroup (ScalarTarget f ⊗[R] M))

instance instModulePullbackModule (f : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] :
    Module S (PullbackModule f M) :=
  inferInstanceAs (Module (ScalarTarget f) (ScalarTarget f ⊗[R] M))

/-- Pure tensor `s ⊗_{R, f} m` in `PullbackModule f M`. -/
@[expose] def PullbackModule.tmul (f : R →+* S) {M : Type*} [AddCommGroup M] [Module R M]
    (s : S) (m : M) : PullbackModule f M :=
  (ScalarTarget.ringEquiv f).symm s ⊗ₜ[R] m

theorem PullbackModule.inductionOn {f : R →+* S} {M : Type*} [AddCommGroup M] [Module R M]
    {motive : PullbackModule f M → Prop} (z : PullbackModule f M)
    (tmul : ∀ (s : S) (m : M), motive (PullbackModule.tmul f s m))
    (add : ∀ x y : PullbackModule f M, motive x → motive y → motive (x + y)) :
    motive z :=
  TensorProduct.inductionOn (motive := motive) z tmul add

@[simp]
theorem PullbackModule.smul_tmul (f : R →+* S) {M : Type*} [AddCommGroup M] [Module R M]
    (s₁ s₂ : S) (m : M) :
    s₁ • PullbackModule.tmul f s₂ m = PullbackModule.tmul f (s₁ * s₂) m :=
  rfl

theorem PullbackModule.tmul_add (f : R →+* S) {M : Type*} [AddCommGroup M] [Module R M]
    (s : S) (m₁ m₂ : M) :
    PullbackModule.tmul f s (m₁ + m₂) =
      PullbackModule.tmul f s m₁ + PullbackModule.tmul f s m₂ :=
  TensorProduct.tmul_add ((ScalarTarget.ringEquiv f).symm s) m₁ m₂

theorem PullbackModule.tmul_smul (f : R →+* S) {M : Type*} [AddCommGroup M] [Module R M]
    (s : S) (r : R) (m : M) :
    PullbackModule.tmul f s (r • m) = PullbackModule.tmul f (s * f r) m := by
  change (ScalarTarget.ringEquiv f).symm s ⊗ₜ[R] (r • m) =
    (ScalarTarget.ringEquiv f).symm (s * f r) ⊗ₜ[R] m
  rw [← TensorProduct.smul_tmul]
  congr 1
  change f r * s = s * f r
  exact mul_comm (f r) s

/-- Canonical `f`-semilinear map `M →ₛₗ[f] PullbackModule f M`, sending `m` to `1 ⊗ m`. -/
def PullbackModule.toBase (f : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] :
    M →ₛₗ[f] PullbackModule f M where
  toFun m := PullbackModule.tmul f 1 m
  map_add' m₁ m₂ := PullbackModule.tmul_add f 1 m₁ m₂
  map_smul' r m := by
    rw [PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]

@[simp]
theorem PullbackModule.toBase_apply (f : R →+* S) {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) :
    PullbackModule.toBase f M m = PullbackModule.tmul f 1 m := by
  rfl

/-- Universal property of `PullbackModule`: a `(g.comp f)`-semilinear map `M → N` lifts to a
`g`-semilinear map `PullbackModule f M → N`. -/
def PullbackModule.liftSemi (f : R →+* S) (g : S →+* T) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module T N] (φ : M →ₛₗ[g.comp f] N) :
    PullbackModule f M →ₛₗ[g] N :=
  letI : Module R N := Module.compHom N (g.comp f)
  let base : ScalarTarget f ⊗[R] M →ₗ[R] N :=
    TensorProduct.lift
      { toFun := fun (s : ScalarTarget f) =>
          { toFun := fun m => g (ScalarTarget.ringEquiv f s) • φ m
            map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
            map_smul' := fun r m => by
              change g (ScalarTarget.ringEquiv f s) • φ (r • m) =
                g (f r) • (g (ScalarTarget.ringEquiv f s) • φ m)
              rw [φ.map_smulₛₗ, RingHom.comp_apply, smul_comm] }
        map_add' := fun s₁ s₂ => by
          ext m
          change g (ScalarTarget.ringEquiv f (s₁ + s₂)) • φ m =
            g (ScalarTarget.ringEquiv f s₁) • φ m + g (ScalarTarget.ringEquiv f s₂) • φ m
          rw [map_add, map_add, add_smul]
        map_smul' := fun r s => by
          ext m
          change g (ScalarTarget.ringEquiv f (r • s)) • φ m =
            g (f r) • (g (ScalarTarget.ringEquiv f s) • φ m)
          have hsm : ScalarTarget.ringEquiv f (r • s) = f r * ScalarTarget.ringEquiv f s := rfl
          rw [hsm, map_mul, mul_smul] }
  { toFun := base
    map_add' := base.map_add
    map_smul' := fun s x => by
      induction x using PullbackModule.inductionOn with
      | tmul s' m =>
        change g (s * s') • φ m = g s • (g s' • φ m)
        rw [map_mul, mul_smul]
      | add x y hx hy =>
        have h1 : base (s • (x + y)) = base (s • x) + base (s • y) := by
          rw [smul_add]; exact base.map_add _ _
        have h2 : base (x + y) = base x + base y := base.map_add x y
        change base (s • (x + y)) = g s • base (x + y)
        rw [h1, h2, hx, hy, smul_add] }

@[simp]
theorem PullbackModule.liftSemi_tmul (f : R →+* S) (g : S →+* T) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module T N] (φ : M →ₛₗ[g.comp f] N) (s : S) (m : M) :
    PullbackModule.liftSemi f g φ (PullbackModule.tmul f s m) = g s • φ m := by
  rfl

@[ext]
theorem PullbackModule.semilinear_ext {f : R →+* S} {g : S →+* T} {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module T N] {φ ψ : PullbackModule f M →ₛₗ[g] N}
    (h : ∀ m, φ (PullbackModule.tmul f 1 m) = ψ (PullbackModule.tmul f 1 m)) : φ = ψ := by
  ext x
  induction x using PullbackModule.inductionOn with
  | tmul s m =>
    have hs : PullbackModule.tmul f s m = s • PullbackModule.tmul f 1 m := by
      rw [PullbackModule.smul_tmul, mul_one]
    rw [hs, φ.map_smulₛₗ, ψ.map_smulₛₗ, h m]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Functoriality of `PullbackModule f` on `R`-linear maps. -/
def PullbackModule.map (f : R →+* S) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    PullbackModule f M →ₗ[S] PullbackModule f N :=
  LinearMap.baseChange (ScalarTarget f) φ

@[simp]
theorem PullbackModule.map_tmul (f : R →+* S) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (s : S) (m : M) :
    PullbackModule.map f φ (PullbackModule.tmul f s m) = PullbackModule.tmul f s (φ m) :=
  LinearMap.baseChange_tmul φ ((ScalarTarget.ringEquiv f).symm s) m

theorem PullbackModule.map_id (f : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] :
    PullbackModule.map f (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply PullbackModule.semilinear_ext
  intro m
  rw [PullbackModule.map_tmul, LinearMap.id_apply, LinearMap.id_apply]

theorem PullbackModule.map_comp (f : R →+* S) {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) :
    PullbackModule.map f (ψ.comp φ) =
      (PullbackModule.map f ψ).comp (PullbackModule.map f φ) := by
  apply PullbackModule.semilinear_ext
  intro m
  simp only [LinearMap.comp_apply, PullbackModule.map_tmul]

/-- Functoriality of `PullbackModule f` on `R`-linear equivalences. -/
def PullbackModule.mapEquiv (f : R →+* S) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    PullbackModule f M ≃ₗ[S] PullbackModule f N :=
  LinearEquiv.baseChange R (ScalarTarget f) M N e

@[simp]
theorem PullbackModule.mapEquiv_toLinearMap (f : R →+* S) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (PullbackModule.mapEquiv f e).toLinearMap = PullbackModule.map f e.toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro m
  exact LinearMap.baseChange_tmul e.toLinearMap ((ScalarTarget.ringEquiv f).symm 1) m

@[simp]
theorem PullbackModule.mapEquiv_tmul (f : R →+* S) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (s : S) (m : M) :
    PullbackModule.mapEquiv f e (PullbackModule.tmul f s m) = PullbackModule.tmul f s (e m) :=
  LinearMap.baseChange_tmul e.toLinearMap ((ScalarTarget.ringEquiv f).symm s) m

@[simp]
theorem PullbackModule.mapEquiv_symm_tmul (f : R →+* S) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (s : S) (n : N) :
    (PullbackModule.mapEquiv f e).symm (PullbackModule.tmul f s n) =
      PullbackModule.tmul f s (e.symm n) :=
  LinearMap.baseChange_tmul e.symm.toLinearMap ((ScalarTarget.ringEquiv f).symm s) n

/-- Transport of `PullbackModule` along an equality of ring homomorphisms `f₁ = f₂`. -/
def PullbackModule.congr {f₁ f₂ : R →+* S} (h : f₁ = f₂) (M : Type*) [AddCommGroup M]
    [Module R M] : PullbackModule f₁ M ≃ₗ[S] PullbackModule f₂ M :=
  h ▸ LinearEquiv.refl S (PullbackModule f₁ M)

@[simp]
theorem PullbackModule.congr_tmul {f₁ f₂ : R →+* S} (h : f₁ = f₂) {M : Type*} [AddCommGroup M]
    [Module R M] (s : S) (m : M) :
    PullbackModule.congr h M (PullbackModule.tmul f₁ s m) = PullbackModule.tmul f₂ s m := by
  subst h
  rfl

@[simp]
theorem PullbackModule.congr_symm {f₁ f₂ : R →+* S} (h : f₁ = f₂) (M : Type*) [AddCommGroup M]
    [Module R M] :
    (PullbackModule.congr h M).symm = PullbackModule.congr h.symm M := by
  subst h
  rfl

/-- Canonical transitivity isomorphism `g^* (f^* M) ≃ₗ[T] (g ∘ f)^* M`. -/
def PullbackModule.compEquiv (f : R →+* S) (g : S →+* T) (M : Type*) [AddCommGroup M]
    [Module R M] : PullbackModule g (PullbackModule f M) ≃ₗ[T] PullbackModule (g.comp f) M :=
  haveI : RingHomCompTriple f g ((RingHom.id T).comp (g.comp f)) := ⟨rfl⟩
  let toFun := PullbackModule.liftSemi g (RingHom.id T)
    (PullbackModule.liftSemi f g (PullbackModule.toBase (g.comp f) M))
  let invFun := PullbackModule.liftSemi (g.comp f) (RingHom.id T)
    ((PullbackModule.toBase g (PullbackModule f M)).comp (PullbackModule.toBase f M))
  LinearEquiv.ofLinearMap toFun invFun
    (by
      apply PullbackModule.semilinear_ext
      intro m
      change toFun (invFun (PullbackModule.tmul (g.comp f) 1 m)) =
        PullbackModule.tmul (g.comp f) 1 m
      simp only [invFun, toFun, PullbackModule.liftSemi_tmul, one_smul,
        LinearMap.comp_apply, PullbackModule.toBase_apply, map_one])
    (by
      apply PullbackModule.semilinear_ext
      intro x
      induction x using PullbackModule.inductionOn with
      | tmul s m =>
        have hs : PullbackModule.tmul f s m = s • PullbackModule.tmul f 1 m := by
          rw [PullbackModule.smul_tmul, mul_one]
        rw [hs, PullbackModule.tmul_smul, one_mul, ← mul_one (g s), ← PullbackModule.smul_tmul,
          map_smul, LinearMap.id_apply]
        congr 1
        change invFun (toFun (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 m))) =
          PullbackModule.tmul g 1 (PullbackModule.tmul f 1 m)
        simp only [toFun, invFun, PullbackModule.liftSemi_tmul, one_smul,
          LinearMap.comp_apply, PullbackModule.toBase_apply, map_one]
      | add x y hx hy =>
        rw [PullbackModule.tmul_add, map_add, LinearMap.id_apply, hx, hy,
          LinearMap.id_apply, LinearMap.id_apply])

@[simp]
theorem PullbackModule.compEquiv_tmul (f : R →+* S) (g : S →+* T) {M : Type*} [AddCommGroup M]
    [Module R M] (t : T) (s : S) (m : M) :
    PullbackModule.compEquiv f g M (PullbackModule.tmul g t (PullbackModule.tmul f s m)) =
      PullbackModule.tmul (g.comp f) (t * g s) m := by
  change PullbackModule.liftSemi g (RingHom.id T)
    (PullbackModule.liftSemi f g (PullbackModule.toBase (g.comp f) M))
    (PullbackModule.tmul g t (PullbackModule.tmul f s m)) =
    PullbackModule.tmul (g.comp f) (t * g s) m
  rw [PullbackModule.liftSemi_tmul, RingHom.id_apply, PullbackModule.liftSemi_tmul,
    PullbackModule.toBase_apply, PullbackModule.smul_tmul, PullbackModule.smul_tmul, mul_one]

@[simp]
theorem PullbackModule.compEquiv_symm_tmul (f : R →+* S) (g : S →+* T) {M : Type*}
    [AddCommGroup M] [Module R M] (t : T) (m : M) :
    (PullbackModule.compEquiv f g M).symm (PullbackModule.tmul (g.comp f) t m) =
      PullbackModule.tmul g t (PullbackModule.tmul f 1 m) := by
  have : RingHomCompTriple f g ((RingHom.id T).comp (g.comp f)) := ⟨rfl⟩
  change PullbackModule.liftSemi (g.comp f) (RingHom.id T)
    ((PullbackModule.toBase g (PullbackModule f M)).comp (PullbackModule.toBase f M))
    (PullbackModule.tmul (g.comp f) t m) =
    PullbackModule.tmul g t (PullbackModule.tmul f 1 m)
  rw [PullbackModule.liftSemi_tmul, RingHom.id_apply, LinearMap.comp_apply,
    PullbackModule.toBase_apply, PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one]

/-- Canonical identification `f^* R ≃ₗ[S] S` for the rank-1 free module. -/
def PullbackModule.selfEquiv (f : R →+* S) : PullbackModule f R ≃ₗ[S] S :=
  TensorProduct.AlgebraTensorModule.rid R (ScalarTarget f) (ScalarTarget f)

@[simp]
theorem PullbackModule.selfEquiv_tmul (f : R →+* S) (s : S) (r : R) :
    PullbackModule.selfEquiv f (PullbackModule.tmul f s r) = s * f r := by
  change TensorProduct.AlgebraTensorModule.rid R (ScalarTarget f) (ScalarTarget f)
    ((ScalarTarget.ringEquiv f).symm s ⊗ₜ[R] r) = s * f r
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  change f r * s = s * f r
  exact mul_comm (f r) s

@[simp]
theorem PullbackModule.selfEquiv_symm_apply (f : R →+* S) (s : S) :
    (PullbackModule.selfEquiv f).symm s = PullbackModule.tmul f s 1 := by
  rfl

/-- Canonical identification `f^* (Fin r → R) ≃ₗ[S] (Fin r → S)` for the rank-`r` free module. -/
def PullbackModule.piEquiv (f : R →+* S) (r : ℕ) :
    PullbackModule f (Fin r → R) ≃ₗ[S] (Fin r → S) :=
  TensorProduct.piScalarRight R (ScalarTarget f) (ScalarTarget f) (Fin r)

@[simp]
theorem PullbackModule.piEquiv_tmul (f : R →+* S) (r : ℕ) (s : S) (v : Fin r → R) :
    PullbackModule.piEquiv f r (PullbackModule.tmul f s v) = fun i => s * f (v i) := by
  ext i
  change TensorProduct.piScalarRight R (ScalarTarget f) (ScalarTarget f) (Fin r)
    ((ScalarTarget.ringEquiv f).symm s ⊗ₜ[R] v) i = s * f (v i)
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  change f (v i) * s = s * f (v i)
  exact mul_comm (f (v i)) s

@[simp]
theorem PullbackModule.piEquiv_symm_single (f : R →+* S) (r : ℕ) (i : Fin r) (s : S) :
    (PullbackModule.piEquiv f r).symm (Pi.single i s) =
      PullbackModule.tmul f s (Pi.single i 1) :=
  TensorProduct.piScalarRight_symm_single R (ScalarTarget f) (ScalarTarget f) (Fin r)
    ((ScalarTarget.ringEquiv f).symm s) i

end PullbackModule

end Masullo.PartIV.Shtukas
