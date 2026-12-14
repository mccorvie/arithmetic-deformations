module

public import Masullo.GeneralBases.Sec6_SlotLine

/-! Infinitesimal test objects for a truncated line. The square-zero calculation
of GB §3 gives a uniform loss of one step, independently of the test module. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

private theorem extension_dpow_succ {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (k : ℕ) (y : TrivSqZeroExt B L) (hy : y ∈ Crystalline.firstOrderExtensionIdeal B L) :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow (k + 1) y =
      (B.dividedPowers.dpow (k + 1) y.fst, B.dividedPowers.dpow k y.fst • y.snd) := by
  cases k with
  | zero =>
    have hy' : y.fst ∈ B.ideal := hy
    rw [(Crystalline.firstOrderExtension_dividedPowers B L).choose.dpow_one hy,
      B.dividedPowers.dpow_one hy', B.dividedPowers.dpow_zero hy', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨hfst, hsnd⟩ :=
      (Crystalline.firstOrderExtension_dividedPowers B L).choose_spec.1 (k + 2) y (by omega) hy
    exact TrivSqZeroExt.ext hfst hsnd

private theorem extension_compatible {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (f : A →+* B) (hf : Crystalline.DividedPowerRing.IsCompatible A B f) :
    Crystalline.DividedPowerRing.IsCompatible A
      (.of (TrivSqZeroExt B L) _ (Crystalline.firstOrderExtension_dividedPowers B L).choose)
      ((TrivSqZeroExt.inlHom B L).comp f) := by
  obtain ⟨ε, hA, hB⟩ := hf
  let C := DividedPowerRing.of B _ ε
  let R := TrivSqZeroExt B L
  let i := TrivSqZeroExt.inlHom B L
  let p := (TrivSqZeroExt.fstHom B B L).toRingHom
  let J := Crystalline.firstOrderExtensionIdeal B L
  let J' := Crystalline.firstOrderExtensionIdeal C L
  have hsum : J + A.ideal.map (i.comp f) = J' := by
    rw [Ideal.add_eq_sup, ← Ideal.map_map]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact Ideal.comap_mono (show B.ideal ≤ B.ideal + A.ideal.map f by
        rw [Ideal.add_eq_sup]; exact le_sup_left)
    · exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦
        show p (i x) ∈ C.ideal from (show A.ideal.map f ≤ C.ideal by
          rw [show C.ideal = B.ideal + A.ideal.map f from rfl, Ideal.add_eq_sup]
          exact le_sup_right) hx)
    · intro y hy
      have hy' : y.fst ∈ B.ideal ⊔ A.ideal.map f := by
        rw [← Ideal.add_eq_sup]; exact hy
      obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp hy'
      let a : TrivSqZeroExt B L := (x, y.snd)
      have hyx : a ∈ J := hx
      have hdecomp : a + i z = y := TrivSqZeroExt.ext he (add_zero y.snd)
      exact hdecomp ▸ Submodule.add_mem_sup hyx (Ideal.mem_map_of_mem i hz)
  let δ := (Crystalline.firstOrderExtension_dividedPowers C L).choose
  let γ := (Crystalline.firstOrderExtension_dividedPowers B L).choose
  have hbase : A.dividedPowers.IsDPMorphism δ (i.comp f) :=
    (Crystalline.firstOrderExtension_dividedPowers C L).choose_spec.2.comp _ hA
  have hJ : J ≤ J' := by rw [← hsum, Ideal.add_eq_sup]; exact le_sup_left
  have hpres : γ.IsDPMorphism δ (RingHom.id R) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_id]; exact hJ, fun n hn y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hy' : y.fst ∈ B.ideal := hy
    show δ.dpow (k + 1) y = γ.dpow (k + 1) y
    refine (extension_dpow_succ (B := C) k y (hJ hy)).trans
      (Eq.trans ?_ (extension_dpow_succ (B := B) k y hy).symm)
    exact TrivSqZeroExt.ext (hB.dpow_comp (n := k + 1) _ hy')
      (congrArg (· • y.snd) (hB.dpow_comp (n := k) _ hy'))
  show ∃ η : DividedPowers (J + A.ideal.map (i.comp f)), _ ∧ _
  exact hsum.symm ▸ (show ∃ η : DividedPowers J',
    A.dividedPowers.IsDPMorphism η (i.comp f) ∧ γ.IsDPMorphism η (RingHom.id R) from
    ⟨δ, hbase, hpres⟩)

private theorem extensionProjection_pd {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L] :
    (Crystalline.firstOrderExtension_dividedPowers B L).choose.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B L).toRingHom := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow_succ (B := B) k y hy)).symm

section

/-- The module component of a product of divided powers of total weight
`k + 1` lies in the action of filtration step `k` on the square-zero summand. -/
private def moduleFiltration {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (F : ℕ → Ideal B) : ℕ → Submodule B M
  | 0 => ⊥
  | k + 1 => F k • ⊤

private theorem moduleFiltration_smul {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {F : ℕ → Ideal B} (hF : ∀ j k, F j * F k ≤ F (j + k))
    {j k : ℕ} {b : B} {z : M} (hb : b ∈ F j) (hz : z ∈ moduleFiltration F k) :
    b • z ∈ moduleFiltration F (j + k) := by
  cases k with
  | zero =>
    have hz0 : z = 0 := by
      simpa only [Submodule.mem_bot] using (show z ∈ (⊥ : Submodule B M) from hz)
    rw [hz0, smul_zero]
    exact Submodule.zero_mem _
  | succ k =>
    show b • z ∈ F (j + k) • (⊤ : Submodule B M)
    apply Submodule.smul_mono_left (hF j k)
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hb hz

variable (X : Cris S) (L : Type u) [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private theorem tangentWord (l : List (ℕ × (TrivSqZeroExt X.B L)))
    (hl : ∀ p ∈ l, p.2 ∈ firstOrderExtensionIdeal X.B L) :
    let F := X.B.dividedPowers.pdFiltration
    let w := (l.map Prod.fst).sum
    let y := (l.map fun p ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2).prod
    y.fst ∈ F w ∧ y.snd ∈ moduleFiltration F w := by
  let F := X.B.dividedPowers.pdFiltration
  have ht : (1 : X.B) ∈ F 0 := by unfold F; rw [X.B.dividedPowers.pdFiltration_zero]; exact Submodule.mem_top
  have hpow (n : ℕ) (y : (TrivSqZeroExt X.B L)) (hy : y ∈ firstOrderExtensionIdeal X.B L) :
      ((firstOrderExtension_dividedPowers X.B L).choose.dpow n y).fst ∈ F n ∧
        ((firstOrderExtension_dividedPowers X.B L).choose.dpow n y).snd ∈ moduleFiltration F n := by
    cases n with
    | zero =>
      rw [(firstOrderExtension_dividedPowers X.B L).choose.dpow_zero hy]
      exact ⟨ht, Submodule.zero_mem _⟩
    | succ k =>
      rw [extension_dpow_succ k y hy]
      exact ⟨X.B.dividedPowers.dpow_mem_pdFiltration (show y.fst ∈ X.B.ideal from hy),
        Submodule.smul_mem_smul
          (X.B.dividedPowers.dpow_mem_pdFiltration (show y.fst ∈ X.B.ideal from hy)) Submodule.mem_top⟩
  induction l with
  | nil => exact ⟨ht, Submodule.zero_mem _⟩
  | cons p l ih =>
    obtain ⟨hp₁, hp₂⟩ := hpow p.1 p.2 (hl p List.mem_cons_self)
    obtain ⟨ht₁, ht₂⟩ := ih fun _ hx ↦ hl _ (List.mem_cons_of_mem _ hx)
    let w := (l.map Prod.fst).sum
    let z := (l.map fun p ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2).prod
    refine ⟨X.B.dividedPowers.pdFiltration_mul_le p.1 w (Ideal.mul_mem_mul hp₁ ht₁), ?_⟩
    show ((firstOrderExtension_dividedPowers X.B L).choose.dpow p.1 p.2 * z).snd ∈ moduleFiltration F (p.1+w)
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    have hF := X.B.dividedPowers.pdFiltration_mul_le
    exact (moduleFiltration F (p.1 + w)).add_mem
      (moduleFiltration_smul hF hp₁ ht₂)
      (Nat.add_comm w p.1 ▸ moduleFiltration_smul hF ht₁ hp₂)

/-- A square-zero extension increases the required order by at most one. -/
private theorem tangentNext (m n : ℕ+)
    (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    ((m : ℕ) : TrivSqZeroExt X.B L) •
      (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration ((n : ℕ) + 1) = ⊥ := by
  let c : X.B := (m : ℕ)
  let F := X.B.dividedPowers.pdFiltration
  have hkill (b : X.B) (h : b ∈ F n) : c * b = 0 :=
    Ideal.mem_bot.mp (hb ▸ Submodule.smul_mem_pointwise_smul b c (F n) h)
  have hkill' (z : L) (h : z ∈ F n • (⊤ : Submodule X.B L)) : c • z = 0 := by
    refine Submodule.smul_induction_on h (fun b hb v _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← mul_smul, hkill b hb, zero_smul]
    · rw [smul_add, hu, hv, add_zero]
  let f := DistribSMul.toLinearMap (TrivSqZeroExt X.B L) (TrivSqZeroExt X.B L) ((m : ℕ) : (TrivSqZeroExt X.B L))
  have hle : (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration ((n : ℕ) + 1) ≤
      (LinearMap.ker f : Ideal (TrivSqZeroExt X.B L)) := by
    apply (firstOrderExtension_dividedPowers X.B L).choose.pdFiltration_le_iff.mpr
    intro l hl hw
    let p := (l.map fun q ↦ (firstOrderExtension_dividedPowers X.B L).choose.dpow q.1 q.2).prod
    have ⟨hfst, hsnd⟩ := tangentWord X L l hl
    have h₁ : p.fst ∈ F n :=
      X.B.dividedPowers.pdFiltration_antitone (by omega) hfst
    have h₂ : p.snd ∈ F n • (⊤ : Submodule X.B L) := by
      let w := (l.map Prod.fst).sum
      have h : p.snd ∈ moduleFiltration F w := hsnd
      cases hw' : w with
      | zero => exact (by omega : False).elim
      | succ k =>
        rw [hw'] at h
        exact Submodule.smul_mono_left (X.B.dividedPowers.pdFiltration_antitone
          (show (n : ℕ) ≤ k by omega)) h
    apply LinearMap.mem_ker.mpr

    show ((m : ℕ) : (TrivSqZeroExt X.B L)) • p = 0
    rw [Nat.cast_smul_eq_nsmul]
    apply TrivSqZeroExt.ext
    · exact (map_nsmul (TrivSqZeroExt.fstHom X.B X.B L) (m : ℕ) p).trans
        ((Nat.cast_smul_eq_nsmul X.B _ _).symm.trans (hkill _ h₁))
    · exact (map_nsmul (TrivSqZeroExt.sndHom X.B L) (m : ℕ) p).trans
        ((Nat.cast_smul_eq_nsmul X.B _ _).symm.trans (hkill' _ h₂))
  apply le_bot_iff.mp
  rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  exact hle
end

section
variable (X : Cris S) (L : Type u) [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private def dual : Cris S :=
  let E := DividedPowerRing.of (TrivSqZeroExt X.B L) _ (firstOrderExtension_dividedPowers X.B L).choose
  let i := TrivSqZeroExt.inlHom X.B L
  let : Algebra A E := (i.comp (algebraMap A X.B)).toAlgebra
  { B := E
    compatible := extension_compatible _ X.compatible
    augmentation := { __ := X.augmentation.toRingHom.comp (TrivSqZeroExt.fstHom X.B X.B L).toRingHom
                      commutes' := X.augmentation.commutes }
    surjective := fun y ↦ by obtain ⟨b, hb⟩ := X.surjective y; exact ⟨i b, hb⟩
    ker_eq := congrArg (Ideal.comap (TrivSqZeroExt.fstHom X.B X.B L).toRingHom) X.ker_eq
    bounded := X.bounded.elim fun m h ↦ h.elim fun n hn ↦ ⟨m, n+1, tangentNext X L m n hn⟩ }

variable {X L}

private def pr : dual X L ⟶ X :=
  { hom := { __ := (TrivSqZeroExt.fstHom X.B X.B L).toRingHom, commutes' := fun _ ↦ rfl }
    pd := extensionProjection_pd
    «over» := AlgHom.ext fun _ ↦ rfl }

end

section
variable {X Y : Cris S} {L : Type u} [AddCommGroup L] [Module Y.B L] [Module Y.Bᵐᵒᵖ L] [IsCentralScalar Y.B L]

private theorem dual_omega (a : X ⟶ Y) (g : X ⟶ dual Y L) (hg : g ≫ pr = a) :
    ∃ τ : X.Omega →ₛₗ[a.hom.toRingHom] L, ∀ b, τ (X.d b) = (g.hom b : TrivSqZeroExt Y.B L).snd := by
  let G : X.B →+* TrivSqZeroExt Y.B L := g.hom.toRingHom
  have hfst (x : X.B) : (G x).fst = a.hom x := congrArg (fun f : X ⟶ Y ↦ f.hom x) hg
  let : Module X.B L := Module.compHom L a.hom.toRingHom
  let D : DividedPowerDerivation A X.B (algebraMap A X.B) L := {
    toFun := fun x ↦ (G x).snd
    map_add' := fun x y ↦ congrArg TrivSqZeroExt.snd (map_add G x y)
    map_smul' := fun z x ↦ by change (G (z • x)).snd = z • (G x).snd; rw [map_zsmul]; rfl
    map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one G)
    leibniz' := fun x y ↦ by
      change (G (x*y)).snd = _
      rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, hfst, hfst]
      rfl
    map_ringHom' := fun a ↦ congrArg (TrivSqZeroExt.snd : TrivSqZeroExt Y.B L → L) (g.hom.commutes a)
    map_dpow' := fun k hk x hx ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have h : G (X.B.dividedPowers.dpow (k+1) x) =
          (firstOrderExtension_dividedPowers Y.B L).choose.dpow (k+1) (G x) := g.pd.map_dpow hx
      rw [extension_dpow_succ (B := Y.B) k (G x) (g.pd.ideal_comp (Ideal.mem_map_of_mem _ hx)), hfst] at h
      exact (congrArg TrivSqZeroExt.snd h).trans (congrArg (· • (G x).snd) (a.pd.dpow_comp (n := k) x hx)) }
  obtain ⟨τ, hτ, _⟩ := X.d_universal D
  exact ⟨{toFun := τ, map_add' := τ.map_add, map_smul' := τ.map_smul}, hτ⟩

private theorem graph (a : X ⟶ Y) (τ : X.Omega →ₛₗ[a.hom.toRingHom] L) :
    ∃ g : X ⟶ dual Y L, g ≫ pr = a ∧ ∀ b,
      (g.hom b : TrivSqZeroExt Y.B L).snd = τ (X.d b) := by
  let v : X.B →+* TrivSqZeroExt Y.B L := {
    toFun := fun x ↦ (a.hom x, τ (X.d x))
    map_zero' := TrivSqZeroExt.ext a.hom.map_zero ((congrArg τ (map_zero X.d.toDerivation)).trans τ.map_zero)
    map_one' := TrivSqZeroExt.ext a.hom.map_one ((congrArg τ X.d.toDerivation.map_one_eq_zero).trans τ.map_zero)
    map_add' := fun x y ↦ TrivSqZeroExt.ext (a.hom.map_add x y) ((congrArg τ (map_add X.d.toDerivation x y)).trans (τ.map_add _ _))
    map_mul' := fun x y ↦ TrivSqZeroExt.ext (a.hom.map_mul x y) (by
      erw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      change τ (X.d (x*y)) = a.hom.toRingHom x • τ (X.d y) + a.hom.toRingHom y • τ (X.d x)
      rw [X.d.leibniz, map_add, τ.map_smulₛₗ, τ.map_smulₛₗ]) }
  let w : X.B →ₐ[A] (dual Y L).B := {
    __ := v
    commutes' := fun z ↦ TrivSqZeroExt.ext (a.hom.commutes z)
      ((congrArg τ (X.d.map_ringHom z)).trans τ.map_zero) }
  have hv (x : X.B) (hx : x ∈ X.B.ideal) : v x ∈ firstOrderExtensionIdeal Y.B L :=
    a.pd.ideal_comp (Ideal.mem_map_of_mem _ hx)
  refine ⟨⟨w, ?_, a.over⟩, rfl, fun _ ↦ rfl⟩
  apply (DividedPowers.isDPMorphism_iff _ _ v).mpr
  refine ⟨Ideal.map_le_iff_le_comap.mpr hv, fun n hn x hx ↦ ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine (extension_dpow_succ k _ (hv x hx)).trans (TrivSqZeroExt.ext (a.pd.dpow_comp x hx) ?_)
  change Y.B.dividedPowers.dpow k (a.hom.toRingHom x) • τ (X.d x) =
    τ (X.d (X.B.dividedPowers.dpow (k+1) x))
  rw [X.d.map_dpow _ (Nat.succ_pos _) _ hx, τ.map_smulₛₗ, Nat.succ_sub_one, a.pd.dpow_comp x hx]

private theorem dualBound {n : ℕ} (h : Bound Y n) : Bound (dual Y L) (n+1) := by
  have e := tangentNext Y L ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.succ_pos _⟩ h
  change ((↑(n+1).factorial : TrivSqZeroExt Y.B L) •
    (firstOrderExtension_dividedPowers Y.B L).choose.pdFiltration (n+1+1)) = ⊥ at e
  change ((↑(n+1+1).factorial : TrivSqZeroExt Y.B L) •
    (firstOrderExtension_dividedPowers Y.B L).choose.pdFiltration (n+1+1)) = ⊥
  rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, e, Submodule.smul_bot']

end

/-- At one extra step the differential can be read in any direction, with
prescribed values on coefficients and on the new variable. -/
public theorem Line.direction {X Y : Cris S} {n : ℕ} (C : Line X (n+1)) (h : Bound Y n)
    (i : X ⟶ Y) (f : C.Y ⟶ Y) (hi : C.incl ≫ f = i)
    {M : Type u} [AddCommGroup M] [Module Y.B M]
    (τ : X.Omega →ₛₗ[i.hom.toRingHom] M) (v : M) :
    ∃ g : C.Y.Omega →ₛₗ[f.hom.toRingHom] M,
      (∀ x, g (C.Y.d (C.incl.hom x)) = τ (X.d x)) ∧ g (C.Y.d C.t) = v := by
  let : Module Y.Bᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite Y.B).symm.toRingHom
  let : IsCentralScalar Y.B M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨a,ha,ht⟩ := graph i τ
  let t : (dual Y M).B := (f.hom C.t, v)
  have hm : f.hom C.t ∈ Y.B.ideal := f.pd.ideal_comp (Ideal.mem_map_of_mem _ C.mem)
  obtain ⟨b,⟨hb,hv⟩,-⟩ := C.lift a (dualBound h) t hm
  have he : b ≫ pr = f := (C.lift i (h.mono (Nat.le_succ _)) _ hm).unique
    ⟨by rw [← Category.assoc, hb, ha], congrArg (fun x ↦ pr.hom x) hv⟩ ⟨hi,rfl⟩
  obtain ⟨g,hg⟩ := dual_omega f b he
  refine ⟨g, fun x ↦ (hg _).trans ?_, (hg _).trans (congrArg TrivSqZeroExt.snd hv)⟩
  exact (congrArg (fun u : X ⟶ dual Y M ↦ (u.hom x : TrivSqZeroExt Y.B M).snd) hb).trans (ht x)

end Masullo.Slot
