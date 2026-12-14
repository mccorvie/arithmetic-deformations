module

public import Masullo.Foundations.Completion.Module
public import Masullo.Foundations.DividedPowers.Factorial
public import Mathlib.Algebra.Module.Torsion.Basic
import Masullo.Foundations.Completion.Colon_Imports

public section
noncomputable section

namespace Masullo

namespace System

variable {R : Type*} [CommRing R] (F : System R)

/-- Paper: ADII Lemma 4.1.1, p. 7. For each level there is a deeper level whose colon
by `a` lies in the requested level. The printed inclusion takes `a = h^m` and `r' = r+m`. -/
@[expose] def ColonShrinks (a : R) : Prop :=
  ∀ r, ∃ r', r ≤ r' ∧ ∀ x : R, a * x ∈ F.level r' → x ∈ F.level r

/-- For a regular scalar, the scalar divisibility condition implies the colon
condition by cancellation. -/
theorem colonShrinks_of_shrinks (a : R) (ha : Function.Injective (a * ·)) (h : F.Shrinks a) :
    F.ColonShrinks a := by
  intro r
  obtain ⟨r', hr, hdiv⟩ := h r
  refine ⟨r', hr, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := hdiv (a * x) hx
  exact ha he ▸ hy

/-- Paper: ADII Lemma 4.1.1, p. 7. Adding a fixed ideal to each level gives the
denominators in the inverse limit on the right of the comparison. -/
@[expose] def addIdeal (K : Ideal R) : System R where
  level r := F.level r ⊔ K
  anti := fun _ _ h ↦ sup_le_sup_right (F.anti h) K

/-- Paper: ADII Lemma 4.1.1, p. 7. At index `r` the shifted ideal is the ideal sum. -/
theorem addIdeal_level (K : Ideal R) (r : ℕ) :
    (F.addIdeal K).level r = F.level r ⊔ K := by rfl

/-- Paper: ADII Lemma 4.1.1, p. 7. Reduction modulo the shifted levels induces a
ring map on compatible families. -/
def addIdealMap (K : Ideal R) : F.limit →+* (F.addIdeal K).limit :=
  F.map (F.addIdeal K) (RingHom.id R) id monotone_id
    (fun r ↦ show F.level r ≤ ((F.addIdeal K).level r).comap (RingHom.id R) from le_sup_left)

/-- Paper: ADII Lemma 4.1.1, p. 7. The comparison reduces the given coordinate
by the quotient map at the same index. -/
theorem addIdealMap_apply (K : Ideal R) (x : F.limit) (r : ℕ) :
    ((F.addIdealMap K) x).val r = Ideal.Quotient.factor
      (show F.level r ≤ (F.addIdeal K).level r from le_sup_left) (x.val r) := by
  change Ideal.quotientMap ((F.addIdeal K).level r) (RingHom.id R)
    (show F.level r ≤ _ from le_sup_left) (x.val r) = _
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val r)
  rw [← hb, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk, RingHom.id_apply]

/-- Paper: ADII Lemma 4.1.1, p. 7. Reduction carries the compatible family of residues
of a ring element to its family of residues modulo the shifted levels. -/
theorem addIdealMap_of (K : Ideal R) (r : R) :
    F.addIdealMap K (F.of r) = (F.addIdeal K).of r := by
  exact F.map_of (F.addIdeal K) (RingHom.id R) id monotone_id _ r

section

private theorem mem_limit_of_sub_mem (b : ℕ → R)
    (hb : ∀ n, b (n + 1) - b n ∈ F.level n) :
    (fun n ↦ Ideal.Quotient.mk (F.level n) (b n)) ∈ F.limit := by
  rw [limit, TauCeti.mem_ringTowerLimit]
  intro n
  rw [step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  exact hb n

end

/-- Paper: ADII Lemma 4.1.1, p. 7. The surjective transitions on the images of `K`
give surjectivity of the comparison of inverse limits. -/
theorem addIdealMap_surjective (K : Ideal R) : Function.Surjective (F.addIdealMap K) := by
  let G := F.addIdeal K
  intro x
  have lift (n : ℕ) (b : R) (hb : Ideal.Quotient.mk (G.level n) b = x.val n) :
      ∃ c, Ideal.Quotient.mk (G.level (n + 1)) c = x.val (n + 1) ∧
        c - b ∈ F.level n := by
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    have hd := G.compat x (Nat.le_succ n)
    rw [← hc, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hd
    rw [addIdeal_level] at hd
    obtain ⟨d, hdl, k, hk, hdk⟩ := Submodule.mem_sup.mp hd
    have hk' : Ideal.Quotient.mk (G.level (n + 1)) k = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hk)
    refine ⟨c - k, by rw [map_sub, hk', sub_zero, hc], ?_⟩
    rwa [sub_right_comm, ← hdk, add_sub_cancel_right]
  choose next hnext hdiff using lift
  let b : ∀ n, {z : R // Ideal.Quotient.mk (G.level n) z = x.val n} :=
    Nat.rec ⟨(Ideal.Quotient.mk_surjective (x.val 0)).choose,
        (Ideal.Quotient.mk_surjective (x.val 0)).choose_spec⟩
      (fun n z ↦ ⟨next n z z.property, hnext n z z.property⟩)
  refine ⟨⟨fun n ↦ Ideal.Quotient.mk (F.level n) (b n).val,
    F.mem_limit_of_sub_mem (fun n ↦ (b n).val) (fun n ↦ hdiff n (b n).val (b n).property)⟩, ?_⟩
  apply Subtype.ext
  funext n
  rw [addIdealMap_apply]
  exact (Ideal.Quotient.factor_mk _ _).trans (b n).property

/-- Paper: ADII Lemma 4.1.1, p. 7. For a scalar satisfying the colon condition,
the kernel of reduction is the principal ideal it generates in the completion. -/
theorem ker_addIdealMap_span (a : R) (hc : F.ColonShrinks a) :
    RingHom.ker (F.addIdealMap (Ideal.span {a})) = Ideal.span {F.of a} := by
  apply le_antisymm
  · intro x hx
    have hx0 : F.addIdealMap (Ideal.span {a}) x = 0 := hx
    have hdiv (n : ℕ) : ∃ b : R, Ideal.Quotient.mk (F.level n) (a * b) = x.val n := by
      obtain ⟨c, hcn⟩ := Ideal.Quotient.mk_surjective (x.val n)
      have he : (F.addIdealMap (Ideal.span {a}) x).val n = 0 :=
        congrArg (fun z : (F.addIdeal (Ideal.span {a})).limit ↦ z.val n) hx0
      rw [addIdealMap_apply, ← hcn, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem, addIdeal_level] at he
      obtain ⟨d, hd, e, hes, rfl⟩ := Submodule.mem_sup.mp he
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hes
      refine ⟨b, ?_⟩
      rw [← hcn, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hd, zero_add]
    choose b hb using hdiv
    choose N hN hcolon using hc
    have compare {i j : ℕ} (hij : i ≤ j) : a * (b j - b i) ∈ F.level i := by
      have he := F.compat x hij
      rwa [← hb j, ← hb i, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← mul_sub] at he
    have adj (n : ℕ) : b (N (n + 1)) - b (N n) ∈ F.level n := by
      let j := max (N n) (N (n + 1))
      have h₁ : b j - b (N n) ∈ F.level n := hcolon n _ (compare (le_max_left _ _))
      have h₂ : b j - b (N (n + 1)) ∈ F.level (n + 1) :=
        hcolon (n + 1) _ (compare (le_max_right _ _))
      simpa only [sub_sub_sub_cancel_left] using
        (F.level n).sub_mem h₁ (F.anti (Nat.le_succ n) h₂)
    let y : F.limit := ⟨fun n ↦ Ideal.Quotient.mk (F.level n) (b (N n)),
      F.mem_limit_of_sub_mem (fun n ↦ b (N n)) adj⟩
    refine Ideal.mem_span_singleton.mpr ⟨y, ?_⟩
    apply Subtype.ext
    funext n
    have he := F.compat x (hN n)
    rw [← hb (N n), Ideal.Quotient.factor_mk, map_mul] at he
    exact he.symm
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, addIdealMap_of]
    apply Subtype.ext
    funext n
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))

/-- Paper: ADII Lemma 4.1.1, p. 7. The comparison identifies the quotient of the
completion by the completed scalar with the limit of the shifted quotients. -/
def quotientAddIdealEquiv (a : R) (hc : F.ColonShrinks a) :
    F.limit ⧸ Ideal.span {F.of a} ≃+* (F.addIdeal (Ideal.span {a})).limit :=
  (Ideal.quotEquivOfEq (F.ker_addIdealMap_span a hc).symm).trans
    (RingHom.quotientKerEquivOfSurjective (F.addIdealMap_surjective (Ideal.span {a})))

/-- Paper: ADII Lemma 4.1.1, p. 7. On a quotient class the isomorphism is induced by
the levelwise reduction of its representative in the completion. -/
theorem quotientAddIdealEquiv_mk (a : R) (hc : F.ColonShrinks a) (x : F.limit) :
    F.quotientAddIdealEquiv a hc (Ideal.Quotient.mk _ x) = F.addIdealMap (Ideal.span {a}) x := by
  rw [quotientAddIdealEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Paper: ADII Lemma 4.1.1, p. 7. The colon condition implies that multiplication
by the image of the scalar is injective on the inverse limit. -/
theorem regular_of_colonShrinks (a : R) (hc : F.ColonShrinks a) :
    Function.Injective (F.of a * ·) := by
  intro x y e
  apply Subtype.ext
  funext n
  obtain ⟨N, hn, hcolon⟩ := hc n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val N)
  obtain ⟨c, hcn⟩ := Ideal.Quotient.mk_surjective (y.val N)
  have he : Ideal.Quotient.mk (F.level N) a * x.val N =
      Ideal.Quotient.mk (F.level N) a * y.val N :=
    congrArg (fun z : F.limit ↦ z.val N) e
  rw [← hb, ← hcn, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at he
  rw [← F.compat x hn, ← F.compat y hn, ← hb, ← hcn,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  exact hcolon _ he

/-- In the constant tower with ideal `0 × ℤ`, the regular scalar `(2,2)` satisfies
the colon condition. The element `(0,1)` prevents scalar divisibility of any level,
and reducing the completed first factor modulo two gives a nonzero quotient. -/
theorem colonShrinks_prod_int_witness :
    let F : System (ℤ × ℤ) := ⟨fun _ ↦ RingHom.ker (RingHom.fst ℤ ℤ), antitone_const⟩
    let a : ℤ × ℤ := (2, 2)
    Function.Injective (a * ·) ∧ F.ColonShrinks a ∧ ¬ F.Shrinks a ∧
      F.of a ≠ 0 ∧ (F.addIdeal (Ideal.span {a})).of 1 ≠ 0 := by
  intro F a
  have mem_level (n : ℕ) (z : ℤ × ℤ) : z ∈ F.level n ↔ z.1 = 0 := Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have h₁ : 2 * x.1 = 2 * y.1 := congrArg Prod.fst h
    have h₂ : 2 * x.2 = 2 * y.2 := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)
  · refine fun n ↦ ⟨n, le_rfl, fun z hz ↦ (mem_level n z).mpr ?_⟩
    have hz' : 2 * z.1 = 0 := (mem_level n (a * z)).mp hz
    omega
  · intro h
    obtain ⟨n, _, hn⟩ := h 0
    obtain ⟨z, _, hz⟩ := hn (0, 1) ((mem_level n (0, 1)).mpr rfl)
    have hz' : 2 * z.2 = 1 := congrArg Prod.snd hz
    omega
  · intro h
    have e : Ideal.Quotient.mk (F.level 0) a = 0 :=
      congrArg (fun z : F.limit ↦ z.val 0) h
    have ha : (2 : ℤ) = 0 := (mem_level 0 a).mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
    omega
  · intro h
    have e : Ideal.Quotient.mk ((F.addIdeal (Ideal.span {a})).level 0) 1 = 0 :=
      congrArg (fun z : (F.addIdeal (Ideal.span {a})).limit ↦ z.val 0) h
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp e
    rw [addIdeal_level] at hmem
    obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hw
    have hz' := (mem_level 0 z).mp hz
    have he' : z.1 + 2 * t.1 = 1 := congrArg Prod.fst he
    omega

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Paper: GB Remark 2.1.5, p. 6. Acting by a compatible family of scalars on a
compatible family of module residues preserves the transition equations. -/
theorem smul_mem_moduleLimit (a : F.limit) (x : F.moduleLimit M) :
    (fun n ↦ a.val n • x.val n) ∈ F.moduleLimit M := by
  change ∀ n, Submodule.factor (Submodule.smul_mono (F.anti (Nat.le_succ n)) le_rfl)
    (a.val (n + 1) • x.val (n + 1)) = a.val n • x.val n
  intro n
  have hx : Submodule.factor (Submodule.smul_mono (F.anti (Nat.le_succ n)) le_rfl)
      (x.val (n + 1)) = x.val n := x.property n
  rw [← F.compat a (Nat.le_succ n), ← hx]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val (n + 1))
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [← hr, ← hm, Ideal.Quotient.factor_mk]
  have factor_mk (z : M) :
      Submodule.factor (Submodule.smul_mono (F.anti (Nat.le_succ n))
        (le_refl (⊤ : Submodule R M)))
        (Submodule.Quotient.mk z) = Submodule.Quotient.mk z :=
    Submodule.factor_mk _ z
  rw [_root_.Module.Quotient.mk_smul_mk M (F.level (n + 1)) r m, factor_mk (r • m),
    factor_mk m, _root_.Module.Quotient.mk_smul_mk M (F.level n) r m]

/-- Paper: GB Remark 2.1.5, p. 6. The ring limit acts on the module limit by the
quotient-ring action on each coordinate. Applying this to `pdSystem γ` gives the
module structure on the pd-adic completion. -/
instance instModuleLimitModule (M : Type*) [AddCommGroup M] [Module R M] :
    Module F.limit (F.moduleLimit M) where
  smul a x := ⟨fun n ↦ a.val n • x.val n, F.smul_mem_moduleLimit a x⟩
  one_smul x := Subtype.ext (funext fun n ↦ one_smul _ (x.val n))
  mul_smul a b x := Subtype.ext (funext fun n ↦ mul_smul (a.val n) (b.val n) (x.val n))
  smul_add a x y := Subtype.ext (funext fun n ↦ smul_add (a.val n) (x.val n) (y.val n))
  smul_zero a := Subtype.ext (funext fun n ↦ smul_zero (a.val n))
  add_smul a b x := Subtype.ext (funext fun n ↦ add_smul (a.val n) (b.val n) (x.val n))
  zero_smul x := Subtype.ext (funext fun n ↦ zero_smul _ (x.val n))

/-- Paper: GB Remark 2.1.5, p. 6. The coordinate of a scalar multiple is the
product of the corresponding ring and module residues. -/
theorem moduleLimit_smul_apply (a : F.limit) (x : F.moduleLimit M) (n : ℕ) :
    (a • x).val n = a.val n • x.val n := by rfl

end Module
end System

section DividedPowers

variable {R : Type*} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

/-- Paper: GB Remark 2.1.5, p. 6. The completed ideal consists of compatible
families in the images of `I` in the factorial quotients. At positive indices
these images are the quotients of `I` by `n! I^[n]`. -/
def completedPDIdeal : Ideal (pdSystem γ).limit :=
  ⨅ n, (I.map (Ideal.Quotient.mk ((pdSystem γ).level n))).comap
    ((Pi.evalRingHom (fun k ↦ R ⧸ (pdSystem γ).level k) n).comp (pdSystem γ).limit.subtype)

/-- Paper: GB Remark 2.1.5, p. 6. Each coordinate of an element of the completed
ideal has a representative in `I`. The representative may depend on the index. -/
theorem mem_completedPDIdeal_iff (x : (pdSystem γ).limit) :
    x ∈ completedPDIdeal γ ↔ ∀ n, ∃ y ∈ I, Ideal.Quotient.mk ((pdSystem γ).level n) y = x.val n := by
  rw [completedPDIdeal, Submodule.mem_iInf]
  exact forall_congr' fun n ↦ Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective

section

open scoped Pointwise

private theorem pdSystem_level_eq (n : ℕ) :
    (pdSystem γ).level n = (n.factorial : R) • γ.pdFiltration n := rfl

private theorem pdSystem_level_inf_isSubDPIdeal (n : ℕ) :
    γ.IsSubDPIdeal ((pdSystem γ).level n ⊓ I) := by
  refine ⟨inf_le_right, fun k hk x hx ↦ ⟨?_, γ.dpow_mem hk hx.2⟩⟩
  rw [pdSystem_level_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.factorial_zero, Nat.cast_one, one_smul, γ.pdFiltration_zero]
    exact Submodule.mem_top
  · have hx' : x ∈ (n.factorial : R) • γ.pdFiltration n := hx.1
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_eq_mul, γ.dpow_mul (γ.pdFiltration_le_self hn hy), pow_succ', mul_assoc]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      ((γ.pdFiltration n).mul_mem_left _
        ((γ.isSubDPIdeal_pdFiltration hn).dpow_mem _ hk hy))

end

section

/-- Verify the divided power axioms in a family of rings whose projections distinguish elements. -/
private def dividedPowersOfCoordinates {A : Type*} [CommRing A] {K : Ideal A}
    {Q : ℕ → Type*} [∀ n, CommRing (Q n)] {J : ∀ n, Ideal (Q n)}
    (δ : ∀ n, DividedPowers (J n)) (π : ∀ n, A →+* Q n)
    (ext : ∀ {x y : A}, (∀ n, π n x = π n y) → x = y)
    (mem : ∀ x, x ∈ K ↔ ∀ n, π n x ∈ J n)
    (d : ℕ → A → A)
    (hd : ∀ k x, x ∈ K → ∀ n, π n (d k x) = (δ n).dpow k (π n x))
    (hnull : ∀ k x, x ∉ K → d k x = 0) : DividedPowers K where
  dpow := d
  dpow_null {k x} hx := hnull k x hx
  dpow_zero {x} hx := ext fun n ↦ by
    rw [hd 0 x hx n, (δ n).dpow_zero ((mem x).mp hx n), map_one]
  dpow_one {x} hx := ext fun n ↦ by
    rw [hd 1 x hx n, (δ n).dpow_one ((mem x).mp hx n)]
  dpow_mem {k x} hk hx := (mem _).mpr fun n ↦ by
    rw [hd k x hx n]
    exact (δ n).dpow_mem hk ((mem x).mp hx n)
  dpow_add {k x y} hx hy := ext fun n ↦ by
    simp only [hd k (x + y) (K.add_mem hx hy), map_add, map_sum, map_mul,
      hd _ x hx, hd _ y hy]
    exact (δ n).dpow_add ((mem x).mp hx n) ((mem y).mp hy n)
  dpow_mul {k a x} hx := ext fun n ↦ by
    simp only [hd k (a * x) (K.mul_mem_left a hx), map_mul, map_pow, hd k x hx]
    exact (δ n).dpow_mul ((mem x).mp hx n)
  mul_dpow {k l x} hx := ext fun n ↦ by
    simp only [map_mul, map_natCast, hd _ x hx]
    exact (δ n).mul_dpow ((mem x).mp hx n)
  dpow_comp {k l x} hl hx := ext fun n ↦ by
    have hdx : d l x ∈ K := (mem _).mpr fun m ↦ by
      rw [hd l x hx m]
      exact (δ m).dpow_mem hl ((mem x).mp hx m)
    simp only [hd k (d l x) hdx, hd _ x hx, map_mul, map_natCast]
    exact (δ n).dpow_comp hl ((mem x).mp hx n)

end

/-- Paper: GB Remark 2.1.5, p. 6. The divided powers of representatives in `I`
induce divided powers on compatible families in the completed ideal. -/
theorem exists_completedDividedPowers :
    ∃ δ : DividedPowers (completedPDIdeal γ), ∀ k (x : (pdSystem γ).limit),
      x ∈ completedPDIdeal γ → ∀ n (y : R), y ∈ I →
      Ideal.Quotient.mk ((pdSystem γ).level n) y = x.val n →
      (δ.dpow k x).val n = Ideal.Quotient.mk ((pdSystem γ).level n) (γ.dpow k y) := by
  classical
  let F := pdSystem γ
  let J (n : ℕ) := I.map (Ideal.Quotient.mk (F.level n))
  let π (n : ℕ) : F.limit →+* R ⧸ F.level n :=
    (Pi.evalRingHom (fun k ↦ R ⧸ F.level k) n).comp F.limit.subtype
  let δ (n : ℕ) : DividedPowers (J n) :=
    DividedPowers.Quotient.dividedPowers γ (pdSystem_level_inf_isSubDPIdeal γ n)
  have hδ (n k : ℕ) (y : R) (hy : y ∈ I) :
      (δ n).dpow k (Ideal.Quotient.mk (F.level n) y) =
        Ideal.Quotient.mk (F.level n) (γ.dpow k y) :=
    DividedPowers.Quotient.dpow_apply γ (pdSystem_level_inf_isSubDPIdeal γ n) hy
  let d (k : ℕ) (x : F.limit) : F.limit :=
    if hx : x ∈ completedPDIdeal γ then
      ⟨fun n ↦ (δ n).dpow k (x.val n), by
        change (fun n ↦ (δ n).dpow k (x.val n)) ∈ TauCeti.ringTowerLimit F.step
        rw [TauCeti.mem_ringTowerLimit]
        intro n
        obtain ⟨y, hy, hy'⟩ := (mem_completedPDIdeal_iff γ x).mp hx (n + 1)
        have h := F.compat x (Nat.le_succ n)
        rw [← hy', Ideal.Quotient.factor_mk] at h
        rw [← hy', ← h, hδ _ _ _ hy, hδ _ _ _ hy, System.step, Ideal.Quotient.factor_mk]⟩
    else 0
  have hd (k : ℕ) (x : F.limit) (hx : x ∈ completedPDIdeal γ) (n : ℕ) :
      π n (d k x) = (δ n).dpow k (π n x) := by
    rw [show d k x = _ from dite_eq_left hx]
    rfl
  have hmem (x : F.limit) : x ∈ completedPDIdeal γ ↔ ∀ n, π n x ∈ J n :=
    Submodule.mem_iInf _
  refine ⟨dividedPowersOfCoordinates δ π (fun h ↦ Subtype.ext (funext h)) hmem d hd
    (fun k x hx ↦ dite_eq_right hx), ?_⟩
  intro k x hx n y hy he
  exact (hd k x hx n).trans ((congrArg ((δ n).dpow k) he.symm).trans (hδ n k y hy))

/-- Paper: GB Remark 2.1.5, p. 6. The divided power structure on the inverse limit
ideal is determined by the divided powers in each quotient. -/
def completedDividedPowers : DividedPowers (completedPDIdeal γ) :=
  (exists_completedDividedPowers γ).choose

/-- Paper: GB Remark 2.1.5, p. 6. Any representative from `I` of the given coordinate
computes that coordinate of the completed divided power. -/
theorem completedDividedPowers_apply (k : ℕ) (x : (pdSystem γ).limit) (hx : x ∈ completedPDIdeal γ)
    (n : ℕ) (y : R) (hy : y ∈ I) (h : Ideal.Quotient.mk ((pdSystem γ).level n) y = x.val n) :
    ((completedDividedPowers γ).dpow k x).val n =
      Ideal.Quotient.mk ((pdSystem γ).level n) (γ.dpow k y) := by
  exact (exists_completedDividedPowers γ).choose_spec k x hx n y hy h

/-- Paper: GB Remark 2.1.5, p. 6. The canonical map to the factorial completion
carries the original ideal and its divided powers into the completed ones. -/
theorem isDPMorphism_completedDividedPowers :
    DividedPowers.IsDPMorphism γ (completedDividedPowers γ) (pdSystem γ).of := by
  have hmem (y : R) (hy : y ∈ I) : (pdSystem γ).of y ∈ completedPDIdeal γ :=
    (mem_completedPDIdeal_iff γ _).mpr fun _ ↦ ⟨y, hy, rfl⟩
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun y hy ↦ hmem y hy), ?_⟩
  intro k y hy
  apply Subtype.ext
  funext n
  exact completedDividedPowers_apply γ k _ (hmem y hy) n y hy rfl

open scoped Classical in
/-- On the rational polynomial ring with ideal `(X)`, the completed generator has
a nonzero divided square and acts nontrivially on the completed regular module. -/
theorem completedPDIdeal_polynomial_witness :
    let I := Ideal.span {(Polynomial.X : Polynomial ℚ)}
    let γ := DividedPowers.RatAlgebra.dividedPowers I
    let x := (pdSystem γ).of Polynomial.X
    x ∈ completedPDIdeal γ ∧ (completedDividedPowers γ).dpow 2 x ≠ 0 ∧
      ∃ m : (pdSystem γ).moduleLimit (Polynomial ℚ), x • m ≠ 0 := by
  intro I γ x
  let F := pdSystem γ
  have hX : Polynomial.X ∈ I := Ideal.subset_span rfl
  have hx : x ∈ completedPDIdeal γ :=
    (mem_completedPDIdeal_iff γ x).mpr fun _ ↦ ⟨Polynomial.X, hX, rfl⟩
  have hlevel : F.level 3 ≤ I ^ 3 := by
    change (pdSystem γ).level 3 ≤ I ^ 3
    rw [pdSystem_level_eq]
    exact (Submodule.smul_le_self_of_tower _ _).trans (γ.pdFiltration_eq_pow 3).le
  have notmem (j : ℕ) (hj : j < 3) : (Polynomial.X : Polynomial ℚ) ^ j ∉ F.level 3 := by
    intro h
    have h' := hlevel h
    have hI : I ^ 3 = Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3} :=
      Ideal.span_singleton_pow _ _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hI ▸ h')
    have e : ((Polynomial.X : Polynomial ℚ) ^ j).coeff j =
        (Polynomial.X ^ 3 * b).coeff j := congrArg (fun p : Polynomial ℚ ↦ p.coeff j) hb
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul',
      ite_eq_right (Nat.not_le_of_lt hj)] at e
    exact one_ne_zero e
  refine ⟨hx, ?_, ?_⟩
  · intro h
    have e : ((completedDividedPowers γ).dpow 2 x).val 3 = 0 :=
      congrArg (fun z : F.limit ↦ z.val 3) h
    rw [completedDividedPowers_apply γ 2 x hx 3 Polynomial.X hX rfl] at e
    apply notmem 2 (by decide)
    rw [← γ.factorial_mul_dpow_eq_pow hX]
    exact (F.level 3).mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.mp e)
  · let m : F.moduleLimit (Polynomial ℚ) := ⟨fun _ ↦ Submodule.Quotient.mk 1,
      fun _ ↦ Submodule.factor_mk _ 1⟩
    refine ⟨m, fun h ↦ ?_⟩
    have e : (x • m).val 3 = 0 :=
      congrArg (fun z : F.moduleLimit (Polynomial ℚ) ↦ z.val 3) h
    rw [System.moduleLimit_smul_apply] at e
    have e' : Ideal.Quotient.mk (F.level 3) Polynomial.X •
        Submodule.Quotient.mk (p := F.level 3 • (⊤ : Submodule (Polynomial ℚ) (Polynomial ℚ)))
          (1 : Polynomial ℚ) = 0 := e
    rw [Module.Quotient.mk_smul_mk, smul_eq_mul (Polynomial.X : Polynomial ℚ) 1,
      mul_one, Submodule.Quotient.mk_eq_zero] at e'
    have hreg := congrFun F.regular_levels 3
    rw [hreg] at e'
    exact notmem 1 (by decide) (by rwa [pow_one])

end DividedPowers
end Masullo
