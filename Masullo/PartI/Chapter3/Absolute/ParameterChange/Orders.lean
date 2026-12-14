module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Fractions

/-! Proposition I.3.5.2.2. Preservation of the two filtrations.

The rational orders are checked on the truncated rational rings. The identity
modulo h is checked in the classical envelope using its rational embedding.
Combining these with the q-factorial calculation controls the mixed ideals. -/

noncomputable section
namespace Masullo.ADII.Scholze.Parameter
open scoped TensorProduct Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable {T : Type} [CommRing T]

public theorem scalar_unit (f : S →+* T) (hf : IsNilpotent (f h)) (s : S)
    (hs : IsUnit ((Polynomial.eval 1 s : ℤ) : T)) : IsUnit (f s) := by
  obtain ⟨a, ha⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
  rw [Polynomial.C_1, ← show h = Polynomial.X - 1 from rfl, eq_intCast Polynomial.C] at ha
  have he : f s = ((Polynomial.eval 1 s : ℤ) : T) + f h * f a := by
    have := congrArg f ha
    rw [map_sub, map_intCast, map_mul] at this
    exact sub_eq_iff_eq_add'.mp this
  rw [he]
  obtain ⟨n, hn⟩ := hf
  exact IsNilpotent.isUnit_add_left_of_commute ⟨n, by rw [mul_pow, hn, zero_mul]⟩ hs
    (Commute.all _ _)

private theorem loc_kernel {D : Type} [CommRing D] {N : Submonoid D} (g : D →+* T)
    (l : Localization N →+* T) (hl : ∀ x, l (algebraMap D (Localization N) x) = g x)
    (x : Localization N) (hx : l x = 0) : x ∈ (RingHom.ker g).map (algebraMap D _) := by
  obtain ⟨⟨y,s⟩, hy⟩ := IsLocalization.surj N x
  have h : g y = 0 := by
    rw [← hl, ← show x * algebraMap D _ s = algebraMap D _ y from hy, map_mul, hx, zero_mul]
  exact (IsLocalization.mem_map_algebraMap_iff N _).mpr ⟨⟨⟨y,h⟩,s⟩,hy⟩

private theorem rational_unit [Algebra ℚ T] (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) := by
  rw [← map_intCast (algebraMap ℚ T)]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).map _
end

section
variable {e : ℕ} {D : Type} [CommRing D] [Algebra S D] (U : ToricPresentation e D)
local notation "P₀" => P[e]
local notation "c" => algebraMap S P₀
local notation "B" => U.toAmbient.Bf U.J
local notation "iB" => algebraMap P₀ B
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "X" => OrderRing.localB U.toPresentation poly

public theorem ext_B {T : Type} [CommRing T] (f g : B →+* T)
    (he : ∀ x, f (iB x) = g (iB x))
    (hr : ∀ s ∈ scalars ℚ, Function.Injective (g (iB (c s)) * ·)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨s, hs, x, hx⟩ := clear_B U.toAmbient U.J z
  apply hr s hs
  dsimp only
  rw [← map_mul g, ← he, ← map_mul, hx, he]

private theorem rational_ext {T : Type} [CommRing T] [Algebra ℚ T] (f g : B →+* T)
    (he : ∀ x, f (iB x) = g (iB x)) (h : IsNilpotent (g (parameter B))) : f = g := by
  apply ext_B U f g he
  intro s hs
  exact (scalar_unit ((g.comp iB).comp c) h s (rational_unit _ hs.1)).isRegular.left

variable (A : Type) [CommRing A]
local notation "M" => invert A c
local notation "R" => Localization M
local notation "j" => algebraMap P₀ R
local notation "mB" => Submonoid.map iB M
local notation "LB" => Localization mB
local notation "jB" => algebraMap B LB

private theorem rational_lift {T : Type} [CommRing T] [Algebra ℚ T]
    (g : B →+* T) (hg : IsNilpotent (g (parameter B))) :
    ∃ l : LB →+* T, ∀ x, l (jB x) = g x := by
  have hs (s : mB) : IsUnit (g s) := by
    obtain ⟨_, x, ⟨s, hs, rfl⟩, rfl⟩ := s
    exact scalar_unit ((g.comp iB).comp c) hg s (rational_unit _ hs.1)
  exact ⟨IsLocalization.lift hs, IsLocalization.lift_eq _⟩

private theorem congruent (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x))
    (v : B →+* LB) (hv : ∀ x, v (iB x) = k (subst A b x)) (x : P₀) :
    jB (parameter B) ∣ v (iB x) - jB (iB x) := by
  obtain ⟨t, ht⟩ := subst_sub A b hb ha x
  exact ⟨k t, by rw [hv, ← hk, ← map_sub, ht, map_mul, hk]; rfl⟩

private theorem mod_h (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x))
    (v : B →+* LB) (hv : ∀ x, v (iB x) = k (subst A b x)) (z : B) :
    jB (parameter B) ∣ v z - jB z := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation poly
  obtain ⟨e₁⟩ := local_integral_fiber U.toPresentation poly
  let g := ι.comp (e₁.toRingHom.comp (reduction B 1))
  have hker : RingHom.ker g = Ideal.span {parameter B} := by
    ext x
    rw [RingHom.mem_ker]
    change ι (e₁ (reduction B 1 x)) = 0 ↔ _
    rw [map_eq_zero_iff _ hi, EmbeddingLike.map_eq_zero_iff]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := level (parameter B) 1)).trans
      (by rw [level, pow_one])
  have hg : g (parameter B) = 0 :=
    RingHom.mem_ker.mp (by rw [hker]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨l, hl⟩ := rational_lift U A g ⟨1, by rw [pow_one, hg]⟩
  have he : l.comp v = g := by
    apply rational_ext U
    · intro x
      obtain ⟨t, ht⟩ := congruent U A b hb ha k hk v hv x
      rw [RingHom.comp_apply, ← hl, ← sub_eq_zero, ← map_sub, ht, map_mul, hl, hg, zero_mul]
    · exact ⟨1, by rw [hg, zero_pow one_ne_zero]⟩
  have hz := loc_kernel (N := mB) g l hl (v z - jB z)
    (by rw [map_sub, hl, ← RingHom.comp_apply, he, sub_self])
  rwa [hker, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz


private theorem order_lift (n : ℕ) (f : P₀ →+* U.toPresentation.T n)
    (hf : ∀ x, U.toT n (c h) ∣ f x - U.toT n x) :
    ∃ t : U.toPresentation.T n →+* U.toPresentation.T n, ∀ x, t (U.toT n x) = f x := by
  have hh : c h ∈ U.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hle : U.a.map f ≤ U.a.map (U.toT n) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y, hy⟩ := hf x
    rw [Ideal.mem_comap, sub_eq_iff_eq_add.mp hy]
    exact
      (Ideal.add_mem _ (Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ hh))
        (Ideal.mem_map_of_mem _ hx))
  have hzero : U.a ^ n ≤ RingHom.ker (U.toT n) := by
    intro x hx
    let i : (P₀ ⧸ U.a ^ n) →+* U.toPresentation.T n := Algebra.TensorProduct.includeRight.toRingHom
    exact (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero i)
  have hf₀ : U.a ^ n ≤ RingHom.ker f := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    apply bot_unique
    refine (Ideal.pow_right_mono hle n).trans ?_
    rw [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker _).mpr hzero]
  let g := Ideal.Quotient.lift _ f (fun _ hx => hf₀ hx)
  refine ⟨(AlgHom.liftEquiv ℤ ℚ _ _ g.toIntAlgHom).toRingHom, fun x => ?_⟩
  change AlgHom.liftEquiv ℤ ℚ _ _ g.toIntAlgHom ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ x) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]
  rfl

private theorem preserve_F (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x))
    (v : B →+* LB) (hv : ∀ x, v (iB x) = k (subst A b x)) (n : ℕ) :
    (X).F (n+1) ≤ (((X).F (n+1)).map jB).comap v := by
  let r : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
  let g : B →+* U.toPresentation.T (n+1) := (X).tau r
  have hg (x) : g (iB x) = U.toT (n+1) x := (X).tau_coeff r x
  have hh : IsNilpotent (g (parameter B)) := by
    refine ⟨n+1, ?_⟩
    change g (iB (c h)) ^ (n+1) = 0
    rw [hg, ← map_pow]
    let i : (P₀ ⧸ U.a ^ (n+1)) →+* U.toPresentation.T (n+1) :=
      Algebra.TensorProduct.includeRight.toRingHom
    have hx : c h ^ (n+1) ∈ U.a ^ (n+1) :=
      Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _
    exact (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero i)
  obtain ⟨l, hl⟩ := rational_lift U A g hh
  have hcong (x) : U.toT (n+1) (c h) ∣ (l.comp (v.comp iB)) x - U.toT (n+1) x := by
    rw [← hg, ← hg, ← hl, ← hl, RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact map_dvd l (congruent U A b hb ha k hk v hv x)
  obtain ⟨t, ht⟩ := order_lift U (n+1) _ hcong
  have he : l.comp v = t.comp g := by
    apply rational_ext U
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, hg, ht]
      rfl
    · exact hh.map t
  intro z hz
  have hz' : g z = 0 := hz
  exact loc_kernel (N := mB) g l hl (v z)
    (by rw [← RingHom.comp_apply, he, RingHom.comp_apply, hz', map_zero])

private theorem preserve_G (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x))
    (v : B →+* LB) (hv : ∀ x, v (iB x) = k (subst A b x)) (n : ℕ) :
    (X).G n ≤ (((X).G n).map jB).comap v := by
  cases n with
  | zero => rw [OrderRing.G, Ideal.map_top, Ideal.comap_top]
  | succ n =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨t, ht⟩ := subst_d A (e := e) b hb ha (n+1)
    have hy' : v y ∈ ((X).F (n+1)).map jB := preserve_F U A b hb ha k hk v hv n hy
    obtain ⟨⟨⟨z,hz⟩,s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff mB _).mp hy'
    change v y * jB s = jB z at he
    change v (iB (c (d (n+1))) * y) ∈ ((X).G (n+1)).map jB
    rw [map_mul, hv, ht, map_mul, hk, mul_right_comm]
    apply Ideal.mul_mem_right
    refine (IsLocalization.mem_map_algebraMap_iff mB _).mpr
      ⟨⟨⟨iB (c (d (n+1))) * z, ?_⟩,s⟩, ?_⟩
    · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z,hz,rfl⟩
    · exact (mul_assoc _ _ _).trans ((congrArg (jB (iB (c (d (n+1)))) * ·) he).trans
        (map_mul jB _ _).symm)


private theorem rho_h : (X).rho (parameter B) = 0 := by
  obtain ⟨e₁, he⟩ := U.localRho_factors poly
  change U.localRho poly (toCompletion B (iB (c h))) = 0
  rw [AlgHom.commutes, he, RingHom.comp_apply]
  apply (map_eq_zero_iff _ e₁.injective).mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [level, pow_one]
  exact Ideal.mem_span_singleton_self _

private theorem preserve_H (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x))
    (v : B →+* LB) (hv : ∀ x, v (iB x) = k (subst A b x)) (n : ℕ) :
    (X).H n ≤ (((X).H n).map jB).comap v := by
  cases n with
  | zero => rw [OrderRing.H, Ideal.map_top, Ideal.comap_top]
  | succ n =>
    rw [OrderRing.H, IsLocalization.map_inf mB, Ideal.comap_inf]
    apply le_inf (inf_le_left.trans (preserve_G U A b hb ha k hk v hv _))
    intro x hx
    rw [Ideal.mem_comap]
    obtain ⟨t, ht⟩ := mod_h U A b hb ha k hk v hv x
    rw [sub_eq_iff_eq_add.mp ht]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_))
      (Ideal.mem_map_of_mem _ hx.2)
    let I : Ideal U.C := (pdSystem U.specialEnvelope.object.dividedPowers).level (n+1)
    exact (congrArg (fun z => z ∈ I) (rho_h U)).mpr I.zero_mem

/-- Paper: Proposition I.3.5.2.2, p. 101. In the localization the substitution
preserves the mixed ideals, has unit linear term and fixes the special fibre. -/
public theorem filtered (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A)) :
    ∃ v : B →+* LB,
      (∀ i, (X).mixedIdeal i ≤ (((X).mixedIdeal i).map jB).comap v) ∧
      (∀ z, jB (parameter B) ∣ v z - jB z) ∧
      (∃ u : LBˣ, v (parameter B) = jB (parameter B) * u) ∧
      (∀ t, v (iB (MvPolynomial.X t)) = jB (iB (MvPolynomial.X t))) ∧
      ∃ q : LBˣ, (q : LB) = jB (iB (c Polynomial.X)) ∧ v (iB (c Polynomial.X)) = ↑(q ^ b) := by
  let k : R →+* LB := IsLocalization.map («M» := M) (T := mB) LB iB
    (fun x hx => ⟨x,hx,rfl⟩)
  have hk (x) : k (j x) = jB (iB x) :=
    IsLocalization.map_eq («M» := M) (T := mB) (g := iB) (fun x hx => ⟨x,hx,rfl⟩) x
  obtain ⟨v, hv⟩ := exists_B A U.toAmbient U.J U.toric b hb ha k hk
  obtain ⟨w, hw⟩ := subst_h A (e := e) b hb ha
  let u := Units.map k.toMonoidHom w
  have hpar : v (parameter B) = jB (parameter B) * u := by
    change v (iB (c h)) = _
    rw [hv, hw, map_mul, hk]
    rfl
  refine ⟨v, ?_, mod_h U A b hb ha k hk v hv, ⟨u, hpar⟩, ?_, ?_⟩
  · intro i
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mp
      refine le_trans ?_ (Ideal.map_mono (show level (parameter B) i.1 ≤ (X).mixedIdeal i
        from le_sup_left))
      rw [level, Ideal.map_pow, Ideal.map_pow, Ideal.map_span, Ideal.map_span,
        Set.image_singleton, Set.image_singleton, hpar]
      exact Ideal.pow_right_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)) _
    · exact (preserve_H U A b hb ha k hk v hv i.2).trans
        (Ideal.comap_mono (Ideal.map_mono le_sup_right))
  · intro t
    rw [hv, subst_X, hk]
  · refine ⟨Units.map k.toMonoidHom (unit_q A (e := e)).unit, hk _, ?_⟩
    rw [hv, subst_q, ← map_zpow]
    rfl
end

end Masullo.ADII.Scholze.Parameter
