module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone.Evaluation
import Mathlib.RingTheory.Polynomial.Basic

/-!
ADII v1, proof of Theorem 10.5.1, p. 38 (`eq:hab-cone`).
Complete, Theorems I.1.6.3.1 and I.3.1.3.1, pp. 44 and 77.
The conormal map in the other direction is division by the parameter
on lifts of equations. The regularity needed for independence of the lift
is regularity on the constant family, before adjoining fractions.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

section Division

variable {P H Q R : Type} [CommRing P] [CommRing H] [CommRing Q] [CommRing R]
  (m : P →+* H) (g : P →+* Q) (q : Q →+* R) (t : P) (I : Ideal P) (J : Ideal H)

private theorem divide_unique (hk : RingHom.ker m = Ideal.span {t})
    (hsat : ∀ f, t * f ∈ I → f ∈ I) (hdiv : ∀ f ∈ I, ∃ y, g t * y = g f)
    (ht : IsLeftRegular (g t)) (hq : q (g t) = 0)
    {f f' : P} (hf : f ∈ I) (hf' : f' ∈ I) (he : m f = m f')
    {y y' : Q} (hy : g t * y = g f) (hy' : g t * y' = g f') :
    q y = q y' := by
  have h : f - f' ∈ RingHom.ker m := RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self])
  rw [hk, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have hzi : z ∈ I := hsat z (hz ▸ I.sub_mem hf hf')
  have hzy : y - y' = g z := by
    apply ht
    change g t * (y - y') = g t * g z
    rw [mul_sub, hy, hy', ← map_sub, hz, map_mul]
  obtain ⟨u, hu⟩ := hdiv z hzi
  rw [← sub_eq_zero, ← map_sub, hzy, ← hu, map_mul, hq, zero_mul]

private theorem divided_lift (hm : Function.Surjective m) (hk : RingHom.ker m = Ideal.span {t})
    (hsat : ∀ f, t * f ∈ I → f ∈ I) (hdiv : ∀ f ∈ I, ∃ y, g t * y = g f)
    (ht : IsLeftRegular (g t)) (hq : q (g t) = 0) (hJ : J = I.map m) :
    ∃ d : J → R, ∀ (f : P) (hf : f ∈ I) (y : Q), g t * y = g f →
      d ⟨m f, hJ.symm ▸ Ideal.mem_map_of_mem m hf⟩ = q y := by
  have h (x : J) : ∃ f, f ∈ I ∧ m f = x.val :=
    (Ideal.mem_map_iff_of_surjective m hm).mp (hJ ▸ x.property)
  choose F hF he using h
  choose Y hY using fun x => hdiv (F x) (hF x)
  refine ⟨fun x => q (Y x), ?_⟩
  intro f hf y hy
  exact divide_unique m g q t I hk hsat hdiv ht hq (hF _) hf (he _) (hY _) hy

local notation "N[" J "]" => SymmetricAlgebra (H ⧸ J) (Ideal.Cotangent J)
local notation "base[" J "]" => (RingHom.comp (algebraMap (H ⧸ J) N[J]) (Ideal.Quotient.mk J))
local notation "lin[" J "]" => (SymmetricAlgebra.ι (H ⧸ J) (Ideal.Cotangent J))

/-- To evaluate the symmetric algebra of a conormal, it suffices to specify
a base map killing the ideal and a compatible linear map on the ideal. -/
theorem symmetric_lift (p : H →+* R) (hp : ∀ f ∈ J, p f = 0)
    (d : J → R) (ha : ∀ x y, d (x + y) = d x + d y)
    (hs : ∀ (a : H) x, d (a • x) = p a * d x) :
    ∃ F : N[J] →+* R, (∀ f, F (base[J] f) = p f) ∧
      ∀ f : J, F (lin[J] (J.toCotangent f)) = d f := by
  let := p.toAlgebra
  let l : J →ₗ[H] R :=
    { toFun := d
      map_add' := ha
      map_smul' := fun a x => (hs a x).trans (Algebra.smul_def a (d x)).symm }
  have hl (x y : J) : l (x * y) = 0 := by
    change d (x.val • y) = 0
    rw [hs, hp _ x.property, zero_mul]
  let φ := Ideal.Cotangent.lift l hl
  let := (Ideal.Quotient.lift J p hp).toAlgebra
  let u : J.Cotangent →ₗ[H ⧸ J] R :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := by
        intro a x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul, map_smul]
        rfl }
  exact ⟨(SymmetricAlgebra.lift u).toRingHom,
    fun f => (SymmetricAlgebra.lift u).commutes (Ideal.Quotient.mk J f),
    fun f => SymmetricAlgebra.lift_ι_apply u (J.toCotangent f)⟩

private theorem division_map (hm : Function.Surjective m) (hk : RingHom.ker m = Ideal.span {t})
    (hsat : ∀ f, t * f ∈ I → f ∈ I) (hdiv : ∀ f ∈ I, ∃ y, g t * y = g f)
    (ht : IsLeftRegular (g t)) (hq : q (g t) = 0) (hJ : J = I.map m) :
    ∃ F : N[J] →+* R, (∀ f, F (base[J] (m f)) = q (g f)) ∧
      ∀ (f : P) (hf : f ∈ I) (y : Q), g t * y = g f →
        F (lin[J] (J.toCotangent ⟨m f, hJ.symm ▸ Ideal.mem_map_of_mem m hf⟩)) = q y := by
  have hk' : RingHom.ker m ≤ RingHom.ker (q.comp g) := by
    rw [hk, Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr hq
  let p := m.liftOfSurjective hm ⟨q.comp g, hk'⟩
  have hp (f) : p (m f) = q (g f) := RingHom.liftOfSurjective_comp_apply _ _ _ _
  have h (x : J) : ∃ f, f ∈ I ∧ m f = x.val :=
    (Ideal.mem_map_iff_of_surjective m hm).mp (hJ ▸ x.property)
  have h0 (x : H) (hx : x ∈ J) : p x = 0 := by
    obtain ⟨f, hf, he⟩ := h ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hdiv f hf
    change m f = x at he
    rw [← he, hp, ← hy, map_mul, hq, zero_mul]
  obtain ⟨d, hd⟩ := divided_lift m g q t I J hm hk hsat hdiv ht hq hJ
  have hd' (x : J) (f : P) (hf : f ∈ I) (he : m f = x.val) (y : Q)
      (hy : g t * y = g f) : d x = q y :=
    (congrArg d (Subtype.ext he.symm)).trans (hd f hf y hy)
  have ha (x y : J) : d (x + y) = d x + d y := by
    obtain ⟨f, hf, ef⟩ := h x
    obtain ⟨k, hk, ek⟩ := h y
    obtain ⟨u, hu⟩ := hdiv f hf
    obtain ⟨v, hv⟩ := hdiv k hk
    rw [hd' x f hf ef u hu, hd' y k hk ek v hv, ← map_add]
    exact hd' _ _ (I.add_mem hf hk) (by rw [map_add, ef, ek]; rfl) _
      (by rw [mul_add, hu, hv, map_add])
  have hs (a : H) (x : J) : d (a • x) = p a * d x := by
    obtain ⟨c, rfl⟩ := hm a
    obtain ⟨f, hf, ef⟩ := h x
    obtain ⟨u, hu⟩ := hdiv f hf
    rw [hd' x f hf ef u hu, hp, ← map_mul]
    exact hd' _ _ (I.mul_mem_left c hf) (by rw [map_mul, ef]; rfl) _
      (by rw [mul_left_comm, hu, map_mul])
  obtain ⟨F, hF, hG⟩ := symmetric_lift J p h0 d ha hs
  exact ⟨F, fun f => (hF _).trans (hp f), fun f hf y hy => (hG _).trans (hd f hf y hy)⟩

end Division

open MvPolynomial

variable {V L K R : Type} [CommRing V] [CommRing L] [Field K] [Algebra V K]
  [CommRing R] {r : ℕ}

local notation "P[" R "]" => MvPolynomial (Fin r) R
local notation "inc(" R ")" => (MvPolynomial.map (σ := Fin r) (algebraMap ℤ R))
local notation "D[" I "," s "]" =>
  (Algebra.adjoin V (Set.union (Set.range X) (Set.image (divided s) (I : Set P[ℤ]))))
local notation "N[" J "]" => SymmetricAlgebra (P[L] ⧸ J) (Ideal.Cotangent J)
local notation "base[" J "]" => (RingHom.comp (algebraMap (P[L] ⧸ J) N[J]) (Ideal.Quotient.mk J))
local notation "lin[" J "]" => (SymmetricAlgebra.ι (P[L] ⧸ J) (Ideal.Cotangent J))

private theorem division (π : V →+* L) (hπ : Function.Surjective π)
    (t : V) (hk : RingHom.ker π = Ideal.span {t}) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (I : Ideal P[ℤ]) (J : Ideal P[L]) (hJ : J = I.map inc(L))
    (hsat : ∀ f, C t * f ∈ I.map inc(V) → f ∈ I.map inc(V))
    (q : D[I,s] →+* R) (hq : q (algebraMap V _ t) = 0) :
    ∃ F : N[J] →+* R, (∀ v, F (base[J] (C (π v))) = q (algebraMap V _ v)) ∧
      (∀ i, F (base[J] (X i)) = q ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩) ∧
      ∀ f : I, F (lin[J] (J.toCotangent
        ⟨inc(L) f.val, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩)) =
        q ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ := by
  let g : P[V] →+* D[I,s] := (aeval (R := V)
    (fun i : Fin r => (⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ : D[I,s]))).toRingHom
  have gC (v : V) : g (C v) = algebraMap V _ v := aeval_C _ _
  have gX (i : Fin r) : g (X i) = ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ :=
    aeval_X _ _
  have gv (p : P[V]) : (g p).val = MvPolynomial.map (algebraMap V K) p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [gC, map_C]; rfl
    | add x y hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add]
    | mul_X x i hx => rw [map_mul, Subalgebra.coe_mul, hx, gX, map_mul, map_X]
  have reg : IsLeftRegular (g (C t)) := by
    intro x y he
    have h : (g (C t)).val * x.val = (g (C t)).val * y.val := congrArg Subtype.val he
    rw [gv, map_C, ← hs] at h
    exact Subtype.ext (mul_left_cancel₀ (C_ne_zero.mpr ht) h)
  have hf (f : I) : g (C t) *
      (⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ : D[I,s]) =
      g (inc(V) f.val) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, gv, gv, map_C, ← hs, map_map, ← IsScalarTower.algebraMap_eq]
    change C s * (C s⁻¹ * inc(K) f.val) = _
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have div : I.map inc(V) ≤ (Ideal.span {g (C t)}).comap g := by
    rw [Ideal.map_le_iff_le_comap]
    intro f h
    exact Ideal.mem_span_singleton.mpr ⟨_, (hf ⟨f, h⟩).symm⟩
  have hm : RingHom.ker (MvPolynomial.map (σ := Fin r) π) = Ideal.span {C t} := by
    rw [MvPolynomial.ker_map, hk, Ideal.map_span, Set.image_singleton]
  have hj : J = (I.map inc(V)).map (MvPolynomial.map π) := by
    rw [hJ, Ideal.map_map]
    congr 1
    ext i <;> simp only [RingHom.comp_apply, map_X, eq_intCast]
  obtain ⟨F, hF, hG⟩ := division_map (MvPolynomial.map π) g q (C t) (I.map inc(V)) J
    (map_surjective _ hπ) hm hsat
    (fun f h => by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (div h)
      exact ⟨y, hy.symm⟩)
    reg (by rw [gC, hq]) hj
  refine ⟨F, fun v => ?_, fun i => ?_, fun f => ?_⟩
  · simpa only [map_C, gC] using hF (C v)
  · simpa only [map_X, gX] using hF (X i)
  · refine Eq.trans ?_ (hG _ (Ideal.mem_map_of_mem _ f.property) _ (hf f))
    congr 3
    apply Subtype.ext
    change inc(L) f.val = MvPolynomial.map π (inc(V) f.val)
    rw [map_map, Subsingleton.elim (π.comp (algebraMap ℤ V)) (algebraMap ℤ L)]

/-- A ring map out of the chart is determined by scalars, variables and
the integral divided equations. -/
theorem chart_ext (I : Ideal P[ℤ]) (s : K) (F G : D[I,s] →+* R)
    (hv : ∀ v, F (algebraMap V _ v) = G (algebraMap V _ v))
    (hX : ∀ i, F ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩ =
      G ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩)
    (hf : ∀ f : I, F ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩ =
      G ⟨divided s f.val, Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) : F = G := by
  apply RingHom.ext
  rintro ⟨x, h⟩
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨i, rfl⟩ | ⟨f, h, rfl⟩
    · exact hX i
    · exact hf ⟨f, h⟩
  | algebraMap v => exact hv v
  | add x y hx hy h k =>
    change F (⟨x, hx⟩ + ⟨y, hy⟩) = G (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, h, k]
  | mul x y hx hy h k =>
    change F (⟨x, hx⟩ * ⟨y, hy⟩) = G (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, h, k]

/-- A ring map out of the normal bundle algebra is determined by
scalars, coordinates and classes of integral equations. -/
theorem normal_ext (I : Ideal P[ℤ]) (J : Ideal P[L]) (hJ : J = I.map inc(L))
    (F G : N[J] →+* R)
    (hv : ∀ c, F (base[J] (C c)) = G (base[J] (C c)))
    (hX : ∀ i, F (base[J] (X i)) = G (base[J] (X i)))
    (hf : ∀ f : I, F (lin[J] (J.toCotangent
      ⟨inc(L) f.val, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩)) =
      G (lin[J] (J.toCotangent ⟨inc(L) f.val, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩))) :
    F = G := by
  have hb : F.comp base[J] = G.comp base[J] := MvPolynomial.ringHom_ext hv hX
  have hp (p : P[L]) : F (base[J] p) = G (base[J] p) := DFunLike.congr_fun hb p
  apply RingHom.ext
  intro z
  induction z using SymmetricAlgebra.induction with
  | add x y h k => rw [map_add, map_add, h, k]
  | mul x y h k => rw [map_mul, map_mul, h, k]
  | algebraMap a =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hp p
  | ι x =>
    obtain ⟨⟨p, h⟩, rfl⟩ := J.toCotangent_surjective x
    have e : J = Ideal.span (inc(L) '' (I : Set _)) := hJ
    subst J
    induction h using Submodule.span_induction with
    | mem a h =>
      obtain ⟨f, h, rfl⟩ := h
      exact hf ⟨f, h⟩
    | zero =>
      change F (lin[_] (Ideal.toCotangent _ 0)) = G (lin[_] (Ideal.toCotangent _ 0))
      rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy h k =>
      change F (lin[_] (Ideal.toCotangent _ (⟨x, hx⟩ + ⟨y, hy⟩))) =
        G (lin[_] (Ideal.toCotangent _ (⟨x, hx⟩ + ⟨y, hy⟩)))
      rw [map_add, map_add, map_add, map_add, h, k]
    | smul a x hx h =>
      let J := I.map inc(L)
      have he : lin[J] (J.toCotangent (a • (⟨x, hx⟩ : J))) =
          base[J] a * lin[J] (J.toCotangent ⟨x, hx⟩) := by
        rw [map_smul, ← IsScalarTower.algebraMap_smul (P[L] ⧸ J) a, map_smul, Algebra.smul_def]
        rfl
      change F (lin[J] (J.toCotangent (a • (⟨x, hx⟩ : J)))) =
        G (lin[J] (J.toCotangent (a • (⟨x, hx⟩ : J))))
      rw [he, map_mul, map_mul, hp, h]

local notation "modulo(" D "," t ")" => (Ideal.span {algebraMap V D t})
local notation "red(" D "," t ")" => (Ideal.Quotient.mk modulo(D,t))

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The special fibre
before power substitution is the symmetric algebra of the conormal.
This version works over any parameter ring with flat residue over the
integers, provided the lifted presentation is saturated at the parameter. -/
theorem exists_normalEquiv (π : V →+* L) [Module.Flat ℤ L] (hπ : Function.Surjective π)
    (t : V) (hk : RingHom.ker π = Ideal.span {t}) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (hi : Function.Injective (algebraMap V K))
    (I : Ideal P[ℤ]) (J : Ideal P[L]) (hJ : J = I.map inc(L))
    [Algebra.FormallySmooth L (P[L] ⧸ J)]
    (hsat : ∀ f, C t * f ∈ I.map inc(V) → f ∈ I.map inc(V)) :
    ∃ E : (D[I,s] ⧸ modulo(D[I,s],t)) ≃+* N[J],
      (∀ v, E (red(D[I,s],t) (algebraMap V _ v)) = base[J] (C (π v))) ∧
      (∀ i, E (red(D[I,s],t) ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩) =
        base[J] (X i)) ∧
      ∀ f : I, E (red(D[I,s],t) ⟨divided s f.val,
        Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) =
        lin[J] (J.toCotangent ⟨inc(L) f.val, hJ.symm ▸ Ideal.mem_map_of_mem _ f.property⟩) := by
  obtain ⟨F, hv, hX, hf⟩ := normalEvaluation π hπ t hk s hs ht hi I J hJ
  let q := red(D[I,s],t)
  have hq : q (algebraMap V _ t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨G, kv, kX, kf⟩ := division π hπ t hk s hs ht I J hJ hsat q hq
  have hF : modulo(D[I,s],t) ≤ RingHom.ker F := by
    have h : π t = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton t))
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hv, h, map_zero, map_zero]
  let E := Ideal.Quotient.lift modulo(D[I,s],t) F (fun _ h => RingHom.mem_ker.mp (hF h))
  have hEF (z) : E (q z) = F z := rfl
  have left : G.comp F = q := by
    apply chart_ext I s
    · intro v
      rw [RingHom.comp_apply, hv, kv]
    · intro i
      rw [RingHom.comp_apply, hX, kX]
    · intro f
      rw [RingHom.comp_apply, hf, kf]
  have right : E.comp G = RingHom.id _ := by
    apply normal_ext I J hJ
    · intro c
      obtain ⟨v, rfl⟩ := hπ c
      rw [RingHom.comp_apply, kv, hEF, hv, RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply, kX, hEF, hX, RingHom.id_apply]
    · intro f
      rw [RingHom.comp_apply, kf, hEF, hf, RingHom.id_apply]
  have hl : Function.LeftInverse G E := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun left z
  exact ⟨RingEquiv.ofRingHom E G right (RingHom.ext hl), hv, hX, hf⟩

end Masullo.ADII.Hab.PowerDescent.NormalCone
