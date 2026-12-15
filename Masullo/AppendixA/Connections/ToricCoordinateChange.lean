module

public import Masullo.AppendixA.Connections.FlatStructure
import Masullo.AppendixA.Connections.ToricCoordinateChange_Imports

/-! Complete, Appendix A.

ADI v1, §7.4 "Change of étale coordinates for modules with connection", integral changes of
coordinates, pp. 94–95 (TeX lines 6889–6954): Lemma 7.4.2 (`lem:i7-torus-scaling`, display (7.4.3)
`eq:i7-torus-scaling`), Proposition 7.4.3 (`prop:scholze-toric-connections`, display (7.4.4)) and
Lemma 7.4.4 (`lem:i7-signed-coordinate`). Conventions are in the header of `Sec7e`.

Conventions (whole file).
* "Symmetric monoidal equivalence" is stated as: an equivalence of categories which is the identity on
  underlying modules and linear maps and preserves tensor products and the unit object on the nose.
* Monomial changes of unit coordinates exist for every `A ∈ GL_d(ℤ)` (`monomial_exists`) and compose
  (`monomial_mul`); the composite equivalence uses the composite relation. -/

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

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Lemma 7.4.2: semilinear scalings in torus coordinates -/

/-- Paper: Complete Lemma A.7.4.2, p. 582. Commuting `γᵢ`-semilinear automorphisms `Gᵢ` of a `B`-module reducing to
the identity modulo `h`. -/
structure IntScaling (F : ZFrame d R) (M : Type) [AddCommGroup M] [Module Ah(R) M] where
  /-- The automorphisms `Gᵢ`. -/
  G : Fin d → M ≃+ M
  /-- `γᵢ`-semilinearity. -/
  semilinear : ∀ i (b : Ah(R)) v, G i (b • v) = F.lift.shift i b • G i v
  /-- The `Gᵢ` commute. -/
  comm : ∀ i j v, G i (G j v) = G j (G i v)
  /-- Reduction to the identity modulo `h`. -/
  reduce : ∀ i v, ∃ w, G i v - v = algebraMap S Ah(R) h • w

section Sec7e1BasicHelpers

private def sec7e1_toQConn {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {M : Type} [AddCommGroup M] [Module Ah(R) M] (C : TwConn (intDatum F) M) :
    Masullo.ADII.Scholze.QConnection F M where
  D := C.D
  comm := C.comm
  leibniz i b v := by rw [C.leibniz, add_comm]; rfl

private theorem sec7e1_ht_regular_module {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (M : Type) [AddCommGroup M] [Module Ah(R) M] [Module.Projective Ah(R) M] (i : Fin d) :
    IsSMulRegular M (algebraMap S Ah(R) h * F.lift.t i) := by
  have hreg : IsRegular (algebraMap S Ah(R) h * F.lift.t i) :=
    isLeftRegular_iff_isRegular.mp (F.lift.ht_regular i)
  have : Module.Flat Ah(R) M := Module.Flat.of_projective
  exact Module.Flat.isSMulRegular_of_isRegular hreg

private theorem sec7e1_ht_cancel_proj {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {M : Type} [AddCommGroup M] [Module Ah(R) M] (hP : Module.Projective Ah(R) M) (i : Fin d)
    {u v : M}
    (heq : (algebraMap S Ah(R) h * F.lift.t i) • u = (algebraMap S Ah(R) h * F.lift.t i) • v) :
    u = v :=
  @sec7e1_ht_regular_module d R _ F M _ _ hP i u v heq

private theorem sec7e1_ht_cancel {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {M : Type} [AddCommGroup M] [Module Ah(R) M] [hP : Module.Projective Ah(R) M] (i : Fin d)
    {u v : M}
    (heq : (algebraMap S Ah(R) h * F.lift.t i) • u = (algebraMap S Ah(R) h * F.lift.t i) • v) :
    u = v :=
  sec7e1_ht_cancel_proj F hP i heq

private def sec7e1_constMap (R : Type) [CommRing R] : R →+* Ah(R) :=
  (algebraMap (S ⊗[ℤ] R) Ah(R)).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] S ⊗[ℤ] R).toRingHom

private theorem sec7e1_constMap_x {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    sec7e1_constMap R (F.x (MvPolynomial.X i)) = F.lift.t i := by
  change algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X i)) =
    algebraMap (S ⊗[ℤ] R) Ah(R) (F.lift.g (MvPolynomial.X i))
  rw [F.lift_g_X]

private theorem sec7e1_t_isUnit {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {i : Fin d} (hT : IsUnit (F.x (MvPolynomial.X i))) : IsUnit (F.lift.t i) := by
  rw [← sec7e1_constMap_x F i]
  exact hT.map (sec7e1_constMap R)

private theorem sec7e1_shift_ht {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {i j : Fin d} (hij : i ≠ j) :
    F.lift.shift i (algebraMap S Ah(R) h * F.lift.t j) =
      algebraMap S Ah(R) h * F.lift.t j := by
  rw [map_mul, AlgHom.commutes, F.lift.shift_t, ite_eq_right (Ne.symm hij)]

private theorem sec7e1_twConn_ext {B : Type} [CommRing B] {d : ℕ} {T : TwistData B d}
    {M : Type} [AddCommGroup M] [Module B M] {C₁ C₂ : TwConn T M}
    (hD : ∀ i v, C₁.D i v = C₂.D i v) : C₁ = C₂ := by
  cases C₁; cases C₂
  congr
  funext i
  exact AddMonoidHom.ext (hD i)

private theorem sec7e1_intScaling_ext {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
    {M : Type} [AddCommGroup M] [Module Ah(R) M] {S₁ S₂ : IntScaling F M}
    (hG : ∀ i v, S₁.G i v = S₂.G i v) : S₁ = S₂ := by
  cases S₁; cases S₂
  congr
  funext i
  exact AddEquiv.ext (hG i)

private theorem sec7e1_dilation_comm {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    {M : Type} [AddCommGroup M] [Module Ah(R) M] (C : TwConn (intDatum F) M)
    (i j : Fin d) (v : M) :
    (sec7e1_toQConn F C).dilation i ((sec7e1_toQConn F C).dilation j v) =
      (sec7e1_toQConn F C).dilation j ((sec7e1_toQConn F C).dilation i v) := by
  let Q := sec7e1_toQConn F C
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : Q.dilation i (Q.dilation j v) =
        v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v +
          (algebraMap S Ah(R) h * F.lift.t j) • C.D j v +
          ((algebraMap S Ah(R) h * F.lift.t j) *
            (algebraMap S Ah(R) h * F.lift.t i)) • C.D i (C.D j v) := by
      change Q.dilation i (v + (algebraMap S Ah(R) h * F.lift.t j) • C.D j v) = _
      rw [map_add, Q.dilation_smul, sec7e1_shift_ht F hij]
      change (v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v) +
        (algebraMap S Ah(R) h * F.lift.t j) •
          (C.D j v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i (C.D j v)) = _
      rw [smul_add, smul_smul]; abel
    have h2 : Q.dilation j (Q.dilation i v) =
        v + (algebraMap S Ah(R) h * F.lift.t j) • C.D j v +
          (algebraMap S Ah(R) h * F.lift.t i) • C.D i v +
          ((algebraMap S Ah(R) h * F.lift.t i) *
            (algebraMap S Ah(R) h * F.lift.t j)) • C.D j (C.D i v) := by
      change Q.dilation j (v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v) = _
      rw [map_add, Q.dilation_smul, sec7e1_shift_ht F (Ne.symm hij)]
      change (v + (algebraMap S Ah(R) h * F.lift.t j) • C.D j v) +
        (algebraMap S Ah(R) h * F.lift.t i) •
          (C.D i v + (algebraMap S Ah(R) h * F.lift.t j) • C.D j (C.D i v)) = _
      rw [smul_add, smul_smul]; abel
    change Q.dilation i (Q.dilation j v) = Q.dilation j (Q.dilation i v)
    rw [h1, h2, C.comm i j v, mul_comm (algebraMap S Ah(R) h * F.lift.t j)]
    abel

end Sec7e1BasicHelpers

/-- Paper: Complete Lemma A.7.4.2, p. 582, `lem:i7-torus-scaling`, display (A.7.4.3), with its proof. If `R` is étale
over `ℤ[T^{±1}]` (the coordinates `Tᵢ` are units), flat `q`-connections on a finite projective
`B`-module correspond to commuting `γᵢ`-semilinear automorphisms reducing to the identity modulo `h`,
by `Gᵢ = 1 + hTᵢDᵢ`. -/
theorem torus_scaling (F : ZFrame d R) (_hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (M : Type) [AddCommGroup M] [Module Ah(R) M] [Module.Finite Ah(R) M]
    [Module.Projective Ah(R) M] :
    ∃ e : TwConn (intDatum F) M ≃ IntScaling F M,
      ∀ C i v, (e C).G i v = v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v := by
  have htU : ∀ i, IsUnit (F.lift.t i) := fun i ↦ sec7e1_t_isUnit F (_hT i)
  let toFun : TwConn (intDatum F) M → IntScaling F M := fun C ↦
    let Q := sec7e1_toQConn F C
    { G := fun i ↦ AddEquiv.ofBijective (Q.dilation i) (Q.dilation_bijective i)
      semilinear := fun i b v ↦ Q.dilation_smul i b v
      comm := fun i j v ↦ sec7e1_dilation_comm F C i j v
      reduce := fun i v ↦ ⟨F.lift.t i • C.D i v, by
        change (v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v) - v = _
        rw [add_sub_cancel_left, mul_smul]⟩ }
  have hex : ∀ (Sc : IntScaling F M) (i : Fin d) (v : M),
      ∃ u : M, (algebraMap S Ah(R) h * F.lift.t i) • u = Sc.G i v - v := by
    intro Sc i v
    obtain ⟨w, hw⟩ := Sc.reduce i v
    obtain ⟨u, hu⟩ := htU i
    refine ⟨u.inv • w, ?_⟩
    rw [smul_smul, mul_assoc, ← hu, u.val_inv, mul_one, hw]
  let invFun : IntScaling F M → TwConn (intDatum F) M := fun Sc ↦
    let Dfun : Fin d → M → M := fun i v ↦ (hex Sc i v).choose
    have hD : ∀ i v, (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v = Sc.G i v - v :=
      fun i v ↦ (hex Sc i v).choose_spec
    let Dhom : Fin d → M →+ M := fun i ↦
      { toFun := Dfun i
        map_zero' := sec7e1_ht_cancel F i (by
          rw [hD, map_zero, sub_self, smul_zero])
        map_add' := fun x y ↦ sec7e1_ht_cancel F i (by
          rw [smul_add, hD, hD, hD, map_add]; abel) }
    { D := Dhom
      comm := fun i j v ↦ by
        by_cases hij : i = j
        · subst hij; rfl
        · apply sec7e1_ht_cancel F j
          apply sec7e1_ht_cancel F i
          have hG : ∀ k w, Sc.G k w = w + (algebraMap S Ah(R) h * F.lift.t k) • Dfun k w :=
            fun k w ↦ eq_add_of_sub_eq' (hD k w).symm
          have h1 : Sc.G i (Sc.G j v) =
              v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
                (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v +
                (algebraMap S Ah(R) h * F.lift.t j) •
                  ((algebraMap S Ah(R) h * F.lift.t i) • Dfun i (Dfun j v)) := by
            conv_lhs => rw [hG j v]
            rw [map_add, Sc.semilinear, sec7e1_shift_ht F hij, hG i v, hG i (Dfun j v), smul_add]
            abel
          have h2 : Sc.G j (Sc.G i v) =
              v + (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v +
                (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
                (algebraMap S Ah(R) h * F.lift.t i) •
                  ((algebraMap S Ah(R) h * F.lift.t j) • Dfun j (Dfun i v)) := by
            conv_lhs => rw [hG i v]
            rw [map_add, Sc.semilinear, sec7e1_shift_ht F (Ne.symm hij), hG j v, hG j (Dfun i v),
              smul_add]
            abel
          have hcomm := Sc.comm i j v
          rw [h1, h2] at hcomm
          have hswap : (algebraMap S Ah(R) h * F.lift.t j) •
              ((algebraMap S Ah(R) h * F.lift.t i) • Dfun i (Dfun j v)) =
              (algebraMap S Ah(R) h * F.lift.t i) •
                ((algebraMap S Ah(R) h * F.lift.t j) • Dfun i (Dfun j v)) := by
            rw [smul_comm]
          rw [hswap] at hcomm
          have hsub := congrArg (· - (v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
            (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v)) hcomm
          have hL : (v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
              (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v +
              (algebraMap S Ah(R) h * F.lift.t i) •
                ((algebraMap S Ah(R) h * F.lift.t j) • Dfun i (Dfun j v))) -
              (v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
                (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v) =
              (algebraMap S Ah(R) h * F.lift.t i) •
                ((algebraMap S Ah(R) h * F.lift.t j) • Dfun i (Dfun j v)) := by abel
          have hR : (v + (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v +
              (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
              (algebraMap S Ah(R) h * F.lift.t i) •
                ((algebraMap S Ah(R) h * F.lift.t j) • Dfun j (Dfun i v))) -
              (v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v +
                (algebraMap S Ah(R) h * F.lift.t j) • Dfun j v) =
              (algebraMap S Ah(R) h * F.lift.t i) •
                ((algebraMap S Ah(R) h * F.lift.t j) • Dfun j (Dfun i v)) := by abel
          rw [hL, hR] at hsub
          exact hsub
      leibniz := fun i b v ↦ sec7e1_ht_cancel F i (by
        change (algebraMap S Ah(R) h * F.lift.t i) • Dfun i (b • v) =
          (algebraMap S Ah(R) h * F.lift.t i) •
            (F.lift.shift i b • Dfun i v + F.lift.partialOp i b • v)
        have hG : Sc.G i v = v + (algebraMap S Ah(R) h * F.lift.t i) • Dfun i v :=
          eq_add_of_sub_eq' (hD i v).symm
        rw [hD, Sc.semilinear, hG, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          F.lift.partial_difference i b, sub_smul,
          mul_comm (algebraMap S Ah(R) h * F.lift.t i) (F.lift.shift i b)]
        abel) }
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun C i v ↦ rfl⟩
  · intro C
    apply sec7e1_twConn_ext
    intro i v
    apply sec7e1_ht_cancel F i
    have hD := (hex (toFun C) i v).choose_spec
    exact hD.trans (by
      change (v + (algebraMap S Ah(R) h * F.lift.t i) • C.D i v) - v = _
      exact add_sub_cancel_left _ _)
  · intro Sc
    apply sec7e1_intScaling_ext
    intro i v
    change v + (algebraMap S Ah(R) h * F.lift.t i) • (hex Sc i v).choose = Sc.G i v
    rw [(hex Sc i v).choose_spec, add_sub_cancel]

/-- Paper: Complete proof of Lemma A.7.4.2, p. 582 ("the series `∑ₙ (1 − Gᵢ)ⁿ` gives its inverse"). On an object
over the integral datum the dilations are bijective. -/
theorem dilation_bijective (F : ZFrame d R) (X : TwObj (intDatum F)) (i : Fin d) :
    Function.Bijective (X.dilation i) := by
  have : Module.Finite Ah(R) X.M := X.finite
  exact (sec7e1_toQConn F X.conn).dilation_bijective i

/-- Paper: Complete Lemma A.7.4.2, p. 582. The dilation `Gᵢ` as an additive automorphism. -/
def dilationAut (F : ZFrame d R) (X : TwObj (intDatum F)) (i : Fin d) : AddAut X.M :=
  AddEquiv.ofBijective (X.dilation i) (dilation_bijective F X i)

/-- Paper: Complete Lemma A.7.4.2, p. 582. Characterizing lemma: `dilationAut` is the dilation `Gᵢ = 1 + hTᵢDᵢ`. -/
theorem dilationAut_apply (F : ZFrame d R) (X : TwObj (intDatum F)) (i : Fin d) (v : X.M) :
    dilationAut F X i v = X.dilation i v :=
  AddEquiv.ofBijective_apply _ _ v

/-! ### Proposition 7.4.3: monomial changes of torus coordinates -/

/-- Paper: Complete Proposition A.7.4.3, p. 582. Two systems of unit étale coordinates related by a monomial
change `Yⱼ = ∏ᵢ Tᵢ^{aⱼᵢ}`, `A = (aⱼᵢ) ∈ GL_d(ℤ)`. -/
@[expose] def MonomialRel (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) : Prop :=
  ∀ j, F'.x (MvPolynomial.X j) =
    ((∏ i, (hT i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) : Rˣ) : R)

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. The operator `G'ₖ = ∏ᵢ Gᵢ^{uᵢₖ}`, `U = A⁻¹`, on an object
for the coordinates `T` (negative exponents use the inverses of Lemma 7.4.2). Mathlib writes the group
`AddAut M` of additive automorphisms additively, so the product is a sum of `ℤ`-multiples. -/
@[expose] def monomialDilation (F : ZFrame d R) (A : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (X : TwObj (intDatum F)) (k : Fin d) : AddAut X.M :=
  ((List.finRange d).map fun i ↦
    (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F X i).sum

section Sec7e1MonomialHelpers

private theorem sec7e1_q_isUnit (R : Type) [CommRing R] :
    IsUnit (algebraMap S Ah(R) Polynomial.X) := by
  have hmap : (hIdeal(S ⊗[ℤ] R)).map (algebraMap (S ⊗[ℤ] R) Ah(R)) = hIdeal(Ah(R)) := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have hc : IsAdicComplete (hIdeal(Ah(R))) Ah(R) := by
    rw [← hmap, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hcj : algebraMap S Ah(R) h ∈ Ring.jacobson Ah(R) :=
    IsAdicComplete.le_jacobson (hIdeal(Ah(R))) (Ideal.mem_span_singleton_self _)
  have hq1 : algebraMap S Ah(R) Polynomial.X = algebraMap S Ah(R) h + 1 := by
    have : (Polynomial.X : S) = h + 1 := by simp only [h, sub_add_cancel]
    rw [this, map_add, map_one]
  rw [hq1]
  have h1 := Ring.mem_jacobson_iff.mp hcj 1
  rwa [mul_one] at h1

private theorem sec7e1_algEquiv_qUnit_zpow {R : Type} [CommRing R]
    (σ : Ah(R) ≃ₐ[S] Ah(R)) (z : ℤ) :
    σ ((((sec7e1_q_isUnit R).unit ^ z : (Ah(R))ˣ) : Ah(R))) =
      (((sec7e1_q_isUnit R).unit ^ z : (Ah(R))ˣ) : Ah(R)) := by
  have h1 : Units.map σ.toMonoidHom (sec7e1_q_isUnit R).unit = (sec7e1_q_isUnit R).unit := by
    apply Units.ext
    change σ ((sec7e1_q_isUnit R).unit : Ah(R)) = ((sec7e1_q_isUnit R).unit : Ah(R))
    rw [(sec7e1_q_isUnit R).unit_spec]
    exact σ.commutes Polynomial.X
  have hz : Units.map σ.toMonoidHom ((sec7e1_q_isUnit R).unit ^ z) =
      (sec7e1_q_isUnit R).unit ^ z := by
    rw [map_zpow, h1]
  exact congrArg Units.val hz

private theorem sec7e1_shift_bijective {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) : Function.Bijective (F.lift.shift i) := by
  have heq : ⇑(F.lift.shift i) = ⇑((Masullo.ADII.Scholze.QConnection.unit F).dilation i) := by
    funext x
    change F.lift.shift i x =
      x + (algebraMap S Ah(R) h * F.lift.t i) * F.lift.partialOp i x
    exact eq_add_of_sub_eq' (F.lift.partial_difference i x).symm
  rw [heq]
  exact (Masullo.ADII.Scholze.QConnection.unit F).dilation_bijective i

private def sec7e1_shiftEquiv {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (i : Fin d) :
    Ah(R) ≃ₐ[S] Ah(R) :=
  AlgEquiv.ofBijective (F.lift.shift i) (sec7e1_shift_bijective F i)

private theorem sec7e1_shiftEquiv_apply {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i : Fin d) (x : Ah(R)) : sec7e1_shiftEquiv F i x = F.lift.shift i x := rfl

private theorem sec7e1_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (a : G) (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, zpow_zero]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

private theorem sec7e1_prod_zpow {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (f : ι → G) (n : ℤ) : (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, (f i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_zpow]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]

private theorem sec7e1_shiftEquiv_zpow_t {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (i j : Fin d) (z : ℤ) :
    ((sec7e1_shiftEquiv F i) ^ z) (F.lift.t j) =
      ((((sec7e1_q_isUnit R).unit ^ (if j = i then z else 0) : (Ah(R))ˣ) : Ah(R))) *
        F.lift.t j := by
  let qU := (sec7e1_q_isUnit R).unit
  have hqU : (qU : Ah(R)) = algebraMap S Ah(R) Polynomial.X := (sec7e1_q_isUnit R).unit_spec
  have hstep : ∀ (e : ℤ),
      sec7e1_shiftEquiv F i ((((qU ^ e : (Ah(R))ˣ) : Ah(R))) * F.lift.t j) =
        (((qU ^ (e + if j = i then (1 : ℤ) else 0) : (Ah(R))ˣ) : Ah(R))) * F.lift.t j := by
    intro e
    rw [map_mul, sec7e1_algEquiv_qUnit_zpow, sec7e1_shiftEquiv_apply, F.lift.shift_t]
    split_ifs with hji
    · rw [zpow_add, zpow_one, Units.val_mul, hqU, mul_assoc]
    · rw [add_zero]
  have hinv : (sec7e1_shiftEquiv F i)⁻¹ (F.lift.t j) =
      (((qU ^ (if j = i then (-1 : ℤ) else 0) : (Ah(R))ˣ) : Ah(R))) * F.lift.t j := by
    apply (sec7e1_shiftEquiv F i).injective
    have h1 : sec7e1_shiftEquiv F i ((sec7e1_shiftEquiv F i)⁻¹ (F.lift.t j)) = F.lift.t j :=
      (sec7e1_shiftEquiv F i).apply_symm_apply _
    rw [h1, hstep]
    split_ifs <;> simp only [neg_add_cancel, add_zero, zpow_zero, Units.val_one, one_mul]
  induction z using Int.induction_on with
  | zero => simp only [ite_self, zpow_zero, Units.val_one, one_mul]; rfl
  | succ n ih =>
    have hmul : (sec7e1_shiftEquiv F i) ^ ((n : ℤ) + 1) =
        sec7e1_shiftEquiv F i * (sec7e1_shiftEquiv F i) ^ (n : ℤ) := by
      rw [add_comm, zpow_add, zpow_one]
    change ((sec7e1_shiftEquiv F i) ^ ((n : ℤ) + 1)) (F.lift.t j) = _
    rw [hmul]
    change sec7e1_shiftEquiv F i (((sec7e1_shiftEquiv F i) ^ (n : ℤ)) (F.lift.t j)) = _
    rw [ih, hstep]
    split_ifs
    · rfl
    · rw [add_zero]
  | pred n ih =>
    have hmul : (sec7e1_shiftEquiv F i) ^ (-(n : ℤ) - 1) =
        (sec7e1_shiftEquiv F i)⁻¹ * (sec7e1_shiftEquiv F i) ^ (-(n : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    change ((sec7e1_shiftEquiv F i) ^ (-(n : ℤ) - 1)) (F.lift.t j) = _
    rw [hmul]
    change (sec7e1_shiftEquiv F i)⁻¹ (((sec7e1_shiftEquiv F i) ^ (-(n : ℤ))) (F.lift.t j)) = _
    rw [ih, map_mul, sec7e1_algEquiv_qUnit_zpow, hinv, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    split_ifs
    · rw [sub_eq_add_neg]
    · rw [add_zero]

private theorem sec7e1_listProd_shiftEquiv_t {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (u : Fin d → ℤ) (l : List (Fin d)) (j : Fin d) :
    ((l.map fun i ↦ (sec7e1_shiftEquiv F i) ^ (u i)).prod) (F.lift.t j) =
      ((((sec7e1_q_isUnit R).unit ^ ((l.map fun i ↦ if j = i then u i else 0).sum) :
        (Ah(R))ˣ) : Ah(R))) * F.lift.t j := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, zpow_zero, Units.val_one,
      one_mul]; rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change ((sec7e1_shiftEquiv F a) ^ (u a))
      (((tl.map fun i ↦ (sec7e1_shiftEquiv F i) ^ (u i)).prod) (F.lift.t j)) = _
    rw [ih, map_mul, sec7e1_algEquiv_qUnit_zpow, sec7e1_shiftEquiv_zpow_t, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, add_comm]

private theorem sec7e1_listSum_finRange_ite {d : ℕ} (u : Fin d → ℤ) (j : Fin d) :
    ((List.finRange d).map fun i ↦ if j = i then u i else 0).sum = u j := by
  have h1 : ((List.finRange d).map fun i ↦ if j = i then u i else 0).sum =
      ∑ i ∈ (List.finRange d).toFinset, (if j = i then u i else 0) :=
    (List.sum_toFinset _ (List.nodup_finRange d)).symm
  rw [h1]
  have h2 : (List.finRange d).toFinset = Finset.univ := by
    ext i; simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [h2, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]

private def sec7e1_monomialShift {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (k : Fin d) : Ah(R) ≃ₐ[S] Ah(R) :=
  ((List.finRange d).map fun i ↦
    (sec7e1_shiftEquiv F i) ^
      (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k)).prod

private theorem sec7e1_evalOne_fixed_zpow {R : Type} [CommRing R]
    (σ : Ah(R) ≃ₐ[S] Ah(R))
    (hσ : ∀ x, AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (σ x) = AdicCompletion.evalOneₐ _ x)
    (z : ℤ) (x : Ah(R)) :
    AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) ((σ ^ z) x) = AdicCompletion.evalOneₐ _ x := by
  have hinv : ∀ y, AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (σ⁻¹ y) =
      AdicCompletion.evalOneₐ _ y := by
    intro y
    rw [← hσ (σ⁻¹ y)]
    exact congrArg (AdicCompletion.evalOneₐ _) (σ.apply_symm_apply y)
  induction z using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih =>
    have hmul : σ ^ ((n : ℤ) + 1) = σ * σ ^ (n : ℤ) := by rw [add_comm, zpow_add, zpow_one]
    rw [hmul]
    exact (hσ _).trans (ih x)
  | pred n ih =>
    have hmul : σ ^ (-(n : ℤ) - 1) = σ⁻¹ * σ ^ (-(n : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    rw [hmul]
    exact (hinv _).trans (ih x)

private theorem sec7e1_monomialShift_mod_h {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (k : Fin d) (x : Ah(R)) :
    AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (sec7e1_monomialShift F A k x) =
      AdicCompletion.evalOneₐ _ x := by
  have hlist : ∀ (l : List (Ah(R) ≃ₐ[S] Ah(R))),
      (∀ σ ∈ l, ∀ y, AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (σ y) =
        AdicCompletion.evalOneₐ _ y) →
      ∀ y, AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] R)) (l.prod y) =
        AdicCompletion.evalOneₐ _ y := by
    intro l hl
    induction l with
    | nil => intro y; rfl
    | cons a tl ih =>
      intro y
      rw [List.prod_cons]
      exact (hl a List.mem_cons_self _).trans
        (ih (fun σ hσ ↦ hl σ (List.mem_cons_of_mem a hσ)) y)
  apply hlist
  intro σ hσ y
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hσ
  exact sec7e1_evalOne_fixed_zpow (sec7e1_shiftEquiv F i) (F.lift.shift_mod_h i) _ y

private theorem sec7e1_monomialShift_eq {d : ℕ} {R : Type} [CommRing R]
    (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) (k : Fin d) :
    (sec7e1_monomialShift F A k).toAlgHom = F'.lift.shift k := by
  let σ := sec7e1_monomialShift F A k
  apply (F'.lift.exists_shift k).unique
  · refine ⟨fun j ↦ ?_, sec7e1_monomialShift_mod_h F A k⟩
    let qU := (sec7e1_q_isUnit R).unit
    let tU : Fin d → (Ah(R))ˣ := fun i ↦ (sec7e1_t_isUnit F (hT i)).unit
    have ht' : F'.lift.t j =
        ((∏ i, (tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) : (Ah(R))ˣ) : Ah(R)) := by
      rw [← sec7e1_constMap_x F' j, hA j]
      have hmap : ∀ i, Units.map (sec7e1_constMap R).toMonoidHom (hT i).unit = tU i := by
        intro i
        apply Units.ext
        change sec7e1_constMap R (F.x (MvPolynomial.X i)) = F.lift.t i
        exact sec7e1_constMap_x F i
      have hprod : Units.map (sec7e1_constMap R).toMonoidHom
          (∏ i, (hT i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i)) =
          ∏ i, (tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow, hmap i]
      exact congrArg Units.val hprod
    have hσ_t : ∀ i, Units.map σ.toMonoidHom (tU i) =
        qU ^ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) *
          tU i := by
      intro i
      apply Units.ext
      change ((List.finRange d).map fun m ↦
        (sec7e1_shiftEquiv F m) ^
          (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
            Matrix (Fin d) (Fin d) ℤ) m k)).prod (F.lift.t i) = _
      rw [sec7e1_listProd_shiftEquiv_t, sec7e1_listSum_finRange_ite]
      rfl
    have hσ_prod : Units.map σ.toMonoidHom
        (∏ i, (tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i)) =
        qU ^ (if j = k then (1 : ℤ) else 0) *
          ∏ i, (tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) := by
      rw [map_prod]
      have h1 : ∏ i, Units.map σ.toMonoidHom
          ((tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i)) =
          (∏ i, qU ^ (((A : Matrix (Fin d) (Fin d) ℤ) j i) *
            (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k))) *
          ∏ i, (tU i) ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow, hσ_t i, mul_zpow, ← zpow_mul, mul_comm (((A⁻¹ :
          Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k)]
      rw [h1, sec7e1_zpow_sum]
      have hmat : ∑ i : Fin d, ((A : Matrix (Fin d) (Fin d) ℤ) j i) *
          (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) =
          if j = k then 1 else 0 := by
        rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]
      rw [hmat]
    change σ (F'.lift.t j) = _
    rw [ht']
    have hval := congrArg Units.val hσ_prod
    change σ _ = _ at hval
    rw [hval, Units.val_mul]
    split_ifs
    · rw [zpow_one, (sec7e1_q_isUnit R).unit_spec]
    · rw [zpow_zero, Units.val_one, one_mul]
  · exact ⟨F'.lift.shift_t k, F'.lift.shift_mod_h k⟩

private def sec7e1_IsSemilinear {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] (σ : Ah(R) ≃ₐ[S] Ah(R)) (e : AddAut M) : Prop :=
  ∀ (b : Ah(R)) (v : M), e (b • v) = σ b • e v

private theorem sec7e1_isSemilinear_zero {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] : sec7e1_IsSemilinear (R := R) (M := M) 1 0 :=
  fun _ _ ↦ rfl

private theorem sec7e1_isSemilinear_add {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] {σ₁ σ₂ : Ah(R) ≃ₐ[S] Ah(R)} {e₁ e₂ : AddAut M}
    (h₁ : sec7e1_IsSemilinear σ₁ e₁) (h₂ : sec7e1_IsSemilinear σ₂ e₂) :
    sec7e1_IsSemilinear (σ₁ * σ₂) (e₁ + e₂) := by
  intro b v
  rw [AddAut.add_apply, h₂, h₁, AddAut.add_apply]
  rfl

private theorem sec7e1_isSemilinear_neg {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] {σ : Ah(R) ≃ₐ[S] Ah(R)} {e : AddAut M}
    (hσ : sec7e1_IsSemilinear σ e) : sec7e1_IsSemilinear σ⁻¹ (-e) := by
  intro b v
  apply e.injective
  have he1 : e ((-e) (b • v)) = b • v := e.apply_symm_apply _
  have he2 : e ((-e) v) = v := e.apply_symm_apply _
  have hσ1 : σ (σ⁻¹ b) = b := σ.apply_symm_apply b
  rw [he1, hσ, hσ1, he2]

private theorem sec7e1_isSemilinear_zsmul {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] {σ : Ah(R) ≃ₐ[S] Ah(R)} {e : AddAut M}
    (hσ : sec7e1_IsSemilinear σ e) (z : ℤ) : sec7e1_IsSemilinear (σ ^ z) (z • e) := by
  induction z using Int.induction_on with
  | zero => rw [zpow_zero, zero_zsmul]; exact sec7e1_isSemilinear_zero
  | succ n ih =>
    rw [zpow_add, zpow_one, add_zsmul, one_zsmul]
    exact sec7e1_isSemilinear_add ih hσ
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, add_zsmul, neg_one_zsmul]
    exact sec7e1_isSemilinear_add ih (sec7e1_isSemilinear_neg hσ)

private theorem sec7e1_isSemilinear_listSum {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] {α : Type*} (l : List α) (f : α → Ah(R) ≃ₐ[S] Ah(R)) (g : α → AddAut M)
    (hfg : ∀ a ∈ l, sec7e1_IsSemilinear (f a) (g a)) :
    sec7e1_IsSemilinear (l.map f).prod (l.map g).sum := by
  induction l with
  | nil => exact sec7e1_isSemilinear_zero
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact sec7e1_isSemilinear_add (hfg a List.mem_cons_self)
      (ih fun b hb ↦ hfg b (List.mem_cons_of_mem a hb))

private theorem sec7e1_addAut_comm_zsmul {G : Type*} [AddGroup G] {a b : G}
    (hab : a + b = b + a) (m n : ℤ) : m • a + n • b = n • b + m • a := by
  have h1 : ∀ (k : ℤ) (x y : G), x + y = y + x → k • x + y = y + k • x := by
    intro k x y hxy
    have hneg : (-x) + y = y + (-x) := by
      calc (-x) + y = (-x) + (y + x) + (-x) := by rw [add_assoc, add_neg_cancel_right]
        _ = (-x) + (x + y) + (-x) := by rw [hxy]
        _ = y + (-x) := by rw [← add_assoc, neg_add_cancel, zero_add]
    induction k using Int.induction_on with
    | zero => rw [zero_zsmul, zero_add, add_zero]
    | succ r ih => rw [add_zsmul, one_zsmul, add_assoc, hxy, ← add_assoc, ih, add_assoc]
    | pred r ih =>
      rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_assoc, hneg, ← add_assoc, ih, add_assoc]
  exact h1 m a (n • b) (h1 n b a hab.symm).symm

private theorem sec7e1_listSum_comm {G : Type*} [AddGroup G] {l₁ l₂ : List G}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x + y = y + x) : l₁.sum + l₂.sum = l₂.sum + l₁.sum := by
  induction l₁ with
  | nil => rw [List.sum_nil, zero_add, add_zero]
  | cons a tl ih =>
    rw [List.sum_cons, add_assoc, ih (fun x hx y hy ↦ h x (List.mem_cons_of_mem a hx) y hy),
      ← add_assoc]
    have ha : a + l₂.sum = l₂.sum + a := by
      have ha' := h a List.mem_cons_self
      clear h ih
      induction l₂ with
      | nil => rw [List.sum_nil, add_zero, zero_add]
      | cons b tb ihb =>
        rw [List.sum_cons, ← add_assoc, ha' b List.mem_cons_self, add_assoc,
          ihb (fun y hy ↦ ha' y (List.mem_cons_of_mem b hy)), ← add_assoc]
    rw [ha, add_assoc]

private theorem sec7e1_reduce_mem_subgroup {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module Ah(R) M] :
    ∃ H : AddSubgroup (AddAut M), ∀ e : AddAut M,
      e ∈ H ↔ ∀ v : M, ∃ w : M, e v - v = algebraMap S Ah(R) h • w := by
  refine ⟨{
    carrier := {e : AddAut M | ∀ v : M, ∃ w : M, e v - v = algebraMap S Ah(R) h • w}
    zero_mem' := fun v ↦ ⟨0, by rw [AddAut.zero_apply, sub_self, smul_zero]⟩
    add_mem' := fun {e₁ e₂} h₁ h₂ v ↦ by
      obtain ⟨w₁, hw₁⟩ := h₁ (e₂ v)
      obtain ⟨w₂, hw₂⟩ := h₂ v
      refine ⟨w₁ + w₂, ?_⟩
      rw [AddAut.add_apply, smul_add, ← hw₁, ← hw₂]; abel
    neg_mem' := fun {e} he v ↦ by
      obtain ⟨w, hw⟩ := he (e.symm v)
      refine ⟨-w, ?_⟩
      rw [AddAut.neg_apply, smul_neg, ← hw, e.apply_symm_apply]; abel }, fun _ ↦ Iff.rfl⟩

private theorem sec7e1_intertwine_subgroup {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) :
    ∃ H : AddSubgroup (AddAut M × AddAut N), ∀ p : AddAut M × AddAut N,
      p ∈ H ↔ ∀ v : M, f (p.1 v) = p.2 (f v) := by
  refine ⟨{
    carrier := {p : AddAut M × AddAut N | ∀ v : M, f (p.1 v) = p.2 (f v)}
    zero_mem' := fun _ ↦ rfl
    add_mem' := fun {p₁ p₂} h₁ h₂ v ↦ by
      change f ((p₁.1 + p₂.1) v) = (p₁.2 + p₂.2) (f v)
      rw [AddAut.add_apply, AddAut.add_apply, h₁, h₂]
    neg_mem' := fun {p} hp v ↦ by
      change f ((-p.1) v) = (-p.2) (f v)
      rw [AddAut.neg_apply, AddAut.neg_apply]
      apply p.2.injective
      rw [p.2.apply_symm_apply, ← hp, p.1.apply_symm_apply] }, fun _ ↦ Iff.rfl⟩

private theorem sec7e1_monomialDilation_intertwine {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) {X Y : TwObj (intDatum F)} (u : X ⟶ Y)
    (k : Fin d) (v : X.M) :
    u.f (monomialDilation F A X k v) = monomialDilation F A Y k (u.f v) := by
  obtain ⟨H, hH⟩ := sec7e1_intertwine_subgroup u.f.toAddMonoidHom
  have hgen : ∀ i : Fin d, (dilationAut F X i, dilationAut F Y i) ∈ H := by
    intro i
    rw [hH]
    intro w
    change u.f (dilationAut F X i w) = dilationAut F Y i (u.f w)
    rw [dilationAut_apply, dilationAut_apply]
    change u.f (w + (algebraMap S Ah(R) h * F.lift.t i) • X.conn.D i w) =
      u.f w + (algebraMap S Ah(R) h * F.lift.t i) • Y.conn.D i (u.f w)
    rw [map_add, map_smul, u.horizontal]
  have hmem : ∀ l : List (Fin d),
      (((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F X i).sum),
       ((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F Y i).sum)) ∈ H := by
    intro l
    induction l with
    | nil => exact H.zero_mem
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact H.add_mem (H.zsmul_mem (hgen a) _) ih
  exact (hH _).mp (hmem (List.finRange d)) v

end Sec7e1MonomialHelpers

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582 ("The operators `G'ₖ` commute and are the identity
modulo `h`. Thus `D'ₖ = (G'ₖ − 1)/(hYₖ)` gives a connection in the new étale coordinates"; the scalar
identity `(∏ᵢ γᵢ^{uᵢₖ})(Yⱼ) = q^{δⱼₖ}Yⱼ` identifies the scalings by formal étaleness). There is a flat
`q`-connection `D'` for the coordinates `Y` on the same module with `hYₖ D'ₖ = G'ₖ − 1`. -/
theorem exists_monomialConn (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (_hA : MonomialRel F F' hT A) (X : TwObj (intDatum F)) :
    ∃ C : TwConn (intDatum F') X.M,
      ∀ k v, (intDatum F').c k • C.D k v = monomialDilation F A X k v - v := by
  have hT' : ∀ j, IsUnit (F'.x (MvPolynomial.X j)) := fun j ↦ by
    rw [_hA j]; exact Units.isUnit _
  have : Module.Finite Ah(R) X.M := X.finite
  have : Module.Projective Ah(R) X.M := X.projective
  obtain ⟨e, he⟩ := torus_scaling F' hT' X.M
  have hsemi : ∀ k b v, monomialDilation F A X k (b • v) =
      F'.lift.shift k b • monomialDilation F A X k v := by
    intro k b v
    have h1 := sec7e1_isSemilinear_listSum (List.finRange d)
      (fun i ↦ (sec7e1_shiftEquiv F i) ^
        (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k))
      (fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) •
        dilationAut F X i)
      (fun i _ ↦ sec7e1_isSemilinear_zsmul (fun c w ↦ by
        rw [dilationAut_apply, dilationAut_apply]
        exact (sec7e1_toQConn F X.conn).dilation_smul i c w) _)
      b v
    change ((List.finRange d).map fun i ↦
      (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) •
        dilationAut F X i).sum (b • v) = _
    rw [h1]
    have hshift := sec7e1_monomialShift_eq F F' hT A _hA k
    exact congrArg (· • _) (AlgHom.congr_fun hshift b)
  have hcomm : ∀ k₁ k₂ v,
      monomialDilation F A X k₁ (monomialDilation F A X k₂ v) =
        monomialDilation F A X k₂ (monomialDilation F A X k₁ v) := by
    intro k₁ k₂ v
    have hpair : monomialDilation F A X k₁ + monomialDilation F A X k₂ =
        monomialDilation F A X k₂ + monomialDilation F A X k₁ := by
      apply sec7e1_listSum_comm
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      apply sec7e1_addAut_comm_zsmul
      ext w
      rw [AddAut.add_apply, AddAut.add_apply, dilationAut_apply, dilationAut_apply,
        dilationAut_apply, dilationAut_apply]
      exact sec7e1_dilation_comm F X.conn i j w
    exact congrArg (fun g : AddAut X.M ↦ g v) hpair
  have hred : ∀ k v, ∃ w, monomialDilation F A X k v - v = algebraMap S Ah(R) h • w := by
    obtain ⟨H, hH⟩ := sec7e1_reduce_mem_subgroup (R := R) (M := X.M)
    have hgen : ∀ i, dilationAut F X i ∈ H := fun i ↦ (hH _).mpr fun v ↦
      ⟨F.lift.t i • X.conn.D i v, by
        rw [dilationAut_apply]
        change (v + (algebraMap S Ah(R) h * F.lift.t i) • X.conn.D i v) - v = _
        rw [add_sub_cancel_left, mul_smul]⟩
    intro k
    apply (hH _).mp
    have hsum : ∀ l : List (Fin d),
        ((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F X i).sum) ∈ H := by
      intro l
      induction l with
      | nil => exact H.zero_mem
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons]
        exact H.add_mem (H.zsmul_mem (hgen a) _) ih
    exact hsum (List.finRange d)
  let Sc : IntScaling F' X.M := ⟨monomialDilation F A X, hsemi, hcomm, hred⟩
  refine ⟨e.symm Sc, fun k v ↦ ?_⟩
  have hspec := he (e.symm Sc) k v
  rw [e.apply_symm_apply] at hspec
  change (algebraMap S Ah(R) h * F'.lift.t k) • (e.symm Sc).D k v = Sc.G k v - v
  exact eq_sub_of_add_eq' hspec.symm

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. The connection `D'ₖ = (G'ₖ − 1)/(hYₖ)` (unique, since
`hYₖ` is a nonzerodivisor on a projective module). -/
def monomialConn (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) (X : TwObj (intDatum F)) :
    TwConn (intDatum F') X.M :=
  (exists_monomialConn F F' hT A hA X).choose

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582. Characterizing identity `hYₖ D'ₖ = G'ₖ − 1`. -/
theorem monomialConn_spec (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) (X : TwObj (intDatum F))
    (k : Fin d) (v : X.M) :
    (intDatum F').c k • (monomialConn F F' hT A hA X).D k v = monomialDilation F A X k v - v :=
  (exists_monomialConn F F' hT A hA X).choose_spec k v

/-- Paper: Complete proof of Proposition A.7.4.3, p. 582 ("On morphisms use the same `B`-linear map"). A horizontal
map commutes with the `Gᵢ`, hence with the `D'ₖ`. -/
theorem monomialConn_horizontal (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A)
    {X Y : TwObj (intDatum F)} (u : X ⟶ Y) (k : Fin d) (v : X.M) :
    u.f ((monomialConn F F' hT A hA X).D k v) = (monomialConn F F' hT A hA Y).D k (u.f v) := by
  apply sec7e1_ht_cancel_proj F' Y.projective k
  change (intDatum F').c k • u.f ((monomialConn F F' hT A hA X).D k v) =
    (intDatum F').c k • (monomialConn F F' hT A hA Y).D k (u.f v)
  rw [← map_smul, monomialConn_spec, monomialConn_spec, map_sub,
    sec7e1_monomialDilation_intertwine F A u k v]

/-- Paper: Complete Proposition A.7.4.3, p. 582. The change-of-coordinates functor for a monomial change: the
identity on modules and linear maps. -/
@[expose] def monomialFunctor (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) :
    TwObj (intDatum F) ⥤ TwObj (intDatum F') :=
  TwObj.relabel (monomialConn F F' hT A hA) (monomialConn_horizontal F F' hT A hA)

/-- Paper: Complete Proposition A.7.4.3, p. 582 ("Suppose that `Y = (Y₁, …, Y_d)` is obtained by a monomial
change"; the proof constructs `Y` for every `A`). For unit étale coordinates `T` and every
`A ∈ GL_d(ℤ)`, the monomials `Yⱼ = ∏ᵢ Tᵢ^{aⱼᵢ}` are again (unit) étale coordinates. -/
theorem monomial_exists (F : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    ∃ F' : ZFrame d R, MonomialRel F F' hT A ∧ ∀ j, IsUnit (F'.x (MvPolynomial.X j)) := by
  let P := MvPolynomial (Fin d) ℤ
  let s : P := ∏ i : Fin d, MvPolynomial.X i
  let L := Localization.Away s
  have hPL_etale : (algebraMap P L).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway s)
  have hsL : IsUnit (algebraMap P L s) := IsLocalization.Away.algebraMap_isUnit s
  have hxL : ∀ i : Fin d, IsUnit (algebraMap P L (MvPolynomial.X i)) := fun i ↦ by
    have h := hsL
    change IsUnit (algebraMap P L (∏ k : Fin d, MvPolynomial.X k)) at h
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at h
    exact isUnit_of_mul_isUnit_left h
  let gB : Matrix.GeneralLinearGroup (Fin d) ℤ → (P →ₐ[ℤ] L) := fun B ↦
    MvPolynomial.aeval fun j ↦
      ((∏ i : Fin d, (hxL i).unit ^ ((B : Matrix (Fin d) (Fin d) ℤ) j i) : Lˣ) : L)
  have hprod_unit : ∀ {M : Type} [CommMonoid M] (t : Finset (Fin d)) (f : Fin d → M),
      (∀ i ∈ t, IsUnit (f i)) → IsUnit (∏ i ∈ t, f i) := by
    intro M _ t f hf
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact isUnit_one
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a u)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hgBs : ∀ B, IsUnit (gB B s) := fun B ↦ by
    change IsUnit (gB B (∏ j : Fin d, MvPolynomial.X j))
    rw [map_prod]
    exact hprod_unit Finset.univ (fun j ↦ gB B (MvPolynomial.X j)) fun j _ ↦ by
      dsimp only [gB]
      rw [MvPolynomial.aeval_X]
      exact Units.isUnit _
  have hgB_sub : ∀ B (y : Submonoid.powers s), IsUnit ((gB B).toRingHom y) := by
    rintro B ⟨_, n, rfl⟩
    rw [map_pow]
    exact (hgBs B).pow n
  let α : Matrix.GeneralLinearGroup (Fin d) ℤ → (L →+* L) :=
    fun B ↦ IsLocalization.lift (hgB_sub B)
  have hα_eq : ∀ B (p : P), α B (algebraMap P L p) = gB B p :=
    fun B p ↦ IsLocalization.lift_eq (hgB_sub B) p
  have hα_unit : ∀ B (k : Fin d),
      Units.map (α B : L →* L) (hxL k).unit =
        ∏ i : Fin d, (hxL i).unit ^ ((B : Matrix (Fin d) (Fin d) ℤ) k i) := by
    intro B k
    apply Units.ext
    change α B ((hxL k).unit : L) = _
    rw [(hxL k).unit_spec, hα_eq B (MvPolynomial.X k)]
    dsimp only [gB]
    rw [MvPolynomial.aeval_X]
  have hα_comp : ∀ B₁ B₂, (α B₁).comp (α B₂) = α (B₂ * B₁) := by
    intro B₁ B₂
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) a]
      simp only [map_intCast]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        hα_eq B₂ (MvPolynomial.X j), hα_eq (B₂ * B₁) (MvPolynomial.X j)]
      dsimp only [gB]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have hmap : α B₁ ((∏ k : Fin d, (hxL k).unit ^ ((B₂ : Matrix (Fin d) (Fin d) ℤ) j k) : Lˣ) : L) =
          ((Units.map (α B₁ : L →* L)
            (∏ k : Fin d, (hxL k).unit ^ ((B₂ : Matrix (Fin d) (Fin d) ℤ) j k)) : Lˣ) : L) := rfl
      rw [hmap]
      apply congrArg Units.val
      calc Units.map (α B₁ : L →* L)
              (∏ k : Fin d, (hxL k).unit ^ ((B₂ : Matrix (Fin d) (Fin d) ℤ) j k))
          = ∏ k : Fin d, (Units.map (α B₁ : L →* L) (hxL k).unit) ^
              ((B₂ : Matrix (Fin d) (Fin d) ℤ) j k) := by
            rw [map_prod]
            refine Finset.prod_congr rfl fun k _ ↦ map_zpow _ _ _
        _ = ∏ k : Fin d, (∏ i : Fin d, (hxL i).unit ^ ((B₁ : Matrix (Fin d) (Fin d) ℤ) k i)) ^
              ((B₂ : Matrix (Fin d) (Fin d) ℤ) j k) := by
            refine Finset.prod_congr rfl fun k _ ↦ by rw [hα_unit B₁ k]
        _ = ∏ k : Fin d, ∏ i : Fin d, (hxL i).unit ^
              (((B₂ : Matrix (Fin d) (Fin d) ℤ) j k) * ((B₁ : Matrix (Fin d) (Fin d) ℤ) k i)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [sec7e1_prod_zpow]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← zpow_mul, mul_comm]
        _ = ∏ i : Fin d, ∏ k : Fin d, (hxL i).unit ^
              (((B₂ : Matrix (Fin d) (Fin d) ℤ) j k) * ((B₁ : Matrix (Fin d) (Fin d) ℤ) k i)) :=
            Finset.prod_comm
        _ = ∏ i : Fin d, (hxL i).unit ^
              (((B₂ * B₁ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
                Matrix (Fin d) (Fin d) ℤ) j i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [sec7e1_zpow_sum, Units.val_mul, Matrix.mul_apply]
  have hα_one : α 1 = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eq_intCast (MvPolynomial.C : ℤ →+* P) a]
      simp only [map_intCast]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, hα_eq 1 (MvPolynomial.X j)]
      dsimp only [gB]
      rw [MvPolynomial.aeval_X]
      have h1 : ∏ i : Fin d, (hxL i).unit ^ ((1 : Matrix (Fin d) (Fin d) ℤ) j i) = (hxL j).unit := by
        rw [Finset.prod_eq_single j]
        · rw [Matrix.one_apply, ite_eq_left rfl, zpow_one]
        · intro i _ hij
          rw [Matrix.one_apply, ite_eq_right (Ne.symm hij), zpow_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      change ((∏ i : Fin d, (hxL i).unit ^ ((1 : Matrix (Fin d) (Fin d) ℤ) j i) : Lˣ) : L) = _
      rw [h1, (hxL j).unit_spec]
  have hα_bij : Function.Bijective (α A) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨α A⁻¹, fun l ↦ ?_, fun l ↦ ?_⟩
    · have hc := hα_comp A⁻¹ A
      rw [mul_inv_cancel, hα_one] at hc
      exact RingHom.congr_fun hc l
    · have hc := hα_comp A A⁻¹
      rw [inv_mul_cancel, hα_one] at hc
      exact RingHom.congr_fun hc l
  have hα_etale : (α A).Etale := RingHom.Etale.of_bijective hα_bij
  have hFx_sub : ∀ y : Submonoid.powers s, IsUnit (F.x.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    change IsUnit (F.x (∏ i : Fin d, MvPolynomial.X i))
    rw [map_prod]
    exact hprod_unit Finset.univ (fun i ↦ F.x (MvPolynomial.X i)) fun i _ ↦ hT i
  let φ : L →+* R := IsLocalization.lift hFx_sub
  have hφ_eq : ∀ p : P, φ (algebraMap P L p) = F.x p := IsLocalization.lift_eq hFx_sub
  have hφ_etale : φ.Etale := by
    let : Algebra P R := F.x.toRingHom.toAlgebra
    let : Algebra L R := φ.toAlgebra
    have : IsScalarTower P L R := IsScalarTower.of_algebraMap_eq fun p ↦ (hφ_eq p).symm
    have hbase : (algebraMap L (L ⊗[P] R)).Etale :=
      RingHom.Etale.isStableUnderBaseChange.tensorProduct L F.etale
    let fwd : L ⊗[P] R →ₐ[P] R :=
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom P L R) (AlgHom.id P R)
        (fun _ _ ↦ Commute.all _ _)
    let bwd : R →ₐ[P] L ⊗[P] R := Algebra.TensorProduct.includeRight
    have hright : Function.RightInverse bwd fwd := fun r ↦ by
      change fwd (1 ⊗ₜ[P] r) = r
      rw [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul]
    have hleft : Function.LeftInverse bwd fwd := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul l r =>
        obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hlp⟩ := IsLocalization.surj (Submonoid.powers s) l
        change l * algebraMap P L (s ^ n) = algebraMap P L p at hlp
        let u : Lˣ := (IsLocalization.map_units L (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)).unit
        have hu : (u : L) = algebraMap P L (s ^ n) :=
          (IsLocalization.map_units L (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)).unit_spec
        have hmul_eq : ((u : L) ⊗ₜ[P] (1 : R)) * bwd (fwd (l ⊗ₜ[P] r)) =
            ((u : L) ⊗ₜ[P] (1 : R)) * (l ⊗ₜ[P] r) := by
          have hbf : bwd (fwd (l ⊗ₜ[P] r)) = (1 : L) ⊗ₜ[P] (φ l * r) := by
            change (1 : L) ⊗ₜ[P] fwd (l ⊗ₜ[P] r) = _
            rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
            rfl
          rw [hbf, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, one_mul, mul_comm (u : L) l, hu, hlp]
          have h1 : algebraMap P L (s ^ n) ⊗ₜ[P] (φ l * r) =
              (1 : L) ⊗ₜ[P] (algebraMap P R (s ^ n) * (φ l * r)) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
              Algebra.smul_def]
          have h2 : algebraMap P L p ⊗ₜ[P] r =
              (1 : L) ⊗ₜ[P] (algebraMap P R p * r) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
              Algebra.smul_def]
          rw [h1, h2]
          congr 1
          have hφsn : algebraMap P R (s ^ n) = φ (algebraMap P L (s ^ n)) := (hφ_eq (s ^ n)).symm
          have hφp : algebraMap P R p = φ (algebraMap P L p) := (hφ_eq p).symm
          rw [hφsn, hφp, ← mul_assoc, ← map_mul, mul_comm (algebraMap P L (s ^ n)) l, hlp]
        have hcancel := congrArg (fun t : L ⊗[P] R ↦ ((u⁻¹ : Lˣ) : L) ⊗ₜ[P] (1 : R) * t) hmul_eq
        rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Units.inv_mul] at hcancel
        have hone : (1 : L) ⊗ₜ[P] (1 : R) = (1 : L ⊗[P] R) := rfl
        rw [hone, one_mul, one_mul] at hcancel
        exact hcancel
    have hfwd_etale : fwd.toRingHom.Etale :=
      RingHom.Etale.of_bijective ⟨hleft.injective, hright.surjective⟩
    have hφ_fac : fwd.toRingHom.comp (algebraMap L (L ⊗[P] R)) = φ := by
      apply RingHom.ext
      intro l
      rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply]
      change fwd (l ⊗ₜ[P] 1) = φ l
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, mul_one]
      rfl
    exact hφ_fac ▸ RingHom.Etale.stableUnderComposition _ _ hbase hfwd_etale
  let x' : P →ₐ[ℤ] R := MvPolynomial.aeval fun j ↦
    ((∏ i : Fin d, (hT i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) : Rˣ) : R)
  have hx'_eq : φ.comp ((α A).comp (algebraMap P L)) = x'.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) a]
      simp only [map_intCast]
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, hα_eq A (MvPolynomial.X j)]
      change φ (gB A (MvPolynomial.X j)) = x' (MvPolynomial.X j)
      dsimp only [gB, x']
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have hmap : φ ((∏ i : Fin d, (hxL i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) : Lˣ) : L) =
          ((Units.map (φ : L →* R)
            (∏ i : Fin d, (hxL i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i)) : Rˣ) : R) := rfl
      rw [hmap]
      apply congrArg Units.val
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_zpow]
      congr 1
      apply Units.ext
      change φ ((hxL i).unit : L) = ((hT i).unit : R)
      rw [(hxL i).unit_spec, hφ_eq (MvPolynomial.X i), (hT i).unit_spec]
  have hx'_etale : x'.toRingHom.Etale :=
    hx'_eq ▸ RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ hPL_etale hα_etale) hφ_etale
  exact ⟨⟨x', hx'_etale⟩, fun j ↦ MvPolynomial.aeval_X _ j,
    fun j ↦ by change IsUnit (x' (MvPolynomial.X j)); rw [MvPolynomial.aeval_X]; exact Units.isUnit _⟩

/-- Paper: Complete Proposition A.7.4.3, p. 582 ("`Zₗ = ∏ⱼ Yⱼ^{bₗⱼ}` is the change by `BA`"). Monomial changes
compose. -/
theorem monomial_mul (F F' F'' : ZFrame d R)
    (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i))) (hT' : ∀ i, IsUnit (F'.x (MvPolynomial.X i)))
    (A A' : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    MonomialRel F F' hT A → MonomialRel F' F'' hT' A' → MonomialRel F F'' hT (A' * A) := by
  intro hA hA' l
  rw [hA' l]
  apply congrArg Units.val
  have hunit : ∀ j, (hT' j).unit = ∏ i, (hT i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i) := by
    intro j
    apply Units.ext
    rw [(hT' j).unit_spec, hA j]
  calc ∏ j, (hT' j).unit ^ ((A' : Matrix (Fin d) (Fin d) ℤ) l j)
      = ∏ j, (∏ i, (hT i).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j i)) ^
          ((A' : Matrix (Fin d) (Fin d) ℤ) l j) := by
        refine Finset.prod_congr rfl fun j _ ↦ by rw [hunit j]
    _ = ∏ j, ∏ i, (hT i).unit ^
          (((A' : Matrix (Fin d) (Fin d) ℤ) l j) * ((A : Matrix (Fin d) (Fin d) ℤ) j i)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [sec7e1_prod_zpow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ i, ∏ j, (hT i).unit ^
          (((A' : Matrix (Fin d) (Fin d) ℤ) l j) * ((A : Matrix (Fin d) (Fin d) ℤ) j i)) :=
        Finset.prod_comm
    _ = ∏ i, (hT i).unit ^ (((A' * A : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) l i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [sec7e1_zpow_sum, Units.val_mul, Matrix.mul_apply]

section Sec7e1ToricHelpers

private theorem sec7e1_relabel_eq {B : Type} [CommRing B] {d : ℕ} {T T' : TwistData B d}
    (C₁ C₂ : ∀ X : TwObj T, TwConn T' X.M)
    (hC₁ : ∀ {X Y : TwObj T} (u : X ⟶ Y) j v, u.f ((C₁ X).D j v) = (C₁ Y).D j (u.f v))
    (hC₂ : ∀ {X Y : TwObj T} (u : X ⟶ Y) j v, u.f ((C₂ X).D j v) = (C₂ Y).D j (u.f v))
    (heq : ∀ X, C₁ X = C₂ X) :
    TwObj.relabel C₁ hC₁ = TwObj.relabel C₂ hC₂ := by
  have hfun : C₁ = C₂ := funext heq
  subst hfun
  rfl

private theorem sec7e1_relabel_comp {B : Type} [CommRing B] {d : ℕ} {T₁ T₂ T₃ : TwistData B d}
    (C₁ : ∀ X : TwObj T₁, TwConn T₂ X.M)
    (hC₁ : ∀ {X Y : TwObj T₁} (u : X ⟶ Y) j v, u.f ((C₁ X).D j v) = (C₁ Y).D j (u.f v))
    (C₂ : ∀ X : TwObj T₂, TwConn T₃ X.M)
    (hC₂ : ∀ {X Y : TwObj T₂} (u : X ⟶ Y) j v, u.f ((C₂ X).D j v) = (C₂ Y).D j (u.f v))
    (C₃ : ∀ X : TwObj T₁, TwConn T₃ X.M)
    (hC₃ : ∀ {X Y : TwObj T₁} (u : X ⟶ Y) j v, u.f ((C₃ X).D j v) = (C₃ Y).D j (u.f v))
    (hD : ∀ (X : TwObj T₁) (j : Fin d) (v : X.M),
      (C₂ ⟨X.M, X.finite, X.projective, C₁ X⟩).D j v = (C₃ X).D j v) :
    TwObj.relabel C₁ hC₁ ⋙ TwObj.relabel C₂ hC₂ = TwObj.relabel C₃ hC₃ := by
  have hcomp : TwObj.relabel C₁ hC₁ ⋙ TwObj.relabel C₂ hC₂ =
      TwObj.relabel (fun X ↦ C₂ (X.withConn (C₁ X)))
        (fun {X Y} u j v ↦ hC₂ (X := X.withConn (C₁ X)) (Y := Y.withConn (C₁ Y))
          ⟨u.f, hC₁ u⟩ j v) :=
    rfl
  rw [hcomp]
  exact sec7e1_relabel_eq _ _ _ _ fun X ↦ sec7e1_twConn_ext (hD X)

private theorem sec7e1_relabel_id {B : Type} [CommRing B] {d : ℕ} {T : TwistData B d}
    (C : ∀ X : TwObj T, TwConn T X.M)
    (hC : ∀ {X Y : TwObj T} (u : X ⟶ Y) j v, u.f ((C X).D j v) = (C Y).D j (u.f v))
    (hD : ∀ (X : TwObj T) (j : Fin d) (v : X.M), (C X).D j v = X.conn.D j v) :
    TwObj.relabel C hC = 𝟭 (TwObj T) := by
  have h1 : TwObj.relabel C hC =
      TwObj.relabel (fun X : TwObj T ↦ X.conn) (fun u j v ↦ u.horizontal j v) :=
    sec7e1_relabel_eq _ _ _ _ fun X ↦ sec7e1_twConn_ext (hD X)
  rw [h1]
  rfl

private theorem sec7e1_relabel_isEquivalence {B : Type} [CommRing B] {d : ℕ}
    {T₁ T₂ : TwistData B d}
    (C₁ : ∀ X : TwObj T₁, TwConn T₂ X.M)
    (hC₁ : ∀ {X Y : TwObj T₁} (u : X ⟶ Y) j v, u.f ((C₁ X).D j v) = (C₁ Y).D j (u.f v))
    (C₂ : ∀ X : TwObj T₂, TwConn T₁ X.M)
    (hC₂ : ∀ {X Y : TwObj T₂} (u : X ⟶ Y) j v, u.f ((C₂ X).D j v) = (C₂ Y).D j (u.f v))
    (h12 : ∀ (X : TwObj T₁) (j : Fin d) (v : X.M),
      (C₂ ⟨X.M, X.finite, X.projective, C₁ X⟩).D j v = X.conn.D j v)
    (h21 : ∀ (X : TwObj T₂) (j : Fin d) (v : X.M),
      (C₁ ⟨X.M, X.finite, X.projective, C₂ X⟩).D j v = X.conn.D j v) :
    (TwObj.relabel C₁ hC₁).IsEquivalence := by
  have h1 : TwObj.relabel C₁ hC₁ ⋙ TwObj.relabel C₂ hC₂ = 𝟭 (TwObj T₁) :=
    (sec7e1_relabel_comp C₁ hC₁ C₂ hC₂ (fun X ↦ X.conn) (fun u j v ↦ u.horizontal j v) h12).trans
      (sec7e1_relabel_id _ _ fun _ _ _ ↦ rfl)
  have h2 : TwObj.relabel C₂ hC₂ ⋙ TwObj.relabel C₁ hC₁ = 𝟭 (TwObj T₂) :=
    (sec7e1_relabel_comp C₂ hC₂ C₁ hC₁ (fun X ↦ X.conn) (fun u j v ↦ u.horizontal j v) h21).trans
      (sec7e1_relabel_id _ _ fun _ _ _ ↦ rfl)
  exact (CategoryTheory.Equivalence.mk (TwObj.relabel C₁ hC₁) (TwObj.relabel C₂ hC₂)
    (eqToIso h1.symm) (eqToIso h2)).isEquivalence_functor

private theorem sec7e1_relabel_tensor {B : Type} [CommRing B] {d : ℕ}
    {T₁ T₂ : TwistData B d}
    (C : ∀ X : TwObj T₁, TwConn T₂ X.M)
    (hC : ∀ {X Y : TwObj T₁} (u : X ⟶ Y) j v, u.f ((C X).D j v) = (C Y).D j (u.f v))
    (X Y : TwObj T₁)
    (hD : ∀ (j : Fin d) (m : X.M) (n : Y.M),
      (C (X.tensor Y)).D j (m ⊗ₜ[B] n) =
        (C X).D j m ⊗ₜ[B] n + m ⊗ₜ[B] (C Y).D j n +
          T₂.c j • ((C X).D j m ⊗ₜ[B] (C Y).D j n)) :
    (TwObj.relabel C hC).obj (X.tensor Y) =
      ((TwObj.relabel C hC).obj X).tensor ((TwObj.relabel C hC).obj Y) := by
  have hconn : C (X.tensor Y) =
      ⟨twTensorD T₂ (C X) (C Y), twTensorD_comm (X.withConn (C X)) (Y.withConn (C Y)),
        twTensorD_leibniz T₂ (C X) (C Y)⟩ := by
    apply sec7e1_twConn_ext
    intro j z
    let f : X.M ⊗[B] Y.M →+ X.M ⊗[B] Y.M := (C (X.tensor Y)).D j
    show f z = twTensorD T₂ (C X) (C Y) j z
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact (hD j m n).trans (twTensorD_tmul T₂ (C X) (C Y) j m n).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact congrArg (fun c : TwConn T₂ (X.tensor Y).M ↦ (X.tensor Y).withConn c) hconn

private theorem sec7e1_relabel_unit {B : Type} [CommRing B] {d : ℕ}
    {T₁ T₂ : TwistData B d}
    (C : ∀ X : TwObj T₁, TwConn T₂ X.M)
    (hC : ∀ {X Y : TwObj T₁} (u : X ⟶ Y) j v, u.f ((C X).D j v) = (C Y).D j (u.f v))
    (hD : ∀ (j : Fin d) (b : B), (C (TwObj.unit T₁)).D j b = T₂.δ j b) :
    (TwObj.relabel C hC).obj (TwObj.unit T₁) = TwObj.unit T₂ := by
  have hconn : C (TwObj.unit T₁) = TwConn.unit T₂ := sec7e1_twConn_ext hD
  exact congrArg (fun c : TwConn T₂ (TwObj.unit T₁).M ↦ (TwObj.unit T₁).withConn c) hconn

private theorem sec7e1_comm_zsmul_add {G : Type*} [AddGroup G] {a b : G}
    (hab : a + b = b + a) (z : ℤ) : z • (a + b) = z • a + z • b := by
  induction z using Int.induction_on with
  | zero => rw [zero_zsmul, zero_zsmul, zero_zsmul, add_zero]
  | succ n ih =>
    have hc : (n : ℤ) • b + a = a + (n : ℤ) • b := by
      simpa only [one_zsmul] using sec7e1_addAut_comm_zsmul hab.symm (n : ℤ) 1
    rw [add_zsmul, one_zsmul, ih, add_zsmul, one_zsmul, add_zsmul, one_zsmul,
      add_assoc ((n : ℤ) • a), ← add_assoc ((n : ℤ) • b) a b, hc,
      add_assoc a ((n : ℤ) • b) b, ← add_assoc]
  | pred n ih =>
    have hneg : -(a + b) = (-a) + (-b) := by
      rw [neg_add_rev]
      have := sec7e1_addAut_comm_zsmul hab (-1) (-1)
      simpa only [neg_one_zsmul] using this.symm
    have hc : -(n : ℤ) • b + -a = -a + -(n : ℤ) • b := by
      simpa only [neg_one_zsmul] using sec7e1_addAut_comm_zsmul hab.symm (-(n : ℤ)) (-1)
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, ih, hneg, add_zsmul, neg_one_zsmul,
      add_zsmul, neg_one_zsmul, add_assoc (-(n : ℤ) • a), ← add_assoc (-(n : ℤ) • b) (-a) (-b),
      hc, add_assoc (-a) (-(n : ℤ) • b) (-b), ← add_assoc]

private theorem sec7e1_comm_listSum_zsmul {G : Type*} [AddGroup G] (l : List G)
    (hl : ∀ x ∈ l, ∀ y ∈ l, x + y = y + x) (z : ℤ) :
    z • l.sum = (l.map (z • ·)).sum := by
  induction l with
  | nil => rw [List.sum_nil, zsmul_zero, List.map_nil, List.sum_nil]
  | cons a tl ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    have hac : a + tl.sum = tl.sum + a := by
      have h1 : [a].sum + tl.sum = tl.sum + [a].sum :=
        sec7e1_listSum_comm fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hx]
          exact hl a List.mem_cons_self y (List.mem_cons_of_mem a hy)
      simpa only [List.sum_cons, List.sum_nil, add_zero] using h1
    rw [sec7e1_comm_zsmul_add hac, ih fun x hx y hy ↦
      hl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)]

private theorem sec7e1_comm_listSum_map_add {G : Type*} [AddGroup G] {α : Type*} (l : List α)
    (f g : α → G) (hfg : ∀ x ∈ l, ∀ y ∈ l, f x + g y = g y + f x)
    (hgg : ∀ x ∈ l, ∀ y ∈ l, g x + g y = g y + g x) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.map_nil, List.sum_nil, add_zero]
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih (fun x hx y hy ↦ hfg x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
         (fun x hx y hy ↦ hgg x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))]
    have hcomm : g a + (tl.map f).sum = (tl.map f).sum + g a := by
      have h1 : [g a].sum + (tl.map f).sum = (tl.map f).sum + [g a].sum :=
        sec7e1_listSum_comm fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hx]
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          exact (hfg b (List.mem_cons_of_mem a hb) a List.mem_cons_self).symm
      simpa only [List.sum_cons, List.sum_nil, add_zero] using h1
    rw [add_assoc (f a), ← add_assoc (g a), hcomm, add_assoc (tl.map f).sum, ← add_assoc]

private theorem sec7e1_comm_listSum_swap {G : Type*} [AddGroup G] {α β : Type*}
    (l₁ : List α) (l₂ : List β) (h : α → β → G)
    (hcomm : ∀ a₁ ∈ l₁, ∀ b₁ ∈ l₂, ∀ a₂ ∈ l₁, ∀ b₂ ∈ l₂, h a₁ b₁ + h a₂ b₂ = h a₂ b₂ + h a₁ b₁) :
    (l₁.map fun a ↦ (l₂.map fun b ↦ h a b).sum).sum =
      (l₂.map fun b ↦ (l₁.map fun a ↦ h a b).sum).sum := by
  induction l₁ with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    have hzero : ∀ l : List β, (l.map fun _ ↦ (0 : G)).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl iht => rw [List.map_cons, List.sum_cons, zero_add, iht]
    simpa only [List.map_nil, List.sum_nil] using (hzero l₂).symm
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦
      hcomm a₁ (List.mem_cons_of_mem a ha₁) b₁ hb₁ a₂ (List.mem_cons_of_mem a ha₂) b₂ hb₂)]
    symm
    apply sec7e1_comm_listSum_map_add
    · intro x hx y hy
      have h1 : [h a x].sum + (tl.map fun c ↦ h c y).sum =
          (tl.map fun c ↦ h c y).sum + [h a x].sum :=
        sec7e1_listSum_comm fun u hu v hv ↦ by
          rw [List.mem_singleton.mp hu]
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
          exact hcomm a List.mem_cons_self x hx c (List.mem_cons_of_mem a hc) y hy
      simpa only [List.sum_cons, List.sum_nil, add_zero] using h1
    · intro x hx y hy
      apply sec7e1_listSum_comm
      intro u hu v hv
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hu
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hv
      exact hcomm c₁ (List.mem_cons_of_mem a hc₁) x hx c₂ (List.mem_cons_of_mem a hc₂) y hy

private theorem sec7e1_listSum_zsmul_eq {G : Type*} [AddGroup G] {α : Type*} (l : List α)
    (c : α → ℤ) (x : G) : (l.map fun a ↦ c a • x).sum = (l.map c).sum • x := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, zero_zsmul]
  | cons a tl ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_zsmul, ih]

private theorem sec7e1_listSum_finRange_eq {d : ℕ} (f : Fin d → ℤ) :
    ((List.finRange d).map f).sum = ∑ i : Fin d, f i := by
  have h1 : ((List.finRange d).map f).sum = ∑ i ∈ (List.finRange d).toFinset, f i :=
    (List.sum_toFinset f (List.nodup_finRange d)).symm
  rw [h1]
  have h2 : (List.finRange d).toFinset = Finset.univ := by
    ext i; simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [h2]

private theorem sec7e1_listSum_matrix_mul {d : ℕ} {G : Type*} [AddGroup G] (g : Fin d → G)
    (hg : ∀ i j, g i + g j = g j + g i) (M₁ M₂ : Matrix (Fin d) (Fin d) ℤ) (l : Fin d) :
    ((List.finRange d).map fun k ↦
        M₂ k l • ((List.finRange d).map fun i ↦ M₁ i k • g i).sum).sum =
      ((List.finRange d).map fun i ↦ (M₁ * M₂) i l • g i).sum := by
  have hcommG : ∀ i j (m n : ℤ), m • g i + n • g j = n • g j + m • g i :=
    fun i j m n ↦ sec7e1_addAut_comm_zsmul (hg i j) m n
  have h1 : ((List.finRange d).map fun k ↦
      M₂ k l • ((List.finRange d).map fun i ↦ M₁ i k • g i).sum) =
      ((List.finRange d).map fun k ↦
        ((List.finRange d).map fun i ↦ (M₁ i k * M₂ k l) • g i).sum) := by
    apply List.map_congr_left
    intro k _
    rw [sec7e1_comm_listSum_zsmul]
    · rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      rw [← mul_zsmul, mul_comm]
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact hcommG i j _ _
  rw [h1, sec7e1_comm_listSum_swap]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [sec7e1_listSum_zsmul_eq, sec7e1_listSum_finRange_eq, Matrix.mul_apply]
  · intro _ _ i₁ _ _ _ i₂ _
    exact hcommG i₁ i₂ _ _

private theorem sec7e1_addAut_matrix_comp {d : ℕ} {M : Type} [AddCommGroup M]
    (g g' : Fin d → AddAut M)
    (hg : ∀ i j, g i + g j = g j + g i)
    (A A' : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (hg' : ∀ k v, g' k v = ((List.finRange d).map fun i ↦
      (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) • g i).sum v)
    (l : Fin d) (v : M) :
    ((List.finRange d).map fun k ↦
      (((A'⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) k l) • g' k).sum v =
    ((List.finRange d).map fun i ↦
      ((((A' * A)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i l) •
        g i).sum v := by
  have hstep : ∀ k : Fin d, g' k = ((List.finRange d).map fun i ↦
      (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) • g i).sum :=
    fun k ↦ AddEquiv.ext (hg' k)
  have hmap : ((List.finRange d).map fun k ↦
      (((A'⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) k l) • g' k) =
      ((List.finRange d).map fun k ↦
        (((A'⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) k l) •
          ((List.finRange d).map fun i ↦
            (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) •
              g i).sum) := by
    apply List.map_congr_left
    intro k _
    rw [hstep k]
  have hmat := sec7e1_listSum_matrix_mul g hg
    ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ)
    ((A'⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) l
  have hinv : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) *
      ((A'⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) =
      (((A' * A)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) := by
    rw [← Units.val_mul, mul_inv_rev]
  rw [hinv] at hmat
  exact congrArg (fun e : AddAut M ↦ e v) ((congrArg List.sum hmap).trans hmat)

private theorem sec7e1_listSum_ite_one {G : Type*} [AddGroup G] {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (k : α) (hk : k ∈ l) (g : α → G) :
    (l.map fun i ↦ (if i = k then (1 : ℤ) else 0) • g i).sum = g k := by
  have hnotmem : ∀ l' : List α, k ∉ l' →
      (l'.map fun i ↦ (if i = k then (1 : ℤ) else 0) • g i).sum = 0 := by
    intro l' hk'
    induction l' with
    | nil => rfl
    | cons a tl iht =>
      rw [List.map_cons, List.sum_cons]
      have hak : a ≠ k := fun h ↦ hk' (h ▸ List.mem_cons_self)
      rw [ite_eq_right hak, zero_zsmul, zero_add]
      exact iht fun h ↦ hk' (List.mem_cons_of_mem a h)
  induction l with
  | nil => exact absurd hk List.not_mem_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases hak : a = k
    · subst hak
      rw [ite_eq_left rfl, one_zsmul, hnotmem tl hl.1, add_zero]
    · rw [ite_eq_right hak, zero_zsmul, zero_add]
      exact ih hl.2 (List.mem_of_ne_of_mem (Ne.symm hak) hk)

private theorem sec7e1_dilationAut_comm {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (X : TwObj (intDatum F)) (i j : Fin d) :
    dilationAut F X i + dilationAut F X j = dilationAut F X j + dilationAut F X i := by
  ext v
  rw [AddAut.add_apply, AddAut.add_apply, dilationAut_apply, dilationAut_apply,
    dilationAut_apply, dilationAut_apply]
  exact sec7e1_dilation_comm F X.conn i j v

private theorem sec7e1_monomialDilation_one {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (X : TwObj (intDatum F)) (k : Fin d) :
    monomialDilation F 1 X k = dilationAut F X k := by
  change ((List.finRange d).map fun i ↦
    (((1⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) •
      dilationAut F X i).sum = _
  have h1 : ((List.finRange d).map fun i ↦
      (((1⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i k) •
        dilationAut F X i) =
      ((List.finRange d).map fun i ↦
        (if i = k then (1 : ℤ) else 0) • dilationAut F X i) := by
    apply List.map_congr_left
    intro i _
    rw [inv_one, Units.val_one, Matrix.one_apply]
  rw [h1]
  exact sec7e1_listSum_ite_one (List.finRange d) (List.nodup_finRange d) k (List.mem_finRange k) _

private theorem sec7e1_monomialRel_one {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i))) : MonomialRel F F hT 1 := by
  intro j
  have h1 : ∏ i : Fin d, (hT i).unit ^ ((1 : Matrix (Fin d) (Fin d) ℤ) j i) = (hT j).unit := by
    rw [Finset.prod_eq_single j]
    · rw [Matrix.one_apply, ite_eq_left rfl, zpow_one]
    · intro i _ hij
      rw [Matrix.one_apply, ite_eq_right (Ne.symm hij), zpow_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change F.x (MvPolynomial.X j) =
    ((∏ i : Fin d, (hT i).unit ^ ((1 : Matrix (Fin d) (Fin d) ℤ) j i) : Rˣ) : R)
  rw [h1, (hT j).unit_spec]

private theorem sec7e1_monomialRel_inv {d : ℕ} {R : Type} [CommRing R]
    (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) :
    let hT' : ∀ j, IsUnit (F'.x (MvPolynomial.X j)) := fun j ↦ by rw [hA j]; exact Units.isUnit _
    MonomialRel F' F hT' A⁻¹ := by
  intro hT' i
  have hunit : ∀ j, (hT' j).unit = ∏ m, (hT m).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j m) := by
    intro j
    apply Units.ext
    rw [(hT' j).unit_spec, hA j]
  have hprod : ∏ j, (hT' j).unit ^ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
      Matrix (Fin d) (Fin d) ℤ) i j) = (hT i).unit := by
    calc ∏ j, (hT' j).unit ^ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
            Matrix (Fin d) (Fin d) ℤ) i j)
        = ∏ j, (∏ m, (hT m).unit ^ ((A : Matrix (Fin d) (Fin d) ℤ) j m)) ^
            (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j) := by
          refine Finset.prod_congr rfl fun j _ ↦ by rw [hunit j]
      _ = ∏ j, ∏ m, (hT m).unit ^
            ((((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j) *
              ((A : Matrix (Fin d) (Fin d) ℤ) j m)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [sec7e1_prod_zpow]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [← zpow_mul, mul_comm]
      _ = ∏ m, ∏ j, (hT m).unit ^
            ((((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j) *
              ((A : Matrix (Fin d) (Fin d) ℤ) j m)) := Finset.prod_comm
      _ = ∏ m, (hT m).unit ^ (if i = m then (1 : ℤ) else 0) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [sec7e1_zpow_sum, ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_apply]
      _ = (hT i).unit := by
          rw [Finset.prod_eq_single i]
          · rw [ite_eq_left rfl, zpow_one]
          · intro m _ hmi; rw [ite_eq_right (Ne.symm hmi), zpow_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod, (hT i).unit_spec]

private theorem sec7e1_tensor_dilation_tmul {B : Type} [CommRing B] {d : ℕ} {T : TwistData B d}
    (X Y : TwObj T) (i : Fin d) (m : X.M) (n : Y.M) :
    (X.tensor Y).dilation i (m ⊗ₜ[B] n) = X.dilation i m ⊗ₜ[B] Y.dilation i n := by
  change m ⊗ₜ[B] n + T.c i • twTensorD T X.conn Y.conn i (m ⊗ₜ[B] n) =
    (m + T.c i • X.conn.D i m) ⊗ₜ[B] (n + T.c i • Y.conn.D i n)
  rw [twTensorD_tmul, smul_add, smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  abel

private theorem sec7e1_monomialDilation_tensor_tmul {d : ℕ} {R : Type} [CommRing R]
    (F : ZFrame d R) (A : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (X Y : TwObj (intDatum F)) (k : Fin d) (m : X.M) (n : Y.M) :
    monomialDilation F A (X.tensor Y) k (m ⊗ₜ[Ah(R)] n) =
      monomialDilation F A X k m ⊗ₜ[Ah(R)] monomialDilation F A Y k n := by
  let dXY : Fin d → AddAut (X.M ⊗[Ah(R)] Y.M) := fun i ↦ dilationAut F (X.tensor Y) i
  let H : AddSubgroup (AddAut (X.M ⊗[Ah(R)] Y.M) × AddAut X.M × AddAut Y.M) :=
    { carrier := {p | ∀ x y, p.1 (x ⊗ₜ[Ah(R)] y) = p.2.1 x ⊗ₜ[Ah(R)] p.2.2 y}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {p₁ p₂} h₁ h₂ x y ↦ by
        change (p₁.1 + p₂.1) (x ⊗ₜ[Ah(R)] y) = (p₁.2.1 + p₂.2.1) x ⊗ₜ[Ah(R)] (p₁.2.2 + p₂.2.2) y
        rw [AddAut.add_apply, AddAut.add_apply, AddAut.add_apply, h₂, h₁]
      neg_mem' := fun {p} hp x y ↦ by
        change (-p.1) (x ⊗ₜ[Ah(R)] y) = (-p.2.1) x ⊗ₜ[Ah(R)] (-p.2.2) y
        apply p.1.injective
        rw [AddAut.neg_apply, AddAut.neg_apply, AddAut.neg_apply, p.1.apply_symm_apply, hp,
          p.2.1.apply_symm_apply, p.2.2.apply_symm_apply] }
  have hgen : ∀ i : Fin d, (dXY i, dilationAut F X i, dilationAut F Y i) ∈ H := by
    intro i x y
    have h1 : dXY i (x ⊗ₜ[Ah(R)] y) = (X.tensor Y).dilation i (x ⊗ₜ[Ah(R)] y) :=
      dilationAut_apply F (X.tensor Y) i (x ⊗ₜ[Ah(R)] y)
    have h2 : dilationAut F X i x = X.dilation i x := dilationAut_apply F X i x
    have h3 : dilationAut F Y i y = Y.dilation i y := dilationAut_apply F Y i y
    rw [h1, h2, h3]
    exact sec7e1_tensor_dilation_tmul X Y i x y
  have hmem : ∀ l : List (Fin d),
      (((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dXY i).sum),
       ((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F X i).sum),
       ((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dilationAut F Y i).sum)) ∈ H := by
    intro l
    induction l with
    | nil => exact H.zero_mem
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact H.add_mem (H.zsmul_mem (hgen a) _) ih
  exact hmem (List.finRange d) m n

private theorem sec7e1_monomialDilation_unit {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (k : Fin d) (b : Ah(R)) :
    monomialDilation F A (TwObj.unit (intDatum F)) k b = sec7e1_monomialShift F A k b := by
  let dU : Fin d → AddAut Ah(R) := fun i ↦ dilationAut F (TwObj.unit (intDatum F)) i
  have hbase : ∀ (i : Fin d) (z : ℤ) (x : Ah(R)),
      (z • dU i) x = ((sec7e1_shiftEquiv F i) ^ z) x := by
    intro i z
    have h1 : ∀ x : Ah(R), dU i x = sec7e1_shiftEquiv F i x := by
      intro x
      have hd : dU i x = (TwObj.unit (intDatum F)).dilation i x :=
        dilationAut_apply F (TwObj.unit (intDatum F)) i x
      rw [hd]
      change x + (algebraMap S Ah(R) h * F.lift.t i) * F.lift.partialOp i x = F.lift.shift i x
      exact (eq_add_of_sub_eq' (F.lift.partial_difference i x).symm).symm
    have hinv : ∀ x : Ah(R), (-dU i) x = (sec7e1_shiftEquiv F i)⁻¹ x := by
      intro x
      apply (sec7e1_shiftEquiv F i).injective
      have ha : dU i ((-dU i) x) = x := (dU i).apply_symm_apply x
      rw [← h1 ((-dU i) x), ha]
      exact ((sec7e1_shiftEquiv F i).apply_symm_apply x).symm
    induction z using Int.induction_on with
    | zero => intro x; rw [zero_zsmul, zpow_zero]; rfl
    | succ n ih =>
      intro x
      have hmul : (sec7e1_shiftEquiv F i) ^ ((n : ℤ) + 1) =
          (sec7e1_shiftEquiv F i) ^ (n : ℤ) * sec7e1_shiftEquiv F i := by
        rw [zpow_add, zpow_one]
      have hzs : (((n : ℤ) + 1) • dU i) x = ((n : ℤ) • dU i) (dU i x) := by
        rw [add_zsmul, one_zsmul, AddAut.add_apply]
      rw [hzs, hmul]
      change ((n : ℤ) • dU i) (dU i x) =
        ((sec7e1_shiftEquiv F i) ^ (n : ℤ)) (sec7e1_shiftEquiv F i x)
      rw [ih, h1]
    | pred n ih =>
      intro x
      have hmul : (sec7e1_shiftEquiv F i) ^ (-(n : ℤ) - 1) =
          (sec7e1_shiftEquiv F i) ^ (-(n : ℤ)) * (sec7e1_shiftEquiv F i)⁻¹ := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      have hzs : ((-(n : ℤ) - 1) • dU i) x = ((-(n : ℤ)) • dU i) ((-dU i) x) := by
        rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, AddAut.add_apply]
      rw [hzs, hmul]
      change ((-(n : ℤ)) • dU i) ((-dU i) x) =
        ((sec7e1_shiftEquiv F i) ^ (-(n : ℤ))) ((sec7e1_shiftEquiv F i)⁻¹ x)
      rw [ih, hinv]
  have hlist : ∀ (l : List (Fin d)) (x : Ah(R)),
      ((l.map fun i ↦ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k) • dU i).sum) x =
      ((l.map fun i ↦ (sec7e1_shiftEquiv F i) ^ (((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ) i k)).prod) x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons a tl ih =>
      intro x
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      rw [AddAut.add_apply, hbase, ih]
      rfl
  exact hlist (List.finRange d) b

private theorem sec7e1_monomialConn_comp_D {d : ℕ} {R : Type} [CommRing R]
    (F₁ F₂ F₃ : ZFrame d R)
    (h₁ : ∀ i, IsUnit (F₁.x (MvPolynomial.X i))) (h₂ : ∀ i, IsUnit (F₂.x (MvPolynomial.X i)))
    (B₁ B₂ : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (hB₁ : MonomialRel F₁ F₂ h₁ B₁) (hB₂ : MonomialRel F₂ F₃ h₂ B₂)
    (X : TwObj (intDatum F₁)) (l : Fin d) (v : X.M) :
    (monomialConn F₂ F₃ h₂ B₂ hB₂ ⟨X.M, X.finite, X.projective, monomialConn F₁ F₂ h₁ B₁ hB₁ X⟩).D l v =
      (monomialConn F₁ F₃ h₁ (B₂ * B₁) (monomial_mul F₁ F₂ F₃ h₁ h₂ B₁ B₂ hB₁ hB₂) X).D l v := by
  apply sec7e1_ht_cancel_proj F₃ X.projective l
  let C₁ := monomialConn F₁ F₂ h₁ B₁ hB₁ X
  let X' : TwObj (intDatum F₂) := ⟨X.M, X.finite, X.projective, C₁⟩
  have hL : (algebraMap S Ah(R) h * F₃.lift.t l) •
      (monomialConn F₂ F₃ h₂ B₂ hB₂ X').D l v =
      monomialDilation F₂ B₂ X' l v - v :=
    monomialConn_spec F₂ F₃ h₂ B₂ hB₂ X' l v
  have hR : (algebraMap S Ah(R) h * F₃.lift.t l) •
      (monomialConn F₁ F₃ h₁ (B₂ * B₁) (monomial_mul F₁ F₂ F₃ h₁ h₂ B₁ B₂ hB₁ hB₂) X).D l v =
      monomialDilation F₁ (B₂ * B₁) X l v - v :=
    monomialConn_spec F₁ F₃ h₁ (B₂ * B₁) (monomial_mul F₁ F₂ F₃ h₁ h₂ B₁ B₂ hB₁ hB₂) X l v
  have hD : monomialDilation F₂ B₂ X' l v =
      monomialDilation F₁ (B₂ * B₁) X l v :=
    sec7e1_addAut_matrix_comp (M := X.M) (dilationAut F₁ X)
      (fun k ↦ dilationAut F₂ X' k) (sec7e1_dilationAut_comm F₁ X) B₁ B₂
      (fun k w ↦ by
        have ha : dilationAut F₂ X' k w = w + (intDatum F₂).c k • C₁.D k w :=
          dilationAut_apply F₂ X' k w
        have hb : (intDatum F₂).c k • C₁.D k w = monomialDilation F₁ B₁ X k w - w :=
          monomialConn_spec F₁ F₂ h₁ B₁ hB₁ X k w
        rw [ha, hb, add_sub_cancel]; rfl) l v
  exact hL.trans ((congrArg (· - v) hD).trans hR.symm)

private theorem sec7e1_monomialConn_inv_D {d : ℕ} {R : Type} [CommRing R]
    (F₁ F₂ : ZFrame d R) (h₁ : ∀ i, IsUnit (F₁.x (MvPolynomial.X i)))
    (h₂ : ∀ i, IsUnit (F₂.x (MvPolynomial.X i)))
    (B : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (hB : MonomialRel F₁ F₂ h₁ B) (hBi : MonomialRel F₂ F₁ h₂ B⁻¹)
    (X : TwObj (intDatum F₁)) (l : Fin d) (v : X.M) :
    (monomialConn F₂ F₁ h₂ B⁻¹ hBi ⟨X.M, X.finite, X.projective, monomialConn F₁ F₂ h₁ B hB X⟩).D l v =
      X.conn.D l v := by
  apply sec7e1_ht_cancel_proj F₁ X.projective l
  let C₁ := monomialConn F₁ F₂ h₁ B hB X
  let X' : TwObj (intDatum F₂) := ⟨X.M, X.finite, X.projective, C₁⟩
  have hL : (algebraMap S Ah(R) h * F₁.lift.t l) •
      (monomialConn F₂ F₁ h₂ B⁻¹ hBi X').D l v =
      monomialDilation F₂ B⁻¹ X' l v - v :=
    monomialConn_spec F₂ F₁ h₂ B⁻¹ hBi X' l v
  have hD : monomialDilation F₂ B⁻¹ X' l v =
      monomialDilation F₁ (B⁻¹ * B) X l v :=
    sec7e1_addAut_matrix_comp (M := X.M) (dilationAut F₁ X)
      (fun k ↦ dilationAut F₂ X' k) (sec7e1_dilationAut_comm F₁ X) B B⁻¹
      (fun k w ↦ by
        have ha : dilationAut F₂ X' k w = w + (intDatum F₂).c k • C₁.D k w :=
          dilationAut_apply F₂ X' k w
        have hb : (intDatum F₂).c k • C₁.D k w = monomialDilation F₁ B X k w - w :=
          monomialConn_spec F₁ F₂ h₁ B hB X k w
        rw [ha, hb, add_sub_cancel]; rfl) l v
  have h1 : monomialDilation F₁ (B⁻¹ * B) X l v = X.dilation l v := by
    rw [inv_mul_cancel, sec7e1_monomialDilation_one, dilationAut_apply]
  have hR : X.dilation l v - v = (algebraMap S Ah(R) h * F₁.lift.t l) • X.conn.D l v := by
    change (v + (algebraMap S Ah(R) h * F₁.lift.t l) • X.conn.D l v) - v = _
    exact add_sub_cancel_left _ _
  exact hL.trans ((congrArg (· - v) (hD.trans h1)).trans hR)

end Sec7e1ToricHelpers

/-- Paper: Complete Proposition A.7.4.3, p. 582, `prop:scholze-toric-connections`, with its proof. Suppose `R`
étale over `ℤ[T^{±1}]` and `Yⱼ = ∏ᵢ Tᵢ^{aⱼᵢ}` for `A ∈ GL_d(ℤ)`. The functor `monomialFunctor`
(display (7.4.4): `G'ₖ = ∏ᵢ Gᵢ^{uᵢₖ}`, `U = A⁻¹`) is an equivalence between the categories of finite
projective `B`-modules with flat `q`-connection for `T` and for `Y`; it preserves tensor products and the
unit on the nose (it is symmetric monoidal, being the identity on modules); and the equivalences
compose under successive monomial changes (`Zₗ = ∏ⱼ Yⱼ^{bₗⱼ}` is the change by `BA`). -/
theorem toric_connections (F F' : ZFrame d R) (hT : ∀ i, IsUnit (F.x (MvPolynomial.X i)))
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA : MonomialRel F F' hT A) :
    (monomialFunctor F F' hT A hA).IsEquivalence ∧
    (∀ X Y, (monomialFunctor F F' hT A hA).obj (X.tensor Y) =
      ((monomialFunctor F F' hT A hA).obj X).tensor ((monomialFunctor F F' hT A hA).obj Y)) ∧
    (monomialFunctor F F' hT A hA).obj (TwObj.unit _) = TwObj.unit _ ∧
    ∀ (F'' : ZFrame d R) (hT' : ∀ i, IsUnit (F'.x (MvPolynomial.X i)))
      (A' : Matrix.GeneralLinearGroup (Fin d) ℤ) (hA' : MonomialRel F' F'' hT' A'),
      monomialFunctor F F' hT A hA ⋙ monomialFunctor F' F'' hT' A' hA' =
        monomialFunctor F F'' hT (A' * A) (monomial_mul F F' F'' hT hT' A A' hA hA') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let hT' : ∀ j, IsUnit (F'.x (MvPolynomial.X j)) := fun j ↦ by rw [hA j]; exact Units.isUnit _
    have hAinv : MonomialRel F' F hT' A⁻¹ := sec7e1_monomialRel_inv F F' hT A hA
    have hAinv' : MonomialRel F F' hT (A⁻¹)⁻¹ := by simpa only [inv_inv] using hA
    exact sec7e1_relabel_isEquivalence
      (monomialConn F F' hT A hA) (monomialConn_horizontal F F' hT A hA)
      (monomialConn F' F hT' A⁻¹ hAinv) (monomialConn_horizontal F' F hT' A⁻¹ hAinv)
      (sec7e1_monomialConn_inv_D F F' hT hT' A hA hAinv)
      (fun X l v ↦ by
        have h := sec7e1_monomialConn_inv_D F' F hT' hT A⁻¹ hAinv hAinv' X l v
        simpa only [inv_inv] using h)
  · intro X Y
    apply sec7e1_relabel_tensor
    intro k m n
    apply sec7e1_ht_cancel_proj F' (twObj_tensor_finite_projective X Y).2 k
    let dXY : X.M ⊗[Ah(R)] Y.M := monomialDilation F A (X.tensor Y) k (m ⊗ₜ[Ah(R)] n)
    have hL : (algebraMap S Ah(R) h * F'.lift.t k) •
        ((monomialConn F F' hT A hA (X.tensor Y)).D k (m ⊗ₜ[Ah(R)] n) : X.M ⊗[Ah(R)] Y.M) =
        dXY - m ⊗ₜ[Ah(R)] n :=
      monomialConn_spec F F' hT A hA (X.tensor Y) k (m ⊗ₜ[Ah(R)] n)
    have hX : monomialDilation F A X k m =
        m + (intDatum F').c k • (monomialConn F F' hT A hA X).D k m :=
      eq_add_of_sub_eq' (monomialConn_spec F F' hT A hA X k m).symm
    have hY : monomialDilation F A Y k n =
        n + (intDatum F').c k • (monomialConn F F' hT A hA Y).D k n :=
      eq_add_of_sub_eq' (monomialConn_spec F F' hT A hA Y k n).symm
    have hdXY : dXY = monomialDilation F A X k m ⊗ₜ[Ah(R)] monomialDilation F A Y k n :=
      sec7e1_monomialDilation_tensor_tmul F A X Y k m n
    refine hL.trans ?_
    rw [hdXY, hX, hY]
    change (m + (intDatum F').c k • (monomialConn F F' hT A hA X).D k m) ⊗ₜ[Ah(R)]
        (n + (intDatum F').c k • (monomialConn F F' hT A hA Y).D k n) - m ⊗ₜ[Ah(R)] n =
      (intDatum F').c k • ((monomialConn F F' hT A hA X).D k m ⊗ₜ[Ah(R)] n +
        m ⊗ₜ[Ah(R)] (monomialConn F F' hT A hA Y).D k n +
        (intDatum F').c k • ((monomialConn F F' hT A hA X).D k m ⊗ₜ[Ah(R)]
          (monomialConn F F' hT A hA Y).D k n))
    rw [smul_add, smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel
  · apply sec7e1_relabel_unit
    intro k b
    apply sec7e1_ht_cancel_proj F' (@Module.Projective.of_free _ _ _ _ _ (Module.Free.self Ah(R))) k
    let dU : Ah(R) := monomialDilation F A (TwObj.unit (intDatum F)) k b
    have hL : (algebraMap S Ah(R) h * F'.lift.t k) •
        ((monomialConn F F' hT A hA (TwObj.unit (intDatum F))).D k b : Ah(R)) = dU - b :=
      monomialConn_spec F F' hT A hA (TwObj.unit (intDatum F)) k b
    have hdU : dU = sec7e1_monomialShift F A k b :=
      sec7e1_monomialDilation_unit F A k b
    refine hL.trans ?_
    rw [hdU]
    change sec7e1_monomialShift F A k b - b =
      (algebraMap S Ah(R) h * F'.lift.t k) * F'.lift.partialOp k b
    rw [F'.lift.partial_difference k b]
    have hshift := sec7e1_monomialShift_eq F F' hT A hA k
    exact congrArg (· - b) (AlgHom.congr_fun hshift b)
  · intro F'' hT' A' hA'
    exact sec7e1_relabel_comp _ _ _ _ _ _
      (sec7e1_monomialConn_comp_D F F' F'' hT hT' A A' hA hA')

/-- Paper: Complete Proposition A.7.4.3, p. 582. The inverse coordinate `x^{−1}` on `ℤ[x^{±1}]` is étale. -/
theorem laurentInv_etale :
    (MvPolynomial.aeval fun _ : Fin 1 ↦ (LaurentPolynomial.T (R := ℤ) (-1)) :
      MvPolynomial (Fin 1) ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom.Etale := by
  let e := MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)
  have he_etale : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hloc_etale : (algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ)).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (Polynomial.X : Polynomial ℤ))
  let x₁ : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] LaurentPolynomial ℤ :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) 1
  have hx₁_eq : (algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ)).comp e.toRingHom = x₁.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) a]
      simp only [map_intCast]
    · intro i
      rw [RingHom.comp_apply]
      have hei : e (MvPolynomial.X i) = Polynomial.X := MvPolynomial.eval₂_X _ _ i
      change algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ) (e (MvPolynomial.X i)) = x₁ (MvPolynomial.X i)
      rw [hei, MvPolynomial.aeval_X]
      exact Polynomial.toLaurent_X
  have hx₁_etale : x₁.toRingHom.Etale :=
    hx₁_eq ▸ RingHom.Etale.stableUnderComposition _ _ he_etale hloc_etale
  let F₁ : ZFrame 1 (LaurentPolynomial ℤ) := ⟨x₁, hx₁_etale⟩
  have hT₁ : ∀ i : Fin 1, IsUnit (F₁.x (MvPolynomial.X i)) := fun i ↦
    ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩,
      (MvPolynomial.aeval_X (fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) 1) i).symm⟩
  obtain ⟨F', hRel, _⟩ := monomial_exists F₁ hT₁ (-1)
  have hF'_eq : F'.x.toRingHom =
      (MvPolynomial.aeval fun _ : Fin 1 ↦ (LaurentPolynomial.T (R := ℤ) (-1)) :
        MvPolynomial (Fin 1) ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ) a]
      simp only [map_intCast]
    · intro j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hval : (hT₁ 0).unit =
          ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
            by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
            by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩ := by
        apply Units.ext
        exact (hT₁ 0).unit_spec.trans (MvPolynomial.aeval_X _ 0)
      change F'.x (MvPolynomial.X 0) =
        (MvPolynomial.aeval fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) (-1)) (MvPolynomial.X 0)
      rw [hRel 0, MvPolynomial.aeval_X, Finset.prod_eq_single (0 : Fin 1)]
      · have hent : (((-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ) :
            Matrix (Fin 1) (Fin 1) ℤ) 0 0) = -1 := by
          rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply, ite_eq_left rfl]
        rw [hent, zpow_neg_one, hval]; rfl
      · intro i _ hi; exact absurd (Fin.eq_zero i) hi
      · intro h0; exact absurd (Finset.mem_univ 0) h0
  exact hF'_eq ▸ F'.etale

/-- Paper: Complete Proposition A.7.4.3, p. 582. The coordinate `x^{−1}` on `ℤ[x^{±1}]`. -/
@[expose] def laurentInvFrame : ZFrame 1 (LaurentPolynomial ℤ) :=
  ⟨MvPolynomial.aeval fun _ ↦ LaurentPolynomial.T (-1), laurentInv_etale⟩

/-- Paper: Complete Proposition A.7.4.3, p. 582. Joint non-vacuity witness: on `ℤ[x^{±1}]` the coordinate `x` is a
unit, `x^{−1}` is its monomial change by `A = (−1) ∈ GL_1(ℤ)`, and the unit object is nonzero. -/
theorem toric_connections_witness :
    ∃ hT : ∀ i, IsUnit (laurentFrame.x (MvPolynomial.X i)),
      MonomialRel laurentFrame laurentInvFrame hT (-1) ∧
      Nontrivial (TwObj.unit (intDatum laurentFrame)).M := by
  have hT : ∀ i : Fin 1, IsUnit (laurentFrame.x (MvPolynomial.X i)) := fun i ↦
    ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩,
      (MvPolynomial.aeval_X (fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) 1) i).symm⟩
  refine ⟨hT, ?_, ?_⟩
  · intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hval : (hT 0).unit =
        ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
          by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
          by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩ := by
      apply Units.ext
      exact (hT 0).unit_spec.trans (MvPolynomial.aeval_X _ 0)
    change (MvPolynomial.aeval fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) (-1))
        (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X, Finset.prod_eq_single (0 : Fin 1)]
    · have hent : (((-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ) :
          Matrix (Fin 1) (Fin 1) ℤ) 0 0) = -1 := by
        rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply, ite_eq_left rfl]
      rw [hent, zpow_neg_one, hval]; rfl
    · intro i _ hi; exact absurd (Fin.eq_zero i) hi
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · let augPoly : S ⊗[ℤ] LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
      (Algebra.TensorProduct.lift (Polynomial.aeval (1 : LaurentPolynomial ℤ))
        (AlgHom.id ℤ (LaurentPolynomial ℤ)) (fun _ _ ↦ Commute.all _ _)).toRingHom
    have haugH : augPoly (algebraMap S (S ⊗[ℤ] LaurentPolynomial ℤ) h) = 0 := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      change (Algebra.TensorProduct.lift (Polynomial.aeval (1 : LaurentPolynomial ℤ))
        (AlgHom.id ℤ (LaurentPolynomial ℤ)) (fun _ _ ↦ Commute.all _ _)) (h ⊗ₜ[ℤ] 1) = 0
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, mul_one]
      simp only [h, map_sub, Polynomial.aeval_X, map_one, sub_self]
    let aug : Ah(LaurentPolynomial ℤ) →+* LaurentPolynomial ℤ :=
      (Ideal.Quotient.lift (hIdeal(S ⊗[ℤ] LaurentPolynomial ℤ)) augPoly (fun a ha ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [map_mul, haugH, mul_zero])).comp
          (AdicCompletion.evalOneₐ (hIdeal(S ⊗[ℤ] LaurentPolynomial ℤ))).toRingHom
    have hne : (1 : Ah(LaurentPolynomial ℤ)) ≠ 0 := by
      intro h10
      have h2 := congrArg aug h10
      rw [map_one, map_zero] at h2
      exact one_ne_zero h2
    exact nontrivial_of_ne (1 : Ah(LaurentPolynomial ℤ)) 0 hne

/-! ### Lemma 7.4.4: signed permutations -/

/-- Paper: Complete Lemma A.7.4.4, p. 583. Two systems of étale coordinates related by a signed permutation
`Yⱼ = εⱼ T_{π(j)}`, `εⱼ ∈ {±1}`. -/
@[expose] def SignedRel (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : Prop :=
  ∀ j, F'.x (MvPolynomial.X j) = ((ε j : ℤ) : R) * F.x (MvPolynomial.X (π j))

section Sec7e1SignedHelpers

private theorem sec7e1_intUnit_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private theorem sec7e1_signed_t {d : ℕ} {R : Type} [CommRing R] (F F' : ZFrame d R)
    (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (hε : SignedRel F F' π ε) (j : Fin d) :
    F'.lift.t j = ((ε j : ℤ) : Ah(R)) * F.lift.t (π j) := by
  rw [← sec7e1_constMap_x F' j, ← sec7e1_constMap_x F (π j), hε j, map_mul, map_intCast]

private theorem sec7e1_signed_shift {d : ℕ} {R : Type} [CommRing R] (F F' : ZFrame d R)
    (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (hε : SignedRel F F' π ε) (j : Fin d) :
    F'.lift.shift j = F.lift.shift (π j) := by
  symm
  apply (F'.lift.exists_shift j).unique
  · refine ⟨fun k ↦ ?_, F.lift.shift_mod_h (π j)⟩
    rw [sec7e1_signed_t F F' π ε hε k, map_mul, map_intCast, F.lift.shift_t]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_left_comm]
    · rw [ite_eq_right (fun h ↦ hkj (π.injective h)), ite_eq_right hkj]
  · exact ⟨F'.lift.shift_t j, F'.lift.shift_mod_h j⟩

private theorem sec7e1_signed_partialOp {d : ℕ} {R : Type} [CommRing R] (F F' : ZFrame d R)
    (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (hε : SignedRel F F' π ε) (j : Fin d) (b : Ah(R)) :
    F'.lift.partialOp j b = (ε j : ℤ) • F.lift.partialOp (π j) b := by
  apply F'.lift.ht_regular j
  change algebraMap S Ah(R) h * F'.lift.t j * F'.lift.partialOp j b =
    algebraMap S Ah(R) h * F'.lift.t j * ((ε j : ℤ) • F.lift.partialOp (π j) b)
  rw [F'.lift.partial_difference, sec7e1_signed_shift F F' π ε hε j,
    sec7e1_signed_t F F' π ε hε j, zsmul_eq_mul]
  have hsq : ((ε j : ℤ) : Ah(R)) * ((ε j : ℤ) : Ah(R)) = 1 := by
    rw [← Int.cast_mul, sec7e1_intUnit_sq, Int.cast_one]
  calc F.lift.shift (π j) b - b
      = algebraMap S Ah(R) h * F.lift.t (π j) * F.lift.partialOp (π j) b :=
        (F.lift.partial_difference (π j) b).symm
    _ = 1 * (algebraMap S Ah(R) h * F.lift.t (π j) * F.lift.partialOp (π j) b) := (one_mul _).symm
    _ = ((ε j : ℤ) : Ah(R)) * ((ε j : ℤ) : Ah(R)) *
          (algebraMap S Ah(R) h * F.lift.t (π j) * F.lift.partialOp (π j) b) := by rw [hsq]
    _ = algebraMap S Ah(R) h * (((ε j : ℤ) : Ah(R)) * F.lift.t (π j)) *
          (((ε j : ℤ) : Ah(R)) * F.lift.partialOp (π j) b) := by
        symm
        rw [mul_left_comm (algebraMap S Ah(R) h) ((ε j : ℤ) : Ah(R)),
          mul_assoc ((ε j : ℤ) : Ah(R)),
          mul_left_comm (algebraMap S Ah(R) h * F.lift.t (π j)) ((ε j : ℤ) : Ah(R)),
          ← mul_assoc ((ε j : ℤ) : Ah(R))]

private theorem sec7e1_signedRel_inv {d : ℕ} {R : Type} [CommRing R] (F F' : ZFrame d R)
    (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (hε : SignedRel F F' π ε) :
    SignedRel F' F π.symm (fun i ↦ ε (π.symm i)) := by
  intro i
  rw [hε (π.symm i), Equiv.apply_symm_apply, ← mul_assoc, ← Int.cast_mul, sec7e1_intUnit_sq,
    Int.cast_one, one_mul]

end Sec7e1SignedHelpers

/-- Paper: Complete proof of Lemma A.7.4.4, p. 583 ("its Jackson operator is `εⱼ∇_{q,π(j)}`. Substitution in
(7.4.1) gives `D'ⱼ = εⱼ D_{π(j)}`"). The operators `εⱼ D_{π(j)}` form a flat `q`-connection for `Y`. -/
theorem exists_signedConn (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (_hε : SignedRel F F' π ε) (X : TwObj (intDatum F)) :
    ∃ C : TwConn (intDatum F') X.M, ∀ j v, C.D j v = (ε j : ℤ) • X.conn.D (π j) v := by
  refine ⟨{
    D := fun j ↦ (ε j : ℤ) • X.conn.D (π j)
    comm := fun i j v ↦ by
      change (ε i : ℤ) • X.conn.D (π i) ((ε j : ℤ) • X.conn.D (π j) v) =
        (ε j : ℤ) • X.conn.D (π j) ((ε i : ℤ) • X.conn.D (π i) v)
      rw [map_zsmul, map_zsmul, X.conn.comm, smul_comm]
    leibniz := fun j b v ↦ by
      change (ε j : ℤ) • X.conn.D (π j) (b • v) =
        F'.lift.shift j b • ((ε j : ℤ) • X.conn.D (π j) v) + F'.lift.partialOp j b • v
      rw [X.conn.leibniz, smul_add, sec7e1_signed_shift F F' π ε _hε j,
        sec7e1_signed_partialOp F F' π ε _hε j b, smul_comm (ε j : ℤ), smul_assoc]
      rfl }, fun _ _ ↦ rfl⟩

/-- Paper: Complete Lemma A.7.4.4, p. 583. The connection `D'ⱼ = εⱼ D_{π(j)}`. -/
def signedConn (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (hε : SignedRel F F' π ε) (X : TwObj (intDatum F)) : TwConn (intDatum F') X.M :=
  (exists_signedConn F F' π ε hε X).choose

/-- Paper: Complete Lemma A.7.4.4, p. 583. Characterizing identity `D'ⱼ = εⱼ D_{π(j)}`. -/
theorem signedConn_spec (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (hε : SignedRel F F' π ε) (X : TwObj (intDatum F)) (j : Fin d) (v : X.M) :
    (signedConn F F' π ε hε X).D j v = (ε j : ℤ) • X.conn.D (π j) v :=
  (exists_signedConn F F' π ε hε X).choose_spec j v

/-- Paper: Complete Lemma A.7.4.4, p. 583. Horizontal maps stay horizontal for `D'ⱼ = εⱼ D_{π(j)}`. -/
theorem signed_horizontal (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (hε : SignedRel F F' π ε) {X Y : TwObj (intDatum F)} (u : X ⟶ Y) (j : Fin d) (v : X.M) :
    u.f ((signedConn F F' π ε hε X).D j v) = (signedConn F F' π ε hε Y).D j (u.f v) := by
  rw [signedConn_spec, signedConn_spec, map_zsmul, u.horizontal]

/-- Paper: Complete Lemma A.7.4.4, p. 583. The change-of-coordinates functor for a signed permutation. -/
@[expose] def signedFunctor (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (hε : SignedRel F F' π ε) : TwObj (intDatum F) ⥤ TwObj (intDatum F') :=
  TwObj.relabel (signedConn F F' π ε hε) (signed_horizontal F F' π ε hε)

/-- Paper: Complete Lemma A.7.4.4, p. 583, `lem:i7-signed-coordinate`, with its proof. For a signed permutation
`Yⱼ = εⱼT_{π(j)}` of étale coordinates (no coordinate need be a unit: the construction takes place
over `B`, including where a parameter vanishes) the induced functor is an equivalence, with
`1 + hYⱼD'ⱼ = G_{π(j)}`, and it preserves tensor products and the unit on the nose. -/
theorem signed_coordinate (F F' : ZFrame d R) (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (hε : SignedRel F F' π ε) :
    (signedFunctor F F' π ε hε).IsEquivalence ∧
    (∀ X j v, v + (intDatum F').c j • (signedConn F F' π ε hε X).D j v = X.dilation (π j) v) ∧
    (∀ X Y, (signedFunctor F F' π ε hε).obj (X.tensor Y) =
      ((signedFunctor F F' π ε hε).obj X).tensor ((signedFunctor F F' π ε hε).obj Y)) ∧
    (signedFunctor F F' π ε hε).obj (TwObj.unit _) = TwObj.unit _ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hε' := sec7e1_signedRel_inv F F' π ε hε
    exact sec7e1_relabel_isEquivalence
      (signedConn F F' π ε hε) (signed_horizontal F F' π ε hε)
      (signedConn F' F π.symm (fun k ↦ ε (π.symm k)) hε')
      (signed_horizontal F' F π.symm (fun k ↦ ε (π.symm k)) hε')
      (fun X i v ↦ by
        let X' : TwObj (intDatum F') := ⟨X.M, X.finite, X.projective, signedConn F F' π ε hε X⟩
        have h1 : (signedConn F' F π.symm (fun k ↦ ε (π.symm k)) hε' X').D i v =
            (ε (π.symm i) : ℤ) • (signedConn F F' π ε hε X).D (π.symm i) v :=
          signedConn_spec F' F π.symm (fun k ↦ ε (π.symm k)) hε' X' i v
        have h2 := signedConn_spec F F' π ε hε X (π.symm i) v
        rw [h1, h2, Equiv.apply_symm_apply, ← mul_zsmul, sec7e1_intUnit_sq, one_zsmul])
      (fun X j v ↦ by
        let X' : TwObj (intDatum F) :=
          ⟨X.M, X.finite, X.projective, signedConn F' F π.symm (fun k ↦ ε (π.symm k)) hε' X⟩
        have h1 : (signedConn F F' π ε hε X').D j v =
            (ε j : ℤ) • (signedConn F' F π.symm (fun k ↦ ε (π.symm k)) hε' X).D (π j) v :=
          signedConn_spec F F' π ε hε X' j v
        have h2 := signedConn_spec F' F π.symm (fun k ↦ ε (π.symm k)) hε' X (π j) v
        rw [h1, h2, Equiv.symm_apply_apply, ← mul_zsmul, sec7e1_intUnit_sq, one_zsmul])
  · intro X j v
    rw [signedConn_spec]
    change v + (algebraMap S Ah(R) h * F'.lift.t j) • ((ε j : ℤ) • X.conn.D (π j) v) =
      v + (algebraMap S Ah(R) h * F.lift.t (π j)) • X.conn.D (π j) v
    rw [sec7e1_signed_t F F' π ε hε j, ← Int.cast_smul_eq_zsmul Ah(R), smul_smul]
    have hsq : ((ε j : ℤ) : Ah(R)) * ((ε j : ℤ) : Ah(R)) = 1 := by
      rw [← Int.cast_mul, sec7e1_intUnit_sq, Int.cast_one]
    have hcoeff : algebraMap S Ah(R) h * (((ε j : ℤ) : Ah(R)) * F.lift.t (π j)) *
        ((ε j : ℤ) : Ah(R)) = algebraMap S Ah(R) h * F.lift.t (π j) := by
      rw [mul_left_comm (algebraMap S Ah(R) h), mul_comm (((ε j : ℤ) : Ah(R)) * _),
        ← mul_assoc, hsq, one_mul]
    rw [hcoeff]
  · intro X Y
    apply sec7e1_relabel_tensor
    intro j m n
    have hL : (signedConn F F' π ε hε (X.tensor Y)).D j (m ⊗ₜ[Ah(R)] n) =
        (ε j : ℤ) • twTensorD (intDatum F) X.conn Y.conn (π j) (m ⊗ₜ[Ah(R)] n) :=
      signedConn_spec F F' π ε hε (X.tensor Y) j (m ⊗ₜ[Ah(R)] n)
    rw [hL, signedConn_spec, signedConn_spec, twTensorD_tmul, smul_add, smul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    congr 1
    have hterm : ((ε j : ℤ) • X.conn.D (π j) m) ⊗ₜ[Ah(R)] ((ε j : ℤ) • Y.conn.D (π j) n) =
        X.conn.D (π j) m ⊗ₜ[Ah(R)] Y.conn.D (π j) n := by
      rcases Int.units_eq_one_or (ε j) with hεj | hεj
      · rw [hεj, Units.val_one, one_zsmul, one_zsmul]
      · rw [hεj, Units.val_neg, Units.val_one, neg_one_zsmul, neg_one_zsmul,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    rw [hterm]
    change (ε j : ℤ) • ((algebraMap S Ah(R) h * F.lift.t (π j)) •
        (X.conn.D (π j) m ⊗ₜ[Ah(R)] Y.conn.D (π j) n)) =
      (algebraMap S Ah(R) h * F'.lift.t j) • (X.conn.D (π j) m ⊗ₜ[Ah(R)] Y.conn.D (π j) n)
    rw [sec7e1_signed_t F F' π ε hε j, ← Int.cast_smul_eq_zsmul Ah(R), smul_smul]
    congr 1
    rw [mul_left_comm]
  · apply sec7e1_relabel_unit
    intro j b
    have hL : (signedConn F F' π ε hε (TwObj.unit (intDatum F))).D j b =
        (ε j : ℤ) • F.lift.partialOp (π j) b :=
      signedConn_spec F F' π ε hε (TwObj.unit (intDatum F)) j b
    exact hL.trans (sec7e1_signed_partialOp F F' π ε hε j b).symm

end Masullo.ADI.Scholze
