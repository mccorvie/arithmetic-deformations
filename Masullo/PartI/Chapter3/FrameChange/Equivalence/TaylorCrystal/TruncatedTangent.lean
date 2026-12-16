module

public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! Complete I.3.5.7. Tangent vectors on the unlocalized truncation.
This is the dual-number argument of FiniteLogarithm before the factorial
is inverted, with arbitrary target ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti TrivSqZeroExt
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
variable {d : ℕ} {A B : Type} [CommRing A] [CommRing B]
/-- A map to the dual numbers on the base of an étale chart has a unique lift
over a prescribed map on the chart. -/
private theorem dual_lift {P : Type} [CommRing P] (g : P →+* A) (hg : g.Etale)
    (p : A →+* B) (b : P →+* TrivSqZeroExt B B) (hb : ∀ x, (b x).fst = p (g x)) :
    ∃! u : A →+* TrivSqZeroExt B B, (∀ a, (u a).fst = p a) ∧ u.comp g = b := by
  let : Algebra P A := g.toAlgebra
  have : Algebra.Etale P A := hg
  let : Algebra P B := (p.comp g).toAlgebra
  let : Algebra P (TrivSqZeroExt B B) := b.toAlgebra
  let π : TrivSqZeroExt B B →ₐ[P] B :=
    { (fstHom B B B).toRingHom with commutes' := hb }
  let f : A →ₐ[P] B := { p with commutes' := fun _ => rfl }
  have hs : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2, kerIdeal_sq B B⟩
  let u := Algebra.FormallySmooth.liftOfSurjective f π hs hn
  have hu := Algebra.FormallySmooth.liftOfSurjective_apply f π hs hn
  refine ⟨u.toRingHom, ⟨hu, RingHom.ext u.commutes⟩, fun v hv => ?_⟩
  let v' : A →ₐ[P] TrivSqZeroExt B B := { v with commutes' := RingHom.congr_fun hv.2 }
  have e : v' = u := Algebra.FormallyUnramified.ext' π.toRingHom hn v' u
    (fun a => (hv.1 a).trans (hu a).symm)
  exact congrArg AlgHom.toRingHom e

/-- Specifying the tangent components on the coordinates and killing `h = q - 1`
specifies the entire map into the dual numbers. -/
private theorem chart_tangent [Algebra S A] (g : MvPolynomial (Fin d) S →ₐ[S] A)
    (hg : g.toRingHom.Etale) (p : A →+* B) (v : Fin d → B) :
    ∃! u : A →+* TrivSqZeroExt B B, (∀ a, (u a).fst = p a) ∧
      (u (algebraMap S A h)).snd = 0 ∧ ∀ j, (u (g (MvPolynomial.X j))).snd = v j := by
  let c := (inlHom B B).comp (p.comp (algebraMap S A))
  let b := MvPolynomial.eval₂Hom c (fun j => (p (g (MvPolynomial.X j)), v j))
  have hC (s) : b (MvPolynomial.C s) = c s := MvPolynomial.eval₂Hom_C _ _ _
  have hX (j) : b (MvPolynomial.X j) = (p (g (MvPolynomial.X j)), v j) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hb : (fstHom B B B).toRingHom.comp b = p.comp g.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun j => ?_)
    · rw [RingHom.comp_apply, hC]
      change p (algebraMap S A s) = p (g (algebraMap S _ s))
      rw [g.commutes]
    · rw [RingHom.comp_apply, hX]
      rfl
  obtain ⟨u, ⟨hu, hub⟩, uniq⟩ := dual_lift g.toRingHom hg p b (RingHom.congr_fun hb)
  have he (x) : u (g x) = b x := RingHom.congr_fun hub x
  refine ⟨u, ⟨hu, ?_, fun j => ?_⟩, fun w hw => uniq w ⟨hw.1, ?_⟩⟩
  · rw [← g.commutes h, MvPolynomial.algebraMap_eq, he, hC]
    rfl
  · rw [he, hX]
    rfl
  · have ec : w.comp (algebraMap S A) = c := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
      have eh : (w.comp (algebraMap S A)) h = c h := TrivSqZeroExt.ext (hw.1 _) hw.2.1
      rw [h, map_sub, map_one, map_sub, map_one] at eh
      exact sub_left_inj.mp eh
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun j => ?_)
    · rw [hC, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← MvPolynomial.algebraMap_eq, g.commutes]
      exact RingHom.congr_fun ec s
    · rw [hX]
      exact TrivSqZeroExt.ext (hw.1 _) (hw.2.2 j)

/-- Modulo a power of the defining principal ideal every completed element
has a representative in the original ring. -/
private theorem truncated_dense [Algebra S A] (m : ℕ) (y : hat(A)) :
    ∃ x : A, Ideal.Quotient.mk ((hIdeal(hat(A))) ^ m) (algebraMap A hat(A) x) =
      Ideal.Quotient.mk _ y := by
  let I : Ideal A := hIdeal(A)
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A m y)
  have e : (hIdeal(hat(A))) ^ m = (I ^ m).map (algebraMap A hat(A)) := by
    rw [Ideal.map_pow, show I = hIdeal(A) from rfl, Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply S A hat(A)]
  refine ⟨x, Ideal.Quotient.eq.mpr ?_⟩
  rw [e, ← Submodule.restrictScalars_mem A ((I ^ m).map _) _, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
    LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact (AdicCompletion.eval_of I A m x).trans hx

local notation "am(" R "," m ")" =>
  RingHom.comp (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) (algebraMap (S ⊗[ℤ] R) Ah(R))

theorem am_surjective (R : Type) [CommRing R] (m : ℕ) :
    Function.Surjective am(R,m) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact truncated_dense m z

private theorem am_lift (R : Type) [CommRing R] (m : ℕ) (T : Type) [CommRing T]
    (u : S ⊗[ℤ] R →+* T) (hu : u (algebraMap S (S ⊗[ℤ] R) h) ^ m = 0) :
    ∃ e : Am(R,m) →+* T, ∀ a, e (am(R,m) a) = u a := by
  let C := S ⊗[ℤ] R
  let I : Ideal C := hIdeal(C)
  have hk : ∀ a ∈ I ^ m, u a = 0 := by
    intro a ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow, hu, mul_zero]
  let f := (Ideal.Quotient.lift (I ^ m) u hk).comp (AdicCompletion.evalₐ I m).toRingHom
  have hf (a : C) : f (algebraMap C Ah(R) a) = u a := by
    change Ideal.Quotient.lift (I ^ m) u hk (AdicCompletion.evalₐ I m (AdicCompletion.of I C a)) = _
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk]
  have hf' : ∀ y ∈ (hIdeal(Ah(R))) ^ m, f y = 0 := by
    intro y hy
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [map_mul, map_pow, IsScalarTower.algebraMap_apply S C Ah(R) h, hf, hu, mul_zero]
  exact ⟨Ideal.Quotient.lift _ f hf',hf⟩

/-- The prescribed tangent component extends uniquely to the truncated ring. -/
theorem truncated_tangent {R : Type} [CommRing R] (G : ZFrame d R) (m : ℕ)
    (p : Am(R,m) →+* B) (v : Fin d → B) :
    ∃! u : Am(R,m) →+* TrivSqZeroExt B B, (∀ a, (u a).fst = p a) ∧
      (u (am(R,m) (algebraMap S (S ⊗[ℤ] R) h))).snd = 0 ∧
      ∀ j, (u (am(R,m) (G.lift.g (MvPolynomial.X j)))).snd = v j := by
  obtain ⟨u,⟨hf,hh,ht⟩,hu⟩ := chart_tangent G.lift.g G.lift.etale (p.comp am(R,m)) v
  have he : am(R,m) (algebraMap S (S ⊗[ℤ] R) h) ^ m = 0 := by
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
  have hn : u (algebraMap S (S ⊗[ℤ] R) h) ^ m = 0 := by
    have hr : u (algebraMap S (S ⊗[ℤ] R) h) =
        inlHom B B (p (am(R,m) (algebraMap S (S ⊗[ℤ] R) h))) := TrivSqZeroExt.ext (hf _) hh
    rw [hr,← map_pow,← map_pow,he,map_zero,map_zero]
  obtain ⟨g,hg⟩ := am_lift R m _ u hn
  refine ⟨g,⟨?_,by rw [hg,hh],fun j => by rw [hg,ht]⟩,?_⟩
  · intro a
    obtain ⟨x,rfl⟩ := am_surjective R m a
    rw [hg]
    exact hf x
  · intro l hl
    have h' : l.comp am(R,m) = u := hu _ ⟨fun x => hl.1 _,hl.2⟩
    exact RingHom.ext fun a => by
      obtain ⟨x,rfl⟩ := am_surjective R m a
      exact (RingHom.congr_fun h' x).trans (hg x).symm

end Masullo.ADII.Scholze.TaylorCrystal
