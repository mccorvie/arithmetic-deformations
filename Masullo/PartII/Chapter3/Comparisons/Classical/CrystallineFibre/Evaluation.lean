module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.DeRham
import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.DividedPowers
import TauCeti.Algebra.Regular.NatCast
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.AdicCompletion
import StacksFrontier.RingTheory.Smooth.Lifting

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
Evaluation on a smooth lift and its first infinitesimal neighbourhood. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial TauCeti
open scoped Simplicial TensorProduct

universe u

section Eval

variable {S : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : S →+* P} {J : Ideal P} {hJ : S.ideal.map f ≤ J}
    (E : DividedPowerEnvelope S f J hJ)
    {T : Type u} [CommRing T]

private theorem pd_eval (hr : ∀ n : ℕ, IsSMulRegular T (n.factorial : T)) (b : P →+* T) (hb : J.map b ≤ factorialDvdPowIdeal T) :
    ∃! g : E.object →+* T, g.comp E.algebraMap.toRingHom = b := by
  let U := DividedPowerRing.of T (factorialDvdPowIdeal T) (dividedPowersFactorialDvdPowIdeal hr)
  have ha : S.dividedPowers.IsDPMorphism U.dividedPowers (b.comp f) :=
    DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv U a).symm t
  have hq : q.val.toRingHom.comp E.algebraMap.toRingHom = b := by
    have h := congrArg Subtype.val ((E.homEquiv U a).apply_symm_apply t)
    rw [E.homEquiv_apply] at h
    exact congrArg IdealPair.Hom.toRingHom h
  refine ⟨q.val.toRingHom, hq, fun g hg => ?_⟩
  have dp : E.object.dividedPowers.IsDPMorphism U.dividedPowers g :=
    DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E U (.mk' dp) q.val ?_ (hg.trans hq.symm))
  apply DividedPowers.DPMorphism.ext
  funext x
  exact (congrArg g (RingHom.congr_fun E.algebraMap_comp x).symm).trans
    ((RingHom.congr_fun (hg.trans hq.symm) (f x)).trans
      (congrArg q.val.toRingHom (RingHom.congr_fun E.algebraMap_comp x)))

end Eval

section Jets

open TrivSqZeroExt
variable {S L : Type u} [CommRing S] [CommRing L] [Algebra S L]
local notation "Ω" => KaehlerDifferential S L
local notation "J" => TrivSqZeroExt L Ω

private instance jetOp : Module Lᵐᵒᵖ Ω := Module.oppositeOfCommSemiring L Ω
private instance jetCentral : IsCentralScalar L Ω := Module.isCentralScalar_oppositeOfCommSemiring L Ω
private instance jetTower : IsScalarTower S Lᵐᵒᵖ Ω :=
  ⟨fun a b m => smul_assoc a b.unop m⟩

private def firstJet (S L : Type u) [CommRing S] [CommRing L] [Algebra S L] :
    L →ₐ[S] TrivSqZeroExt L (KaehlerDifferential S L) where
  toFun x := ⟨x, KaehlerDifferential.D S L x⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_one' := TrivSqZeroExt.ext rfl (Derivation.map_one_eq_zero _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' _ _ := TrivSqZeroExt.ext rfl (Derivation.leibniz _ _ _)
  commutes' _ := TrivSqZeroExt.ext rfl (Derivation.map_algebraMap _ _)

private theorem jet_mem {y : J} (hy : y.fst ∈ factorialDvdPowIdeal L) :
    y ∈ factorialDvdPowIdeal J := by
  rw [← inl_fst_add_inr_snd_eq y]
  refine Ideal.add_mem _ ((factorialDvdPowIdeal_le_comap (inlHom L Ω)) hy) ?_
  rw [mem_factorialDvdPowIdeal]
  rintro (_ | _ | n)
  · rw [Nat.factorial_zero, Nat.cast_one]
    exact one_dvd _
  · rw [Nat.factorial_one, Nat.cast_one]
    exact one_dvd _
  · rw [pow_add _ n 2, sq, inr_mul_inr, mul_zero]
    exact dvd_zero _

private theorem jet_regular [Algebra.Smooth S L]
    (hr : ∀ n : ℕ, IsSMulRegular S (n.factorial : S)) :
    ∀ n : ℕ, IsSMulRegular J (n.factorial : J) := by
  have : Module.Flat L Ω := Module.Flat.of_projective
  have : Module.Flat S Ω := Module.Flat.trans S L _
  intro n
  have hl : IsSMulRegular L (n.factorial : S) :=
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr n))
  have hm : IsSMulRegular Ω (n.factorial : S) :=
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr n))
  rw [← map_natCast (algebraMap S J), isSMulRegular_algebraMap_iff]
  exact fun _ _ e => TrivSqZeroExt.ext (hl (congrArg fst e)) (hm (congrArg snd e))

end Jets

section Polynomial

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
    {L : Type u} [CommRing L] [Algebra s.A L]
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n))
attribute [local instance] tensorPowerEnvelopeAlgebra

private theorem polynomial_eval {T : Type u} [CommRing T] [Algebra s.A T]
    (hr : ∀ n : ℕ, IsSMulRegular T (n.factorial : T))
    (n : ℕ) (v : Fin (n+1) × ι → T)
    (hv : ∀ z ∈ RingHom.ker (tensorPowerPresentation s f n).toRingHom,
      aeval v z ∈ factorialDvdPowIdeal T) :
    ∃! g : (E n).object →ₐ[s.A] T, ∀ i, g (j n (X i)) = v i := by
  let b := (aeval (R := s.A) v).toRingHom
  obtain ⟨g, hg, hu⟩ := pd_eval (E n) hr b (Ideal.map_le_iff_le_comap.mpr hv)
  have ha (a : s.A) : g (algebraMap s.A (E n).object a) = algebraMap s.A T a := by
    change g ((E n).structureMap.toRingHom a) = _
    rw [← (E n).algebraMap_comp]
    exact (RingHom.congr_fun hg (C a)).trans ((aeval (R := s.A) v).commutes a)
  refine ⟨{ g with commutes' := ha }, fun i => (RingHom.congr_fun hg (X i)).trans (aeval_X v i), ?_⟩
  intro k hk
  apply AlgHom.toRingHom_injective
  apply hu
  apply MvPolynomial.ringHom_ext
  · intro a
    change k (j n (C a)) = _
    rw [show j n (C a) = algebraMap s.A (E n).object a from
      RingHom.congr_fun (E n).algebraMap_comp a, k.commutes]
    exact ((aeval (R := s.A) v).commutes a).symm
  · intro i
    exact (hk i).trans (aeval_X v i).symm

private theorem image_mem (e : L →ₐ[s.A] s.C) (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (n : ℕ) (z : MvPolynomial (Fin (n + 1) × ι) s.A)
    (hz : z ∈ RingHom.ker (tensorPowerPresentation s f n).toRingHom) :
    aeval (fun i : Fin (n+1) × ι => x i.2) z ∈ factorialDvdPowIdeal L := by
  have h : e.comp (aeval (fun i : Fin (n + 1) × ι => x i.2)) =
      tensorPowerPresentation s f n := by
    rw [hx]
    ext i
    simp [tensorPowerPresentation]
  apply he
  change (e.comp (aeval (fun i : Fin (n + 1) × ι => x i.2))) z = 0
  rw [h]
  exact hz

open TrivSqZeroExt
local notation "Ω" => KaehlerDifferential s.A L
local notation "J" => TrivSqZeroExt L Ω

variable [Algebra.Smooth s.A L]

private theorem eval_zero (e : L →ₐ[s.A] s.C) (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (hr : ∀ n : ℕ, IsSMulRegular s.A (n.factorial : s.A)) :
    ∃! g : (E 0).object →ₐ[s.A] L, ∀ i : Fin 1 × ι, g (j 0 (X i)) = x i.2 := by
  have hl (n : ℕ) : IsSMulRegular L (n.factorial : L) := by
    rw [← map_natCast (algebraMap s.A L), isSMulRegular_algebraMap_iff]
    exact Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr n))
  exact polynomial_eval s f hl 0 _ (image_mem s f e he x hx 0)

private theorem eval_first (e : L →ₐ[s.A] s.C) (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (hr : ∀ n : ℕ, IsSMulRegular s.A (n.factorial : s.A)) :
    ∃ g : (E 1).object →ₐ[s.A] J, ∀ i : Fin 2 × ι, g (j 1 (X i)) =
      if i.1 = 0 then inl (x i.2) else firstJet s.A L (x i.2) := by
  let v : Fin 2 × ι → J :=
    fun i => if i.1 = 0 then inl (x i.2) else firstJet s.A L (x i.2)
  apply (polynomial_eval s f (jet_regular (L := L) hr) 1 v ?_).exists
  intro z hz
  have h : (fstHom s.A L Ω).comp (aeval v) = aeval (fun i : Fin 2 × ι => x i.2) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    dsimp only [v]
    split <;> rfl
  apply jet_mem
  change ((fstHom s.A L Ω).comp (aeval v)) z ∈ _
  rw [h]
  exact image_mem s f e he x hx 1 z hz



local notation:max "δ" i:arg => SimplexCategory.δ (n := 0) (i : Fin 2)
local notation:max "d" i:arg => envelopeReindexAlgHom s f (δ i)

/-- Evaluation on the ordinary PD envelopes in degrees zero and one.
The two vertices evaluate at the given point and at its first jet. Taking
the square-zero coordinate of the alternating difference gives the
universal derivation, including on divided powers of relations. If the
point coordinates generate the lift, both comparisons are surjective. -/
theorem crystallineFirstOrder (e : L →ₐ[s.A] s.C) (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (hr : ∀ n : ℕ, IsSMulRegular s.A (n.factorial : s.A)) :
    ∃ (g : (E 0).object →ₐ[s.A] L) (b : (E 1).object →ₗ[s.A] Ω),
      (∀ i : Fin 1 × ι, g (j 0 (X i)) = x i.2) ∧
      (∀ i : Fin 2 × ι, b (j 1 (X i)) =
        if i.1 = 0 then 0 else KaehlerDifferential.D s.A L (x i.2)) ∧
      (∀ z, b (d 0 z - d 1 z) = KaehlerDifferential.D s.A L (g z)) ∧
      (Algebra.adjoin s.A (Set.range x) = ⊤ → Function.Surjective g ∧ Function.Surjective b) := by
  obtain ⟨g, hg, _⟩ := eval_zero s f e he x hx hr
  obtain ⟨u, hu⟩ := eval_first s f e he x hx hr
  have heq (a : L →ₐ[s.A] J) (ha : ∀ y, (a y).fst = y) (i : Fin 2)
      (hi : ∀ t : Fin 1 × ι, u (j 1 (X (simplexVariableMap (δ i) t))) = a (x t.2)) :
      u.comp (d i) = a.comp g := by
    let v := fun t : Fin 1 × ι => a (x t.2)
    have hv (z : MvPolynomial (Fin 1 × ι) s.A)
        (hz : z ∈ RingHom.ker (tensorPowerPresentation s f 0).toRingHom) :
        aeval v z ∈ factorialDvdPowIdeal J := by
      have h : (fstHom s.A L Ω).comp (aeval v) = aeval (fun t : Fin 1 × ι => x t.2) := by
        ext t
        rw [AlgHom.comp_apply, aeval_X, aeval_X]
        exact ha _
      apply jet_mem
      change ((fstHom s.A L Ω).comp (aeval v)) z ∈ _
      rw [h]
      exact image_mem s f e he x hx 0 z hz
    apply (polynomial_eval s f (jet_regular (L := L) hr) 0 v hv).unique
    · intro t
      change u ((envelopeReindex s f (δ i)).val (j 0 (X t))) = _
      rw [envelopeReindex_polynomial, rename_X]
      exact hi t
    · intro t
      rw [AlgHom.comp_apply, hg]
  have h₀ := heq (firstJet s.A L) (fun _ => rfl) 0 (by
    rintro ⟨t, y⟩
    fin_cases t
    rw [hu]
    rfl)
  have h₁ := heq (inlAlgHom s.A L Ω) (fun _ => rfl) 1 (by
    rintro ⟨t, y⟩
    fin_cases t
    rw [hu]
    rfl)
  let b := ((sndHom L Ω).restrictScalars s.A).comp u.toLinearMap
  have hd (z) : b (d 0 z - d 1 z) = KaehlerDifferential.D s.A L (g z) := by
    change (u _).snd = _
    rw [map_sub, show u (d 0 z) = firstJet s.A L (g z) from DFunLike.congr_fun h₀ z,
      show u (d 1 z) = inl (g z) from DFunLike.congr_fun h₁ z, snd_sub, snd_inl, sub_zero]
    rfl
  refine ⟨g, b, hg, ?_, hd, ?_⟩
  · intro i
    change (u _).snd = _
    rw [hu]
    split <;> rfl
  · intro hgen
    have hs : Function.Surjective g := by
      have h : Algebra.adjoin s.A (Set.range x) ≤ g.range := by
        apply Algebra.adjoin_le
        rintro _ ⟨i, rfl⟩
        exact ⟨j 0 (X (0,i)), hg (0,i)⟩
      rw [hgen] at h
      exact fun y => h (Algebra.mem_top : y ∈ (⊤ : Subalgebra s.A L))
    refine ⟨hs, fun y => ?_⟩
    have hy : y ∈ Submodule.span L (Set.range (KaehlerDifferential.D s.A L)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨z, rfl⟩ := ht
      obtain ⟨a, rfl⟩ := hs z
      exact ⟨_, hd a⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ h k =>
      obtain ⟨z, rfl⟩ := h
      obtain ⟨w, rfl⟩ := k
      exact ⟨z + w, map_add _ _ _⟩
    | smul t _ _ h =>
      obtain ⟨z, rfl⟩ := h
      obtain ⟨w, rfl⟩ := hs t
      refine ⟨d 1 w * z, ?_⟩
      change (u _).snd = g w • (u z).snd
      rw [map_mul, show u (d 1 w) = inl (g w) from DFunLike.congr_fun h₁ w,
        snd_mul, snd_inl, fst_inl, smul_zero, add_zero]

section Interpolation

variable {T : Type u} [CommRing T] [Algebra s.A T]
    [IsAdicComplete (Ideal.span {(s.p : T)}) T]
local notation "F" => factorialDvdPowIdeal T
local notation "q" => Ideal.Quotient.mkₐ s.A F

private theorem smooth_lift (v : L →ₐ[s.A] T ⧸ F) :
    ∃ w : L →ₐ[s.A] T, ∀ z, q (w z) = v z := by
  let I := Ideal.span {(s.p : T)}
  let h : I ≤ F := span_natCast_le_factorialDvdPowIdeal T s.p
  let c : T ⧸ I →ₐ[s.A] T ⧸ F := Ideal.Quotient.factorₐ s.A h
  have hc : Function.Surjective c := Ideal.Quotient.factor_surjective h
  have hn : Ideal.IsLocallyNilpotent (RingHom.ker c) := by
    intro z hz
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ht : t ∈ F := Ideal.Quotient.eq_zero_iff_mem.mp (show q t = 0 from hz)
    exact ⟨s.p, (map_pow (Ideal.Quotient.mk I) t s.p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (pow_mem_span_natCast_of_mem_factorialDvdPowIdeal ht s.prime.out.ne_zero))⟩
  let i := Ideal.quotientKerAlgEquivOfSurjective (f := c) hc
  obtain ⟨a, ha⟩ := main_theorem07K4 s.A L _ (RingHom.ker c) hn (i.symm.toAlgHom.comp v)
  obtain ⟨w, hw⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete a
  refine ⟨w, fun z => ?_⟩
  exact (congrArg c (DFunLike.congr_fun hw z)).trans
    ((Ideal.quotientKerAlgEquivOfSurjective_mk (f := c) hc (a z)).symm.trans
      ((congrArg i (DFunLike.congr_fun ha z)).trans (i.apply_symm_apply (v z))))

private theorem residue_point (hf : Function.Surjective f)
    (r : (E 0).object →ₐ[s.A] T) :
    ∃ u : s.C →ₐ[s.A] T ⧸ F, ∀ i, u (f (X i)) = q (r (j 0 (X (0,i)))) := by
  let a : MvPolynomial (Fin 1 × ι) s.A →ₐ[s.A] (E 0).object :=
    { j 0 with commutes' := fun y => RingHom.congr_fun (E 0).algebraMap_comp y }
  let b := (q).comp (r.comp a)
  have hb : RingHom.ker (tensorPowerPresentation s f 0).toRingHom ≤ RingHom.ker b.toRingHom := by
    intro z hz
    have hz' := (E 0).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((factorialDvdPowIdeal_le_comap r.toRingHom)
      ((E 0).object.dividedPowers.le_factorialDvdPowIdeal hz'))
  let h := tensorPowerPresentation_surjective s f hf 0
  refine ⟨AlgHom.liftOfSurjective _ h b hb, fun i => ?_⟩
  have hi : tensorPowerPresentation s f 0 (X (0,i)) = f (X i) := by
    simp [tensorPowerPresentation]
  rw [← hi, AlgHom.liftOfSurjective_apply]
  rfl

private theorem interpolate_point (u : s.C →ₐ[s.A] T ⧸ F)
    (hr : ∀ n : ℕ, IsSMulRegular T (n.factorial : T)) (n : ℕ)
    (v : Fin (n+1) × ι → T) (hv : ∀ i, q (v i) = u (f (X i.2))) :
    ∃! g : (E n).object →ₐ[s.A] T, ∀ i, g (j n (X i)) = v i := by
  apply polynomial_eval s f hr n v
  intro z hz
  have h : (q).comp (aeval v) = u.comp (tensorPowerPresentation s f n) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, hv, tensorPowerPresentation, rename_X]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((q).comp (aeval v)) z = 0
  rw [h, AlgHom.comp_apply, show tensorPowerPresentation s f n z = 0 from hz, map_zero]

/-- An evaluation at a smooth lift can be joined to any evaluation into
a p-complete algebra with regular factorials. The resulting map on the
two-vertex envelope restricts on one face to the original evaluation
and on the other to a map factoring through the lift. -/
theorem crystallineInterpolation (hf : Function.Surjective f)
    (e : L →ₐ[s.A] s.C) (x : ι → L) (hx : f = e.comp (aeval x))
    (g : (E 0).object →ₐ[s.A] L) (hg : ∀ i : Fin 1 × ι, g (j 0 (X i)) = x i.2)
    (r : (E 0).object →ₐ[s.A] T)
    (hr : ∀ n : ℕ, IsSMulRegular T (n.factorial : T)) :
    ∃ (w : L →ₐ[s.A] T) (b : (E 1).object →ₐ[s.A] T),
      ∀ z, b (d 0 z - d 1 z) + w (g z) = r z := by
  obtain ⟨u, hu⟩ := residue_point s f hf r
  obtain ⟨w, hw⟩ := smooth_lift s (u.comp e)
  let y (i : ι) := r (j 0 (X (0,i)))
  have hv (i : ι) : q (w (x i)) = u (f (X i)) := by
    rw [hw, hx, AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
  let v := fun t : Fin 2 × ι => if t.1 = 0 then w (x t.2) else y t.2
  obtain ⟨b, hb, _⟩ := interpolate_point s f u hr 1 v (by
    intro i
    dsimp only [v]
    split
    · exact hv _
    · exact (hu _).symm)
  have h₀ : b.comp (d 0) = r := by
    apply (interpolate_point s f u hr 0 (fun t => y t.2) (fun t => (hu _).symm)).unique
    · rintro ⟨i,t⟩
      change b ((envelopeReindex s f (δ 0)).val (j 0 (X (i,t)))) = _
      rw [envelopeReindex_polynomial, rename_X, hb]
      fin_cases i
      rfl
    · rintro ⟨i,t⟩
      fin_cases i
      rfl
  have h₁ : b.comp (d 1) = w.comp g := by
    apply (interpolate_point s f u hr 0 (fun t => w (x t.2)) (fun t => hv _)).unique
    · rintro ⟨i,t⟩
      change b ((envelopeReindex s f (δ 1)).val (j 0 (X (i,t)))) = _
      rw [envelopeReindex_polynomial, rename_X, hb]
      fin_cases i
      rfl
    · intro i
      rw [AlgHom.comp_apply, hg]
  refine ⟨w, b, fun z => ?_⟩
  rw [map_sub, show b (d 0 z) = r z from DFunLike.congr_fun h₀ z,
    show b (d 1 z) = w (g z) from DFunLike.congr_fun h₁ z, sub_add_cancel]

end Interpolation

end Polynomial

end Masullo.ADIV.PrimeComparison
