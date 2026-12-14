module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import Masullo.PartII.Chapter3.PrimewiseComparison.Base
public import Masullo.ArithmeticDeformations.IV.Sec2a
public import Mathlib.Data.Finsupp.Basic
import Masullo.ArithmeticDeformations.IV.CofaceBasis
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.QuotientMap

/-! §II.3.7.1. A criterion for comparison via a common free PD model
on the closed fibre. The two bases only have to respect cofaces. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology
open scoped Pointwise
universe u

section

variable {S : Type u} [CommRing S] {F D : CosimplicialObject (ModuleCat.{u} S)}

/-- Vertex-indexed direct sum with the given map as its zero summand. -/
@[expose] def HasCofaceBasis (f : F ⟶ D) : Prop :=
  ∃ (M : Type u) (_ : AddCommMonoid M)
    (ι : ∀ n : SimplexCategory, (Fin (n.len + 1) →₀ M) → (F.obj n ⟶ D.obj n)),
    (∀ n, Nonempty (IsColimit (Cofan.mk (f := fun _ : Fin (n.len + 1) →₀ M => F.obj n)
      (D.obj n) (ι n)))) ∧
    (∀ n, f.app n = ι n 0) ∧
    (∀ (n : ℕ) (i : Fin (n+2)) (s : Fin (n+1) →₀ M),
      ι ⦋n⦌ s ≫ D.δ i = F.δ i ≫ ι ⦋n+1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s))

/-- Factor through the free diagram via the relative Frobenius map and a
split specialization. Its section and the first map each admit a coface basis. -/
@[expose] def HasCofaceFactorization (f : F ⟶ D) : Prop :=
  ∃ (L : CosimplicialObject (ModuleCat.{u} S)) (j : F ⟶ L) (s : D ⟶ L) (q : L ⟶ D),
    HasCofaceBasis j ∧ HasCofaceBasis s ∧ s ≫ q = 𝟙 D ∧ j ≫ q = f

/-- Apply the vertex contraction to the specified basis. -/
theorem HasCofaceBasis.quasiIso {f : F ⟶ D} (h : HasCofaceBasis f) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map f) := by
  obtain ⟨M, _, ι, hc, h0, hf⟩ := h
  exact quasiIso_of_coface_basis f ι (fun n => (hc n).some) h0 hf

/-- Both inclusions induce quasi-isomorphisms, so the specialization
and its composite with the first inclusion do as well. -/
theorem HasCofaceFactorization.quasiIso {f : F ⟶ D} (h : HasCofaceFactorization f) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} S)).map f) := by
  obtain ⟨L, j, s, q, hj, hs, hr, rfl⟩ := h
  let K := alternatingCofaceMapComplex (ModuleCat.{u} S)
  have : QuasiIso (K.map j) := hj.quasiIso
  have : QuasiIso (K.map s) := hs.quasiIso
  have : QuasiIso (K.map q) := (quasiIso_iff_comp_left (K.map s) _).mp (by
    rw [← K.map_comp, hr, K.map_id]
    infer_instance)
  rw [Functor.map_comp]
  infer_instance

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "c(" T ")" => RingHom.comp (algebraMap B T) (algebraMap A B)
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I

variable (T : Type u) [CommRing T] [Algebra (CompletedBase G p) T]

private theorem sec5_complete_scalar (hc : IsAdicComplete ((H).map c(T)) T)
    (a : A) (ha : a ∈ H) :
    TauCeti.IsDerivedComplete (Ideal.span {algebraMap A B a}) T := by
  apply TauCeti.IsDerivedComplete.of_map (S := T)
  apply (TauCeti.IsDerivedComplete.of_isAdicComplete (I := (H).map c(T)) (M := T)).of_le
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem c(T) ha

private theorem sec5_regular_scalar (hf : c(T).Flat) {a : A} (ha : IsLeftRegular a) :
    IsSMulRegular T (algebraMap A B a) := by
  let := c(T).toAlgebra
  have : Module.Flat A T := hf
  exact (isSMulRegular_algebraMap_iff T).mp (ha.isSMulRegular.of_flat (S := T))

include N in
private theorem sec5_regular_mod (hf : c(T).Flat) (a : A) (hi : G.I = Ideal.span {a}) :
    IsSMulRegular (QuotSMulTop (algebraMap A B a) T) (p.val : B) := by
  let K := G.I.map c(T)
  let g := Ideal.quotientMap K c(T) Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat (A ⧸ G.I) (T ⧸ K) := RingHom.flat_quotientMap c(T) hf G.I
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hp : IsLeftRegular (p.val : A ⧸ G.I) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have he : (algebraMap A B a) • (⊤ : Submodule B T) = K.restrictScalars B := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map]
    simp only [K, hi, Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
  let e : QuotSMulTop (algebraMap A B a) T ≃ₗ[B] T ⧸ K :=
    (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv B K)
  apply (e.isSMulRegular_congr _).mpr
  apply (isSMulRegular_algebraMap_iff (T ⧸ K)).mp
  simpa only [map_natCast] using hp.isSMulRegular.of_flat (S := T ⧸ K)

include N in
private theorem sec5_single (hc : IsAdicComplete ((H).map c(T)) T) (hf : c(T).Flat)
    (hi : G.I = ⊥) :
    TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)}) T ∧ IsSMulRegular T (p.val : B) := by
  have he : N.d p = (p.val : A) := by
    have hd : N.d p - (p.val : A) ∈ G.I := Ideal.Quotient.eq.mp (by rw [map_natCast, N.residue])
    rw [hi, Ideal.mem_bot, sub_eq_zero] at hd
    exact hd
  have hr : IsLeftRegular (N.d p) := N.denom_regular p 0
  rw [he] at hr
  simpa only [map_natCast] using And.intro
    (sec5_complete_scalar p T hc _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p.val : A))))
    (sec5_regular_scalar p T hf hr)

include N in
private theorem sec5_double (hc : IsAdicComplete ((H).map c(T)) T) (hf : c(T).Flat)
    (a : A) (ha : IsLeftRegular a) (hi : G.I = Ideal.span {a}) :
    TauCeti.IsDerivedComplete (Ideal.span {algebraMap A B a}) T ∧
      IsSMulRegular T (algebraMap A B a) ∧
      TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)}) T ∧
      IsSMulRegular (QuotSMulTop (algebraMap A B a) T) (p.val : B) := by
  refine ⟨sec5_complete_scalar p T hc a (Ideal.mem_sup_right (by rw [hi]; exact Ideal.mem_span_singleton_self _)),
    sec5_regular_scalar p T hf ha, ?_, sec5_regular_mod N p T hf a hi⟩
  simpa only [map_natCast] using
    sec5_complete_scalar p T hc _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p.val : A)))

local notation "forgetAlg" => forget₂ (CommAlgCat B) (AlgCat B) ⋙
    forget₂ (AlgCat B) (ModuleCat B)

include N in
/-- A sufficient condition for the Theorem II.3.7.1.2 comparison. Flatness over A and
joint completeness give the lifting hypotheses for the actual alternating
complex, including the case where the base ideal vanishes. -/
theorem comparison_of_coface_factorization
    {F D : CosimplicialObject (CommAlgCat.{u} B)} (α : F ⟶ D)
    (hF : ∀ n, IsAdicComplete ((H).map c(F.obj n)) (F.obj n) ∧ c(F.obj n).Flat)
    (hD : ∀ n, IsAdicComplete ((H).map c(D.obj n)) (D.obj n) ∧ c(D.obj n).Flat)
    (h0 : G.I = ⊥ → HasCofaceFactorization
      (Functor.whiskerRight (Functor.whiskerRight α forgetAlg) (scalarReduction (p.val : B))))
    (h1 : ∀ a, IsLeftRegular a → G.I = Ideal.span {a} → HasCofaceFactorization
      (Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight α forgetAlg)
        (scalarReduction (algebraMap A B a))) (scalarReduction (p.val : B)))) :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} B)).map (Functor.whiskerRight α forgetAlg)) := by
  rcases N.principal with hi | ⟨a, ha, hi⟩
  · exact quasiIso_coface_of_reduction (p.val : B) (Functor.whiskerRight α forgetAlg)
      (fun n => sec5_single N p (F.obj n) (hF n).1 (hF n).2 hi)
      (fun n => sec5_single N p (D.obj n) (hD n).1 (hD n).2 hi) (h0 hi).quasiIso
  · exact quasiIso_coface_of_double_reduction (algebraMap A B a) (p.val : B)
      (Functor.whiskerRight α forgetAlg)
      (fun n => sec5_double N p (F.obj n) (hF n).1 (hF n).2 a ha hi)
      (fun n => sec5_double N p (D.obj n) (hD n).1 (hD n).2 a ha hi) (h1 a ha hi).quasiIso

local instance sec5_comparisonPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

include N in
/-- A marked bounded prism has the joint classical completeness required
for comparison. The two ideals on the base have cofinal powers. -/
theorem marked_joint_complete [TauCeti.DeltaRing p.val T] (Q : TauCeti.Prism p.val T) (hb : Q.IsBounded)
    (he : Q.ideal = ((G.J p).map (algebraMap A B)).map (algebraMap B T)) :
    IsAdicComplete ((H).map c(T)) T := by
  let J := Ideal.span {(p.val : A)} ⊔ G.J p
  rw [Ideal.map_map] at he
  have hd : Q.ideal = Ideal.span {c(T) (N.d p)} := by
    rw [he, ← N.generates p, Ideal.map_span, Set.image_singleton]
  have : IsAdicComplete (J.map c(T)) T := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, ← he]
    exact boundedPrism_complete Q hb ⟨_, hd⟩
  have h : (H).radical = J.radical := G.radical_eq p
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ (H).le_radical : (H) ≤ J.radical)
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h.symm ▸ J.le_radical : J ≤ (H).radical)
    ((Submodule.fg_span_singleton _).sup (G.fg_J p))
  apply IsAdicComplete.of_pow_le_of_pow_le (I := J.map c(T)) (k := m) (l := n)
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hm
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hn

end

end Masullo.ADIV.PrimeComparison
