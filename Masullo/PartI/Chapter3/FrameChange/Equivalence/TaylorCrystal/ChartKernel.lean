module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartReduction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LatticeExact

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. Characterizing finite reductions of the single chart by their values on the coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

local notation "D(" R ")" => S ⊗[ℤ] R
local notation "J(" p "," R ")" => Ideal.span {((p : ℕ) : D(R)),algebraMap S D(R) h}
local notation "W(" p "," R ")" => AdicCompletion J(p,R) D(R)

variable {e p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G : ZFrame e R}
    (H : Chart G p)

theorem chart_ext_nil {B : Type} [CommRing B] [IsAdicComplete (pI(p,B)) B]
    (f g : H.T.B →+* B) (he : f.comp H.a = g.comp H.a)
    (m : ℕ) (hn : f (H.a u(R)) ^ m = 0) : f = g := by
  let I := pI(p,B) ⊔ Ideal.span {f (H.a u(R))}
  have : IsAdicComplete I B := IsAdicComplete.sup_span_singleton_of_pow_mem
    (k := m) (by rw [hn];exact Ideal.zero_mem _)
  let v := algebraMap D(R) W(p,R)
  let b := (f.comp H.a).comp (algebraMap D(R) Ah(R))
  have hf : (f.comp H.ring.toRingHom).comp v = b := RingHom.ext fun x =>
    congrArg f (H.coeff x).symm
  have hg : (g.comp H.ring.toRingHom).comp v = b := RingHom.ext fun x =>
    (congrArg g (H.coeff x).symm).trans (RingHom.congr_fun he.symm _)
  have aux (w : W(p,R) →+* B) (hw : w.comp v = b) : (J(p,R)).map v ≤ I.comap w := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,hw,Ideal.map_span,Set.image_insert_eq,
      Set.image_singleton,map_natCast,Ideal.span_insert]
    change pI(p,B) ⊔ Ideal.span {f (H.a (algebraMap D(R) Ah(R) (algebraMap S D(R) h)))} ≤ I
    rw [← IsScalarTower.algebraMap_apply]
  have eq := AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
    (aux _ hf) (aux _ hg) (hf.trans hg.symm)
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := H.ring.surjective x
  exact RingHom.congr_fun eq y

theorem chart_kernel (m : ℕ) (t : H.T.B →+* L(R,m,p)) (ht : t.comp H.a = π(R,m,p))
    (x : H.T.B) (hx : t x = 0) : H.a u(R) ^ m ∣ x := by
  have := test_complete_p H.T
  have := H.noeth
  let I := Ideal.span {H.a u(R) ^ m}
  let q := Ideal.Quotient.mk I
  have hc : IsAdicComplete ((pI(p,H.T.B)).map (algebraMap H.T.B (H.T.B ⧸ I))) (H.T.B ⧸ I) :=
    (IsAdicComplete.map_algebraMap_iff (pI(p,H.T.B)) (H.T.B ⧸ I)).mpr
      (IsAdicComplete.of_finite (pI(p,H.T.B)) _)
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hc
  have hn : q (H.a u(R)) ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hz : ∀ z ∈ (hIdeal(Ah(R))) ^ m, (q.comp H.a) z = 0 := by
    rw [Ideal.span_singleton_pow]
    intro z hz
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul,map_pow,RingHom.comp_apply,hn,zero_mul]
  let k := Ideal.Quotient.lift _ (q.comp H.a) hz
  have hk : (pI(p,Am(R,m))).map k ≤ pI(p,H.T.B ⧸ I) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  let s := AdicCompletion.liftOfComplete k hk
  have hs : s.comp π(R,m,p) = q.comp H.a := RingHom.ext fun y =>
    AdicCompletion.liftOfComplete_algebraMap k hk (Ideal.Quotient.mk _ y)
  have he : q = s.comp t := chart_ext_nil H _ _ (by rw [RingHom.comp_assoc,ht,hs]) m hn
  have hy : q x = 0 := by rw [he,RingHom.comp_apply,hx,map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)

end Masullo.ADII.Scholze.TaylorCrystal
