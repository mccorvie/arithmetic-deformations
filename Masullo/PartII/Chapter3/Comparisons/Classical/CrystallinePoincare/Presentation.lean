module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Evaluation
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Lift
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Smooth
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Words

/-! PD Poincaré comparison for a finite presentation of a smooth lift. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory exteriorPower
open scoped TensorProduct Classical

universe u

open Crystalline DividedPowers MvPolynomial
open scoped Pointwise
attribute [local instance] tensorPowerEnvelopeAlgebra dpMorphismRingHomClass

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u} [Fintype ι]
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)

local notation "S" => DividedPowerRing.carrier s.A
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "P" n:arg => Ideal.span {(s.p : R n)}
local notation:max "T" n:arg => (R n ⧸ P n)
local notation:max "π" n:arg => Ideal.Quotient.mk (P n)
local notation:max "Y" n:arg => envelopeCoord (E n)
local notation:max "d" n:arg => lastD s f n
local notation:max "D" n:arg => modLastD s f n
local notation:max "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "K" => Functor.obj (affineCochains S) (ordinaryPDChart s f)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (s.p : S)) (ComplexShape.up ℕ)

local notation "γ" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (E 0))
local notation "y₀" => fun i : ι => π 0 (Y 0 (Fin.last 0,i))

private theorem coord_paths (u : T 0 → T 0) (U : DPMorphism (γ) (γ))
    (hU : U.comp (E 0).structureMap = (E 0).structureMap)
    (hm : ∀ i, U (Y 0 i) - Y 0 i ∈ (E 0).object.ideal)
    (hg : ∀ x, π 0 (U x) = u (π 0 x)) :
    let z := fun (b : Finset ι) i => if i ∈ b then u ((y₀) i) else (y₀) i
    ∃ F : Finset ι → T 0 → T 0, (∀ x, F ∅ x = x) ∧ (∀ x, F Finset.univ x = u x) ∧
      ∀ b i, i ∉ b → ∃ I : T 0 →ₗ[S] T 0, (∀ x, I (D 0 i x) = F (insert i b) x - F b x) ∧
        ∀ x k, D 0 k (I x) = (∑ j, I (D 0 j x) * D 0 k (z b j)) +
          F (insert i b) x * D 0 k (z (insert i b) i - z b i) := by
  intro z
  let : DecidableEq (Fin (0+1) × ι) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨G,h0,h1,hI⟩ := paths (E 0) s.p U hU hm
  let j : ι → Fin (0+1) × ι := fun i => (Fin.last 0,i)
  let t (b : Finset ι) := b.image j
  have hmem (b i) : j i ∈ t b ↔ i ∈ b := by simp [t,j]
  refine ⟨fun b => G (t b), ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rw [show t ∅ = ∅ from Finset.image_empty _, h0]
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (h1 _ ?_ x).trans (hg x)
    rintro ⟨k,i⟩ hn
    have hk : k = Fin.last 0 := Fin.ext (by have hk : k.val < 1 := k.isLt; omega)
    subst k
    exact (hn ((hmem _ i).mpr (Finset.mem_univ _))).elim
  · intro b i hi
    obtain ⟨I,h,h'⟩ := hI (t b) (j i) (mt (hmem _ i).mp hi)
    have ht : t (insert i b) = insert (j i) (t b) := Finset.image_insert ..
    refine ⟨I, fun x => by dsimp only; rw [ht]; exact h x, fun x k => ?_⟩
    dsimp only
    rw [ht]
    have H := h' x (j k)
    rw [Fintype.sum_prod_type, Fin.sum_univ_one] at H
    have hmem' (i) : ((0 : Fin 1),i) ∈ t b ↔ i ∈ b := hmem b i
    simp only [z, Finset.mem_insert_self, ite_true, hmem', hmem, hg] at H ⊢
    exact H

private theorem reduced_mul (i : ι) (x y : T 0) :
    D 0 i (x*y) = x * D 0 i y + y * D 0 i x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, modLastD_mk, lastD_mul, map_add, map_mul, map_mul, modLastD_mk, modLastD_mk]

private theorem reduced_coord (i j : ι) : D 0 i ((y₀) j) = if i = j then 1 else 0 := by
  dsimp only
  rw [modLastD_mk]
  refine (congrArg (π 0) (envelopeDelta_coord (E 0) (Fin.last 0,i) (Fin.last 0,j))).trans ?_
  simp only [Prod.mk.injEq, true_and, apply_ite (π 0), map_one, map_zero]

variable {L : Type u} [CommRing L] [Algebra s.A L] [Algebra.Smooth s.A L]
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation "diffL" => KaehlerDifferential.D S L
local notation "πL" => Ideal.Quotient.mk (Ideal.span {(s.p : L)})
local notation "r₀" => Ideal.Quotient.mkₐ S (P 0)
local notation "Pol" => MvPolynomial ι S
local notation "v₀" => fun z : Pol => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E 0)) (mvPolynomialCoprojection S (0 : Fin 1) z)

private theorem eval_mod (hA : s.A.ideal = Ideal.span {(s.p : S)})
    (v : ι → L) (ε : R 0 →ₐ[S] L) (hs : Function.Surjective ε)
    (hε : ∀ z, ε ((v₀) z) = aeval v z)
    (hk : RingHom.ker ((πL).comp ε.toRingHom) = (E 0).object.ideal)
    (hd : ∀ x, diffL (ε x) = ∑ i, ε (d 0 i x) • diffL (v i))
    (a : column (d 0) (lastD_comm s f 0) ⟶ DR)
    (ha : ∀ q (x : R 0) (w : Fin q → ι), a.f q
      (x ⊗ₜ[S] ιMulti S q (fun k => Finsupp.single (w k) 1)) =
        ε x • ιMulti L q (diffL ∘ v ∘ w)) :
    ∃ a' : column (D 0) (modLastD_comm s f 0) ⟶ (red).obj DR, QuasiIso a' ∧
      ∀ q (z : R 0 ⊗[S] Ω q), a'.f q ((r₀).toLinearMap.rTensor _ z) =
        ((s.p : S) • (⊤ : Submodule S (⋀[L]^q Ω[L⁄S]))).mkQ (a.f q z) := by
  let : Fact s.p.Prime := s.prime
  obtain ⟨e,he,b,hb,U,hU,hm,hg⟩ :=
    smooth_section (E 0) s.p hA ε.toRingHom hs ε.commutes hk
  refine evaluation_mod (d 0) ε v s.p (r₀) (D 0) (lastD_comm s f 0) hd a ha
    Ideal.Quotient.mk_surjective (modLastD_mk s f 0) (modLastD_comm s f 0)
    (reduced_mul s f) e he (y₀) (reduced_coord s f) ?_ b hb
    (coord_paths s f (b.comp e) U hU hm hg)
  intro i
  refine (he _).trans (congrArg (πL) ?_)
  have h := hε (X i)
  simp only [mvPolynomialCoprojection, rename_X, aeval_X] at h
  exact h

/-- The ordinary PD Poincaré lemma modulo p for the ordered comparison
attached to a smooth lift and a generating family lifting its presentation. -/
public theorem presentation (hA : s.A.ideal = Ideal.span {(s.p : S)})
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (v : ι → L) (hv : Function.Surjective (aeval («R» := S) v))
    (w : (L ⧸ Ideal.span {(s.p : L)}) ≃+* s.C)
    (hw : ∀ z, w (πL (aeval v z)) = f z)
    (g : K ⟶ DR)
    (hg : ∀ n (b : Fin (n+1) → Pol), g.f n (crystallineWord s f b) =
      aeval v (b 0) • ιMulti L n (fun i => diffL (aeval v (b i.succ)))) :
    QuasiIso ((red).map g) := by
  obtain ⟨ε,hs,hε,hk,hd⟩ := augmentation s f hA hr v hv w hw
  obtain ⟨a,ha,hm⟩ := evaluation (d 0) ε v (lastD_comm s f 0) hd
  obtain ⟨a',hq,ha'⟩ := eval_mod s f hA v ε hs hε hk hd a ha
  refine comparison s f v a hr ?_ ?_ g hg a' hq ha'
  · have h := ha 0 1 Fin.elim0
    rw [map_one, one_smul] at h
    have e : (fun k : Fin 0 => Finsupp.single (Fin.elim0 k : ι) (1 : S)) =
        Fin.elim0 := funext fun k => k.elim0
    rw [e] at h
    exact h.trans (congrArg (ιMulti L 0) (funext fun k => k.elim0))
  · intro q x z
    have h := hm q ((v₀) x) z
    rw [hε] at h
    exact h

end Masullo.ADIV.PrimeComparison.Poincare
