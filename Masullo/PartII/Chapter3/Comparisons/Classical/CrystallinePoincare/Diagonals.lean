module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Cochains
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Integration
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Rows
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! The PD columns with the last vertex free, and all earlier vertices held fixed. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory HomologicalComplex exteriorPower
open scoped TensorProduct Classical

universe u

open Crystalline DividedPowers SimplexCategory MvPolynomial
open scoped Simplicial Pointwise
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
local notation:max "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "K" => Functor.obj (affineCochains S) (ordinaryPDChart s f)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (s.p : S)) (ComplexShape.up ℕ)
local notation "u₀" => ιMulti S 0 (Fin.elim0 : Fin 0 → ι →₀ S)

/-- Differentiate in the last slot of the ordinary PD envelope. -/
@[expose] public def lastD (n : ℕ) (i : ι) : R n →ₗ[S] R n :=
  partialD (E n) (Fin.last n,i)

/-- Last-slot derivatives modulo p. -/
@[expose] public def modLastD (n : ℕ) (i : ι) : T n →ₗ[S] T n :=
  modD (E n) s.p (Fin.last n,i)

local notation:max "d" n:arg => lastD s f n
local notation:max "D" n:arg => modLastD s f n

/-- Compute the reduced derivative on a lift. -/
public theorem modLastD_mk (n : ℕ) (i : ι) (x : R n) :
    D n i (π n x) = π n (d n i x) := modD_mk (E n) s.p _ _

/-- Mixed partials commute before reduction. -/
public theorem lastD_comm (n : ℕ) (i j : ι) (x : R n) :
    d n i (d n j x) = d n j (d n i x) :=
  congrFun (envelopeDelta_comm (E n) (Fin.last n,i) (Fin.last n,j)) x

/-- Mixed partials commute modulo p. -/
public theorem modLastD_comm (n : ℕ) (i j : ι) (x : T n) :
    D n i (D n j x) = D n j (D n i x) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [modLastD_mk, lastD_comm s f n i j]

/-- Product rule for the last partial. -/
public theorem lastD_mul (n : ℕ) (i : ι) (x y : R n) :
    d n i (x*y) = x * d n i y + y * d n i x := by
  obtain ⟨δ,hδ,-⟩ := PDCoordinate.delta_spec (E n) (Fin.last n,i)
  have h := δ.leibniz x y
  simp only [hδ, smul_eq_mul] at h
  exact h

local notation "r" => envelopeReindexAlgHom s f

/-- Action of a substitution on coordinates. -/
public theorem coord_map {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (k : Fin (n+1)) (i : ι) :
    r θ (Y n (k,i)) = Y m (θ.toOrderHom k,i) := by
  change (envelopeReindex s f θ).val ((E n).algebraMap.toRingHom (X (k,i))) = _
  rw [envelopeReindex_polynomial, rename_X]
  rfl

private theorem derivative_map {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : ι) (x : R n) :
    d m i (r θ x) = ∑ j : Fin (n+1) × ι, r θ (envelopeDelta (E n) j x) *
      (if (Fin.last m,i) = (θ.toOrderHom j.1,j.2) then 1 else 0) := by
  obtain ⟨δ,hδ,-⟩ := PDCoordinate.delta_spec (E m) (Fin.last m,i)
  have h := envelopeTaylor_derivation (E n) (E m).object (envelopeReindex s f θ).val (R m)
  rw [(envelopeReindex s f θ).property] at h
  refine (hδ _).symm.trans ((h δ x).trans (Finset.sum_congr rfl ?_))
  rintro ⟨k,j⟩ _
  change r θ _ * δ (r θ (Y n (k,j))) = _
  rw [hδ, coord_map, envelopeDelta_coord]

/-- Substitutions preserving the last slot with singleton preimage
commute with the partials in that slot. -/
public theorem lastD_map {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (hθ : ∀ k, Fin.last m = θ.toOrderHom k ↔ Fin.last n = k) (i : ι) (x : R n) :
    d m i (r θ x) = r θ (d n i x) := by
  rw [derivative_map]
  have he (j : Fin (n+1) × ι) :
      (Fin.last m,i) = (θ.toOrderHom j.1,j.2) ↔ (Fin.last n,i) = j := by
    rcases j with ⟨k,l⟩
    simp only [Prod.mk.injEq, hθ]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The last coface has constant image. -/
public theorem lastD_skip (n : ℕ) (i : ι) (x : R n) :
    d (n+1) i (r (δ (Fin.last (n+1))) x) = 0 := by
  rw [derivative_map]
  apply Finset.sum_eq_zero
  rintro ⟨k,j⟩ _
  rw [ite_eq_right, mul_zero]
  exact fun h => Fin.castSucc_ne_last k ((Fin.succAbove_last_apply k).symm.trans
    (congrArg Prod.fst h).symm)

private def reset (n : ℕ) : ⦋n+1⦌ ⟶ ⦋n+1⦌ := σ (Fin.last n) ≫ δ (Fin.last (n+1))

private theorem reset_mem (n : ℕ) (j : Fin (n+2) × ι) :
    (envelopeReindex s f (reset n)).val (Y (n+1) j) - Y (n+1) j ∈ (E (n+1)).object.ideal := by
  rcases j with ⟨k,i⟩
  change r (reset n) (Y (n+1) (k,i)) - _ ∈ _
  rw [coord_map]
  change (E (n+1)).algebraMap.toRingHom (X _) - (E (n+1)).algebraMap.toRingHom (X _) ∈ _
  rw [← map_sub]
  apply (E (n+1)).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  rw [RingHom.mem_ker]
  change f (rename Prod.snd (MvPolynomial.X ((reset n).toOrderHom k,i) - MvPolynomial.X (k,i))) = 0
  rw [map_sub, rename_X, rename_X, sub_self, map_zero]

private theorem reset_delta (n : ℕ) (i j : ι) :
    envelopeDelta (E (n+1)) (Fin.last (n+1),i)
      ((envelopeReindex s f (reset n)).val (Y (n+1) (Fin.last (n+1),j))) = 0 := by
  exact (congrArg (d (n+1) i) (envelopeReindex_comp s f _ _ _)).trans
    (lastD_skip s f n i _)

/-- Integrate the last vertex from the preceding vertex, one variable at a time. -/
public theorem last_primitive (n : ℕ) (i : ι) :
    ∃ I : T (n+1) →ₗ[S] T (n+1), (∀ x, D (n+1) i (I x) = x) ∧
      ∀ j, i ≠ j → ∀ x, D (n+1) j (I x) = I (D (n+1) j x) := by
  obtain ⟨I,hI,hc⟩ := primitive (E (n+1)) s.p (envelopeReindex s f (reset n)).val
    (envelopeReindex s f (reset n)).property (reset_mem s f n) (Fin.last (n+1),i)
    (reset_delta s f n i i)
  exact ⟨I,hI,fun j hj => hc (Fin.last (n+1),j)
    (fun he => hj (congrArg Prod.snd he.symm)) (reset_delta s f n j i)⟩

local notation:max "Rₚ" θ:arg => reduce s.p (AlgHom.toLinearMap (r θ))

/-- Last-slot constants are precisely the elements coming from the preceding
envelope, including in characteristic p. -/
public theorem last_constants (n : ℕ) (x : T (n+1)) :
    (∀ i, D (n+1) i x = 0) ↔ ∃ y, Rₚ (δ (Fin.last (n+1))) y = x := by
  constructor
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hx
    refine ⟨Rₚ (σ (Fin.last n)) (π (n+1) x), ?_⟩
    rw [reduce_mk, reduce_mk]
    let t := Finset.univ.image (fun i : ι => (Fin.last (n+1),i))
    have ht (k i) : (k,i) ∈ t ↔ k = Fin.last (n+1) := by simp [t, eq_comm]
    have he : π (n+1) ((envelopeReindex s f (reset n)).val x) = π (n+1) x := by
      apply fixed (E (n+1)) s.p _ (envelopeReindex s f (reset n)).property (reset_mem s f n) t
      · rintro ⟨k,i⟩ hk
        change r (reset n) (Y (n+1) (k,i)) = _
        rw [coord_map]
        have h : k ≠ Fin.last (n+1) := mt (ht k i).mpr hk
        change Y (n+1) ((Fin.last (n+1)).succAbove ((Fin.last n).predAbove k),i) = _
        rw [Fin.succAbove_last_apply, Fin.predAbove_last_of_ne_last h, Fin.castSucc_castPred]
      · rintro ⟨k,i⟩ hk
        obtain rfl := (ht k i).mp hk
        exact hx i
    exact (congrArg (π (n+1)) (envelopeReindex_comp s f (σ (Fin.last n))
      (δ (Fin.last (n+1))) x).symm).trans he
  · rintro ⟨y,rfl⟩ i
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [reduce_mk, modLastD_mk, AlgHom.toLinearMap_apply, lastD_skip, map_zero]

/-- Exactness in positive form degrees for each PD column modulo p. -/
public theorem column_exact (n q : ℕ)
    (z : T (n+1) ⊗[S] Ω (q+1)) (hz : slotD (D (n+1)) (q+1) z = 0) :
    ∃ y, slotD (D (n+1)) q y = z := by
  choose H hH hc using last_primitive s f n
  exact SlotKoszul.positive _ H _ (slotD_apply _) (slotD_sq _ (modLastD_comm s f (n+1)))
    hH hc q z hz

private theorem coefficient_equiv (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) :
    ∃ e : QuotSMulTop (p : A) B ≃ₗ[A] (B ⧸ Ideal.span {(p : B)}),
      ∀ x, e (Submodule.Quotient.mk x) = Ideal.Quotient.mk _ x := by
  have he : (p : A) • (⊤ : Submodule A B) = (Ideal.span {(p : B)}).restrictScalars A := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton]
    simp only [Submodule.mem_top, true_and, Algebra.smul_def, map_natCast, dvd_def, eq_comm]
  exact ⟨Submodule.quotEquivOfEqRestrictScalars _ _ he,
    Submodule.quotEquivOfEqRestrictScalars_mk _ _ he⟩

local notation:max "F" n:arg i:arg => Rₚ (δ (n := n) i)
local notation:max "m" n:arg => Rₚ (σ (Fin.last n))

private theorem coface_comm (n : ℕ) (i : Fin (n+1)) (j : ι) (x : T n) :
    D (n+1) j (F n i.castSucc x) = F n i.castSucc (D n j x) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduce_mk, modLastD_mk, modLastD_mk, reduce_mk, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply]
  apply congrArg (π (n+1))
  apply lastD_map
  intro k
  exact eq_comm.trans ((Fin.succAbove_eq_last_iff (Fin.castSucc_ne_last i)).trans eq_comm)

private theorem reduced_comp {a b c : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (φ : ⦋b⦌ ⟶ ⦋c⦌) (x : T a) :
    Rₚ φ (Rₚ θ x) = Rₚ (θ ≫ φ) x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduce_mk, reduce_mk, reduce_mk]
  exact congrArg (π c) (envelopeReindex_comp s f θ φ x).symm

private theorem reduced_id (n : ℕ) (x : T n) : Rₚ (𝟙 ⦋n⦌) x = x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduce_mk]
  exact congrArg (π n) (envelopeReindex_id s f ⦋n⦌ x)


/-- Apply the explicit staircase on the reduced diagonals. It suffices to
identify its values on lifts and the evaluation on the column with one vertex. -/
public theorem diagonal_quasi {L : CochainComplex (ModuleCat.{u} S) ℕ}
    (a : column (D 0) (modLastD_comm s f 0) ⟶ L) (ha : QuasiIso a)
    (g : (red).obj K ⟶ L)
    (hg : ∀ n (x : R n), g.f n (Submodule.Quotient.mk x) =
      staircase (fun k => column (D k) (modLastD_comm s f k))
        (fun k q => (m k).rTensor (Ω q)) a n n 0 (Nat.zero_add n) (π n x ⊗ₜ[S] u₀)) :
    QuasiIso g := by
  choose e he using fun n => coefficient_equiv S (R n) s.p
  let b : ∀ n, ((red).obj K).X n ≃ₗ[S] T n := e
  have hd (n : ℕ) (x : ((red).obj K).X n) :
      b (n+1) (((red).obj K).d n (n+1) x) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • F n i (b n x) := by
    obtain ⟨x,rfl⟩ := ((s.p : S) • (⊤ : Submodule S (R n))).mkQ_surjective x
    let q := Ideal.Quotient.mkₐ S (P (n+1))
    change e (n+1) (Submodule.Quotient.mk (((K).d n (n+1)).hom x)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • F n i (e n (Submodule.Quotient.mk x))
    rw [he n x]
    refine (he (n+1) (((K).d n (n+1)).hom x)).trans ?_
    have ht := (affineCochains_d_apply (ordinaryPDChart s f) n x).trans
      (diagonalDifferential_apply (ordinaryPDChart s f) n x)
    refine (congrArg q ht).trans ?_
    change q (∑ i : Fin (n+2), (-1 : ℤ)^i.val • r (δ i) x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, reduce_mk]; rfl
  refine vertex_quasi (M := fun k => T k) (fun n i => F n i) (fun k => m k)
    b (modLastD s f) ?_ ?_ ?_ hd (modLastD_comm s f) (coface_comm s f)
    (last_constants s f) ?_ (last_primitive s f) a ha g ?_
  · intro n x
    rw [reduced_comp, δ_comp_σ_self, reduced_id]
  · intro n i x
    have h := δ_comp_σ_of_le (i := i.castSucc) (j := Fin.last n)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
    rw [Fin.succ_last] at h
    rw [reduced_comp, reduced_comp, h]
  · intro n i x
    have h := δ_comp_δ (i := i) (j := Fin.last (n+1)) (Fin.le_last _)
    rw [Fin.succ_last] at h
    rw [reduced_comp, reduced_comp, h]
  · intro n x
    rw [reduced_comp, δ_comp_σ_succ' (show Fin.last (n+1) = (Fin.last n).succ from rfl),
      reduced_id]
  · intro n x
    obtain ⟨x,rfl⟩ := ((s.p : S) • (⊤ : Submodule S (R n))).mkQ_surjective x
    exact (hg n x).trans (congrArg (fun z : T n => staircase
      (fun k => column (D k) (modLastD_comm s f k)) (fun k q => (m k).rTensor (Ω q)) a n n 0 (Nat.zero_add n)
      (z ⊗ₜ[S] u₀)) (he n x).symm)

end Masullo.ADIV.PrimeComparison.Poincare
