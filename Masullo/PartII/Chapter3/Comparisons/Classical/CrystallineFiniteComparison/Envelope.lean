module

public import Masullo.PartII.Chapter3.Comparisons.Classical.FinitePDDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms
import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
ADIV 5.3.1, pp. 30–31 and Complete II.3.8.2.1, p. 208.
Change of PD base for the actual diagonal chart. We retain the maps on
variables before reduction, where torsion-freeness gives uniqueness.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (C : DiagonalChart f)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "D" n:arg => ordinaryPDAlgebra C n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (DiagonalChart.pdEnvelope C n))

open MvPolynomial
attribute [local instance] crystallineBaseFactPrime

local notation:max "hat" U:arg => AdicCompletion (pI U) U
local notation:max "inc" U:arg => algebraMap U (hat U)
/-- Sections with the algebra structure coming from the fixed morphism to Spec A₀. -/
@[expose] public def sections : CommAlgCat.{u} A₀ :=
  letI := (openScalars f C.U).toAlgebra
  CommAlgCat.of A₀ Γ(X, C.U)

local notation "U" => sections C

variable [Smooth f]

/-- Use the generators of the diagonal chart in the smooth affine comparison. -/
@[expose] public def chart : Chart G U where
  smooth := show (openScalars f C.U).Smooth from
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) C.affine le_top)
  generators := C.V
  generate := by
    let := (openScalars f C.U).toAlgebra
    have hr : (aeval («R» := A₀) (Subtype.val : C.V → U)).range = ⊤ :=
      (AlgHom.range_eq_top _).mpr C.generates
    rwa [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype, Finset.setOfPred_mem] at hr
  toric i := C.polynomialLambda i N
  adams i k hk := (C.lambda_exists i N).exists.choose_spec ⟨k, Nat.pos_of_ne_zero hk⟩

/-- The residue map and divided powers for this affine open. -/
@[expose] public def fibre : CrystallineFibre G U p :=
  (crystallineFibre_exists N p).some

local notation "V" => chart N C
local notation "W" => fibre p N C
local notation "s₀" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "hf" => CrystallineFibre.presentation_surjective N W V
local notation "ΔC" => CrystallineFibre.diagram N W V
local notation:max "T" n:arg => pAdicCompletedTensorPowerEnvelope s₀ ε hf n
local notation:max "J" n:arg => tensorPowerEnvelopeMap s₀ ε hf n

include N in
private theorem regular (n : ℕ) : IsLeftRegular (p.val : (C.pdEnvelope n).object) := by
  let E := C.envelope n N
  let L := G.I.map (algebraMap A E)
  let g := Ideal.quotientMap L (algebraMap A E) Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat A₀ (E ⧸ L) := RingHom.flat_quotientMap (algebraMap A E)
    (RingHom.flat_algebraMap_iff.mpr (C.envelope_flat n N)) G.I
  have : IsAddTorsionFree A₀ := N.torsionFree
  have hp : IsLeftRegular (p.val : A₀) := by
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have hr : IsLeftRegular (p.val : E ⧸ L) := by
    simpa only [map_natCast] using (hp.isSMulRegular.of_flat («S» := E ⧸ L)).isLeftRegular
  obtain ⟨e, -⟩ := C.discrete_fibre n N
  intro x y h
  apply e.symm.injective
  apply hr
  simpa only [map_mul, map_natCast] using congrArg e.symm h

private theorem transport (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (g : MvPolynomial ι s.A →ₐ[s.A] s.C) (hg : Function.Surjective g) (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n+1) × ι) s.A))
    (hI : s.A.ideal.map MvPolynomial.C ≤ I)
    (he : I = RingHom.ker (tensorPowerPresentation s g n).toRingHom)
    {M L : Type u} [CommRing M] [CommRing L] (q : L →+* s.A)
    (c : L →+* M) (v : Fin (n+1) × ι → M) :
    let E := ordinaryEnvelope s.A MvPolynomial.C I hI
    let P := E.object.carrier
    let Q := AdicCompletion (Ideal.span {(s.p : P)}) P
    (∃ e : M ≃+* Q, (∀ b, e (c b) = algebraMap P Q (E.structureMap (q b))) ∧
        ∀ i, e (v i) = algebraMap P Q (E.algebraMap.toRingHom (MvPolynomial.X i))) →
    ∃ e : M ≃+* pAdicCompletedTensorPowerEnvelope s g hg n,
      (∀ b, e (c b) = algebraMap s.A _ (q b)) ∧
        ∀ i, e (v i) = tensorPowerEnvelopeMap s g hg n (MvPolynomial.X i) := by
  subst I
  intro _ _ _ h
  exact h

private theorem equiv_exists (n : ℕ) :
    ∃ e : hat (D n) ≃+* T n,
      (∀ b : A₀, e (inc (D n) (algebraMap A₀ (D n) b)) = algebraMap (s₀).A (T n) (ρ b)) ∧
      ∀ i : Fin (n+1) × C.V, e (inc (D n) (j n (MvPolynomial.X i))) = J n (MvPolynomial.X i) := by
  let a := eval₂Hom (openScalars f C.U) (fun i : Fin (n+1) × C.V => i.2.val)
  let q : MvPolynomial (Fin (n+1) × C.V) S →+* U ⧸ pI U :=
    (tensorPowerPresentation s₀ ε n).toRingHom
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨z, rfl⟩ := C.generates y
    exact ⟨rename (fun t => ((0 : Fin (n+1)), t)) z, eval₂Hom_rename _ _ _ _⟩
  have hqC (b : A₀) : q (MvPolynomial.C (ρ b)) = Ideal.Quotient.mk (pI U) (a (MvPolynomial.C b)) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    unfold a
    rw [eval₂Hom_C]
    exact ((tensorPowerPresentation s₀ ε n).commutes _).trans ((W).residue_coeff x)
  have hqX (i : Fin (n+1) × C.V) :
      q (MvPolynomial.X i) = Ideal.Quotient.mk (pI U) (a (MvPolynomial.X i)) := by
    change (ε) (rename Prod.snd (MvPolynomial.X i)) = _
    erw [rename_X]
    exact (aeval_X («R» := (s₀).A) (S₁ := (s₀).C)
      (fun t : C.V => Ideal.Quotient.mk (pI U) t.val) i.2).trans
      (congrArg (Ideal.Quotient.mk (pI U)) (eval₂Hom_X' (openScalars f C.U)
        (fun z : Fin (n+1) × C.V => z.2.val) i).symm)
  obtain ⟨σ,hσ⟩ := crystallineBase_completion p N
  have h := (toricFibre_equiv (W).powers ρ σ hσ (Equiv.refl _) a ha q hqC hqX
    (C.pdEnvelope n) (regular p N C n)).2
  have hi : (RingHom.ker q).map (rename (id : Fin (n+1) × C.V → _)).toRingHom ⊔
      (pI S).map MvPolynomial.C = RingHom.ker q := by
    rw [show (rename («R» := S) (id : Fin (n+1) × C.V → _)).toRingHom = RingHom.id _ from
      RingHom.ext rename_id_apply, Ideal.map_id, sup_eq_left]
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    exact (map_natCast (Ideal.Quotient.mk (pI U)) p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  exact transport s₀ ε hf n _ le_sup_right hi ρ
    ((inc (D n)).comp (algebraMap A₀ (D n))) (fun i => inc (D n) (j n (MvPolynomial.X i))) h


/-- The completed PD envelope over A₀ identified with the crystalline
diagonal over S, by the original presentation. -/
public def envelopeEquiv (n : ℕ) : hat (D n) ≃+* (ΔC).obj ⦋n⦌ :=
  (equiv_exists p N C n).choose

/-- The ordinary diagonal in the completed crystalline diagonal. -/
@[expose] public def toEnvelope (n : ℕ) : D n →+* (ΔC).obj ⦋n⦌ :=
  (envelopeEquiv p N C n).toRingHom.comp (inc (D n))

/-- Coefficients map by the ordinary completion homomorphism. -/
public theorem toEnvelope_scalar (n : ℕ) (b : A₀) :
    toEnvelope p N C n (algebraMap A₀ (D n) b) = algebraMap S ((ΔC).obj ⦋n⦌) (ρ b) :=
  (equiv_exists p N C n).choose_spec.1 b

/-- Each coordinate is sent to its unraised counterpart at the same vertex. -/
public theorem toEnvelope_variable (n : ℕ) (i : Fin (n+1) × C.V) :
    toEnvelope p N C n (j n (MvPolynomial.X i)) = J n (MvPolynomial.X i) :=
  (equiv_exists p N C n).choose_spec.2 i

/-- The crystalline terms are p-torsion-free and complete. -/
public theorem terms (a : SimplexCategory) :
    IsAdicComplete (pI S) ((ΔC).obj a) ∧ IsSMulRegular ((ΔC).obj a) (p.val : S) := by
  obtain ⟨_,Z,_,hZ⟩ := resolutions_exist N (V) p
  exact crystallineChart_terms W Z hZ a

local notation:max "incl" n:arg => toEnvelope p N C n

/-- The change of presentation respects every coface and codegeneracy,
prior to passing to finite quotients. -/
public theorem toEnvelope_simplex {a b : SimplexCategory} (θ : a ⟶ b) (x : D a.len) :
    incl b.len (ordinaryPDMap (leOfHom (𝟙 C)) θ x) = ((ΔC).map θ).hom (incl a.len x) := by
  let l := (incl b.len).comp (ordinaryPDMap (leOfHom (𝟙 C)) θ)
  let r := ((ΔC).map θ).hom.toRingHom.comp (incl a.len)
  have h : l.comp (j a.len) = r.comp (j a.len) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz := RingHom.congr_fun (C.pdEnvelope a.len).algebraMap_comp z
      refine (congrArg l hz).trans (Eq.trans ?_ (congrArg r hz.symm))
      exact (congrArg (incl b.len) (ordinaryPDMap_scalar (leOfHom (𝟙 C)) θ z)).trans
        ((toEnvelope_scalar p N C b.len z).trans
          (((congrArg ((ΔC).map θ).hom (toEnvelope_scalar p N C a.len z)).trans
            (((ΔC).map θ).hom.commutes _)).symm))
    · intro i
      refine (congrArg (incl b.len) (ordinaryPDMap_X (leOfHom (𝟙 C)) θ i)).trans ?_
      refine (toEnvelope_variable p N C b.len _).trans ?_
      refine Eq.trans ?_ ((congrArg ((ΔC).map θ).hom (toEnvelope_variable p N C a.len i)).trans
        (completedPDChart_variable s₀ ε hf θ i)).symm
      refine congrArg (fun k => J b.len (MvPolynomial.X k)) (Prod.ext rfl (Subtype.ext ?_))
      change X.presheaf.map (𝟙 (Opposite.op C.U)) i.2.val = i.2.val
      rw [CategoryTheory.Functor.map_id]
      rfl
  obtain ⟨k,hk,z,hz⟩ := crystallineEnvelope_multiple (C.pdEnvelope a.len) x
  have ht : IsSMulRegular ((ΔC).obj b) (k : S) := by
    have hp := (isSMulRegular_algebraMap_iff ((ΔC).obj b)).mpr (terms p N C b).2
    rw [map_natCast] at hp
    rw [← isSMulRegular_algebraMap_iff ((ΔC).obj b), map_natCast]
    refine hp.natCast_of_coprime_isUnit (fun t hcop => ?_) hk
    rw [← map_natCast (algebraMap S ((ΔC).obj b))]
    exact (crystallineBase_isUnit p N t hcop).map _
  apply ht
  change (k : S) • l x = (k : S) • r x
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  refine (map_nsmul l k x).symm.trans (Eq.trans ?_ (map_nsmul r k x))
  exact (congrArg l hz.symm).trans ((RingHom.congr_fun h z).trans (congrArg r hz))

/-- The comparison of the literal p-power quotient rings. -/
public theorem quotient_equiv (n m : ℕ) :
    ∃ e : (D n ⧸ pI (D n) ^ m) ≃+* ((ΔC).obj ⦋n⦌ ⧸ pI ((ΔC).obj ⦋n⦌) ^ m),
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (incl n x) := by
  let σ := envelopeEquiv p N C n
  let L := (pI (D n)).map (inc (D n))
  have hj : pI (D n) ^ m ≤ (L ^ m).comap (inc (D n)) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  let e := RingEquiv.ofBijective (Ideal.quotientMap (L ^ m) (inc (D n)) hj)
    (AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton _) m)
  have hL : pI ((ΔC).obj ⦋n⦌) ^ m = (L ^ m).map σ.toRingHom := by
    dsimp only [L]
    rw [Ideal.map_pow, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨e.trans (Ideal.quotientEquiv _ _ σ hL), fun x =>
    Ideal.quotientEquiv_mk _ _ σ hL (inc (D n) x)⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
