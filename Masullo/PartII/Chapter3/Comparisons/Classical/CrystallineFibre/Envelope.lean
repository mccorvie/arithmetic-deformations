module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.Envelope
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The crystalline specialization as the cosimplicial completed PD envelope
of the ordinary polynomial presentation. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

section Presentation

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
  (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
local notation:max "T" h:arg n:arg => pAdicCompletedTensorPowerEnvelope s f h n
local notation:max "j" h:arg n:arg => tensorPowerEnvelopeMap s f h n

private theorem presentation_scalar (hf : Function.Surjective f) (n : ℕ) (x : s.A) :
    j hf n (C x) = algebraMap s.A (T hf n) x :=
  congrArg (algebraMap (tensorPowerEnvelope s f n).object (T hf n))
    (RingHom.congr_fun (tensorPowerEnvelope s f n).algebraMap_comp x)

/-- The completed polynomial PD envelopes of the tensor powers, retaining
the algebra structure over the divided power base in the entire diagram. -/
@[expose] def completedPDChart (hf : Function.Surjective f) : CosimplicialObject (CommAlgCat.{u} s.A) where
  obj a := CommAlgCat.of s.A (T hf a.len)
  map {a b} θ := CommAlgCat.ofHom
    (show T hf a.len →ₐ[s.A] T hf b.len from
      { ((cosimplicialEnvelopeRing s f hf).map θ).hom with
        commutes' := fun x => by
          rw [← presentation_scalar, ← presentation_scalar]
          exact (cosimplicialEnvelopeRing_map_polynomial s f hf θ (C x)).trans
            (congrArg (j hf b.len) (rename_C _ _)) })
  map_id a := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    have h := ConcreteCategory.congr_hom ((cosimplicialEnvelopeRing s f hf).map_id a)
    exact h
  map_comp θ φ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    have h := ConcreteCategory.congr_hom ((cosimplicialEnvelopeRing s f hf).map_comp θ φ)
    exact h

/-- Formula for arbitrary substitutions of the vertices, before taking the
alternating sum. -/
theorem completedPDChart_variable (hf : Function.Surjective f) {a b : SimplexCategory} (θ : a ⟶ b)
    (i : Fin (a.len + 1) × ι) :
    ((completedPDChart s f hf).map θ).hom (j hf a.len (X i)) =
      j hf b.len (X (θ.toOrderHom i.1, i.2)) :=
  (cosimplicialEnvelopeRing_map_polynomial s f hf θ (X i)).trans
    (congrArg (j hf b.len) (rename_X _ _))

private theorem chart_ext (hf : Function.Surjective f) {n : ℕ} {Y : Type u} [CommRing Y] [Algebra s.A Y]
    [IsAdicComplete (Ideal.span {(s.p : Y)}) Y] (hr : IsLeftRegular (s.p : Y))
    (g k : T hf n →ₐ[s.A] Y) (h : ∀ i, g (j hf n (X i)) = k (j hf n (X i))) :
    g = k := by
  apply AlgHom.toRingHom_injective
  apply completedPD_ext (tensorPowerEnvelope s f n) hr
  apply MvPolynomial.ringHom_ext
  · intro x
    change g (j hf n (C x)) = k (j hf n (C x))
    rw [presentation_scalar, g.commutes, k.commutes]
  · exact h

/-- Transport the description on the coefficients and variables across an
equality of presenting ideals. -/
private theorem transport_envelope (hf : Function.Surjective f) (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n+1) × ι) s.A))
    (hI : s.A.ideal.map C ≤ I)
    (he : I = RingHom.ker (tensorPowerPresentation s f n).toRingHom)
    {M L : Type u} [CommRing M] [CommRing L] (q : L →+* s.A)
    (c : L →+* M) (v : Fin (n+1) × ι → M) :
    let E := ordinaryEnvelope s.A C I hI
    let P := E.object.carrier
    let Q := AdicCompletion (Ideal.span {(s.p : P)}) P
    IsLeftRegular (s.p : Q) ∧
      (∃! e : M ≃+* Q, (∀ b, e (c b) = algebraMap P Q (E.structureMap (q b))) ∧
        ∀ i, e (v i) = algebraMap P Q (E.algebraMap.toRingHom (X i))) →
    IsLeftRegular (s.p : T hf n) ∧
      ∃ e : M ≃+* T hf n, (∀ b, e (c b) = algebraMap s.A (T hf n) (q b)) ∧
        ∀ i, e (v i) = j hf n (X i) := by
  subst I
  rintro _ _ _ ⟨hr, e, he, _⟩
  exact ⟨hr, e, he⟩

end Presentation

section Ordinary

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "qr" => Ideal.Quotient.mk (pI R)

variable (N : Normalization G) (W : CrystallineFibre G R p)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The affine crystalline situation over
(S,pS) with closed fibre R/p and the ordinary coefficient homomorphism. -/
@[expose] def CrystallineFibre.situation : AffineCrystallineSituation.{u,u} where
  p := p.val
  prime := ⟨p.property⟩
  A := DividedPowerRing.of S (pI S) W.powers
  C := R ⧸ pI R
  algebraAtPrime := crystallineBaseAlgebra p N
  algebraC := W.residue.toAlgebra
  ideal_map_eq_bot := by
    change Ideal.map W.residue (pI S) = ⊥
    have hp : (p.val : R ⧸ pI R) = 0 := (map_natCast (qr) p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    rw [Ideal.map_span, Set.image_singleton, map_natCast, hp, Ideal.span_singleton_zero]
  prime_nilpotent := by
    rw [← map_natCast (qr), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (p.val : R))]
    exact IsNilpotent.zero

variable (V : Chart G R)
local notation "𝓢" => CrystallineFibre.situation N W

/-- The polynomial presentation sends the generators to their ordinary
reductions, with no Frobenius applied. -/
@[expose] def CrystallineFibre.presentation :
    MvPolynomial V.generators (𝓢).A →ₐ[(𝓢).A] (𝓢).C :=
  aeval (fun v : V.generators => qr (v : R))

local notation "ε" => CrystallineFibre.presentation N W V
local notation:max "Vars" n:arg => Fin (n+1) × V.generators

private theorem tensor_presentation (n : ℕ) :
    (tensorPowerPresentation 𝓢 ε n).toRingHom =
      eval₂Hom W.residue (fun i : Vars n => qr i.2.val) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    exact ((tensorPowerPresentation 𝓢 ε n).commutes x).trans (eval₂Hom_C _ _ _).symm
  · intro i
    change (ε) (rename Prod.snd (X i)) = _
    rw [rename_X]
    refine Eq.trans ?_ (eval₂Hom_X' W.residue (fun l : Vars n => qr l.2.val) i).symm
    exact aeval_X (R := (𝓢).A) (S₁ := (𝓢).C) (fun v : V.generators => qr (v : R)) i.2

/-- Surjectivity follows from the generation hypothesis in the affine chart. -/
theorem CrystallineFibre.presentation_surjective : Function.Surjective (ε) := by
  have h := HodgeTateZero.toric_surjective V W
  rw [← tensor_presentation N W V 0] at h
  exact Function.Surjective.of_comp (g := rename (Prod.snd : Vars 0 → V.generators)) h

local notation "surj" => CrystallineFibre.presentation_surjective N W V
/-- The cosimplicial S-algebra computing the alternating crystalline
complex for the chosen presentation of R/p. -/
@[expose] def CrystallineFibre.diagram : CosimplicialObject (CommAlgCat.{u} S) :=
  completedPDChart 𝓢 ε surj

local notation "Δ" => CrystallineFibre.diagram N W V
local notation:max "uvar" n:arg => tensorPowerEnvelopeMap 𝓢 ε surj n
variable {N V} (D : MarkedDiagram N V p)
local notation "F" => D.algebras ⋙ cartierFibre IB
local notation:max "π" a:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (D.algebras.obj a)) IB)
local notation:max "vD" h:arg a:arg => fun i => π a (D.polynomialMap h a (X i))

private theorem chart_equiv (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    IsLeftRegular (p.val : (Δ).obj a) ∧
      ∃ e : (F).obj a ≃ₐ[S] (Δ).obj a,
        ∀ i, e (vD hD a i) = uvar a.len (X i) := by
  have h := HodgeTateZero.toric_ideal V W a.len
  have hi := h.trans (congrArg RingHom.ker (tensor_presentation N W V a.len).symm)
  let c := (π a).comp (algebraMap B (D.algebras.obj a))
  obtain ⟨hr, e, hb, hv⟩ := transport_envelope 𝓢 ε surj a.len _ le_sup_right hi
    (Ideal.Quotient.mk IB) c (vD hD a) (crystalline_toric_equiv W D hD a)
  have he (s : S) : e (algebraMap S ((F).obj a) s) = algebraMap S ((Δ).obj a) s := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact hb b
  exact ⟨hr, AlgEquiv.ofCommutes e he, hv⟩

/-- Each completed envelope is p-adically complete and p-torsion-free
as an S-module. Regularity uses the actual toric Adams comparison. -/
theorem crystallineChart_terms (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    IsAdicComplete (pI S) ((Δ).obj a) ∧ IsSMulRegular ((Δ).obj a) (p.val : S) := by
  constructor
  · apply (IsAdicComplete.map_algebraMap_iff («S» := (Δ).obj a) (pI S) ((Δ).obj a)).mp
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact HodgeTateZero.complete_hat p.val (tensorPowerEnvelope 𝓢 ε a.len).object.carrier
  · apply (isSMulRegular_algebraMap_iff ((Δ).obj a)).mp
    rw [map_natCast]
    exact (chart_equiv W D hD a).1.isSMulRegular

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identification with the ordinary PD
envelope carries each original coordinate to the unraised variable. -/
def crystallineChartEquiv (hD : D.IsAdamsDiagonal) (a : SimplexCategory) : (F).obj a ≃ₐ[S] (Δ).obj a :=
  (chart_equiv W D hD a).2.choose

theorem crystallineChartEquiv_variable (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i : Vars a.len) :
    crystallineChartEquiv W D hD a (vD hD a i) = uvar a.len (X i) :=
  (chart_equiv W D hD a).2.choose_spec i

/-- Paper: Complete Equation (II.3.7.1.7), p. 202. The marked lifts become
the p-th powers of the variables. -/
theorem crystallineChartEquiv_lift (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i : Vars a.len) :
    crystallineChartEquiv W D hD a (π a (D.lift a i)) = (uvar a.len (X i)) ^ p.val := by
  have h : D.lift a i = D.polynomialMap hD a (X i) ^ p.val :=
    (hD.choose_spec.2.2.2.1 a i).trans (map_pow (D.polynomialMap hD a) _ _)
  rw [h, map_pow]
  exact (map_pow (crystallineChartEquiv W D hD a) (vD hD a i) p.val).trans
    (congrArg (fun x : (Δ).obj a => x ^ p.val) (crystallineChartEquiv_variable W D hD a i))

private theorem chart_natural (hD : D.IsAdamsDiagonal) {a b : SimplexCategory} (θ : a ⟶ b) :
    (F).map θ ≫ (CommAlgCat.isoMk (crystallineChartEquiv W D hD b)).hom =
      (CommAlgCat.isoMk (crystallineChartEquiv W D hD a)).hom ≫ (Δ).map θ := by
  let e := crystallineChartEquiv W D hD a
  let e' := crystallineChartEquiv W D hD b
  let g := e'.toAlgHom.comp (((F).map θ).hom.comp e.symm.toAlgHom)
  let k := ((Δ).map θ).hom
  have he : g = k := by
    have hc : IsAdicComplete (Ideal.span {((𝓢).p : (Δ).obj b)}) ((Δ).obj b) :=
      HodgeTateZero.complete_hat p.val (tensorPowerEnvelope 𝓢 ε b.len).object.carrier
    let : Algebra (𝓢).A ((Δ).obj b) := inferInstanceAs (Algebra S ((Δ).obj b))
    apply chart_ext 𝓢 ε surj (n := a.len) (Y := (Δ).obj b) (chart_equiv W D hD b).1
    intro i
    have hx : e.symm (uvar a.len (X i)) = vD hD a i :=
      e.symm_apply_eq.mpr (crystallineChartEquiv_variable W D hD a i).symm
    have hv : ((F).map θ).hom (vD hD a i) = vD hD b (θ.toOrderHom i.1,i.2) :=
      congrArg (π b) (hD.choose_spec.2.2.2.2 θ i)
    change e' (((F).map θ).hom (e.symm (uvar a.len (X i)))) = _
    rw [hx, hv]
    exact (crystallineChartEquiv_variable W D hD b _).trans
      (completedPDChart_variable 𝓢 ε surj θ i).symm
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change e' (((F).map θ).hom x) = k (e x)
  rw [← he]
  exact congrArg (fun y => e' (((F).map θ).hom y)) (e.symm_apply_apply x).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The PD identifications commute with
every simplex substitution, including codegeneracies. -/
def crystallineDiagramIso (hD : D.IsAdamsDiagonal) : (F) ≅ (Δ) :=
  NatIso.ofComponents (fun a => CommAlgCat.isoMk (crystallineChartEquiv W D hD a))
    (fun θ => chart_natural W D hD θ)

/-- Components of the cosimplicial comparison on the underlying rings. -/
theorem crystallineDiagramIso_apply (hD : D.IsAdamsDiagonal) (a : SimplexCategory)
    (z : (F).obj a) :
    ((crystallineDiagramIso W D hD).hom.app a).hom z = crystallineChartEquiv W D hD a z := by
  rw [crystallineDiagramIso]
  rfl

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The raw derived tensor product is
computed by the alternating complex of the completed crystalline PD
envelopes of the tensor powers of the ordinary presentation. -/
def crystallineEnvelopeIso (hD : D.IsAdamsDiagonal) :
    (scalarExtension (Ideal.Quotient.mk IB)).obj (affineComplex D.algebras) ≅
      affineComplex (Δ) :=
  crystallineFibreIso D hD ≪≫ (affineComplexFunctor S).mapIso (crystallineDiagramIso W D hD)

end Ordinary

end Masullo.ADIV.PrimeComparison
