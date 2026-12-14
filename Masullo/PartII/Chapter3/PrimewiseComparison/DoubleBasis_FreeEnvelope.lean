module

public import Masullo.PartII.Chapter3.PrimewiseComparison.DoubleBasis
public import Masullo.PartII.Chapter3.PrimewiseComparison.FreeSubstitution
public import Masullo.PartII.Chapter3.PrimewiseComparison.FibrePolynomial

/-! §II.3.7.1. The reduced comparison via the free completed envelope. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline MvPolynomial TauCeti TauCeti.DeltaRing CategoryTheory
open scoped Simplicial
universe u

variable (p : ℕ) [Fact p.Prime] (S : DividedPowerRing.{u}) [DeltaRing p S]
    {B W : Type u} [CommRing B] (K : Ideal B)
    {F D : CosimplicialObject (CommAlgCat.{u} B)}
local notation "forgetAlg" => forget₂ (CommAlgCat B) (AlgCat B) ⋙
    forget₂ (AlgCat B) (ModuleCat B)
local notation:max "V" a:arg => Fin (SimplexCategory.len a + 1) × W
local notation:max "inner" T:arg => T ⧸ (Ideal.map (algebraMap B T) K)
local notation:max "bar" T:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B T) K)

local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)
local notation:max "tor" I:arg => ambientEnvelope S C
  (Ideal.map (AlgHom.toRingHom (rename (R := S.carrier) id)) I)
local notation:max "free" I:arg => ambientEnvelope S C
  (Ideal.map (AlgHom.toRingHom (rename (R := S.carrier) (fun i => (i, (0 : ℕ))))) I)
local notation:max "Dt" I:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (tor I))
local notation:max "Df" I:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (free I))
local notation:max "baseMap" D:arg =>
  DividedPowers.DPMorphism.toRingHom (DividedPowerEnvelope.structureMap D)
local notation:max "polyMap" D:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap D)
local notation:max "bt" I:arg => RingHom.comp (k (Dt I)) (baseMap (tor I))
local notation:max "bf" I:arg => RingHom.comp (k (Df I)) (baseMap (free I))
local notation:max "xt" I:arg i:arg => k (Dt I) (polyMap (tor I) (X i))
local notation:max "xf" I:arg i:arg j:arg => k (Df I) (polyMap (free I) (X (i, j)))


/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Using the same free envelope
to compare the two bases only requires naturality of the source lifts
against substitutions preserving the distinguished variables and δ. -/
theorem hasCofaceFactorization_of_freeEnvelope
    (α : F ⟶ D) (c : B →+* S) (hc : Function.Surjective c)
    (J : ∀ a : SimplexCategory, Ideal (MvPolynomial (V a) S))
    (d : ∀ a : SimplexCategory, V a → D.obj a)
    (hd : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : V a),
      (D.map θ).hom (d a i) = d b (θ.toOrderHom i.1, i.2))
    (e : ∀ a : SimplexCategory, (inner (D.obj a)) ≃+* hat (Dt (J a)))
    (bs : ∀ a : SimplexCategory, F.obj a →+* hat (Df (J a)))
    (δf : ∀ a : SimplexCategory, DeltaRing p (hat (Df (J a))))
    (hr : ∀ a, IsLeftRegular (p : hat (Df (J a))))
    (hb : ∀ a, @IsDeltaMap p _ _ _ _ _ (δf a) (bf (J a)))
    (hx : ∀ a i j, (δf a).delta (xf (J a) i j) = xf (J a) i (j+1))
    (hbs : ∀ a (x : B), bs a (algebraMap B _ x) = bf (J a) (c x))
    (he : ∀ a (x : B), e a (bar (D.obj a) (algebraMap B _ x)) = bt (J a) (c x))
    (hed : ∀ a i, e a (bar (D.obj a) (d a i)) = xt (J a) i)
    (hq : ∀ a z, freePDSpecializationHat p S (J a) (bs a z) =
      e a (bar (D.obj a) ((α.app a).hom z)))
    (hnat : ∀ {a b : SimplexCategory} (θ : a ⟶ b)
      (g : hat (Df (J a)) →+* hat (Df (J b))),
      @IsDeltaMap p _ _ _ _ (δf a) (δf b) g →
      g.comp (bf (J a)) = bf (J b) →
      (∀ i j, g (xf (J a) i j) = xf (J b) (θ.toOrderHom i.1, i.2) j) →
      ∀ z, g (bs a z) = bs b ((F.map θ).hom z))
    (hroot : ∀ a, ∃ (w : V a × ℕ → (crystallineReduction K p).obj (F.obj a))
      (r : (hat (Df (J a)) ⧸ pI (hat (Df (J a)))) ≃+*
        (MvPolynomial (V a × ℕ) ((crystallineReduction K p).obj (F.obj a)) ⧸ rootIdeal p w)),
      (∀ z, r (π (hat (Df (J a))) (bs a z)) = Ideal.Quotient.mk _
        (C ((crystallineReductionMk K p (F.obj a)).hom z))) ∧
      ∀ i j, r (π (hat (Df (J a))) (xf (J a) i j)) = Ideal.Quotient.mk _ (X (i,j))) :
    HasCofaceFactorization (Functor.whiskerRight
      (Functor.whiskerRight α (crystallineReduction K p)) forgetAlg) := by
  let j₀ := fun (a : SimplexCategory) (z : F.obj a) =>
    fibrePolynomialEquiv p S (J a) (e a) (π (hat (Df (J a))) (bs a z))
  refine hasCofaceFactorization_of_rootRepresentatives (W := W) K p α j₀ ?_ ?_ ?_ d hd ?_
  · intro a x
    dsimp only [j₀]
    rw [hbs]
    have hh := fibrePolynomialEquiv_structureMap p S (J a) (e a) (c x)
    exact hh.trans (congrArg C (congrArg (π (inner (D.obj a)))
      ((congrArg (e a).symm (he a x).symm).trans ((e a).symm_apply_apply _))))
  · intro a b θ z
    let ρ : V a → V b := Prod.map θ.toOrderHom id
    let f := (crystallineReductionInnerMap K (D.map θ)).toRingHom
    let t := (e b).toRingHom.comp (f.comp (e a).symm.toRingHom)
    have ht (x) : t (e a x) = e b (f x) := by
      exact congrArg (fun z => e b (f z)) ((e a).symm_apply_apply x)
    have hbar (x) : t (e a (bar (D.obj a) x)) = e b (bar (D.obj b) ((D.map θ).hom x)) :=
      (ht _).trans (congrArg (e b) (crystallineReductionInnerMap_mk K _ x))
    have hbt : t.comp (bt (J a)) = bt (J b) := by
      apply RingHom.ext
      intro y
      obtain ⟨x, rfl⟩ := hc y
      rw [RingHom.comp_apply, ← he a x, hbar, AlgHom.commutes, he]
    have hxt (i : V a) : t (xt (J a) i) = xt (J b) (ρ i) := by
      rw [← hed, hbar, hd, hed]
      rfl
    let g := freePDSubstitution p S (J a) (J b) ρ t
    let t₀ := Ideal.quotientMap (pI (hat (Dt (J b)))) t Ideal.span_natCast_le_comap
    have hg := freePDSubstitution_isDeltaMap p S (J a) (J b) ρ t
      (δJ := δf a) (δK := δf b) hbt hxt (hr b) (hb a) (hb b) (hx a) (hx b)
    have hs := hnat θ g hg (freePDSubstitution_structureMap p S (J a) (J b) ρ t hbt)
      (freePDSubstitution_X p S (J a) (J b) ρ t hxt) z
    dsimp only [j₀]
    rw [← hs]
    exact fibrePolynomialEquiv_natural p S (J a) (J b) ρ (e a) (e b) f t g ht
      ((crystallineReduction K p).map (D.map θ)).hom.toRingHom
      (crystallineReduction_map_mk K p (D.map θ)) t₀ (fun _ => rfl)
      (freePDSubstitution_modP p S (J a) (J b) ρ t t₀ (fun _ => rfl)) (bs a z)
  · intro a z
    have hh := fibrePolynomialEquiv_eval_zero p S (J a) (e a) (bs a z)
    exact hh.trans (congrArg (π (inner (D.obj a)))
      ((congrArg (e a).symm (hq a z)).trans ((e a).symm_apply_apply _)))
  · intro a
    obtain ⟨w, r, hrb, hrx⟩ := hroot a
    obtain ⟨j, φ, hφ, hj, hz, hsucc⟩ :=
      exists_fibreRootBridge p S (J a) (e a) r hrx
    refine ⟨w, j, φ, fun z => hj _ _ (hrb z), hφ, ?_, hsucc⟩
    intro i
    have hi := hz i
    rw [← hed a i, RingEquiv.symm_apply_apply] at hi
    exact hi

end Masullo.ADIV.PrimeComparison
